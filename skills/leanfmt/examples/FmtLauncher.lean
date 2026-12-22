import Std.Data.HashSet.Basic

open System

namespace FmtLauncher

inductive CacheDirectory where
  | worktree (directory : FilePath)
  | shared (root : FilePath)

inductive FileSelection where
  | branch (base : String)
  | staged

-- Edit these settings in the target repository.
def leanfmtVersion : String := "v1.0.5"
def cacheDirectory : CacheDirectory := .worktree ".lake/leanfmt"
def fileSelection : FileSelection := .branch "origin/main"

-- A shared cache could use .shared "~/.cached/leanfmt".

private structure LauncherArgs where
  formatterArgs : Array String := #[]
  all : Bool := false
  hasPaths : Bool := false
  selectPaths : Bool := true

-- Recognize the options needed to decide whether the launcher should supply paths.
private def parseArgs (args : List String) (options : LauncherArgs := {})
    : LauncherArgs :=
  match args with
  | [] => options
  | "--all" :: rest => parseArgs rest { options with all := true }
  | arg :: rest =>
      let options := { options with formatterArgs := options.formatterArgs.push arg }
      if [
            "--line-width",
            "--jobs",
            "-j",
            "--parser-integration",
            "--env-cache-size"
          ].contains
          arg then
        match rest with
        | [] => { options with selectPaths := false }
        | value :: tail =>
            parseArgs tail
              {
                options with
                  formatterArgs := options.formatterArgs.push value
                  selectPaths := options.selectPaths && !value.startsWith "-"
              }
      else if arg.startsWith "-" then
        let formattingOptions :=
          [
            "--check",
            "--check-exception",
            "--check-idempotent",
            "--check-missing-rules",
            "--recursive",
            "-r",
            "--include-hidden",
            "--profile",
            "--import-env-first"
          ]
        parseArgs rest
          {
            options with
              selectPaths := options.selectPaths && formattingOptions.contains arg
          }
      else
        parseArgs rest { options with hasPaths := true }

private def gitLeanPaths (args : Array String) : IO (List String) := do
  let args := args ++ #["-z", "--", "*.lean"]
  let result ← IO.Process.output { cmd := "git", args }
  unless result.exitCode == 0 do
    throw <| IO.userError s!"Git could not select Lean files:\n{result.stderr.trimAscii}"
  return result.stdout.splitOn "\x00"

private def gitPaths (all : Bool) : IO (List String) := do
  let files := #["ls-files", "--others", "--exclude-standard"]
  let diff := #["diff", "--relative", "--name-only", "--diff-filter=ACMR"]
  let paths ←
    if all then
      gitLeanPaths (files ++ #["--cached", "--deduplicate"])
    else
      let staged ← gitLeanPaths (diff.push "--cached")
      match fileSelection with
      | .staged => pure staged
      | .branch base => do
          let committed ← gitLeanPaths (diff.push s!"{base}...HEAD")
          let working ← gitLeanPaths (files.push "--modified")
          pure (committed ++ staged ++ working)
  let mut seen : Std.HashSet String := {}
  let mut selected := #[]
  for path in paths do
    if path.isEmpty || seen.contains path then
      continue
    seen := seen.insert path
    match ← (FilePath.mk path).metadata.toBaseIO with
    | .ok metadata =>
        if metadata.type == .file then
          selected := selected.push (if path.startsWith "-" then "./" ++ path else path)
    | .error (.noFileOrDirectory ..) => pure ()
    | .error error => throw error
  return selected.toList

private def resolveArgs (args : List String) : IO (Option (List String)) := do
  let options := parseArgs args
  if options.all && options.hasPaths then
    throw <| IO.userError "Choose either --all or explicit paths."
  if !options.selectPaths || options.hasPaths then
    return some options.formatterArgs.toList
  let paths ← gitPaths options.all
  if paths.isEmpty then
    IO.println "No Lean files selected."
    return none
  return some (options.formatterArgs.toList ++ paths)

private def requiredEnv (name : String) : IO String := do
  let value := (← IO.getEnv name).getD ""
  if value.isEmpty then
    throw <| IO.userError s!"Run the launcher with lake exe fmt so Lake supplies {name}."
  return value

private def cacheRoot (defaultRoot : FilePath) : IO FilePath := do
  let root := (← IO.getEnv "LEANFMT_CACHE_ROOT").getD defaultRoot.toString
  if root.isEmpty then
    throw <| IO.userError "The leanfmt cache root must be nonempty."
  if root.startsWith "~/" then
    let home := (← IO.getEnv "HOME").getD ""
    if home.isEmpty then
      throw <| IO.userError "Set HOME or choose an explicit leanfmt cache root."
    return FilePath.mk home / (root.drop 2).toString
  return FilePath.mk root

private def resolveCacheDirectory (toolchainKey : String) : IO FilePath := do
  match cacheDirectory with
  | .worktree directory => cacheRoot directory
  | .shared root => return (← cacheRoot root) / leanfmtVersion / toolchainKey

private def withLock (lock : IO.FS.Handle) (exclusive : Bool) (action : IO α) : IO α := do
  lock.lock exclusive
  try
    action
  finally lock.unlock

private def runLake (lake : String) (directory : FilePath) (args : Array String)
    : IO Unit := do
  let child ←
    IO.Process.spawn
      {
        cmd := lake
        args
        cwd := some directory
        env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)]
      }
  let status ← child.wait
  unless status == 0 do
    throw <| IO.userError s!"Lake failed in {directory} with exit status {status}."

private def cacheLakefile : String :=
  "name = \"leanfmt-cache\"\n\n[[require]]\nname = \"leanfmt\"\n"
  ++ s!"scope = \"duckki\"\nrev = \"{leanfmtVersion}\"\n"

private def ready (stamp binary : FilePath) (expected : String) : IO Bool := do
  if !(← stamp.pathExists) then
    return false
  return (← IO.FS.readFile stamp) == expected && (← binary.pathExists)

private def rebuild (lake : String) (directory stamp : FilePath) (expected : String)
    : IO Unit := do
  let lakefile := directory / "lakefile.toml"
  unless ← stamp.pathExists do
    if (← lakefile.pathExists) || (← (directory / "lake-manifest.json").pathExists) then
      throw
      <| IO.userError
          s!"Choose a dedicated leanfmt cache directory in place of {directory}."
  if ← (directory / "lakefile.lean").pathExists then
    throw
    <| IO.userError
        s!"Choose a dedicated leanfmt cache directory in place of {directory}."

  -- Invalidate the previous build before Lake can change its files.
  IO.FS.writeFile stamp ""
  IO.FS.writeFile lakefile cacheLakefile
  runLake lake directory #["update", "--keep-toolchain"]
  runLake lake directory #["build", "@leanfmt/fmt"]
  IO.FS.writeFile stamp expected

private def runFormatter (binary : FilePath) (args : List String) : IO UInt32 := do
  let child ← IO.Process.spawn { cmd := binary.toString, args := args.toArray }
  child.wait

def run (args : List String) : IO UInt32 := do
  let some args ← resolveArgs args | return 0
  let lake ← requiredEnv "LAKE"
  let leanRevision ← requiredEnv "LEAN_GITHASH"
  let toolchainKey := s!"{leanRevision}-{System.Platform.target}"
  let directory ← resolveCacheDirectory toolchainKey
  let binaryName := if System.Platform.isWindows then "fmt.exe" else "fmt"
  let binary :=
    directory / ".lake" / "packages" / "leanfmt" / ".lake" / "build" / "bin" / binaryName
  let stamp := directory / ".leanfmt-cache"
  let expected := s!"{toolchainKey}\n" ++ cacheLakefile

  IO.FS.createDirAll directory
  let lock ← IO.FS.Handle.mk (directory / ".leanfmt.lock") .append
  -- Warm calls can format concurrently while keeping the cached build available.
  let status? ←
    withLock lock false do
      if ← ready stamp binary expected then
        return some (← runFormatter binary args)
      return none
  if let some status := status? then
    return status
  withLock lock true do
    unless ← ready stamp binary expected do
      rebuild lake directory stamp expected
    runFormatter binary args

end FmtLauncher

def main (args : List String) : IO UInt32 :=
  FmtLauncher.run args
