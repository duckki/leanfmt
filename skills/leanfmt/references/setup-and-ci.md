# Set up leanfmt and CI

Use a separate Lake project in the formatter cache and resolve leanfmt through
Reservoir. The release's development toolchain may differ from the target
project's, so build the formatter with the target toolchain to load its
compiled imports. Pick a release tag that supports that Lean version using the
[compatibility documentation](https://github.com/duckki/leanfmt/blob/main/docs/stability.md)
at the chosen tag.

## Pin the release, cache directory, and file selection

Copy the [sample launcher](../examples/FmtLauncher.lean) to the target
project's `tools/FmtLauncher.lean` or its equivalent scripts directory.
Keep the release tag, cache location, and file selection together in the launcher.

```lean
def leanfmtVersion : String := "v1.0.5"
def cacheDirectory : CacheDirectory := .worktree ".lake/leanfmt"
def fileSelection : FileSelection := .branch "origin/main"
```

A `lakefile.lean` can also supply the settings through a Lake script.
The generated cache manifest records the resolved commit for the pinned tag.

## Expose `lake exe fmt` in the target project

Set `srcDir` to the directory where you put the launcher. The examples
use `tools/FmtLauncher.lean`.

Add the executable target to the target project's `lakefile.toml`.

```toml
[[lean_exe]]
name = "fmt"
srcDir = "tools"
root = "FmtLauncher"
```

In a `lakefile.lean`, use the equivalent declaration.

```lean
lean_exe fmt where
  srcDir := "tools"
  root := `FmtLauncher
```

The sample creates the cache directory and its separate Lake project on
demand. It reuses a build that matches the repo's pin and active Lean
toolchain. When either changes or the build is missing, it resolves the
pinned release through Reservoir and builds it with that toolchain.

The launcher runs the cached binary from the target project root in the
Lake environment it inherited from `lake exe`. It passes the formatter
options and selected paths through and returns the formatter's exit status.

## Resolve the cache location

The sample's `.worktree` setting uses one build directory relative to
the target root. For a shared cache, set `cacheDirectory` to
`.shared "~/.cached/leanfmt"`. The sample separates shared builds by
release, Lean revision, and platform.

`LEANFMT_CACHE_ROOT` overrides the root within the chosen layout.
Use a writable directory, dedicated to the worktree when using `.worktree`.

```sh
LEANFMT_CACHE_ROOT="$HOME/.cached/team-leanfmt" lake exe fmt --check
```

## Choose the default files

With no explicit paths, the launcher uses the checked-in `fileSelection`.
`.branch "origin/main"` selects Lean files changed since the merge base,
plus staged changes, unstaged edits, and unignored new files. Use the base
ref appropriate for the repo. `.staged` selects paths from the Git index and
formats their working-tree contents.

```sh
git diff --relative --name-only -z --diff-filter=ACMR BASE...HEAD -- '*.lean'
git diff --relative --cached --name-only -z --diff-filter=ACMR -- '*.lean'
git ls-files --modified --others --exclude-standard -z -- '*.lean'
```

The launcher passes each path as a separate argument and succeeds immediately
when the selection is empty. Pass paths explicitly to select specific files or
directories. Use `--all` on its own or with formatter options to select all
tracked and unignored untracked Lean files in the target project.

```sh
lake exe fmt --check
lake exe fmt --check --all
lake exe fmt MyProject/File.lean
```

## Check formatting in CI

Use the target project's normal build or cache setup to make its imports
available. Run the same `lake exe fmt` command in CI so the launcher uses
the checked-in release, cache location, and file selection. For branch
selection, make the base ref and enough history to find the merge base
available in CI. Use plain `--check` to reject formatting drift.

```sh
lake exe fmt --check
```

Review the diff and build affected Lean targets after applying formatting,
especially where the project uses custom syntax.
