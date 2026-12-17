import LeanFmt
import LeanFmt.Cli
import LeanFmt.Tests.ParserNeutralSyntax

namespace LeanFmt.Tests.ParserEffects

open Lean

private def assertTrue (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw <| IO.userError s!"parser-effects assertion failed: {label}"

private def initialState (env : Environment) (input : Parser.InputContext)
    : IO SyntaxTree.ModuleParseState := do
  let (_, parserState, messages) ← Parser.parseHeader input
  SyntaxTree.checkParserMessages messages
  return { parserState, commandState := Elab.Command.mkState env }

private def assertElaborates (env : Environment) (source : String) : IO Unit := do
  let input := Parser.mkInputContext source "parser-effects.lean"
  let initial ← initialState env input
  let snapshot ←
    Language.Lean.processCommands input initial.parserState initial.commandState
  for leaf in (Language.toSnapshotTree snapshot.get).getAll do
    SyntaxTree.checkParserMessages leaf.diagnostics.msgLog

private def assertDeferredObservers (env : Environment) : IO Unit := do
  let sourcePrefix :=
    (if env.header.isModule then "public section\n" else "")
    ++ "namespace NeutralEffects\n"
    ++ "theorem evidence : True := by exact True.intro\n"
    ++ "neutralDeclaration generated\n"
    ++ "neutralMacro expanded\n"
    ++ "end NeutralEffects\n"
  let input := Parser.mkInputContext sourcePrefix "neutral-prefix.lean"
  let initial ← initialState env input
  let deferred ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
  for name
      in [
        `NeutralEffects.evidence,
        `NeutralEffects.generated,
        `NeutralEffects.expanded
      ] do
    assertTrue "neutral commands do not elaborate the pending prefix"
      (!deferred.commandState.env.contains name)
  let observer :=
    "open Lean Elab Command\n"
    ++ "run_cmd do\n"
    ++ "  let some (.thmInfo proof) := (← getEnv).find? `NeutralEffects.evidence\n"
    ++ "    | throwError \"missing theorem\"\n"
    ++ "  unless proof.value.isConstOf `True.intro do\n"
    ++ "    throwError \"missing complete proof\"\n"
    ++ "  unless (← getEnv).contains `NeutralEffects.generated\n"
    ++ "      && (← getEnv).contains `NeutralEffects.expanded do\n"
    ++ "    throwError \"missing deferred command effects\"\n"
    ++ "  elabCommand (← `(notation:max \"neutralEffects%\" => NeutralEffects.generated))\n"
    ++ "example : neutralEffects% = 7 := rfl\n"
  let source := sourcePrefix ++ observer
  assertElaborates env source
  let input := Parser.mkInputContext source "neutral-observer.lean"
  let initial ← initialState env input
  let parsed ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
  let reference ← SyntaxTree.replayModulePrefix input initial source.rawEndPos
  assertTrue "deferred parsing agrees with the complete frontend"
    (Formatter.Diagnostics.syntaxSignature (mkListNode parsed.commands)
      == Formatter.Diagnostics.syntaxSignature (mkListNode reference.commands))
  let formatted ← Formatter.formatSourceWithEnvDetailed env source "neutral-observer.lean"
  assertTrue "registered command formatting does not fall back" (!formatted.fellBack)
  assertElaborates env formatted.formatted
  let original ← SyntaxTree.parseModuleSyntaxWithEnv env source "neutral-original.lean"
  let output ←
    SyntaxTree.parseModuleSyntaxWithEnv env formatted.formatted "neutral-output.lean"
  assertTrue "registered command formatting preserves syntax"
    (Formatter.Diagnostics.syntaxSignature original
      == Formatter.Diagnostics.syntaxSignature output)
  assertTrue "registered command formatting is independently idempotent"
    ((← Formatter.formatSourceWithEnv env formatted.formatted "neutral-again.lean")
      == formatted.formatted)

private def assertConservativeHandlers (env : Environment) : IO Unit := do
  let handler := `LeanFmt.Tests.ParserNeutralSyntax.elabNeutralDeclaration
  assertTrue "annotations survive exact imports"
    (LeanFmt.ParserEffects.isNeutralHandler env handler)
  assertTrue "missing implementations cannot be registered"
    (LeanFmt.ParserEffects.registerNeutralHandler env `Missing.handler).toOption.isNone
  let syntaxKind := `LeanFmt.Tests.ParserNeutralSyntax.neutralDeclaration
  let registered ← IO.ofExcept (LeanFmt.ParserEffects.registerNeutralHandler env handler)
  assertTrue "repeated registration is harmless"
    (SyntaxTree.commandKindParseAction registered syntaxKind == .postpone)
  for command in ["neutralDeclaration value", "neutralMacro value"] do
    let stx ← IO.ofExcept (Parser.runParserCategory env `command command)
    assertTrue "registered implementations postpone"
      (SyntaxTree.commandParseAction env stx == .postpone)
  for setup
      in [
        "elab_rules : command\n  | `(neutralDeclaration $_name:ident) => throwUnsupportedSyntax\n",
        "macro_rules\n  | `(neutralDeclaration $_name:ident) => Macro.throwUnsupported\n"
      ] do
    let source := "open Lean Elab Command\n" ++ setup
    let input := Parser.mkInputContext source "overridden-neutral.lean"
    let initial ← initialState env input
    let replaced ← SyntaxTree.replayModulePrefix input initial source.rawEndPos
    assertTrue "an additional unaudited handler forces replay"
      (SyntaxTree.commandKindParseAction replaced.commandState.env syntaxKind
        == .frontend)
  let scope ←
    IO.ofExcept
      (LeanFmt.ParserEffects.registerNeutralHandler env `Lean.Elab.Command.elabSection)
  assertTrue "registrations cannot weaken builtin scope policy"
    (SyntaxTree.commandKindParseAction scope `Lean.Parser.Command.section == .scope)
  let fakeSource :=
    (if env.header.isModule then "public meta section\n" else "")
    ++ "open Lean Elab Command\n"
    ++ "namespace LeanBench\n"
    ++ "syntax (name := setupBenchmark) \"setup_benchmark_fake\" : command\n"
    ++ "@[command_elab setupBenchmark]\n"
    ++ "def elabSetupBenchmark : CommandElab := fun _ => pure ()\n"
    ++ "end LeanBench\n"
  let input := Parser.mkInputContext fakeSource "fake-integration.lean"
  let initial ← initialState env input
  let fake ← SyntaxTree.replayModulePrefix input initial fakeSource.rawEndPos
  let fakeEnv ←
    IO.ofExcept (LeanFmt.ParserEffects.Integration.leanBench.apply fake.commandState.env)
  assertTrue "matching a third-party handler name does not enable an integration"
    (SyntaxTree.commandKindParseAction fakeEnv `LeanBench.setupBenchmark == .frontend)
  assertTrue "integration registration leaves the input environment unchanged"
    (!LeanFmt.ParserEffects.isNeutralHandler fake.commandState.env
        `LeanBench.elabSetupBenchmark)
  let explicitlyRegistered ←
    IO.ofExcept
      (LeanFmt.ParserEffects.registerNeutralHandler fakeEnv `LeanBench.elabSetupBenchmark)
  assertTrue "explicit registration is scoped to its returned environment"
    (SyntaxTree.commandKindParseAction explicitlyRegistered `LeanBench.setupBenchmark
        == .postpone
      && SyntaxTree.commandKindParseAction fakeEnv `LeanBench.setupBenchmark == .frontend)
  let moduleName := `LeanFmt.Tests.ParserNeutralSyntax
  let some fingerprint := LeanFmt.ParserEffects.moduleFingerprint? env moduleName
  | throw <| IO.userError "missing imported fixture fingerprint"
  let check :=
    fun hashes => LeanFmt.ParserEffects.checkModuleFingerprints env .leanBench hashes
  assertTrue "the audited imported implementation is accepted"
    (check [(moduleName, [fingerprint])]).toOption.isSome
  assertTrue "an imported but unaudited implementation is rejected"
    (check [(moduleName, [fingerprint + 1])]).toOption.isNone
  assertTrue "missing audited dependencies are rejected"
    (check [(`Missing.module, [fingerprint])]).toOption.isNone

private def assertScopedOpenDeclarations (env : Environment) : IO Unit := do
  let sourcePrefix :=
    (if env.header.isModule then "public section\n" else "")
    ++ "namespace LocalOpenEffects\n"
    ++ "def value : Nat := 7\n"
    ++ "scoped notation \"localOpenValue%\" => value\n"
    ++ "end LocalOpenEffects\n"
    ++ "theorem openEvidence : True := by exact True.intro\n"
    ++ "open LocalOpenEffects in def simpleOpen := value\n"
    ++ "open scoped LocalOpenEffects in def scopedOpen := localOpenValue%\n"
    ++ "open LocalOpenEffects (value) in def selectedOpen := value\n"
    ++ "open LocalOpenEffects renaming value -> renamed in def renamedOpen := renamed\n"
  let input := Parser.mkInputContext sourcePrefix "scoped-open-prefix.lean"
  let initial ← initialState env input
  let parsed ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
  for name in [`openEvidence, `simpleOpen, `scopedOpen, `selectedOpen, `renamedOpen] do
    assertTrue "temporary open scopes do not force declaration replay"
      (!parsed.commandState.env.contains name)
  assertTrue "temporary opens leave the outer parser scope unchanged"
    (parsed.commandState.scopes.head!.openDecls
      == initial.commandState.scopes.head!.openDecls)
  let source :=
    sourcePrefix
    ++ "open Lean Elab Command\n"
    ++ "run_cmd do\n"
    ++ "  let some (.thmInfo proof) := (← getEnv).find? `openEvidence\n"
    ++ "    | throwError \"missing theorem\"\n"
    ++ "  unless proof.value.isConstOf `True.intro do throwError \"missing proof body\"\n"
    ++ "example : simpleOpen = 7 ∧ scopedOpen = 7 ∧ selectedOpen = 7 ∧ renamedOpen = 7 := by decide\n"
  assertElaborates env source
  let formatted ← Formatter.formatSourceWithEnvDetailed env source "scoped-open.lean"
  assertTrue "scoped open formatting does not fall back" (!formatted.fellBack)
  assertElaborates env formatted.formatted
  assertTrue "scoped open formatting is independently idempotent"
    ((← Formatter.formatSourceWithEnv env formatted.formatted "scoped-open-again.lean")
      == formatted.formatted)
  let standalone ← IO.ofExcept (Parser.runParserCategory env `command "open Lean")
  assertTrue "standalone opens still require full preceding state"
    (SyntaxTree.commandParseAction env standalone == .frontend)
  let overrideSource :=
    (if env.header.isModule then "public meta section\n" else "")
    ++ "open Lean Elab Command\n"
    ++ "@[command_elab Lean.Parser.Command.open]\n"
    ++ "def replacedOpen : CommandElab := fun _ => throwUnsupportedSyntax\n"
  let input := Parser.mkInputContext overrideSource "overridden-open.lean"
  let initial ← initialState env input
  let replaced ← SyntaxTree.replayModulePrefix input initial overrideSource.rawEndPos
  let stx ←
    IO.ofExcept
      (Parser.runParserCategory replaced.commandState.env `command
        "open Lean in def exampleOpen := 1")
  assertTrue "an overridden temporary open handler forces replay"
    (SyntaxTree.commandParseAction replaced.commandState.env stx == .frontend)

private def assertIntegrationOptions : IO Unit := do
  let flag := "--parser-integration"
  match Cli.parseArgs [flag, "lean-bench", flag, "lean-bench", "Example.lean"] with
  | .run options =>
      assertTrue "CLI integrations are explicit and deduplicated"
        (options.parserIntegrations == [.leanBench])
      for mode in [Driver.WorkerEnvironment.default, .exact] do
        let args := options.workerArgs mode options.files
        assertTrue "integration options survive worker dispatch"
          ((args.toList.zip args.toList.tail!).any
            (fun (a, b) => a == flag && b == "lean-bench"))
  | _ => throw <| IO.userError "parser integration option rejected"
  for args in [[flag], [flag, "unknown", "Example.lean"]] do
    match Cli.parseArgs args with
    | .error _ => pure ()
    | _ => throw <| IO.userError "invalid parser integration option accepted"

private def assertGuardedExports (env : Environment) : IO Unit := do
  let preamble := if env.header.isModule then "public section\n" else ""
  let sourcePrefix :=
    preamble
    ++ "open Lean Elab Command\n"
    ++ "namespace GuardedExport\n"
    ++ "theorem evidence : True := by exact True.intro\n"
    ++ "export _root_.Nat (add succ)\n"
  let fileName := "guarded-export.lean"
  let input := Parser.mkInputContext (sourcePrefix ++ "end GuardedExport\n") fileName
  let initial ← initialState env input
  let parsed ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
  assertTrue "guarded export registers aliases immediately"
    (getAliases parsed.commandState.env `GuardedExport.add false == [`Nat.add]
      && getAliases parsed.commandState.env `GuardedExport.succ false == [`Nat.succ])
  assertTrue "guarded export leaves an earlier proof deferred"
    (!parsed.commandState.env.contains `GuardedExport.evidence)
  let source :=
    sourcePrefix
    ++ "run_cmd do\n"
    ++ "  let env ← getEnv\n"
    ++ "  let some (.thmInfo proof) := env.find? `GuardedExport.evidence\n"
    ++ "    | throwError \"missing deferred theorem\"\n"
    ++ "  unless proof.value.isConstOf `True.intro do throwError \"missing proof body\"\n"
    ++ "  unless getAliases env `GuardedExport.succ false == [`Nat.succ] do\n"
    ++ "    throwError \"missing export alias\"\n"
    ++ "  elabCommand (← `(notation:max \"exportProof%\" => GuardedExport.evidence))\n"
    ++ "example : True := exportProof%\n"
    ++ "example : GuardedExport.succ (GuardedExport.add 1 2) = 4 := rfl\n"
    ++ "end GuardedExport\n"
  assertElaborates env source
  let input := Parser.mkInputContext source fileName
  let initial ← initialState env input
  let parsed ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
  let reference ← SyntaxTree.replayModulePrefix input initial source.rawEndPos
  assertTrue "export replay agrees with the complete frontend"
    (Formatter.Diagnostics.syntaxSignature (mkListNode parsed.commands)
      == Formatter.Diagnostics.syntaxSignature (mkListNode reference.commands))
  let formatted ← Formatter.formatSourceWithEnvDetailed env source fileName
  assertTrue "guarded export formatting does not fall back" (!formatted.fellBack)
  assertElaborates env formatted.formatted
  assertTrue "guarded export formatting is independently idempotent"
    ((← Formatter.formatSourceWithEnv env formatted.formatted fileName)
      == formatted.formatted)

  let shadowedNamespace :=
    "namespace ExportShadow\n"
    ++ "def Nat.add : Nat := 0\n"
    ++ "export Nat (add)\n"
    ++ "end ExportShadow\n"
  let competingDestination :=
    "namespace ExportDestination\n"
    ++ "def add : Nat := 0\n"
    ++ "export Nat (add)\n"
    ++ "end ExportDestination\n"
  let overriddenHandler :=
    "macro_rules\n"
    ++ "  | `(export Nat (add)) => Lean.Macro.throwUnsupported\n"
    ++ "namespace ExportOverride\n"
    ++ "def pending : Nat := 0\n"
    ++ "export Nat (add)\n"
    ++ "end ExportOverride\n"
  for (commands, deferred, aliasName, target)
      in [
        (
          shadowedNamespace,
          `ExportShadow.Nat.add,
          `ExportShadow.add,
          `ExportShadow.Nat.add
        ),
        (competingDestination, `ExportDestination.add, `ExportDestination.add, `Nat.add),
        (overriddenHandler, `ExportOverride.pending, `ExportOverride.add, `Nat.add)
      ] do
    let source := preamble ++ commands
    assertElaborates env source
    let input := Parser.mkInputContext source "export-frontend.lean"
    let initial ← initialState env input
    let parsed ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
    assertTrue s!"export replays the deferred declaration {deferred}"
      (parsed.commandState.env.contains deferred)
    assertTrue s!"full replay exports {target} as {aliasName}"
      (getAliases parsed.commandState.env aliasName false == [target])

private def assertInspectionCommands (env : Environment) : IO Unit := do
  let inspections := ["#print evidence", "#print sig evidence", "#print axioms evidence"]
  for command
      in inspections
          ++ ["#print \"message\"", "set_option pp.all true in #print evidence"] do
    let stx ← IO.ofExcept (Parser.runParserCategory env `command command)
    assertTrue "audited print handlers postpone"
      (SyntaxTree.commandParseAction env stx == .postpone)
  for command
      in ["#print equations evidence", "#check evidence", "#eval 1", "#guard true"] do
    let stx ← IO.ofExcept (Parser.runParserCategory env `command command)
    assertTrue "unaudited inspection and evaluation handlers still replay"
      (SyntaxTree.commandParseAction env stx == .frontend)
  let sourcePrefix :=
    (if env.header.isModule then "public section\n" else "")
    ++ "namespace InspectionEffects\n"
    ++ "theorem evidence : True := by exact True.intro\n"
    ++ String.intercalate "\n" inspections
    ++ "\n"
    ++ "set_option pp.all true in #print evidence\n"
    ++ "end InspectionEffects\n"
  let input := Parser.mkInputContext sourcePrefix "inspection-prefix.lean"
  let initial ← initialState env input
  let deferred ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
  assertTrue "printing does not elaborate the preceding proof"
    (!deferred.commandState.env.contains `InspectionEffects.evidence)
  assertTrue "printing with local options does not change outer options"
    ((SyntaxTree.parserModuleContext deferred.commandState).options
      == (SyntaxTree.parserModuleContext initial.commandState).options)
  let source :=
    sourcePrefix
    ++ "open Lean Elab Command\n"
    ++ "run_cmd do\n"
    ++ "  let some (.thmInfo proof) := (← getEnv).find? `InspectionEffects.evidence\n"
    ++ "    | throwError \"missing theorem\"\n"
    ++ "  unless proof.value.isConstOf `True.intro do\n"
    ++ "    throwError \"missing complete proof\"\n"
    ++ "  elabCommand (← `(notation:max \"inspectionEffects%\" => True))\n"
    ++ "example : inspectionEffects% := InspectionEffects.evidence\n"
  assertElaborates env source
  let input := Parser.mkInputContext source "inspection-observer.lean"
  let initial ← initialState env input
  let parsed ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
  let reference ← SyntaxTree.replayModulePrefix input initial source.rawEndPos
  assertTrue "deferred printing agrees with complete frontend parsing"
    (Formatter.Diagnostics.syntaxSignature (mkListNode parsed.commands)
      == Formatter.Diagnostics.syntaxSignature (mkListNode reference.commands))
  let formatted ←
    Formatter.formatSourceWithEnvDetailed env source "inspection-observer.lean"
  assertTrue "deferred printing does not cause a safety fallback" (!formatted.fellBack)
  assertElaborates env formatted.formatted
  assertTrue "deferred printing is independently idempotent"
    ((← Formatter.formatSourceWithEnv env formatted.formatted "inspection-again.lean")
      == formatted.formatted)
  for command in inspections do
    for setup
        in [
          s!"elab_rules : command\n  | `({command}) => throwUnsupportedSyntax\n",
          s!"macro_rules\n  | `({command}) => Macro.throwUnsupported\n"
        ] do
      let source := "open Lean Elab Command\n" ++ setup
      let input := Parser.mkInputContext source "overridden-inspection.lean"
      let initial ← initialState env input
      let replaced ← SyntaxTree.replayModulePrefix input initial source.rawEndPos
      let stx ←
        IO.ofExcept (Parser.runParserCategory replaced.commandState.env `command command)
      assertTrue "additional print handlers and macros require complete prefix replay"
        (SyntaxTree.commandParseAction replaced.commandState.env stx == .frontend)

private def assertLocalCbvOpaquePostpones (env : Environment) : IO Unit := do
  let sourcePrefix :=
    (if env.header.isModule then "public section\n" else "")
    ++ "open Lean Elab Command\n"
    ++ "section\n"
    ++ "theorem cbvEvidence : True := by exact True.intro\n"
  let attributeCommand := "attribute [local cbv_opaque] Nat.add\n"
  let input :=
    Parser.mkInputContext (sourcePrefix ++ attributeCommand ++ "end\n") "cbv-prefix.lean"
  let initial ← initialState env input
  let deferred ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
  assertTrue "a local cbv_opaque on an imported constant leaves the proof postponed"
    (!deferred.commandState.env.contains `cbvEvidence)
  let context := SyntaxTree.parserModuleContext initial.commandState
  for command
      in [
        "attribute [local cbv_opaque] Nat.add cbvEvidence",
        "attribute [local cbv_opaque, local simp] Nat.add",
        "attribute [cbv_opaque] Nat.add",
        "attribute [-cbv_opaque] Nat.add"
      ] do
    let stx ← IO.ofExcept (Parser.runParserCategory env `command command)
    assertTrue "other attribute commands retain the frontend path"
      (!LeanFmt.ParserEffects.canPostponeAttribute context stx)
  let source :=
    sourcePrefix
    ++ attributeCommand
    ++ "run_cmd do\n"
    ++ "  let env ← getEnv\n"
    ++ "  let some (.thmInfo proof) := env.find? `cbvEvidence\n"
    ++ "    | throwError \"missing theorem\"\n"
    ++ "  unless proof.value.isConstOf `True.intro do throwError \"missing proof body\"\n"
    ++ "  unless (Lean.Meta.Tactic.Cbv.cbvOpaqueExt.getState env).contains `Nat.add do\n"
    ++ "    throwError \"missing local evaluator attribute\"\n"
    ++ "  elabCommand (← `(notation:max \"cbvReplayProof%\" => cbvEvidence))\n"
    ++ "example : True := cbvReplayProof%\n"
    ++ "end\n"
  assertElaborates env source
  let input := Parser.mkInputContext source "cbv-observer.lean"
  let initial ← initialState env input
  let parsed ← SyntaxTree.parseModuleCommandsQuiet input initial true initial
  let reference ← SyntaxTree.replayModulePrefix input initial source.rawEndPos
  assertTrue "full replay restores the postponed proof and evaluator metadata"
    (Formatter.Diagnostics.syntaxSignature (mkListNode parsed.commands)
      == Formatter.Diagnostics.syntaxSignature (mkListNode reference.commands))
  let formatted ← Formatter.formatSourceWithEnvDetailed env source "cbv-observer.lean"
  assertTrue "local evaluator attribute formatting does not fall back"
    (!formatted.fellBack)
  assertElaborates env formatted.formatted

private def assertFailedReplayCancelsEarlierTask (env : Environment) : IO Unit := do
  let source := "def beforeError := 1\nneutralReplayTask\ndef incomplete := )\n"
  let rejected ←
    try
      discard <| SyntaxTree.parseModuleSyntaxWithEnv env source "abandoned-replay.lean"
      pure false
    catch error =>
      pure (error.toString.startsWith "failed to parse file:")
  let some cancel ← ParserNeutralSyntax.replayTaskToken.get
  | throw <| IO.userError "the replay did not register its test task"
  try
    assertTrue "a failed replay still reports the parser error" rejected
    assertTrue "a failed replay cancels tasks from earlier commands" (← cancel.isSet)
  finally
    cancel.set
    ParserNeutralSyntax.replayTaskToken.set none

def run (level : OLeanLevel := .private) : IO Unit := do
  let env ←
    SyntaxTree.importEnvironment #[{ module := `LeanFmt.Tests.ParserNeutralSyntax }]
      (level := level)
  assertConservativeHandlers env
  assertDeferredObservers env
  assertScopedOpenDeclarations env
  assertGuardedExports env
  assertIntegrationOptions
  assertInspectionCommands env
  assertLocalCbvOpaquePostpones env
  assertFailedReplayCancelsEarlierTask env

end LeanFmt.Tests.ParserEffects
