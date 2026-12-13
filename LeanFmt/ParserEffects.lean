module

public meta import Lean

public meta section

namespace LeanFmt.ParserEffects

open Lean

/-!
A neutral handler may generate declarations, but must not change the parser's
grammar, token table, or scope. Its effects are deferred, not discarded: a later
unclassified command still replays the complete pending prefix.
-/

initialize neutralHandlers : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    name := `LeanFmt.ParserEffects.neutralHandlers
    addEntryFn := fun handlers name => handlers.insert name
    addImportedFn :=
      fun entries =>
        entries.foldl (fun handlers names => names.foldl (·.insert ·) handlers) {}
  }

/-- Register an audited implementation, never a syntax kind or keyword. -/
def registerNeutralHandler (env : Environment) (handler : Name)
    : Except String Environment := do
  unless env.contains handler do
    throw s!"unknown parser-neutral handler: {handler}"
  return neutralHandlers.addEntry env handler

def isNeutralHandler (env : Environment) (handler : Name) : Bool :=
  (neutralHandlers.getState env).contains handler

initialize registerBuiltinAttribute {
  name := `leanfmt_parser_neutral
  descr := "the command or macro handler has no persistent parser effects"
  add :=
    fun handler stx kind => do
      Attribute.Builtin.ensureNoArgs stx
      unless kind == .global do
        throwError "leanfmt_parser_neutral requires a global registration"
      match registerNeutralHandler (← getEnv) handler with
      | .ok env => setEnv env
      | .error message => throwError message
}

def commandHandlers (env : Environment) (kind : SyntaxNodeKind) : List Name :=
  (Elab.Command.commandElabAttribute.getEntries env kind).map (·.declName)
  ++ (Elab.macroAttribute.getEntries env kind).map (·.declName)

partial def hasSyntaxMacro (env : Environment) : Syntax → Bool
  | .node _ kind children =>
      !(Elab.macroAttribute.getEntries env kind).isEmpty
      || children.any (hasSyntaxMacro env)
  | _ => false

private def isImportedAttributeTarget (context : Parser.ParserModuleContext)
    (target : Ident)
    : Bool :=
  match target.raw with
  | .ident _ _ name [] =>
      match ResolveName.resolveGlobalName context.env context.options
              context.currNamespace context.openDecls name with
      | [(resolved, [])] => context.env.isImportedConst resolved
      | _ => false
  | _ => false

/-- The core local `cbv_opaque` handler updates evaluator metadata only.
Postpone the command so that a later full replay still applies it in source order. -/
def canPostponeAttribute (context : Parser.ParserModuleContext) (command : Syntax)
    : Bool :=
  if let `(attribute [local cbv_opaque] $targets:ident*) := command then
    let env := context.env
    commandHandlers env command.getKind == [`Lean.Elab.Command.elabAttr]
    && (getAttributeImpl env `cbv_opaque).toOption.any (·.ref == `cbvOpaqueAttr)
    && !hasSyntaxMacro env command
    && targets.all (isImportedAttributeTarget context)
  else
    false

end LeanFmt.ParserEffects
