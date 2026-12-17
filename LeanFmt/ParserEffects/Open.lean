import LeanFmt.ParserEffects

namespace LeanFmt.ParserEffects

open Lean

/-! ### Standalone open and export commands -/

private partial def deferredDeclarationRoot?
    (scope : Elab.Command.Scope) (env : Environment) (command : Syntax)
    : Option Name := do
  if command.isOfKind `Lean.Parser.Command.in
      && command[0].isOfKind `Lean.Parser.Command.set_option then
    return ← deferredDeclarationRoot? scope env command[2]
  guard (scope.attrs.isEmpty && command.isOfKind `Lean.Parser.Command.declaration)
  let handlers := commandHandlers env command.getKind
  guard
    (handlers.contains `Lean.Elab.Command.elabDeclaration
      && handlers.all
          fun handler =>
            handler == `Lean.Elab.Command.elabDeclaration
            || handler == `Lean.Elab.Command.expandNamespacedDeclaration
            || handler == `Lean.Elab.Tactic.Do.expandDefContract)
  let declaration := command[1]
  match declaration.getKind with
  | `Lean.Parser.Command.definition
  | `Lean.Parser.Command.theorem
  | `Lean.Parser.Command.abbrev
  | `Lean.Parser.Command.opaque
  | `Lean.Parser.Command.axiom
  | `Lean.Parser.Command.inductive
  | `Lean.Parser.Command.classInductive
  | `Lean.Parser.Command.structure => pure ()
  | _ => none
  let (name, _) := Elab.expandDeclIdCore declaration[1]
  guard (!name.isAnonymous && name == name.eraseMacroScopes && name != rootNamespace)
  if rootNamespace.isPrefixOf name then
    return name.replacePrefix rootNamespace .anonymous
  if !name.isAtomic then
    guard
      (commandHandlers env `Lean.Parser.Command.namespace
          == [`Lean.Elab.Command.elabNamespace]
        && commandHandlers env `Lean.Parser.Command.end == [`Lean.Elab.Command.elabEnd]
        && commandHandlers env `Lean.Parser.Command.InternalSyntax.end_local_scope
            == [`Lean.Elab.Command.elabEndLocalScope])
  return scope.currNamespace ++ name

private def isToolchainHandler (env : Environment)
    (entry : KeyedDeclsAttribute.AttributeEntry α)
    : Bool :=
  match env.getModuleIdxFor? entry.declName with
  | some index =>
      env.header.moduleNames[index.toNat]?.any
        fun name =>
          (`Init).isPrefixOf name || (`Lean).isPrefixOf name || (`Std).isPrefixOf name
  | none =>
      -- The native runtime also supplies builtins absent from a minimal import
      -- environment. Local registrations have declarations in the environment.
      entry.isBuiltin && !env.contains entry.declName

private partial def hasUnboundedNameEffects (env : Environment) : Syntax → Bool
  | .node _ kind children =>
      kind == `Lean.Parser.Term.byElab
      || kind == `Lean.Parser.Tactic.runTac
      || !(Elab.macroAttribute.getEntries env kind).all (isToolchainHandler env)
      || !(Elab.Term.termElabAttribute.getEntries env kind).all (isToolchainHandler env)
      || !(Elab.Tactic.tacticElabAttribute.getEntries env kind).all
            (isToolchainHandler env)
      || children.any (hasUnboundedNameEffects env)
  | _ => false

private def stableNamespaces?
    (context : Parser.ParserModuleContext) (pending : Array (Name × Thunk Bool))
    (identifier : Ident)
    : Option (List Name) := do
  let .ident _ _ name [] := identifier.raw | none
  guard (name == name.eraseMacroScopes)
  let couldAppear (candidate : Name) :=
    !context.env.isNamespace candidate
    && pending.any fun (root, _) => candidate.isPrefixOf root || root.isPrefixOf candidate
  -- Mirror the resolver's priority: only a new namespace before its existing
  -- scope match can redirect that match. Simple opens can add further matches.
  let rec scopeIsStable : Name → Bool
    | .anonymous => !couldAppear (name.replacePrefix rootNamespace .anonymous)
    | scope@(.str parent _) =>
        context.env.isNamespace (scope ++ name)
        || (!couldAppear (scope ++ name) && scopeIsStable parent)
    | .num .. => false
  guard
    (scopeIsStable context.currNamespace
      && context.openDecls.all
          fun
          | .simple ns excluded => excluded.contains name || !couldAppear (ns ++ name)
          | .explicit .. => true)
  let namespaces :=
    ResolveName.resolveNamespace context.env context.currNamespace context.openDecls name
  guard (!namespaces.isEmpty)
  return namespaces

private def openMemberResolutionIsStable
    (context : Parser.ParserModuleContext) (pending : Array (Name × Thunk Bool))
    (name : Name)
    : Bool :=
  Id.run do
    if name != name.eraseMacroScopes then
      return false
    if context.env.contains name then
      return true
    -- An imported export alias has no constant of its own. Accept it only
    -- when Lean finds that exact alias and no deferred name can compete with it.
    let [target] := getAliases context.env name false | return false
    if !context.env.contains target
        || ResolveName.resolveGlobalName context.env context.options context.currNamespace
              context.openDecls name
            != [(target, [])] then
      return false
    let couldDeclare (candidate : Name) :=
      pending.any
        fun (root, _) =>
          root.isPrefixOf candidate
    let rec scopeIsStable : Name → Bool
      | .anonymous => !couldDeclare name
      | scope@(.str parent _) => !couldDeclare (scope ++ name) && scopeIsStable parent
      | .num .. => false
    return scopeIsStable context.currNamespace
    && context.openDecls.all
        fun
        | .simple ns excluded => excluded.contains name || !couldDeclare (ns ++ name)
        | .explicit id target =>
            !id.isPrefixOf name || !couldDeclare (name.replacePrefix id target)

private def openResolutionIsStable
    (context : Parser.ParserModuleContext) (pending : Array (Name × Thunk Bool))
    (declaration : TSyntax ``Parser.Command.openDecl)
    : Bool :=
  match declaration with
  | `(Parser.Command.openDecl| $names*) =>
      (names.foldlM (m := Option) (init := context)
        fun context name => do
          let namespaces ← stableNamespaces? context pending name
          let openDecls :=
            namespaces.foldl (fun opens ns => .simple ns [] :: opens) context.openDecls
          return { context with openDecls }).isSome
  | `(Parser.Command.openDecl| scoped $names*) =>
      names.all fun name => (stableNamespaces? context pending name).isSome
  | `(Parser.Command.openDecl| $name ($members*)) =>
      match stableNamespaces? context pending name with
      | some [ns] =>
          members.all
            fun member =>
              openMemberResolutionIsStable context pending (ns ++ member.getId)
      | _ => false
  | _ => false

private def exportResolutionIsStable
    (context : Parser.ParserModuleContext) (pending : Array (Name × Thunk Bool))
    (namespaceName : Ident) (members : Array Ident)
    : Bool :=
  match stableNamespaces? context pending namespaceName with
  | some [ns] =>
      ns != context.currNamespace
      && members.all
          fun member =>
            match member.raw with
            | .ident _ _ name [] =>
                let target := ns ++ name
                let destination := context.currNamespace ++ name
                name == name.eraseMacroScopes
                && context.env.contains target
                && context.env.isImportedConst target
                && !pending.any
                      fun (root, _) =>
                        root.isPrefixOf destination || destination.isPrefixOf root
            | _ => false
  | _ => false

/-- Names that deferred commands may add since the last fully elaborated checkpoint. -/
structure OpenGuard where
  -- An unaudited name effect makes the pending prefix ineligible for the fast path.
  private deferredDeclarations? : Option (Array (Name × Thunk Bool)) := some #[]
deriving Inhabited

/-- Record the name effects of a command already classified as deferred. -/
def OpenGuard.recordDeferred
    (guard : OpenGuard) (state : Elab.Command.State) (command : Syntax)
    : OpenGuard :=
  let env := state.env
  let deferredDeclarations? := do
    let pending ← guard.deferredDeclarations?
    let root ← deferredDeclarationRoot? state.scopes.head! env command
    return pending.push (root, ⟨fun _ => hasUnboundedNameEffects env command⟩)
  { deferredDeclarations? }

/-- Decide whether a standalone open or export can use the quiet parser state. -/
def OpenGuard.canElaborate
    (guard : OpenGuard) (context : Parser.ParserModuleContext) (command : Syntax)
    : Bool :=
  let canResolve (isStable : Array (Name × Thunk Bool) → Bool) :=
    guard.deferredDeclarations?.any
      fun pending =>
        isStable pending && !pending.any fun (_, unbounded) => unbounded.get
  match command with
  | `(open $declaration:openDecl) =>
      commandHandlers context.env command.getKind == [`Lean.Elab.Command.elabOpen]
      && canResolve (fun pending => openResolutionIsStable context pending declaration)
  | `(export $namespaceName ($members*)) =>
      commandHandlers context.env command.getKind == [`Lean.Elab.Command.elabExport]
      && canResolve
          (fun pending => exportResolutionIsStable context pending namespaceName members)
  | _ => false

end LeanFmt.ParserEffects
