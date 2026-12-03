import LeanFmt.Formatter
import LeanFmt.Formatter.LayoutPlan
import LeanFmt.Formatter.OriginalTree
import LeanFmt.Formatter.Rebase
import LeanFmt.Formatter.SourceBoundary

namespace LeanFmt.Tests.LayoutArchitecture

def assertTrue (label : String) (value : Bool) : IO Unit := do
  unless value do
    throw <| IO.userError s!"assertion failed: {label}"

def assertSourceBoundaryFacts : IO Unit := do
  let lineComment := Formatter.SourceBoundary.ofText " -- attached\n  "
  assertTrue "line comments force physical breaks" lineComment.commentForcesBreak
  assertTrue "attached comments do not start on a source line"
    (!lineComment.startsOnNewLine)
  let inlineBlock := Formatter.SourceBoundary.ofText " /- inline -/ "
  assertTrue "single-line block comments do not force breaks"
    (!inlineBlock.commentForcesBreak)
  let multilineBlock := Formatter.SourceBoundary.ofText " /- first\nsecond -/ "
  assertTrue "multiline block comments force breaks" multilineBlock.commentForcesBreak
  let separated := Formatter.SourceBoundary.ofText "\n  -- trailing\n\n  -- leading\n\n  "
  assertTrue "blank-separated comment groups remain explicit"
    separated.hasSeparatedCommentGroups
  assertTrue "boundary records a trailing blank" separated.endsBeforeBlankLine

def assertResolvedLayoutPlan : IO Unit := do
  let application := SyntaxTree.Tree.node .application #[]
  let segment := Formatter.LineBreakRules.Segment.ofTree application
  let plan := Formatter.LayoutPlan.resolve {} segment
  assertTrue "applications resolve to flow mode" plan.isFlow
  assertTrue "resolved plan owns source-break policy" (!plan.preservesSourceBreaks)
  assertTrue "resolved breakpoints stay inside their segment"
    (plan.breakPoints.all
      fun point => segment.start <= point.index && point.index < segment.stop)

  let doLetRec :=
    SyntaxTree.Tree.node (.raw `Lean.Parser.Term.doLetRec)
      #[
        .leaf (SyntaxTree.tokenOfNone .ident Lean.identKind "let rec"),
        .leaf (SyntaxTree.tokenOfNone .ident Lean.identKind "declaration")
      ]
  let doLetRecPlan :=
    Formatter.LayoutPlan.resolve {} (Formatter.LineBreakRules.Segment.ofTree doLetRec)
  assertTrue "do-let-rec preserves its authored structural boundary"
    doLetRecPlan.preservesSourceBreaks
  assertTrue "do-let-rec exposes its boundary without reading source trivia"
    (doLetRecPlan.breakPoints == [{ index := 1, indentLevels := 0 }])
  assertTrue "do-let-rec lets its first declaration reflow under the prefix"
    (doLetRecPlan.isFlow && doLetRecPlan.keepsPrefixWithChildFirstLine 1)
  assertTrue "do-let-rec source preservation does not make every layout mandatory"
    (!doLetRecPlan.isMandatory)

def assertOriginalIslandPolicies : IO Unit := do
  let proof := Formatter.OriginalTree.planForKind .proof
  assertTrue "proof islands retain relative layout"
    (proof.policy.relativeLayout == .retain)
  assertTrue "proof islands use pending structural indentation"
    (proof.policy.pendingIndent == .useWhenAvailable)
  assertTrue "proof islands expose unbreakable physical lines"
    (proof.policy.firstLine == .unbreakable)
  let calcPlan := Formatter.OriginalTree.planForKind .calc
  assertTrue "calc islands delegate their leading boundary"
    (calcPlan.policy.leadingBoundary == .formatStructurally)
  let syntaxChoice := Formatter.OriginalTree.planForKind .syntaxChoice
  assertTrue "ambiguous syntax moves its relative layout with structural indentation"
    (syntaxChoice.policy.relativeLayout == .retain
      && syntaxChoice.policy.pendingIndent == .useWhenAvailable)

def assertRebaseAnchor : IO Unit := do
  let movedRight : Formatter.Rebase.Anchor := { sourceColumn := 4, outputColumn := 8 }
  assertTrue "rebase anchors shift source columns together"
    (movedRight.shiftColumn 10 == 14)
  let movedLeft : Formatter.Rebase.Anchor := { sourceColumn := 8, outputColumn := 4 }
  assertTrue "rebase anchors shift left without underflow" (movedLeft.shiftColumn 2 == 0)

def assertRetainedBreakCacheMatchesTrace : IO Unit := do
  let env ← Formatter.defaultEnvironment
  let payload :=
    (List.range 5).foldl
      (fun nested level =>
        "Json.mkObj [(\"level"
        ++ toString level
        ++ "\", .arr #["
        ++ nested
        ++ "]), (\"enabled\", .bool true)]")
      "Json.mkObj [(\"bound\", (122 : Json)), (\"tag\", .str \"retained payload\")]"
  let source := "open Lean\n\ndef payload : Json := " ++ payload ++ "\n"
  let options : Formatter.Options := { lineWidth := 40 }
  let compact ← SyntaxTree.parseModuleStringWithEnv env source "retained-break-cache.lean"
  let multiline := Formatter.formatModule compact options
  -- The second render encounters the breaks inserted by the first render.
  let prepared ←
    SyntaxTree.parseModuleStringWithEnv env multiline "retained-break-cache.lean"
  let (uncached, _) := Formatter.Debug.formatModuleWithTrace prepared options
  assertTrue "retained-break reuse matches the traced layout"
    (Formatter.formatModule prepared options == uncached)

def run : IO Unit := do
  assertSourceBoundaryFacts
  assertResolvedLayoutPlan
  assertOriginalIslandPolicies
  assertRebaseAnchor
  assertRetainedBreakCacheMatchesTrace

end LeanFmt.Tests.LayoutArchitecture
