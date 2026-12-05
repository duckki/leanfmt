import LeanFmt.Formatter.Renderer
import LeanFmt.Formatter.SpaceRules

namespace LeanFmt
namespace Formatter
namespace Diagnostics

open Lean

inductive DiagnosticKind where
  | compactBangApplication
deriving BEq, Repr

structure Diagnostic where
  kind : DiagnosticKind
  span : SyntaxTree.Span
  message : String
deriving BEq, Repr

structure MissingRuleOccurrence where
  kind : String
  syntaxKind? : Option SyntaxNodeKind
  line : Nat
  treeText : String
deriving BEq, Repr

abbrev LeanFormatterAvailability := ParserLayout.MetadataSource

def LeanFormatterAvailability.description (availability : LeanFormatterAvailability)
    : String :=
  ParserLayout.MetadataSource.description availability

def syntaxNodeKind? : SyntaxTree.NodeKind → Option SyntaxNodeKind
  | .raw kind => some kind
  | .command kind => some kind
  | .tactic kind _ _ _ _ => some kind
  | .letExpression kind _ => some kind
  | _ => none

def leanFormatterAvailability (env : Environment) (kind? : Option SyntaxNodeKind)
    : LeanFormatterAvailability :=
  match kind? with
  | none => .unavailable
  | some kind => ParserLayout.metadataSourceForKind env kind

structure OverflowOccurrence where
  line : Nat
  width : Nat
  text : String
deriving BEq, Repr

inductive FormattingException where
  | codeChanged
  | lineOverflow (occurrence : OverflowOccurrence)
  | missingRule (occurrence : MissingRuleOccurrence)
deriving BEq, Repr

def sourceLexicalTokens (moduleTree : SyntaxTree.Module) : Array SyntaxTree.Token :=
  (moduleTree.tokens.filter
    fun token => SyntaxTree.tokenComesFromSource moduleTree.source token)
  |>.qsort fun left right => left.span.start < right.span.start

def realTokens (moduleTree : SyntaxTree.Module) : List SyntaxTree.Token :=
  (sourceLexicalTokens moduleTree).toList.filter fun token => !token.lexeme.isEmpty

def isApplicationArgumentStart (token : SyntaxTree.Token) : Bool :=
  token.role == .ident || SpaceRules.stringIn token.lexeme ["(", "[", "{", "⟨", "⟪", "."]

def compactBangApplicationDiagnostic (bang head : SyntaxTree.Token) : Diagnostic :=
  {
    kind := .compactBangApplication
    span := { start := bang.span.start, stop := head.span.stop }
    message := "compact `!f a b` is ambiguous; use `! f a b`, `! (f a b)`, or `!f`"
  }

partial def diagnosticsForTokensAux (source : String)
    : List SyntaxTree.Token → List Diagnostic
  | bang :: head :: next :: rest =>
      let restDiagnostics := diagnosticsForTokensAux source (head :: next :: rest)
      let bangHeadTrivia := SyntaxTree.sourceText source bang.span.stop head.span.start
      let headNextTrivia := SyntaxTree.sourceText source head.span.stop next.span.start
      if bang.lexeme == "!"
          && bangHeadTrivia.isEmpty
          && head.role == .ident
          && SpaceRules.hasOnlyHorizontalTrivia headNextTrivia
          && isApplicationArgumentStart next then
        compactBangApplicationDiagnostic bang head :: restDiagnostics
      else
        restDiagnostics
  | _token :: rest => diagnosticsForTokensAux source rest
  | [] => []

def diagnosticsForModule (moduleTree : SyntaxTree.Module) : List Diagnostic :=
  diagnosticsForTokensAux moduleTree.source (realTokens moduleTree)

def missingRuleReportSkipsTree : SyntaxTree.Tree → Bool
  | .node (.raw `Lean.Parser.Term.byTactic') _ => true
  | .node (.raw `choice) _ => false
  | tree => OriginalTree.shouldEmit tree

def missingRuleReportIgnoresTermNotationKindName (kindName : String) : Bool :=
  kindName.startsWith "term"
  || SpaceRules.containsSubstring kindName ".term"
  || kindName.startsWith "«term"
  || SpaceRules.containsSubstring kindName ".«term"

def missingRuleReportIgnoresKindName (kindName : String) : Bool :=
  kindName.startsWith "token."
  || kindName.startsWith "_private."
  || missingRuleReportIgnoresTermNotationKindName kindName
  || kindName.startsWith "«stx"
  || SpaceRules.containsSubstring kindName ".«stx"
  || kindName.startsWith "Lean.Elab.Command.command_"

def treeStart? (tree : SyntaxTree.Tree) : Option String.Pos.Raw :=
  match tree.firstToken? with
  | some token => some token.span.start
  | none => none

def treeSourceText? (source : String) (tree : SyntaxTree.Tree) : Option String := do
  let first ← tree.firstToken?
  let last ← tree.lastToken?
  some <| SyntaxTree.sourceText source first.span.start last.span.stop

private partial def missingRuleOccurrencesWith
    (sourceMap : SyntaxTree.SourcePositionMap)
    (fallbackStart? : Option String.Pos.Raw)
    : SyntaxTree.Tree → List MissingRuleOccurrence
  | .missing => []
  | .leaf _ => []
  | tree@(.node kind children) =>
      if missingRuleReportSkipsTree tree then
        []
      else
        let currentStart? := treeStart? tree <|> fallbackStart?
        let current :=
          match LineBreakRules.ruleFor tree with
          | some _ => []
          | none =>
              let kindName := SyntaxTree.nodeKindName kind
              if missingRuleReportIgnoresKindName kindName then
                []
              else
                [{
                  kind := kindName
                  syntaxKind? := syntaxNodeKind? kind
                  line := currentStart?.map sourceMap.lineNumberAt |>.getD 1
                  treeText := (treeSourceText? sourceMap.source tree).getD ""
                }]
        current
        ++ children.toList.flatMap (missingRuleOccurrencesWith sourceMap currentStart?)

def missingRuleOccurrences
    (source : String) (fallbackStart? : Option String.Pos.Raw)
    (tree : SyntaxTree.Tree)
    : List MissingRuleOccurrence :=
  missingRuleOccurrencesWith (SyntaxTree.SourcePositionMap.ofString source)
    fallbackStart? tree

def missingRuleOccurrencesForModule (moduleTree : SyntaxTree.Module)
    : List MissingRuleOccurrence :=
  if moduleTree.containsNonSourceLexemes then
    []
  else
    missingRuleOccurrencesWith
      (SyntaxTree.SourcePositionMap.ofString moduleTree.source) none moduleTree.tree

def treeSpan? (tree : SyntaxTree.Tree) : Option SyntaxTree.Span := do
  let first ← tree.firstToken?
  let last ← tree.lastToken?
  some { start := first.span.start, stop := last.span.stop }

inductive PreservationFragment where
  | code (text : String)
  | comment (text normalizedIndent : String)
  | space
deriving Repr

instance : BEq PreservationFragment where
  beq
    | .code before, .code after => before == after
    | .comment before beforeNormalized, .comment after afterNormalized =>
        before == after || beforeNormalized == afterNormalized
    | .space, .space => true
    | _, _ => false

structure PreservationFragmentMismatch where
  index : Nat
  before? : Option PreservationFragment
  after? : Option PreservationFragment
deriving Repr

partial def firstPreservationFragmentMismatch?
    (before after : List PreservationFragment) (index : Nat := 0)
    : Option PreservationFragmentMismatch :=
  match before, after with
  | [], [] => none
  | beforeHead :: beforeTail, afterHead :: afterTail =>
      if beforeHead == afterHead then
        firstPreservationFragmentMismatch? beforeTail afterTail (index + 1)
      else
        some { index, before? := some beforeHead, after? := some afterHead }
  | beforeHead :: _, [] =>
      some { index, before? := some beforeHead, after? := none }
  | [], afterHead :: _ =>
      some { index, before? := none, after? := some afterHead }

/-- A syntax-tree representation that omits source positions and other source metadata. -/
inductive SyntaxSignature where
  | missing
  | atom (value : String)
  | ident (rawValue : String) (value : Name)
  | node (kind : SyntaxNodeKind) (children : Array SyntaxSignature)
deriving BEq, Inhabited, Repr

def SyntaxSignature.isEmptyNull : SyntaxSignature → Bool
  | .node `null children => children.isEmpty
  | _ => false

-- Lean's doIf parser packs same-line else-if clauses. Its elaborator nests
-- them in single-statement else sequences; preserve every other sequence intact.
private def doIfTailSignature? (fallback : SyntaxSignature)
    : List SyntaxSignature → Option SyntaxSignature
  | [] => some fallback
  | .node `group
      #[
        .node `group #[elseToken@(.atom "else"), ifToken@(.atom "if")],
        condition,
        thenToken@(.atom "then"),
        body
      ]
    :: rest => do
      let tail ← doIfTailSignature? fallback rest
      let nested :=
        SyntaxSignature.node `Lean.Parser.Term.doIf
          (#[ifToken, condition, thenToken, body, tail].filter
            (fun child => !child.isEmptyNull))
      some
      <| .node `null
          #[
            elseToken,
            .node `Lean.Parser.Term.doSeqIndent
              #[
                .node `null #[.node `Lean.Parser.Term.doSeqItem #[nested]]
              ]
          ]
  | _ => none

private def doIfSignature? (children : Array SyntaxSignature)
    : Option SyntaxSignature := do
  let #[
    ifToken@(.atom "if"),
    condition,
    thenToken@(.atom "then"),
    body,
    .node `null continuations,
    fallback
  ] := children | none
  let tail ← doIfTailSignature? fallback continuations.toList
  some
  <| .node `Lean.Parser.Term.doIf
      (#[ifToken, condition, thenToken, body, tail].filter
        (fun child => !child.isEmptyNull))

private partial def syntaxSignatureWith (normalizeDo : Bool) : Syntax → SyntaxSignature
  | .missing => .missing
  | .atom _ value => .atom value
  | .ident _ rawValue value _ => .ident rawValue.toString value
  | stx@(.node _ kind children) =>
      if SyntaxTree.isSyntaxCommentKind kind then
        .node kind #[]
      else
        let normalizeDo :=
          normalizeDo && !stx.isQuot && kind != `Lean.Parser.Tactic.quotSeq
        let children := children.map (syntaxSignatureWith normalizeDo)
        let conditional? :=
          if normalizeDo && kind == `Lean.Parser.Term.doIf then
            doIfSignature? children
          else
            none
        conditional?.getD (.node kind <| children.filter fun child => !child.isEmptyNull)

/-- Erase source metadata and normalize packed do continuations outside quotations. -/
def syntaxSignature (stx : Syntax) : SyntaxSignature :=
  syntaxSignatureWith true stx

partial def takeLineCommentAux (reversed : List Char) : List Char → List Char × List Char
  | [] => (reversed.reverse, [])
  | chars@('\n' :: _) => (reversed.reverse, chars)
  | chars@('\r' :: _) => (reversed.reverse, chars)
  | char :: rest => takeLineCommentAux (char :: reversed) rest

partial def takeBlockCommentAux (depth : Nat) (reversed : List Char)
    : List Char → List Char × List Char
  | [] => (reversed.reverse, [])
  | '/' :: '-' :: rest =>
      takeBlockCommentAux (depth + 1) ('-' :: '/' :: reversed) rest
  | '-' :: '/' :: rest =>
      let reversed := '/' :: '-' :: reversed
      if depth == 1 then
        (reversed.reverse, rest)
      else
        takeBlockCommentAux (depth - 1) reversed rest
  | char :: rest => takeBlockCommentAux depth (char :: reversed) rest

def normalizeBlockCommentIndent
    (openingColumn : Nat) (startsInline : Bool) (comment : String)
    : String :=
  match (SpaceRules.normalizeLineEndings comment).splitOn "\n" with
  | [] | [_] => comment
  | first :: rest =>
      let continuationBase :=
        if startsInline then
          OriginalTree.sourceContinuationIndent? comment |>.getD openingColumn
        else
          openingColumn
      let normalizedRest :=
        rest.map
          fun line =>
            if line.isEmpty then
              ""
            else
              let stripped := SpaceRules.stripLeadingHorizontalWhitespace line
              let indentation := line.length - stripped.length
              let relativeIndent := Int.ofNat indentation - Int.ofNat continuationBase
              s!"{relativeIndent}:{stripped}"
      String.intercalate "\n" (first :: normalizedRest)

def normalizeSyntaxCommentIndent (comment : String) : String :=
  match (SpaceRules.normalizeLineEndings comment).splitOn "\n" with
  | [] | [_] => comment
  | first :: rest =>
      let continuationIndent? := OriginalTree.sourceContinuationIndent? comment
      let normalizedRest :=
        rest.map
          fun line =>
            if line.isEmpty then
              ""
            else
              let stripped := SpaceRules.stripLeadingHorizontalWhitespace line
              let indentation := line.length - stripped.length
              let relativeIndent := indentation - continuationIndent?.getD indentation
              s!"{relativeIndent}:{stripped}"
      String.intercalate "\n" (first :: normalizedRest)

def preservationComment (openingColumn : Nat) (startsInline : Bool) (comment : String)
    : PreservationFragment :=
  if comment.startsWith "/-" then
    .comment comment (normalizeBlockCommentIndent openingColumn startsInline comment)
  else
    .comment comment comment

def preservationSyntaxComment (comment : String) : PreservationFragment :=
  .comment comment (normalizeSyntaxCommentIndent comment)

def columnAfterText (column : Nat) (text : String) : Nat :=
  text.toList.foldl
    (fun column char =>
      if char == '\n' || char == '\r' then 0 else column + 1)
    column

partial def commentFragmentsAux
    (column : Nat) (lineHasContent : Bool) (reversed : List PreservationFragment)
    : List Char → List PreservationFragment
  | [] => reversed.reverse
  | '-' :: '-' :: rest =>
      let (comment, rest) := takeLineCommentAux ['-', '-'] rest
      let comment := String.ofList comment
      commentFragmentsAux
        (columnAfterText column comment)
        true
        (preservationComment column lineHasContent comment :: reversed) rest
  | '/' :: '-' :: rest =>
      let (comment, rest) := takeBlockCommentAux 1 ['-', '/'] rest
      let comment := String.ofList comment
      commentFragmentsAux
        (columnAfterText column comment)
        true
        (preservationComment column lineHasContent comment :: reversed) rest
  | char :: rest =>
      let column := if char == '\n' || char == '\r' then 0 else column + 1
      let lineHasContent :=
        if char == '\n' || char == '\r' then
          false
        else
          lineHasContent || (char != ' ' && char != '\t')
      commentFragmentsAux column lineHasContent reversed rest

def commentFragments (trivia : String) (startColumn : Nat := 0)
    : List PreservationFragment :=
  commentFragmentsAux startColumn (startColumn > 0) [] trivia.toList

def commentSpanForToken? (spans : List SyntaxTree.Span) (token : SyntaxTree.Token)
    : Option SyntaxTree.Span :=
  spans.find? fun span => span.start <= token.span.start && token.span.stop <= span.stop

def preservationFragments (moduleTree : SyntaxTree.Module) : List PreservationFragment :=
  let tokens := (sourceLexicalTokens moduleTree).toList
  let syntaxCommentSpans := moduleTree.tree.syntaxCommentSpans
  let orderedComments :=
    (syntaxCommentSpans.zip (syntaxCommentSpans.drop 1)).all
      fun (previous, next) => previous.stop <= next.start
  let (fragments, consumedUntil, consumedColumn, _) :=
    tokens.foldl
      (fun (fragments, consumedUntil, consumedColumn, commentSpans) token =>
        if token.span.stop <= consumedUntil then
          (fragments, consumedUntil, consumedColumn, commentSpans)
        else
          -- Unconsumed token ends advance monotonically, so expired spans cannot match again.
          let commentSpans :=
            if orderedComments then
              commentSpans.dropWhile (fun span => span.stop < token.span.stop)
            else
              commentSpans
          let commentSpan? :=
            if orderedComments then
              commentSpanForToken? (commentSpans.take 1) token
            else
              commentSpanForToken? commentSpans token
          match commentSpan? with
          | some span =>
              let leadingText :=
                if consumedUntil < span.start then
                  SyntaxTree.sourceText moduleTree.source consumedUntil span.start
                else
                  ""
              let leading := commentFragments leadingText consumedColumn
              let commentColumn := columnAfterText consumedColumn leadingText
              let commentText :=
                SyntaxTree.sourceText moduleTree.source span.start span.stop
              let fragments :=
                (leading.foldl (fun fragments fragment => fragments.push fragment)
                    fragments)
                  |>.push
                <| preservationSyntaxComment commentText
              (
                fragments,
                span.stop,
                columnAfterText commentColumn commentText,
                commentSpans
              )
          | none =>
              let leadingText :=
                if consumedUntil < token.span.start then
                  SyntaxTree.sourceText moduleTree.source consumedUntil token.span.start
                else
                  ""
              let leading := commentFragments leadingText consumedColumn
              let fragments :=
                leading.foldl (fun fragments fragment => fragments.push fragment)
                  fragments
              let fragments :=
                if token.lexeme.isEmpty then
                  fragments
                else
                  fragments.push (.code token.lexeme)
              let tokenColumn := columnAfterText consumedColumn leadingText
              (
                fragments,
                token.span.stop,
                columnAfterText tokenColumn token.lexeme,
                commentSpans
              ))
      (#[], 0, 0, syntaxCommentSpans)
  let trailingSource :=
    SyntaxTree.sourceText moduleTree.source consumedUntil moduleTree.source.endPos.offset
  (fragments.toList ++ commentFragments trailingSource consumedColumn).intersperse .space

/-- Checks whether two modules have the same parsed syntax after discarding source metadata. -/
def preservesSyntaxIgnoringSourceInfo (before after : SyntaxTree.Module) : Bool :=
  syntaxSignature before.rawSyntax == syntaxSignature after.rawSyntax

def preservesCodeIgnoringWhitespace (before after : SyntaxTree.Module) : Bool :=
  preservationFragments before == preservationFragments after
  && preservesSyntaxIgnoringSourceInfo before after

def positionAfter (position : String.Pos.Raw) (text : String) : String.Pos.Raw :=
  String.Pos.Raw.mk (position.byteIdx + text.endPos.offset.byteIdx)

partial def preservedOriginalSpans : SyntaxTree.Tree → List SyntaxTree.Span
  | .missing | .leaf _ => []
  | tree@(.node _ children) =>
      if OriginalTree.shouldEmit tree then
        treeSpan? tree |>.toList
      else
        children.toList.flatMap preservedOriginalSpans

partial def unbreakableOriginalSpans : SyntaxTree.Tree → List SyntaxTree.Span
  | .missing | .leaf _ => []
  | tree@(.node _ children) =>
      if (OriginalTree.plan? tree).any
          fun plan => plan.policy.firstLine == .unbreakable then
        treeSpan? tree |>.toList
      else
        children.toList.flatMap unbreakableOriginalSpans

def tokenIntersects (start stop : String.Pos.Raw) (token : SyntaxTree.Token) : Bool :=
  token.span.start < stop && start < token.span.stop

def isAtomicTree (tree : SyntaxTree.Tree) : Bool :=
  match LineBreakRules.ruleFor tree with
  | some rule => rule.atomic
  | none => false

def atomicTreeSpan? (tree : SyntaxTree.Tree) : Option SyntaxTree.Span :=
  if isAtomicTree tree then
    treeSpan? tree
  else
    match tree.tokens.toList.filter fun token => !token.lexeme.isEmpty with
    | [token] => some token.span
    | _ => none

def atomicWithCommaSpan? (atomicTree commaTree : SyntaxTree.Tree)
    : Option SyntaxTree.Span := do
  let .leaf comma := commaTree | none
  if comma.lexeme != "," then
    none
  else
    let atomicSpan ← atomicTreeSpan? atomicTree
    some { start := atomicSpan.start, stop := comma.span.stop }

def atomicWithCommaSpans : List SyntaxTree.Tree → List SyntaxTree.Span
  | atomicTree :: commaTree :: rest =>
      let current := atomicWithCommaSpan? atomicTree commaTree |>.toList
      current ++ atomicWithCommaSpans (commaTree :: rest)
  | _ => []

def attachedSuffixApplicationHeadSpan? : SyntaxTree.Tree → Option SyntaxTree.Span
  | tree@(.node .suffixGroup children) => do
      if children.any SyntaxTree.Tree.isProofBodyEnvelope then
        none
      let application ←
        children.findSomeRev?
          fun child =>
            match child with
            | .node .application _ => some child
            | _ => none
      let .node .application applicationChildren := application | none
      let head ← applicationChildren.find? fun child => child.firstToken?.isSome
      let first ← tree.firstToken?
      let last ← head.lastToken?
      some { start := first.span.start, stop := last.span.stop }
  | .node .application children => do
      let head ← children.find? fun child => child.firstToken?.isSome
      let .node .suffixGroup suffixChildren := head | none
      if suffixChildren.any SyntaxTree.Tree.isProofBodyEnvelope then
        none
      else
        treeSpan? head
  | _ => none

partial def attachedSuffixApplicationHeadSpans : SyntaxTree.Tree → List SyntaxTree.Span
  | .missing | .leaf _ => []
  | tree@(.node _ children) =>
      (attachedSuffixApplicationHeadSpan? tree).toList
      ++ children.toList.flatMap attachedSuffixApplicationHeadSpans

partial def indivisibleOverflowSpans : SyntaxTree.Tree → List SyntaxTree.Span
  | .missing | .leaf _ => []
  | tree@(.node _ children) =>
      let current :=
        if isAtomicTree tree then
          treeSpan? tree |>.toList
        else
          []
      current
      ++ (attachedSuffixApplicationHeadSpan? tree).toList
      ++ atomicWithCommaSpans children.toList
      ++ children.toList.flatMap indivisibleOverflowSpans

def spanCovers (start stop : String.Pos.Raw) (span : SyntaxTree.Span) : Bool :=
  span.start <= start && stop <= span.stop

def excludedOverflowLineEnders : List String :=
  [")", "]", "}", "⟩", "⟫", ",", ";", ":="]

def tokensAreAdjacentAfter (position : String.Pos.Raw) : List SyntaxTree.Token → Bool
  | [] => true
  | token :: rest =>
      token.span.start == position && tokensAreAdjacentAfter token.span.stop rest

def excludedLineEndersFollowSpan
    (position : String.Pos.Raw) (tokens : List SyntaxTree.Token)
    : Bool :=
  if tokensAreAdjacentAfter position tokens then
    true
  else
    match tokens.getLast? with
    | some token =>
        token.lexeme == ":=" && tokensAreAdjacentAfter position tokens.dropLast
    | none => false

private def lowerBound (size : Nat) (reached : Nat → Bool) : Nat :=
  Id.run do
    let mut low := 0
    let mut high := size
    while low < high do
      let middle := low + (high - low) / 2
      if reached middle then
        high := middle
      else
        low := middle + 1
    return low

private def tokenStartLowerBound (tokens : Array SyntaxTree.Token)
    (position : String.Pos.Raw)
    : Nat :=
  lowerBound tokens.size fun index => tokens[index]?.any (position <= ·.span.start)

private structure OverflowTokenIndex where
  tokens : Array SyntaxTree.Token
  farthestStops : Array String.Pos.Raw

private def OverflowTokenIndex.ofModule (moduleTree : SyntaxTree.Module)
    : OverflowTokenIndex :=
  let tokens := (realTokens moduleTree).toArray
  -- A token that starts earlier can still intersect the line, even through another token.
  let (farthestStops, _) :=
    tokens.foldl
      (fun (stops, previous) token =>
        let stop := max previous token.span.stop
        (stops.push stop, stop))
      (#[], 0)
  { tokens, farthestStops }

private def OverflowTokenIndex.intersecting (index : OverflowTokenIndex)
    (start stop : String.Pos.Raw)
    (maxCandidates? : Option Nat := none)
    : List (SyntaxTree.Token × Nat) :=
  Id.run do
    let first :=
      lowerBound index.tokens.size fun i => index.farthestStops[i]?.any (start < ·)
    let pastLast := tokenStartLowerBound index.tokens stop
    if maxCandidates?.any (fun limit => limit < pastLast - first) then
      return []
    let mut result := []
    for i in [first:pastLast] do
      if let some token := index.tokens[i]? then
        if tokenIntersects start stop token then
          result := (token, i) :: result
    return result.reverse

private structure OverflowLineEnders where
  tokens : List SyntaxTree.Token := []
  precedingStart? : Option String.Pos.Raw := none

private def overflowLineEnders (tokens : Array SyntaxTree.Token)
    (contentStop : String.Pos.Raw)
    : OverflowLineEnders :=
  Id.run do
    let mut index := tokenStartLowerBound tokens contentStop
    let some last := if index == 0 then none else tokens[index - 1]? | return {}
    if last.span.stop < contentStop then
      return {}
    let mut suffix := []
    while index > 0 do
      let some token := tokens[index - 1]? | break
      if !excludedOverflowLineEnders.contains token.lexeme then
        return { tokens := suffix, precedingStart? := some token.span.start }
      suffix := token :: suffix
      index := index - 1
    return { tokens := suffix }

private def spanWithLineEndersCovers
    (lineEnders : OverflowLineEnders)
    (overflowStart contentStop : String.Pos.Raw)
    (span : SyntaxTree.Span)
    : Bool :=
  if overflowStart < span.start || contentStop <= span.stop then
    spanCovers overflowStart contentStop span
  else if lineEnders.precedingStart?.any (span.stop <= ·) then
    false
  else
    let suffix := lineEnders.tokens.dropWhile (fun token => token.span.start < span.stop)
    !suffix.isEmpty && excludedLineEndersFollowSpan span.stop suffix

private def overflowIsExempt
    (suffixTokens : List SyntaxTree.Token)
    (lineEnders : OverflowLineEnders)
    (indivisibleSpans : List SyntaxTree.Span)
    (allowMovableLayoutExemptions : Bool)
    (lineWidth contentWidth : Nat)
    (overflowStart contentStop : String.Pos.Raw)
    : Bool :=
  let indivisibleSpans :=
    indivisibleSpans.filter
      fun span =>
        span.start <= overflowStart
  let unbreakableTokenSpans :=
    suffixTokens.filter (fun token => lineWidth < token.lexeme.length) |>.map (·.span)
  let isolatedTokenSpans :=
    match suffixTokens with
    | first :: _ =>
        let suffixWidth :=
          suffixTokens.foldl (fun width token => width + token.lexeme.length) 0
        if suffixWidth == contentWidth then [first.span] else []
    | [] => []
  let movableSpans :=
    if allowMovableLayoutExemptions then
      indivisibleSpans ++ isolatedTokenSpans
    else
      []
  let atomicSpans := movableSpans ++ unbreakableTokenSpans
  if atomicSpans.any (spanWithLineEndersCovers lineEnders overflowStart contentStop) then
    true
  else
    suffixTokens.isEmpty && lineWidth < contentWidth

private partial def typeAnnotationColons (tree : SyntaxTree.Tree)
    (positions : Std.HashSet Nat := {})
    : Std.HashSet Nat :=
  match tree with
  | .node kind children =>
      let colon? (child : SyntaxTree.Tree) := child.singleToken?.filter (·.lexeme == ":")
      let colon : Option SyntaxTree.Token :=
        match kind with
        | .raw `Lean.Parser.Term.typeSpec | .raw `Lean.Parser.Term.typeAscription =>
            children.findSome? colon?
        | .raw `Lean.Parser.Term.explicitBinder
        | .raw `Lean.Parser.Term.implicitBinder
        | .raw `Lean.Parser.Term.strictImplicitBinder
        | .raw `Lean.Parser.Term.instBinder =>
            children.findSome?
              fun
              | SyntaxTree.Tree.node (.raw `null) parts => parts.findSome? colon?
              | _ => none
        | _ => none
      let positions :=
        colon.map (fun token => positions.insert token.span.start.byteIdx)
        |>.getD positions
      children.foldl (fun positions child => typeAnnotationColons child positions)
        positions
  | _ => positions

private def hasOnlyHorizontalWhitespaceBetween (source : String)
    (start stop : String.Pos.Raw)
    : Bool :=
  (SyntaxTree.sourceText source start stop).all SpaceRules.isHorizontalWhitespace

private partial def declarationSuffixPositions (syntaxTree : Syntax)
    (positions : Std.HashSet Nat := {})
    : Std.HashSet Nat :=
  match syntaxTree with
  | .node _ kind children =>
      let positions :=
        if kind == `Lean.Parser.Command.declValSimple then
          let insertTokenPosition (positions : Std.HashSet Nat) (token : Syntax) :=
            token.getPos?.map (fun position => positions.insert position.byteIdx)
            |>.getD positions
          let positions := insertTokenPosition positions syntaxTree[0]
          if syntaxTree[1].isOfKind `Lean.Parser.Term.byTactic then
            insertTokenPosition positions syntaxTree[1][0]
          else
            positions
        else
          positions
      children.foldl (fun positions child => declarationSuffixPositions child positions)
        positions
  | _ => positions

private def isOverlongDeclarationProofLine (source : String)
    (tokenIndex : OverflowTokenIndex) (lineWidth : Nat)
    (declarationSuffixes : Thunk (Std.HashSet Nat))
    (lineStart contentStop : String.Pos.Raw)
    : Bool :=
  let horizontal := hasOnlyHorizontalWhitespaceBetween source
  match tokenIndex.intersecting lineStart contentStop with
  | (name, _) :: suffix =>
      let (closers, rest) :=
        suffix.span
          fun (token, _) =>
            SpaceRules.isDelimiterCloserToken token.lexeme
            && excludedOverflowLineEnders.contains token.lexeme
      match rest with
      | [(assignment, _), (byKeyword, _)] =>
          let last := (closers.getLast?.map (·.1)).getD name
          name.role == .ident
          && lineWidth < name.lexeme.length
          && horizontal lineStart name.span.start
          && tokensAreAdjacentAfter name.span.stop (closers.map (·.1))
          && assignment.lexeme == ":="
          && horizontal last.span.stop assignment.span.start
          && byKeyword.lexeme == "by"
          && horizontal assignment.span.stop byKeyword.span.start
          && byKeyword.span.stop == contentStop
          && declarationSuffixes.get.contains byKeyword.span.start.byteIdx
      | _ => false
  | [] => false

private partial def parenthesizedInfixOperators (tree : SyntaxTree.Tree)
    (positions : Std.HashSet Nat := {})
    : Std.HashSet Nat :=
  match tree with
  | .node kind children =>
      Id.run do
        let record (positions : Std.HashSet Nat) (index : Nat) :=
          if (children[index + 1]?.bind SyntaxTree.Tree.firstToken?).any
              (·.lexeme == "(") then
            match children[index]?.bind SyntaxTree.Tree.singleToken? with
            | some operator => positions.insert operator.span.start.byteIdx
            | none => positions
          else
            positions
        let mut positions := positions
        match kind with
        | .infixChain `«term_<|_» => pure ()
        | .infixChain _ =>
            for index in [:children.size / 2] do
              positions := record positions (2 * index + 1)
        | .lowPriorityInfixRhs =>
            positions := record positions 0
        | _ => pure ()
        return children.foldl
          (fun positions child => parenthesizedInfixOperators child positions) positions
  | _ => positions

private partial def conditionalInfixOperators (tree : SyntaxTree.Tree)
    (positions : Std.HashSet Nat := {})
    : Std.HashSet Nat :=
  match tree with
  | .node _ children =>
      let positions :=
        (LineBreakRules.ifConditionIdentifierOperator? tree).map
          (fun token => positions.insert token.span.start.byteIdx)
        |>.getD positions
      children.foldl (fun positions child => conditionalInfixOperators child positions)
        positions
  | _ => positions

private def isSingleIdentifierHeadLine (source : String) (tokenIndex : OverflowTokenIndex)
    (typeColons parenthesizedOperators conditionOperators declarationSuffixes
      : Thunk (Std.HashSet Nat))
    (lineStart overflowStart contentStop : String.Pos.Raw)
    : Bool :=
  let horizontal := hasOnlyHorizontalWhitespaceBetween source
  let identifierAfter :=
    fun (previous name : SyntaxTree.Token) =>
      name.role == .ident && horizontal previous.span.stop name.span.start
  let endsWithIdentifier :=
    fun previous name => identifierAfter previous name && name.span.stop == contentStop
  match tokenIndex.intersecting lineStart contentStop (some 3) with
  | (marker, _) :: rest =>
      let isTypeColon (_ : Unit) :=
        marker.lexeme == ":" && typeColons.get.contains marker.span.start.byteIdx
      lineStart <= marker.span.start
      && horizontal lineStart marker.span.start
      && (match rest with
          | [(name, _)] =>
              endsWithIdentifier marker name
              && (isTypeColon ()
                  || (marker.role == .atom
                      && conditionOperators.get.contains marker.span.start.byteIdx))
          | [(first, _), (last, _)] =>
              if first.lexeme == "(" then
                horizontal marker.span.stop first.span.start
                && endsWithIdentifier first last
                && (isTypeColon ()
                    || parenthesizedOperators.get.contains marker.span.start.byteIdx)
              else
                marker.lexeme == ":"
                && last.lexeme == ":="
                && last.span.stop == contentStop
                && identifierAfter marker first
                && overflowStart < first.span.stop
                && horizontal first.span.stop last.span.start
                && isTypeColon ()
                && declarationSuffixes.get.contains last.span.start.byteIdx
          | _ => false)
  | _ => false

private partial def namespaceCommandKeywords (tree : SyntaxTree.Tree)
    (positions : Std.HashSet Nat := {})
    : Std.HashSet Nat :=
  match tree with
  | .node kind children =>
      let positions :=
        match syntaxNodeKind? kind with
        | some `Lean.Parser.Command.open
        | some `Lean.Parser.Command.export
        | some `Lean.Parser.Term.open
        | some `Lean.Parser.Tactic.open =>
            match tree.firstToken? with
            | some keyword => positions.insert keyword.span.start.byteIdx
            | none => positions
        | _ => positions
      children.foldl (fun positions child => namespaceCommandKeywords child positions)
        positions
  | _ => positions

private def isNamespaceHeadLine (source : String) (tokenIndex : OverflowTokenIndex)
    (keywords : Thunk (Std.HashSet Nat)) (lineStart contentStop : String.Pos.Raw)
    : Bool :=
  let horizontal := hasOnlyHorizontalWhitespaceBetween source
  match tokenIndex.intersecting lineStart contentStop with
  | (keyword, _) :: (name, _) :: rest =>
      (keyword.lexeme == "open" || keyword.lexeme == "export")
      && name.role == .ident
      && horizontal lineStart keyword.span.start
      && horizontal keyword.span.stop name.span.start
      && (match rest with
          | [] => name.span.stop == contentStop
          | [(left, _)] =>
              left.lexeme == "("
              && left.span.stop == contentStop
              && horizontal name.span.stop left.span.start
          | _ => false)
      && keywords.get.contains keyword.span.start.byteIdx
  | _ => false

private def overflowOccurrencesWith
    (moduleTree : SyntaxTree.Module) (tokenIndex : OverflowTokenIndex) (options : Options)
    (allowMovableLayoutExemptions : Bool)
    : List OverflowOccurrence :=
  let indivisibleSpans :=
    if allowMovableLayoutExemptions then
      preservedOriginalSpans moduleTree.tree ++ indivisibleOverflowSpans moduleTree.tree
    else
      []
  let typeColons := Thunk.mk fun _ => typeAnnotationColons moduleTree.tree
  let parenthesizedOperators :=
    Thunk.mk fun _ => parenthesizedInfixOperators moduleTree.tree
  let conditionOperators := Thunk.mk fun _ => conditionalInfixOperators moduleTree.tree
  let namespaceKeywords := Thunk.mk fun _ => namespaceCommandKeywords moduleTree.tree
  let declarationSuffixes :=
    Thunk.mk fun _ => declarationSuffixPositions moduleTree.rawSyntax
  let rec loop (lineNumber : Nat) (lineStart : String.Pos.Raw)
      : List String → List OverflowOccurrence
    | [] => []
    | line :: rest =>
        let nextLineStart := positionAfter lineStart (line ++ "\n")
        let remaining := loop (lineNumber + 1) nextLineStart rest
        let overflowStart :=
          positionAfter lineStart (line.take options.lineWidth).toString
        let trimmedEnd := line.trimAsciiEnd
        let contentStop := positionAfter lineStart trimmedEnd.toString
        let contentWidth :=
          line.toList.dropWhile (fun char => char == ' ' || char == '\t') |>.length
        let content := line.trimAsciiStart
        if options.lineWidth < line.length
            && !(isSingleIdentifierHeadLine moduleTree.source tokenIndex typeColons
                  parenthesizedOperators conditionOperators declarationSuffixes
                  lineStart overflowStart contentStop)
            && !((content.startsWith "open" || content.startsWith "export")
                  && isNamespaceHeadLine moduleTree.source tokenIndex namespaceKeywords
                      lineStart contentStop)
            && !(trimmedEnd.endsWith "by"
                  && isOverlongDeclarationProofLine moduleTree.source tokenIndex
                      options.lineWidth declarationSuffixes lineStart contentStop)
            && !overflowIsExempt
                  ((tokenIndex.intersecting overflowStart contentStop).map (·.1))
                  (overflowLineEnders tokenIndex.tokens contentStop) indivisibleSpans
                  allowMovableLayoutExemptions options.lineWidth contentWidth
                  overflowStart contentStop then
          { line := lineNumber, width := line.length, text := line } :: remaining
        else
          remaining
  loop 1 0 (moduleTree.source.splitOn "\n")

def overflowOccurrences (moduleTree : SyntaxTree.Module) (options : Options := {})
    : List OverflowOccurrence :=
  overflowOccurrencesWith moduleTree (OverflowTokenIndex.ofModule moduleTree) options true

def lineTextAtToken? (sourceMap : SyntaxTree.SourcePositionMap) (token : SyntaxTree.Token)
    : Option String :=
  let lineNumber := sourceMap.lineNumberAt token.span.start
  let fileMap := sourceMap.fileMap
  let line :=
    SyntaxTree.sourceText sourceMap.source
      (fileMap.lineStart lineNumber) (fileMap.lineStart (lineNumber + 1))
  (SpaceRules.normalizeLineEndings line).splitOn "\n" |>.head?

def lineWidthAtToken?
    (sourceMap : SyntaxTree.SourcePositionMap) (token : SyntaxTree.Token)
    : Option Nat :=
  (lineTextAtToken? sourceMap token).map (·.length)

private def isolatedOverflowTokenIndex? (sourceMap : SyntaxTree.SourcePositionMap)
    (lineTokens : List (SyntaxTree.Token × Nat)) (occurrence : OverflowOccurrence)
    : Option Nat :=
  let text := occurrence.text.trimAscii
  let matching :=
    lineTokens.filter
      fun (token, _) =>
        token.lexeme == text && sourceMap.lineNumberAt token.span.start == occurrence.line
  match matching with
  | [(_, index)] => some index
  | _ => none

private def isolatedTokenSourceLineOverflowed
    (sourceMap formattedMap : SyntaxTree.SourcePositionMap)
    (sourceTokens : Array SyntaxTree.Token) (lineTokens : List (SyntaxTree.Token × Nat))
    (occurrence : OverflowOccurrence) (lineWidth : Nat)
    : Bool :=
  match isolatedOverflowTokenIndex? formattedMap lineTokens occurrence with
  | none => false
  | some index =>
      match sourceTokens[index]? with
      | none => false
      | some sourceToken =>
          lineWidthAtToken? sourceMap sourceToken |>.any (lineWidth < ·)

private def overflowContainedInUnbreakableLineHead
    (formattedMap : SyntaxTree.SourcePositionMap)
    (lineTokens : List (SyntaxTree.Token × Nat))
    (atomicSpans : List SyntaxTree.Span)
    (lineEnders : OverflowLineEnders)
    (occurrence : OverflowOccurrence) (lineWidth : Nat)
    : Bool :=
  let lineStart := formattedMap.fileMap.lineStart occurrence.line
  let indentation :=
    (occurrence.text.takeWhile SpaceRules.isHorizontalWhitespace).toString
  let contentStart := positionAfter lineStart indentation
  let overflowStart := positionAfter lineStart (occurrence.text.take lineWidth).toString
  let contentStop := positionAfter lineStart occurrence.text.trimAsciiEnd.toString
  let lineHeadCoversOverflow (span : SyntaxTree.Span) :=
    span.start == contentStart
    && spanWithLineEndersCovers lineEnders overflowStart contentStop span
  atomicSpans.any lineHeadCoversOverflow
  || match lineTokens.filterMap
            (fun (token, _) =>
              if tokenIntersects overflowStart contentStop token then
                some token
              else
                none) with
      | [token] =>
          contentStop <= token.span.stop
          && (indentation.length + token.lexeme.length > lineWidth
              || (let leading :=
                    SyntaxTree.sourceText formattedMap.source contentStart
                      token.span.start
                  leading.toList.all
                    fun char =>
                      char == '('
                      || char == '['
                      || char == '{'
                      || char == '⟨'
                      || char == '⟪'))
      | token :: _ =>
          indentation.length + token.lexeme.length > lineWidth
          && lineHeadCoversOverflow token.span
      | [] => false

def sourceCommentLineTexts (moduleTree : SyntaxTree.Module) : List String :=
  (preservationFragments moduleTree).flatMap
    fun
    | .comment text _ =>
        (SpaceRules.normalizeLineEndings text).splitOn "\n"
        |>.map (·.trimAscii.toString)
        |>.filter fun line => !line.isEmpty
    | _ => []

private def commentOnlyOverflowMatchesSource
    (formattedMap : SyntaxTree.SourcePositionMap)
    (lineTokens : List (SyntaxTree.Token × Nat))
    (formattedSyntaxCommentSpans : List SyntaxTree.Span)
    (sourceCommentLineTexts : List String)
    (occurrence : OverflowOccurrence)
    : Bool :=
  let lineStart := formattedMap.fileMap.lineStart occurrence.line
  let contentStart :=
    positionAfter lineStart
      (occurrence.text.takeWhile SpaceRules.isHorizontalWhitespace).toString
  let contentStop := positionAfter lineStart occurrence.text.trimAsciiEnd.toString
  (!lineTokens.any (fun (token, _) => tokenIntersects lineStart contentStop token)
    || formattedSyntaxCommentSpans.any (spanCovers contentStart contentStop))
  && sourceCommentLineTexts.contains occurrence.text.trimAscii.toString

private def atomicSyntaxSourceLineOverflowed
    (sourceMap formattedMap : SyntaxTree.SourcePositionMap)
    (sourceTokens : Array SyntaxTree.Token) (lineTokens : List (SyntaxTree.Token × Nat))
    (formattedAtomicSpans : List SyntaxTree.Span)
    (lineEnders : OverflowLineEnders)
    (occurrence : OverflowOccurrence) (lineWidth : Nat)
    : Bool :=
  let lineStart := formattedMap.fileMap.lineStart occurrence.line
  let overflowStart := positionAfter lineStart (occurrence.text.take lineWidth).toString
  let contentStop := positionAfter lineStart occurrence.text.trimAsciiEnd.toString
  let span? :=
    formattedAtomicSpans.find?
      (spanWithLineEndersCovers lineEnders overflowStart contentStop)
  match span? with
  | none => false
  | some span =>
      let indexes :=
        lineTokens.filterMap
          fun (token, index) =>
            if span.start <= token.span.start
                && token.span.stop <= span.stop
                && tokenIntersects lineStart contentStop token then
              some index
            else
              none
      match indexes.head?, indexes.getLast? with
      | some firstIndex, some lastIndex =>
          match sourceTokens[firstIndex]?, sourceTokens[lastIndex]? with
          | some firstToken, some lastToken =>
              sourceMap.lineNumberAt firstToken.span.start
                == sourceMap.lineNumberAt lastToken.span.start
              && (lineWidthAtToken? sourceMap firstToken).any (lineWidth < ·)
          | _, _ => false
      | _, _ => false

private def overflowCoveredBySpans
    (formattedMap : SyntaxTree.SourcePositionMap)
    (spans : List SyntaxTree.Span)
    (lineEnders : OverflowLineEnders)
    (occurrence : OverflowOccurrence) (lineWidth : Nat)
    : Bool :=
  let lineStart := formattedMap.fileMap.lineStart occurrence.line
  let overflowStart := positionAfter lineStart (occurrence.text.take lineWidth).toString
  let contentStop := positionAfter lineStart occurrence.text.trimAsciiEnd.toString
  spans.any (spanWithLineEndersCovers lineEnders overflowStart contentStop)

private def overflowShiftedWithUnbreakableLineHead
    (sourceMap formattedMap : SyntaxTree.SourcePositionMap)
    (sourceTokens : Array SyntaxTree.Token) (lineTokens : List (SyntaxTree.Token × Nat))
    (unbreakableSpans : List SyntaxTree.Span)
    (occurrence : OverflowOccurrence) (lineWidth : Nat)
    : Bool :=
  let lineStart := formattedMap.fileMap.lineStart occurrence.line
  let contentStart :=
    positionAfter lineStart
      (occurrence.text.takeWhile SpaceRules.isHorizontalWhitespace).toString
  let contentStop := positionAfter lineStart occurrence.text.trimAsciiEnd.toString
  match lineTokens.find?
          fun (token, _) =>
            contentStart <= token.span.start && token.span.start < contentStop with
  | none => false
  | some (formattedHead, index) =>
      unbreakableSpans.any (fun span => span.start == formattedHead.span.start)
      && match sourceTokens[index]? >>= lineTextAtToken? sourceMap with
          | some sourceLine =>
              sourceLine.length <= lineWidth
              && sourceLine.trimAscii == occurrence.text.trimAscii
          | none => false

def formattingSafetyExceptions (sourceModule formattedModule : SyntaxTree.Module)
    (options : Options := {})
    : List FormattingException :=
  let codeExceptions :=
    if preservesCodeIgnoringWhitespace sourceModule formattedModule then
      []
    else
      [.codeChanged]
  let overflowExceptions :=
    let formattedTokenIndex := OverflowTokenIndex.ofModule formattedModule
    let formattedOccurrences :=
      overflowOccurrencesWith formattedModule formattedTokenIndex options false
    if formattedOccurrences.isEmpty then
      []
    else
      let sourceTokenIndex := OverflowTokenIndex.ofModule sourceModule
      let sourceOverflowTexts :=
        (overflowOccurrencesWith sourceModule sourceTokenIndex options false).map
          fun occurrence => occurrence.text.trimAscii
      let newOccurrences :=
        formattedOccurrences.filter
          fun occurrence =>
            !sourceOverflowTexts.contains occurrence.text.trimAscii
      if newOccurrences.isEmpty then
        []
      else
        let sourceMap := SyntaxTree.SourcePositionMap.ofString sourceModule.source
        let formattedMap := SyntaxTree.SourcePositionMap.ofString formattedModule.source
        let sourceTokens := sourceTokenIndex.tokens
        let formattedAtomicSpans := indivisibleOverflowSpans formattedModule.tree
        let formattedAttachedSuffixHeadSpans :=
          attachedSuffixApplicationHeadSpans formattedModule.tree
        let formattedUnbreakableOriginalSpans :=
          unbreakableOriginalSpans formattedModule.tree
        let formattedSyntaxCommentSpans := formattedModule.tree.syntaxCommentSpans
        let sourceCommentLineTexts := sourceCommentLineTexts sourceModule
        newOccurrences.filterMap
          fun occurrence =>
            let lineStart := formattedMap.fileMap.lineStart occurrence.line
            let lineStop := formattedMap.fileMap.lineStart (occurrence.line + 1)
            let lineTokens := formattedTokenIndex.intersecting lineStart lineStop
            let contentStop :=
              positionAfter lineStart occurrence.text.trimAsciiEnd.toString
            let lineEnders := overflowLineEnders formattedTokenIndex.tokens contentStop
            if overflowCoveredBySpans formattedMap formattedUnbreakableOriginalSpans
                  lineEnders occurrence options.lineWidth
                || overflowShiftedWithUnbreakableLineHead sourceMap formattedMap
                    sourceTokens lineTokens formattedUnbreakableOriginalSpans
                    occurrence options.lineWidth
                || overflowContainedInUnbreakableLineHead formattedMap lineTokens
                    formattedAtomicSpans lineEnders occurrence options.lineWidth
                || overflowCoveredBySpans formattedMap formattedAttachedSuffixHeadSpans
                    lineEnders occurrence options.lineWidth
                || commentOnlyOverflowMatchesSource formattedMap lineTokens
                    formattedSyntaxCommentSpans sourceCommentLineTexts occurrence
                || isolatedTokenSourceLineOverflowed sourceMap formattedMap
                    sourceTokens lineTokens occurrence options.lineWidth then
              none
            else if atomicSyntaxSourceLineOverflowed sourceMap formattedMap
                      sourceTokens lineTokens formattedAtomicSpans lineEnders occurrence
                      options.lineWidth then
              none
            else
              some <| FormattingException.lineOverflow occurrence
  codeExceptions ++ overflowExceptions

def missingRuleExceptions (sourceModule : SyntaxTree.Module) : List FormattingException :=
  (missingRuleOccurrencesForModule sourceModule).map FormattingException.missingRule

def formattingExceptions (sourceModule formattedModule : SyntaxTree.Module)
    (options : Options := {})
    : List FormattingException :=
  formattingSafetyExceptions sourceModule formattedModule options
  ++ missingRuleExceptions sourceModule

end Diagnostics
end Formatter
end LeanFmt
