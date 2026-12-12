import NLisp.ProofSharing.SharedDAG
import NLisp.ProofSharing.BindingInterface
import NLisp.ProofSharing.InterfaceNecessity
import NLisp.ProofSharing.SharedInterfaceExtraction

open NLisp.CMacroCopy NLisp.ProofSharing

private def leftTree : Tree := .atom ⟨"left", none, 1⟩
private def rightTree : Tree := .atom ⟨"right", none, 2⟩

/-- A reference cannot point forward to the entry being checked. -/
example : checkSharedDAG [] ⟨[.trans 1 1]⟩ = false := by
  rfl

/-- A congruence entry rejects a reference to an index outside its verified
prefix. -/
example : checkSharedDAG [] ⟨[.congList [] [] 0]⟩ = false := by
  rfl

/-- A later congruence entry still cannot refer to itself by its current
index: only the preceding one-entry prefix is visible. -/
example : checkSharedDAG []
    ⟨[.refl leftTree, .congList [] [] 1]⟩ = false := by
  rfl

/-- Both trans children can be individually verified while their composition
is rejected because the first target and second source differ. -/
example : checkSharedDAG []
    ⟨[.refl leftTree, .refl rightTree, .trans 0 1]⟩ = false := by
  rfl

/-- The boundary check is a real inequality, not merely a missing-reference
case. -/
example : (leftTree = rightTree) = false := by
  decide

private def emptyInterface : BindingInterface :=
  ⟨[], [], [], [], ⟨0, []⟩, [], .integer⟩

/-- Two rule dependencies with the same origin, macro name, and arity are
ambiguous and cannot share one interface. -/
example : checkInterfaceStructure
    { emptyInterface with ruleDependencies :=
      [ ⟨2, "m", 1, leftTree⟩, ⟨2, "m", 1, rightTree⟩ ] } = false := by
  decide

/-- Two hole contracts cannot assign different types to the same slot. -/
example : checkInterfaceStructure
    { emptyInterface with holeContracts :=
      [⟨0, .integer⟩, ⟨0, .boolean⟩] } = false := by
  decide

/-- Two different external bindings cannot claim the same interface slot. -/
example : checkInterfaceStructure
    { emptyInterface with externalBindings :=
      [ ⟨0, "x", .integer, none, []⟩,
        ⟨0, "y", .boolean, some 1, [1]⟩ ] } = false := by
  decide

/-- Rigid binding identities are unique in the interface. -/
example : checkInterfaceStructure
    { emptyInterface with rigidBindings :=
      [ ⟨7, "x", .integer, none⟩, ⟨7, "y", .boolean, some 3⟩ ] } = false := by
  decide

/-- Generated binders must have distinct relative counter offsets. -/
example : checkInterfaceStructure
    { emptyInterface with generated :=
      ⟨2, [⟨0, "x", .integer, []⟩, ⟨0, "y", .boolean, [1]⟩]⟩ } = false := by
  decide

/-- A generated-binder offset must lie inside the declared fresh interval. -/
example : checkInterfaceStructure
    { emptyInterface with generated :=
      ⟨1, [⟨1, "x", .integer, []⟩]⟩ } = false := by
  decide

private def typedFootprintRule : Tree :=
  .list [.list [.atom ⟨"footprint", none, 201⟩], .list [],
    .list [.atom ⟨"Syntax", none, 202⟩, .atom ⟨"Integer", none, 203⟩],
    .atom ⟨"1", none, 204⟩]

private def alternateTypedFootprintRule : Tree :=
  .list [.list [.atom ⟨"footprint", none, 211⟩], .list [],
    .list [.atom ⟨"Syntax", none, 212⟩, .atom ⟨"Integer", none, 213⟩],
    .atom ⟨"2", none, 214⟩]

private def typedFootprintInput : Tree :=
  .list [.atom ⟨"footprint", some 0, 205⟩]

private def typedFootprintOutput : Tree := .atom ⟨"1", some 0, 204⟩

private def typedFootprintRules : List (Nat × Tree) := [(0, typedFootprintRule)]

private def typedFootprintDAG : SharedDAGCertificate :=
  ⟨[.macroStep 0 2 4 4 typedFootprintRule typedFootprintInput typedFootprintOutput]⟩

private def typedFootprintDependency : RuleDependency :=
  ⟨0, "footprint", 0, typedFootprintRule⟩

/-- The positive control establishes that this literal typed macro step is
accepted with its matching rule dependency. -/
example : checkSharedDAGWithRuleFootprintFresh typedFootprintRules
    typedFootprintDAG [typedFootprintDependency] = true := by
  decide

/-- Changing only the DAG row's origin is rejected against the declared rule
environment and the recorded dependency footprint. -/
example : checkSharedDAGWithRuleFootprintFresh typedFootprintRules
    ⟨[.macroStep 1 2 4 4 typedFootprintRule typedFootprintInput typedFootprintOutput]⟩
    [typedFootprintDependency] = false := by
  decide

/-- Changing only the dependency origin cannot make a checked DAG row refer
to a different rule identity. -/
example : checkSharedDAGWithRuleFootprintFresh typedFootprintRules
    typedFootprintDAG [⟨1, "footprint", 0, typedFootprintRule⟩] = false := by
  decide

/-- Cached macro metadata is checked against the concrete typed rule AST. -/
example : checkSharedDAGWithRuleFootprintFresh typedFootprintRules
    typedFootprintDAG [⟨0, "other", 0, typedFootprintRule⟩] = false := by
  decide

/-- Even an alternative typed rule with the same origin, macro name, and
arity cannot stand in for the exact rule AST used by the DAG. Both rules are
declared, so rejection comes from the footprint's exact-use/no-unused checks. -/
example : checkSharedDAGWithRuleFootprintFresh
    [(0, typedFootprintRule), (0, alternateTypedFootprintRule)]
    typedFootprintDAG [⟨0, "footprint", 0, alternateTypedFootprintRule⟩] = false := by
  decide

/-- The DAG checker rejects a macro-step entry that has the right copied
output but lies about how far the fresh counter advanced. -/
private def wrongFreshCounterDAG : SharedDAGCertificate :=
  ⟨[.macroStep checkedFinalCounterBad.origin checkedFinalCounterBad.fuel
    checkedFinalCounterBad.fresh checkedFinalCounterBad.final
    checkedFinalCounterBad.rule checkedFinalCounterBad.input
    checkedFinalCounterBad.output]⟩

example : checkSharedDAG checkedFinalCounterBad.rules wrongFreshCounterDAG = false := by
  change NLisp.ExpansionCertificate.checkStep checkedFinalCounterBad.rules
    checkedFinalCounterBad.origin checkedFinalCounterBad.fuel
    checkedFinalCounterBad.fresh checkedFinalCounterBad.final
    checkedFinalCounterBad.rule checkedFinalCounterBad.input
    checkedFinalCounterBad.output = false
  decide

/-- A macro-step entry cannot replace the copied generated binding token. -/
private def wrongBindingIdentityDAG : SharedDAGCertificate :=
  ⟨[.macroStep checkedBindingIdentityBad.origin checkedBindingIdentityBad.fuel
    checkedBindingIdentityBad.fresh checkedBindingIdentityBad.final
    checkedBindingIdentityBad.rule checkedBindingIdentityBad.input
    checkedBindingIdentityBad.output]⟩

example : checkSharedDAG checkedBindingIdentityBad.rules
    wrongBindingIdentityDAG = false := by
  change NLisp.ExpansionCertificate.checkStep checkedBindingIdentityBad.rules
    checkedBindingIdentityBad.origin checkedBindingIdentityBad.fuel
    checkedBindingIdentityBad.fresh checkedBindingIdentityBad.final
    checkedBindingIdentityBad.rule checkedBindingIdentityBad.input
    checkedBindingIdentityBad.output = false
  decide

/-- Changing only the copied let binder's type annotation is also rejected by
the production macro-step checker carried by the DAG. -/
private def wrongTypeOutput : Tree :=
  .list [.atom ⟨"let", none, 53⟩,
    .list [.list [.list [.atom ⟨"#%nlisp31", none, 95⟩,
      .atom ⟨"Boolean", none, 55⟩], .atom ⟨"7", some 0, 54⟩]],
    .atom ⟨"#%nlisp31", none, 95⟩]

private def wrongTypeDAG : SharedDAGCertificate :=
  ⟨[.macroStep checkedBindingIdentityGood.origin checkedBindingIdentityGood.fuel
    checkedBindingIdentityGood.fresh checkedBindingIdentityGood.final
    checkedBindingIdentityGood.rule checkedBindingIdentityGood.input wrongTypeOutput]⟩

example : checkSharedDAG checkedBindingIdentityGood.rules wrongTypeDAG = false := by
  change NLisp.ExpansionCertificate.checkStep checkedBindingIdentityGood.rules
    checkedBindingIdentityGood.origin checkedBindingIdentityGood.fuel
    checkedBindingIdentityGood.fresh checkedBindingIdentityGood.final
    checkedBindingIdentityGood.rule checkedBindingIdentityGood.input wrongTypeOutput = false
  decide

/-- Replacing the copied literal result while retaining the generated binder
and type annotation is rejected as a source/result mismatch. -/
private def wrongValueOutput : Tree :=
  .list [.atom ⟨"let", none, 53⟩,
    .list [.list [.list [.atom ⟨"#%nlisp31", none, 95⟩,
      .atom ⟨"Integer", none, 55⟩], .atom ⟨"8", some 0, 54⟩]],
    .atom ⟨"#%nlisp31", none, 95⟩]

private def wrongValueDAG : SharedDAGCertificate :=
  ⟨[.macroStep checkedBindingIdentityGood.origin checkedBindingIdentityGood.fuel
    checkedBindingIdentityGood.fresh checkedBindingIdentityGood.final
    checkedBindingIdentityGood.rule checkedBindingIdentityGood.input wrongValueOutput]⟩

/-- The unmodified copier output is accepted, so the following mutation
rejection is not explained by a universally rejecting macro-step checker. -/
private def correctBindingIdentityDAG : SharedDAGCertificate :=
  ⟨[.macroStep checkedBindingIdentityGood.origin checkedBindingIdentityGood.fuel
    checkedBindingIdentityGood.fresh checkedBindingIdentityGood.final
    checkedBindingIdentityGood.rule checkedBindingIdentityGood.input
    checkedBindingIdentityGood.output]⟩

example : checkSharedDAG checkedBindingIdentityGood.rules
    correctBindingIdentityDAG = true := by
  change NLisp.ExpansionCertificate.checkStep checkedBindingIdentityGood.rules
    checkedBindingIdentityGood.origin checkedBindingIdentityGood.fuel
    checkedBindingIdentityGood.fresh checkedBindingIdentityGood.final
    checkedBindingIdentityGood.rule checkedBindingIdentityGood.input
    checkedBindingIdentityGood.output = true
  decide

example : checkSharedDAG checkedBindingIdentityGood.rules wrongValueDAG = false := by
  change NLisp.ExpansionCertificate.checkStep checkedBindingIdentityGood.rules
    checkedBindingIdentityGood.origin checkedBindingIdentityGood.fuel
    checkedBindingIdentityGood.fresh checkedBindingIdentityGood.final
    checkedBindingIdentityGood.rule checkedBindingIdentityGood.input wrongValueOutput = false
  decide

/-- The DAG freshness gate rejects overlapping half-open generated-counter
intervals, even when the payloads are irrelevant to this independent check. -/
private def overlappingFreshIntervals : SharedDAGCertificate :=
  ⟨[.macroStep 0 1 4 7 leftTree leftTree leftTree,
    .macroStep 1 1 6 9 rightTree rightTree rightTree]⟩

example : checkSharedDAGFresh overlappingFreshIntervals = false := by
  decide

/-- Adjacent half-open generated-counter intervals do not overlap. -/
private def adjacentFreshIntervals : SharedDAGCertificate :=
  ⟨[.macroStep 0 1 4 7 leftTree leftTree leftTree,
    .macroStep 1 1 7 9 rightTree rightTree rightTree]⟩

example : checkSharedDAGFresh adjacentFreshIntervals = true := by
  decide

/-- A concrete binding instantiation whose first generated identity is 17. -/
private def generatedScopeInstantiation : BindingInstantiation where
  freshBase := 4
  externalIdentity := fun slot => 3 * slot + 1
  rigidIdentities := []
  external_injective := by
    intro left right equal
    change 3 * left + 1 = 3 * right + 1 at equal
    omega
  external_source_class := by
    intro slot
    change (3 * slot + 1) % 3 = 1
    omega
  rigid_source_class := by
    intro identity member
    simp at member
  external_rigid_disjoint := by
    intro slot identity member
    simp at member

private def generatedScopeInterface : BindingInterface :=
  { ruleDependencies := []
    holeContracts := []
    externalBindings := []
    rigidBindings := []
    generated := ⟨1, [⟨0, "x", .integer, []⟩]⟩
    inputTypes := []
    outputType := .integer }

private def generatedScopeUse : TypedBindingUse :=
  ⟨.generated 0, "x", .integer, none, []⟩

private def generatedScopeCorrect : NLisp.ScopedSyntax.Scope :=
  [⟨17, .integer⟩]

private def generatedScopeCollision : NLisp.ScopedSyntax.Scope :=
  [⟨20, .integer⟩]

private def generatedScopeCorrectUse : TypedScopedBindingUse :=
  ⟨generatedScopeUse, generatedScopeCorrect, .zero⟩

private def generatedScopeCollisionUse : TypedScopedBindingUse :=
  ⟨generatedScopeUse, generatedScopeCollision, .zero⟩

/-- The scoped-use checker accepts the generated binding at its realized token
and rejects an otherwise type-correct scope that points to a different ID. -/
example : checkTypedBindingUseAtScopedVar generatedScopeInterface
    generatedScopeInstantiation generatedScopeUse generatedScopeCorrect
    .zero = true := by
  decide

/-- The generated offset is checked against the token actually placed at the
head of a typed scoped environment, using the same fresh-base schedule. -/
example : checkTypedBindingUseAtScopedVar generatedScopeInterface
    generatedScopeInstantiation generatedScopeUse
    ([⟨17, .integer⟩] : NLisp.ScopedSyntax.Scope) .zero = true := by
  exact checkTypedGeneratedBindingAtHead_complete generatedScopeInterface
    generatedScopeInstantiation generatedScopeUse 0 [] ⟨0, "x", .integer, []⟩
    (by decide) rfl rfl rfl (ScopePathPrefix.nil []) rfl

example : checkTypedBindingUseAtScopedVar generatedScopeInterface
    generatedScopeInstantiation generatedScopeUse generatedScopeCollision
    .zero = false := by
  decide

private def nestedOnlyGeneratedInterface : BindingInterface :=
  { generatedScopeInterface with
    generated := ⟨1, [⟨0, "x", .integer, [1]⟩]⟩ }

/-- A generated descriptor declared only inside branch 1 is not visible at
the outer path, even when the scope head has the correct generated token and
type. -/
example : checkTypedBindingUseAtScopedVar nestedOnlyGeneratedInterface
    generatedScopeInstantiation generatedScopeUse generatedScopeCorrect
    .zero = false := by
  decide

/-- The list-level interface checker preserves the positive control and
rejects the identity collision in a one-use footprint. -/
example : checkTypedScopedBindingUses generatedScopeInterface
    generatedScopeInstantiation [generatedScopeCorrectUse] = true := by
  decide

example : checkTypedScopedBindingUses generatedScopeInterface
    generatedScopeInstantiation [generatedScopeCollisionUse] = false := by
  decide
