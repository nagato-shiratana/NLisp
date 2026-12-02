import NLisp.MacroContractPreservation
import NLisp.MacroReferenceModel

/-! Public names for the explicit C-step / typed-contract boundary. The
   evidence record is defined beside the preservation lemmas so its premises
   and conclusions share one interface. -/
namespace NLisp.MacroStepSimulation

/-! Generic state-level simulation.  The existing `CTypedStep` theorem is a
    local witness for one macro copy.  This interface is the missing outer
    machine boundary: it can relate a concrete C execution state to a Lean
    state without identifying either state representation prematurely. -/
structure TransitionSimulation
    (CState LState : Type)
    (cStep : CState → CState → Prop)
    (leanStep : LState → LState → Prop)
    (related : CState → LState → Prop) where
  simulate : ∀ {c c' l}, related c l → cStep c c' →
    ∃ l', leanStep l l' ∧ related c' l'

inductive TransitionTrace {State : Type} (step : State → State → Prop) :
    State → State → Nat → Prop where
  | done (state : State) : TransitionTrace step state state 0
  | more {first middle last : State} {count : Nat} :
      step first middle → TransitionTrace step middle last count →
      TransitionTrace step first last (count + 1)

theorem cTrace_to_transitionTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {start finish : NLisp.MacroReferenceModel.ExpansionState}
    {count : Nat}
    (trace : NLisp.MacroReferenceModel.CTrace rules start finish count) :
    TransitionTrace (NLisp.MacroReferenceModel.CStep rules) start finish count := by
  induction trace with
  | done state => exact .done state
  | more head tail ih => exact .more head ih

theorem TransitionSimulation.simulate_trace
    {CState LState : Type}
    {cStep : CState → CState → Prop}
    {leanStep : LState → LState → Prop}
    {related : CState → LState → Prop}
    (simulation : TransitionSimulation CState LState cStep leanStep related)
    {cStart cEnd : CState} {lStart : LState} {count : Nat}
    (initial : related cStart lStart)
    (trace : TransitionTrace cStep cStart cEnd count) :
    ∃ lEnd, TransitionTrace leanStep lStart lEnd count ∧ related cEnd lEnd := by
  induction trace generalizing lStart with
  | done state => exact ⟨lStart, .done lStart, initial⟩
  | more cHead cTail ih =>
      obtain ⟨next, leanHead, nextRelated⟩ :=
        simulation.simulate initial cHead
      obtain ⟨endState, leanTail, finalRelated⟩ :=
        ih nextRelated
      exact ⟨endState, .more leanHead leanTail, finalRelated⟩

abbrev Boundary := NLisp.MacroContractPreservation.CTypedStep

structure TypedMachineState (Γ : List NLisp.TypedExpansion.Ty) where
  tree : NLisp.CMacroCopy.Tree
  fresh : Nat
  term : NLisp.TypedExpansion.Term
  type : NLisp.TypedExpansion.Ty
  typed : NLisp.TypedExpansion.HasType Γ term type

/-- The concrete invariant needed by generated binders: the C and typed
    machines agree on the fresh counter, and all identities already present
    in the target scope lie below its `3 * counter + 2` encoding. -/
def ScopeCounterStateRelation
    (target : NLisp.ScopedSyntax.Scope)
    (c : NLisp.MacroReferenceModel.ExpansionState)
    (l : TypedMachineState (NLisp.ScopedSyntax.types target)) : Prop :=
  c.fresh = l.fresh ∧
    NLisp.MacroContractPreservation.ScopeIdentitiesBelowEncodedCounter target c.fresh

/-- Transport the C/typed counter agreement and encoded scope bound across a
    transition once the C counter is known not to decrease. -/
theorem ScopeCounterStateRelation.transport
    {target : NLisp.ScopedSyntax.Scope}
    {c c' : NLisp.MacroReferenceModel.ExpansionState}
    {l l' : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (before : ScopeCounterStateRelation target c l)
    (counterMonotone : c.fresh ≤ c'.fresh)
    (afterAgreement : c'.fresh = l'.fresh) :
    ScopeCounterStateRelation target c' l' := by
  refine ⟨afterAgreement, ?_⟩
  intro binding member
  have priorBound := before.2 binding member
  have encodedMonotone : 3 * c.fresh + 2 ≤ 3 * c'.fresh + 2 := by omega
  exact Nat.le_trans priorBound encodedMonotone

/-- A structural C edge whose located root copy passes the executable
    counter-profile classifier preserves the encoded scope/counter relation.
    `rootPackage` is extracted from this very edge, so the monotonicity fact
    cannot refer to an unrelated successful copy. -/
theorem ScopeCounterStateRelation.transportOfProfiledCStep
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {target : NLisp.ScopedSyntax.Scope}
    {c c' : NLisp.MacroReferenceModel.ExpansionState}
    {l l' : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (before : ScopeCounterStateRelation target c l)
    (edge : NLisp.MacroReferenceModel.CStep rules c c')
    (rootProfileAccepted :
      (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        (NLisp.CMacroCopy.macroNames rules)
        (NLisp.MacroReferenceModel.CStep.rootLocated rules edge).rootPackage.2.2.holes
        (NLisp.MacroReferenceModel.CStep.rootLocated rules edge).rootPackage.2.2.template).isSome = true)
    (afterAgreement : c'.fresh = l'.fresh) :
    ScopeCounterStateRelation target c' l' := by
  let root := (NLisp.MacroReferenceModel.CStep.rootLocated rules edge).rootPackage.2.2
  have counterMonotone : c.fresh ≤ c'.fresh := by
    exact NLisp.MacroContractPreservation.RootExpansionEvidence.final_ge_fresh_ofDeepCounterProfile
      root rootProfileAccepted
  exact before.transport counterMonotone afterAgreement

/-- A typed trace adapter parameterized by the machine edge relation. This
    lets the same trace-lifting proof consume machines with independent
    expansion and copy fuel, without identifying their counters. -/
structure TypedTraceAdapterFor
    (cStep : NLisp.MacroReferenceModel.ExpansionState →
      NLisp.MacroReferenceModel.ExpansionState → Prop)
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List NLisp.TypedExpansion.Ty)
    (result : NLisp.TypedExpansion.Ty)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop) where
  related : NLisp.MacroReferenceModel.ExpansionState →
    TypedMachineState (NLisp.ScopedSyntax.types target) → Prop
  make : ∀ {c c' l}, related c l → cStep c c' →
    ∃ step : NLisp.MacroContractPreservation.CTypedStep
      rules corresponds source target arguments result,
      ∃ l', leanStep l l' ∧ related c' l' ∧
        step.input = c.tree ∧ step.output = c'.tree

theorem TypedTraceAdapterFor.produce_trace
    {cStep : NLisp.MacroReferenceModel.ExpansionState →
      NLisp.MacroReferenceModel.ExpansionState → Prop}
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : TypedTraceAdapterFor cStep rules corresponds source target
      arguments result leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : TransitionTrace cStep cStart cEnd count) :
    ∃ lEnd,
      NLisp.MacroContractPreservation.CTypedTrace rules corresponds source target
        arguments result cStart.tree cEnd.tree ∧
      TransitionTrace leanStep lStart lEnd count ∧ adapter.related cEnd lEnd := by
  induction trace generalizing lStart with
  | done state => exact ⟨lStart, .done state.tree, .done lStart, initial⟩
  | @more first middle last count edge tail ih =>
      obtain ⟨typedStep, lMiddle, _leanEdge, relatedMiddle,
        inputMatches, outputMatches⟩ := adapter.make initial edge
      obtain ⟨lEnd, typedTail, leanTail, relatedEnd⟩ := ih relatedMiddle
      rw [← outputMatches] at typedTail
      rw [← inputMatches]
      exact ⟨lEnd, .more typedStep typedTail, .more _leanEdge leanTail, relatedEnd⟩

theorem cTraceAtCopyFuel_toTransitionTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)} {copyFuel : Nat}
    {start finish : NLisp.MacroReferenceModel.ExpansionState} {count : Nat}
    (trace : NLisp.MacroReferenceModel.CTraceAtCopyFuel rules copyFuel
      start finish count) :
    TransitionTrace (NLisp.MacroReferenceModel.CStepAtCopyFuel rules copyFuel)
      start finish count := by
  induction trace with
  | done state => exact .done state
  | more head tail ih => exact .more head ih

theorem TypedTraceAdapterFor.produce_typed_cTraceAtCopyFuel
    {rules : List (Nat × NLisp.CMacroCopy.Tree)} {copyFuel : Nat}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : TypedTraceAdapterFor
      (NLisp.MacroReferenceModel.CStepAtCopyFuel rules copyFuel)
      rules corresponds source target arguments result leanStep)
    {start finish : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related start lStart)
    (trace : NLisp.MacroReferenceModel.CTraceAtCopyFuel rules copyFuel
      start finish count) :
    ∃ lEnd,
      NLisp.MacroContractPreservation.CTypedTrace rules corresponds source target
        arguments result start.tree finish.tree ∧
      TransitionTrace leanStep lStart lEnd count ∧ adapter.related finish lEnd ∧
      NLisp.CExpansion.Expands rules start.tree finish.tree := by
  obtain ⟨lEnd, typedTrace, leanTrace, relatedEnd⟩ := adapter.produce_trace initial
    (cTraceAtCopyFuel_toTransitionTrace trace)
  exact ⟨lEnd, typedTrace, leanTrace, relatedEnd,
    NLisp.MacroContractPreservation.c_typed_trace_simulates_expands typedTrace⟩

/-- A generated let-binding token is fresh for the typed target scope when
   the C and typed states agree on the starting counter and the existing
   target identities lie below it. -/
noncomputable def letFreshBoundary_ofStateRelation
    {target source : NLisp.ScopedSyntax.Scope}
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {macros : List String} {fuel origin : Nat} {holes : NLisp.CMacroCopy.Holes}
    {fresh final : Nat} {letHead : NLisp.CMacroCopy.Atom}
    {bindings : List NLisp.CMacroCopy.Tree} {body output : NLisp.CMacroCopy.Tree}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyEvidence : NLisp.MacroContractPreservation.CTypedLetBindingsCopyEvidence
      macros fuel origin holes fresh final letHead bindings body output)
    (copyFresh : fresh = c.fresh)
    (binderEvidence : NLisp.MacroContractPreservation.CTypedLetBinderTokenEvidence
      macros fresh copyEvidence.middle copyEvidence.bindingCopies)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : NLisp.MacroContractPreservation.MacroTy)
    (token : Nat)
    (isLetBinder : token ∈ NLisp.CMacroCopy.bindingTokens copyEvidence.bindingCopies) :
    NLisp.MacroContractPreservation.FreshBinderBoundary source target := by
  let interval := binderEvidence.withinFreshInterval token isLetBinder
  let counter := Classical.choose interval
  have intervalFacts := Classical.choose_spec interval
  have counterFresh : fresh < counter := intervalFacts.1
  have tokenEq : token = 3 * counter + 2 := intervalFacts.2.2
  have tokenAboveFresh : 3 * fresh + 2 < token := by
    rw [tokenEq]
    omega
  have tokenAvoids : ∀ binding ∈ target, token ≠ binding.identity := by
    intro binding member same
    have below := stateRelated.2 binding member
    rw [← copyFresh] at below
    omega
  exact NLisp.MacroContractPreservation.FreshBinderBoundary.fromToken
    embedding token type tokenAvoids

/-- A root match copy can obtain its typed fresh-binder boundary from the
    state-level scope/counter invariant. The only local counter obligation is
    monotonicity while copying the scrutinee. -/
noncomputable def matchFreshBoundary_ofStateRelation
    {target : NLisp.ScopedSyntax.Scope}
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {macros : List String} {source : NLisp.ScopedSyntax.Scope}
    {fresh afterScrutinee final : Nat} {copiedCases : List NLisp.CMacroCopy.Tree}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyFresh : fresh = c.fresh)
    (evidence : NLisp.MacroContractPreservation.CTypedMatchBinderTokenEvidence
      macros fresh afterScrutinee final copiedCases)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : NLisp.MacroContractPreservation.MacroTy)
    (token : Nat)
    (isCaseBinder : token ∈ NLisp.CMacroCopy.counterPreservingCaseTokens
      copiedCases)
    (scrutineeMonotone : fresh ≤ afterScrutinee) :
    NLisp.MacroContractPreservation.FreshBinderBoundary source target := by
  have targetBelowFresh :
      NLisp.MacroContractPreservation.ScopeIdentitiesBelowEncodedCounter target fresh := by
    rw [copyFresh]
    exact stateRelated.2
  exact evidence.freshBoundary_ofBoundScope embedding type token isCaseBinder
    targetBelowFresh scrutineeMonotone

/-- Profile evidence for an allocating scrutinee supplies the monotonicity
    needed by the scope/counter relation. This works with the profile-driven
    binder evidence, whose pattern tokens may be separated by nested body
    allocations. -/
noncomputable def matchFreshBoundary_ofCounterAdvancingScrutinee
    {target : NLisp.ScopedSyntax.Scope}
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {source : NLisp.ScopedSyntax.Scope}
    {caseRows : List NLisp.CMacroCopy.Tree}
    {macros : List String} {tokenAdvance : Nat}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyEvidence : NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidence
      macros caseRows)
    (copyFresh : copyEvidence.fresh = c.fresh)
    (binderEvidence : NLisp.MacroContractPreservation.CTypedMatchBinderTokenEvidence
      macros copyEvidence.fresh copyEvidence.afterScrutinee copyEvidence.final
      copyEvidence.copiedCases)
    (scrutineeProfile : NLisp.CMacroCopy.CounterAdvancingInitializerAt macros
      copyEvidence.holes (.list copyEvidence.scrutineeItems) tokenAdvance)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : NLisp.MacroContractPreservation.MacroTy)
    (token : Nat)
    (isCaseBinder : token ∈ NLisp.CMacroCopy.counterPreservingCaseTokens
      copyEvidence.copiedCases) :
    NLisp.MacroContractPreservation.FreshBinderBoundary source target := by
  have afterEquation : copyEvidence.afterScrutinee = copyEvidence.fresh + tokenAdvance :=
    scrutineeProfile copyEvidence.fuel copyEvidence.origin [] copyEvidence.fresh
      copyEvidence.copiedScrutinee copyEvidence.afterScrutinee (by
        change NLisp.CMacroCopy.copyWithMacros macros copyEvidence.fuel copyEvidence.origin
          copyEvidence.holes [] copyEvidence.fresh (.list copyEvidence.scrutineeItems) =
          some (copyEvidence.copiedScrutinee, copyEvidence.afterScrutinee)
        exact copyEvidence.scrutineeCopy)
  have monotone : copyEvidence.fresh ≤ copyEvidence.afterScrutinee := by
    rw [afterEquation]
    omega
  exact matchFreshBoundary_ofStateRelation stateRelated copyFresh binderEvidence embedding
    type token isCaseBinder monotone

/-- Checker-result wrapper for scope generation with an allocating
    scrutinee: the executable profile classifier supplies the exact advance,
    and the state relation supplies the pre-existing scope identity bound. -/
noncomputable def matchFreshBoundary_ofDerivedCounterAdvancingScrutinee
    {target : NLisp.ScopedSyntax.Scope}
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {source : NLisp.ScopedSyntax.Scope}
    {caseRows : List NLisp.CMacroCopy.Tree}
    {macros : List String}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyEvidence : NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidence
      macros caseRows)
    (copyFresh : copyEvidence.fresh = c.fresh)
    (binderEvidence : NLisp.MacroContractPreservation.CTypedMatchBinderTokenEvidence
      macros copyEvidence.fresh copyEvidence.afterScrutinee copyEvidence.final
      copyEvidence.copiedCases)
    (classified :
      (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch
        macros copyEvidence.holes (.list copyEvidence.scrutineeItems)).isSome = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : NLisp.MacroContractPreservation.MacroTy)
    (token : Nat)
    (isCaseBinder : token ∈ NLisp.CMacroCopy.counterPreservingCaseTokens
      copyEvidence.copiedCases) :
    NLisp.MacroContractPreservation.FreshBinderBoundary source target := by
  cases profile : NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch
      macros copyEvidence.holes (.list copyEvidence.scrutineeItems) with
  | none => simp [profile] at classified
  | some result =>
      rcases result with ⟨advance, evidence⟩
      exact matchFreshBoundary_ofCounterAdvancingScrutinee stateRelated copyEvidence copyFresh
        binderEvidence evidence embedding type token isCaseBinder

/-- Fully checker-driven match scope boundary. The case-profile classifier
   generates the binder-token evidence from the actual successful case copy,
   while the scrutinee counter classifier proves the copied case binders are
   above the pre-existing target scope identities. No caller-built profile
   tree or manually supplied token evidence is needed. -/
noncomputable def matchFreshBoundary_ofDerivedProfiles
    {target : NLisp.ScopedSyntax.Scope}
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {source : NLisp.ScopedSyntax.Scope}
    {caseRows : List NLisp.CMacroCopy.Tree}
    {macros : List String}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyEvidence : NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidence
      macros caseRows)
    (copyFresh : copyEvidence.fresh = c.fresh)
    (scrutineeClassified :
      (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch
        macros copyEvidence.holes (.list copyEvidence.scrutineeItems)).isSome = true)
    (casesClassified :
      (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileCaseSources
        macros copyEvidence.holes caseRows).isSome = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : NLisp.MacroContractPreservation.MacroTy)
    (token : Nat)
    (isCaseBinder : token ∈ NLisp.CMacroCopy.counterPreservingCaseTokens
      copyEvidence.copiedCases) :
    NLisp.MacroContractPreservation.FreshBinderBoundary source target := by
  let binderEvidence := copyEvidence.binderTokenEvidence_ofDerivedProfileSources
    casesClassified
  exact matchFreshBoundary_ofDerivedCounterAdvancingScrutinee stateRelated copyEvidence
    copyFresh binderEvidence scrutineeClassified embedding type token isCaseBinder

/-- Build match-copy and binder-token evidence from a successful root match.
   For each copied case binder, combine its generated token with the C/typed
   scope-counter relation to construct the typed root step's scope boundary. -/
noncomputable def CTypedStep.withProfiledMatchOutputReader
    {ruleSet : List (Nat × NLisp.CMacroCopy.Tree)}
    {source target : NLisp.ScopedSyntax.Scope}
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (arguments : List NLisp.TypedExpansion.Ty) (result : NLisp.TypedExpansion.Ty)
    (fuel fresh : Nat) (input output : NLisp.CMacroCopy.Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (matchHead : NLisp.CMacroCopy.Atom)
    (scrutineeItems : List NLisp.CMacroCopy.Tree)
    (firstCase : NLisp.CMacroCopy.Tree)
    (remainingCases : List NLisp.CMacroCopy.Tree)
    (templateShape : root.template =
      .list (.atom matchHead :: .list scrutineeItems :: firstCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (NLisp.CMacroCopy.macroNames ruleSet).contains matchHead.name = false ∨
      (NLisp.CMacroCopy.lookup matchHead.name root.holes).isSome = true)
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyFresh : fresh = c.fresh)
    (scrutineeClassified :
      (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch
        (NLisp.CMacroCopy.macroNames ruleSet) root.holes
        (.list scrutineeItems)).isSome = true)
    (casesClassified :
      (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileCaseSourcesWithMatch
        (NLisp.CMacroCopy.macroNames ruleSet) root.holes
        (firstCase :: remainingCases)).isSome = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (typed : NLisp.MacroContractPreservation.TypedMacroStep
      (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : NLisp.MacroContractPreservation.MacroExpr
      (NLisp.ScopedSyntax.types target) result)
    (outputRead : NLisp.MacroContractPreservation.readTypedOutput environment output =
      some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : NLisp.MacroContractPreservation.TypedHoleDuplicationCondition
      (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
      root.holes root.template typed) :
    Σ copyEvidence : NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidence
      (NLisp.CMacroCopy.macroNames ruleSet) (firstCase :: remainingCases),
      NLisp.MacroContractPreservation.CTypedMatchBinderTokenEvidence
        (NLisp.CMacroCopy.macroNames ruleSet) copyEvidence.fresh
        copyEvidence.afterScrutinee copyEvidence.final copyEvidence.copiedCases ×
      (∀ (binderType : NLisp.MacroContractPreservation.MacroTy) (binderToken : Nat),
        binderToken ∈ NLisp.CMacroCopy.counterPreservingCaseTokens
          copyEvidence.copiedCases →
        NLisp.MacroContractPreservation.CTypedStep ruleSet
          (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
          source target arguments result) ×
      (NLisp.CMacroCopy.counterPreservingCaseTokens copyEvidence.copiedCases = [] →
        NLisp.MacroContractPreservation.CTypedStep ruleSet
          (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
          source target arguments result) := by
  have generated : ∃ indexed : NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidenceAt
      (NLisp.CMacroCopy.macroNames ruleSet) root.holes scrutineeItems
      (firstCase :: remainingCases) fresh, True := by
    cases lookupMatch : NLisp.CMacroCopy.lookup matchHead.name root.holes with
    | none =>
        rcases dedicatedDispatch with matchNotMacro | matchIsHole
        · cases remainingCases with
          | nil =>
              exact ⟨NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidenceAt.ofRoot_singleCase
                ruleSet fuel fresh input output final root matchHead scrutineeItems firstCase
                templateShape matchForm matchNotMacro (by simp [lookupMatch]), trivial⟩
          | cons secondCase tail =>
              exact ⟨NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidenceAt.ofRoot
                ruleSet fuel fresh input output final root matchHead scrutineeItems firstCase
                secondCase tail templateShape matchForm matchNotMacro (by simp [lookupMatch]),
                trivial⟩
        · simp [lookupMatch] at matchIsHole
    | some _ =>
        cases remainingCases with
        | nil =>
            exact ⟨NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidenceAt.ofRoot_singleCaseHeadHole
              ruleSet fuel fresh input output final root matchHead scrutineeItems firstCase
              templateShape matchForm (by simp [lookupMatch]), trivial⟩
        | cons secondCase tail =>
            exact ⟨NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidenceAt.ofRoot_headHole
              ruleSet fuel fresh input output final root matchHead scrutineeItems firstCase
              secondCase tail templateShape matchForm (by simp [lookupMatch]), trivial⟩
  let indexed := Classical.choose generated
  let copyEvidence := indexed.evidence
  have scrutineeProfile :
      (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch
        (NLisp.CMacroCopy.macroNames ruleSet) copyEvidence.holes
        (.list copyEvidence.scrutineeItems)).isSome = true := by
    rw [indexed.holesEq, indexed.scrutineeItemsEq]
    exact scrutineeClassified
  have casesProfile :
      (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileCaseSourcesWithMatch
        (NLisp.CMacroCopy.macroNames ruleSet) copyEvidence.holes
        (firstCase :: remainingCases)).isSome = true := by
    rw [indexed.holesEq]
    exact casesClassified
  have copyFresh' : copyEvidence.fresh = c.fresh := by
    rw [indexed.freshEq]
    exact copyFresh
  have caseSources := Classical.choice
    (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileCaseSourcesWithMatch_correct
      (NLisp.CMacroCopy.macroNames ruleSet) copyEvidence.holes
      (firstCase :: remainingCases) casesProfile)
  let binderEvidence := copyEvidence.binderTokenEvidence_ofProfileSources
    caseSources.1 caseSources.2
  refine ⟨copyEvidence, binderEvidence, ?_, ?_⟩
  · intro binderType binderToken tokenIsCaseBinder
    have scopeBoundary := matchFreshBoundary_ofDerivedCounterAdvancingScrutinee
      stateRelated copyEvidence copyFresh' binderEvidence scrutineeProfile embedding binderType binderToken
      tokenIsCaseBinder
    exact NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReader
      ruleSet source target environment arguments result (fuel + 1) fresh input output final root
      typed outputExpr outputRead typedOutput duplicatedHole (.freshBinder scopeBoundary)
  · intro noCaseBinders
    exact NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReader
      ruleSet source target environment arguments result (fuel + 1) fresh input output final root
      typed outputExpr outputRead typedOutput duplicatedHole (.noFreshBinder embedding)

/-- Checker-derived typed let step with a generated fresh-scope boundary for
   each copied binding token. The copy and token evidence are generated from
   the successful root let certificate and the recursive binding classifier. -/
noncomputable def CTypedStep.withProfiledLetOutputReader
    {ruleSet : List (Nat × NLisp.CMacroCopy.Tree)}
    {source target : NLisp.ScopedSyntax.Scope}
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (arguments : List NLisp.TypedExpansion.Ty) (result : NLisp.TypedExpansion.Ty)
    (fuel fresh : Nat) (input output : NLisp.CMacroCopy.Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (letHead : NLisp.CMacroCopy.Atom)
    (bindings : List NLisp.CMacroCopy.Tree) (body : NLisp.CMacroCopy.Tree)
    (templateShape : root.template = .list [.atom letHead, .list bindings, body])
    (letForm : letHead.name = "let")
    (dedicatedDispatch : (NLisp.CMacroCopy.macroNames ruleSet).contains letHead.name = false ∨
      (NLisp.CMacroCopy.lookup letHead.name root.holes).isSome = true)
    (classified :
      (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch
        (NLisp.CMacroCopy.macroNames ruleSet) root.holes bindings).isSome = true)
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyFresh : fresh = c.fresh)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (typed : NLisp.MacroContractPreservation.TypedMacroStep
      (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : NLisp.MacroContractPreservation.MacroExpr
      (NLisp.ScopedSyntax.types target) result)
    (outputRead : NLisp.MacroContractPreservation.readTypedLet environment output =
      some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : NLisp.MacroContractPreservation.TypedHoleDuplicationCondition
      (NLisp.MacroContractPreservation.typedLetCorresponds environment)
      root.holes root.template typed) :
    Σ copyEvidence : NLisp.MacroContractPreservation.CTypedLetBindingsCopyEvidence
      (NLisp.CMacroCopy.macroNames ruleSet) fuel root.origin root.holes fresh final
      letHead bindings body output,
      NLisp.MacroContractPreservation.CTypedLetBinderTokenEvidence
        (NLisp.CMacroCopy.macroNames ruleSet) fresh copyEvidence.middle
        copyEvidence.bindingCopies ×
      (∀ (binderType : NLisp.MacroContractPreservation.MacroTy) (binderToken : Nat),
        binderToken ∈ NLisp.CMacroCopy.bindingTokens copyEvidence.bindingCopies →
        NLisp.MacroContractPreservation.CTypedStep ruleSet
          (NLisp.MacroContractPreservation.typedLetCorresponds environment)
          source target arguments result) ×
      (NLisp.CMacroCopy.bindingTokens copyEvidence.bindingCopies = [] →
        NLisp.MacroContractPreservation.CTypedStep ruleSet
          (NLisp.MacroContractPreservation.typedLetCorresponds environment)
          source target arguments result) := by
  let copyEvidence := NLisp.MacroContractPreservation.CTypedLetBindingsCopyEvidence.ofRoot
    ruleSet fuel fresh input output final root letHead bindings body templateShape letForm
    dedicatedDispatch
  have sources := Classical.choice
    (NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch_correct
      (NLisp.CMacroCopy.macroNames ruleSet) root.holes bindings classified)
  let binderEvidence := copyEvidence.binderTokenEvidence_ofProfileSources sources.2
  refine ⟨copyEvidence, binderEvidence, ?_, ?_⟩
  · intro binderType binderToken tokenIsLetBinder
    have scopeBoundary := letFreshBoundary_ofStateRelation stateRelated copyEvidence
      copyFresh binderEvidence embedding binderType binderToken tokenIsLetBinder
    exact NLisp.MacroContractPreservation.CTypedStep.ofRootWithLetReader
      ruleSet source target environment arguments result fuel fresh input output final root
      typed outputExpr outputRead typedOutput duplicatedHole (.freshBinder scopeBoundary)
  · intro noLetBinders
    exact NLisp.MacroContractPreservation.CTypedStep.ofRootWithLetReader
      ruleSet source target environment arguments result fuel fresh input output final root
      typed outputExpr outputRead typedOutput duplicatedHole (.noFreshBinder embedding)

/-- For match scrutinees certified by the established counter-safe initializer
    grammar, no separate scrutinee-monotonicity premise is needed: successful
    copying preserves the counter exactly. -/
noncomputable def matchFreshBoundary_ofCounterSafeScrutinee
    {target : NLisp.ScopedSyntax.Scope}
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {source : NLisp.ScopedSyntax.Scope}
    {caseRows : List NLisp.CMacroCopy.Tree}
    {macros : List String} {fresh afterScrutinee final : Nat}
    {copiedCases : List NLisp.CMacroCopy.Tree}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyEvidence : NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidence
      macros caseRows)
    (copyFresh : fresh = c.fresh)
    (evidence : NLisp.MacroContractPreservation.CTypedMatchBinderTokenEvidence
      macros fresh afterScrutinee final copiedCases)
    (copyCasesMatch : copyEvidence.fresh = fresh ∧
      copyEvidence.afterScrutinee = afterScrutinee ∧
      copyEvidence.final = final ∧ copyEvidence.copiedCases = copiedCases)
    (safeScrutinee : NLisp.CMacroCopy.MacroCounterSafeInitializer macros
      (.list copyEvidence.scrutineeItems))
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : NLisp.MacroContractPreservation.MacroTy)
    (token : Nat)
    (isCaseBinder : token ∈ NLisp.CMacroCopy.counterPreservingCaseTokens copiedCases) :
    NLisp.MacroContractPreservation.FreshBinderBoundary source target := by
  have scrutineeCounter := copyEvidence.afterScrutinee_eq_fresh safeScrutinee
  have monotone : fresh ≤ afterScrutinee := by
    rw [← copyCasesMatch.1, ← copyCasesMatch.2.1, scrutineeCounter]
    exact Nat.le_refl _
  exact matchFreshBoundary_ofStateRelation stateRelated copyFresh evidence embedding type
    token isCaseBinder monotone

/-- If the recursive C dispatcher has accepted the match scrutinee, its
    generated source certificate proves exact fresh-counter preservation,
    including nested macro calls. The match binder boundary then follows from
    the state-level scope/counter relation without a caller-supplied numeric
    monotonicity fact. -/
noncomputable def matchFreshBoundary_ofRecursiveScrutinee
    {target : NLisp.ScopedSyntax.Scope}
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {source : NLisp.ScopedSyntax.Scope}
    {caseRows : List NLisp.CMacroCopy.Tree}
    {macros : List String} {copiedCases : List NLisp.CMacroCopy.Tree}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyEvidence : NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidence
      macros caseRows)
    (copyFresh : copyEvidence.fresh = c.fresh)
    (binderEvidence : NLisp.MacroContractPreservation.CTypedMatchBinderTokenEvidence
      macros copyEvidence.fresh copyEvidence.afterScrutinee copyEvidence.final copiedCases)
    (casesMatch : copyEvidence.copiedCases = copiedCases)
    (sourceEvidence : NLisp.MacroContractPreservation.RecursiveMacroCopySource
      macros copyEvidence.holes (.list copyEvidence.scrutineeItems))
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : NLisp.MacroContractPreservation.MacroTy)
    (token : Nat)
    (isCaseBinder : token ∈ NLisp.CMacroCopy.counterPreservingCaseTokens copiedCases) :
    NLisp.MacroContractPreservation.FreshBinderBoundary source target := by
  have scrutineePreserving :=
    NLisp.MacroContractPreservation.RecursiveMacroCopySource.counterPreserving
      macros copyEvidence.holes (.list copyEvidence.scrutineeItems) sourceEvidence
  have afterEq : copyEvidence.afterScrutinee = copyEvidence.fresh :=
    scrutineePreserving copyEvidence.fuel copyEvidence.origin [] copyEvidence.fresh
      copyEvidence.copiedScrutinee copyEvidence.afterScrutinee (by
        change NLisp.CMacroCopy.copyWithMacros macros copyEvidence.fuel copyEvidence.origin
          copyEvidence.holes [] copyEvidence.fresh (.list copyEvidence.scrutineeItems) =
          some (copyEvidence.copiedScrutinee, copyEvidence.afterScrutinee)
        exact copyEvidence.scrutineeCopy)
  have monotone : copyEvidence.fresh ≤ copyEvidence.afterScrutinee := by
    rw [afterEq]
    exact Nat.le_refl _
  have tokenEvidence : NLisp.MacroContractPreservation.CTypedMatchBinderTokenEvidence
      macros copyEvidence.fresh copyEvidence.afterScrutinee copyEvidence.final
      copyEvidence.copiedCases := by
    simpa [casesMatch] using binderEvidence
  exact matchFreshBoundary_ofStateRelation stateRelated copyFresh tokenEvidence embedding
    type token (by simpa [casesMatch] using isCaseBinder) monotone

/-- Checker-facing constructor: recursive source evidence is extracted from
    acceptance of the executable dispatcher checker, so callers need not build
    the evidence tree by hand. -/
noncomputable def matchFreshBoundary_ofDerivedRecursiveScrutinee
    {target : NLisp.ScopedSyntax.Scope}
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {source : NLisp.ScopedSyntax.Scope}
    {caseRows : List NLisp.CMacroCopy.Tree}
    {macros : List String} {copiedCases : List NLisp.CMacroCopy.Tree}
    (stateRelated : ScopeCounterStateRelation target c l)
    (copyEvidence : NLisp.MacroContractPreservation.CTypedMatchCasesCopyEvidence
      macros caseRows)
    (copyFresh : copyEvidence.fresh = c.fresh)
    (binderEvidence : NLisp.MacroContractPreservation.CTypedMatchBinderTokenEvidence
      macros copyEvidence.fresh copyEvidence.afterScrutinee copyEvidence.final copiedCases)
    (casesMatch : copyEvidence.copiedCases = copiedCases)
    (sourceAccepted : (NLisp.MacroContractPreservation.deriveRecursiveMacroCopySource
      macros copyEvidence.holes (.list copyEvidence.scrutineeItems)).isSome = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : NLisp.MacroContractPreservation.MacroTy)
    (token : Nat)
    (isCaseBinder : token ∈ NLisp.CMacroCopy.counterPreservingCaseTokens copiedCases) :
    NLisp.MacroContractPreservation.FreshBinderBoundary source target := by
  cases derived : NLisp.MacroContractPreservation.deriveRecursiveMacroCopySource
      macros copyEvidence.holes (.list copyEvidence.scrutineeItems) with
  | none => simp [derived] at sourceAccepted
  | some sourceEvidence =>
      exact matchFreshBoundary_ofRecursiveScrutinee stateRelated copyEvidence copyFresh
        binderEvidence casesMatch sourceEvidence embedding type token isCaseBinder

structure CTypedTransitionAdapter
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List NLisp.TypedExpansion.Ty)
    (result : NLisp.TypedExpansion.Ty)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop) where
  related : NLisp.MacroReferenceModel.ExpansionState →
    TypedMachineState (NLisp.ScopedSyntax.types target) → Prop
  make : ∀ {c c' l}, related c l →
    NLisp.MacroReferenceModel.CStep rules c c' →
    ∃ step : Boundary rules corresponds source target arguments result,
      ∃ l', leanStep l l' ∧ related c' l' ∧
        step.input = c.tree ∧ step.output = c'.tree

/- A single-edge certificate used to instantiate the adapter.  Unlike the
   existential `make` field above, this record keeps the C edge, its typed
   interpretation, and the Lean edge together.  A producer for the supported
   syntax subset can therefore be checked edge-by-edge and then lifted to a
   whole trace. -/
/- The edge record is intentionally parameterized by the two relation proofs;
   this constructor is the local form needed by a concrete relation predicate.
   It exposes exactly the obligations that cannot be inferred from C syntax
   alone: state correspondence and typed output interpretation. -/
structure CTypedMachineEdgeWitness
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List NLisp.TypedExpansion.Ty)
    (result : NLisp.TypedExpansion.Ty)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop) where
  cSource : NLisp.MacroReferenceModel.ExpansionState
  cTarget : NLisp.MacroReferenceModel.ExpansionState
  cState : NLisp.MacroReferenceModel.CStep rules cSource cTarget
  lSource : TypedMachineState (NLisp.ScopedSyntax.types target)
  lTarget : TypedMachineState (NLisp.ScopedSyntax.types target)
  sourceRelated : related cSource lSource
  targetRelated : related cTarget lTarget
  typedStep : Boundary rules corresponds source target arguments result
  leanEdge : leanStep lSource lTarget
  inputMatches : typedStep.input = cSource.tree
  outputMatches : typedStep.output = cTarget.tree

def CTypedMachineEdgeWitness.toMake
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (produce : ∀ {c c' l}, related c l →
      NLisp.MacroReferenceModel.CStep rules c c' →
      ∃ edge : CTypedMachineEdgeWitness rules corresponds source target arguments result
        leanStep related, edge.lSource = l ∧ edge.cSource = c ∧ edge.cTarget = c') :
    CTypedTransitionAdapter rules corresponds source target arguments result leanStep where
  related := related
  make := by
    intro c c' l relatedSource cState
    obtain ⟨edge, sourceEqual, cSourceEqual, targetEqual⟩ := produce relatedSource cState
    cases sourceEqual
    cases cSourceEqual
    cases targetEqual
    exact ⟨edge.typedStep, edge.lTarget, edge.leanEdge, edge.targetRelated,
      edge.inputMatches, edge.outputMatches⟩

inductive CTypedMachineTrace
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List NLisp.TypedExpansion.Ty)
    (result : NLisp.TypedExpansion.Ty)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop) :
    NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) →
      NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Nat → Prop where
  | done {c l} : related c l →
      CTypedMachineTrace rules corresponds source target arguments result leanStep
        related c l c l 0
  | more {c c' : NLisp.MacroReferenceModel.ExpansionState}
      {cEnd : NLisp.MacroReferenceModel.ExpansionState}
      {l l' lEnd : TypedMachineState (NLisp.ScopedSyntax.types target)}
      {count : Nat} :
      (edge : CTypedMachineEdgeWitness rules corresponds source target arguments result
        leanStep related) →
      l = edge.lSource → c = edge.cSource →
      CTypedMachineTrace rules corresponds source target arguments result leanStep
        related edge.cTarget edge.lTarget cEnd lEnd count →
      CTypedMachineTrace rules corresponds source target arguments result leanStep
        related c l cEnd lEnd (count + 1)

theorem CTypedMachineTrace.toCTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart lEnd : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (trace : CTypedMachineTrace rules corresponds source target arguments result
      leanStep related cStart lStart cEnd lEnd count) :
      NLisp.MacroReferenceModel.CTrace rules cStart cEnd count ∧
      TransitionTrace leanStep lStart lEnd count ∧ related cEnd lEnd := by
  induction trace with
  | done relatedStart => exact ⟨.done _, .done _, relatedStart⟩
  | @more c c' cEnd l l' lEnd count edge sourceEqual cEqual tail ih =>
      cases sourceEqual
      cases cEqual
      exact ⟨.more edge.cState ih.1, .more edge.leanEdge ih.2.1, ih.2.2⟩

def CTypedTransitionAdapter.simulation
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedTransitionAdapter rules corresponds source target arguments result
      leanStep) :
    TransitionSimulation
      NLisp.MacroReferenceModel.ExpansionState
      (TypedMachineState (NLisp.ScopedSyntax.types target))
      (NLisp.MacroReferenceModel.CStep rules)
      leanStep adapter.related where
  simulate := by
    intro c c' l related cStep
    obtain ⟨step, l', leanStep, nextRelated, _inputMatches, _outputMatches⟩ :=
      adapter.make related cStep
    exact ⟨l', leanStep, nextRelated⟩

theorem CTypedTransitionAdapter.simulate_trace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedTransitionAdapter rules corresponds source target arguments result
      leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : TransitionTrace (NLisp.MacroReferenceModel.CStep rules) cStart cEnd count) :
    ∃ lEnd, TransitionTrace leanStep lStart lEnd count ∧ adapter.related cEnd lEnd := by
  exact (adapter.simulation).simulate_trace initial trace

theorem CTypedTransitionAdapter.simulate_cTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedTransitionAdapter rules corresponds source target arguments result
      leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : NLisp.MacroReferenceModel.CTrace rules cStart cEnd count) :
    ∃ lEnd, TransitionTrace leanStep lStart lEnd count ∧ adapter.related cEnd lEnd := by
  rcases adapter.simulate_trace initial (cTrace_to_transitionTrace trace) with
    ⟨lEnd, leanTrace, relatedEnd⟩
  exact ⟨lEnd, leanTrace, relatedEnd⟩

/-- Turn any finite C execution trace into a typed machine trace when the
    adapter can certify each C edge from the current state correspondence. -/
theorem CTypedTransitionAdapter.produce_typed_cTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedTransitionAdapter rules corresponds source target arguments result
      leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : NLisp.MacroReferenceModel.CTrace rules cStart cEnd count) :
    ∃ lEnd,
      CTypedMachineTrace rules corresponds source target arguments result leanStep
        adapter.related cStart lStart cEnd lEnd count ∧ adapter.related cEnd lEnd := by
  induction trace generalizing lStart with
  | done state => exact ⟨lStart, .done initial, initial⟩
  | @more first middle last count cEdge tail ih =>
      obtain ⟨typedStep, lMiddle, leanEdge, relatedMiddle, inputMatches, outputMatches⟩ :=
        adapter.make initial cEdge
      let edge : CTypedMachineEdgeWitness rules corresponds source target arguments result
          leanStep adapter.related :=
        { cSource := first
          cTarget := middle
          cState := cEdge
          lSource := lStart
          lTarget := lMiddle
          sourceRelated := initial
          targetRelated := relatedMiddle
          typedStep := typedStep
          leanEdge := leanEdge
          inputMatches := inputMatches
          outputMatches := outputMatches }
      obtain ⟨lEnd, typedTail, relatedEnd⟩ := ih relatedMiddle
      have fullTrace : CTypedMachineTrace rules corresponds source target arguments result
          leanStep adapter.related first lStart last lEnd (count + 1) := by
        exact @CTypedMachineTrace.more rules corresponds source target arguments result
          leanStep adapter.related first middle last lStart lMiddle lEnd count edge rfl rfl
          typedTail
      exact ⟨lEnd, fullTrace, relatedEnd⟩

/-- Forget the machine counters in a certified typed machine trace while
    retaining its exact sequence of macro-copy steps. -/
theorem CTypedMachineTrace.toCTypedTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart lEnd : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (trace : CTypedMachineTrace rules corresponds source target arguments result
      leanStep related cStart lStart cEnd lEnd count) :
    NLisp.MacroContractPreservation.CTypedTrace rules corresponds source target
      arguments result cStart.tree cEnd.tree := by
  induction trace with
  | @done c l _ => exact .done c.tree
  | @more c c' cEnd l l' lEnd count edge sourceEqual cEqual tail ih =>
      subst l
      subst c
      rw [← edge.outputMatches] at ih
      rw [← edge.inputMatches]
      exact .more edge.typedStep ih

/-- A finite C trace together with a state-consistent typed adapter yields a
    tree-level typed trace and its corresponding `Expands` derivation. -/
theorem CTypedTransitionAdapter.produce_typed_expansion
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedTransitionAdapter rules corresponds source target arguments result
      leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : NLisp.MacroReferenceModel.CTrace rules cStart cEnd count) :
    NLisp.MacroContractPreservation.CTypedTrace rules corresponds source target
      arguments result cStart.tree cEnd.tree ∧
    NLisp.CExpansion.Expands rules cStart.tree cEnd.tree := by
  obtain ⟨lEnd, typedMachineTrace, _relatedEnd⟩ :=
    adapter.produce_typed_cTrace initial trace
  have typedTrace := typedMachineTrace.toCTypedTrace
  exact ⟨typedTrace,
    NLisp.MacroContractPreservation.c_typed_trace_simulates_expands typedTrace⟩

/-- Preserve the final machine-state relation as well as the tree-level trace.
This is the stateful form needed to continue a typed simulation after a finite
C prefix. -/
theorem CTypedTransitionAdapter.produce_typed_expansion_withRelatedEnd
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedTransitionAdapter rules corresponds source target arguments result
      leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : NLisp.MacroReferenceModel.CTrace rules cStart cEnd count) :
    ∃ lEnd,
      NLisp.MacroContractPreservation.CTypedTrace rules corresponds source target
        arguments result cStart.tree cEnd.tree ∧
      adapter.related cEnd lEnd ∧
      NLisp.CExpansion.Expands rules cStart.tree cEnd.tree := by
  obtain ⟨lEnd, typedMachineTrace, relatedEnd⟩ :=
    adapter.produce_typed_cTrace initial trace
  have typedTrace := typedMachineTrace.toCTypedTrace
  exact ⟨lEnd, typedTrace, relatedEnd,
    NLisp.MacroContractPreservation.c_typed_trace_simulates_expands typedTrace⟩

theorem CTypedTransitionAdapter.produce_typed_completed_run
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedTransitionAdapter rules corresponds source target arguments result
      leanStep)
    (fuel fresh : Nat) (input output : NLisp.CMacroCopy.Tree) (finalFresh : Nat)
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (initial : adapter.related ⟨fuel, fresh, input⟩ lStart)
    (accepted : NLisp.MacroReferenceModel.run rules fuel fresh input =
      .completed output finalFresh) :
    NLisp.MacroContractPreservation.CTypedTrace rules corresponds source target
      arguments result input output ∧ NLisp.CExpansion.Expands rules input output := by
  obtain ⟨finish, count, treeEq, _freshEq, cTrace⟩ :=
    NLisp.MacroReferenceModel.run_completed_cTrace rules fuel fresh input output
      finalFresh accepted
  have simulation := adapter.produce_typed_expansion initial cTrace
  rw [treeEq] at simulation
  exact simulation

/-- Completed runs retain a typed machine endpoint related to the exact
terminal C state, in addition to producing the typed trace and `Expands`. -/
theorem CTypedTransitionAdapter.produce_typed_completed_run_withRelatedEnd
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedTransitionAdapter rules corresponds source target arguments result
      leanStep)
    (fuel fresh : Nat) (input output : NLisp.CMacroCopy.Tree) (finalFresh : Nat)
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (initial : adapter.related ⟨fuel, fresh, input⟩ lStart)
    (accepted : NLisp.MacroReferenceModel.run rules fuel fresh input =
      .completed output finalFresh) :
    ∃ finish lEnd,
      finish.tree = output ∧ finish.fresh = finalFresh ∧
      adapter.related finish lEnd ∧
      NLisp.MacroContractPreservation.CTypedTrace rules corresponds source target
        arguments result input finish.tree ∧
      NLisp.CExpansion.Expands rules input finish.tree := by
  obtain ⟨finish, count, treeEq, freshEq, cTrace⟩ :=
    NLisp.MacroReferenceModel.run_completed_cTrace rules fuel fresh input output
      finalFresh accepted
  obtain ⟨lEnd, typedTrace, relatedEnd, expands⟩ :=
    adapter.produce_typed_expansion_withRelatedEnd initial cTrace
  exact ⟨finish, lEnd, treeEq, freshEq, relatedEnd, typedTrace, expands⟩

/-- A fuel-exhausted run also retains a typed machine endpoint. The endpoint
is exactly fuel 0 and still has a C redex, matching the run outcome. -/
theorem CTypedTransitionAdapter.produce_typed_fuelExhausted_run_withRelatedEnd
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty}
    {result : NLisp.TypedExpansion.Ty}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedTransitionAdapter rules corresponds source target arguments result
      leanStep)
    (fuel fresh : Nat) (input output : NLisp.CMacroCopy.Tree) (finalFresh : Nat)
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (initial : adapter.related ⟨fuel, fresh, input⟩ lStart)
    (accepted : NLisp.MacroReferenceModel.run rules fuel fresh input =
      .fuelExhausted output finalFresh) :
    ∃ lEnd,
      NLisp.MacroContractPreservation.CTypedTrace rules corresponds source target
        arguments result input output ∧
      adapter.related ⟨0, finalFresh, output⟩ lEnd ∧
      NLisp.MacroReferenceModel.hasRedex rules output = true ∧
      NLisp.CExpansion.Expands rules input output := by
  obtain ⟨finish, count, cTrace, treeEq, freshEq, fuelEq, redex⟩ :=
    NLisp.MacroReferenceModel.run_fuelExhausted_cTrace rules fuel fresh input output
      finalFresh accepted
  have endpoint : finish = ⟨0, finalFresh, output⟩ := by
    cases finish
    simp_all
  obtain ⟨lEnd, typedTrace, relatedEnd, expands⟩ :=
    adapter.produce_typed_expansion_withRelatedEnd initial cTrace
  subst finish
  exact ⟨lEnd, typedTrace, relatedEnd, redex, expands⟩

/-- One typed C edge whose macro contract may differ from the contracts on
other edges in the same trace. -/
structure CTypedAnyStep
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope) where
  arguments : List NLisp.TypedExpansion.Ty
  result : NLisp.TypedExpansion.Ty
  step : Boundary rules corresponds source target arguments result

/-- A finite typed trace with a potentially different macro contract on each
edge. This is the tree-level trace form for expansions involving multiple
macro signatures. -/
inductive CTypedAnyTrace
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope) :
    NLisp.CMacroCopy.Tree → NLisp.CMacroCopy.Tree → Prop where
  | done (tree : NLisp.CMacroCopy.Tree) : CTypedAnyTrace rules corresponds source target tree tree
  | more {middle last : NLisp.CMacroCopy.Tree}
      (head : CTypedAnyStep rules corresponds source target)
      (tail : CTypedAnyTrace rules corresponds source target head.step.output last) :
      CTypedAnyTrace rules corresponds source target head.step.input last

/- A located typed edge keeps the root contract local while retaining the
   structural C edge that embeds that root rewrite in its enclosing trees.
   This is the boundary required for nested structural steps: a root boundary
   is not falsely identified with the whole source and target trees. -/
structure CTypedLocatedMachineEdgeWitness
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop) where
  cSource : NLisp.MacroReferenceModel.ExpansionState
  cTarget : NLisp.MacroReferenceModel.ExpansionState
  cState : NLisp.MacroReferenceModel.CStep rules cSource cTarget
  located : NLisp.MacroReferenceModel.RootLocatedStep rules
    cSource.fuel cSource.fresh cTarget.fresh cSource.tree cTarget.tree
  rootInput : NLisp.CMacroCopy.Tree
  rootOutput : NLisp.CMacroCopy.Tree
  rootEvidence : NLisp.MacroReferenceModel.RootExpansionEvidence rules
    cSource.fuel cSource.fresh rootInput rootOutput cTarget.fresh
  rootSelectionMatches :
    (⟨rootInput, rootOutput, rootEvidence⟩ :
      Σ rootInput : NLisp.CMacroCopy.Tree,
        Σ rootOutput : NLisp.CMacroCopy.Tree,
          NLisp.MacroReferenceModel.RootExpansionEvidence rules
            cSource.fuel cSource.fresh rootInput rootOutput cTarget.fresh) =
      located.rootPackage
  arguments : List NLisp.TypedExpansion.Ty
  result : NLisp.TypedExpansion.Ty
  typedRoot : Boundary rules corresponds source target arguments result
  rootOriginMatches : typedRoot.origin = rootEvidence.origin
  rootFuelMatches : typedRoot.fuel = cSource.fuel
  rootFreshMatches : typedRoot.fresh = cSource.fresh
  rootFinalMatches : typedRoot.final = cTarget.fresh
  rootRuleMatches : typedRoot.rule = rootEvidence.rule
  rootInputMatches : typedRoot.input = rootInput
  rootOutputMatches : typedRoot.output = rootOutput
  rootTemplateMatches : typedRoot.template = rootEvidence.template
  rootHolesMatches : typedRoot.holes = rootEvidence.holes
  lSource : TypedMachineState (NLisp.ScopedSyntax.types target)
  lTarget : TypedMachineState (NLisp.ScopedSyntax.types target)
  sourceRelated : related cSource lSource
  targetRelated : related cTarget lTarget
  leanEdge : leanStep lSource lTarget

/- The producer obligations are explicit: each structural C edge must expose
   its located root, a typed contract for that root, and a typed interpretation
   of both whole machine states. -/
structure CTypedLocatedTransitionAdapter
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop) where
  related : NLisp.MacroReferenceModel.ExpansionState →
    TypedMachineState (NLisp.ScopedSyntax.types target) → Prop
  make : ∀ {c c' l}, related c l → NLisp.MacroReferenceModel.CStep rules c c' →
    ∃ edge : CTypedLocatedMachineEdgeWitness rules corresponds source target
      leanStep related, edge.lSource = l ∧ edge.cSource = c ∧ edge.cTarget = c'

/-- A finite C trace retaining the root location, typed root step, enclosing C
    transition, and typed machine transition for every edge. This is the trace
    form for structural C steps whose rewritten root may be nested. -/
inductive CTypedLocatedMachineTrace
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop) :
    NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) →
      NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Nat → Prop where
  | done {c l} : related c l →
      CTypedLocatedMachineTrace rules corresponds source target leanStep related
        c l c l 0
  | more {cEnd : NLisp.MacroReferenceModel.ExpansionState}
      {lEnd : TypedMachineState (NLisp.ScopedSyntax.types target)}
      {count : Nat}
      (edge : CTypedLocatedMachineEdgeWitness rules corresponds source target
        leanStep related)
      (tail : CTypedLocatedMachineTrace rules corresponds source target leanStep
        related edge.cTarget edge.lTarget cEnd lEnd count) :
      CTypedLocatedMachineTrace rules corresponds source target leanStep related
        edge.cSource edge.lSource cEnd lEnd (count + 1)

theorem CTypedLocatedMachineTrace.toCTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart lEnd : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (trace : CTypedLocatedMachineTrace rules corresponds source target leanStep
      related cStart lStart cEnd lEnd count) :
    NLisp.MacroReferenceModel.CTrace rules cStart cEnd count := by
  induction trace with
  | done _ => exact .done _
  | more edge tail ih => exact .more edge.cState ih

theorem CTypedLocatedMachineTrace.toLeanTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart lEnd : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (trace : CTypedLocatedMachineTrace rules corresponds source target leanStep
      related cStart lStart cEnd lEnd count) :
    TransitionTrace leanStep lStart lEnd count := by
  induction trace with
  | done _ => exact .done _
  | more edge tail ih => exact .more edge.leanEdge ih

theorem CTypedLocatedMachineTrace.toExpands
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart lEnd : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (trace : CTypedLocatedMachineTrace rules corresponds source target leanStep
      related cStart lStart cEnd lEnd count) :
    NLisp.CExpansion.Expands rules cStart.tree cEnd.tree :=
  trace.toCTrace.toExpands

theorem CTypedLocatedTransitionAdapter.produce_typed_located_cTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedLocatedTransitionAdapter rules corresponds source target leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : NLisp.MacroReferenceModel.CTrace rules cStart cEnd count) :
    ∃ lEnd,
      CTypedLocatedMachineTrace rules corresponds source target leanStep adapter.related
        cStart lStart cEnd lEnd count ∧
      NLisp.CExpansion.Expands rules cStart.tree cEnd.tree := by
  induction trace generalizing lStart with
  | done state =>
      exact ⟨lStart, .done initial, .refl state.tree⟩
  | @more first middle last count cEdge tail ih =>
      obtain ⟨edge, lMatches, cSourceMatches, cTargetMatches⟩ :=
        adapter.make (c := first) (c' := middle) (l := lStart) initial cEdge
      cases lMatches
      cases cSourceMatches
      cases cTargetMatches
      obtain ⟨lEnd, typedTail, expandsTail⟩ := ih edge.targetRelated
      exact ⟨lEnd, .more edge typedTail,
        .trans (NLisp.MacroReferenceModel.cStep_expands rules edge.cState) expandsTail⟩

/- Semantic result expected from a root producer after location extraction.
   The producer supplies typing and Lean-state facts; root provenance and
   agreement of every C certificate field are indexed by the extracted path. -/
structure CTypedLocatedRootInterpretation
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (cSource cTarget : NLisp.MacroReferenceModel.ExpansionState)
    (lSource : TypedMachineState (NLisp.ScopedSyntax.types target))
    (located : NLisp.MacroReferenceModel.RootLocatedStep rules
      cSource.fuel cSource.fresh cTarget.fresh cSource.tree cTarget.tree) where
  arguments : List NLisp.TypedExpansion.Ty
  result : NLisp.TypedExpansion.Ty
  typedRoot : Boundary rules corresponds source target arguments result
  rootOriginMatches : typedRoot.origin = located.rootPackage.2.2.origin
  rootFuelMatches : typedRoot.fuel = cSource.fuel
  rootFreshMatches : typedRoot.fresh = cSource.fresh
  rootFinalMatches : typedRoot.final = cTarget.fresh
  rootRuleMatches : typedRoot.rule = located.rootPackage.2.2.rule
  rootInputMatches : typedRoot.input = located.rootPackage.1
  rootOutputMatches : typedRoot.output = located.rootPackage.2.1
  rootTemplateMatches : typedRoot.template = located.rootPackage.2.2.template
  rootHolesMatches : typedRoot.holes = located.rootPackage.2.2.holes
  lTarget : TypedMachineState (NLisp.ScopedSyntax.types target)
  targetRelated : related cTarget lTarget
  leanEdge : leanStep lSource lTarget

/- Build the structural adapter from a producer for the root semantics. The
   C location, root package, and root evidence alignment are generated from
   the C edge itself. -/
def CTypedLocatedTransitionAdapter.ofRootProducer
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (produce : ∀ {c c' l}
      (located : NLisp.MacroReferenceModel.RootLocatedStep rules
        c.fuel c.fresh c'.fresh c.tree c'.tree),
      related c l →
      CTypedLocatedRootInterpretation rules corresponds source target leanStep
        related c c' l located) :
    CTypedLocatedTransitionAdapter rules corresponds source target leanStep where
  related := related
  make := by
    intro c c' l sourceRelated cState
    let located := cState.rootLocated
    let interpretation := produce located sourceRelated
    let root := located.rootPackage
    refine ⟨{
      cSource := c
      cTarget := c'
      cState := cState
      located := located
      rootInput := root.1
      rootOutput := root.2.1
      rootEvidence := root.2.2
      rootSelectionMatches := rfl
      arguments := interpretation.arguments
      result := interpretation.result
      typedRoot := interpretation.typedRoot
      rootOriginMatches := interpretation.rootOriginMatches
      rootFuelMatches := interpretation.rootFuelMatches
      rootFreshMatches := interpretation.rootFreshMatches
      rootFinalMatches := interpretation.rootFinalMatches
      rootRuleMatches := interpretation.rootRuleMatches
      rootInputMatches := interpretation.rootInputMatches
      rootOutputMatches := interpretation.rootOutputMatches
      rootTemplateMatches := interpretation.rootTemplateMatches
      rootHolesMatches := interpretation.rootHolesMatches
      lSource := l
      lTarget := interpretation.lTarget
      sourceRelated := sourceRelated
      targetRelated := interpretation.targetRelated
      leanEdge := interpretation.leanEdge }, rfl, rfl, rfl⟩

/- Root data for the output-reader path. Unlike the recursive-template
   producer, this path reads the actual copied root output, so it can cover
   typed forms whose C copy operation performs binder freshening (including
   the match reader) without requiring a supported-template copy equation. -/
structure CTypedLocatedReadableRootData
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (cSource cTarget : NLisp.MacroReferenceModel.ExpansionState)
    (lSource : TypedMachineState (NLisp.ScopedSyntax.types target))
    (rootInput rootOutput : NLisp.CMacroCopy.Tree)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
      cSource.fuel cSource.fresh rootInput rootOutput cTarget.fresh) where
  arguments : List NLisp.TypedExpansion.Ty
  result : NLisp.TypedExpansion.Ty
  typed : NLisp.MacroContractPreservation.TypedMacroStep
    (NLisp.ScopedSyntax.types target) arguments result
  outputExpr : NLisp.MacroContractPreservation.MacroExpr
    (NLisp.ScopedSyntax.types target) result
  outputRead : NLisp.MacroContractPreservation.readTypedOutput environment
    rootOutput = some ⟨result, outputExpr⟩
  typedOutput : typed.output.erase = outputExpr.erase
  duplicatedHole : Option
    (NLisp.MacroContractPreservation.TypedHoleDuplicationCondition
      (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
      root.holes root.template typed)
  scopeBoundary : NLisp.MacroContractPreservation.CTypedScopeBoundary source target
  lTarget : TypedMachineState (NLisp.ScopedSyntax.types target)
  targetRelated : related cTarget lTarget
  leanEdge : leanStep lSource lTarget

theorem readTypedOutput_exists
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (tree : NLisp.CMacroCopy.Tree)
    (readable : (NLisp.MacroContractPreservation.readTypedOutput environment tree).isSome = true) :
    ∃ output : Σ result, NLisp.MacroContractPreservation.MacroExpr
      (NLisp.ScopedSyntax.types target) result,
      NLisp.MacroContractPreservation.readTypedOutput environment tree = some output := by
  cases readResult : NLisp.MacroContractPreservation.readTypedOutput environment tree with
  | none => simp [readResult] at readable
  | some output => exact ⟨output, rfl⟩

noncomputable def chooseReadTypedOutput
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (tree : NLisp.CMacroCopy.Tree)
    (readable : (NLisp.MacroContractPreservation.readTypedOutput environment tree).isSome = true) :
    Σ result, NLisp.MacroContractPreservation.MacroExpr
      (NLisp.ScopedSyntax.types target) result :=
  Classical.choose (readTypedOutput_exists environment tree readable)

theorem chooseReadTypedOutput_spec
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (tree : NLisp.CMacroCopy.Tree)
    (readable : (NLisp.MacroContractPreservation.readTypedOutput environment tree).isSome = true) :
    NLisp.MacroContractPreservation.readTypedOutput environment tree =
      some (chooseReadTypedOutput environment tree readable) := by
  exact Classical.choose_spec (readTypedOutput_exists environment tree readable)

/- A lower-ceremony readable-root provider. It supplies only that the actual
   copied root output is readable; its result type, expression and exact reader
   equation are selected and verified here. -/
structure CTypedLocatedReadableRootDataAuto
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (cSource cTarget : NLisp.MacroReferenceModel.ExpansionState)
    (lSource : TypedMachineState (NLisp.ScopedSyntax.types target))
    (rootInput rootOutput : NLisp.CMacroCopy.Tree)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
      cSource.fuel cSource.fresh rootInput rootOutput cTarget.fresh) where
  arguments : List NLisp.TypedExpansion.Ty
  outputReadable :
    (NLisp.MacroContractPreservation.readTypedOutput environment rootOutput).isSome = true
  typed : NLisp.MacroContractPreservation.TypedMacroStep
    (NLisp.ScopedSyntax.types target) arguments
    (chooseReadTypedOutput environment rootOutput outputReadable).1
  typedOutput : typed.output.erase =
    (chooseReadTypedOutput environment rootOutput outputReadable).2.erase
  duplicatedHole : Option
    (NLisp.MacroContractPreservation.TypedHoleDuplicationCondition
      (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
      root.holes root.template typed)
  embedding : NLisp.ScopedSyntax.Embedding source target
  lTarget : TypedMachineState (NLisp.ScopedSyntax.types target)
  targetRelated : related cTarget lTarget
  leanEdge : leanStep lSource lTarget

/- Connect the output reader to the located C-step adapter. The provider only
   supplies the typed macro contract and state/semantic obligations; the
   typed root boundary and every C certificate field are assembled here. -/
def CTypedLocatedTransitionAdapter.ofReadableOutputRootProducer
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (produce : ∀ {c c' : NLisp.MacroReferenceModel.ExpansionState}
      {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
      (rootInput rootOutput : NLisp.CMacroCopy.Tree)
      (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
        c.fuel c.fresh rootInput rootOutput c'.fresh),
      related c l →
      CTypedLocatedReadableRootData rules source target environment leanStep
        related c c' l rootInput rootOutput root) :
    CTypedLocatedTransitionAdapter rules
      (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
      source target leanStep := by
  apply CTypedLocatedTransitionAdapter.ofRootProducer
    rules (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
      source target leanStep related
  intro c c' l located sourceRelated
  let package := located.rootPackage
  let root := package.2.2
  let data := produce package.1 package.2.1 root sourceRelated
  let typedRoot := NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional
    rules source target environment data.arguments data.result c.fuel c.fresh
    package.1 package.2.1 c'.fresh root data.typed data.outputExpr data.outputRead
    data.typedOutput data.duplicatedHole data.scopeBoundary
  exact {
    arguments := data.arguments
    result := data.result
    typedRoot := typedRoot
    rootOriginMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional]
    rootFuelMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional]
    rootFreshMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional]
    rootFinalMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional]
    rootRuleMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional]
    rootInputMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional]
    rootOutputMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional]
    rootTemplateMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional]
    rootHolesMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithOutputReaderOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional]
    lTarget := data.lTarget
    targetRelated := data.targetRelated
    leanEdge := data.leanEdge }

def CTypedLocatedTransitionAdapter.ofReadableOutputRootProducerAuto
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (produce : ∀ {c c' : NLisp.MacroReferenceModel.ExpansionState}
      {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
      (rootInput rootOutput : NLisp.CMacroCopy.Tree)
      (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
        c.fuel c.fresh rootInput rootOutput c'.fresh),
      related c l →
      CTypedLocatedReadableRootDataAuto rules source target environment leanStep
        related c c' l rootInput rootOutput root) :
    CTypedLocatedTransitionAdapter rules
      (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
      source target leanStep := by
  apply CTypedLocatedTransitionAdapter.ofReadableOutputRootProducer
    rules source target environment leanStep related
  intro c c' l rootInput rootOutput root sourceRelated
  let data := produce rootInput rootOutput root sourceRelated
  let outputValue := chooseReadTypedOutput environment rootOutput data.outputReadable
  exact {
    arguments := data.arguments
    result := outputValue.1
    typed := data.typed
    outputExpr := outputValue.2
    outputRead := chooseReadTypedOutput_spec environment rootOutput data.outputReadable
    typedOutput := data.typedOutput
    duplicatedHole := data.duplicatedHole
    scopeBoundary := .noFreshBinder data.embedding
    lTarget := data.lTarget
    targetRelated := data.targetRelated
    leanEdge := data.leanEdge }

/- A state-shaped variant fixes the target state's syntax and fresh counter to
   the actual C target. The producer retains only the typed term and its
   semantic relation/step obligations. -/
structure CTypedLocatedReadableRootStateDataAuto
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (cSource cTarget : NLisp.MacroReferenceModel.ExpansionState)
    (lSource : TypedMachineState (NLisp.ScopedSyntax.types target))
    (rootInput rootOutput : NLisp.CMacroCopy.Tree)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
      cSource.fuel cSource.fresh rootInput rootOutput cTarget.fresh) where
  arguments : List NLisp.TypedExpansion.Ty
  outputReadable :
    (NLisp.MacroContractPreservation.readTypedOutput environment rootOutput).isSome = true
  typed : NLisp.MacroContractPreservation.TypedMacroStep
    (NLisp.ScopedSyntax.types target) arguments
    (chooseReadTypedOutput environment rootOutput outputReadable).1
  typedOutput : typed.output.erase =
    (chooseReadTypedOutput environment rootOutput outputReadable).2.erase
  duplicatedHole : Option
    (NLisp.MacroContractPreservation.TypedHoleDuplicationCondition
      (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
      root.holes root.template typed)
  embedding : NLisp.ScopedSyntax.Embedding source target
  targetTerm : NLisp.TypedExpansion.Term
  targetType : NLisp.TypedExpansion.Ty
  targetTyped : NLisp.TypedExpansion.HasType (NLisp.ScopedSyntax.types target)
    targetTerm targetType
  targetRelated : related cTarget
    ⟨cTarget.tree, cTarget.fresh, targetTerm, targetType, targetTyped⟩
  leanEdge : leanStep lSource
    ⟨cTarget.tree, cTarget.fresh, targetTerm, targetType, targetTyped⟩

def CTypedLocatedTransitionAdapter.ofReadableOutputRootStateProducerAuto
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (produce : ∀ {c c' : NLisp.MacroReferenceModel.ExpansionState}
      {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
      (rootInput rootOutput : NLisp.CMacroCopy.Tree)
      (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
        c.fuel c.fresh rootInput rootOutput c'.fresh),
      related c l →
      CTypedLocatedReadableRootStateDataAuto rules source target environment
        leanStep related c c' l rootInput rootOutput root) :
    CTypedLocatedTransitionAdapter rules
      (NLisp.MacroContractPreservation.typedOutputCorresponds environment)
      source target leanStep := by
  apply CTypedLocatedTransitionAdapter.ofReadableOutputRootProducerAuto
    rules source target environment leanStep related
  intro c c' l rootInput rootOutput root sourceRelated
  let data := produce rootInput rootOutput root sourceRelated
  exact {
    arguments := data.arguments
    outputReadable := data.outputReadable
    typed := data.typed
    typedOutput := data.typedOutput
    duplicatedHole := data.duplicatedHole
    embedding := data.embedding
    lTarget := ⟨c'.tree, c'.fresh, data.targetTerm, data.targetType, data.targetTyped⟩
    targetRelated := data.targetRelated
    leanEdge := data.leanEdge }

/- Remaining semantic obligations for roots accepted by the recursive
   classifier. Copy and template evidence are deliberately absent: the
   adapter constructor below generates them from `classificationSucceeds`. -/
structure CTypedLocatedRecursiveRootData
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (cSource cTarget : NLisp.MacroReferenceModel.ExpansionState)
    (lSource : TypedMachineState (NLisp.ScopedSyntax.types target))
    (rootInput rootOutput : NLisp.CMacroCopy.Tree)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
      cSource.fuel cSource.fresh rootInput rootOutput cTarget.fresh) where
  arguments : List NLisp.TypedExpansion.Ty
  result : NLisp.TypedExpansion.Ty
  classificationSucceeds :
    (NLisp.MacroContractPreservation.classifyRecursiveMacroCopy
      (NLisp.CMacroCopy.macroNames rules) root.holes root.template).isSome = true
  typed : NLisp.MacroContractPreservation.TypedMacroStep
    (NLisp.ScopedSyntax.types target) arguments result
  typedOutputCorresponds : ∀ template,
    NLisp.MacroContractPreservation.classifyRecursiveMacroCopy
      (NLisp.CMacroCopy.macroNames rules) root.holes root.template =
        some template →
    ∀ outputTree,
      NLisp.MacroContractPreservation.supportedCopy root.holes root.origin template =
        some outputTree → corresponds outputTree typed.output.erase
  duplicatedHole : NLisp.MacroContractPreservation.TypedHoleDuplicationCondition
    corresponds root.holes root.template typed
  scopeBoundary : NLisp.MacroContractPreservation.CTypedScopeBoundary source target
  lTarget : TypedMachineState (NLisp.ScopedSyntax.types target)
  targetRelated : related cTarget lTarget
  leanEdge : leanStep lSource lTarget

/- Root semantics for the fresh-lambda branch. The data contains syntax and
   scope facts, while the copy acceptance is derived from `root.copied`. -/
structure CTypedLocatedLambdaRootData
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (cSource cTarget : NLisp.MacroReferenceModel.ExpansionState)
    (lSource : TypedMachineState (NLisp.ScopedSyntax.types target))
    (rootInput rootOutput : NLisp.CMacroCopy.Tree)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
      cSource.fuel cSource.fresh rootInput rootOutput cTarget.fresh) where
  arguments : List NLisp.TypedExpansion.Ty
  result : NLisp.TypedExpansion.Ty
  copyFuel : Nat
  fuelEq : cSource.fuel = copyFuel + 1
  lambdaHead : NLisp.CMacroCopy.Atom
  parameters : List NLisp.CMacroCopy.Tree
  resultTree : NLisp.CMacroCopy.Tree
  bodyTree : NLisp.CMacroCopy.Tree
  templateShape : root.template = .list
    [.atom lambdaHead, .list parameters, resultTree, bodyTree]
  lambdaForm : lambdaHead.name = "lambda"
  lambdaNotMacro : (NLisp.CMacroCopy.macroNames rules).contains lambdaHead.name = false
  lambdaNotHole : (NLisp.CMacroCopy.lookup lambdaHead.name root.holes).isNone = true
  originalNames : List String
  parameterNamesMatch : NLisp.CMacroCopy.parameterNames parameters = some originalNames
  parametersDistinct : NLisp.Lexical.distinctNames originalNames = true
  embedding : NLisp.ScopedSyntax.Embedding source target
  freshBinding : NLisp.ScopedSyntax.Binding
  freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target)
  typed : NLisp.MacroContractPreservation.TypedMacroStep
    (NLisp.ScopedSyntax.types target) arguments result
  outputCorresponds : corresponds rootOutput typed.output.erase
  duplicatedHole : NLisp.MacroContractPreservation.TypedHoleDuplicationCondition
    corresponds root.holes root.template typed
  lTarget : TypedMachineState (NLisp.ScopedSyntax.types target)
  targetRelated : related cTarget lTarget
  leanEdge : leanStep lSource lTarget

/- Fully combine automatic recursive-template copy evidence with structural
   root-location extraction. This supplies a typed located adapter for the
   recursive classifier subset without per-edge template or copy witnesses. -/
def CTypedLocatedTransitionAdapter.ofRecursiveRootProducer
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (produce : ∀ {c c' : NLisp.MacroReferenceModel.ExpansionState}
      {l : TypedMachineState (NLisp.ScopedSyntax.types target)}
      (rootInput rootOutput : NLisp.CMacroCopy.Tree)
      (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
        c.fuel c.fresh rootInput rootOutput c'.fresh),
      related c l →
      CTypedLocatedRecursiveRootData rules corresponds source target leanStep
        related c c' l rootInput rootOutput root) :
    CTypedLocatedTransitionAdapter rules corresponds source target leanStep := by
  apply CTypedLocatedTransitionAdapter.ofRootProducer
    rules corresponds source target leanStep related
  intro c c' l located sourceRelated
  let package := located.rootPackage
  let root := package.2.2
  let data := produce package.1 package.2.1 root sourceRelated
  cases classified : NLisp.MacroContractPreservation.classifyRecursiveMacroCopy
      (NLisp.CMacroCopy.macroNames rules) root.holes root.template with
  | none =>
      have h := data.classificationSucceeds
      simp [classified] at h
  | some template =>
      let typedRoot := NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate
        rules corresponds source target data.arguments data.result
        c.fuel c.fresh package.1 package.2.1 c'.fresh root template classified
        data.typed (data.typedOutputCorresponds template classified)
        data.duplicatedHole data.scopeBoundary
      exact {
        arguments := data.arguments
        result := data.result
        typedRoot := typedRoot
        rootOriginMatches := by simp [typedRoot,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
        rootFuelMatches := by simp [typedRoot,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
        rootFreshMatches := by simp [typedRoot,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
        rootFinalMatches := by simp [typedRoot,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
        rootRuleMatches := by simp [typedRoot,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
        rootInputMatches := by simp [typedRoot,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
        rootOutputMatches := by simp [typedRoot,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
        rootTemplateMatches := by simp [typedRoot,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
        rootHolesMatches := by simp [typedRoot,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedRecursiveTemplate,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
        lTarget := data.lTarget
        targetRelated := data.targetRelated
        leanEdge := data.leanEdge }

/- The parallel constructor for lambda roots. Its fresh-binder copy evidence
   comes directly from the located root certificate, then the typed boundary
   and structural edge are assembled automatically. -/
def CTypedLocatedTransitionAdapter.ofFreshLambdaRootProducer
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (related : NLisp.MacroReferenceModel.ExpansionState →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop)
    (produce : ∀ {c c' l}
      (rootInput rootOutput : NLisp.CMacroCopy.Tree)
      (root : NLisp.MacroReferenceModel.RootExpansionEvidence rules
        c.fuel c.fresh rootInput rootOutput c'.fresh),
      related c l →
      CTypedLocatedLambdaRootData rules corresponds source target leanStep
        related c c' l rootInput rootOutput root) :
    CTypedLocatedTransitionAdapter rules corresponds source target leanStep := by
  apply CTypedLocatedTransitionAdapter.ofRootProducer
    rules corresponds source target leanStep related
  intro c c' l located sourceRelated
  let package := located.rootPackage
  let root := package.2.2
  let data := produce package.1 package.2.1 root sourceRelated
  let typedRoot := NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate
    rules corresponds source target data.arguments data.result
    c.fuel c.fresh package.1 package.2.1 c'.fresh root
    data.copyFuel data.fuelEq data.lambdaHead data.parameters data.resultTree
    data.bodyTree data.templateShape data.lambdaForm data.lambdaNotMacro
    data.lambdaNotHole data.originalNames data.parameterNamesMatch
    data.parametersDistinct data.embedding data.freshBinding data.freshScopeValid
    data.typed data.outputCorresponds data.duplicatedHole
  exact {
    arguments := data.arguments
    result := data.result
    typedRoot := typedRoot
    rootOriginMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate,
      NLisp.MacroContractPreservation.CTypedFreshLambdaEvidence.ofRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
    rootFuelMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate,
      NLisp.MacroContractPreservation.CTypedFreshLambdaEvidence.ofRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
    rootFreshMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate,
      NLisp.MacroContractPreservation.CTypedFreshLambdaEvidence.ofRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
    rootFinalMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate,
      NLisp.MacroContractPreservation.CTypedFreshLambdaEvidence.ofRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
    rootRuleMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate,
      NLisp.MacroContractPreservation.CTypedFreshLambdaEvidence.ofRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
    rootInputMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate,
      NLisp.MacroContractPreservation.CTypedFreshLambdaEvidence.ofRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
    rootOutputMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate,
      NLisp.MacroContractPreservation.CTypedFreshLambdaEvidence.ofRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
    rootTemplateMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate,
      NLisp.MacroContractPreservation.CTypedFreshLambdaEvidence.ofRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
    rootHolesMatches := by simp [typedRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRoot_withClassifiedLambdaTemplate,
      NLisp.MacroContractPreservation.CTypedFreshLambdaEvidence.ofRoot,
      NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundary,
          NLisp.MacroContractPreservation.CTypedStep.ofRootWithScopeBoundaryOptional,
          NLisp.MacroContractPreservation.CTypedStep.ofRoot]
    lTarget := data.lTarget
    targetRelated := data.targetRelated
    leanEdge := data.leanEdge }

theorem CTypedLocatedTransitionAdapter.produce_typed_cTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedLocatedTransitionAdapter rules corresponds source target leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : NLisp.MacroReferenceModel.CTrace rules cStart cEnd count) :
    ∃ lEnd, TransitionTrace leanStep lStart lEnd count ∧
      adapter.related cEnd lEnd := by
  induction trace generalizing lStart with
  | done state => exact ⟨lStart, .done lStart, initial⟩
  | @more first middle last count cEdge tail ih =>
      obtain ⟨edge, lMatches, cSourceMatches, cTargetMatches⟩ :=
        adapter.make (c := first) (c' := middle) (l := lStart) initial cEdge
      cases lMatches
      cases cSourceMatches
      cases cTargetMatches
      obtain ⟨lEnd, leanTail, relatedEnd⟩ := ih edge.targetRelated
      exact ⟨lEnd, .more edge.leanEdge leanTail, relatedEnd⟩

theorem CTypedLocatedTransitionAdapter.produce_typed_expansion
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedLocatedTransitionAdapter rules corresponds source target leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : NLisp.MacroReferenceModel.CTrace rules cStart cEnd count) :
    ∃ lEnd, TransitionTrace leanStep lStart lEnd count ∧
      adapter.related cEnd lEnd ∧
      NLisp.CExpansion.Expands rules cStart.tree cEnd.tree := by
  obtain ⟨lEnd, leanTrace, relatedEnd⟩ :=
    adapter.produce_typed_cTrace initial trace
  exact ⟨lEnd, leanTrace, relatedEnd, trace.toExpands⟩

theorem CTypedAnyTrace.simulates_expands
    (trace : CTypedAnyTrace rules corresponds source target input output) :
    NLisp.CExpansion.Expands rules input output := by
  induction trace with
  | done tree => exact .refl tree
  | more head tail ih => exact .trans head.step.expands ih

/-- State-level producer for heterogeneous typed traces. Each C edge may
select its own argument and result types, while the state relation ties those
typed interpretations to the actual C endpoints. -/
structure CTypedAnyTransitionAdapter
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop) where
  related : NLisp.MacroReferenceModel.ExpansionState →
    TypedMachineState (NLisp.ScopedSyntax.types target) → Prop
  make : ∀ {c c' l}, related c l → NLisp.MacroReferenceModel.CStep rules c c' →
    ∃ arguments result,
      ∃ step : Boundary rules corresponds source target arguments result,
      ∃ l', leanStep l l' ∧ related c' l' ∧
        step.input = c.tree ∧ step.output = c'.tree

theorem CTypedAnyTransitionAdapter.produce_typed_cTrace
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedAnyTransitionAdapter rules corresponds source target leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : NLisp.MacroReferenceModel.CTrace rules cStart cEnd count) :
    ∃ lEnd,
      CTypedAnyTrace rules corresponds source target cStart.tree cEnd.tree ∧
      TransitionTrace leanStep lStart lEnd count ∧
      adapter.related cEnd lEnd := by
  induction trace generalizing lStart with
  | done state => exact ⟨lStart, .done state.tree, .done lStart, initial⟩
  | @more first middle last count cEdge tail ih =>
      obtain ⟨arguments, result, typedStep, lMiddle, leanEdge, relatedMiddle,
        inputMatches, outputMatches⟩ := adapter.make initial cEdge
      obtain ⟨lEnd, typedTail, leanTail, relatedEnd⟩ := ih relatedMiddle
      have typedTail' : CTypedAnyTrace rules corresponds source target
          typedStep.output last.tree := by
        rw [outputMatches]
        exact typedTail
      have typedTrace : CTypedAnyTrace rules corresponds source target
          first.tree last.tree := by
        rw [← inputMatches]
        change CTypedAnyTrace rules corresponds source target
          typedStep.input last.tree
        exact @CTypedAnyTrace.more rules corresponds source target
          typedStep.output last.tree ⟨arguments, result, typedStep⟩ typedTail'
      exact ⟨lEnd, typedTrace, .more leanEdge leanTail, relatedEnd⟩

theorem CTypedAnyTransitionAdapter.produce_typed_expansion
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedAnyTransitionAdapter rules corresponds source target leanStep)
    {cStart cEnd : NLisp.MacroReferenceModel.ExpansionState}
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    {count : Nat}
    (initial : adapter.related cStart lStart)
    (trace : NLisp.MacroReferenceModel.CTrace rules cStart cEnd count) :
    ∃ lEnd,
      CTypedAnyTrace rules corresponds source target cStart.tree cEnd.tree ∧
      TransitionTrace leanStep lStart lEnd count ∧
      adapter.related cEnd lEnd ∧
      NLisp.CExpansion.Expands rules cStart.tree cEnd.tree := by
  obtain ⟨lEnd, typedTrace, leanTrace, relatedEnd⟩ :=
    adapter.produce_typed_cTrace initial trace
  exact ⟨lEnd, typedTrace, leanTrace, relatedEnd, typedTrace.simulates_expands⟩

theorem CTypedAnyTransitionAdapter.produce_typed_completed_run_withRelatedEnd
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedAnyTransitionAdapter rules corresponds source target leanStep)
    (fuel fresh : Nat) (input output : NLisp.CMacroCopy.Tree) (finalFresh : Nat)
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (initial : adapter.related ⟨fuel, fresh, input⟩ lStart)
    (accepted : NLisp.MacroReferenceModel.run rules fuel fresh input =
      .completed output finalFresh) :
    ∃ finish count lEnd,
      finish.tree = output ∧ finish.fresh = finalFresh ∧
      adapter.related finish lEnd ∧
      CTypedAnyTrace rules corresponds source target input finish.tree ∧
      TransitionTrace leanStep lStart lEnd count ∧
      NLisp.CExpansion.Expands rules input finish.tree := by
  obtain ⟨finish, count, treeEq, freshEq, cTrace⟩ :=
    NLisp.MacroReferenceModel.run_completed_cTrace rules fuel fresh input output
      finalFresh accepted
  obtain ⟨lEnd, typedTrace, leanTrace, relatedEnd⟩ :=
    adapter.produce_typed_cTrace initial cTrace
  exact ⟨finish, count, lEnd, treeEq, freshEq, relatedEnd, typedTrace, leanTrace,
    typedTrace.simulates_expands⟩

/-- A fuel-exhausted run retains a typed heterogeneous trace for its complete
successful prefix and relates the terminal typed state to the exact C state
at fuel zero. The remaining-redex fact comes from the run certificate. -/
theorem CTypedAnyTransitionAdapter.produce_typed_fuelExhausted_run_withRelatedEnd
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedAnyTransitionAdapter rules corresponds source target leanStep)
    (fuel fresh : Nat) (input output : NLisp.CMacroCopy.Tree) (finalFresh : Nat)
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (initial : adapter.related ⟨fuel, fresh, input⟩ lStart)
    (accepted : NLisp.MacroReferenceModel.run rules fuel fresh input =
      .fuelExhausted output finalFresh) :
    ∃ finish count lEnd,
      finish.tree = output ∧ finish.fresh = finalFresh ∧ finish.fuel = 0 ∧
      adapter.related finish lEnd ∧
      CTypedAnyTrace rules corresponds source target input finish.tree ∧
      TransitionTrace leanStep lStart lEnd count ∧
      NLisp.MacroReferenceModel.hasRedex rules finish.tree = true ∧
      NLisp.CExpansion.Expands rules input finish.tree := by
  obtain ⟨finish, count, cTrace, treeEq, freshEq, fuelEq, redex⟩ :=
    NLisp.MacroReferenceModel.run_fuelExhausted_cTrace rules fuel fresh input output
      finalFresh accepted
  obtain ⟨lEnd, typedTrace, leanTrace, relatedEnd⟩ :=
    adapter.produce_typed_cTrace initial cTrace
  have redexAtFinish : NLisp.MacroReferenceModel.hasRedex rules finish.tree = true := by
    simpa [treeEq] using redex
  exact ⟨finish, count, lEnd, treeEq, freshEq, fuelEq, relatedEnd, typedTrace,
    leanTrace, redexAtFinish, typedTrace.simulates_expands⟩

/-- A failed run likewise retains a typed trace of every successful edge
before the structural copier failure, with the typed endpoint related to the
exact state where that failure occurs. -/
theorem CTypedAnyTransitionAdapter.produce_typed_failed_run_withRelatedEnd
    {rules : List (Nat × NLisp.CMacroCopy.Tree)}
    {corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {leanStep : TypedMachineState (NLisp.ScopedSyntax.types target) →
      TypedMachineState (NLisp.ScopedSyntax.types target) → Prop}
    (adapter : CTypedAnyTransitionAdapter rules corresponds source target leanStep)
    (fuel fresh : Nat) (input output : NLisp.CMacroCopy.Tree) (finalFresh : Nat)
    {lStart : TypedMachineState (NLisp.ScopedSyntax.types target)}
    (initial : adapter.related ⟨fuel, fresh, input⟩ lStart)
    (accepted : NLisp.MacroReferenceModel.run rules fuel fresh input =
      .failed output finalFresh) :
    ∃ stop count lEnd,
      stop.tree = output ∧ stop.fresh = finalFresh ∧
      adapter.related stop lEnd ∧
      CTypedAnyTrace rules corresponds source target input stop.tree ∧
      TransitionTrace leanStep lStart lEnd count ∧
      NLisp.MacroReferenceModel.stepAtStructural rules stop.fuel stop.fresh stop.tree =
        .failed ∧
      NLisp.CExpansion.Expands rules input stop.tree := by
  obtain ⟨stop, count, cTrace, treeEq, freshEq, failure⟩ :=
    NLisp.MacroReferenceModel.run_failed_cTrace rules fuel fresh input output
      finalFresh accepted
  obtain ⟨lEnd, typedTrace, leanTrace, relatedEnd⟩ :=
    adapter.produce_typed_cTrace initial cTrace
  exact ⟨stop, count, lEnd, treeEq, freshEq, relatedEnd, typedTrace, leanTrace,
    failure, typedTrace.simulates_expands⟩

theorem one_step_simulation
    (step : Boundary rules corresponds source target arguments result) :
    NLisp.CExpansion.Expands rules step.input step.output ∧
      NLisp.TypedExpansion.HasType (NLisp.ScopedSyntax.types target)
        step.typed.output.erase result ∧
      corresponds step.output step.typed.output.erase :=
  NLisp.MacroContractPreservation.c_step_simulates_typed_step step

theorem binder_insertion_preserves_old_references
    (step : Boundary rules corresponds source target arguments result)
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types source) t) :
    NLisp.ScopedSyntax.bindingId step.freshBinder.outputScope
      (step.freshBinder.embedding.rename v) =
        NLisp.ScopedSyntax.bindingId source v :=
  NLisp.MacroContractPreservation.c_step_preserves_fresh_binding_reference step v

theorem one_step_safety
    (step : Boundary rules corresponds source target arguments result) :
    NLisp.CExpansion.Expands rules step.input step.output ∧
      NLisp.TypedExpansion.HasType (NLisp.ScopedSyntax.types target)
        step.typed.output.erase result ∧
      corresponds step.output step.typed.output.erase ∧
      (∀ (t : NLisp.TypedExpansion.Ty)
        (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types source) t),
        NLisp.ScopedSyntax.bindingId step.freshBinder.outputScope
          (step.freshBinder.embedding.rename v) =
            NLisp.ScopedSyntax.bindingId source v) := by
  refine ⟨step.expands, step.typed.output_hasType, step.output_corresponds, ?_⟩
  intro t v
  exact binder_insertion_preserves_old_references step v

/-! A trace-level certificate keeps the local C/typed boundary evidence at
every node.  This is intentionally an indexed derivation rather than a
claim about arbitrary C executions: its constructors require the same
`Boundary` evidence as `one_step_safety`. -/
inductive TraceSafety
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (corresponds : NLisp.CMacroCopy.Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List NLisp.TypedExpansion.Ty)
    (result : NLisp.TypedExpansion.Ty) :
    NLisp.CMacroCopy.Tree → NLisp.CMacroCopy.Tree → Prop where
  | done (tree : NLisp.CMacroCopy.Tree) :
      TraceSafety rules corresponds source target arguments result tree tree
  | more {output final : NLisp.CMacroCopy.Tree}
      (step : Boundary rules corresponds source target arguments result)
      (headSafety :
        NLisp.CExpansion.Expands rules step.input step.output ∧
        NLisp.TypedExpansion.HasType
          (NLisp.ScopedSyntax.types target) step.typed.output.erase result ∧
        corresponds step.output step.typed.output.erase ∧
        (∀ (t : NLisp.TypedExpansion.Ty)
          (v : NLisp.ScopedSyntax.Var
            (NLisp.ScopedSyntax.types source) t),
          NLisp.ScopedSyntax.bindingId step.freshBinder.outputScope
            (step.freshBinder.embedding.rename v) =
            NLisp.ScopedSyntax.bindingId source v))
      (tail : TraceSafety rules corresponds source target arguments result
        step.output final) :
      TraceSafety rules corresponds source target arguments result step.input final

theorem c_typed_trace_safety
    (trace : NLisp.MacroContractPreservation.CTypedTrace
      rules corresponds source target arguments result input output) :
    TraceSafety rules corresponds source target arguments result input output := by
  induction trace with
  | done tree => exact TraceSafety.done tree
  | more step tail ih =>
      refine TraceSafety.more (output := step.output)
        (source := source) (target := target)
        (arguments := arguments) (result := result) (step := step)
        (headSafety := one_step_safety (arguments := arguments) step) ?_
      exact ih

end NLisp.MacroStepSimulation
