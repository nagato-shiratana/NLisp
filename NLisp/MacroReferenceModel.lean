import NLisp.CExpansion
import NLisp.MacroTermination

/-!
  A small executable reference model for the part of C macro expansion used in
  the paper experiment.  It deliberately starts after decoding and typing.
  `CMacroCopy` is used for the hygienic copy operation; this file supplies the
  missing outer machine which repeatedly selects and expands a macro call.
-/
namespace NLisp.MacroReferenceModel

open CMacroCopy CExpansion MacroTermination

inductive RunResult where
  | completed (tree : Tree) (fresh : Nat)
  | fuelExhausted (tree : Tree) (fresh : Nat)
  | failed (tree : Tree) (fresh : Nat)
  deriving Repr

inductive StepResult where
  | progressed (tree : Tree) (fresh : Nat)
  | noRedex
  | failed
  deriving Inhabited

def ruleOrigin (rule : Nat × Tree) : Nat := rule.1

def tryRootWithMacros (macros : List String) (rules : List (Nat × Tree))
    (fuel fresh : Nat) (input : Tree) : StepResult :=
  match rules with
  | [] => .noRedex
  | (origin, rule) :: tail =>
      match matchRule rule input with
      | some (holes, template) =>
          match copyWithMacros macros fuel origin holes [] fresh template with
          | some (output, final) => .progressed output final
          | none => .failed
      | none => tryRootWithMacros macros tail fuel fresh input

def tryRoot (rules : List (Nat × Tree)) (fuel fresh : Nat) (input : Tree) :
    StepResult :=
  tryRootWithMacros (macroNames rules) rules fuel fresh input

/- C keeps the template-copy recursion limit separate from the number of
   expansion steps. This root operation exposes that independent budget; the
   older `tryRoot` remains the equal-budget compatibility model. -/
def tryRootWithMacrosAtCopyFuel (macros : List String)
    (rules : List (Nat × Tree)) (copyFuel fresh : Nat) (input : Tree) : StepResult :=
  match rules with
  | [] => .noRedex
  | (origin, rule) :: tail =>
      match matchRule rule input with
      | some (holes, template) =>
          match copyWithMacros macros copyFuel origin holes [] fresh template with
          | some (output, final) => .progressed output final
          | none => .failed
      | none => tryRootWithMacrosAtCopyFuel macros tail copyFuel fresh input

def tryRootAtCopyFuel (rules : List (Nat × Tree))
    (copyFuel fresh : Nat) (input : Tree) : StepResult :=
  tryRootWithMacrosAtCopyFuel (macroNames rules) rules copyFuel fresh input

theorem tryRootWithMacrosAtCopyFuel_progressed_decomposition
    (macros : List String) (rules : List (Nat × Tree))
    (copyFuel fresh : Nat) (input output : Tree) (final : Nat)
    (accepted : tryRootWithMacrosAtCopyFuel macros rules copyFuel fresh input =
      .progressed output final) :
    ∃ origin rule holes template,
      (origin, rule) ∈ rules ∧
      matchRule rule input = some (holes, template) ∧
      copyWithMacros macros copyFuel origin holes [] fresh template =
        some (output, final) := by
  induction rules with
  | nil => simp [tryRootWithMacrosAtCopyFuel] at accepted
  | cons head tail ih =>
      rcases head with ⟨origin, rule⟩
      simp only [tryRootWithMacrosAtCopyFuel] at accepted
      cases hmatch : matchRule rule input with
      | none =>
          rw [hmatch] at accepted
          obtain ⟨origin', rule', holes', template', member, matched, copied⟩ := ih accepted
          exact ⟨origin', rule', holes', template', by simp [member], matched, copied⟩
      | some pair =>
          rcases pair with ⟨holes, template⟩
          cases hcopy : copyWithMacros macros copyFuel origin holes [] fresh template with
          | none => simp [hmatch, hcopy] at accepted
          | some pair =>
              rcases pair with ⟨copied, copiedFresh⟩
              have equal : copied = output ∧ copiedFresh = final := by
                simpa [hmatch, hcopy] using accepted
              rcases equal with ⟨rfl, rfl⟩
              exact ⟨origin, rule, holes, template, by simp,
                hmatch, hcopy⟩

theorem tryRootAtCopyFuel_progressed_decomposition
    (rules : List (Nat × Tree)) (copyFuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (accepted : tryRootAtCopyFuel rules copyFuel fresh input =
      .progressed output final) :
    ∃ origin rule holes template,
      (origin, rule) ∈ rules ∧
      matchRule rule input = some (holes, template) ∧
      copyWithMacros (macroNames rules) copyFuel origin holes [] fresh template =
        some (output, final) := by
  exact tryRootWithMacrosAtCopyFuel_progressed_decomposition
    (macroNames rules) rules copyFuel fresh input output final accepted

theorem tryRootAtCopyFuel_progressed_expands
    (rules : List (Nat × Tree)) (copyFuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (accepted : tryRootAtCopyFuel rules copyFuel fresh input =
      .progressed output final) :
    Expands rules input output := by
  obtain ⟨origin, rule, holes, template, member, matched, copied⟩ :=
    tryRootAtCopyFuel_progressed_decomposition rules copyFuel fresh input output
      final accepted
  exact .macroStep origin copyFuel fresh final rule input template output holes
    member matched copied

theorem tryRootWithMacros_zero_not_progressed
    (macros : List String) (rules : List (Nat × Tree))
    (fresh : Nat) (input output : Tree) (final : Nat) :
    tryRootWithMacros macros rules 0 fresh input ≠
      .progressed output final := by
  induction rules with
  | nil => simp [tryRootWithMacros]
  | cons head tail ih =>
      rcases head with ⟨origin, rule⟩
      cases hmatch : matchRule rule input with
      | none => simpa [tryRootWithMacros, hmatch] using ih
      | some pair => simp [tryRootWithMacros, hmatch, copyWithMacros, operations]

partial def hasRootRedex (rules : List (Nat × Tree)) (input : Tree) : Bool :=
  match rules with
  | [] => false
  | (_, rule) :: tail =>
      if (matchRule rule input).isSome then true else hasRootRedex tail input

partial def hasRedex (rules : List (Nat × Tree)) : Tree → Bool
  | input =>
      if hasRootRedex rules input then true else
        match input with
        | .atom _ => false
        | .list items => items.any (hasRedex rules)

mutual
  partial def stepAt (rules : List (Nat × Tree)) (fuel fresh : Nat) : Tree → StepResult
    | input =>
        match tryRoot rules fuel fresh input with
        | .progressed output final => .progressed output final
        | .failed => .failed
        | .noRedex =>
            match input with
            | .atom _ => .noRedex
            | .list items => stepItems rules fuel fresh items

  partial def stepItems (rules : List (Nat × Tree)) (fuel fresh : Nat) : List Tree → StepResult
    | [] => .noRedex
    | head :: tail =>
        match stepAt rules fuel fresh head with
        | .progressed head' final => .progressed (.list (head' :: tail)) final
        | .failed => .failed
        | .noRedex =>
            match stepItems rules fuel fresh tail with
            | .progressed (.list tail') final => .progressed (.list (head :: tail')) final
            | .progressed tail' final => .progressed (.list (head :: [tail'])) final
            | .failed => .failed
            | .noRedex => .noRedex
end

def stepAtRootResult (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (input : Tree) : StepResult :=
  match tryRoot rules fuel fresh input with
  | .progressed output final => .progressed output final
  | .failed => .failed
  | .noRedex => .noRedex

mutual
  def stepAtStructural (rules : List (Nat × Tree)) (fuel fresh : Nat) (input : Tree) : StepResult :=
        match stepAtRootResult rules fuel fresh input with
        | .progressed output final => .progressed output final
        | .failed => .failed
        | .noRedex =>
            match input with
            | .atom _ => .noRedex
            | .list items => stepItemsStructural rules fuel fresh items
  termination_by sizeOf input
  decreasing_by
    simp_wf
    omega

  def stepItemsStructural (rules : List (Nat × Tree)) (fuel fresh : Nat)
      (trees : List Tree) : StepResult :=
    match trees with
    | [] => .noRedex
    | head :: tail =>
        match stepAtStructural rules fuel fresh head with
        | .progressed head' final => .progressed (.list (head' :: tail)) final
        | .failed => .failed
        | .noRedex =>
            match stepItemsStructural rules fuel fresh tail with
            | .progressed (.list tail') final =>
                .progressed (.list (head :: tail')) final
            | .progressed tail' final =>
                .progressed (.list (head :: [tail'])) final
            | .failed => .failed
            | .noRedex => .noRedex
  termination_by sizeOf trees
  decreasing_by
    simp_wf
    omega
    simp_wf
    simp only [sizeOf]
    omega
end

/- Resource-correct variant of the structural dispatcher: expansion fuel
   counts machine steps, while `copyFuel` bounds only one recursive template
   copy. -/
mutual
  def stepAtStructuralAtCopyFuel (rules : List (Nat × Tree))
      (copyFuel fresh : Nat) (input : Tree) : StepResult :=
    match tryRootAtCopyFuel rules copyFuel fresh input with
    | .progressed output final => .progressed output final
    | .failed => .failed
    | .noRedex =>
        match input with
        | .atom _ => .noRedex
        | .list items => stepItemsStructuralAtCopyFuel rules copyFuel fresh items
  termination_by sizeOf input
  decreasing_by
    simp_wf
    omega

  def stepItemsStructuralAtCopyFuel (rules : List (Nat × Tree))
      (copyFuel fresh : Nat) (trees : List Tree) : StepResult :=
    match trees with
    | [] => .noRedex
    | head :: tail =>
        match stepAtStructuralAtCopyFuel rules copyFuel fresh head with
        | .progressed head' final => .progressed (.list (head' :: tail)) final
        | .failed => .failed
        | .noRedex =>
            match stepItemsStructuralAtCopyFuel rules copyFuel fresh tail with
            | .progressed (.list tail') final =>
                .progressed (.list (head :: tail')) final
            | .progressed tail' final =>
                .progressed (.list (head :: [tail'])) final
            | .failed => .failed
            | .noRedex => .noRedex
  termination_by sizeOf trees
  decreasing_by
    simp_wf
    omega
    simp_wf
    simp only [sizeOf]
    omega
end

def runAtCopyFuel (rules : List (Nat × Tree)) (copyFuel : Nat) :
    Nat → Nat → Tree → RunResult
  | 0, fresh, tree =>
      if hasRedex rules tree then .fuelExhausted tree fresh else .completed tree fresh
  | fuel + 1, fresh, tree =>
      match stepAtStructuralAtCopyFuel rules copyFuel fresh tree with
      | .noRedex => .completed tree fresh
      | .failed => .failed tree fresh
      | .progressed tree' fresh' => runAtCopyFuel rules copyFuel fuel fresh' tree'

def run (rules : List (Nat × Tree)) : Nat → Nat → Tree → RunResult
  | 0, fresh, tree =>
      if hasRedex rules tree then .fuelExhausted tree fresh else .completed tree fresh
  | fuel + 1, fresh, tree =>
      match stepAtStructural rules (fuel + 1) fresh tree with
      | .noRedex => .completed tree fresh
      | .failed => .failed tree fresh
      | .progressed tree' fresh' => run rules fuel fresh' tree'

theorem run_failed_of_stepAtStructural_failed
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (tree : Tree)
    (failed : stepAtStructural rules (fuel + 1) fresh tree = .failed) :
    run rules (fuel + 1) fresh tree = .failed tree fresh := by
  simp [run, failed]

theorem run_completed_of_stepAtStructural_noRedex
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (tree : Tree)
    (noRedex : stepAtStructural rules (fuel + 1) fresh tree = .noRedex) :
    run rules (fuel + 1) fresh tree = .completed tree fresh := by
  simp [run, noRedex]

theorem run_fuelExhausted_of_redex
    (rules : List (Nat × Tree)) (tree : Tree) (fresh : Nat)
    (hasRedexProof : hasRedex rules tree = true) :
    run rules 0 fresh tree = .fuelExhausted tree fresh := by
  simp [run, hasRedexProof]

/-! The executable machine step is kept separate from `Expands`, whose
    constructors intentionally form a reflexive/transitive closure.  This
    state relation records the resource counter and therefore describes an
    actual finite execution trace. -/
structure ExpansionState where
  fuel : Nat
  fresh : Nat
  tree : Tree
  deriving Repr

def CStep (rules : List (Nat × Tree))
    (source target : ExpansionState) : Prop :=
  ∃ output final,
    source.fuel = target.fuel + 1 ∧
    stepAtStructural rules source.fuel source.fresh source.tree =
      .progressed output final ∧
    target = ⟨target.fuel, final, output⟩

def CStepAtCopyFuel (rules : List (Nat × Tree)) (copyFuel : Nat)
    (source target : ExpansionState) : Prop :=
  ∃ output final,
    source.fuel = target.fuel + 1 ∧
    stepAtStructuralAtCopyFuel rules copyFuel source.fresh source.tree =
      .progressed output final ∧
    target = ⟨target.fuel, final, output⟩

inductive CTraceAtCopyFuel (rules : List (Nat × Tree)) (copyFuel : Nat) :
    ExpansionState → ExpansionState → Nat → Prop where
  | done (state : ExpansionState) : CTraceAtCopyFuel rules copyFuel state state 0
  | more {first middle last : ExpansionState} {count : Nat} :
      CStepAtCopyFuel rules copyFuel first middle →
      CTraceAtCopyFuel rules copyFuel middle last count →
      CTraceAtCopyFuel rules copyFuel first last (count + 1)

theorem runAtCopyFuel_completed_cTrace (rules : List (Nat × Tree))
    (copyFuel : Nat) :
    ∀ (fuel fresh : Nat) (input output : Tree) (finalFresh : Nat),
      runAtCopyFuel rules copyFuel fuel fresh input =
        .completed output finalFresh →
      ∃ finish count,
        finish.tree = output ∧ finish.fresh = finalFresh ∧
        CTraceAtCopyFuel rules copyFuel ⟨fuel, fresh, input⟩ finish count := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output finalFresh accepted
      cases redex : hasRedex rules input with
      | false =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [runAtCopyFuel, redex] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨0, fresh, input⟩, 0, rfl, rfl, .done _⟩
      | true => simp [runAtCopyFuel, redex] at accepted
  | succ fuel ih =>
      intro fresh input output finalFresh accepted
      cases step : stepAtStructuralAtCopyFuel rules copyFuel fresh input with
      | progressed middle next =>
          have rest : runAtCopyFuel rules copyFuel fuel next middle =
              .completed output finalFresh := by
            simpa [runAtCopyFuel, step] using accepted
          obtain ⟨finish, count, treeEq, freshEq, tail⟩ :=
            ih next middle output finalFresh rest
          have edge : CStepAtCopyFuel rules copyFuel
              ⟨fuel + 1, fresh, input⟩ ⟨fuel, next, middle⟩ :=
            ⟨middle, next, rfl, step, rfl⟩
          exact ⟨finish, count + 1, treeEq, freshEq, .more edge tail⟩
      | failed => simp [runAtCopyFuel, step] at accepted
      | noRedex =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [runAtCopyFuel, step] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨fuel + 1, fresh, input⟩, 0, rfl, rfl, .done _⟩

theorem stepItemsStructuralAtCopyFuel_progressed_output_list
    (rules : List (Nat × Tree)) (copyFuel fresh : Nat) (trees : List Tree)
    (output : Tree) (final : Nat)
    (accepted : stepItemsStructuralAtCopyFuel rules copyFuel fresh trees =
      .progressed output final) :
    ∃ items, output = .list items := by
  induction trees generalizing output final with
  | nil => simp [stepItemsStructuralAtCopyFuel] at accepted
  | cons head tail ih =>
      cases headStep : stepAtStructuralAtCopyFuel rules copyFuel fresh head with
      | progressed headOutput middle =>
          cases output with
          | atom atom => simp [stepItemsStructuralAtCopyFuel, headStep] at accepted
          | list items => exact ⟨items, rfl⟩
      | failed => simp [stepItemsStructuralAtCopyFuel, headStep] at accepted
      | noRedex =>
          cases tailStep : stepItemsStructuralAtCopyFuel rules copyFuel fresh tail with
          | progressed tailOutput middle =>
              obtain ⟨items, tailOutputEq⟩ := ih tailOutput middle tailStep
              subst tailOutput
              cases output with
              | atom atom =>
                  simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted
              | list items => exact ⟨items, rfl⟩
          | failed =>
              simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted
          | noRedex =>
              simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted

theorem stepAtStructuralAtCopyFuel_progressed_expands
    (rules : List (Nat × Tree)) (copyFuel : Nat) (input : Tree) (fresh : Nat)
    (output : Tree) (final : Nat)
    (accepted : stepAtStructuralAtCopyFuel rules copyFuel fresh input =
      .progressed output final) : Expands rules input output := by
  refine Tree.rec
    (motive_1 := fun input => ∀ copyFuel fresh output final,
      stepAtStructuralAtCopyFuel rules copyFuel fresh input =
        .progressed output final → Expands rules input output)
    (motive_2 := fun trees => ∀ copyFuel fresh output final,
      stepItemsStructuralAtCopyFuel rules copyFuel fresh trees =
        .progressed output final → Expands rules (.list trees) output)
    ?_ ?_ ?_ ?_ input copyFuel fresh output final accepted
  · intro atom copyFuel fresh output final accepted
    cases root : tryRootAtCopyFuel rules copyFuel fresh (.atom atom) with
    | progressed rootOutput rootFinal =>
        have root' : tryRootAtCopyFuel rules copyFuel fresh (.atom atom) =
            .progressed output final := by
          simpa [stepAtStructuralAtCopyFuel, root] using accepted
        exact tryRootAtCopyFuel_progressed_expands rules copyFuel fresh
          (.atom atom) output final root'
    | failed => simp [stepAtStructuralAtCopyFuel, root] at accepted
    | noRedex => simp [stepAtStructuralAtCopyFuel, root] at accepted
  · intro items childrenIH copyFuel fresh output final accepted
    cases root : tryRootAtCopyFuel rules copyFuel fresh (.list items) with
    | progressed rootOutput rootFinal =>
        have root' : tryRootAtCopyFuel rules copyFuel fresh (.list items) =
            .progressed output final := by
          simpa [stepAtStructuralAtCopyFuel, root] using accepted
        exact tryRootAtCopyFuel_progressed_expands rules copyFuel fresh
          (.list items) output final root'
    | failed => simp [stepAtStructuralAtCopyFuel, root] at accepted
    | noRedex =>
        have childrenProgress :
            stepItemsStructuralAtCopyFuel rules copyFuel fresh items =
              .progressed output final := by
          simpa [stepAtStructuralAtCopyFuel, root] using accepted
        exact childrenIH copyFuel fresh output final childrenProgress
  · intro copyFuel fresh output final accepted
    simp [stepItemsStructuralAtCopyFuel] at accepted
  · intro head tail headIH tailIH copyFuel fresh output final accepted
    cases headStep : stepAtStructuralAtCopyFuel rules copyFuel fresh head with
    | progressed headOutput middle =>
        cases output with
        | atom atom => simp [stepItemsStructuralAtCopyFuel, headStep] at accepted
        | list items =>
            have headAccepted :
                StepResult.progressed (.list (headOutput :: tail)) middle =
                  StepResult.progressed (.list items) final := by
              simpa [stepItemsStructuralAtCopyFuel, headStep] using accepted
            have headExpands := headIH copyFuel fresh headOutput middle headStep
            cases headAccepted
            exact .cons headExpands (.refl (.list tail))
    | failed => simp [stepItemsStructuralAtCopyFuel, headStep] at accepted
    | noRedex =>
        cases tailStep : stepItemsStructuralAtCopyFuel rules copyFuel fresh tail with
        | progressed tailOutput middle =>
            obtain ⟨items, tailOutputEq⟩ :=
              stepItemsStructuralAtCopyFuel_progressed_output_list
                rules copyFuel fresh tail tailOutput middle tailStep
            subst tailOutput
            cases output with
            | atom atom =>
                simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted
            | list outputItems =>
                have tailAccepted :
                    StepResult.progressed (.list (head :: items)) middle =
                      StepResult.progressed (.list outputItems) final := by
                  simpa [stepItemsStructuralAtCopyFuel, headStep, tailStep] using accepted
                have tailExpands := tailIH copyFuel fresh (.list items) middle tailStep
                cases tailAccepted
                exact .cons (.refl head) tailExpands
        | failed => simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted
        | noRedex => simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted

theorem CStepAtCopyFuel.expands
    (rules : List (Nat × Tree)) (copyFuel : Nat)
    {source target : ExpansionState} (edge : CStepAtCopyFuel rules copyFuel source target) :
    Expands rules source.tree target.tree := by
  cases target with
  | mk targetFuel targetFresh targetTree =>
      rcases edge with ⟨output, final, _fuelEq, progressed, targetEq⟩
      simp only [ExpansionState.mk.injEq] at targetEq
      rcases targetEq with ⟨_fuelEq, freshEq, treeEq⟩
      subst targetTree
      subst targetFresh
      exact stepAtStructuralAtCopyFuel_progressed_expands rules copyFuel source.tree
        source.fresh output final progressed

theorem CTraceAtCopyFuel.toExpands
    {rules : List (Nat × Tree)} {copyFuel : Nat}
    {start finish : ExpansionState} {count : Nat}
    (trace : CTraceAtCopyFuel rules copyFuel start finish count) :
    Expands rules start.tree finish.tree := by
  induction trace with
  | done state => exact .refl state.tree
  | more head tail ih => exact .trans (head.expands rules copyFuel) ih

theorem runAtCopyFuel_completed_expands (rules : List (Nat × Tree))
    (copyFuel fuel fresh : Nat) (input output : Tree) (finalFresh : Nat)
    (completed : runAtCopyFuel rules copyFuel fuel fresh input =
      .completed output finalFresh) :
    Expands rules input output := by
  obtain ⟨finish, count, treeEq, _freshEq, trace⟩ :=
    runAtCopyFuel_completed_cTrace rules copyFuel fuel fresh input output finalFresh completed
  rw [← treeEq]
  exact trace.toExpands

theorem tryRoot_progressed_of_head
    (origin : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (copied : copyWithMacros (macroNames ((origin, rule) :: tail)) fuel origin
      holes [] fresh template = some (output, final)) :
    tryRoot ((origin, rule) :: tail) fuel fresh input =
      .progressed output final := by
  simp [tryRoot, tryRootWithMacros, matched, copied]

theorem tryRootWithMacros_progressed_decomposition
    (macros : List String) (rules : List (Nat × Tree))
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (accepted : tryRootWithMacros macros rules fuel fresh input =
      .progressed output final) :
    ∃ origin rule holes template,
      (origin, rule) ∈ rules ∧
      matchRule rule input = some (holes, template) ∧
      copyWithMacros macros fuel origin holes [] fresh template =
        some (output, final) := by
  induction rules with
  | nil => simp [tryRootWithMacros] at accepted
  | cons head tail ih =>
      rcases head with ⟨origin, rule⟩
      simp only [tryRootWithMacros] at accepted
      cases hmatch : matchRule rule input with
      | none =>
          rw [hmatch] at accepted
          obtain ⟨origin', rule', holes', template', member, matched, copied⟩ := ih accepted
          exact ⟨origin', rule', holes', template', by simp [member], matched, copied⟩
      | some pair =>
          rcases pair with ⟨holes, template⟩
          cases hcopy : copyWithMacros macros fuel origin holes [] fresh template with
          | none => simp [hmatch, hcopy] at accepted
          | some pair =>
              rcases pair with ⟨copied, copiedFresh⟩
              have equal : copied = output ∧ copiedFresh = final := by
                simpa [hmatch, hcopy] using accepted
              rcases equal with ⟨rfl, rfl⟩
              exact ⟨origin, rule, holes, template, by simp,
                hmatch, hcopy⟩

/- The executable root search fixes the macro-name environment to the names
   occurring in the rule set.  Keep this wrapper explicit: downstream proofs
   should not have to unfold `tryRoot` before extracting the C match/copy
   certificate. -/
theorem tryRoot_progressed_decomposition
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (accepted : tryRoot rules fuel fresh input =
      .progressed output final) :
    ∃ origin rule holes template,
      (origin, rule) ∈ rules ∧
      matchRule rule input = some (holes, template) ∧
      copyWithMacros (macroNames rules) fuel origin holes [] fresh template =
        some (output, final) := by
  exact tryRootWithMacros_progressed_decomposition
    (macroNames rules) rules fuel fresh input output final accepted

/- A reusable certificate for the successful branch of the actual C root
   search.  Keeping the decomposition in a structure makes it possible for
   the typed layer to consume match/copy evidence without unfolding the
   executable search again. -/
structure RootExpansionEvidence
    (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat) where
  accepted : tryRoot rules fuel fresh input = .progressed output final
  origin : Nat
  rule : Tree
  holes : Holes
  template : Tree
  member : (origin, rule) ∈ rules
  matched : matchRule rule input = some (holes, template)
  copied : copyWithMacros (macroNames rules) fuel origin holes [] fresh template =
    some (output, final)

theorem RootExpansionEvidence.fuel_positive
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    0 < fuel := by
  cases fuel with
  | zero =>
      have copied := evidence.copied
      simp [copyWithMacros, operations] at copied
  | succ n => omega

theorem RootExpansionEvidence.exists_ofProgressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (accepted : tryRoot rules fuel fresh input =
      .progressed output final) :
    ∃ evidence : RootExpansionEvidence rules fuel fresh input output final, True := by
  rcases tryRoot_progressed_decomposition rules fuel fresh input output final
    accepted with ⟨origin, rule, holes, template, member, matched, copied⟩
  exact ⟨{ accepted, origin, rule, holes, template, member, matched, copied }, trivial⟩

noncomputable def RootExpansionEvidence.ofProgressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (accepted : tryRoot rules fuel fresh input =
      .progressed output final) :
    RootExpansionEvidence rules fuel fresh input output final :=
  Classical.choose (RootExpansionEvidence.exists_ofProgressed
    rules fuel fresh input output final accepted)


/- A proof-oriented child-search relation.  Unlike the executable partial
   function, this relation exposes the two recursive cases needed by the C
   step simulation proof. -/
inductive StepItemsEvidence (rules : List (Nat × Tree))
    (fuel fresh : Nat) : List Tree → StepResult → Prop where
  | head {head tail output final} :
      stepAtStructural rules fuel fresh head = .progressed output final →
      StepItemsEvidence rules fuel fresh (head :: tail)
        (.progressed (.list (output :: tail)) final)
  | tail {head tail tailOutput final} :
      stepAtStructural rules fuel fresh head = .noRedex →
      StepItemsEvidence rules fuel fresh tail
        (.progressed (.list tailOutput) final) →
      StepItemsEvidence rules fuel fresh (head :: tail)
        (.progressed (.list (head :: tailOutput)) final)

theorem stepAtRootResult_progressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : tryRoot rules fuel fresh input = .progressed output final) :
    stepAtRootResult rules fuel fresh input = .progressed output final := by
  simp [stepAtRootResult, root]

theorem stepItemsEvidence_sound
    {rules : List (Nat × Tree)} {fuel fresh : Nat}
    {trees : List Tree} {result : StepResult}
    (evidence : StepItemsEvidence rules fuel fresh trees result) :
    stepItemsStructural rules fuel fresh trees = result := by
  induction evidence with
  | head step =>
      unfold stepItemsStructural
      rw [step]
  | tail noRedex tail ih =>
      unfold stepItemsStructural
      rw [noRedex, ih]

theorem stepAtStructural_list_of_child_evidence
    (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (trees : List Tree) (result : StepResult)
    (rootNoRedex : tryRoot rules fuel fresh (.list trees) = .noRedex)
    (evidence : StepItemsEvidence rules fuel fresh trees result) :
    stepAtStructural rules fuel fresh (.list trees) = result := by
  rw [stepAtStructural.eq_2]
  simp [stepAtRootResult, rootNoRedex]
  exact stepItemsEvidence_sound evidence

theorem stepAtStructural_root_progressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : tryRoot rules fuel fresh input = .progressed output final) :
    stepAtStructural rules fuel fresh input = .progressed output final := by
  cases input with
  | atom atom =>
      rw [stepAtStructural.eq_1]
      simp [stepAtRootResult, root]
  | list items =>
      rw [stepAtStructural.eq_2]
      simp [stepAtRootResult, root]

inductive StepAtEvidence (rules : List (Nat × Tree)) (fuel fresh : Nat) :
    Tree → StepResult → Prop where
  | root {input : Tree} {result : StepResult} :
      result ≠ .noRedex →
      stepAtRootResult rules fuel fresh input = result →
      StepAtEvidence rules fuel fresh input result
  | children {items : List Tree} {result : StepResult} :
      tryRoot rules fuel fresh (.list items) = .noRedex →
      StepItemsEvidence rules fuel fresh items result →
      StepAtEvidence rules fuel fresh (.list items) result

theorem stepAtEvidence_sound
    {rules : List (Nat × Tree)} {fuel fresh : Nat}
    {tree : Tree} {result : StepResult}
    (evidence : StepAtEvidence rules fuel fresh tree result) :
    stepAtStructural rules fuel fresh tree = result := by
  cases evidence with
  | root notNoRedex root =>
      cases tree with
      | atom atom =>
          rw [stepAtStructural.eq_1]
          cases h : stepAtRootResult rules fuel fresh (.atom atom) with
          | progressed pair => simp [h] at root ⊢; exact root
          | failed => simp [h] at root ⊢; exact root
          | noRedex => simp [h] at root ⊢; exact root
      | list items =>
          rw [stepAtStructural.eq_2]
          cases h : stepAtRootResult rules fuel fresh (.list items) with
          | progressed pair => simp [h] at root ⊢; exact root
          | failed => simp [h] at root ⊢; exact root
          | noRedex =>
              have resultNoRedex : result = .noRedex := by
                simpa [h] using root.symm
              exact False.elim (notNoRedex resultNoRedex)
  | children noRedex children =>
      exact stepAtStructural_list_of_child_evidence rules fuel fresh _ _
        noRedex children

theorem cStep_of_stepAt_progressed (rules : List (Nat × Tree))
    (fuel fresh : Nat) (tree output : Tree) (final : Nat)
    (progressed : stepAtStructural rules (fuel + 1) fresh tree =
      .progressed output final) :
    CStep rules ⟨fuel + 1, fresh, tree⟩ ⟨fuel, final, output⟩ := by
  refine ⟨output, final, ?_, progressed, rfl⟩
  rfl

theorem cStep_of_root_progressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : tryRoot rules (fuel + 1) fresh input = .progressed output final) :
    CStep rules
      ⟨fuel + 1, fresh, input⟩
      ⟨fuel, final, output⟩ := by
  apply cStep_of_stepAt_progressed rules (fuel := fuel) (fresh := fresh)
    (tree := input) (output := output) (final := final)
  exact stepAtStructural_root_progressed rules (fuel + 1) fresh input output final root

theorem RootExpansionEvidence.cStep_succ
    (evidence : RootExpansionEvidence rules (fuel + 1) fresh input output final) :
    CStep rules ⟨fuel + 1, fresh, input⟩ ⟨fuel, final, output⟩ :=
  cStep_of_root_progressed rules fuel fresh input output final evidence.accepted

theorem cStep_of_evidence
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (tree output : Tree)
    (final : Nat)
    (evidence : StepAtEvidence rules (fuel + 1) fresh tree
      (.progressed output final)) :
    CStep rules ⟨fuel + 1, fresh, tree⟩ ⟨fuel, final, output⟩ := by
  exact cStep_of_stepAt_progressed rules fuel fresh tree output final
    (stepAtEvidence_sound evidence)


theorem cStep_fuel_decreases (rules : List (Nat × Tree))
    {source target : ExpansionState} (step : CStep rules source target) :
    target.fuel < source.fuel := by
  rcases step with ⟨output, final, fuelEq, _, _⟩
  omega

theorem stepItemsStructural_progressed_output_list
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (trees : List Tree)
    (output : Tree) (final : Nat)
    (accepted : stepItemsStructural rules fuel fresh trees =
      .progressed output final) :
    ∃ items, output = .list items := by
  induction trees generalizing output final with
  | nil => simp [stepItemsStructural] at accepted
  | cons head tail ih =>
      cases headStep : stepAtStructural rules fuel fresh head with
      | progressed headOutput middle =>
          cases output with
          | atom atom => simp [stepItemsStructural, headStep] at accepted
          | list items => exact ⟨items, rfl⟩
      | failed => simp [stepItemsStructural, headStep] at accepted
      | noRedex =>
          cases tailStep : stepItemsStructural rules fuel fresh tail with
          | progressed tailOutput middle =>
              obtain ⟨items, tailOutputEq⟩ := ih tailOutput middle tailStep
              subst tailOutput
              cases output with
              | atom atom => simp [stepItemsStructural, headStep, tailStep] at accepted
              | list items => exact ⟨items, rfl⟩
          | failed => simp [stepItemsStructural, headStep, tailStep] at accepted
          | noRedex => simp [stepItemsStructural, headStep, tailStep] at accepted

/- A successful structural step is rooted in exactly one successful C macro
copy. This relation records the root certificate and the list context that
rebuilds the enclosing tree. -/
mutual
  inductive RootLocatedStep (rules : List (Nat × Tree)) (fuel fresh final : Nat) :
      Tree → Tree → Prop where
    | root {input output : Tree} :
        RootExpansionEvidence rules fuel fresh input output final →
        RootLocatedStep rules fuel fresh final input output
    | inList {items outputs : List Tree} :
        RootLocatedItems rules fuel fresh final items outputs →
        RootLocatedStep rules fuel fresh final (.list items) (.list outputs)

  inductive RootLocatedItems (rules : List (Nat × Tree)) (fuel fresh final : Nat) :
      List Tree → List Tree → Prop where
    | head {input output : Tree} {tail : List Tree} :
        RootLocatedStep rules fuel fresh final input output →
        RootLocatedItems rules fuel fresh final (input :: tail) (output :: tail)
    | tail {head input output : Tree} {before after : List Tree} :
        stepAtStructural rules fuel fresh head = .noRedex →
        RootLocatedItems rules fuel fresh final (before ++ input :: after)
          (before ++ output :: after) →
        RootLocatedItems rules fuel fresh final (head :: (before ++ input :: after))
          (head :: (before ++ output :: after))
end

mutual
  theorem RootLocatedStep.exists_root
      (located : RootLocatedStep rules fuel fresh final input output) :
      ∃ rootInput rootOutput,
        Nonempty (RootExpansionEvidence rules fuel fresh rootInput rootOutput final) := by
    cases located with
    | root evidence => exact ⟨_, _, ⟨evidence⟩⟩
    | inList children => exact RootLocatedItems.exists_root children

  theorem RootLocatedItems.exists_root
      (located : RootLocatedItems rules fuel fresh final inputs outputs) :
      ∃ rootInput rootOutput,
        Nonempty (RootExpansionEvidence rules fuel fresh rootInput rootOutput final) := by
    cases located with
    | head child => exact RootLocatedStep.exists_root child
    | tail _ rest => exact RootLocatedItems.exists_root rest
end

/- Choose a concrete root certificate from the same location proof. The
   sigma package lets downstream typed edges retain the selected subtree and
   certificate together, instead of supplying an unrelated root expansion. -/
noncomputable def RootLocatedStep.rootPackage
    (located : RootLocatedStep rules fuel fresh final input output) :
    Σ rootInput : Tree, Σ rootOutput : Tree,
      RootExpansionEvidence rules fuel fresh rootInput rootOutput final := by
  let roots := located.exists_root
  let rootInput := Classical.choose roots
  let outputs := Classical.choose_spec roots
  let rootOutput := Classical.choose outputs
  let evidence := Classical.choice (Classical.choose_spec outputs)
  exact ⟨rootInput, rootOutput, evidence⟩

theorem stepAtStructural_progressed_rootLocated
    (rules : List (Nat × Tree)) (input : Tree) (fuel fresh : Nat)
    (output : Tree) (final : Nat)
    (accepted : stepAtStructural rules fuel fresh input = .progressed output final) :
    RootLocatedStep rules fuel fresh final input output := by
  refine Tree.rec
    (motive_1 := fun input => ∀ fuel fresh output final,
      stepAtStructural rules fuel fresh input = .progressed output final →
        RootLocatedStep rules fuel fresh final input output)
    (motive_2 := fun trees => ∀ fuel fresh output final,
      stepItemsStructural rules fuel fresh trees = .progressed output final →
        ∃ outputs, output = .list outputs ∧
          RootLocatedItems rules fuel fresh final trees outputs)
    ?_ ?_ ?_ ?_ input fuel fresh output final accepted
  · intro atom fuel fresh output final accepted
    cases root : tryRoot rules fuel fresh (.atom atom) with
    | progressed rootOutput rootFinal =>
        have root' : tryRoot rules fuel fresh (.atom atom) =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        exact .root (RootExpansionEvidence.ofProgressed rules fuel fresh
          (.atom atom) output final root')
    | failed => simp [stepAtStructural, stepAtRootResult, root] at accepted
    | noRedex => simp [stepAtStructural, stepAtRootResult, root] at accepted
  · intro items childrenIH fuel fresh output final accepted
    cases root : tryRoot rules fuel fresh (.list items) with
    | progressed rootOutput rootFinal =>
        have root' : tryRoot rules fuel fresh (.list items) =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        exact .root (RootExpansionEvidence.ofProgressed rules fuel fresh
          (.list items) output final root')
    | failed => simp [stepAtStructural, stepAtRootResult, root] at accepted
    | noRedex =>
        have childrenProgress : stepItemsStructural rules fuel fresh items =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        obtain ⟨outputs, outerOutputShape⟩ := stepItemsStructural_progressed_output_list
          rules fuel fresh items output final childrenProgress
        have childrenProgress' : stepItemsStructural rules fuel fresh items =
            .progressed (.list outputs) final := by
          simpa [outerOutputShape] using childrenProgress
        obtain ⟨childOutputs, childOutputShape, located⟩ :=
          childrenIH fuel fresh (.list outputs) final childrenProgress'
        have childOutputsEq : outputs = childOutputs := by injection childOutputShape
        subst outputs
        rw [outerOutputShape]
        exact .inList located
  · intro fuel fresh output final accepted
    simp [stepItemsStructural] at accepted
  · intro head tail headIH tailIH fuel fresh output final accepted
    cases headStep : stepAtStructural rules fuel fresh head with
    | progressed headOutput middle =>
        cases output with
        | atom atom => simp [stepItemsStructural, headStep] at accepted
        | list outputItems =>
            have headAccepted : StepResult.progressed (.list (headOutput :: tail)) middle =
                StepResult.progressed (.list outputItems) final := by
              simpa [stepItemsStructural, headStep] using accepted
            have childLocated := headIH fuel fresh headOutput middle headStep
            cases headAccepted
            exact ⟨headOutput :: tail, rfl, .head childLocated⟩
    | failed => simp [stepItemsStructural, headStep] at accepted
    | noRedex =>
        cases tailStep : stepItemsStructural rules fuel fresh tail with
        | progressed tailOutput middle =>
            obtain ⟨tailItems, tailOutputShape⟩ := stepItemsStructural_progressed_output_list
              rules fuel fresh tail tailOutput middle tailStep
            have tailStep' : stepItemsStructural rules fuel fresh tail =
                .progressed (.list tailItems) middle := by
              simpa [tailOutputShape] using tailStep
            obtain ⟨items, itemsShape, tailLocated⟩ :=
              tailIH fuel fresh (.list tailItems) middle tailStep'
            have itemsEq : tailItems = items := by injection itemsShape
            subst tailItems
            cases output with
            | atom atom => simp [stepItemsStructural, headStep, tailStep, tailOutputShape] at accepted
            | list outputItems =>
                have tailAccepted : StepResult.progressed (.list (head :: items)) middle =
                    StepResult.progressed (.list outputItems) final := by
                  simpa [stepItemsStructural, headStep, tailStep, tailOutputShape] using accepted
                injection tailAccepted with treesEq countersEq
                have outputItemsEq : head :: items = outputItems := by injection treesEq
                subst outputItems
                subst final
                cases tailLocated with
                | @head childInput childOutput childTail childLocated =>
                    exact ⟨head :: childOutput :: childTail, rfl,
                      .tail (before := []) (after := childTail) headStep
                        (.head childLocated)⟩
                | @tail tailHead childInput childOutput before after tailHeadNoRedex childLocated =>
                    exact ⟨head :: (tailHead :: (before ++ childOutput :: after)), rfl,
                      .tail (before := tailHead :: before) (after := after)
                        headStep (.tail tailHeadNoRedex childLocated)⟩
        | failed => simp [stepItemsStructural, headStep, tailStep] at accepted
        | noRedex => simp [stepItemsStructural, headStep, tailStep] at accepted

theorem CStep.rootLocated
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    RootLocatedStep rules source.fuel source.fresh target.fresh
      source.tree target.tree := by
  cases source with
  | mk sourceFuel sourceFresh sourceTree =>
    cases target with
    | mk targetFuel targetFresh targetTree =>
      rcases edge with ⟨output, final, fuelEq, progressed, targetEq⟩
      simp only [ExpansionState.mk.injEq] at targetEq
      rcases targetEq with ⟨fuelEq', freshEq, treeEq⟩
      subst targetFresh
      subst targetTree
      exact stepAtStructural_progressed_rootLocated rules sourceTree sourceFuel
        sourceFresh output final progressed

theorem CStep.rootCertificate
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    ∃ rootInput rootOutput,
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) :=
  (CStep.rootLocated rules edge).exists_root

/-- Every successful machine step expands an actual selected redex somewhere
    in its input tree.  The selected root certificate exposes the rule match,
    and the termination model classifies that redex as a static call
    candidate.  The candidate is intentionally not yet claimed to be an edge
    from a caller template; that requires call-site provenance. -/
theorem CStep.rootStaticCandidate
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    ∃ (rootInput rootOutput : Tree)
      (evidence : RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) (candidate : Nat),
      StaticCall rules [] rootInput candidate := by
  obtain ⟨rootInput, rootOutput, evidenceNonempty⟩ := CStep.rootCertificate rules edge
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨candidate, staticCandidate⟩ := MacroTermination.macroStep_has_static_call
    rules evidence.origin source.fuel source.fresh target.fresh evidence.rule rootInput
    evidence.template rootOutput evidence.holes evidence.member evidence.matched
    evidence.copied
  exact ⟨rootInput, rootOutput, evidence, candidate, staticCandidate⟩

theorem stepAtStructural_progressed_expands
    (rules : List (Nat × Tree)) (input : Tree) (fuel fresh : Nat)
    (output : Tree) (final : Nat)
    (accepted : stepAtStructural rules fuel fresh input = .progressed output final) :
    Expands rules input output := by
  refine Tree.rec
    (motive_1 := fun input => ∀ fuel fresh output final,
      stepAtStructural rules fuel fresh input = .progressed output final →
        Expands rules input output)
    (motive_2 := fun trees => ∀ fuel fresh output final,
      stepItemsStructural rules fuel fresh trees = .progressed output final →
        Expands rules (.list trees) output)
    ?_ ?_ ?_ ?_ input fuel fresh output final accepted
  · intro atom fuel fresh output final accepted
    cases root : tryRoot rules fuel fresh (.atom atom) with
    | progressed rootOutput rootFinal =>
        have root' : tryRoot rules fuel fresh (.atom atom) =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        obtain ⟨origin, rule, holes, template, member, matched, copied⟩ :=
          tryRoot_progressed_decomposition rules fuel fresh (.atom atom) output final root'
        exact .macroStep origin fuel fresh final rule (.atom atom) template output holes
          member matched copied
    | failed => simp [stepAtStructural, stepAtRootResult, root] at accepted
    | noRedex => simp [stepAtStructural, stepAtRootResult, root] at accepted
  · intro items childrenIH fuel fresh output final accepted
    cases root : tryRoot rules fuel fresh (.list items) with
    | progressed rootOutput rootFinal =>
        have root' : tryRoot rules fuel fresh (.list items) =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        obtain ⟨origin, rule, holes, template, member, matched, copied⟩ :=
          tryRoot_progressed_decomposition rules fuel fresh (.list items)
            output final root'
        exact .macroStep origin fuel fresh final rule (.list items) template output holes
          member matched copied
    | failed => simp [stepAtStructural, stepAtRootResult, root] at accepted
    | noRedex =>
        have childrenProgress : stepItemsStructural rules fuel fresh items =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        exact childrenIH fuel fresh output final childrenProgress
  · intro fuel fresh output final accepted
    simp [stepItemsStructural] at accepted
  · intro head tail headIH tailIH fuel fresh output final accepted
    cases headStep : stepAtStructural rules fuel fresh head with
    | progressed headOutput middle =>
        cases output with
        | atom atom => simp [stepItemsStructural, headStep] at accepted
        | list items =>
            have headAccepted : StepResult.progressed (.list (headOutput :: tail)) middle =
                StepResult.progressed (.list items) final := by
              simpa [stepItemsStructural, headStep] using accepted
            have headExpands := headIH fuel fresh headOutput middle headStep
            cases headAccepted
            exact .cons headExpands (.refl (.list tail))
    | failed => simp [stepItemsStructural, headStep] at accepted
    | noRedex =>
        cases tailStep : stepItemsStructural rules fuel fresh tail with
        | progressed tailOutput middle =>
            obtain ⟨items, tailOutputEq⟩ :=
              stepItemsStructural_progressed_output_list rules fuel fresh tail
                tailOutput middle tailStep
            subst tailOutput
            cases output with
            | atom atom => simp [stepItemsStructural, headStep, tailStep] at accepted
            | list outItems =>
                have tailAccepted : StepResult.progressed (.list (head :: items)) middle =
                    StepResult.progressed (.list outItems) final := by
                  simpa [stepItemsStructural, headStep, tailStep] using accepted
                have tailExpands := tailIH fuel fresh (.list items) middle tailStep
                cases tailAccepted
                exact .cons (.refl head) tailExpands
        | failed => simp [stepItemsStructural, headStep, tailStep] at accepted
        | noRedex => simp [stepItemsStructural, headStep, tailStep] at accepted

theorem cStep_expands
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    Expands rules source.tree target.tree := by
  cases target with
  | mk targetFuel targetFresh targetTree =>
      rcases edge with ⟨output, final, _fuelEq, progressed, targetEq⟩
      simp only [ExpansionState.mk.injEq] at targetEq
      rcases targetEq with ⟨_fuelEq, freshEq, treeEq⟩
      subst targetTree
      subst targetFresh
      exact stepAtStructural_progressed_expands rules source.tree source.fuel source.fresh
        output final progressed

theorem run_completed_expands
    (rules : List (Nat × Tree)) :
    ∀ (fuel fresh : Nat) (input output : Tree) (final : Nat),
      run rules fuel fresh input = .completed output final →
        Expands rules input output := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output final accepted
      cases redex : hasRedex rules input with
      | false =>
          have resultEq : (input, fresh) = (output, final) := by
            simpa [run, redex] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact .refl input
      | true => simp [run, redex] at accepted
  | succ fuel ih =>
      intro fresh input output final accepted
      cases step : stepAtStructural rules (fuel + 1) fresh input with
      | progressed middle next =>
          have rest : run rules fuel next middle = .completed output final := by
            simpa [run, step] using accepted
          exact .trans
            (stepAtStructural_progressed_expands rules input (fuel + 1) fresh
              middle next step)
            (ih next middle output final rest)
      | failed => simp [run, step] at accepted
      | noRedex =>
          have resultEq : (input, fresh) = (output, final) := by
            simpa [run, step] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact .refl input

partial def normalize : Tree → Tree
  | .atom a => .atom { a with origin := none, token := 0 }
  | .list items => .list (items.map normalize)

def completedTree : RunResult → Option Tree
  | .completed tree _ => some (normalize tree)
  | .fuelExhausted _ _ => none
  | .failed _ _ => none

def status : RunResult → String
  | .completed _ _ => "completed"
  | .fuelExhausted _ _ => "fuel-exhausted"
  | .failed _ _ => "failed"

/- A metadata-free, deterministic serialization used by the external C bridge.
   It intentionally serializes only syntax names and list shape. -/
partial def syntaxKey : Tree → String
  | .atom a => "A" ++ a.name ++ ";"
  | .list items => "L" ++ items.foldl (fun acc item => acc ++ syntaxKey item) "" ++ "E"

def resultKey : RunResult → String
  | .completed tree _ => "completed|" ++ syntaxKey (normalize tree)
  | .fuelExhausted _ _ => "fuel-exhausted"
  | .failed _ _ => "failed"

inductive RankStatus where
  | proven
  | unproved
  deriving DecidableEq, Repr

def rankStatus (edges : List Edge) (ranks : List Nat) : RankStatus :=
  if checkRanks edges ranks then .proven else .unproved

def rankStatusName : RankStatus → String
  | .proven => "proven"
  | .unproved => "unproved"

/- The C export contains an ordered macro trace.  For the fixed experiment,
   the caller/callee rule indices supplied by the trace are checked against
   the accepted static graph in order.  A missing edge is reported as
   `unproved`; it is never interpreted as divergence. -/
def rankTraceStatus (edges : List Edge) (ranks : List Nat) : List Nat → RankStatus
  | [] | [_] => .proven
  | parent :: child :: tail =>
      if decide ((child, parent) ∈ edges) &&
          decide (rank ranks child < rank ranks parent) then
        rankTraceStatus edges ranks (child :: tail)
      else .unproved

/- C reports completed calls as events in completion order, so adjacent events
   need not be parent/child calls. Check the actual call-tree edges instead. -/
def rankEventEdgesStatus (edges : List Edge) (ranks : List Nat)
    (eventEdges : List Edge) : RankStatus :=
  if eventEdges.all (fun edge => decide (edge ∈ edges)) &&
      checkRanks eventEdges ranks then .proven else .unproved

theorem checkRanks_subset (edges eventEdges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true)
    (subset : ∀ edge, edge ∈ eventEdges → edge ∈ edges) :
    checkRanks eventEdges ranks = true := by
  unfold checkRanks at accepted ⊢
  apply List.all_eq_true.mpr
  intro edge member
  have allEdges := List.all_eq_true.mp accepted
  have ranked := allEdges edge (subset edge member)
  simpa using ranked

theorem rankEventEdgesStatus_proven (edges eventEdges : List Edge)
    (ranks : List Nat) (included : eventEdges.all
      (fun edge => decide (edge ∈ edges)) = true)
    (ranked : checkRanks eventEdges ranks = true) :
    rankEventEdgesStatus edges ranks eventEdges = .proven := by
  simp [rankEventEdgesStatus, included, ranked]

def GoodRankTrace (edges : List Edge) (ranks : List Nat) : List Nat → Prop
  | [] | [_] => True
  | parent :: child :: tail =>
      Calls edges child parent ∧ rank ranks child < rank ranks parent ∧
        GoodRankTrace edges ranks (child :: tail)

theorem rankTraceStatus_proven
    (edges : List Edge) (ranks : List Nat) (trace : List Nat)
    (good : GoodRankTrace edges ranks trace) :
    rankTraceStatus edges ranks trace = .proven := by
  induction trace with
  | nil => rfl
  | cons parent tail ih =>
      cases tail with
      | nil => rfl
      | cons child rest =>
          have edge := good.1
          have smaller := good.2.2
          have edgeBool : decide ((child, parent) ∈ edges) = true :=
            decide_eq_true_eq.mpr edge
          simp [rankTraceStatus, edgeBool, good.2.1, ih smaller]

theorem goodRankTrace_noInfiniteChain (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) (chain : Nat → Nat)
    (step : ∀ index, Calls edges (chain (index + 1)) (chain index)) : False :=
  no_infinite_call_chain accepted chain step

/-! A rank need not be attached to a rule index.  This generic form is the
    interface for later C/Lean step simulations: the state may contain the
    current tree, environment, fresh counter, and selected rule. -/
theorem no_infinite_strict_rank_chain {α : Type} (rank : α → Nat)
    (chain : Nat → α)
    (decrease : ∀ index, rank (chain (index + 1)) < rank (chain index)) : False := by
  have bounded : ∀ count, count + rank (chain count) ≤ rank (chain 0) := by
    intro count
    induction count with
    | zero => simp
    | succ count ih =>
        have smaller := decrease count
        omega
  have contradiction := bounded (rank (chain 0) + 1)
  omega

/- The same termination argument does not require a numeric rank.  This is
   the form used when the order is a lexicographic state measure, a graph
   ordering, or another well-founded relation extracted from the C trace. -/
theorem no_infinite_wellFounded_chain {α : Type} (relation : α → α → Prop)
    (wellFounded : WellFounded relation) (chain : Nat → α)
    (decrease : ∀ index, relation (chain (index + 1)) (chain index)) : False := by
  let property : α → Prop := fun value =>
    ∀ (path : Nat → α), path 0 = value →
      (∀ index, relation (path (index + 1)) (path index)) → False
  have noAt : property (chain 0) := by
    exact WellFounded.induction wellFounded (chain 0) (fun value ih => by
      intro path pathStart pathStep
      have nextRelation : relation (path 1) value := by
        rw [← pathStart]
        simpa using pathStep 0
      let shifted : Nat → α := fun index => path (index + 1)
      exact ih (path 1) nextRelation shifted rfl (by
        intro index
        simpa [shifted, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using pathStep (index + 1)))
  exact noAt chain rfl decrease

theorem rank_path_is_finite {α : Type} (rank : α → Nat)
    (chain : Nat → α) (decrease : ∀ index,
      rank (chain (index + 1)) < rank (chain index)) :
    ∃ bound : Nat, ∀ count : Nat, bound ≤ count → False := by
  exact False.elim (no_infinite_strict_rank_chain rank chain decrease)

theorem cStep_no_infinite_chain (rules : List (Nat × Tree))
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1))) : False := by
  let rank : ExpansionState → Nat := fun state => state.fuel
  apply no_infinite_strict_rank_chain rank chain
  intro index
  exact cStep_fuel_decreases rules (steps index)

inductive CTrace (rules : List (Nat × Tree)) :
    ExpansionState → ExpansionState → Nat → Prop where
  | done (state : ExpansionState) : CTrace rules state state 0
  | more {first middle last : ExpansionState} {count : Nat} :
      CStep rules first middle → CTrace rules middle last count →
      CTrace rules first last (count + 1)

theorem CTrace.toExpands
    {rules : List (Nat × Tree)} {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count) :
    Expands rules start.tree finish.tree := by
  induction trace with
  | done state => exact .refl state.tree
  | more head tail ih => exact .trans (cStep_expands rules head) ih

theorem run_completed_cTrace
    (rules : List (Nat × Tree)) :
    ∀ (fuel fresh : Nat) (input output : Tree) (finalFresh : Nat),
      run rules fuel fresh input = .completed output finalFresh →
      ∃ finish count,
        finish.tree = output ∧ finish.fresh = finalFresh ∧
        CTrace rules ⟨fuel, fresh, input⟩ finish count := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output finalFresh accepted
      cases redex : hasRedex rules input with
      | false =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [run, redex] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨0, fresh, input⟩, 0, rfl, rfl, .done _⟩
      | true => simp [run, redex] at accepted
  | succ fuel ih =>
      intro fresh input output finalFresh accepted
      cases step : stepAtStructural rules (fuel + 1) fresh input with
      | progressed middle next =>
          have rest : run rules fuel next middle = .completed output finalFresh := by
            simpa [run, step] using accepted
          obtain ⟨finish, count, treeEq, freshEq, tail⟩ :=
            ih next middle output finalFresh rest
          have edge := cStep_of_stepAt_progressed rules fuel fresh input middle next step
          exact ⟨finish, count + 1, treeEq, freshEq, .more edge tail⟩
      | failed => simp [run, step] at accepted
      | noRedex =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [run, step] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨fuel + 1, fresh, input⟩, 0, rfl, rfl, .done _⟩

theorem run_fuelExhausted_cTrace
    (rules : List (Nat × Tree)) :
    ∀ (fuel fresh : Nat) (input output : Tree) (finalFresh : Nat),
      run rules fuel fresh input = .fuelExhausted output finalFresh →
      ∃ finish count,
        CTrace rules ⟨fuel, fresh, input⟩ finish count ∧
        finish.tree = output ∧ finish.fresh = finalFresh ∧ finish.fuel = 0 ∧
        hasRedex rules output = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output finalFresh accepted
      cases redex : hasRedex rules input with
      | false => simp [run, redex] at accepted
      | true =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [run, redex] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨0, fresh, input⟩, 0, .done _, rfl, rfl, rfl, redex⟩
  | succ fuel ih =>
      intro fresh input output finalFresh accepted
      cases step : stepAtStructural rules (fuel + 1) fresh input with
      | progressed middle next =>
          have rest : run rules fuel next middle = .fuelExhausted output finalFresh := by
            simpa [run, step] using accepted
          obtain ⟨finish, count, tail, treeEq, freshEq, fuelEq, redex⟩ :=
            ih next middle output finalFresh rest
          have edge := cStep_of_stepAt_progressed rules fuel fresh input middle next step
          exact ⟨finish, count + 1, .more edge tail, treeEq, freshEq, fuelEq, redex⟩
      | failed => simp [run, step] at accepted
      | noRedex => simp [run, step] at accepted

theorem run_failed_cTrace
    (rules : List (Nat × Tree)) :
    ∀ (fuel fresh : Nat) (input output : Tree) (finalFresh : Nat),
      run rules fuel fresh input = .failed output finalFresh →
      ∃ stop count,
        CTrace rules ⟨fuel, fresh, input⟩ stop count ∧
        stop.tree = output ∧ stop.fresh = finalFresh ∧
        stepAtStructural rules stop.fuel stop.fresh stop.tree = .failed := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output finalFresh accepted
      cases redex : hasRedex rules input with
      | false => simp [run, redex] at accepted
      | true => simp [run, redex] at accepted
  | succ fuel ih =>
      intro fresh input output finalFresh accepted
      cases step : stepAtStructural rules (fuel + 1) fresh input with
      | progressed middle next =>
          have rest : run rules fuel next middle = .failed output finalFresh := by
            simpa [run, step] using accepted
          obtain ⟨stop, count, tail, treeEq, freshEq, failure⟩ := ih next middle output finalFresh rest
          have edge := cStep_of_stepAt_progressed rules fuel fresh input middle next step
          exact ⟨stop, count + 1, .more edge tail, treeEq, freshEq, failure⟩
      | failed =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [run, step] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨fuel + 1, fresh, input⟩, 0, .done _, rfl, rfl, step⟩
      | noRedex => simp [run, step] at accepted

inductive RunOutcomeEvidence (rules : List (Nat × Tree))
    (start : ExpansionState) : RunResult → Prop where
  | completed (output : Tree) (finalFresh : Nat)
      (finish : ExpansionState) (count : Nat)
      (trace : CTrace rules start finish count)
      (treeEq : finish.tree = output) (freshEq : finish.fresh = finalFresh)
      (expands : Expands rules start.tree output) :
      RunOutcomeEvidence rules start (.completed output finalFresh)
  | fuelExhausted (output : Tree) (finalFresh : Nat)
      (finish : ExpansionState) (count : Nat)
      (trace : CTrace rules start finish count)
      (treeEq : finish.tree = output) (freshEq : finish.fresh = finalFresh)
      (fuelZero : finish.fuel = 0) (redexRemains : hasRedex rules output = true) :
      RunOutcomeEvidence rules start (.fuelExhausted output finalFresh)
  | failed (output : Tree) (finalFresh : Nat)
      (stop : ExpansionState) (count : Nat)
      (trace : CTrace rules start stop count)
      (treeEq : stop.tree = output) (freshEq : stop.fresh = finalFresh)
      (failure : stepAtStructural rules stop.fuel stop.fresh stop.tree = .failed) :
      RunOutcomeEvidence rules start (.failed output finalFresh)

theorem run_hasOutcomeEvidence
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input : Tree) :
    RunOutcomeEvidence rules ⟨fuel, fresh, input⟩ (run rules fuel fresh input) := by
  cases outcome : run rules fuel fresh input with
  | completed output finalFresh =>
      obtain ⟨finish, count, treeEq, freshEq, trace⟩ :=
        run_completed_cTrace rules fuel fresh input output finalFresh outcome
      exact .completed output finalFresh finish count trace treeEq freshEq
        (run_completed_expands rules fuel fresh input output finalFresh outcome)
  | fuelExhausted output finalFresh =>
      obtain ⟨finish, count, trace, treeEq, freshEq, fuelZero, redexRemains⟩ :=
        run_fuelExhausted_cTrace rules fuel fresh input output finalFresh outcome
      exact .fuelExhausted output finalFresh finish count trace treeEq freshEq
        fuelZero redexRemains
  | failed output finalFresh =>
      obtain ⟨stop, count, trace, treeEq, freshEq, failure⟩ :=
        run_failed_cTrace rules fuel fresh input output finalFresh outcome
      exact .failed output finalFresh stop count trace treeEq freshEq failure

theorem cStep_trace_length_bounded
    (rules : List (Nat × Tree))
    {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count) :
    count ≤ start.fuel := by
  induction trace with
  | done state => simp
  | more head tail ih =>
      have decrease := cStep_fuel_decreases rules head
      omega

structure Comparison where
  cResult : RunResult
  leanResult : RunResult
  normalizedC : Option Tree
  normalizedLean : Option Tree
  equal : Bool
  deriving Repr

noncomputable def compare (cResult leanResult : RunResult) : Comparison :=
  let c := completedTree cResult
  let l := completedTree leanResult
  { cResult := cResult
    leanResult := leanResult
    normalizedC := c
    normalizedLean := l
    equal := match c, l with
      | some cTree, some leanTree => decide (cTree = leanTree)
      | _, _ => false }

/-- Comparison outcomes keep operational failures separate from a syntax
    disagreement.  A mismatch is meaningful only when both evaluators
    completed and produced a normalized tree. -/
inductive ComparisonClass where
  | equal
  | different
  | cFuelExhausted
  | leanFuelExhausted
  | bothFuelExhausted
  | cFailed
  | leanFailed
  | bothFailed
  | cFuelLeanFailed
  | cFailedLeanFuel
  | cFuelLeanCompleted
  | cCompletedLeanFuel
  | cFailedLeanCompleted
  | cCompletedLeanFailed
  deriving DecidableEq, Repr

noncomputable def classifyComparison (cResult leanResult : RunResult) : ComparisonClass :=
  match cResult, leanResult with
  | .completed c _, .completed lean _ =>
      if normalize c = normalize lean then .equal else .different
  | .fuelExhausted _ _, .fuelExhausted _ _ => .bothFuelExhausted
  | .fuelExhausted _ _, .failed _ _ => .cFuelLeanFailed
  | .fuelExhausted _ _, .completed _ _ => .cFuelLeanCompleted
  | .failed _ _, .fuelExhausted _ _ => .cFailedLeanFuel
  | .failed _ _, .failed _ _ => .bothFailed
  | .failed _ _, .completed _ _ => .cFailedLeanCompleted
  | .completed _ _, .fuelExhausted _ _ => .cCompletedLeanFuel
  | .completed _ _, .failed _ _ => .cCompletedLeanFailed

theorem classifyComparison_equal_iff (cResult leanResult : RunResult)
    (cTree leanTree : Tree) (cFresh leanFresh : Nat)
    (cCompleted : cResult = .completed cTree cFresh)
    (leanCompleted : leanResult = .completed leanTree leanFresh) :
    classifyComparison cResult leanResult = .equal ↔
      normalize cTree = normalize leanTree := by
  subst cResult
  subst leanResult
  simp [classifyComparison, beq_iff_eq]

theorem rankStatus_proven_iff (edges : List Edge) (ranks : List Nat) :
    rankStatus edges ranks = .proven ↔ checkRanks edges ranks = true := by
  simp [rankStatus]

end NLisp.MacroReferenceModel
