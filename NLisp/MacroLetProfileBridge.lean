import NLisp.MacroContractPreservation

namespace NLisp.MacroContractPreservation

open NLisp.CMacroCopy NLisp.MacroReferenceModel NLisp.MacroTermination
open NLisp.CExpansion

/- The existing layers separately handle recursively profiled match forms and
   recursively profiled literal macro calls. This final bridge composes them:
   literal macro calls use the established classifier, while match children
   recurse through this same combined classifier. -/
mutual
  def deriveGeneratedMatchMacroProfile (macros : List String) (holes : Holes)
      (tree : Tree) :
      Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
    match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        macros holes tree with
    | some evidence => some evidence
    | none =>
        match tree with
        | .list [.atom head, .list scrutineeItems, caseBody] =>
            if form : head.name = "match" then
              match headHole : lookup head.name holes with
              | some substitutedHead =>
                  match deriveGeneratedMatchMacroProfile macros holes (.list scrutineeItems),
                      deriveGeneratedMatchCaseProfiles macros holes [caseBody] with
                  | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                      some ⟨casesAdvance, casesProfile⟩ =>
                      some ⟨scrutineeAdvance + casesAdvance, by
                        intro fuel origin renames fresh copied final accepted
                        cases fuel with
                        | zero => simp [copyWithMacros, operations] at accepted
                        | succ childFuel =>
                            exact copyWithMacros_match_hole_default_advancingAt macros childFuel
                              origin fresh final holes renames head scrutineeItems caseBody copied
                              substitutedHead scrutineeAdvance casesAdvance form headHole
                              scrutineeProfile
                              (casesProfile.counterAdvancingAt macros holes [caseBody] casesAdvance)
                              accepted
                      ⟩
                  | _, _ => none
              | none =>
                  if notMacro : macros.contains head.name = false then
                    match deriveGeneratedMatchMacroProfile macros holes (.list scrutineeItems),
                        deriveGeneratedMatchCaseProfiles macros holes [caseBody] with
                    | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                        some ⟨casesAdvance, casesProfile⟩ =>
                        some ⟨scrutineeAdvance + casesAdvance, by
                          intro fuel origin renames fresh copied final accepted
                          cases fuel with
                          | zero => simp [copyWithMacros, operations] at accepted
                          | succ childFuel =>
                              exact copyWithMacros_match_default_advancingAt macros childFuel
                                origin fresh final holes renames head scrutineeItems caseBody
                                copied scrutineeAdvance casesAdvance form notMacro
                                (by simp [headHole]) scrutineeProfile
                                (casesProfile.counterAdvancingAt macros holes [caseBody]
                                  casesAdvance) accepted
                        ⟩
                    | _, _ => none
                  else none
            else none
        | .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail) =>
            if form : head.name = "match" then
              match headHole : lookup head.name holes with
              | some substitutedHead =>
                  match deriveGeneratedMatchMacroProfile macros holes (.list scrutineeItems),
                      deriveGeneratedMatchCaseProfiles macros holes
                        (firstCase :: secondCase :: tail) with
                  | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                      some ⟨casesAdvance, casesProfile⟩ =>
                      some ⟨scrutineeAdvance + casesAdvance, by
                        intro fuel origin renames fresh copied final accepted
                        cases fuel with
                        | zero => simp [copyWithMacros, operations] at accepted
                        | succ childFuel =>
                            exact copyWithMacros_match_hole_cases_advancingAt macros childFuel
                              origin fresh final holes renames head scrutineeItems firstCase
                              secondCase tail copied substitutedHead scrutineeAdvance casesAdvance
                              form headHole scrutineeProfile
                              (casesProfile.counterAdvancingAt macros holes
                                (firstCase :: secondCase :: tail) casesAdvance) accepted
                      ⟩
                  | _, _ => none
              | none =>
                  if notMacro : macros.contains head.name = false then
                    match deriveGeneratedMatchMacroProfile macros holes (.list scrutineeItems),
                        deriveGeneratedMatchCaseProfiles macros holes
                          (firstCase :: secondCase :: tail) with
                    | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                        some ⟨casesAdvance, casesProfile⟩ =>
                        some ⟨scrutineeAdvance + casesAdvance, by
                          intro fuel origin renames fresh copied final accepted
                          cases fuel with
                          | zero => simp [copyWithMacros, operations] at accepted
                          | succ childFuel =>
                              exact copyWithMacros_match_cases_advancingAt macros childFuel
                                origin fresh final holes renames head scrutineeItems firstCase
                                secondCase tail copied scrutineeAdvance casesAdvance form notMacro
                                (by simp [headHole]) scrutineeProfile
                                (casesProfile.counterAdvancingAt macros holes
                                  (firstCase :: secondCase :: tail) casesAdvance) accepted
                        ⟩
                    | _, _ => none
                  else none
            else none
        | _ => none
    termination_by recursiveMacroCopyProfileTreeMeasure tree
    decreasing_by
      all_goals simp_wf
      all_goals simp [recursiveMacroCopyProfileTreeMeasure,
        recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1,
        recursiveMacroCopyProfileTreesMeasure_cons]
      all_goals omega

  def deriveGeneratedMatchCaseProfiles (macros : List String) (holes : Holes)
      (cases : List Tree) :
      Option (Σ advance, RecursiveMacroCopyProfileCaseSources macros holes cases advance) :=
    match cases with
    | [] => some ⟨0, .nil⟩
    | .list [.list [], body] :: tail =>
        match deriveGeneratedMatchMacroProfile macros holes body,
            deriveGeneratedMatchCaseProfiles macros holes tail with
        | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
            some ⟨bodyAdvance + tailAdvance,
              .emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources⟩
        | _, _ => none
    | .list [.list (constructor :: parameters), body] :: tail =>
        match deriveGeneratedMatchMacroProfile macros holes body,
            deriveGeneratedMatchCaseProfiles macros holes tail with
        | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
            some ⟨parameters.length + bodyAdvance + tailAdvance,
              .boundPattern constructor parameters body tail bodyAdvance tailAdvance
                bodyProfile tailSources⟩
        | _, _ => none
    | _ => none
    termination_by recursiveMacroCopyProfileTreesMeasure cases
    decreasing_by
      all_goals simp_wf
      all_goals simp [recursiveMacroCopyProfileTreeMeasure,
        recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1,
        recursiveMacroCopyProfileTreesMeasure_cons]
      all_goals omega
end

structure OneBindingIdentityLetCaseRow where
  constructor : Atom
  parameters : List Atom
  argument : Atom

/-- A one-binding let body with literal identity calls in both the
initializer and the body. -/
def oneBindingIdentityLet (argument : Atom) : Tree :=
  .list
    [.atom ⟨"let", none, 0⟩,
      .list
        [.list
          [.list [.atom ⟨"value", none, 0⟩, .atom ⟨"Integer", none, 0⟩],
            .list [.atom ⟨"identity", none, 0⟩, .atom argument]]],
      .list [.atom ⟨"identity", none, 0⟩, .atom ⟨"value", none, 0⟩]]

inductive GeneratedMacroCaseBody (macros : List String) (holes : Holes) : Type where
  | identityLet (argument : Atom)
  | counterNeutralTree (tree : Tree)
      (safe : CounterNeutralMacroTree macros holes tree)
  | literalMacroCall (macroHead : Atom) (arguments : List Tree)
      (macroKnown : macros.contains macroHead.name = true)
      (macroNotHole : (lookup macroHead.name holes).isNone = true)
      (argumentsNeutral : CounterNeutralMacroTrees macros holes arguments)
  | lambdaLiteralMacroCall (lambdaHead macroHead : Atom) (parameters : List Atom)
      (result : Tree) (macroArguments : List Tree)
      (lambdaForm : lambdaHead.name = "lambda")
      (lambdaNotMacro : macros.contains lambdaHead.name = false)
      (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
      (macroKnown : macros.contains macroHead.name = true)
      (macroNotHole : (lookup macroHead.name holes).isNone = true)
      (parametersDistinct : Lexical.distinctNames (parameters.map Atom.name) = true)
      (argumentsNeutral : CounterNeutralMacroTrees macros holes macroArguments)
  | lambdaCounterNeutralTreeBody (lambdaHead : Atom) (parameters : List Atom)
      (result body : Tree)
      (lambdaForm : lambdaHead.name = "lambda")
      (lambdaNotMacro : macros.contains lambdaHead.name = false)
      (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
      (parametersDistinct : Lexical.distinctNames (parameters.map Atom.name) = true)
      (bodyNeutral : CounterNeutralMacroTree macros holes body)
  | oneBindingNeutralLet (letHead bindingName : Atom) (initializer body : Tree)
      (letForm : letHead.name = "let")
      (letNotMacro : macros.contains letHead.name = false)
      (letNotHole : (lookup letHead.name holes).isNone = true)
      (initializerNeutral : CounterNeutralMacroTree macros holes initializer)
      (bodyNeutral : CounterNeutralMacroTree macros holes body)

def GeneratedMacroCaseBody.toTree {macros : List String} {holes : Holes} :
    GeneratedMacroCaseBody macros holes → Tree
  | .identityLet argument => oneBindingIdentityLet argument
  | .counterNeutralTree tree _ => tree
  | .literalMacroCall macroHead arguments .. => .list (.atom macroHead :: arguments)
  | .lambdaLiteralMacroCall lambdaHead macroHead parameters result macroArguments .. =>
      .list [.atom lambdaHead,
        .list (parameters.map (fun parameter =>
          Tree.list [.atom parameter, .atom ⟨"Integer", none, 0⟩])), result,
        .list (.atom macroHead :: macroArguments)]
  | .lambdaCounterNeutralTreeBody lambdaHead parameters result body .. =>
      .list [.atom lambdaHead,
        .list (parameters.map (fun parameter =>
          Tree.list [.atom parameter, .atom ⟨"Integer", none, 0⟩])), result, body]
  | .oneBindingNeutralLet letHead bindingName initializer body .. =>
      .list [.atom letHead,
        .list [.list [.list [.atom bindingName, .atom ⟨"Integer", none, 0⟩], initializer]], body]

def OneBindingIdentityLetCaseRow.toTree (row : OneBindingIdentityLetCaseRow) : Tree :=
  .list [.list (.atom row.constructor :: row.parameters.map Tree.atom),
    oneBindingIdentityLet row.argument]

def oneBindingIdentityLetProfileSource (argument : Atom) :
    RecursiveMacroCopyProfileLetSource ["identity"] [] (oneBindingIdentityLet argument) := by
  let initializer := Tree.list [.atom ⟨"identity", none, 0⟩, .atom argument]
  let body := Tree.list [.atom ⟨"identity", none, 0⟩, .atom ⟨"value", none, 0⟩]
  let bindings :=
    [Tree.list [.list [.atom ⟨"value", none, 0⟩, .atom ⟨"Integer", none, 0⟩], initializer]]
  have atomSources : ∀ (atom : Atom),
      RecursiveMacroCopyProfileSources ["identity"] [] [Tree.atom atom] 0 := by
    intro atom
    exact .cons (.atom atom) [] 0 0 (.atom atom) .nil
  have initializerSource : RecursiveMacroCopyProfileSource ["identity"] [] initializer 0 :=
    .macroCall ⟨"identity", none, 0⟩ [.atom argument] 0 (by decide) (by simp [lookup])
      (atomSources argument)
  have bodySource : RecursiveMacroCopyProfileSource ["identity"] [] body 0 :=
    .macroCall ⟨"identity", none, 0⟩ [.atom ⟨"value", none, 0⟩] 0 (by decide)
      (by simp [lookup]) (atomSources ⟨"value", none, 0⟩)
  refine {
    head := ⟨"let", none, 0⟩
    bindings := bindings
    body := body
    originalNames := ["value"]
    bodyAdvance := 0
    form := rfl
    letForm := rfl
    notMacro := by decide
    notHole := by simp [lookup]
    namesMatch := rfl
    distinct := by simp [Lexical.distinctNames]
    bindingsAdvance := 1
    bindingSources := ?_
    bodySource := bodySource
  }
  exact .cons (.atom ⟨"value", none, 0⟩) (.atom ⟨"Integer", none, 0⟩)
    initializer [] 0 0
    (initializerSource.counterAdvancingAt ["identity"] [] initializer 0) .nil

theorem deepProfileAccepted_ofInitializerAccepted (macros : List String) (holes : Holes)
    (tree : Tree)
    (accepted : (deriveRecursiveMacroCopyProfileInitializerCounterEvidence
      macros holes tree).isSome = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes tree).isSome = true := by
  cases result : deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes tree with
  | none => simp [result] at accepted
  | some evidence =>
      delta deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      rw [deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls._mutual.eq_1]
      rw [WellFounded.fix_eq]
      simp only [PSum.casesOn]
      rw [result]
      rfl

/-- A one-binding let can be profiled when both its initializer and body have
    recursively generated neutral-tree profiles. The let binder advances the
    fresh counter once, while child advances are composed by the existing
    binding and let profile evidence. -/
theorem oneBindingNeutralLet_deepProfileFor (macros : List String) (holes : Holes)
    (letHead bindingName : Atom) (letForm : letHead.name = "let")
    (letNotMacro : macros.contains letHead.name = false)
    (letNotHole : (lookup letHead.name holes).isNone = true)
    (initializer body : Tree)
    (initializerNeutral : CounterNeutralMacroTree macros holes initializer)
    (bodyNeutral : CounterNeutralMacroTree macros holes body) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes
      (.list [.atom letHead,
        .list [.list [.list [.atom bindingName, .atom ⟨"Integer", none, 0⟩], initializer]], body])).isSome = true := by
  let binding := Tree.list
    [.list [.atom bindingName, .atom ⟨"Integer", none, 0⟩], initializer]
  let bindings := [binding]
  let tree := Tree.list [.atom letHead, .list bindings, body]
  have initializerSource : RecursiveMacroCopyProfileSource macros holes initializer _ :=
    CounterNeutralMacroTree.toProfileSource macros holes initializer initializerNeutral
  have bodySource : RecursiveMacroCopyProfileSource macros holes body _ :=
    CounterNeutralMacroTree.toProfileSource macros holes body bodyNeutral
  have initializerAccepted :
      (deriveRecursiveMacroCopyProfileSource macros holes initializer).isSome = true :=
    initializerSource.deriveSucceeds macros holes initializer _
  have bodyAccepted :
      (deriveRecursiveMacroCopyProfileSource macros holes body).isSome = true :=
    bodySource.deriveSucceeds macros holes body _
  have letNotMacro' : macros.contains "let" = false := by
    simpa [letForm] using letNotMacro
  have letNotHole' : (lookup "let" holes).isNone = true := by
    simpa [letForm] using letNotHole
  have bindingAccepted :
      (deriveRecursiveMacroCopyProfileBindingSources macros holes bindings).isSome = true := by
    cases initResult : deriveRecursiveMacroCopyProfileSource macros holes initializer with
    | none => simp [initResult] at initializerAccepted
    | some initProfile =>
        simp [deriveRecursiveMacroCopyProfileBindingSources, bindings, binding, initResult]
  have letSourceAccepted :
      (deriveRecursiveMacroCopyProfileLetSource macros holes tree).isSome = true := by
    cases bindingResult : deriveRecursiveMacroCopyProfileBindingSources macros holes bindings with
    | none => simp [bindingResult] at bindingAccepted
    | some bindingProfile =>
        cases bodyResult : deriveRecursiveMacroCopyProfileSource macros holes body with
        | none => simp [bodyResult] at bodyAccepted
        | some bodyProfile =>
            simp [deriveRecursiveMacroCopyProfileLetSource,
              deriveRecursiveMacroCopyProfileBindingSources,
              deriveRecursiveMacroCopyProfileSource, deriveRecursiveMacroCopyProfileSources,
              tree, bindings, binding, bindingNames, bindingResult, bodyResult,
              letForm, letNotMacro, letNotHole, letNotMacro', letNotHole', lookup,
              Lexical.distinctNames]
  have letSourceResult :
      ∃ source, deriveRecursiveMacroCopyProfileLetSource macros holes tree = some source := by
    cases result : deriveRecursiveMacroCopyProfileLetSource macros holes tree with
    | none => simp [result] at letSourceAccepted
    | some source => exact ⟨source, rfl⟩
  have initializerEvidenceAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes tree).isSome = true := by
    cases rootSource : deriveRecursiveMacroCopyProfileSource macros holes tree with
    | none =>
        obtain ⟨source, sourceResult⟩ := letSourceResult
        simp [deriveRecursiveMacroCopyProfileInitializerCounterEvidence,
          rootSource, deriveRecursiveMacroCopyProfileLetCounterEvidence, sourceResult]
    | some source => simp [deriveRecursiveMacroCopyProfileInitializerCounterEvidence, rootSource]
  exact deepProfileAccepted_ofInitializerAccepted macros holes tree initializerEvidenceAccepted

/-- The deep classifier constructs the let profile from the source syntax,
without a caller-supplied profile flag. The initializer argument may be any
atom, including a case binder that has already been renamed by copyCases. -/
theorem oneBindingIdentityLet_deepProfile (argument : Atom) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      ["identity"] [] (oneBindingIdentityLet argument)).isSome = true := by
  have atomSources : ∀ (atom : Atom),
      RecursiveMacroCopyProfileSources ["identity"] [] [Tree.atom atom] 0 := by
    intro atom
    exact .cons (.atom atom) [] 0 0 (.atom atom) .nil
  let initializer := Tree.list [.atom ⟨"identity", none, 0⟩, .atom argument]
  let body := Tree.list [.atom ⟨"identity", none, 0⟩, .atom ⟨"value", none, 0⟩]
  let binding := Tree.list
    [.list [.atom ⟨"value", none, 0⟩, .atom ⟨"Integer", none, 0⟩], initializer]
  let bindings := [binding]
  let tree := Tree.list [.atom ⟨"let", none, 0⟩, .list bindings, body]
  have parsedNames : bindingNames bindings = some ["value"] := by
    rfl
  have namesDistinct : Lexical.distinctNames ["value"] = true := by
    simp [Lexical.distinctNames]
  have letNotMacro : ["identity"].contains "let" = false := by decide
  have letNotHole : (lookup "let" ([] : Holes)).isNone = true := by simp [lookup]
  have initializerSource : RecursiveMacroCopyProfileSource ["identity"] [] initializer 0 :=
    .macroCall ⟨"identity", none, 0⟩ [.atom argument] 0 (by decide) (by simp [lookup])
      (atomSources argument)
  have bodySource : RecursiveMacroCopyProfileSource ["identity"] [] body 0 :=
    .macroCall ⟨"identity", none, 0⟩ [.atom ⟨"value", none, 0⟩] 0 (by decide) (by simp [lookup])
      (atomSources ⟨"value", none, 0⟩)
  have initializerAccepted :
      (deriveRecursiveMacroCopyProfileSource ["identity"] [] initializer).isSome = true :=
    initializerSource.deriveSucceeds ["identity"] [] initializer 0
  have bodyAccepted :
      (deriveRecursiveMacroCopyProfileSource ["identity"] [] body).isSome = true :=
    bodySource.deriveSucceeds ["identity"] [] body 0
  have bindingResult :
      (deriveRecursiveMacroCopyProfileBindingSources ["identity"] [] bindings).isSome = true := by
    cases initializerResult : deriveRecursiveMacroCopyProfileSource
        ["identity"] [] initializer with
    | none => simp [initializerResult] at initializerAccepted
    | some initializerProfile =>
      simp [deriveRecursiveMacroCopyProfileBindingSources, bindings, binding,
        initializerResult]
  have bindingAccepted := bindingResult
  have letSourceAccepted :
      (deriveRecursiveMacroCopyProfileLetSource ["identity"] [] tree).isSome = true := by
    cases bindingDerivation : deriveRecursiveMacroCopyProfileBindingSources
        ["identity"] [] bindings with
    | none => simp [bindingDerivation] at bindingAccepted
    | some bindingProfile =>
      cases bodyDerivation : deriveRecursiveMacroCopyProfileSource ["identity"] [] body with
      | none => simp [bodyDerivation] at bodyAccepted
      | some bodyProfile =>
        simp [deriveRecursiveMacroCopyProfileLetSource, deriveRecursiveMacroCopyProfileBindingSources,
          deriveRecursiveMacroCopyProfileSource, deriveRecursiveMacroCopyProfileSources,
          tree, bindings, binding, initializer, body, bindingNames, bindingDerivation, bodyDerivation,
          parsedNames, namesDistinct, letNotMacro, letNotHole, lookup]
  have letSourceResult :
      ∃ source, deriveRecursiveMacroCopyProfileLetSource ["identity"] [] tree = some source := by
    cases result : deriveRecursiveMacroCopyProfileLetSource ["identity"] [] tree with
    | none => simp [result] at letSourceAccepted
    | some source => exact ⟨source, rfl⟩
  have initializerEvidenceAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidence ["identity"] [] tree).isSome = true := by
    cases rootSource : deriveRecursiveMacroCopyProfileSource ["identity"] [] tree with
    | none =>
        obtain ⟨source, sourceResult⟩ := letSourceResult
        simp [deriveRecursiveMacroCopyProfileInitializerCounterEvidence,
          rootSource, deriveRecursiveMacroCopyProfileLetCounterEvidence, sourceResult]
    | some source =>
        simp [deriveRecursiveMacroCopyProfileInitializerCounterEvidence, rootSource]
  exact deepProfileAccepted_ofInitializerAccepted ["identity"] [] tree initializerEvidenceAccepted

/-- Successful copying of the generated one-binding let shape yields both
profile acceptance and the exact binder fresh-counter advance. -/
theorem oneBindingIdentityLet_success_deepProfile_and_counter
    (fuel origin fresh final : Nat) (renames : Renames)
    (argument : Atom) (copied : Tree)
    (accepted : copyWithMacros ["identity"] (fuel + 1) origin [] renames fresh
      (oneBindingIdentityLet argument) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      ["identity"] [] (oneBindingIdentityLet argument)).isSome = true ∧
      final = fresh + 1 := by
  have finalCounter :=
    (oneBindingIdentityLetProfileSource argument).counterAdvancingAt
      ["identity"] [] (oneBindingIdentityLet argument) (fuel + 1) origin renames fresh copied final accepted
  exact ⟨oneBindingIdentityLet_deepProfile argument, by simpa using finalCounter⟩

/-- Parameterized source generator for callers with a larger macro set and a
nonempty hole environment. Only the dispatch facts for the literal `identity`
and `let` heads are required. -/
def oneBindingIdentityLetProfileSourceFor (macros : List String) (holes : Holes)
    (macroKnown : macros.contains "identity" = true)
    (identityNotHole : (lookup "identity" holes).isNone = true)
    (letNotMacro : macros.contains "let" = false)
    (letNotHole : (lookup "let" holes).isNone = true)
    (argument : Atom) : RecursiveMacroCopyProfileLetSource macros holes
      (oneBindingIdentityLet argument) := by
  let initializer := Tree.list [.atom ⟨"identity", none, 0⟩, .atom argument]
  let body := Tree.list [.atom ⟨"identity", none, 0⟩, .atom ⟨"value", none, 0⟩]
  let bindings :=
    [Tree.list [.list [.atom ⟨"value", none, 0⟩, .atom ⟨"Integer", none, 0⟩], initializer]]
  have atomSources : ∀ (atom : Atom),
      RecursiveMacroCopyProfileSources macros holes [Tree.atom atom] 0 := by
    intro atom
    exact .cons (.atom atom) [] 0 0 (.atom atom) .nil
  have initializerSource : RecursiveMacroCopyProfileSource macros holes initializer 0 :=
    .macroCall ⟨"identity", none, 0⟩ [.atom argument] 0 macroKnown identityNotHole
      (atomSources argument)
  have bodySource : RecursiveMacroCopyProfileSource macros holes body 0 :=
    .macroCall ⟨"identity", none, 0⟩ [.atom ⟨"value", none, 0⟩] 0 macroKnown
      identityNotHole (atomSources ⟨"value", none, 0⟩)
  refine {
    head := ⟨"let", none, 0⟩
    bindings := bindings
    body := body
    originalNames := ["value"]
    bodyAdvance := 0
    form := rfl
    letForm := rfl
    notMacro := letNotMacro
    notHole := letNotHole
    namesMatch := rfl
    distinct := by simp [Lexical.distinctNames]
    bindingsAdvance := 1
    bindingSources := ?_
    bodySource := bodySource
  }
  exact .cons (.atom ⟨"value", none, 0⟩) (.atom ⟨"Integer", none, 0⟩)
    initializer [] 0 0 (initializerSource.counterAdvancingAt macros holes initializer 0) .nil

/-- Generated-profile completeness for the one-binding let grammar, with
macro dispatch facts abstracted from the containing rule set and holes. -/
theorem oneBindingIdentityLet_deepProfileFor (macros : List String) (holes : Holes)
    (macroKnown : macros.contains "identity" = true)
    (identityNotHole : (lookup "identity" holes).isNone = true)
    (letNotMacro : macros.contains "let" = false)
    (letNotHole : (lookup "let" holes).isNone = true) (argument : Atom) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (oneBindingIdentityLet argument)).isSome = true := by
  let initializer := Tree.list [.atom ⟨"identity", none, 0⟩, .atom argument]
  let body := Tree.list [.atom ⟨"identity", none, 0⟩, .atom ⟨"value", none, 0⟩]
  let binding := Tree.list
    [.list [.atom ⟨"value", none, 0⟩, .atom ⟨"Integer", none, 0⟩], initializer]
  let bindings := [binding]
  let tree := Tree.list [.atom ⟨"let", none, 0⟩, .list bindings, body]
  have atomSources : ∀ (atom : Atom),
      RecursiveMacroCopyProfileSources macros holes [Tree.atom atom] 0 := by
    intro atom
    exact .cons (.atom atom) [] 0 0 (.atom atom) .nil
  have parsedNames : bindingNames bindings = some ["value"] := rfl
  have namesDistinct : Lexical.distinctNames ["value"] = true := by
    simp [Lexical.distinctNames]
  have initializerSource : RecursiveMacroCopyProfileSource macros holes initializer 0 :=
    .macroCall ⟨"identity", none, 0⟩ [.atom argument] 0 macroKnown identityNotHole
      (atomSources argument)
  have bodySource : RecursiveMacroCopyProfileSource macros holes body 0 :=
    .macroCall ⟨"identity", none, 0⟩ [.atom ⟨"value", none, 0⟩] 0 macroKnown
      identityNotHole (atomSources ⟨"value", none, 0⟩)
  have initializerAccepted :
      (deriveRecursiveMacroCopyProfileSource macros holes initializer).isSome = true :=
    initializerSource.deriveSucceeds macros holes initializer 0
  have bodyAccepted :
      (deriveRecursiveMacroCopyProfileSource macros holes body).isSome = true :=
    bodySource.deriveSucceeds macros holes body 0
  have bindingAccepted :
      (deriveRecursiveMacroCopyProfileBindingSources macros holes bindings).isSome = true := by
    cases initResult : deriveRecursiveMacroCopyProfileSource macros holes initializer with
    | none => simp [initResult] at initializerAccepted
    | some initProfile =>
        simp [deriveRecursiveMacroCopyProfileBindingSources, bindings, binding, initResult]
  have letSourceAccepted :
      (deriveRecursiveMacroCopyProfileLetSource macros holes tree).isSome = true := by
    cases bindingResult : deriveRecursiveMacroCopyProfileBindingSources macros holes bindings with
    | none => simp [bindingResult] at bindingAccepted
    | some bindingProfile =>
        cases bodyResult : deriveRecursiveMacroCopyProfileSource macros holes body with
        | none => simp [bodyResult] at bodyAccepted
        | some bodyProfile =>
            simp [deriveRecursiveMacroCopyProfileLetSource,
              deriveRecursiveMacroCopyProfileBindingSources,
              deriveRecursiveMacroCopyProfileSource, deriveRecursiveMacroCopyProfileSources,
              tree, bindings, binding, initializer, body, bindingNames,
              bindingResult, bodyResult, parsedNames, namesDistinct,
              letNotMacro, letNotHole, macroKnown, identityNotHole, lookup]
  have letSourceResult :
      ∃ source, deriveRecursiveMacroCopyProfileLetSource macros holes tree = some source := by
    cases result : deriveRecursiveMacroCopyProfileLetSource macros holes tree with
    | none => simp [result] at letSourceAccepted
    | some source => exact ⟨source, rfl⟩
  have initializerEvidenceAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes tree).isSome = true := by
    cases rootSource : deriveRecursiveMacroCopyProfileSource macros holes tree with
    | none =>
        obtain ⟨source, sourceResult⟩ := letSourceResult
        simp [deriveRecursiveMacroCopyProfileInitializerCounterEvidence,
          rootSource, deriveRecursiveMacroCopyProfileLetCounterEvidence, sourceResult]
    | some source =>
        simp [deriveRecursiveMacroCopyProfileInitializerCounterEvidence, rootSource]
  exact deepProfileAccepted_ofInitializerAccepted macros holes tree initializerEvidenceAccepted

theorem parameterNames_integerAtomParameters (parameters : List Atom) :
    parameterNames (parameters.map (fun parameter =>
      Tree.list [.atom parameter, .atom ⟨"Integer", none, 0⟩])) =
      some (parameters.map Atom.name) := by
  induction parameters with
  | nil => rfl
  | cons parameter tail ih => simp [parameterNames, ih]

theorem GeneratedMacroCaseBody.deepProfile (macros : List String) (holes : Holes)
    (identityKnown : macros.contains "identity" = true)
    (identityNotHole : (lookup "identity" holes).isNone = true)
    (letNotMacro : macros.contains "let" = false)
    (letNotHole : (lookup "let" holes).isNone = true)
    (body : GeneratedMacroCaseBody macros holes) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes body.toTree).isSome = true := by
  cases body with
  | identityLet argument =>
      exact oneBindingIdentityLet_deepProfileFor macros holes identityKnown identityNotHole
        letNotMacro letNotHole argument
  | counterNeutralTree tree safe =>
      exact deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
        macros holes tree 0
        (CounterNeutralMacroTree.toProfileSource macros holes tree safe)
  | literalMacroCall macroHead arguments macroKnown macroNotHole argumentsNeutral =>
      exact deriveDeepProfile_literalMacroCall_recursiveNeutralArguments macros holes macroHead
        arguments macroKnown macroNotHole argumentsNeutral
  | lambdaLiteralMacroCall lambdaHead macroHead parameters result macroArguments
      lambdaForm lambdaNotMacro lambdaNotHole macroKnown macroNotHole parametersDistinct
      argumentsNeutral =>
      let lambdaParameters := parameters.map (fun parameter =>
        Tree.list [.atom parameter, .atom ⟨"Integer", none, 0⟩])
      have parameterNamesMatch :
          parameterNames lambdaParameters = some (parameters.map Atom.name) := by
        simpa [lambdaParameters] using parameterNames_integerAtomParameters parameters
      have childrenSource : RecursiveMacroCopyProfileSources macros holes macroArguments 0 :=
        CounterNeutralMacroTrees.toProfileSources macros holes macroArguments argumentsNeutral
      have bodySource : RecursiveMacroCopyProfileSource macros holes
          (.list (.atom macroHead :: macroArguments)) 0 :=
        .macroCall macroHead macroArguments 0 macroKnown macroNotHole childrenSource
      have lambdaSource : RecursiveMacroCopyProfileSource macros holes
          (.list [.atom lambdaHead, .list lambdaParameters, result,
            .list (.atom macroHead :: macroArguments)]) lambdaParameters.length :=
        .lambda lambdaHead lambdaParameters result
          (.list (.atom macroHead :: macroArguments)) (parameters.map Atom.name) 0
          lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch
          parametersDistinct bodySource
      exact deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
        macros holes
        (.list [.atom lambdaHead, .list lambdaParameters, result,
          .list (.atom macroHead :: macroArguments)]) lambdaParameters.length lambdaSource
  | lambdaCounterNeutralTreeBody lambdaHead parameters result body lambdaForm lambdaNotMacro
      lambdaNotHole parametersDistinct bodyNeutral =>
      let lambdaParameters := parameters.map (fun parameter =>
        Tree.list [.atom parameter, .atom ⟨"Integer", none, 0⟩])
      have parameterNamesMatch :
          parameterNames lambdaParameters = some (parameters.map Atom.name) := by
        simpa [lambdaParameters] using parameterNames_integerAtomParameters parameters
      have bodySource := CounterNeutralMacroTree.toProfileSource macros holes body bodyNeutral
      have lambdaSource : RecursiveMacroCopyProfileSource macros holes
          (.list [.atom lambdaHead, .list lambdaParameters, result, body])
          lambdaParameters.length :=
        .lambda lambdaHead lambdaParameters result body (parameters.map Atom.name) 0
          lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch parametersDistinct
          bodySource
      exact deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
        macros holes (.list [.atom lambdaHead, .list lambdaParameters, result, body])
        lambdaParameters.length lambdaSource
  | oneBindingNeutralLet letHead bindingName initializer body letForm letNotMacro letNotHole
      initializerNeutral bodyNeutral =>
      simpa [GeneratedMacroCaseBody.toTree, letForm] using
        oneBindingNeutralLet_deepProfileFor macros holes letHead bindingName letForm
          letNotMacro letNotHole initializer body initializerNeutral bodyNeutral

def nestedIdentityIntExpression (parameter : Atom) : Tree :=
  .list [.atom ⟨"+", none, 0⟩, .atom parameter,
    .list [.atom ⟨"identity-int", none, 0⟩,
      .list [.atom ⟨"+", none, 0⟩, .atom ⟨"1", none, 0⟩, .atom ⟨"2", none, 0⟩]]]

def nestedIdentityIntArgumentNeutralFor (macros : List String) (holes : Holes)
    (identityIntKnown : macros.contains "identity-int" = true)
    (identityIntNotHole : (lookup "identity-int" holes).isNone = true)
    (plusNotMacro : macros.contains "+" = false) (parameter : Atom) :
    CounterNeutralMacroTrees macros holes [nestedIdentityIntExpression parameter] := by
  let oneTwo := Tree.list
    [.atom ⟨"+", none, 0⟩, .atom ⟨"1", none, 0⟩, .atom ⟨"2", none, 0⟩]
  let nestedCall := Tree.list [.atom ⟨"identity-int", none, 0⟩, oneTwo]
  let expression := Tree.list [.atom ⟨"+", none, 0⟩, .atom parameter, nestedCall]
  have oneTwoNeutral : CounterNeutralMacroTree macros holes oneTwo := by
    change CounterNeutralMacroTree macros holes
      (.list [.atom ⟨"+", none, 0⟩, .atom ⟨"1", none, 0⟩, .atom ⟨"2", none, 0⟩])
    exact .neutralList [.atom ⟨"+", none, 0⟩, .atom ⟨"1", none, 0⟩, .atom ⟨"2", none, 0⟩]
      (by simp [CMacroCopy.counterNeutralListHead, plusNotMacro] <;> decide)
      (.cons (.atom ⟨"+", none, 0⟩) [.atom ⟨"1", none, 0⟩, .atom ⟨"2", none, 0⟩]
        (.atom ⟨"+", none, 0⟩)
        (.cons (.atom ⟨"1", none, 0⟩) [.atom ⟨"2", none, 0⟩]
          (.atom ⟨"1", none, 0⟩)
          (.cons (.atom ⟨"2", none, 0⟩) [] (.atom ⟨"2", none, 0⟩) .nil)))
  have nestedCallNeutral : CounterNeutralMacroTree macros holes nestedCall := by
    exact .macroCall ⟨"identity-int", none, 0⟩ [oneTwo] identityIntKnown identityIntNotHole
      (.cons oneTwo [] oneTwoNeutral .nil)
  have expressionNeutral : CounterNeutralMacroTree macros holes expression := by
    change CounterNeutralMacroTree macros holes
      (.list [.atom ⟨"+", none, 0⟩, .atom parameter, nestedCall])
    exact .neutralList [.atom ⟨"+", none, 0⟩, .atom parameter, nestedCall]
      (by simp [CMacroCopy.counterNeutralListHead, plusNotMacro] <;> decide)
      (.cons (.atom ⟨"+", none, 0⟩) [.atom parameter, nestedCall]
        (.atom ⟨"+", none, 0⟩)
        (.cons (.atom parameter) [nestedCall] (.atom parameter)
          (.cons nestedCall [] nestedCallNeutral .nil)))
  simpa [nestedIdentityIntExpression, expression] using
    (CounterNeutralMacroTrees.cons expression [] expressionNeutral .nil)

def nestedIdentityIntArgumentNeutral (parameter : Atom) :
    CounterNeutralMacroTrees ["identity-int", "identity"] []
      [nestedIdentityIntExpression parameter] :=
  nestedIdentityIntArgumentNeutralFor ["identity-int", "identity"] []
    (by decide) (by simp [lookup]) (by decide) parameter

/-- The generated row grammar covers the recursive macro-call argument shape
used in `match_lambda_recursive_args.nlisp`: a lambda body calls a literal
macro whose argument contains another literal macro call under a neutral
list. -/
theorem nestedLambdaMacroCaseBody_deepProfile (parameter : Atom) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      ["identity-int", "identity"] []
      (.list [.atom ⟨"lambda", none, 0⟩,
        .list [.list [.atom parameter, .atom ⟨"Integer", none, 0⟩]],
        .atom ⟨"Integer", none, 0⟩,
        .list [.atom ⟨"identity-int", none, 0⟩,
          nestedIdentityIntExpression parameter]])).isSome = true := by
  exact GeneratedMacroCaseBody.deepProfile ["identity-int", "identity"] []
    (by decide) (by simp [lookup]) (by decide) (by simp [lookup])
    (.lambdaLiteralMacroCall ⟨"lambda", none, 0⟩ ⟨"identity-int", none, 0⟩
      [parameter] (.atom ⟨"Integer", none, 0⟩) [nestedIdentityIntExpression parameter]
      rfl (by decide) (by simp [lookup]) (by decide) (by simp [lookup])
      (by simp [Lexical.distinctNames]) (nestedIdentityIntArgumentNeutral parameter))

structure GeneratedMacroCaseRow (macros : List String) (holes : Holes) where
  constructor : Atom
  parameters : List Atom
  body : GeneratedMacroCaseBody macros holes

def GeneratedMacroCaseRow.toTree {macros : List String} {holes : Holes}
    (row : GeneratedMacroCaseRow macros holes) : Tree :=
  .list [.list (.atom row.constructor :: row.parameters.map Tree.atom), row.body.toTree]

/- A recursive row grammar lets a match occur in any case body. Scrutinees
   are described with the same generated syntax family, so their copy profiles
   can account for fresh tokens allocated by lambda and let forms. -/
mutual
  inductive GeneratedRecursiveMatchBody (macros : List String) (holes : Holes) : Type where
    | simple (body : GeneratedMacroCaseBody macros holes)
    | nestedMatch (matchHead : Atom) (scrutineeItems : List Tree)
        (scrutineeBody : GeneratedMacroCaseBody macros holes)
        (scrutineeShape : scrutineeBody.toTree = .list scrutineeItems)
        (firstPattern : List Atom) (firstBody : GeneratedRecursiveMatchBody macros holes)
        (secondPattern : List Atom) (secondBody : GeneratedRecursiveMatchBody macros holes)
        (tail : GeneratedRecursiveMatchRows macros holes)
        (matchForm : matchHead.name = "match")
        (matchNotMacro : macros.contains matchHead.name = false)
        (matchNotHole : (lookup matchHead.name holes).isNone = true)

  inductive GeneratedRecursiveMatchRows (macros : List String) (holes : Holes) : Type where
    | nil
    | cons (pattern : List Atom) (body : GeneratedRecursiveMatchBody macros holes)
        (tail : GeneratedRecursiveMatchRows macros holes)
end

def generatedRecursiveMatchPrependCaseSource (macros : List String) (holes : Holes)
    (pattern : List Atom) (body : Tree) (bodyAdvance : Nat)
    (bodyProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes body bodyAdvance)
    (tail : List Tree) (tailAdvance : Nat)
    (tailProfile : RecursiveMacroCopyProfileCaseSources macros holes tail tailAdvance) :
    Σ advance, RecursiveMacroCopyProfileCaseSources macros holes
      (.list [.list (pattern.map Tree.atom), body] :: tail) advance := by
  cases pattern with
  | nil => exact ⟨bodyAdvance + tailAdvance,
      .emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailProfile⟩
  | cons constructor parameters =>
      exact ⟨(parameters.map Tree.atom).length + bodyAdvance + tailAdvance,
        RecursiveMacroCopyProfileCaseSources.boundPattern (.atom constructor)
          (parameters.map Tree.atom) body tail bodyAdvance tailAdvance bodyProfile tailProfile⟩

mutual
  def GeneratedRecursiveMatchBody.toTree {macros : List String} {holes : Holes} :
      GeneratedRecursiveMatchBody macros holes → Tree
    | .simple body => body.toTree
    | .nestedMatch matchHead scrutineeItems _scrutineeBody _scrutineeShape
        firstPattern firstBody secondPattern secondBody tail .. =>
        .list (.atom matchHead :: .list scrutineeItems ::
          .list [.list (firstPattern.map Tree.atom), firstBody.toTree] ::
          .list [.list (secondPattern.map Tree.atom), secondBody.toTree] :: tail.toTree)

  def GeneratedRecursiveMatchRows.toTree {macros : List String} {holes : Holes} :
      GeneratedRecursiveMatchRows macros holes → List Tree
    | .nil => []
    | .cons pattern body tail =>
        .list [.list (pattern.map Tree.atom), body.toTree] :: tail.toTree
end

mutual
  noncomputable def GeneratedRecursiveMatchBody.counterEvidence
      (macros : List String) (holes : Holes)
      (identityKnown : macros.contains "identity" = true)
      (identityNotHole : (lookup "identity" holes).isNone = true)
      (letNotMacro : macros.contains "let" = false)
      (letNotHole : (lookup "let" holes).isNone = true)
      (body : GeneratedRecursiveMatchBody macros holes) :
      Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes body.toTree advance := by
    cases body with
    | simple simpleBody =>
        simpa only [GeneratedRecursiveMatchBody.toTree] using Classical.choice
          (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_correct
            macros holes simpleBody.toTree
            (simpleBody.deepProfile macros holes identityKnown identityNotHole
              letNotMacro letNotHole))
    | nestedMatch matchHead scrutineeItems scrutineeBody scrutineeShape
        firstPattern firstBody secondPattern secondBody tail
        matchForm matchNotMacro matchNotHole =>
        have scrutineeAccepted :
            (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
              macros holes (.list scrutineeItems)).isSome = true := by
          have bodyAccepted := scrutineeBody.deepProfile macros holes identityKnown
            identityNotHole letNotMacro letNotHole
          rw [scrutineeShape] at bodyAccepted
          exact bodyAccepted
        obtain ⟨scrutineeAdvance, scrutineeEvidence⟩ := Classical.choice
          (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_correct
            macros holes (.list scrutineeItems) scrutineeAccepted)
        let tailEvidence := tail.caseSources macros holes identityKnown identityNotHole
          letNotMacro letNotHole
        let secondCase := Tree.list
          [.list (secondPattern.map Tree.atom), secondBody.toTree]
        let firstCase := Tree.list [.list (firstPattern.map Tree.atom), firstBody.toTree]
        let secondEvidence := generatedRecursiveMatchPrependCaseSource macros holes
          secondPattern secondBody.toTree
          (secondBody.counterEvidence macros holes identityKnown identityNotHole letNotMacro letNotHole).1
          (secondBody.counterEvidence macros holes identityKnown identityNotHole letNotMacro letNotHole).2
          tail.toTree tailEvidence.1 tailEvidence.2
        let firstEvidence := generatedRecursiveMatchPrependCaseSource macros holes
          firstPattern firstBody.toTree
          (firstBody.counterEvidence macros holes identityKnown identityNotHole letNotMacro letNotHole).1
          (firstBody.counterEvidence macros holes identityKnown identityNotHole letNotMacro letNotHole).2
          (secondCase :: tail.toTree) secondEvidence.1 secondEvidence.2
        let caseEvidence := firstEvidence
        refine ⟨scrutineeAdvance + caseEvidence.1, ?_⟩
        intro fuel origin renames fresh copied final accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ childFuel =>
            have accepted' : copyWithMacros macros (childFuel + 1) origin holes renames fresh
                (.list (.atom matchHead :: .list scrutineeItems ::
                  firstCase :: secondCase :: tail.toTree)) =
                some (copied, final) := by
              simpa only [GeneratedRecursiveMatchBody.toTree] using accepted
            exact copyWithMacros_match_cases_advancingAt macros childFuel origin fresh final holes
              renames matchHead scrutineeItems
              firstCase secondCase tail.toTree
              copied scrutineeAdvance caseEvidence.1 matchForm matchNotMacro matchNotHole
              scrutineeEvidence
              (caseEvidence.2.counterAdvancingAt macros holes
                (firstCase :: secondCase :: tail.toTree) caseEvidence.1) accepted'
    termination_by sizeOf body
    decreasing_by all_goals simp_wf; omega

  noncomputable def GeneratedRecursiveMatchRows.caseSources
      (macros : List String) (holes : Holes)
      (identityKnown : macros.contains "identity" = true)
      (identityNotHole : (lookup "identity" holes).isNone = true)
      (letNotMacro : macros.contains "let" = false)
      (letNotHole : (lookup "let" holes).isNone = true)
      (rows : GeneratedRecursiveMatchRows macros holes) :
      Σ advance, RecursiveMacroCopyProfileCaseSources macros holes rows.toTree advance := by
    cases rows with
    | nil => exact ⟨0, .nil⟩
    | cons pattern body tail =>
        let bodyEvidence := body.counterEvidence macros holes identityKnown identityNotHole
          letNotMacro letNotHole
        let tailEvidence := tail.caseSources macros holes identityKnown identityNotHole
          letNotMacro letNotHole
        simpa only [GeneratedRecursiveMatchRows.toTree] using
          generatedRecursiveMatchPrependCaseSource macros holes pattern body.toTree
            bodyEvidence.1 bodyEvidence.2 tail.toTree tailEvidence.1 tailEvidence.2
    termination_by sizeOf rows
    decreasing_by all_goals simp_wf; omega
end

theorem deriveGeneratedMatchMacroProfile_accepts_ofDeepMacroCalls (macros : List String)
    (holes : Holes) (tree : Tree)
    (accepted : (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes tree).isSome = true) :
    (deriveGeneratedMatchMacroProfile macros holes tree).isSome = true := by
  cases result : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes tree with
  | none => simp [result] at accepted
  | some profile =>
      delta deriveGeneratedMatchMacroProfile
      rw [deriveGeneratedMatchMacroProfile._mutual.eq_1]
      rw [WellFounded.fix_eq]
      simp only [PSum.casesOn]
      rw [result]
      rfl

theorem GeneratedMacroCaseRow.rowsDeepProfiles (macros : List String) (holes : Holes)
    (identityKnown : macros.contains "identity" = true)
    (identityNotHole : (lookup "identity" holes).isNone = true)
    (letNotMacro : macros.contains "let" = false)
    (letNotHole : (lookup "let" holes).isNone = true)
    (rows : List (GeneratedMacroCaseRow macros holes)) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      (rows.map GeneratedMacroCaseRow.toTree)).isSome = true := by
  induction rows with
  | nil => simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls]
  | cons row tail ih =>
      have bodyAccepted := row.body.deepProfile macros holes identityKnown identityNotHole
        letNotMacro letNotHole
      cases bodyDerived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
          macros holes row.body.toTree with
      | none => simp [bodyDerived] at bodyAccepted
      | some bodyProfile =>
          cases tailDerived : deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
              macros holes (tail.map GeneratedMacroCaseRow.toTree) with
          | none => simp [tailDerived] at ih
          | some tailProfile =>
              simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                GeneratedMacroCaseRow.toTree, bodyDerived, tailDerived]

/-- A literal macro call with recursively neutral arguments preserves the
fresh counter at symbolic fuel. The argument grammar is converted directly
to the existing profile source; no copied output or advance flag is needed. -/
theorem copyWithMacros_literalMacroCall_recursiveNeutralArgs_counter
    (macros : List String) (holes : Holes) (macroHead : Atom) (arguments : List Tree)
    (known : macros.contains macroHead.name = true)
    (headNotHole : (lookup macroHead.name holes).isNone = true)
    (argumentsSafe : CounterNeutralMacroTrees macros holes arguments)
    (fuel origin fresh final : Nat) (renames : Renames) (copied : Tree)
    (accepted : copyWithMacros macros fuel origin holes renames fresh
      (.list (.atom macroHead :: arguments)) = some (copied, final)) :
    final = fresh := by
  let source : RecursiveMacroCopyProfileSource macros holes
      (.list (.atom macroHead :: arguments)) 0 :=
    .macroCall macroHead arguments 0 known headNotHole
      (CounterNeutralMacroTrees.toProfileSources macros holes arguments argumentsSafe)
  exact source.counterAdvancingAt macros holes (.list (.atom macroHead :: arguments)) 0
    fuel origin renames fresh copied final accepted

/-- Successful copying of a literal macro call in the recursively neutral
argument grammar produces both the classifier acceptance and its exact
counter result. This packages the reusable per-body implication needed by
case-copy profile folds. -/
theorem copyWithMacros_literalMacroCall_recursiveNeutralArgs_success_profile_and_counter
    (macros : List String) (holes : Holes) (macroHead : Atom) (arguments : List Tree)
    (known : macros.contains macroHead.name = true)
    (headNotHole : (lookup macroHead.name holes).isNone = true)
    (argumentsSafe : CounterNeutralMacroTrees macros holes arguments)
    (fuel origin fresh final : Nat) (renames : Renames) (copied : Tree)
    (accepted : copyWithMacros macros fuel origin holes renames fresh
      (.list (.atom macroHead :: arguments)) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list (.atom macroHead :: arguments))).isSome = true ∧
    final = fresh := by
  exact ⟨deriveDeepProfile_literalMacroCall_recursiveNeutralArguments
      macros holes macroHead arguments known headNotHole argumentsSafe,
    copyWithMacros_literalMacroCall_recursiveNeutralArgs_counter macros holes macroHead
      arguments known headNotHole argumentsSafe fuel origin fresh final renames copied accepted⟩

/-- Two successful constructor rows whose literal macro-call bodies have
recursively neutral arguments generate their deep case profile. Pattern
binder validity is recovered from the copier's case-row decomposition, and
each body profile is discharged from its actual symbolic-fuel copy. -/
theorem copyCasesWithMacros_twoPatternRecursiveNeutralMacroCallProfiles
    (macros : List String) (holes : Holes)
    (macroHead firstConstructor secondConstructor : Atom)
    (known : macros.contains macroHead.name = true)
    (headNotHole : (lookup macroHead.name holes).isNone = true)
    (fuel origin fresh final : Nat) (parameters : List Atom)
    (firstArguments secondArguments : List Tree)
    (firstArgumentsSafe : CounterNeutralMacroTrees macros holes firstArguments)
    (secondArgumentsSafe : CounterNeutralMacroTrees macros holes secondArguments)
    (copiedCases : List Tree)
    (accepted : copyCasesWithMacros macros (fuel + 1) origin holes [] fresh
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstArguments)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondArguments)]] = some (copiedCases, final)) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstArguments)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondArguments)]]).isSome = true := by
  have rows := copyCasesWithMacros_success_caseRows macros (fuel + 1) origin holes [] fresh
    ([.list [.list [.atom firstConstructor],
        .list (.atom macroHead :: firstArguments)],
      .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
        .list (.atom macroHead :: secondArguments)]]) copiedCases final accepted
  cases rows with
  | pattern firstCtor firstParams firstBody tail _ firstNamesMatch firstDistinct tailRows =>
      cases tailRows with
      | pattern secondCtor secondParams secondBody endRows secondNames secondNamesMatch
          secondDistinct endRowsProof =>
          cases endRowsProof with
          | nil =>
              cases fuel with
              | zero => simp [copyCasesWithMacros, operations] at accepted
              | succ caseFuel =>
                  obtain ⟨_firstCopiedParams, firstNames, afterFirstPattern,
                    copiedFirstBody, afterFirstBody, copiedTail, _firstPatternCopy,
                    firstBodyCopy, tailCopy, _firstShape⟩ :=
                    copyCasesWithMacros_pattern_parts macros (caseFuel + 1) origin fresh final
                      holes [] (.atom firstConstructor) []
                      (.list (.atom macroHead :: firstArguments)) [
                        .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                          .list (.atom macroHead :: secondArguments)]] copiedCases
                      [] (by rfl) (by decide) accepted
                  have firstBodyProfile :=
                    copyWithMacros_literalMacroCall_recursiveNeutralArgs_success_profile_and_counter
                      macros holes macroHead firstArguments known headNotHole
                      firstArgumentsSafe (caseFuel + 1) origin afterFirstPattern afterFirstBody
                      firstNames copiedFirstBody
                      (by simpa [copyWithMacros] using firstBodyCopy)
                  cases caseFuel with
                  | zero => simp [copyCasesWithMacros, operations] at tailCopy
                  | succ bodyFuel =>
                      have namesEq : secondNames = parameters.map Atom.name :=
                        Option.some.inj (secondNamesMatch.symm.trans
                          (patternNames_atomList parameters))
                      have parametersDistinct :
                          Lexical.distinctNames (parameters.map Atom.name) = true := by
                        rw [← namesEq]
                        exact secondDistinct
                      obtain ⟨_secondCopiedParams, secondNames', afterSecondPattern,
                        copiedSecondBody, afterSecondBody, _emptyTail, _secondPatternCopy,
                        secondBodyCopy, _emptyTailCopy, _secondShape⟩ :=
                        copyCasesWithMacros_pattern_parts macros (bodyFuel + 1) origin
                          afterFirstBody final holes [] (.atom secondConstructor)
                          (parameters.map Tree.atom)
                          (.list (.atom macroHead :: secondArguments)) [] copiedTail
                          (parameters.map Atom.name) (patternNames_atomList parameters)
                          parametersDistinct tailCopy
                      have secondBodyProfile :=
                        copyWithMacros_literalMacroCall_recursiveNeutralArgs_success_profile_and_counter
                          macros holes macroHead secondArguments known headNotHole
                          secondArgumentsSafe (bodyFuel + 1) origin afterSecondPattern
                          afterSecondBody secondNames' copiedSecondBody
                          (by simpa [copyWithMacros] using secondBodyCopy)
                      have secondCaseProfile := deriveDeepCaseProfiles_singlePattern_ofBodyProfile
                        macros holes (.atom secondConstructor) (parameters.map Tree.atom)
                        (.list (.atom macroHead :: secondArguments)) secondBodyProfile.1
                      cases firstBodyResult :
                          deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                            macros holes (.list (.atom macroHead :: firstArguments)) with
                      | none => simp [firstBodyResult] at firstBodyProfile
                      | some firstBodyEvidence =>
                          cases tailResult :
                              deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros
                                holes [.list [.list
                                  (.atom secondConstructor :: parameters.map Tree.atom),
                                  .list (.atom macroHead :: secondArguments)]] with
                          | none => simp [tailResult] at secondCaseProfile
                          | some tailEvidence =>
                              simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                                firstBodyResult, tailResult]

def nestedLambdaAndLetRows (firstConstructor secondConstructor parameter argument : Atom) :
    List (GeneratedMacroCaseRow ["identity-int", "identity"] []) :=
  [{ constructor := firstConstructor
     parameters := []
     body := .lambdaLiteralMacroCall ⟨"lambda", none, 0⟩ ⟨"identity-int", none, 0⟩
       [parameter] (.atom ⟨"Integer", none, 0⟩)
       [nestedIdentityIntExpression parameter]
       rfl (by decide) (by simp [lookup]) (by decide) (by simp [lookup])
       (by simp [Lexical.distinctNames]) (nestedIdentityIntArgumentNeutral parameter) },
   { constructor := secondConstructor
     parameters := []
     body := .identityLet argument }]

/-- The recursive lambda/macro body and generated let body compose in one
case list; each row's accepted deep profile is derived from its syntax. -/
theorem nestedLambdaAndLetRows_deepProfiles
    (firstConstructor secondConstructor parameter argument : Atom) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
      ["identity-int", "identity"] []
      ((nestedLambdaAndLetRows firstConstructor secondConstructor parameter argument).map
        GeneratedMacroCaseRow.toTree)).isSome = true := by
  exact GeneratedMacroCaseRow.rowsDeepProfiles ["identity-int", "identity"] []
    (by decide) (by simp [lookup]) (by decide) (by simp [lookup])
    (nestedLambdaAndLetRows firstConstructor secondConstructor parameter argument)

def nestedLambdaLetMacroRows (firstConstructor secondConstructor thirdConstructor parameter
    argument : Atom) : List (GeneratedMacroCaseRow ["identity-int", "identity"] []) :=
  nestedLambdaAndLetRows firstConstructor secondConstructor parameter argument ++
    [{ constructor := thirdConstructor
       parameters := []
       body := .literalMacroCall ⟨"identity-int", none, 0⟩
         [nestedIdentityIntExpression parameter] (by decide) (by simp [lookup])
         (nestedIdentityIntArgumentNeutral parameter) }]

/-- All three body shapes in the paper slice compose in one finite case list:
direct literal macro call, lambda-wrapped recursive macro call, and let. -/
theorem nestedLambdaLetMacroRows_deepProfiles
    (firstConstructor secondConstructor thirdConstructor parameter argument : Atom) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
      ["identity-int", "identity"] []
      ((nestedLambdaLetMacroRows firstConstructor secondConstructor thirdConstructor
        parameter argument).map GeneratedMacroCaseRow.toTree)).isSome = true := by
  exact GeneratedMacroCaseRow.rowsDeepProfiles ["identity-int", "identity"] []
    (by decide) (by simp [lookup]) (by decide) (by simp [lookup])
    (nestedLambdaLetMacroRows firstConstructor secondConstructor thirdConstructor
      parameter argument)

def mixedCFixtureRows (macros : List String) (holes : Holes)
    (identityIntKnown : macros.contains "identity-int" = true)
    (identityIntNotHole : (lookup "identity-int" holes).isNone = true)
    (plusNotMacro : macros.contains "+" = false)
    (nilConstructor consConstructor head tail : Atom) :
    List (GeneratedMacroCaseRow macros holes) :=
  [{ constructor := nilConstructor
     parameters := []
     body := .literalMacroCall ⟨"identity-int", none, 0⟩
       [nestedIdentityIntExpression ⟨"0", none, 0⟩]
       identityIntKnown identityIntNotHole
       (nestedIdentityIntArgumentNeutralFor macros holes identityIntKnown identityIntNotHole
         plusNotMacro ⟨"0", none, 0⟩) },
   { constructor := consConstructor
     parameters := [head, tail]
     body := .identityLet head }]

/-- Syntax-derived deep profiles for the same two mixed rows used by the C
fixture: a recursively nested literal macro call and a one-binding let whose
argument is the freshly bound `head` atom. -/
theorem mixedCFixtureRows_deepProfiles (macros : List String) (holes : Holes)
    (identityKnown : macros.contains "identity" = true)
    (identityNotHole : (lookup "identity" holes).isNone = true)
    (letNotMacro : macros.contains "let" = false)
    (letNotHole : (lookup "let" holes).isNone = true)
    (identityIntKnown : macros.contains "identity-int" = true)
    (identityIntNotHole : (lookup "identity-int" holes).isNone = true)
    (plusNotMacro : macros.contains "+" = false)
    (nilConstructor consConstructor head tail : Atom) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
      macros holes
      ((mixedCFixtureRows macros holes identityIntKnown identityIntNotHole plusNotMacro
        nilConstructor consConstructor head tail).map
        GeneratedMacroCaseRow.toTree)).isSome = true := by
  exact GeneratedMacroCaseRow.rowsDeepProfiles macros holes identityKnown identityNotHole
    letNotMacro letNotHole
    (mixedCFixtureRows macros holes identityIntKnown identityIntNotHole plusNotMacro
      nilConstructor consConstructor head tail)

def representativeNestedMatchBody : Tree :=
  .list [.atom ⟨"match", none, 0⟩,
    .list [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩],
    .list [.list [.atom ⟨"Nil", none, 0⟩],
      .list [.atom ⟨"identity-int", none, 0⟩, .atom ⟨"0", none, 0⟩]],
    .list [.list [.atom ⟨"Cons", none, 0⟩],
      .list [.atom ⟨"identity-int", none, 0⟩,
        .list [.atom ⟨"identity-int", none, 0⟩, .atom ⟨"head", none, 0⟩]]]]

def representativeNestedMatchDescriptor :
    GeneratedRecursiveMatchBody ["identity-list", "identity-int", "identity"] [] := by
  let nilBody : GeneratedRecursiveMatchBody ["identity-list", "identity-int", "identity"] [] :=
    .simple (.literalMacroCall ⟨"identity-int", none, 0⟩ [.atom ⟨"0", none, 0⟩]
      (by decide) (by simp [lookup])
      (.cons (.atom ⟨"0", none, 0⟩) [] (.atom ⟨"0", none, 0⟩) .nil))
  let consBody : GeneratedRecursiveMatchBody ["identity-list", "identity-int", "identity"] [] :=
    .simple (.literalMacroCall ⟨"identity-int", none, 0⟩
      [.list [.atom ⟨"identity-int", none, 0⟩, .atom ⟨"head", none, 0⟩]]
      (by decide) (by simp [lookup])
      (.cons (.list [.atom ⟨"identity-int", none, 0⟩, .atom ⟨"head", none, 0⟩]) []
        (.macroCall ⟨"identity-int", none, 0⟩ [.atom ⟨"head", none, 0⟩]
          (by decide) (by simp [lookup])
          (.cons (.atom ⟨"head", none, 0⟩) [] (.atom ⟨"head", none, 0⟩) .nil)) .nil))
  have scrutineeNeutral : CounterNeutralMacroTree ["identity-list", "identity-int", "identity"] []
      (.list [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩]) :=
    .macroCall ⟨"identity-list", none, 0⟩ [.atom ⟨"items", none, 0⟩]
      (by decide) (by simp [lookup])
      (.cons (.atom ⟨"items", none, 0⟩) [] (.atom ⟨"items", none, 0⟩) .nil)
  exact .nestedMatch ⟨"match", none, 0⟩
    [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩]
    (.counterNeutralTree (.list [.atom ⟨"identity-list", none, 0⟩,
      .atom ⟨"items", none, 0⟩]) scrutineeNeutral) rfl
    [⟨"Nil", none, 0⟩] nilBody [⟨"Cons", none, 0⟩] consBody .nil
    rfl (by decide) (by simp [lookup])

theorem representativeNestedMatchDescriptor_hasCounterEvidence :
    Nonempty (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt
      ["identity-list", "identity-int", "identity"] [] representativeNestedMatchBody advance) := by
  refine ⟨?_⟩
  simpa [representativeNestedMatchDescriptor, representativeNestedMatchBody,
    GeneratedRecursiveMatchBody.toTree, GeneratedRecursiveMatchRows.toTree,
    GeneratedMacroCaseBody.toTree] using
      representativeNestedMatchDescriptor.counterEvidence
        ["identity-list", "identity-int", "identity"] [] (by decide) (by simp [lookup])
        (by decide) (by simp [lookup])

def representativeNestedMatchAllocatingScrutineeDescriptor :
    GeneratedRecursiveMatchBody ["identity-list", "identity-int", "identity"] [] := by
  let parameter : Atom := ⟨"scrutinee-arg", none, 0⟩
  let lambdaScrutinee : GeneratedMacroCaseBody
      ["identity-list", "identity-int", "identity"] [] :=
    .lambdaLiteralMacroCall ⟨"lambda", none, 0⟩ ⟨"identity-int", none, 0⟩
      [parameter] (.atom ⟨"Integer", none, 0⟩) [.atom parameter]
      rfl (by decide) (by simp [lookup]) (by decide) (by simp [lookup])
      (by simp [Lexical.distinctNames])
      (.cons (.atom parameter) [] (.atom parameter) .nil)
  let zeroBody : GeneratedRecursiveMatchBody
      ["identity-list", "identity-int", "identity"] [] :=
    .simple (.literalMacroCall ⟨"identity-int", none, 0⟩ [.atom ⟨"0", none, 0⟩]
      (by decide) (by simp [lookup])
      (.cons (.atom ⟨"0", none, 0⟩) [] (.atom ⟨"0", none, 0⟩) .nil))
  exact .nestedMatch ⟨"match", none, 0⟩
    [.atom ⟨"lambda", none, 0⟩,
      .list [.list [.atom parameter, .atom ⟨"Integer", none, 0⟩]],
      .atom ⟨"Integer", none, 0⟩,
      .list [.atom ⟨"identity-int", none, 0⟩, .atom parameter]]
    lambdaScrutinee rfl
    [⟨"Nil", none, 0⟩] zeroBody [⟨"Cons", none, 0⟩] zeroBody .nil
    rfl (by decide) (by simp [lookup])

theorem representativeNestedMatchAllocatingScrutineeDescriptor_hasCounterEvidence :
    Nonempty (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt
      ["identity-list", "identity-int", "identity"] []
      representativeNestedMatchAllocatingScrutineeDescriptor.toTree advance) := by
  exact ⟨representativeNestedMatchAllocatingScrutineeDescriptor.counterEvidence
    ["identity-list", "identity-int", "identity"] [] (by decide) (by simp [lookup])
    (by decide) (by simp [lookup])⟩

def representativeNestedMatchInsideRowDescriptor :
    GeneratedRecursiveMatchBody ["identity-list", "identity-int", "identity"] [] := by
  let simpleBody : GeneratedRecursiveMatchBody ["identity-list", "identity-int", "identity"] [] :=
    .simple (.literalMacroCall ⟨"identity-int", none, 0⟩ [.atom ⟨"0", none, 0⟩]
      (by decide) (by simp [lookup])
      (.cons (.atom ⟨"0", none, 0⟩) [] (.atom ⟨"0", none, 0⟩) .nil))
  have scrutineeNeutral : CounterNeutralMacroTree ["identity-list", "identity-int", "identity"] []
      (.list [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩]) :=
    .macroCall ⟨"identity-list", none, 0⟩ [.atom ⟨"items", none, 0⟩]
      (by decide) (by simp [lookup])
      (.cons (.atom ⟨"items", none, 0⟩) [] (.atom ⟨"items", none, 0⟩) .nil)
  exact .nestedMatch ⟨"match", none, 0⟩
    [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩]
    (.counterNeutralTree (.list [.atom ⟨"identity-list", none, 0⟩,
      .atom ⟨"items", none, 0⟩]) scrutineeNeutral) rfl
    [⟨"Nil", none, 0⟩] representativeNestedMatchDescriptor
    [⟨"Cons", none, 0⟩] simpleBody .nil
    rfl (by decide) (by simp [lookup])

theorem representativeNestedMatchInsideRowDescriptor_hasCounterEvidence :
    Nonempty (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt
      ["identity-list", "identity-int", "identity"] []
      representativeNestedMatchInsideRowDescriptor.toTree advance) := by
  exact ⟨representativeNestedMatchInsideRowDescriptor.counterEvidence
    ["identity-list", "identity-int", "identity"] [] (by decide) (by simp [lookup])
    (by decide) (by simp [lookup])⟩

/-- Typed root dispatcher for recursively described match rows. It obtains
    each case-body counter profile and binder-token schedule from the recursive
    descriptors, including match forms nested in a case body. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfGeneratedRecursiveRows
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstPattern : List Atom) (firstBody : GeneratedRecursiveMatchBody (macroNames ruleSet) root.holes)
    (secondPattern : List Atom) (secondBody : GeneratedRecursiveMatchBody (macroNames ruleSet) root.holes)
    (tail : GeneratedRecursiveMatchRows (macroNames ruleSet) root.holes)
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames ruleSet).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name root.holes).isNone = true)
    (scrutineeBody : GeneratedRecursiveMatchBody (macroNames ruleSet) root.holes)
    (scrutineeShape : scrutineeBody.toTree = .list scrutineeItems)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems ::
        .list [.list (firstPattern.map Tree.atom), firstBody.toTree] ::
        .list [.list (secondPattern.map Tree.atom), secondBody.toTree] :: tail.toTree))
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : Option (TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed))
    (scopeSame : source = target)
    (scopeValid : NLisp.ScopedSyntax.Valid target) :
    CTypedProfileMatchDispatchResult ruleSet scrutineeItems
      (.list [.list (firstPattern.map Tree.atom), firstBody.toTree] ::
        .list [.list (secondPattern.map Tree.atom), secondBody.toTree] :: tail.toTree)
      source target environment arguments result := by
  cases scopeSame
  let scopeEmbedding : NLisp.ScopedSyntax.Embedding source source :=
    { source_valid := scopeValid
      target_valid := scopeValid
      rename := fun v => v
      preserves := by intro ty v; rfl }
  let rows : GeneratedRecursiveMatchRows (macroNames ruleSet) root.holes :=
    .cons firstPattern firstBody (.cons secondPattern secondBody tail)
  let firstCase := Tree.list [.list (firstPattern.map Tree.atom), firstBody.toTree]
  let secondCase := Tree.list [.list (secondPattern.map Tree.atom), secondBody.toTree]
  let remainingCases := secondCase :: tail.toTree
  let caseRows := firstCase :: remainingCases
  have caseSourcesRoot := rows.caseSources (macroNames ruleSet) root.holes identityKnown
    identityNotHole letNotMacro letNotHole
  have caseSourcesRoot' : RecursiveMacroCopyProfileCaseSources (macroNames ruleSet)
      root.holes caseRows caseSourcesRoot.1 := by
    simpa [rows, caseRows, firstCase, secondCase, remainingCases,
      GeneratedRecursiveMatchRows.toTree] using caseSourcesRoot.2
  let scrutineeGenerated := scrutineeBody.counterEvidence (macroNames ruleSet) root.holes
    identityKnown identityNotHole letNotMacro letNotHole
  have scrutineeProfileRoot : CMacroCopy.CounterAdvancingInitializerAt
      (macroNames ruleSet) root.holes (.list scrutineeItems) scrutineeGenerated.1 := by
    rw [← scrutineeShape]
    exact scrutineeGenerated.2
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ childFuel =>
      let indexed := CTypedMatchCasesCopyEvidenceAt.ofRoot ruleSet childFuel fresh
        input output final root matchHead scrutineeItems firstCase secondCase (tail.toTree)
        (by simpa [firstCase, secondCase] using templateShape)
        matchForm matchNotMacro matchNotHole
      let copyEvidence := indexed.evidence
      have scrutineeProfileCopy : CMacroCopy.CounterAdvancingInitializerAt
          (macroNames ruleSet) copyEvidence.holes (.list copyEvidence.scrutineeItems)
          scrutineeGenerated.1 := by
        rw [indexed.holesEq, indexed.scrutineeItemsEq]
        exact scrutineeProfileRoot
      have caseSourcesCopy : RecursiveMacroCopyProfileCaseSources (macroNames ruleSet)
          copyEvidence.holes caseRows caseSourcesRoot.1 := by
        rw [indexed.holesEq]
        exact caseSourcesRoot'
      let casesProfile := caseSourcesCopy.counterAdvancingAt (macroNames ruleSet)
        copyEvidence.holes caseRows caseSourcesRoot.1
      let tokenEvidence := copyEvidence.binderTokenEvidence_ofProfileSources
        caseSourcesRoot.1 caseSourcesCopy
      have counterEquation := copyEvidence.final_eq_fresh_add_advances
        scrutineeGenerated.1 caseSourcesRoot.1 scrutineeProfileCopy casesProfile
      let typedStep := CTypedStep.ofRootWithOutputReaderOptional ruleSet source source environment
        arguments result (childFuel + 1) fresh input output final root typed outputExpr
        outputRead typedOutput duplicatedHole (.noFreshBinder scopeEmbedding)
      exact ⟨copyEvidence, copyEvidence.caseRowsValid, scrutineeGenerated.1, caseSourcesRoot.1,
        tokenEvidence, counterEquation, typedStep⟩

theorem representativeNestedMatchDescriptor_generatedMatchMacroProfile :
    (deriveGeneratedMatchMacroProfile ["identity-list", "identity-int"] []
      representativeNestedMatchDescriptor.toTree).isSome = true := by
  native_decide

/-- A concrete nested match body with two constructor cases is accepted by the
deep recursive classifier. This pins down the match branch independently of
the outer root match dispatcher. -/
theorem representativeNestedMatchBody_deepProfile :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      ["identity-list", "identity-int"] [] representativeNestedMatchBody).isSome = true := by
  native_decide

/-- The combined recursive classifier returns a fresh-counter witness for the
    same nested-match syntax. This exercises the match-aware fallback on top
    of recursively classified macro-call children. -/
theorem representativeNestedMatchBody_generatedMatchMacroProfile :
    (deriveGeneratedMatchMacroProfile ["identity-list", "identity-int"] []
      representativeNestedMatchBody).isSome = true := by
  native_decide

def representativeNestedMatchInsideRow : Tree :=
  .list [.atom ⟨"match", none, 0⟩,
    .list [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩],
    .list [.list [.atom ⟨"Nil", none, 0⟩], representativeNestedMatchBody],
    .list [.list [.atom ⟨"Cons", none, 0⟩],
      .list [.atom ⟨"identity-int", none, 0⟩, .atom ⟨"0", none, 0⟩]]]

/-- A match may itself occur as a case body. The combined source classifier
    recursively composes the inner case profiles with the outer dispatch. -/
theorem representativeNestedMatchInsideRow_generatedMatchMacroProfile :
    (deriveGeneratedMatchMacroProfile ["identity-list", "identity-int"] []
      representativeNestedMatchInsideRow).isSome = true := by
  native_decide

theorem oneBindingIdentityLet_success_deepProfile_and_counterFor
    (macros : List String) (holes : Holes)
    (macroKnown : macros.contains "identity" = true)
    (identityNotHole : (lookup "identity" holes).isNone = true)
    (letNotMacro : macros.contains "let" = false)
    (letNotHole : (lookup "let" holes).isNone = true)
    (fuel origin fresh final : Nat) (renames : Renames)
    (argument : Atom) (copied : Tree)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (oneBindingIdentityLet argument) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (oneBindingIdentityLet argument)).isSome = true ∧
      final = fresh + 1 := by
  have finalCounter :=
    (oneBindingIdentityLetProfileSourceFor macros holes macroKnown identityNotHole
      letNotMacro letNotHole argument).counterAdvancingAt
      macros holes (oneBindingIdentityLet argument) (fuel + 1)
      origin renames fresh copied final accepted
  exact ⟨oneBindingIdentityLet_deepProfileFor macros holes macroKnown identityNotHole
    letNotMacro letNotHole argument, by simpa using finalCounter⟩

/-- Root-driven profile generation for an atomic scrutinee and one default
case whose body is in the generated one-binding let grammar. The root carries
the successful copy evidence; profile flags are derived from the syntax and
the actual root hole environment. -/
theorem RootExpansionEvidence.atomScrutinee_defaultOneBindingIdentityLetProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead scrutinee : Atom) (argument : Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutinee,
        .list [.list [], oneBindingIdentityLet argument]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.atom scrutinee)).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes [.list [.list [], oneBindingIdentityLet argument]]).isSome = true := by
  have scrutineeAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        (macroNames ruleSet) root.holes (.atom scrutinee)).isSome = true := by
    rfl
  have bodyAccepted := oneBindingIdentityLet_deepProfileFor (macroNames ruleSet) root.holes
    identityKnown identityNotHole letNotMacro letNotHole argument
  have caseProfiles := deriveDeepCaseProfiles_singleDefault_ofBodyProfile
    (macroNames ruleSet) root.holes (oneBindingIdentityLet argument) bodyAccepted
  exact ⟨scrutineeAccepted, caseProfiles⟩

theorem deriveDeepCaseProfiles_twoPatterns_ofBodyProfiles
    (macros : List String) (holes : Holes)
    (firstConstructor secondConstructor : Atom) (parameters : List Atom)
    (firstBody secondBody : Tree)
    (firstBodyAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        macros holes firstBody).isSome = true)
    (secondBodyAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        macros holes secondBody).isSome = true) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      [.list [.list [.atom firstConstructor], firstBody],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom), secondBody]]).isSome = true := by
  have firstCase := deriveDeepCaseProfiles_singlePattern_ofBodyProfile macros holes
    (.atom firstConstructor) [] firstBody firstBodyAccepted
  have secondCase := deriveDeepCaseProfiles_singlePattern_ofBodyProfile macros holes
    (.atom secondConstructor) (parameters.map Tree.atom) secondBody secondBodyAccepted
  cases firstResult : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes firstBody with
  | none => simp [firstResult] at firstBodyAccepted
  | some firstProfile =>
      cases secondResult : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
          macros holes secondBody with
      | none => simp [secondResult] at secondBodyAccepted
      | some secondProfile =>
          simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
            firstResult, secondResult]

theorem OneBindingIdentityLetCaseRow.deepProfiles
    (macros : List String) (holes : Holes)
    (identityKnown : macros.contains "identity" = true)
    (identityNotHole : (lookup "identity" holes).isNone = true)
    (letNotMacro : macros.contains "let" = false)
    (letNotHole : (lookup "let" holes).isNone = true)
    (rows : List OneBindingIdentityLetCaseRow) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      (rows.map OneBindingIdentityLetCaseRow.toTree)).isSome = true := by
  induction rows with
  | nil => simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls]
  | cons row tail ih =>
      have bodyAccepted := oneBindingIdentityLet_deepProfileFor macros holes
        identityKnown identityNotHole letNotMacro letNotHole row.argument
      have bodyResult : (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
          macros holes (oneBindingIdentityLet row.argument)).isSome = true := bodyAccepted
      cases bodyDerived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
          macros holes (oneBindingIdentityLet row.argument) with
      | none => simp [bodyDerived] at bodyResult
      | some bodyProfile =>
          cases tailDerived : deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
              macros holes (tail.map OneBindingIdentityLetCaseRow.toTree) with
          | none => simp [tailDerived] at ih
          | some tailProfile =>
              simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                OneBindingIdentityLetCaseRow.toTree, bodyDerived, tailDerived]

theorem RootExpansionEvidence.atomScrutinee_oneBindingIdentityLetRowsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead scrutinee : Atom) (rows : List OneBindingIdentityLetCaseRow)
    (templateShape : root.template = .list
      (.atom matchHead :: .atom scrutinee :: rows.map OneBindingIdentityLetCaseRow.toTree))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.atom scrutinee)).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes (rows.map OneBindingIdentityLetCaseRow.toTree)).isSome = true := by
  exact ⟨by rfl,
    OneBindingIdentityLetCaseRow.deepProfiles (macroNames ruleSet) root.holes
      identityKnown identityNotHole letNotMacro letNotHole rows⟩

theorem RootExpansionEvidence.atomScrutinee_twoPatternOneBindingIdentityLetProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead scrutinee firstConstructor secondConstructor : Atom)
    (parameters : List Atom) (firstArgument secondArgument : Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutinee,
       .list [.list [.atom firstConstructor], oneBindingIdentityLet firstArgument],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         oneBindingIdentityLet secondArgument]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.atom scrutinee)).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [.atom firstConstructor], oneBindingIdentityLet firstArgument],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         oneBindingIdentityLet secondArgument]]).isSome = true := by
  have firstBody := oneBindingIdentityLet_deepProfileFor (macroNames ruleSet) root.holes
    identityKnown identityNotHole letNotMacro letNotHole firstArgument
  have secondBody := oneBindingIdentityLet_deepProfileFor (macroNames ruleSet) root.holes
    identityKnown identityNotHole letNotMacro letNotHole secondArgument
  have cases := deriveDeepCaseProfiles_twoPatterns_ofBodyProfiles (macroNames ruleSet)
    root.holes firstConstructor secondConstructor parameters
    (oneBindingIdentityLet firstArgument)
    (oneBindingIdentityLet secondArgument) firstBody secondBody
  exact ⟨by rfl, cases⟩

noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomScrutinee_twoPatternOneBindingIdentityLet
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead scrutinee firstConstructor secondConstructor : Atom)
    (parameters : List Atom) (firstArgument secondArgument : Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutinee,
       .list [.list [.atom firstConstructor], oneBindingIdentityLet firstArgument],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         oneBindingIdentityLet secondArgument]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedAtomScrutineeMatchDispatchResult ruleSet
      [.list [.list [.atom firstConstructor], oneBindingIdentityLet firstArgument],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         oneBindingIdentityLet secondArgument]]
      source target environment arguments result := by
  have rootProfiles := RootExpansionEvidence.atomScrutinee_twoPatternOneBindingIdentityLetProfiles
    ruleSet fuel fresh input output final root matchHead scrutinee firstConstructor
    secondConstructor parameters firstArgument secondArgument templateShape matchForm
    dedicatedDispatch identityKnown identityNotHole letNotMacro letNotHole
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      let firstCase : Tree := .list
        [.list [.atom firstConstructor], oneBindingIdentityLet firstArgument]
      let secondCase : Tree := .list
        [.list (.atom secondConstructor :: parameters.map Tree.atom),
          oneBindingIdentityLet secondArgument]
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .atom scrutinee, firstCase, secondCase]) =
            some (output, final) := by
        simp only [firstCase, secondCase]
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.atom scrutinee) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee [firstCase, secondCase] = some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutinee) firstCase secondCase [] output substitutedHead
              matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutinee) firstCase secondCase [] output matchForm matchNotMacro
              (by simp [matchHole]) rootCopy
      let copiedScrutinee := Classical.choose matchParts
      have afterScrutineeAndCases := Classical.choose_spec matchParts
      let afterScrutinee := Classical.choose afterScrutineeAndCases
      have copiedCasesAndProofs := Classical.choose_spec afterScrutineeAndCases
      let copiedCases := Classical.choose copiedCasesAndProofs
      have scrutineeAndCasesProofs := Classical.choose_spec copiedCasesAndProofs
      rcases scrutineeAndCasesProofs with ⟨scrutineeCopy, casesAndOutput⟩
      rcases casesAndOutput with ⟨casesCopy, _outputShape⟩
      have packagedCasesCopy :
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor], oneBindingIdentityLet firstArgument],
             .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
               oneBindingIdentityLet secondArgument]] = some (copiedCases, final) := by
        simpa [firstCase, secondCase, afterScrutinee, copiedCases] using casesCopy
      let copyEvidence : CTypedAtomScrutineeMatchCopyEvidence (macroNames ruleSet)
          [.list [.list [.atom firstConstructor], oneBindingIdentityLet firstArgument],
           .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
             oneBindingIdentityLet secondArgument]] :=
        ⟨matchFuel, root.origin, fresh, final, root.holes, scrutinee, copiedScrutinee,
          afterScrutinee, copiedCases, scrutineeCopy, packagedCasesCopy⟩
      have caseSources := Classical.choice
        (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls_correct
          (macroNames ruleSet) root.holes
          [.list [.list [.atom firstConstructor], oneBindingIdentityLet firstArgument],
           .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
             oneBindingIdentityLet secondArgument]] rootProfiles.2)
      rcases caseSources with ⟨caseAdvance, sources⟩
      let tokenEvidence := copyEvidence.binderTokenEvidence_ofProfileSources caseAdvance sources
      let counterEquation := copyEvidence.final_eq_fresh_add_advance caseAdvance sources
      let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
        arguments result (matchFuel + 1) fresh input output final root typed outputExpr
        outputRead typedOutput duplicatedHole scopeBoundary
      exact ⟨copyEvidence, copyEvidence.caseRowsValid, caseAdvance, tokenEvidence,
        counterEquation, typedStep⟩

noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomScrutinee_oneBindingIdentityLetRows
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead scrutinee : Atom) (rows : List OneBindingIdentityLetCaseRow)
    (atLeastTwoRows : 2 ≤ rows.length)
    (templateShape : root.template = .list
      (.atom matchHead :: .atom scrutinee :: rows.map OneBindingIdentityLetCaseRow.toTree))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedAtomScrutineeMatchDispatchResult ruleSet
      (rows.map OneBindingIdentityLetCaseRow.toTree)
      source target environment arguments result := by
  have rootProfiles := RootExpansionEvidence.atomScrutinee_oneBindingIdentityLetRowsProfiles
    ruleSet fuel fresh input output final root matchHead scrutinee rows templateShape
    matchForm dedicatedDispatch identityKnown identityNotHole letNotMacro letNotHole
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      cases rows with
      | nil => simp at atLeastTwoRows
      | cons firstRow remainingRows =>
          cases remainingRows with
          | nil => simp at atLeastTwoRows
          | cons secondRow tailRows =>
              let firstCase := OneBindingIdentityLetCaseRow.toTree firstRow
              let secondCase := OneBindingIdentityLetCaseRow.toTree secondRow
              let remainingCases := tailRows.map OneBindingIdentityLetCaseRow.toTree
              let caseRows := (firstRow :: secondRow :: tailRows).map
                OneBindingIdentityLetCaseRow.toTree
              have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
                  root.origin root.holes [] fresh
                  (.list (.atom matchHead :: .atom scrutinee :: caseRows)) =
                    some (output, final) := by
                change copyWithMacros (macroNames ruleSet) (matchFuel + 1)
                  root.origin root.holes [] fresh
                  (.list (.atom matchHead :: .atom scrutinee ::
                    (firstRow :: secondRow :: tailRows).map OneBindingIdentityLetCaseRow.toTree)) =
                  some (output, final)
                rw [← templateShape]
                exact root.copied
              have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
                  (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
                    (.atom scrutinee) = some (copiedScrutinee, afterScrutinee) ∧
                  (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
                    afterScrutinee caseRows = some (copiedCases, final) ∧
                  output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
                cases matchHole : lookup matchHead.name root.holes with
                | some substitutedHead =>
                    exact NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_cases_parts
                      (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
                      (.atom scrutinee) firstCase secondCase remainingCases output substitutedHead
                      matchForm matchHole rootCopy
                | none =>
                    have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
                      rcases dedicatedDispatch with notMacro | matchIsHole
                      · exact notMacro
                      · simp [matchHole] at matchIsHole
                    exact NLisp.MacroTermination.copyWithMacros_match_tree_cases_parts
                      (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
                      (.atom scrutinee) firstCase secondCase remainingCases output
                      matchForm matchNotMacro (by simp [matchHole]) rootCopy
              let copiedScrutinee := Classical.choose matchParts
              have afterScrutineeAndCases := Classical.choose_spec matchParts
              let afterScrutinee := Classical.choose afterScrutineeAndCases
              have copiedCasesAndProofs := Classical.choose_spec afterScrutineeAndCases
              let copiedCases := Classical.choose copiedCasesAndProofs
              have scrutineeAndCasesProofs := Classical.choose_spec copiedCasesAndProofs
              rcases scrutineeAndCasesProofs with ⟨scrutineeCopy, casesAndOutput⟩
              rcases casesAndOutput with ⟨casesCopy, _outputShape⟩
              have packagedCasesCopy :
                  (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
                    afterScrutinee caseRows =
                    some (copiedCases, final) := by
                simpa [firstCase, secondCase, remainingCases, caseRows, afterScrutinee,
                  copiedCases] using
                  casesCopy
              let copyEvidence : CTypedAtomScrutineeMatchCopyEvidence (macroNames ruleSet)
                  caseRows :=
                ⟨matchFuel, root.origin, fresh, final, root.holes, scrutinee,
                  copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopy,
                  packagedCasesCopy⟩
              have caseSources := Classical.choice
                (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls_correct
                  (macroNames ruleSet) root.holes
                  caseRows rootProfiles.2)
              rcases caseSources with ⟨caseAdvance, sources⟩
              let tokenEvidence := copyEvidence.binderTokenEvidence_ofProfileSources
                caseAdvance sources
              let counterEquation := copyEvidence.final_eq_fresh_add_advance
                caseAdvance sources
              let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
                arguments result (matchFuel + 1) fresh input output final root typed outputExpr
                outputRead typedOutput duplicatedHole scopeBoundary
              exact ⟨copyEvidence, copyEvidence.caseRowsValid, caseAdvance, tokenEvidence,
                counterEquation, typedStep⟩

/-- Root-derived typed dispatch for an atomic scrutinee and any finite list of
generated rows in the paper grammar. Row profiles are generated from each
row descriptor; the generic dispatcher derives the actual sequential copy,
fresh counter, binder tokens, and finite `Expands` witness from `root`. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_neutralListScrutinee_generatedRows
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (scrutineeSafe : CounterNeutralMacroTree (macroNames ruleSet) root.holes
      (.list scrutineeItems))
    (rows : List (GeneratedMacroCaseRow (macroNames ruleSet) root.holes))
    (atLeastOneRow : 1 ≤ rows.length)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems ::
        rows.map GeneratedMacroCaseRow.toTree))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet scrutineeItems
      (rows.map GeneratedMacroCaseRow.toTree)
      source target environment arguments result := by
  cases rows with
  | nil => simp at atLeastOneRow
  | cons firstRow tailRows =>
      let firstCase := GeneratedMacroCaseRow.toTree firstRow
      let remainingCases := tailRows.map GeneratedMacroCaseRow.toTree
      have scrutineeAccepted :
          (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
            (macroNames ruleSet) root.holes (.list scrutineeItems)).isSome = true :=
        deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
          (macroNames ruleSet) root.holes (.list scrutineeItems) 0
          (CounterNeutralMacroTree.toProfileSource (macroNames ruleSet) root.holes
            (.list scrutineeItems) scrutineeSafe)
      have rowsAccepted := GeneratedMacroCaseRow.rowsDeepProfiles
        (macroNames ruleSet) root.holes identityKnown identityNotHole letNotMacro letNotHole
        (firstRow :: tailRows)
      have caseProfilesAccepted :
          (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
            root.holes (firstCase :: remainingCases)).isSome = true := by
        simpa [firstCase, remainingCases] using rowsAccepted
      have matchShape : root.template = .list
          (.atom matchHead :: .list scrutineeItems :: firstCase :: remainingCases) := by
        simpa [firstCase, remainingCases] using templateShape
      exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
        environment arguments result fuel fresh input output final root matchHead
        scrutineeItems firstCase remainingCases matchShape matchForm dedicatedDispatch
        scrutineeAccepted caseProfilesAccepted typed outputExpr outputRead typedOutput
        duplicatedHole scopeBoundary

noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_literalMacroCall_oneBindingIdentityLetRows
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead : Atom) (macroArguments : List Tree)
    (rows : List OneBindingIdentityLetCaseRow)
    (atLeastOneRow : 1 ≤ rows.length)
    (templateShape : root.template = .list
      (.atom matchHead :: .list (.atom macroHead :: macroArguments) ::
        rows.map OneBindingIdentityLetCaseRow.toTree))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroNotHole : (lookup macroHead.name root.holes).isNone = true)
    (macroArgumentsNeutral : CounterNeutralMacroTrees (macroNames ruleSet) root.holes
      macroArguments)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet (.atom macroHead :: macroArguments)
      (rows.map OneBindingIdentityLetCaseRow.toTree)
      source target environment arguments result := by
  cases rows with
  | nil => simp at atLeastOneRow
  | cons firstRow tailRows =>
      let firstCase := OneBindingIdentityLetCaseRow.toTree firstRow
      let remainingCases := tailRows.map OneBindingIdentityLetCaseRow.toTree
      have scrutineeAccepted := deriveDeepProfile_literalMacroCall_recursiveNeutralArguments
        (macroNames ruleSet) root.holes macroHead macroArguments macroKnown macroNotHole
        macroArgumentsNeutral
      have allCaseProfiles := OneBindingIdentityLetCaseRow.deepProfiles
        (macroNames ruleSet) root.holes identityKnown identityNotHole letNotMacro letNotHole
        (firstRow :: tailRows)
      have caseProfilesAccepted :
          (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
            root.holes (firstCase :: remainingCases)).isSome = true := by
        simpa [firstCase, remainingCases] using allCaseProfiles
      have matchShape : root.template = .list
          (.atom matchHead :: .list (.atom macroHead :: macroArguments) ::
            firstCase :: remainingCases) := by
        simpa [firstCase, remainingCases] using templateShape
      exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
        environment arguments result fuel fresh input output final root matchHead
        (.atom macroHead :: macroArguments) firstCase remainingCases matchShape matchForm
        dedicatedDispatch scrutineeAccepted caseProfilesAccepted typed outputExpr outputRead
        typedOutput duplicatedHole scopeBoundary

noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_literalMacroCall_atomArg_oneBindingIdentityLetRows
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead : Atom) (macroArgument : Atom)
    (rows : List OneBindingIdentityLetCaseRow)
    (atLeastOneRow : 1 ≤ rows.length)
    (templateShape : root.template = .list
      (.atom matchHead :: .list [.atom macroHead, .atom macroArgument] ::
        rows.map OneBindingIdentityLetCaseRow.toTree))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroNotHole : (lookup macroHead.name root.holes).isNone = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet [.atom macroHead, .atom macroArgument]
      (rows.map OneBindingIdentityLetCaseRow.toTree)
      source target environment arguments result := by
  have macroArgumentsNeutral : CounterNeutralMacroTrees (macroNames ruleSet) root.holes
      [.atom macroArgument] := .cons (.atom macroArgument) [] (.atom macroArgument) .nil
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_literalMacroCall_oneBindingIdentityLetRows
    ruleSet source target environment arguments result fuel fresh input output final root
    matchHead macroHead [.atom macroArgument] rows atLeastOneRow
    (by simpa using templateShape) matchForm dedicatedDispatch macroKnown macroNotHole
    macroArgumentsNeutral identityKnown identityNotHole letNotMacro letNotHole typed outputExpr
    outputRead typedOutput duplicatedHole scopeBoundary

noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_literalMacroCall_atomArg_generatedRows
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead : Atom) (macroArgument : Atom)
    (rows : List (GeneratedMacroCaseRow (macroNames ruleSet) root.holes))
    (atLeastOneRow : 1 ≤ rows.length)
    (templateShape : root.template = .list
      (.atom matchHead :: .list [.atom macroHead, .atom macroArgument] ::
        rows.map GeneratedMacroCaseRow.toTree))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroNotHole : (lookup macroHead.name root.holes).isNone = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet [.atom macroHead, .atom macroArgument]
      (rows.map GeneratedMacroCaseRow.toTree)
      source target environment arguments result := by
  cases rows with
  | nil => simp at atLeastOneRow
  | cons firstRow tailRows =>
      let firstCase := GeneratedMacroCaseRow.toTree firstRow
      let remainingCases := tailRows.map GeneratedMacroCaseRow.toTree
      have macroArgumentsNeutral : CounterNeutralMacroTrees (macroNames ruleSet) root.holes
          [.atom macroArgument] :=
        .cons (.atom macroArgument) [] (.atom macroArgument) .nil
      have scrutineeAccepted := deriveDeepProfile_literalMacroCall_recursiveNeutralArguments
        (macroNames ruleSet) root.holes macroHead [.atom macroArgument] macroKnown macroNotHole
        macroArgumentsNeutral
      have caseProfilesAccepted := GeneratedMacroCaseRow.rowsDeepProfiles
        (macroNames ruleSet) root.holes identityKnown identityNotHole letNotMacro letNotHole
        (firstRow :: tailRows)
      have caseProfilesAccepted' :
          (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
            root.holes (firstCase :: remainingCases)).isSome = true := by
        simpa [firstCase, remainingCases] using caseProfilesAccepted
      have matchShape : root.template = .list
          (.atom matchHead :: .list [.atom macroHead, .atom macroArgument] ::
            firstCase :: remainingCases) := by
        simpa [firstCase, remainingCases] using templateShape
      exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
        environment arguments result fuel fresh input output final root matchHead
        [.atom macroHead, .atom macroArgument] firstCase remainingCases matchShape matchForm
        dedicatedDispatch scrutineeAccepted caseProfilesAccepted' typed outputExpr outputRead
        typedOutput duplicatedHole scopeBoundary

/-- Root-derived typed dispatch specialized to the mixed two-row C fixture.
The root copy determines copied rows, sequential fresh tokens, counter
advances, and the finite `Expands` witness; only the typed-reader and scope
boundary premises remain external to macro-copy profile generation. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_mixedCFixtureRows
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead nilConstructor consConstructor head tail : Atom)
    (identityIntKnown : (macroNames ruleSet).contains "identity-int" = true)
    (identityIntNotHole : (lookup "identity-int" root.holes).isNone = true)
    (plusNotMacro : (macroNames ruleSet).contains "+" = false)
    (templateShape : root.template = .list
      (.atom matchHead ::
        .list [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩] ::
        (mixedCFixtureRows (macroNames ruleSet) root.holes identityIntKnown
          identityIntNotHole plusNotMacro nilConstructor consConstructor head tail).map
          GeneratedMacroCaseRow.toTree))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (identityListKnown : (macroNames ruleSet).contains "identity-list" = true)
    (identityListNotHole : (lookup "identity-list" root.holes).isNone = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet
      [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩]
      ((mixedCFixtureRows (macroNames ruleSet) root.holes identityIntKnown
        identityIntNotHole plusNotMacro nilConstructor consConstructor head tail).map
        GeneratedMacroCaseRow.toTree)
      source target environment arguments result := by
  let rows := mixedCFixtureRows (macroNames ruleSet) root.holes identityIntKnown
    identityIntNotHole plusNotMacro nilConstructor consConstructor head tail
  have rowsNonempty : 1 ≤ rows.length := by simp [rows, mixedCFixtureRows]
  have scrutineeArgumentsSafe : CounterNeutralMacroTrees (macroNames ruleSet) root.holes
      [.atom ⟨"items", none, 0⟩] :=
    .cons (.atom ⟨"items", none, 0⟩) [] (.atom ⟨"items", none, 0⟩) .nil
  have scrutineeSafe : CounterNeutralMacroTree (macroNames ruleSet) root.holes
      (.list [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩]) :=
    .macroCall ⟨"identity-list", none, 0⟩ [.atom ⟨"items", none, 0⟩]
      identityListKnown identityListNotHole scrutineeArgumentsSafe
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_neutralListScrutinee_generatedRows
    ruleSet source target environment arguments result fuel fresh input output final root matchHead
    [.atom ⟨"identity-list", none, 0⟩, .atom ⟨"items", none, 0⟩] scrutineeSafe rows
    rowsNonempty (by simpa [rows] using templateShape) matchForm dedicatedDispatch
    identityKnown identityNotHole letNotMacro letNotHole typed outputExpr outputRead typedOutput
    duplicatedHole scopeBoundary

/-- Typed dispatch for the root-derived let profile family. The successful
root copy supplies the actual sequential case-copy certificate; the generated
case profile supplies binder-token and fresh-counter evidence. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomScrutinee_defaultOneBindingIdentityLet
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead scrutinee : Atom) (argument : Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutinee,
        .list [.list [], oneBindingIdentityLet argument]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (identityKnown : (macroNames ruleSet).contains "identity" = true)
    (identityNotHole : (lookup "identity" root.holes).isNone = true)
    (letNotMacro : (macroNames ruleSet).contains "let" = false)
    (letNotHole : (lookup "let" root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedAtomScrutineeMatchDispatchResult ruleSet
      [.list [.list [], oneBindingIdentityLet argument]]
      source target environment arguments result := by
  have rootProfiles := RootExpansionEvidence.atomScrutinee_defaultOneBindingIdentityLetProfiles
    ruleSet fuel fresh input output final root matchHead scrutinee argument templateShape
    matchForm dedicatedDispatch identityKnown identityNotHole letNotMacro letNotHole
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .atom scrutinee,
            .list [.list [], oneBindingIdentityLet argument]]) = some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.atom scrutinee) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee [.list [.list [], oneBindingIdentityLet argument]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_default_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutinee) (.list [.list [], oneBindingIdentityLet argument]) output
              substitutedHead matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_tree_default_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutinee) (.list [.list [], oneBindingIdentityLet argument]) output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      let copiedScrutinee := Classical.choose matchParts
      have afterScrutineeAndCases := Classical.choose_spec matchParts
      let afterScrutinee := Classical.choose afterScrutineeAndCases
      have copiedCasesAndProofs := Classical.choose_spec afterScrutineeAndCases
      let copiedCases := Classical.choose copiedCasesAndProofs
      have scrutineeAndCasesProofs := Classical.choose_spec copiedCasesAndProofs
      rcases scrutineeAndCasesProofs with ⟨scrutineeCopy, casesAndOutput⟩
      rcases casesAndOutput with ⟨casesCopy, _outputShape⟩
      have packagedCasesCopy :
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee [.list [.list [], oneBindingIdentityLet argument]] =
              some (copiedCases, final) := casesCopy
      let copyEvidence : CTypedAtomScrutineeMatchCopyEvidence (macroNames ruleSet)
          [.list [.list [], oneBindingIdentityLet argument]] :=
        ⟨matchFuel, root.origin, fresh, final, root.holes, scrutinee, copiedScrutinee,
          afterScrutinee, copiedCases, scrutineeCopy, packagedCasesCopy⟩
      have caseSources := Classical.choice
        (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls_correct
          (macroNames ruleSet) root.holes [.list [.list [], oneBindingIdentityLet argument]]
          rootProfiles.2)
      rcases caseSources with ⟨caseAdvance, sources⟩
      let tokenEvidence := copyEvidence.binderTokenEvidence_ofProfileSources caseAdvance sources
      let counterEquation := copyEvidence.final_eq_fresh_add_advance caseAdvance sources
      let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
        arguments result (matchFuel + 1) fresh input output final root typed outputExpr
        outputRead typedOutput duplicatedHole scopeBoundary
      exact ⟨copyEvidence, copyEvidence.caseRowsValid, caseAdvance, tokenEvidence,
        counterEquation, typedStep⟩

theorem CTypedAtomScrutineeMatchDispatchResult.singleStepExpands
    (dispatch : CTypedAtomScrutineeMatchDispatchResult ruleSet caseRows
      source target environment arguments result) :
    Expands ruleSet dispatch.typedStep.input dispatch.typedStep.output := by
  exact c_typed_trace_simulates_expands
    (.more dispatch.typedStep (.done dispatch.typedStep.output))

/-- Parse a successful root template and derive recursive match profiles
    directly from its scrutinee and case rows. The caller supplies the
    successful root certificate and typed output/read correspondence, but no
    copy decomposition, recursive profile sources, or profile acceptance
    flags. The result is absent when the root template is outside the supported
    two-or-more-row match grammar or its children fail profile derivation. -/
noncomputable def CTypedStep.tryAutoMatchTemplateOfRootWithRead
    (ruleSet : List (Nat × Tree))
    (target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (scopeValid : NLisp.ScopedSyntax.Valid target) :
    Option (Σ' scrutineeItems : List Tree,
      Σ' caseRows : List Tree,
        CTypedProfileMatchDispatchResult ruleSet scrutineeItems caseRows
          target target environment arguments result) := by
  have rootFuelPositive : 0 < fuel :=
    NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases templateEq : root.template with
  | atom atom => exact none
  | list templateItems =>
      cases templateItems with
      | nil => exact none
      | cons templateHead templateTail =>
          cases templateHead with
          | atom matchHead =>
              cases templateTail with
              | nil => exact none
              | cons scrutineeTree casesTail =>
                  cases scrutineeTree with
                  | atom _ => exact none
                  | list scrutineeItems =>
                      cases casesTail with
                      | nil => exact none
                      | cons firstCase laterCases =>
                          cases laterCases with
                          | nil => exact none
                          | cons secondCase tail =>
                              by_cases matchForm : matchHead.name = "match"
                              · by_cases matchNotMacro : (macroNames ruleSet).contains
                                    matchHead.name = false
                                · by_cases matchNotHole :
                                      (lookup matchHead.name root.holes).isNone = true
                                  · match deriveGeneratedMatchMacroProfile
                                          (macroNames ruleSet) root.holes (.list scrutineeItems),
                                          deriveGeneratedMatchCaseProfiles (macroNames ruleSet)
                                            root.holes (firstCase :: secondCase :: tail) with
                                    | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                                        some ⟨caseAdvance, caseSources⟩ =>
                                        cases fuel with
                                        | zero =>
                                            omega
                                        | succ childFuel =>
                                            let caseRows := firstCase :: secondCase :: tail
                                            let indexed := CTypedMatchCasesCopyEvidenceAt.ofRoot
                                              ruleSet childFuel fresh input output final root
                                              matchHead scrutineeItems firstCase secondCase tail
                                              templateEq matchForm matchNotMacro matchNotHole
                                            let copyEvidence := indexed.evidence
                                            have scrutineeProfileCopy :
                                                CMacroCopy.CounterAdvancingInitializerAt
                                                  (macroNames ruleSet) copyEvidence.holes
                                                  (.list copyEvidence.scrutineeItems)
                                                  scrutineeAdvance := by
                                              rw [indexed.holesEq, indexed.scrutineeItemsEq]
                                              exact scrutineeProfile
                                            have caseSourcesCopy :
                                                RecursiveMacroCopyProfileCaseSources
                                                  (macroNames ruleSet) copyEvidence.holes
                                                  caseRows caseAdvance := by
                                              rw [indexed.holesEq]
                                              exact caseSources
                                            let casesProfile := caseSourcesCopy.counterAdvancingAt
                                              (macroNames ruleSet) copyEvidence.holes caseRows
                                              caseAdvance
                                            let tokenEvidence :=
                                              copyEvidence.binderTokenEvidence_ofProfileSources
                                                caseAdvance caseSourcesCopy
                                            have counterEquation :=
                                              copyEvidence.final_eq_fresh_add_advances
                                                scrutineeAdvance caseAdvance
                                                scrutineeProfileCopy casesProfile
                                            let scopeEmbedding :
                                                NLisp.ScopedSyntax.Embedding target target :=
                                              { source_valid := scopeValid
                                                target_valid := scopeValid
                                                rename := fun v => v
                                                preserves := by intro ty v; rfl }
                                            let typedStep := CTypedStep.ofRootWithOutputReaderOptional
                                              ruleSet target target environment arguments result
                                              (childFuel + 1)
                                              fresh input output final root typed outputExpr
                                              outputRead typedOutput none
                                              (.noFreshBinder scopeEmbedding)
                                            exact some ⟨scrutineeItems, caseRows,
                                              ⟨copyEvidence, copyEvidence.caseRowsValid,
                                                scrutineeAdvance, caseAdvance, tokenEvidence,
                                                counterEquation, typedStep⟩⟩
                                    | _, _ => exact none
                                  · exact none
                                · exact none
                              · exact none
          | list _ => exact none

/-- Read the copied output and compare it with the typed macro contract before
    constructing the root-derived recursive match dispatch. -/
noncomputable def CTypedStep.tryAutoMatchTemplateOfRootFromReadResult
    (ruleSet : List (Nat × Tree))
    (target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (reader : Option (Σ readResult, MacroExpr (NLisp.ScopedSyntax.types target) readResult))
    (readerEq : reader = readTypedOutput environment output)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (scopeValid : NLisp.ScopedSyntax.Valid target) :
    Option (Σ' scrutineeItems : List Tree,
      Σ' caseRows : List Tree,
        CTypedProfileMatchDispatchResult ruleSet scrutineeItems caseRows
          target target environment arguments result) := by
  cases readerRead : reader with
  | none => exact none
  | some readOutput =>
      rcases readOutput with ⟨readResult, outputExpr⟩
      have outputRead : readTypedOutput environment output =
          some ⟨readResult, outputExpr⟩ := readerEq.symm.trans readerRead
      by_cases resultEq : readResult = result
      · subst readResult
        by_cases typedOutput : typed.output.erase = outputExpr.erase
        · exact CTypedStep.tryAutoMatchTemplateOfRootWithRead ruleSet target environment
            arguments result fuel fresh input output final root typed outputExpr outputRead
            typedOutput scopeValid
        · exact none
      · exact none

/-- Once a concrete reader result is known, the reader-fed root wrapper has
    the same success condition as its lower-level typed match constructor. -/
theorem CTypedStep.tryAutoMatchTemplateOfRootFromReadResult_isSome_iff_withRead
    (ruleSet : List (Nat × Tree))
    (target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (reader : Option (Σ readResult, MacroExpr (NLisp.ScopedSyntax.types target) readResult))
    (readerEq : reader = readTypedOutput environment output)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (scopeValid : NLisp.ScopedSyntax.Valid target)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase) :
    (CTypedStep.tryAutoMatchTemplateOfRootFromReadResult ruleSet target environment
      arguments result fuel fresh input output final root reader readerEq typed
      scopeValid).isSome =
    (CTypedStep.tryAutoMatchTemplateOfRootWithRead ruleSet target environment arguments
      result fuel fresh input output final root typed outputExpr outputRead typedOutput
      scopeValid).isSome := by
  have readerValue : reader = some ⟨result, outputExpr⟩ := readerEq.trans outputRead
  cases readerValue
  simp [CTypedStep.tryAutoMatchTemplateOfRootFromReadResult, outputRead, typedOutput]

noncomputable def CTypedStep.tryAutoMatchTemplateOfRoot
    (ruleSet : List (Nat × Tree))
    (target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (scopeValid : NLisp.ScopedSyntax.Valid target) :
    Option (Σ' scrutineeItems : List Tree,
      Σ' caseRows : List Tree,
        CTypedProfileMatchDispatchResult ruleSet scrutineeItems caseRows
          target target environment arguments result) :=
    CTypedStep.tryAutoMatchTemplateOfRootFromReadResult ruleSet target environment
      arguments result fuel fresh input output final root
      (readTypedOutput environment output) rfl typed scopeValid

end NLisp.MacroContractPreservation
