import NLisp.MatchTypedLambdaRowsProof

namespace NLisp.MacroContractPreservation

open NLisp.CMacroCopy NLisp.MacroReferenceModel NLisp.MacroTermination
open NLisp.CExpansion

def typedNestedMatchTreeAtom (name : String) : Tree := typedRowsTreeAtom name
def typedNestedMatchFreshAtom (name : String) (token : Nat) : Tree :=
  typedRowsFreshAtom name token

def typedNestedMatchInnerTree : Tree :=
  .list [typedNestedMatchTreeAtom "match",
    .list [typedNestedMatchTreeAtom "Nil", typedNestedMatchTreeAtom "Integer"],
    .list [.list [typedNestedMatchTreeAtom "Nil"],
      .list [typedNestedMatchTreeAtom "identity-int", typedNestedMatchTreeAtom "0"]],
    .list [.list [typedNestedMatchTreeAtom "Cons",
      typedNestedMatchTreeAtom "inner-head", typedNestedMatchTreeAtom "inner-tail"],
      .list [typedNestedMatchTreeAtom "identity-int",
        typedNestedMatchTreeAtom "inner-head"]]]

def typedNestedMatchEmptyBodyTree : Tree := typedNestedMatchInnerTree

def typedNestedMatchFullBodyTree : Tree :=
  .list [typedNestedMatchTreeAtom "identity-int", typedNestedMatchTreeAtom "head"]

def typedNestedMatchCaseRows : List Tree :=
  [.list [.list [typedNestedMatchTreeAtom "Nil"], typedNestedMatchEmptyBodyTree],
    .list [.list [typedNestedMatchTreeAtom "Cons", typedNestedMatchTreeAtom "head",
      typedNestedMatchTreeAtom "tail"], typedNestedMatchFullBodyTree]]

def typedNestedMatchTemplate : Tree :=
  .list [typedNestedMatchTreeAtom "match", .list typedRowsScrutineeItems,
    .list [.list [typedNestedMatchTreeAtom "Nil"], typedNestedMatchEmptyBodyTree],
    .list [.list [typedNestedMatchTreeAtom "Cons", typedNestedMatchTreeAtom "head",
      typedNestedMatchTreeAtom "tail"], typedNestedMatchFullBodyTree]]

def typedNestedMatchChooseRule : Tree :=
  .list [.list [typedNestedMatchTreeAtom "choose-nested"], .list [],
    typedNestedMatchTreeAtom "Syntax Integer", typedNestedMatchTemplate]

def typedNestedMatchRules : List (Nat × Tree) :=
  [(5, typedNestedMatchChooseRule), (6, typedRowsIdentityRule "identity-int")]

def typedNestedMatchInput : Tree :=
  .list [typedNestedMatchTreeAtom "choose-nested"]

/-- Nested case binders are copied before the later outer row binders. -/
def typedNestedMatchOutput : Tree :=
  .list [typedNestedMatchTreeAtom "match",
    .list [
      .atom ⟨"Cons", some 5, 0⟩,
      .atom ⟨"Integer", some 5, 0⟩,
      .atom ⟨"7", some 5, 0⟩,
      .list [.atom ⟨"Nil", some 5, 0⟩, .atom ⟨"Integer", some 5, 0⟩]],
    .list [.list [typedNestedMatchTreeAtom "Nil"],
      .list [typedNestedMatchTreeAtom "match",
        .list [.atom ⟨"Nil", some 5, 0⟩, .atom ⟨"Integer", some 5, 0⟩],
        .list [.list [typedNestedMatchTreeAtom "Nil"],
          .list [.atom ⟨"identity-int", some 5, 0⟩, .atom ⟨"0", some 5, 0⟩]],
        .list [.list [typedNestedMatchTreeAtom "Cons",
          typedNestedMatchFreshAtom "#%nlisp6" 20,
          typedNestedMatchFreshAtom "#%nlisp7" 23],
          .list [.atom ⟨"identity-int", some 5, 0⟩,
            typedNestedMatchFreshAtom "#%nlisp6" 20]]]],
    .list [.list [typedNestedMatchTreeAtom "Cons",
        typedNestedMatchFreshAtom "#%nlisp8" 26,
        typedNestedMatchFreshAtom "#%nlisp9" 29],
      .list [.atom ⟨"identity-int", some 5, 0⟩,
        typedNestedMatchFreshAtom "#%nlisp8" 26]]]

theorem typedNestedMatchRootAccepted :
    tryRoot typedNestedMatchRules 12 5 typedNestedMatchInput =
      .progressed typedNestedMatchOutput 9 := by
  rfl

def typedNestedMatchRoot : RootExpansionEvidence typedNestedMatchRules 12 5
    typedNestedMatchInput typedNestedMatchOutput 9 := by
  refine ⟨typedNestedMatchRootAccepted, 5, typedNestedMatchChooseRule, [],
    typedNestedMatchTemplate, ?_, ?_, ?_⟩
  · simp [typedNestedMatchRules]
  · simp [typedNestedMatchChooseRule, typedNestedMatchInput,
      typedNestedMatchTreeAtom, typedRowsTreeAtom, typedRowsAtom,
      matchRule, holeEntries]
  · rfl

def typedNestedMatchInnerExpr : MacroExpr [] .integer :=
  .matchList .nil
    (.app typedRowsIdentityFunction (.int 0))
    (.app (typedRowsIdentityFunction.rename (fun v => .succ (.succ v)))
      (.var .zero))

def typedNestedMatchFullBody : MacroExpr [.integer, .list .integer] .integer :=
  .app (typedRowsIdentityFunction.rename (fun v => .succ (.succ v)))
    (.var .zero)

def typedNestedMatchTypedOutput : MacroExpr [] .integer :=
  .matchList (.cons (.int 7) .nil) typedNestedMatchInnerExpr
    typedNestedMatchFullBody

def typedNestedMatchTypedStep : TypedMacroStep [] [] .integer :=
  { contract := ⟨typedNestedMatchTypedOutput⟩
    substitution := fun impossible => nomatch impossible }

def typedNestedMatchEnvironment : TypedHoleEnvironment [] :=
  typedRowsOutputEnvironment

theorem typedNestedMatchScrutineeProfileAccepted :
    (deriveGeneratedMatchMacroProfile (macroNames typedNestedMatchRules)
      ([] : Holes) (.list typedRowsScrutineeItems)).isSome = true := by
  native_decide

theorem typedNestedMatchRowsProfilesAccepted :
    (deriveGeneratedMatchCaseProfiles (macroNames typedNestedMatchRules)
      ([] : Holes) typedNestedMatchCaseRows).isSome = true := by
  native_decide

def typedNestedMatchDecoded :=
  readTypedOutput typedNestedMatchEnvironment typedNestedMatchOutput

def typedNestedMatchOutputTermMatches : Bool :=
  decide ((typedNestedMatchDecoded.map (fun output =>
    (decide (output.1 = .integer), output.2.erase))) =
      some (true, typedNestedMatchTypedOutput.erase))

theorem typedNestedMatchOutputTermMatches_true :
    typedNestedMatchOutputTermMatches = true := by
  exact of_decide_eq_true (by native_decide)

theorem typedNestedMatchReadMatches :
    ∃ expr : MacroExpr [] .integer,
      typedNestedMatchDecoded = some ⟨.integer, expr⟩ ∧
        expr.erase = typedNestedMatchTypedOutput.erase := by
  apply typedRowsReadMatches_generic typedNestedMatchEnvironment
    typedNestedMatchOutput typedNestedMatchTypedOutput.erase
  exact of_decide_eq_true typedNestedMatchOutputTermMatches_true

noncomputable def typedNestedMatchAutoOutputExpr : MacroExpr [] .integer :=
  Classical.choose typedNestedMatchReadMatches

theorem typedNestedMatchAutoOutputRead :
    typedNestedMatchDecoded = some ⟨.integer, typedNestedMatchAutoOutputExpr⟩ :=
  (Classical.choose_spec typedNestedMatchReadMatches).1

theorem typedNestedMatchAutoOutputErasure :
    typedNestedMatchAutoOutputExpr.erase = typedNestedMatchTypedOutput.erase :=
  (Classical.choose_spec typedNestedMatchReadMatches).2

theorem typedNestedMatchTypedOutputMatchesReader :
    typedNestedMatchTypedStep.output.erase = typedNestedMatchAutoOutputExpr.erase := by
  rw [typedNestedMatchAutoOutputErasure]
  simp [typedNestedMatchTypedStep, TypedMacroStep.output,
    NLisp.TypedExpansion.Expr.subst, NLisp.TypedExpansion.liftSub,
    NLisp.TypedExpansion.liftRen, NLisp.TypedExpansion.Expr.rename,
    typedNestedMatchTypedOutput, typedNestedMatchInnerExpr,
    typedNestedMatchFullBody, typedRowsIdentityFunction]

noncomputable def typedNestedMatchAutoDispatch :=
  CTypedStep.tryAutoMatchTemplateOfRoot typedNestedMatchRules []
    typedNestedMatchEnvironment [] .integer 12 5 typedNestedMatchInput
    typedNestedMatchOutput 9 typedNestedMatchRoot typedNestedMatchTypedStep rfl

noncomputable def typedNestedMatchWithReadDispatch :=
  CTypedStep.tryAutoMatchTemplateOfRootWithRead typedNestedMatchRules []
    typedNestedMatchEnvironment [] .integer 12 5 typedNestedMatchInput
    typedNestedMatchOutput 9 typedNestedMatchRoot typedNestedMatchTypedStep
    typedNestedMatchAutoOutputExpr
    (by simpa only [typedNestedMatchDecoded] using typedNestedMatchAutoOutputRead)
    typedNestedMatchTypedOutputMatchesReader rfl

theorem typedNestedMatchWithReadDispatch_succeeds :
    typedNestedMatchWithReadDispatch.isSome = true := by
  have hScrutExists := Option.isSome_iff_exists.mp
    typedNestedMatchScrutineeProfileAccepted
  have hCasesExists := Option.isSome_iff_exists.mp
    typedNestedMatchRowsProfilesAccepted
  rcases hScrutExists with ⟨scrutineeProfile, hScrutineeProfile⟩
  rcases hCasesExists with ⟨caseProfiles, hCaseProfiles⟩
  simp only [typedRowsScrutineeItems, typedRowsTreeAtom, typedRowsAtom,
    typedNestedMatchCaseRows, typedNestedMatchEmptyBodyTree,
    typedNestedMatchFullBodyTree, typedNestedMatchInnerTree,
    typedNestedMatchTreeAtom] at hScrutineeProfile hCaseProfiles
  dsimp [typedNestedMatchWithReadDispatch,
    CTypedStep.tryAutoMatchTemplateOfRootWithRead, typedNestedMatchRoot,
    typedNestedMatchTemplate, typedRowsScrutineeItems, typedRowsTreeAtom,
    typedRowsAtom, typedNestedMatchTreeAtom, typedNestedMatchCaseRows,
    typedNestedMatchEmptyBodyTree, typedNestedMatchFullBodyTree,
    typedNestedMatchInnerTree]
  rw [hScrutineeProfile, hCaseProfiles]
  simp [typedRowsMatchNotMacro, typedRowsMatchNotHole, matchRule, holeEntries,
    Nat.casesAuxOn]
  rfl

theorem typedNestedMatchAutoDispatch_succeeds :
    typedNestedMatchAutoDispatch.isSome = true := by
  have outputRead : readTypedOutput typedNestedMatchEnvironment
      typedNestedMatchOutput =
        some ⟨.integer, typedNestedMatchAutoOutputExpr⟩ := by
    simpa only [typedNestedMatchDecoded] using typedNestedMatchAutoOutputRead
  have successEq := CTypedStep.tryAutoMatchTemplateOfRootFromReadResult_isSome_iff_withRead
    typedNestedMatchRules [] typedNestedMatchEnvironment [] .integer 12 5
    typedNestedMatchInput typedNestedMatchOutput 9 typedNestedMatchRoot
    (readTypedOutput typedNestedMatchEnvironment typedNestedMatchOutput) rfl
    typedNestedMatchTypedStep rfl typedNestedMatchAutoOutputExpr outputRead
    typedNestedMatchTypedOutputMatchesReader
  have dispatchEq : typedNestedMatchAutoDispatch.isSome =
      typedNestedMatchWithReadDispatch.isSome := by
    simpa only [typedNestedMatchAutoDispatch,
      CTypedStep.tryAutoMatchTemplateOfRoot,
      typedNestedMatchWithReadDispatch] using successEq
  rw [dispatchEq]
  exact typedNestedMatchWithReadDispatch_succeeds

theorem typedNestedMatchAutoDispatch_expands :
    ∃ dispatch, typedNestedMatchAutoDispatch = some dispatch ∧
      Expands typedNestedMatchRules dispatch.2.2.typedStep.input
        dispatch.2.2.typedStep.output := by
  rcases Option.isSome_iff_exists.mp typedNestedMatchAutoDispatch_succeeds with
    ⟨dispatch, accepted⟩
  exact ⟨dispatch, accepted, dispatch.2.2.singleStepExpands⟩

end NLisp.MacroContractPreservation
