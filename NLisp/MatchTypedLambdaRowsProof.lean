import NLisp.MatchTypedNestedLetRowsProof

namespace NLisp.MacroContractPreservation

open NLisp.CMacroCopy NLisp.MacroReferenceModel NLisp.MacroTermination
open NLisp.CExpansion

def typedLambdaTreeAtom (name : String) : Tree := typedRowsTreeAtom name
def typedLambdaFreshAtom (name : String) (token : Nat) : Tree :=
  typedRowsFreshAtom name token

def typedLambdaEmptyBodyTree : Tree :=
  .list [typedLambdaTreeAtom "lambda",
    .list [.list [typedLambdaTreeAtom "n", typedLambdaTreeAtom "Integer"]],
    typedLambdaTreeAtom "Integer",
    .list [typedLambdaTreeAtom "identity-int", typedLambdaTreeAtom "n"]]

def typedLambdaFullBodyTree : Tree :=
  .list [typedLambdaTreeAtom "lambda",
    .list [.list [typedLambdaTreeAtom "n", typedLambdaTreeAtom "Integer"]],
    typedLambdaTreeAtom "Integer",
    .list [typedLambdaTreeAtom "identity-int", typedLambdaTreeAtom "head"]]

def typedLambdaCaseRows : List Tree :=
  [.list [.list [typedLambdaTreeAtom "Nil"], typedLambdaEmptyBodyTree],
    .list [.list [typedLambdaTreeAtom "Cons", typedLambdaTreeAtom "head",
      typedLambdaTreeAtom "tail"], typedLambdaFullBodyTree]]

def typedLambdaTemplate : Tree :=
  .list [typedLambdaTreeAtom "match", .list typedRowsScrutineeItems,
    .list [.list [typedLambdaTreeAtom "Nil"], typedLambdaEmptyBodyTree],
    .list [.list [typedLambdaTreeAtom "Cons", typedLambdaTreeAtom "head",
      typedLambdaTreeAtom "tail"], typedLambdaFullBodyTree]]

def typedLambdaChooseRule : Tree :=
  .list [.list [typedLambdaTreeAtom "choose-function"], .list [],
    typedLambdaTreeAtom "Syntax (Function (Integer) Integer)", typedLambdaTemplate]

def typedLambdaRules : List (Nat × Tree) :=
  [(5, typedLambdaChooseRule), (6, typedRowsIdentityRule "identity-int")]

def typedLambdaInput : Tree := .list [typedLambdaTreeAtom "choose-function"]

/-- Copy order: the first row's lambda binder, the two second-row pattern
    binders, then that row's lambda binder. -/
def typedLambdaOutput : Tree :=
  .list [typedLambdaTreeAtom "match",
    .list [
      .atom ⟨"Cons", some 5, 0⟩,
      .atom ⟨"Integer", some 5, 0⟩,
      .atom ⟨"7", some 5, 0⟩,
      .list [.atom ⟨"Nil", some 5, 0⟩, .atom ⟨"Integer", some 5, 0⟩]],
    .list [.list [typedLambdaTreeAtom "Nil"],
      .list [typedLambdaTreeAtom "lambda",
        .list [.list [typedLambdaFreshAtom "#%nlisp6" 20,
          typedLambdaTreeAtom "Integer"]],
        typedLambdaTreeAtom "Integer",
        .list [.atom ⟨"identity-int", some 5, 0⟩,
          typedLambdaFreshAtom "#%nlisp6" 20]]],
    .list [.list [typedLambdaTreeAtom "Cons",
        typedLambdaFreshAtom "#%nlisp7" 23, typedLambdaFreshAtom "#%nlisp8" 26],
      .list [typedLambdaTreeAtom "lambda",
        .list [.list [typedLambdaFreshAtom "#%nlisp9" 29,
          typedLambdaTreeAtom "Integer"]],
        typedLambdaTreeAtom "Integer",
        .list [.atom ⟨"identity-int", some 5, 0⟩,
          typedLambdaFreshAtom "#%nlisp7" 23]]]]

theorem typedLambdaRootAccepted :
    tryRoot typedLambdaRules 12 5 typedLambdaInput =
      .progressed typedLambdaOutput 9 := by
  rfl

def typedLambdaRoot : RootExpansionEvidence typedLambdaRules 12 5
    typedLambdaInput typedLambdaOutput 9 := by
  refine ⟨typedLambdaRootAccepted, 5, typedLambdaChooseRule, [],
    typedLambdaTemplate, ?_, ?_, ?_⟩
  · simp [typedLambdaRules]
  · simp [typedLambdaChooseRule, typedLambdaInput, typedLambdaTreeAtom,
      typedRowsTreeAtom, typedRowsAtom, matchRule, holeEntries]
  · rfl

def typedLambdaIdentityInOne :
    MacroExpr [.integer] (.fn .integer .integer) :=
  typedRowsIdentityFunction.rename (fun v => .succ v)

def typedLambdaIdentityInThree :
    MacroExpr [.integer, .integer, .list .integer] (.fn .integer .integer) :=
  typedRowsIdentityFunction.rename (fun v => .succ (.succ (.succ v)))

def typedLambdaEmptyBody : MacroExpr [] (.fn .integer .integer) :=
  .lam (.app typedLambdaIdentityInOne (.var .zero))

def typedLambdaFullBody :
    MacroExpr [.integer, .list .integer] (.fn .integer .integer) :=
  .lam (.app typedLambdaIdentityInThree (.var (.succ .zero)))

def typedLambdaTypedOutput : MacroExpr [] (.fn .integer .integer) :=
  .matchList (.cons (.int 7) .nil) typedLambdaEmptyBody typedLambdaFullBody

def typedLambdaTypedStep : TypedMacroStep [] [] (.fn .integer .integer) :=
  { contract := ⟨typedLambdaTypedOutput⟩
    substitution := fun impossible => nomatch impossible }

def typedLambdaEnvironment : TypedHoleEnvironment [] := typedRowsOutputEnvironment

theorem typedLambdaScrutineeProfileAccepted :
    (deriveGeneratedMatchMacroProfile (macroNames typedLambdaRules) ([] : Holes)
      (.list typedRowsScrutineeItems)).isSome = true := by
  native_decide

theorem typedLambdaRowsProfilesAccepted :
    (deriveGeneratedMatchCaseProfiles (macroNames typedLambdaRules) ([] : Holes)
      typedLambdaCaseRows).isSome = true := by
  native_decide

def typedLambdaDecoded := readTypedOutput typedLambdaEnvironment typedLambdaOutput

def typedLambdaOutputTermMatches : Bool :=
  decide ((typedLambdaDecoded.map (fun output =>
    (decide (output.1 = .fn .integer .integer), output.2.erase))) =
      some (true, typedLambdaTypedOutput.erase))

theorem typedLambdaOutputTermMatches_true :
    typedLambdaOutputTermMatches = true := by
  exact of_decide_eq_true (by native_decide)

theorem typedLambdaReadMatches :
    ∃ expr : MacroExpr [] (.fn .integer .integer),
      typedLambdaDecoded = some ⟨.fn .integer .integer, expr⟩ ∧
        expr.erase = typedLambdaTypedOutput.erase := by
  have matched := of_decide_eq_true typedLambdaOutputTermMatches_true
  cases readEq : typedLambdaDecoded with
  | none => simp [typedLambdaOutputTermMatches, readEq] at matched
  | some output =>
      rcases output with ⟨ty, expr⟩
      simp only [typedLambdaOutputTermMatches, readEq, Option.map_some] at matched
      rcases Prod.mk.inj (Option.some.inj matched) with ⟨typeEq, termEq⟩
      have typeEq' : ty = .fn .integer .integer := of_decide_eq_true typeEq
      subst ty
      exact ⟨expr, rfl, termEq⟩

noncomputable def typedLambdaAutoOutputExpr :
    MacroExpr [] (.fn .integer .integer) := Classical.choose typedLambdaReadMatches

theorem typedLambdaAutoOutputRead :
    typedLambdaDecoded = some ⟨.fn .integer .integer,
      typedLambdaAutoOutputExpr⟩ := (Classical.choose_spec typedLambdaReadMatches).1

theorem typedLambdaAutoOutputErasure :
    typedLambdaAutoOutputExpr.erase = typedLambdaTypedOutput.erase :=
  (Classical.choose_spec typedLambdaReadMatches).2

theorem typedLambdaTypedOutputMatchesReader :
    typedLambdaTypedStep.output.erase = typedLambdaAutoOutputExpr.erase := by
  rw [typedLambdaAutoOutputErasure]
  simp [typedLambdaTypedStep, TypedMacroStep.output,
    NLisp.TypedExpansion.Expr.subst, NLisp.TypedExpansion.liftSub,
    NLisp.TypedExpansion.liftRen, NLisp.TypedExpansion.Expr.rename,
    typedLambdaTypedOutput, typedLambdaEmptyBody, typedLambdaFullBody,
    typedLambdaIdentityInOne, typedLambdaIdentityInThree,
    typedRowsIdentityFunction]

noncomputable def typedLambdaAutoDispatch :=
  CTypedStep.tryAutoMatchTemplateOfRoot typedLambdaRules [] typedLambdaEnvironment
    [] (.fn .integer .integer) 12 5 typedLambdaInput typedLambdaOutput 9
    typedLambdaRoot typedLambdaTypedStep rfl

noncomputable def typedLambdaWithReadDispatch :=
  CTypedStep.tryAutoMatchTemplateOfRootWithRead typedLambdaRules []
    typedLambdaEnvironment [] (.fn .integer .integer) 12 5 typedLambdaInput
    typedLambdaOutput 9 typedLambdaRoot typedLambdaTypedStep
    typedLambdaAutoOutputExpr
    (by simpa only [typedLambdaDecoded] using typedLambdaAutoOutputRead)
    typedLambdaTypedOutputMatchesReader rfl

theorem typedLambdaWithReadDispatch_succeeds :
    typedLambdaWithReadDispatch.isSome = true := by
  have hScrutExists := Option.isSome_iff_exists.mp typedLambdaScrutineeProfileAccepted
  have hCasesExists := Option.isSome_iff_exists.mp typedLambdaRowsProfilesAccepted
  rcases hScrutExists with ⟨scrutineeProfile, hScrutineeProfile⟩
  rcases hCasesExists with ⟨caseProfiles, hCaseProfiles⟩
  simp only [typedRowsScrutineeItems, typedRowsTreeAtom, typedRowsAtom,
    typedLambdaCaseRows, typedLambdaEmptyBodyTree, typedLambdaFullBodyTree,
    typedLambdaTreeAtom] at hScrutineeProfile hCaseProfiles
  dsimp [typedLambdaWithReadDispatch,
    CTypedStep.tryAutoMatchTemplateOfRootWithRead, typedLambdaRoot,
    typedLambdaTemplate, typedRowsScrutineeItems, typedRowsTreeAtom,
    typedRowsAtom, typedLambdaTreeAtom, typedLambdaCaseRows,
    typedLambdaEmptyBodyTree, typedLambdaFullBodyTree]
  rw [hScrutineeProfile, hCaseProfiles]
  simp [typedRowsMatchNotMacro, typedRowsMatchNotHole, matchRule, holeEntries,
    Nat.casesAuxOn]
  rfl

theorem typedLambdaAutoDispatch_succeeds :
    typedLambdaAutoDispatch.isSome = true := by
  have outputRead : readTypedOutput typedLambdaEnvironment typedLambdaOutput =
      some ⟨.fn .integer .integer, typedLambdaAutoOutputExpr⟩ := by
    simpa only [typedLambdaDecoded] using typedLambdaAutoOutputRead
  have successEq := CTypedStep.tryAutoMatchTemplateOfRootFromReadResult_isSome_iff_withRead
    typedLambdaRules [] typedLambdaEnvironment [] (.fn .integer .integer) 12 5
    typedLambdaInput typedLambdaOutput 9 typedLambdaRoot
    (readTypedOutput typedLambdaEnvironment typedLambdaOutput) rfl
    typedLambdaTypedStep rfl typedLambdaAutoOutputExpr outputRead
    typedLambdaTypedOutputMatchesReader
  have dispatchEq : typedLambdaAutoDispatch.isSome =
      typedLambdaWithReadDispatch.isSome := by
    simpa only [typedLambdaAutoDispatch, CTypedStep.tryAutoMatchTemplateOfRoot,
      typedLambdaWithReadDispatch] using successEq
  rw [dispatchEq]
  exact typedLambdaWithReadDispatch_succeeds

theorem typedLambdaAutoDispatch_expands :
    ∃ dispatch, typedLambdaAutoDispatch = some dispatch ∧
      Expands typedLambdaRules dispatch.2.2.typedStep.input
        dispatch.2.2.typedStep.output := by
  rcases Option.isSome_iff_exists.mp typedLambdaAutoDispatch_succeeds with
    ⟨dispatch, accepted⟩
  exact ⟨dispatch, accepted, dispatch.2.2.singleStepExpands⟩

end NLisp.MacroContractPreservation
