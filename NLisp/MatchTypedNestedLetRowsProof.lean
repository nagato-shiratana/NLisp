import NLisp.MatchTypedNestedRowsProof

namespace NLisp.MacroContractPreservation

open NLisp.CMacroCopy NLisp.MacroReferenceModel NLisp.MacroTermination
open NLisp.CExpansion

def typedLetTreeAtom (name : String) : Tree := typedRowsTreeAtom name
def typedLetFreshAtom (name : String) (token : Nat) : Tree :=
  typedRowsFreshAtom name token

def typedLetBodyTree (initializer : Tree) : Tree :=
  .list [typedLetTreeAtom "let",
    .list [.list [.list [typedLetTreeAtom "value", typedLetTreeAtom "Integer"],
      initializer]],
    .list [typedLetTreeAtom "identity-int", typedLetTreeAtom "value"]]

def typedLetEmptyBodyTree : Tree :=
  typedLetBodyTree (.list [typedLetTreeAtom "identity-int", typedLetTreeAtom "0"])

def typedLetFullBodyTree : Tree :=
  typedLetBodyTree (.list [typedLetTreeAtom "identity-int", typedLetTreeAtom "head"])

def typedLetCaseRows : List Tree :=
  [.list [.list [typedLetTreeAtom "Nil"], typedLetEmptyBodyTree],
    .list [.list [typedLetTreeAtom "Cons", typedLetTreeAtom "head",
      typedLetTreeAtom "tail"], typedLetFullBodyTree]]

def typedLetTemplate : Tree :=
  .list [typedLetTreeAtom "match", .list typedRowsScrutineeItems,
    .list [.list [typedLetTreeAtom "Nil"], typedLetEmptyBodyTree],
    .list [.list [typedLetTreeAtom "Cons", typedLetTreeAtom "head",
      typedLetTreeAtom "tail"], typedLetFullBodyTree]]

def typedLetChooseRule : Tree :=
  .list [.list [typedLetTreeAtom "choose-constant"], .list [],
    typedLetTreeAtom "Syntax Integer", typedLetTemplate]

def typedLetRules : List (Nat × Tree) :=
  [(5, typedLetChooseRule), (6, typedRowsIdentityRule "identity-int")]

def typedLetInput : Tree := .list [typedLetTreeAtom "choose-constant"]

/-- The two let binders surround the two pattern binders in the copy order.
    Starting at counter 5 gives tokens 20, 23, 26 and 29, ending at 9. -/
def typedLetOutput : Tree :=
  .list [typedLetTreeAtom "match",
    .list [
      .atom ⟨"Cons", some 5, 0⟩,
      .atom ⟨"Integer", some 5, 0⟩,
      .atom ⟨"7", some 5, 0⟩,
      .list [.atom ⟨"Nil", some 5, 0⟩, .atom ⟨"Integer", some 5, 0⟩]],
    .list [.list [typedLetTreeAtom "Nil"],
      .list [typedLetTreeAtom "let",
        .list [.list [.list [typedLetFreshAtom "#%nlisp6" 20,
          typedLetTreeAtom "Integer"],
          .list [.atom ⟨"identity-int", some 5, 0⟩, .atom ⟨"0", some 5, 0⟩]]],
        .list [.atom ⟨"identity-int", some 5, 0⟩, typedLetFreshAtom "#%nlisp6" 20]]],
    .list [.list [typedLetTreeAtom "Cons", typedLetFreshAtom "#%nlisp7" 23,
        typedLetFreshAtom "#%nlisp8" 26],
      .list [typedLetTreeAtom "let",
        .list [.list [.list [typedLetFreshAtom "#%nlisp9" 29,
          typedLetTreeAtom "Integer"],
          .list [.atom ⟨"identity-int", some 5, 0⟩, typedLetFreshAtom "#%nlisp7" 23]]],
        .list [.atom ⟨"identity-int", some 5, 0⟩, typedLetFreshAtom "#%nlisp9" 29]]]]

theorem typedLetRootAccepted :
    tryRoot typedLetRules 12 5 typedLetInput =
      .progressed typedLetOutput 9 := by
  rfl

def typedLetRoot : RootExpansionEvidence typedLetRules 12 5
    typedLetInput typedLetOutput 9 := by
  refine ⟨typedLetRootAccepted, 5, typedLetChooseRule, [], typedLetTemplate,
    ?_, ?_, ?_⟩
  · simp [typedLetRules]
  · simp [typedLetChooseRule, typedLetInput, typedLetTreeAtom,
      typedRowsTreeAtom, typedRowsAtom, matchRule, holeEntries]
  · rfl

def typedLetIdentityInOne : MacroExpr [.integer] (.fn .integer .integer) :=
  typedRowsIdentityFunction.rename (fun v => .succ v)

def typedLetIdentityInTwo :
    MacroExpr [.integer, .list .integer] (.fn .integer .integer) :=
  typedRowsIdentityFunction.rename (fun v => .succ (.succ v))

def typedLetIdentityInThree :
    MacroExpr [.integer, .integer, .list .integer] (.fn .integer .integer) :=
  typedRowsIdentityFunction.rename (fun v => .succ (.succ (.succ v)))

def typedLetEmptyBody : MacroExpr [] .integer :=
  .app (.lam (.app typedLetIdentityInOne (.var .zero)))
    (.app typedRowsIdentityFunction (.int 0))

def typedLetFullBody : MacroExpr [.integer, .list .integer] .integer :=
  .app (.lam (.app typedLetIdentityInThree (.var .zero)))
    (.app typedLetIdentityInTwo (.var .zero))

def typedLetTypedOutput : MacroExpr [] .integer :=
  .matchList (.cons (.int 7) .nil) typedLetEmptyBody typedLetFullBody

def typedLetTypedStep : TypedMacroStep [] [] .integer :=
  { contract := ⟨typedLetTypedOutput⟩
    substitution := fun impossible => nomatch impossible }

def typedLetEnvironment : TypedHoleEnvironment [] := typedRowsOutputEnvironment

theorem typedLetScrutineeProfileAccepted :
    (deriveGeneratedMatchMacroProfile (macroNames typedLetRules) ([] : Holes)
      (.list typedRowsScrutineeItems)).isSome = true := by
  native_decide

theorem typedLetRowsProfilesAccepted :
    (deriveGeneratedMatchCaseProfiles (macroNames typedLetRules) ([] : Holes)
      typedLetCaseRows).isSome = true := by
  native_decide

def typedLetDecoded := readTypedOutput typedLetEnvironment typedLetOutput

def typedLetOutputTermMatches : Bool :=
  decide ((typedLetDecoded.map (fun output =>
    (decide (output.1 = .integer), output.2.erase))) =
      some (true, typedLetTypedOutput.erase))

theorem typedLetOutputTermMatches_true : typedLetOutputTermMatches = true := by
  exact of_decide_eq_true (by native_decide)

theorem typedLetReadMatches :
    ∃ expr : MacroExpr [] .integer,
      typedLetDecoded = some ⟨.integer, expr⟩ ∧
        expr.erase = typedLetTypedOutput.erase := by
  apply typedRowsReadMatches_generic typedLetEnvironment typedLetOutput
    typedLetTypedOutput.erase
  exact of_decide_eq_true typedLetOutputTermMatches_true

noncomputable def typedLetAutoOutputExpr : MacroExpr [] .integer :=
  Classical.choose typedLetReadMatches

theorem typedLetAutoOutputRead :
    typedLetDecoded = some ⟨.integer, typedLetAutoOutputExpr⟩ :=
  (Classical.choose_spec typedLetReadMatches).1

theorem typedLetAutoOutputErasure :
    typedLetAutoOutputExpr.erase = typedLetTypedOutput.erase :=
  (Classical.choose_spec typedLetReadMatches).2

theorem typedLetTypedOutputMatchesReader :
    typedLetTypedStep.output.erase = typedLetAutoOutputExpr.erase := by
  rw [typedLetAutoOutputErasure]
  simp [typedLetTypedStep, TypedMacroStep.output,
    NLisp.TypedExpansion.Expr.subst, NLisp.TypedExpansion.liftSub,
    NLisp.TypedExpansion.liftRen, NLisp.TypedExpansion.Expr.rename,
    typedLetTypedOutput, typedLetEmptyBody, typedLetFullBody,
    typedLetIdentityInOne, typedLetIdentityInTwo, typedLetIdentityInThree,
    typedRowsIdentityFunction]

noncomputable def typedLetAutoDispatch :=
  CTypedStep.tryAutoMatchTemplateOfRoot typedLetRules [] typedLetEnvironment
    [] .integer 12 5 typedLetInput typedLetOutput 9 typedLetRoot typedLetTypedStep rfl

noncomputable def typedLetWithReadDispatch :=
  CTypedStep.tryAutoMatchTemplateOfRootWithRead typedLetRules [] typedLetEnvironment
    [] .integer 12 5 typedLetInput typedLetOutput 9 typedLetRoot typedLetTypedStep
    typedLetAutoOutputExpr
    (by simpa only [typedLetDecoded] using typedLetAutoOutputRead)
    typedLetTypedOutputMatchesReader rfl

theorem typedLetWithReadDispatch_succeeds :
    typedLetWithReadDispatch.isSome = true := by
  have hScrutExists := Option.isSome_iff_exists.mp typedLetScrutineeProfileAccepted
  have hCasesExists := Option.isSome_iff_exists.mp typedLetRowsProfilesAccepted
  rcases hScrutExists with ⟨scrutineeProfile, hScrutineeProfile⟩
  rcases hCasesExists with ⟨caseProfiles, hCaseProfiles⟩
  simp only [typedRowsScrutineeItems, typedRowsTreeAtom, typedRowsAtom,
    typedLetCaseRows, typedLetEmptyBodyTree, typedLetFullBodyTree,
    typedLetBodyTree, typedLetTreeAtom] at hScrutineeProfile hCaseProfiles
  dsimp [typedLetWithReadDispatch, CTypedStep.tryAutoMatchTemplateOfRootWithRead,
    typedLetRoot, typedLetTemplate, typedRowsScrutineeItems, typedRowsTreeAtom,
    typedRowsAtom, typedLetTreeAtom, typedLetBodyTree,
    typedLetEmptyBodyTree, typedLetFullBodyTree]
  rw [hScrutineeProfile, hCaseProfiles]
  simp [typedRowsMatchNotMacro, typedRowsMatchNotHole, matchRule, holeEntries,
    Nat.casesAuxOn]
  rfl

theorem typedLetAutoDispatch_succeeds : typedLetAutoDispatch.isSome = true := by
  have outputRead : readTypedOutput typedLetEnvironment typedLetOutput =
      some ⟨.integer, typedLetAutoOutputExpr⟩ := by
    simpa only [typedLetDecoded] using typedLetAutoOutputRead
  have successEq := CTypedStep.tryAutoMatchTemplateOfRootFromReadResult_isSome_iff_withRead
    typedLetRules [] typedLetEnvironment [] .integer 12 5 typedLetInput typedLetOutput 9
    typedLetRoot (readTypedOutput typedLetEnvironment typedLetOutput) rfl
    typedLetTypedStep rfl typedLetAutoOutputExpr outputRead typedLetTypedOutputMatchesReader
  have dispatchEq : typedLetAutoDispatch.isSome = typedLetWithReadDispatch.isSome := by
    simpa only [typedLetAutoDispatch, CTypedStep.tryAutoMatchTemplateOfRoot,
      typedLetWithReadDispatch] using successEq
  rw [dispatchEq]
  exact typedLetWithReadDispatch_succeeds

theorem typedLetAutoDispatch_expands :
    ∃ dispatch, typedLetAutoDispatch = some dispatch ∧
      Expands typedLetRules dispatch.2.2.typedStep.input
        dispatch.2.2.typedStep.output := by
  rcases Option.isSome_iff_exists.mp typedLetAutoDispatch_succeeds with
    ⟨dispatch, accepted⟩
  exact ⟨dispatch, accepted, dispatch.2.2.singleStepExpands⟩

end NLisp.MacroContractPreservation
