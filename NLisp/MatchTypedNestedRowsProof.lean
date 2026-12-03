import NLisp.MacroLetProfileBridge

namespace NLisp.MacroContractPreservation

open NLisp.CMacroCopy NLisp.MacroReferenceModel NLisp.MacroTermination
open NLisp.CExpansion

def typedRowsAtom (name : String) : Atom := ⟨name, none, 0⟩
def typedRowsTreeAtom (name : String) : Tree := .atom (typedRowsAtom name)
def typedRowsFreshAtom (name : String) (token : Nat) : Tree :=
  .atom ⟨name, none, token⟩

def typedRowsScrutineeItems : List Tree :=
  [typedRowsTreeAtom "Cons", typedRowsTreeAtom "Integer",
    typedRowsTreeAtom "7",
    .list [typedRowsTreeAtom "Nil", typedRowsTreeAtom "Integer"]]

def typedRowsTemplate : Tree :=
  .list [typedRowsTreeAtom "match", .list typedRowsScrutineeItems,
    .list [.list [typedRowsTreeAtom "Nil"],
      .list [typedRowsTreeAtom "identity-int", typedRowsTreeAtom "0"]],
    .list [.list [typedRowsTreeAtom "Cons", typedRowsTreeAtom "head",
      typedRowsTreeAtom "tail"],
      .list [typedRowsTreeAtom "identity-int", typedRowsTreeAtom "head"]]]

def typedRowsCaseRows : List Tree :=
  [.list [.list [typedRowsTreeAtom "Nil"],
      .list [typedRowsTreeAtom "identity-int", typedRowsTreeAtom "0"]],
    .list [.list [typedRowsTreeAtom "Cons", typedRowsTreeAtom "head",
        typedRowsTreeAtom "tail"],
      .list [typedRowsTreeAtom "identity-int", typedRowsTreeAtom "head"]]]

def typedRowsIdentityRule (name : String) : Tree :=
  .list [.list [typedRowsTreeAtom name, typedRowsTreeAtom "value"],
    .list [], typedRowsTreeAtom "Syntax Integer", typedRowsTreeAtom "value"]

def typedRowsChooseRule : Tree :=
  .list [.list [typedRowsTreeAtom "choose-constant"], .list [],
    typedRowsTreeAtom "Syntax Integer", typedRowsTemplate]

def typedRowsRules : List (Nat × Tree) :=
  [(5, typedRowsChooseRule), (6, typedRowsIdentityRule "identity-int"),
    (7, typedRowsIdentityRule "identity")]

def typedRowsInput : Tree := .list [typedRowsTreeAtom "choose-constant"]

/-- The concrete result of copying the fixture template. The two row binders
    are freshened to tokens 5 and 8 from origin 5 and initial counter 0. -/
def typedRowsOutput : Tree :=
  .list [typedRowsTreeAtom "match",
    .list [
      .atom ⟨"Cons", some 5, 0⟩,
      .atom ⟨"Integer", some 5, 0⟩,
      .atom ⟨"7", some 5, 0⟩,
      .list [.atom ⟨"Nil", some 5, 0⟩, .atom ⟨"Integer", some 5, 0⟩]],
    .list [.list [typedRowsTreeAtom "Nil"],
      .list [.atom ⟨"identity-int", some 5, 0⟩, .atom ⟨"0", some 5, 0⟩]],
    .list [.list [typedRowsTreeAtom "Cons", typedRowsFreshAtom "#%nlisp1" 5,
        typedRowsFreshAtom "#%nlisp2" 8],
      .list [.atom ⟨"identity-int", some 5, 0⟩, typedRowsFreshAtom "#%nlisp1" 5]]]

def typedRowsIdentityFunction : MacroExpr [] (.fn .integer .integer) :=
  .lam (.var .zero)

def typedRowsTypedOutput : MacroExpr [] .integer :=
  .matchList (.cons (.int 7) .nil)
    (.app typedRowsIdentityFunction (.int 0))
    (.app (typedRowsIdentityFunction.rename (fun v => .succ (.succ v)))
      (.var .zero))

def typedRowsTypedStep : TypedMacroStep [] [] .integer :=
  { contract := ⟨typedRowsTypedOutput⟩
    substitution := fun impossible => nomatch impossible }

def typedRowsOutputEnvironment : TypedHoleEnvironment [] :=
  [("identity-int", ⟨.fn .integer .integer, typedRowsIdentityFunction⟩)]

theorem typedRowsRootAccepted :
    tryRoot typedRowsRules 12 0 typedRowsInput =
      .progressed typedRowsOutput 2 := by
  rfl

def typedRowsRoot : RootExpansionEvidence typedRowsRules 12 0
    typedRowsInput typedRowsOutput 2 := by
  refine ⟨typedRowsRootAccepted, 5, typedRowsChooseRule, [], typedRowsTemplate,
    ?_, ?_, ?_⟩
  · simp [typedRowsRules]
  · simp [typedRowsChooseRule, typedRowsInput, typedRowsTreeAtom, typedRowsAtom,
      matchRule, holeEntries]
  · rfl

theorem typedRowsRoot_template : typedRowsRoot.template = typedRowsTemplate := rfl

theorem typedRowsRoot_holes : typedRowsRoot.holes = [] := rfl

theorem typedRowsScrutineeProfileAccepted :
    (deriveGeneratedMatchMacroProfile (macroNames typedRowsRules)
      ([] : Holes) (.list typedRowsScrutineeItems)).isSome = true := by
  native_decide

theorem typedRowsCaseProfilesAccepted :
    (deriveGeneratedMatchCaseProfiles (macroNames typedRowsRules)
      ([] : Holes) typedRowsCaseRows).isSome = true := by
  native_decide

theorem typedRowsMatchNotMacro :
    (macroNames typedRowsRules).contains "match" = false := by
  native_decide

theorem typedRowsMatchNotHole :
    (lookup "match" ([] : Holes)).isNone = true := by
  simp [lookup]

def typedRowsLambdaBodyProfileTree : Tree :=
  .list [typedRowsTreeAtom "lambda",
    .list [.list [typedRowsTreeAtom "n", typedRowsTreeAtom "Integer"]],
    typedRowsTreeAtom "Integer",
    .list [typedRowsTreeAtom "identity-int",
      .list [typedRowsTreeAtom "+", typedRowsTreeAtom "n", typedRowsTreeAtom "0"]]]

def typedRowsLetBodyProfileTree : Tree :=
  .list [typedRowsTreeAtom "let",
    .list [.list [.list [typedRowsTreeAtom "value", typedRowsTreeAtom "Integer"],
      .list [typedRowsTreeAtom "identity-int", typedRowsTreeAtom "0"]]],
    .list [typedRowsTreeAtom "identity-int", typedRowsTreeAtom "value"]]

def typedRowsLambdaLetCaseRows : List Tree :=
  [.list [.list [typedRowsTreeAtom "Nil"], typedRowsLambdaBodyProfileTree],
    .list [.list [typedRowsTreeAtom "Cons", typedRowsTreeAtom "head",
        typedRowsTreeAtom "tail"], typedRowsLetBodyProfileTree]]

theorem typedRowsLambdaBodyProfileAccepted :
    (deriveGeneratedMatchMacroProfile (macroNames typedRowsRules) ([] : Holes)
      typedRowsLambdaBodyProfileTree).isSome = true := by
  native_decide

theorem typedRowsLetBodyProfileAccepted :
    (deriveGeneratedMatchMacroProfile (macroNames typedRowsRules) ([] : Holes)
      typedRowsLetBodyProfileTree).isSome = true := by
  native_decide

theorem typedRowsLambdaLetRowsProfilesAccepted :
    (deriveGeneratedMatchCaseProfiles (macroNames typedRowsRules) ([] : Holes)
      typedRowsLambdaLetCaseRows).isSome = true := by
  native_decide

def typedRowsDecoded := readTypedOutput typedRowsOutputEnvironment typedRowsOutput

def typedRowsOutputReadable : Bool :=
  match typedRowsDecoded with
  | some ⟨.integer, _⟩ => true
  | _ => false

theorem typedRowsOutputReadable_true : typedRowsOutputReadable = true := by
  native_decide

def typedRowsReadTerm : Option (Bool × NLisp.TypedExpansion.Term) :=
  typedRowsDecoded.map (fun output => (decide (output.1 = .integer), output.2.erase))

def typedRowsOutputTermMatches : Bool :=
  decide (typedRowsReadTerm = some (true, typedRowsTypedOutput.erase))

theorem typedRowsOutputTermMatches_true : typedRowsOutputTermMatches = true := by
  native_decide

theorem typedRowsReadMatches_generic {Γ : List MacroTy}
    (environment : TypedHoleEnvironment Γ) (tree : Tree)
    (expected : NLisp.TypedExpansion.Term)
    (hmatches : (readTypedOutput environment tree).map
      (fun output => (decide (output.1 = .integer), output.2.erase)) =
        some (true, expected)) :
    ∃ expr : MacroExpr Γ .integer,
      readTypedOutput environment tree = some ⟨.integer, expr⟩ ∧
        expr.erase = expected := by
  cases readEq : readTypedOutput environment tree with
  | none => simp [readEq] at hmatches
  | some output =>
      rcases output with ⟨ty, expr⟩
      simp only [readEq, Option.map_some] at hmatches
      have pairEq := Option.some.inj hmatches
      have parts := Prod.mk.inj pairEq
      have tyEq : ty = .integer := of_decide_eq_true parts.1
      subst ty
      exact ⟨expr, rfl, parts.2⟩

theorem typedRowsReadMatches :
    ∃ expr : MacroExpr [] .integer, typedRowsDecoded = some ⟨.integer, expr⟩ ∧
      expr.erase = typedRowsTypedOutput.erase := by
  apply typedRowsReadMatches_generic typedRowsOutputEnvironment typedRowsOutput
    typedRowsTypedOutput.erase
  exact of_decide_eq_true typedRowsOutputTermMatches_true

noncomputable def typedRowsAutoOutputExpr : MacroExpr [] .integer :=
  Classical.choose typedRowsReadMatches

theorem typedRowsAutoOutputRead :
    typedRowsDecoded = some ⟨.integer, typedRowsAutoOutputExpr⟩ :=
  (Classical.choose_spec typedRowsReadMatches).1

theorem typedRowsAutoOutputErasure :
    typedRowsAutoOutputExpr.erase = typedRowsTypedOutput.erase :=
  (Classical.choose_spec typedRowsReadMatches).2

noncomputable def typedRowsAutoTypedStep : TypedMacroStep [] [] .integer :=
  { contract := ⟨typedRowsAutoOutputExpr⟩
    substitution := fun impossible => nomatch impossible }

theorem typedRowsTypedOutputMatchesReader :
    typedRowsTypedStep.output.erase = typedRowsAutoOutputExpr.erase := by
  rw [typedRowsAutoOutputErasure]
  simp [typedRowsTypedStep, TypedMacroStep.output, NLisp.TypedExpansion.Expr.subst,
    NLisp.TypedExpansion.liftSub, NLisp.TypedExpansion.liftRen,
    NLisp.TypedExpansion.Expr.rename, typedRowsTypedOutput, typedRowsIdentityFunction]

def typedRowsIdentityEmbedding : NLisp.ScopedSyntax.Embedding [] [] :=
  { source_valid := rfl
    target_valid := rfl
    rename := fun v => v
    preserves := by intro ty v; cases v }

def typedRowsTypedCStep : CTypedStep typedRowsRules
    (typedOutputCorresponds typedRowsOutputEnvironment) [] [] [] .integer :=
  CTypedStep.ofRootWithOutputReaderOptional typedRowsRules [] []
    typedRowsOutputEnvironment [] .integer 12 0 typedRowsInput typedRowsOutput 2
    typedRowsRoot typedRowsTypedStep typedRowsAutoOutputExpr
    (by simpa only [typedRowsDecoded] using typedRowsAutoOutputRead)
    typedRowsTypedOutputMatchesReader none
    (.noFreshBinder typedRowsIdentityEmbedding)

theorem typedRowsTypedCStep_expands :
    Expands typedRowsRules typedRowsTypedCStep.input typedRowsTypedCStep.output := by
  exact c_typed_trace_simulates_expands
    (.more typedRowsTypedCStep (.done typedRowsTypedCStep.output))

noncomputable def typedRowsWithReadDispatch :=
  CTypedStep.tryAutoMatchTemplateOfRootWithRead typedRowsRules []
    typedRowsOutputEnvironment [] .integer 12 0 typedRowsInput typedRowsOutput 2
    typedRowsRoot typedRowsTypedStep typedRowsAutoOutputExpr
    (by simpa only [typedRowsDecoded] using typedRowsAutoOutputRead)
    typedRowsTypedOutputMatchesReader rfl

theorem typedRowsWithReadDispatch_succeeds :
    typedRowsWithReadDispatch.isSome = true := by
  have hScrutExists := Option.isSome_iff_exists.mp typedRowsScrutineeProfileAccepted
  have hCasesExists := Option.isSome_iff_exists.mp typedRowsCaseProfilesAccepted
  rcases hScrutExists with ⟨scrutineeProfile, hScrutineeProfile⟩
  rcases hCasesExists with ⟨caseProfiles, hCaseProfiles⟩
  simp only [typedRowsScrutineeItems, typedRowsCaseRows,
    typedRowsTreeAtom, typedRowsAtom] at hScrutineeProfile hCaseProfiles
  dsimp [typedRowsWithReadDispatch, CTypedStep.tryAutoMatchTemplateOfRootWithRead,
    typedRowsRoot, typedRowsTemplate, typedRowsScrutineeItems,
    typedRowsTreeAtom, typedRowsAtom]
  rw [hScrutineeProfile, hCaseProfiles]
  simp [typedRowsMatchNotMacro, typedRowsMatchNotHole, matchRule, holeEntries,
    Nat.casesAuxOn]
  rfl

theorem typedRowsWithReadDispatch_expands :
    ∃ dispatch, typedRowsWithReadDispatch = some dispatch ∧
      Expands typedRowsRules dispatch.2.2.typedStep.input
        dispatch.2.2.typedStep.output := by
  rcases Option.isSome_iff_exists.mp typedRowsWithReadDispatch_succeeds with
    ⟨dispatch, accepted⟩
  exact ⟨dispatch, accepted, dispatch.2.2.singleStepExpands⟩

noncomputable def typedRowsAutoDispatch :=
  CTypedStep.tryAutoMatchTemplateOfRoot typedRowsRules []
    typedRowsOutputEnvironment [] .integer 12 0 typedRowsInput typedRowsOutput 2
    typedRowsRoot typedRowsTypedStep rfl

theorem typedRowsAutoDispatch_succeeds : typedRowsAutoDispatch.isSome = true := by
  have outputRead : readTypedOutput typedRowsOutputEnvironment typedRowsOutput =
      some ⟨.integer, typedRowsAutoOutputExpr⟩ := by
    simpa only [typedRowsDecoded] using typedRowsAutoOutputRead
  have successEq := CTypedStep.tryAutoMatchTemplateOfRootFromReadResult_isSome_iff_withRead
    typedRowsRules [] typedRowsOutputEnvironment [] .integer 12 0 typedRowsInput
    typedRowsOutput 2 typedRowsRoot (readTypedOutput typedRowsOutputEnvironment typedRowsOutput)
    rfl typedRowsTypedStep rfl typedRowsAutoOutputExpr outputRead
    typedRowsTypedOutputMatchesReader
  have dispatchEq : typedRowsAutoDispatch.isSome = typedRowsWithReadDispatch.isSome := by
    simpa only [typedRowsAutoDispatch, CTypedStep.tryAutoMatchTemplateOfRoot,
      typedRowsWithReadDispatch] using successEq
  rw [dispatchEq]
  exact typedRowsWithReadDispatch_succeeds

theorem typedRowsAutoDispatch_expands :
    ∃ dispatch, typedRowsAutoDispatch = some dispatch ∧
      Expands typedRowsRules dispatch.2.2.typedStep.input
        dispatch.2.2.typedStep.output := by
  rcases Option.isSome_iff_exists.mp typedRowsAutoDispatch_succeeds with
    ⟨dispatch, accepted⟩
  exact ⟨dispatch, accepted, dispatch.2.2.singleStepExpands⟩

end NLisp.MacroContractPreservation
