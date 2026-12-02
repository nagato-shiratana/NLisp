import NLisp.MacroContractPreservation
import NLisp.MacroStepSimulation


open NLisp.MacroContractPreservation
open NLisp.CExpansion
open NLisp.CMacroCopy

private def contract : NLisp.MacroContractPreservation.MacroContract
    [.integer] .integer :=
  ⟨.app (.app (.builtin .add) (.var .zero)) (.var .zero)⟩

private def replacement : NLisp.TypedExpansion.Expr [] .integer := .int 7

private def step : TypedMacroStep [] [.integer] .integer :=
  ⟨contract, NLisp.TypedExpansion.singleHoleSub replacement⟩

example : NLisp.TypedExpansion.HasType [] step.output.erase .integer := by
  exact step.output_hasType

example : FiniteExpansion [] .integer :=
  [⟨[.integer], step⟩]

private def source : NLisp.ScopedSyntax.Scope :=
  [⟨11, .integer⟩]

private def target : NLisp.ScopedSyntax.Scope :=
  [⟨29, .integer⟩, ⟨11, .integer⟩]

private def sourceValid : NLisp.ScopedSyntax.Valid source := by decide
private def targetValid : NLisp.ScopedSyntax.Valid target := by decide

private def embedding : NLisp.ScopedSyntax.Embedding source target :=
  { source_valid := sourceValid
    target_valid := targetValid
    rename := fun v => .succ v
    preserves := by intro t v; cases v <;> rfl }

example (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types source) .integer) :
    NLisp.ScopedSyntax.bindingId target (embedding.rename v) =
      NLisp.ScopedSyntax.bindingId source v := by
  exact embedding.preserves v

#print axioms TypedMacroStep.output_hasType
#print axioms HygienicExpansionStep.binding_reference_preserved
#print axioms c_step_simulates_typed_step
#print axioms c_step_duplicated_hole_corresponds
#print axioms c_step_preserves_fresh_binding_reference
#print axioms NLisp.MacroContractPreservation.FreshBinderBoundary.identity_is_fresh
#print axioms c_typed_trace_simulates_expands
#print axioms NLisp.MacroStepSimulation.one_step_safety

private def lambdaTemplate : NLisp.CMacroCopy.Tree :=
  .list [ .atom ⟨"lambda", none, 0⟩,
    .list [ .list [.atom ⟨"y", none, 1⟩, .atom ⟨"Integer", none, 2⟩] ],
    .atom ⟨"Integer", none, 3⟩,
    .list [.atom ⟨"+", none, 4⟩,
      .atom ⟨"x", none, 5⟩, .atom ⟨"y", none, 6⟩] ]

private def captured : NLisp.CMacroCopy.Tree := .atom ⟨"7", none, 7⟩

private def copiedLambda : NLisp.CMacroCopy.Tree × Nat :=
  ((NLisp.CMacroCopy.Tree.list [ .atom ⟨"lambda", none, 0⟩,
      .list [ .list [.atom ⟨"#%nlisp1", none, 5⟩,
        .atom ⟨"Integer", none, 2⟩] ],
      .atom ⟨"Integer", none, 3⟩,
      .list [.atom ⟨"+", some 0, 4⟩,
        captured, .atom ⟨"#%nlisp1", none, 5⟩] ]), 1)

example : NLisp.CMacroCopy.copyWithMacros [] 20 0
    [("x", captured)] [] 0 lambdaTemplate =
    some copiedLambda := by
  decide

private def duplicateTemplate : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"+", none, 0⟩,
    .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]

private def duplicatedOutput : NLisp.CMacroCopy.Tree × Nat :=
  (.list [.atom ⟨"+", some 0, 0⟩, captured, captured], 0)

private def duplicateRuleForStep (head : NLisp.CMacroCopy.Atom) :
    NLisp.CMacroCopy.Tree :=
  .list [.list [.atom head, .atom ⟨"x", none, 1⟩],
    .atom ⟨"left", none, 2⟩, .atom ⟨"right", none, 3⟩,
    .list [.atom ⟨"+", none, 0⟩,
      .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]]

private def duplicateInputForStep (head : NLisp.CMacroCopy.Atom) :
    NLisp.CMacroCopy.Tree :=
  .list [.atom head, captured]

private def duplicateOutputForStep : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"+", some 0, 0⟩, captured, captured]

noncomputable example :
    NLisp.MacroReferenceModel.RootExpansionEvidence
      [(0, duplicateRuleForStep ⟨"m", none, 0⟩)] 5 0
      (duplicateInputForStep ⟨"m", none, 0⟩) duplicateOutputForStep 0 :=
  NLisp.MacroReferenceModel.RootExpansionEvidence.ofProgressed
    _ 5 0 _ _ 0 rfl

example : ∃ origin rule holes template,
    (origin, rule) ∈ [(0, duplicateRuleForStep ⟨"m", none, 0⟩)] ∧
    matchRule rule
      (duplicateInputForStep ⟨"m", none, 0⟩) = some (holes, template) ∧
    NLisp.CMacroCopy.copyWithMacros ["m"] 5 origin holes [] 0 template =
      some (duplicateOutputForStep, 0) := by
  apply NLisp.MacroReferenceModel.tryRoot_progressed_decomposition
  rfl

example : NLisp.MacroReferenceModel.CStep
    [(0, duplicateRuleForStep ⟨"m", none, 0⟩)]
    ⟨5, 0, duplicateInputForStep ⟨"m", none, 0⟩⟩
    ⟨4, 0, duplicateOutputForStep⟩ := by
  apply NLisp.MacroReferenceModel.cStep_of_root_progressed
  rfl

example : NLisp.CMacroCopy.copyWithMacros [] 5 0
    [("x", captured)] [] 0 duplicateTemplate = some duplicatedOutput := by
  decide

example : NLisp.CMacroCopy.copyWithMacros [] 5 19 [("x", captured)] [] 23
    (SupportedTemplate.toTree (.addDup "x")) =
      some (.list [.atom ⟨"+", some 19, 0⟩, captured, captured], 23) := by
  rw [SupportedTemplate.addDup_toTree]
  exact copyWithMacros_duplicate_hole_counters 19 23 captured

example : TemplateCopyCorresponds [] 5 0 [("x", captured)] [] 0
    (.addDup "x") := by
  exact templateCopyCorresponds_addDup_singleton "x" captured rfl

example : TemplateCopiesCorresponds [] 6 0 [("x", captured)] [] 0
    [.addDup "x"] := by
  apply templateCopiesCorresponds_of_certificate
  constructor
  · exact templateCopyCorresponds_addDup_singleton "x" captured rfl
  · intro middle
    trivial

example : TemplateListCertificate [] 3 0 [("x", captured)] [] 0
    [.literal ⟨"+", none, 0⟩, .hole "x"] := by
  simpa using (templateListCertificate_of_leafEvidence [] 0 [("x", captured)] 0
    [.literal ⟨"+", none, 0⟩, .hole "x"] (by
      intro item member
      simp only [List.mem_cons] at member
      simp at member
      rcases member with first | second
      · subst item
        exact Or.inl ⟨⟨"+", none, 0⟩, rfl, by decide, by decide⟩
      · subst item
        exact Or.inr ⟨"x", rfl, captured, by simp [NLisp.CMacroCopy.lookup]⟩))

example : supportedCopies [("x", captured)] 0
    [.literal ⟨"+", none, 0⟩, .hole "x"] =
    some [.atom ⟨"+", some 0, 0⟩, captured] := by
  exact matchRule_to_leafSupportedCopies
    (.list [.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 1⟩],
      .atom ⟨"left", none, 2⟩, .atom ⟨"right", none, 3⟩,
      .list [.atom ⟨"+", none, 0⟩, .atom ⟨"x", none, 1⟩]])
    (.list [.atom ⟨"m", none, 0⟩, captured])
    [("x", captured)]
    (.list [.atom ⟨"+", none, 0⟩, .atom ⟨"x", none, 1⟩])
    (by simp [matchRule, holeEntries]) [] 0 0
    [.literal ⟨"+", none, 0⟩, .hole "x"]
    (by simp [SupportedTemplate.shapeCorresponds, SupportedTemplate.shapeCorrespondsTrees,
      SupportedTemplate.toTrees, SupportedTemplate.toTree])
    (by
      intro item member
      simp only [List.mem_cons] at member
      simp at member
      rcases member with first | second
      · subst item
        exact Or.inl ⟨⟨"+", none, 0⟩, rfl, by decide, by decide⟩
      · subst item
        exact Or.inr ⟨"x", rfl, captured, by simp [NLisp.CMacroCopy.lookup]⟩)
    [.atom ⟨"+", some 0, 0⟩, captured] 0 (by decide)

example : ∀ (copied : NLisp.CMacroCopy.Tree) (final : Nat),
    NLisp.CMacroCopy.copyWithMacros [] 8 13 [] [] 29
      (.atom ⟨"constant", none, 41⟩) = some (copied, final) →
    copied = .atom ⟨"constant", some 13, 41⟩ ∧ final = 29 := by
  intro copied final accepted
  exact copyWithMacros_literal_corresponds [] 7 13 [] 29
    ⟨"constant", none, 41⟩ (by decide) copied final accepted

example : ∃ parameterCopies localNames middle bodyCopy,
    Operations.copyParameters (operations [] 2) [] [] 0
      [.list [.atom ⟨"x", none, 1⟩, .atom ⟨"Int", none, 2⟩]] =
        some (parameterCopies, localNames, middle) ∧
    copyWithMacros [] 2 7 [] localNames middle (.atom ⟨"x", none, 4⟩) =
        some (bodyCopy, 1) ∧
    Tree.list [.atom ⟨"lambda", none, 0⟩,
          .list [.list [.atom ⟨"#%nlisp1", none, 5⟩,
            .atom ⟨"Int", none, 2⟩]],
          .atom ⟨"Int", none, 3⟩, .atom ⟨"#%nlisp1", none, 5⟩] =
        Tree.list [.atom ⟨"lambda", none, 0⟩,
          .list parameterCopies, .atom ⟨"Int", none, 3⟩, bodyCopy] := by
  exact NLisp.MacroTermination.copyWithMacros_lambda_parts [] 2 7 0 1 [] []
    ⟨"lambda", none, 0⟩
    [.list [.atom ⟨"x", none, 1⟩, .atom ⟨"Int", none, 2⟩]]
    (.atom ⟨"Int", none, 3⟩) (.atom ⟨"x", none, 4⟩)
    (.list [.atom ⟨"lambda", none, 0⟩,
      .list [.list [.atom ⟨"#%nlisp1", none, 5⟩,
        .atom ⟨"Int", none, 2⟩]],
      .atom ⟨"Int", none, 3⟩, .atom ⟨"#%nlisp1", none, 5⟩])
    ["x"] rfl (by decide) (by simp [lookup]) rfl (by decide) (by decide)

private def wideLambdaTemplate : NLisp.CMacroCopy.Tree :=
  .list [
    .list [.atom ⟨"lambda", none, 0⟩, .list [
      .list [.atom ⟨"x0", none, 1⟩, .atom ⟨"Integer", none, 2⟩],
      .list [.atom ⟨"x1", none, 3⟩, .atom ⟨"Integer", none, 4⟩],
      .list [.atom ⟨"x2", none, 5⟩, .atom ⟨"Integer", none, 6⟩],
      .list [.atom ⟨"x3", none, 7⟩, .atom ⟨"Integer", none, 8⟩],
      .list [.atom ⟨"x4", none, 9⟩, .atom ⟨"Integer", none, 10⟩],
      .list [.atom ⟨"x5", none, 11⟩, .atom ⟨"Integer", none, 12⟩],
      .list [.atom ⟨"x6", none, 13⟩, .atom ⟨"Integer", none, 14⟩],
      .list [.atom ⟨"x7", none, 15⟩, .atom ⟨"Integer", none, 16⟩],
      .list [.atom ⟨"x8", none, 17⟩, .atom ⟨"Integer", none, 18⟩],
      .list [.atom ⟨"x9", none, 19⟩, .atom ⟨"Integer", none, 20⟩],
      .list [.atom ⟨"x10", none, 21⟩, .atom ⟨"Integer", none, 22⟩],
      .list [.atom ⟨"x11", none, 23⟩, .atom ⟨"Integer", none, 24⟩]],
      .atom ⟨"Integer", none, 25⟩, .atom ⟨"42", none, 26⟩],
    .atom ⟨"0", none, 27⟩, .atom ⟨"0", none, 28⟩, .atom ⟨"0", none, 29⟩,
    .atom ⟨"0", none, 30⟩, .atom ⟨"0", none, 31⟩, .atom ⟨"0", none, 32⟩,
    .atom ⟨"0", none, 33⟩, .atom ⟨"0", none, 34⟩, .atom ⟨"0", none, 35⟩,
    .atom ⟨"0", none, 36⟩, .atom ⟨"0", none, 37⟩, .atom ⟨"0", none, 38⟩]

example :
    NLisp.CMacroCopy.copyWithMacros ["wide"] 12 0 [] [] 0 wideLambdaTemplate = none := by
  decide

example :
    (NLisp.CMacroCopy.copyWithMacros ["wide"] 100 0 [] [] 0 wideLambdaTemplate).map
      Prod.snd = some 12 := by
  decide

example :
    TemplateCopyCorresponds [] 5 0 [("x", captured)] [] 0 (.addDup "x") := by
  exact (duplicate_match_to_template_certificate
    ⟨"m", none, 0⟩ (.atom ⟨"1", none, 1⟩) (.atom ⟨"2", none, 2⟩)
    captured rfl).2

example (origin fresh : Nat) :
    TemplateCopyCorresponds [] 5 origin [("x", captured)] [] fresh (.addDup "x") := by
  exact templateCopyCorresponds_addDup_counters origin fresh captured

example : ∃ holes template,
    matchRule (duplicateRule ⟨"m", none, 0⟩ (.atom ⟨"1", none, 1⟩)
      (.atom ⟨"2", none, 2⟩)) (duplicateInput ⟨"m", none, 0⟩ captured) =
      some (holes, template) ∧
    SupportedTemplate.shapeCorresponds (.addDup "x") template := by
  exact duplicate_match_shape_certificate ⟨"m", none, 0⟩
    (.atom ⟨"1", none, 1⟩) (.atom ⟨"2", none, 2⟩) captured rfl

example : ∃ copiedHead copiedTail middle,
    NLisp.CMacroCopy.copyWithMacros [] 5 0 [("x", captured)] [] 0
        (SupportedTemplate.toTree (.addDup "x")) = some (copiedHead, middle) ∧
    NLisp.CMacroCopy.copyManyWithMacros [] 5 0 [("x", captured)] [] middle
        (SupportedTemplate.toTrees []) = some (copiedTail, 0) ∧
    copiedHead :: copiedTail =
      [NLisp.CMacroCopy.Tree.list [.atom ⟨"+", some 0, 0⟩, captured, captured]] := by
  refine ⟨.list [.atom ⟨"+", some 0, 0⟩, captured, captured], [], 0, ?_, ?_, rfl⟩
  · decide
  · decide

private def typedEnvironment : TypedHoleEnvironment [] :=
  [("v", ⟨.integer, .int 7⟩)]

private def capturedSyntax : NLisp.CMacroCopy.Tree :=
  .atom ⟨"v", none, 99⟩

example : ∃ ty expr final,
    NLisp.CMacroCopy.copyWithMacros [] 1 0 [("x", capturedSyntax)] [] 0
        (.atom ⟨"x", none, 1⟩) = some (capturedSyntax, final) ∧
    readTyped typedEnvironment capturedSyntax = some ⟨ty, expr⟩ ∧
    typedCorresponds typedEnvironment capturedSyntax expr.erase := by
  exact copyWithMacros_hole_occurrence_corresponds [] 0 0 typedEnvironment
    "x" capturedSyntax 1 ⟨.integer, .int 7, by rfl⟩

example : ∃ ty expr final,
    NLisp.CMacroCopy.copyWithMacros [] 1 0 [("x", capturedSyntax)] [] 0
        (.atom ⟨"x", none, 2⟩) = some (capturedSyntax, final) ∧
    readTyped typedEnvironment capturedSyntax = some ⟨ty, expr⟩ ∧
    typedCorresponds typedEnvironment capturedSyntax expr.erase := by
  exact copyWithMacros_hole_occurrence_corresponds [] 0 0 typedEnvironment
    "x" capturedSyntax 2 ⟨.integer, .int 7, by rfl⟩

example : ∃ ty expr final,
    NLisp.CMacroCopy.copyWithMacros [] 4 19 [("x", capturedSyntax)] [] 23
        (.atom ⟨"x", none, 77⟩) = some (capturedSyntax, final) ∧
    readTyped typedEnvironment capturedSyntax = some ⟨ty, expr⟩ ∧
    typedCorresponds typedEnvironment capturedSyntax expr.erase := by
  exact copyWithMacros_hole_occurrence_corresponds_fuel [] 3 19 23
    typedEnvironment "x" capturedSyntax 77 ⟨.integer, .int 7, by rfl⟩

example : SupportedTemplate.shapeCorresponds (.hole "x")
    (.atom ⟨"x", some 19, 77⟩) := by
  simp [SupportedTemplate.shapeCorresponds]


