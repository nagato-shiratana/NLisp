import NLisp.ProofSharing.ReferenceTree

/-! # Composition of profiled copier extraction with checked match metadata -/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion

/-- Whole-case copier extraction and the checked type schedule report the
same ordered binder names. This supplies the `caseNamesMatch` premise for the
typed descriptor bridge from the actual copied case, rather than asking a
caller to establish that the profile and syntax name decoders agree. -/
theorem copyCasesWithMacros_profile_extract_case_names_match
    {macros : List String} {holes : Holes} {cases : List Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (fuelBase origin fresh final : Nat) (renames : Renames)
    (outputs : List Tree) (caseIndex offsetBase patternLength : Nat)
    (accepted : copyCasesWithMacros macros (fuelBase + cases.length) origin holes
      renames fresh cases = some (outputs, final))
    (offsetBaseEvidence : (matchCaseBinderOffsetBases sources).get? caseIndex =
      some offsetBase)
    (caseCountEvidence : (matchCaseBinderCounts sources).get? caseIndex =
      some patternLength)
    (patternNonempty : 0 < patternLength)
    (caseNames : List String)
    (caseNamesExtracted : extractTypedMatchCaseBinderNamesFromSources
      sources caseIndex = some caseNames) :
    ∃ (constructor : Tree) (parameters : List Tree) (body : Tree)
        (copiedParameters : List Tree) (copiedBody : Tree)
        (patternAtoms copiedAtoms : List Atom),
      cases.get? caseIndex = some (.list [.list (constructor :: parameters), body]) ∧
      outputs.get? caseIndex =
        some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
      patternLength = parameters.length ∧
      parameters = patternAtoms.map Tree.atom ∧
      copiedParameters = copiedAtoms.map Tree.atom ∧
      caseNames = patternAtoms.map Atom.name := by
  obtain ⟨constructor, parameters, body, _patternFuel, _localRenames,
      copiedParameters, _afterPattern, copiedBody, _afterBody, patternAtoms,
      copiedAtoms, caseAt, copiedCaseAt, lengthEq, sourceShape, copiedShape,
      patternNameAccepted, _environment, _copiedLength, _counter, _patternAccepted,
      _bodyAccepted⟩ :=
    copyCasesWithMacros_profile_extract_bound_pattern_atoms sources fuelBase origin
      fresh final renames outputs caseIndex offsetBase patternLength accepted
      offsetBaseEvidence caseCountEvidence patternNonempty
  obtain ⟨profilePattern, profileBody, profileRowAt, profileNames⟩ :=
    extractTypedMatchCaseBinderNames_case_row sources caseIndex caseNames
      caseNamesExtracted
  have rowEq : Tree.list [Tree.list profilePattern, profileBody] =
      Tree.list [Tree.list (constructor :: parameters), body] :=
    Option.some.inj (profileRowAt.symm.trans caseAt)
  have listEq : [Tree.list profilePattern, profileBody] =
      [Tree.list (constructor :: parameters), body] := by
    injection rowEq
  have headEq : Tree.list profilePattern = Tree.list (constructor :: parameters) := by
    injection listEq
  have patternEq : profilePattern = constructor :: parameters := by
    injection headEq
  have tailEq : profilePattern.drop 1 = parameters := by
    rw [patternEq]
    rfl
  have profileNamesAtParameters : patternNames parameters = some caseNames := by
    rw [← tailEq]
    exact profileNames
  have namesAgree := Option.some.inj
    (profileNamesAtParameters.symm.trans patternNameAccepted)
  exact ⟨constructor, parameters, body, copiedParameters, copiedBody,
    patternAtoms, copiedAtoms, caseAt, copiedCaseAt, lengthEq, sourceShape,
    copiedShape, namesAgree⟩

/-- End-to-end selected-binder result for a supported profiled match case.
One successful whole-case copy supplies the source/copy atoms and body token;
the checked match metadata supplies the typed descriptor. Equality of the
source and output rows identifies the atom lists recovered by both proof
paths, so one shadowing-aware selection is used for both conclusions. -/
theorem copyCasesWithMacros_profile_selected_body_token_typed_descriptor
    (interface result : BindingInterface) {macros : List String}
    {holes : Holes} {cases outputs : List Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (sourceNames caseNames : List String)
    (caseIndex patternLength indexBase offsetBase : Nat)
    (metadataExtracted : extractTypedMatchMetadataFromSources scrutineeType
      scopePath checked.sources 0 = some metadata)
    (namesExtracted : extractTypedMatchBinderNamesFromSources checked.sources 0 =
      some sourceNames)
    (caseNamesExtracted : extractTypedMatchCaseBinderNamesFromSources
      checked.sources caseIndex = some caseNames)
    (caseCount : (matchCaseBinderCounts checked.sources).get? caseIndex =
      some patternLength)
    (indexBaseEvidence : (matchCaseBinderIndexBases checked.sources).get? caseIndex =
      some indexBase)
    (offsetBaseEvidence : (matchCaseBinderOffsetBases checked.sources).get? caseIndex =
      some offsetBase)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result)
    (fuelBase origin fresh final : Nat) (renames : Renames)
    (copied : copyCasesWithMacros macros (fuelBase + cases.length) origin holes
      renames fresh cases = some (outputs, final))
    (patternNonempty : 0 < patternLength)
    (name : String) (reference : Atom) (referenceName : reference.name = name) :
    ∃ (constructor : Tree) (parameters : List Tree) (body : Tree)
        (copiedParameters : List Tree) (copiedBody : Tree)
        (patternAtoms copiedAtoms : List Atom),
      cases.get? caseIndex = some (.list [.list (constructor :: parameters), body]) ∧
      outputs.get? caseIndex =
        some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
      parameters = patternAtoms.map Tree.atom ∧
      copiedParameters = copiedAtoms.map Tree.atom ∧
      (∀ (selectedAtom : Atom) (localIndex : Nat) (binder : GeneratedBinding),
        patternBinderStackLookup name patternAtoms copiedAtoms =
          some (selectedAtom, localIndex) →
        result.generated.binders.get? (indexBase + localIndex) = some binder →
        ∃ item, metadata.get? (indexBase + localIndex) = some item ∧
          binder.offset = offsetBase + localIndex ∧ binder.name = name ∧
          binder.type = item.type ∧ binder.scopePath = item.scopePath ∧
          (body = .atom reference →
            copiedBody = .atom ⟨selectedAtom.name, reference.origin,
              instantiateGeneratedToken fresh (offsetBase + localIndex)⟩)) := by
  obtain ⟨constructor₁, parameters₁, body₁, copiedParameters₁, afterPattern₁,
      copiedBody₁, afterBody₁, patternAtoms₁, copiedAtoms₁, sourceCaseAt₁,
      outputCaseAt₁, sourceShape₁, copiedShape₁, afterPatternEq₁,
      selectedToken₁⟩ := copyCasesWithMacros_profile_selected_body_atom_token
    checked.sources fuelBase origin fresh final renames outputs caseIndex offsetBase
    patternLength copied (by assumption) caseCount patternNonempty
  obtain ⟨constructor₂, parameters₂, body₂, copiedParameters₂, copiedBody₂,
      patternAtoms₂, copiedAtoms₂, sourceCaseAt₂, outputCaseAt₂, lengthEq₂,
      sourceShape₂, copiedShape₂, caseNamesMatch₂⟩ :=
    copyCasesWithMacros_profile_extract_case_names_match checked.sources fuelBase
      origin fresh final renames outputs caseIndex offsetBase patternLength copied
      (by assumption) caseCount patternNonempty caseNames caseNamesExtracted
  have sourceRowEq : Tree.list [Tree.list (constructor₁ :: parameters₁), body₁] =
      Tree.list [Tree.list (constructor₂ :: parameters₂), body₂] :=
    Option.some.inj (sourceCaseAt₁.symm.trans sourceCaseAt₂)
  have sourceListsEq : [Tree.list (constructor₁ :: parameters₁), body₁] =
      [Tree.list (constructor₂ :: parameters₂), body₂] := by
    injection sourceRowEq
  have sourcePatternsEq : Tree.list (constructor₁ :: parameters₁) =
      Tree.list (constructor₂ :: parameters₂) := by
    injection sourceListsEq
  have sourceBindersEq : constructor₁ :: parameters₁ = constructor₂ :: parameters₂ := by
    injection sourcePatternsEq
  have parametersEq : parameters₁ = parameters₂ := (List.cons.inj sourceBindersEq).2
  have outputRowEq : Tree.list [Tree.list (constructor₁ :: copiedParameters₁), copiedBody₁] =
      Tree.list [Tree.list (constructor₂ :: copiedParameters₂), copiedBody₂] :=
    Option.some.inj (outputCaseAt₁.symm.trans outputCaseAt₂)
  have outputListsEq : [Tree.list (constructor₁ :: copiedParameters₁), copiedBody₁] =
      [Tree.list (constructor₂ :: copiedParameters₂), copiedBody₂] := by
    injection outputRowEq
  have outputPatternsEq : Tree.list (constructor₁ :: copiedParameters₁) =
      Tree.list (constructor₂ :: copiedParameters₂) := by
    injection outputListsEq
  have copiedBindersEq : constructor₁ :: copiedParameters₁ =
      constructor₂ :: copiedParameters₂ := by
    injection outputPatternsEq
  have copiedParametersEq : copiedParameters₁ = copiedParameters₂ :=
    (List.cons.inj copiedBindersEq).2
  have sourceAtomMapEq : patternAtoms₁.map Tree.atom = patternAtoms₂.map Tree.atom := by
    calc
      patternAtoms₁.map Tree.atom = parameters₁ := sourceShape₁.symm
      _ = parameters₂ := parametersEq
      _ = patternAtoms₂.map Tree.atom := sourceShape₂
  have sourceAtomsEq := treeAtomList_injective sourceAtomMapEq
  have copiedAtomMapEq : copiedAtoms₁.map Tree.atom = copiedAtoms₂.map Tree.atom := by
    calc
      copiedAtoms₁.map Tree.atom = copiedParameters₁ := copiedShape₁.symm
      _ = copiedParameters₂ := copiedParametersEq
      _ = copiedAtoms₂.map Tree.atom := copiedShape₂
  have copiedAtomsEq := treeAtomList_injective copiedAtomMapEq
  have namesMatch₁ : caseNames = patternAtoms₁.map Atom.name := by
    calc
      caseNames = patternAtoms₂.map Atom.name := caseNamesMatch₂
      _ = patternAtoms₁.map Atom.name := by rw [← sourceAtomsEq]
  have patternLength₁ : patternAtoms₁.length = patternLength := by
    calc
      patternAtoms₁.length = patternAtoms₂.length := congrArg List.length sourceAtomsEq
      _ = parameters₂.length := by rw [← List.length_map, sourceShape₂]
      _ = patternLength := lengthEq₂.symm
  refine ⟨constructor₁, parameters₁, body₁, copiedParameters₁, copiedBody₁,
    patternAtoms₁, copiedAtoms₁, sourceCaseAt₁, outputCaseAt₁, sourceShape₁,
    copiedShape₁, ?_⟩
  intro selectedAtom localIndex binder selected binderAt
  have descriptor := patternBinderStackLookup_checkedMatch_typed_descriptor
    interface result checked scrutineeType scopePath patternAtoms₁ copiedAtoms₁ metadata
    sourceNames caseNames caseIndex patternLength indexBase offsetBase metadataExtracted
    namesExtracted caseNamesExtracted namesMatch₁ patternLength₁ caseCount
    indexBaseEvidence offsetBaseEvidence materialized copied name selectedAtom localIndex
    selected binder binderAt
  have token := selectedToken₁ name selectedAtom reference localIndex
    (offsetBase + localIndex) selected referenceName rfl
  rcases descriptor with ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq⟩
  refine ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq, ?_⟩
  intro bodyShape
  exact (token bodyShape).1

/-- A selected descriptor from the checked match schedule is accepted by the
typed scoped-use checker at its declared path. When `fresh` matches the
instantiation base, the checker scope uses exactly the token produced by the
case copier for this relative binder offset. -/
theorem copyCasesWithMacros_profile_selected_descriptor_typed_use
    (result : BindingInterface) (instantiation : BindingInstantiation)
    (fresh : Nat) (name : String) (origin : Option Nat)
    (patternSources patternCopies : List Atom)
    (metadata : List GeneratedBindingMetadata) (indexBase offsetBase : Nat)
    (baseMatches : instantiation.freshBase = fresh)
    (selectedDescriptor : ∀ (selectedAtom : Atom) (localIndex : Nat)
      (binder : GeneratedBinding),
      patternBinderStackLookup name patternSources patternCopies =
        some (selectedAtom, localIndex) →
      result.generated.binders.get? (indexBase + localIndex) = some binder →
      ∃ item, metadata.get? (indexBase + localIndex) = some item ∧
        binder.offset = offsetBase + localIndex ∧ binder.name = name ∧
        binder.type = item.type ∧ binder.scopePath = item.scopePath) :
    ∀ (selectedAtom : Atom) (localIndex : Nat) (binder : GeneratedBinding),
      patternBinderStackLookup name patternSources patternCopies =
        some (selectedAtom, localIndex) →
      result.generated.binders.get? (indexBase + localIndex) = some binder →
      ∃ item, metadata.get? (indexBase + localIndex) = some item ∧
        binder.offset = offsetBase + localIndex ∧ binder.name = name ∧
        binder.type = item.type ∧ binder.scopePath = item.scopePath ∧
        checkTypedBindingUseAtScopedVar result instantiation
          ⟨.generated (offsetBase + localIndex), name, item.type, origin,
            item.scopePath⟩
          ([⟨instantiateGeneratedToken fresh (offsetBase + localIndex),
              item.type⟩] : NLisp.ScopedSyntax.Scope) .zero = true := by
  intro selectedAtom localIndex binder selected binderAt
  obtain ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq⟩ :=
    selectedDescriptor selectedAtom localIndex binder selected binderAt
  have binderMember : binder ∈ result.generated.binders := by
    rcases List.get?_eq_some.mp binderAt with ⟨inBounds, binderEq⟩
    have member := List.get_mem result.generated.binders (indexBase + localIndex) inBounds
    rw [binderEq] at member
    exact member
  have visible : ScopePathPrefix binder.scopePath item.scopePath := by
    rw [scopeEq]
    exact scopePathPrefix_refl item.scopePath
  have accepted := checkTypedGeneratedBindingAtHead_complete result
    instantiation
    ⟨.generated (offsetBase + localIndex), name, item.type, origin,
      item.scopePath⟩
    (offsetBase + localIndex) [] binder binderMember offsetEq nameEq typeEq
    visible rfl
  have freshEq : fresh = instantiation.freshBase := baseMatches.symm
  refine ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq, ?_⟩
  rw [freshEq]
  exact accepted

/-- Nested-path extension of the typed descriptor result. The same selected
shadowing binder determines both the typed metadata row and the token observed
at every supplied reference path in the copied case body. -/
theorem copyCasesWithMacros_profile_selected_path_typed_descriptor
    (interface result : BindingInterface) {macros : List String}
    {holes : Holes} {cases outputs : List Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (sourceNames caseNames : List String)
    (caseIndex patternLength indexBase offsetBase : Nat)
    (metadataExtracted : extractTypedMatchMetadataFromSources scrutineeType
      scopePath checked.sources 0 = some metadata)
    (namesExtracted : extractTypedMatchBinderNamesFromSources checked.sources 0 =
      some sourceNames)
    (caseNamesExtracted : extractTypedMatchCaseBinderNamesFromSources
      checked.sources caseIndex = some caseNames)
    (caseCount : (matchCaseBinderCounts checked.sources).get? caseIndex =
      some patternLength)
    (indexBaseEvidence : (matchCaseBinderIndexBases checked.sources).get? caseIndex =
      some indexBase)
    (offsetBaseEvidence : (matchCaseBinderOffsetBases checked.sources).get? caseIndex =
      some offsetBase)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result)
    (fuelBase origin fresh final : Nat) (renames : Renames)
    (copied : copyCasesWithMacros macros (fuelBase + cases.length) origin holes
      renames fresh cases = some (outputs, final))
    (patternNonempty : 0 < patternLength)
    (name : String) :
    ∃ (constructor : Tree) (parameters : List Tree) (body : Tree)
        (copiedParameters : List Tree) (copiedBody : Tree)
        (patternAtoms copiedAtoms : List Atom),
      cases.get? caseIndex = some (.list [.list (constructor :: parameters), body]) ∧
      outputs.get? caseIndex =
        some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
      parameters = patternAtoms.map Tree.atom ∧
      copiedParameters = copiedAtoms.map Tree.atom ∧
      (∀ (selectedAtom : Atom) (localIndex : Nat) (binder : GeneratedBinding),
        patternBinderStackLookup name patternAtoms copiedAtoms =
          some (selectedAtom, localIndex) →
        result.generated.binders.get? (indexBase + localIndex) = some binder →
        ∃ item, metadata.get? (indexBase + localIndex) = some item ∧
          binder.offset = offsetBase + localIndex ∧ binder.name = name ∧
          binder.type = item.type ∧ binder.scopePath = item.scopePath ∧
          (∀ (path : List Nat) (reference : Atom),
            reference.name = name → PatternReferenceTreeSafe macros patternAtoms body →
            NLisp.CExpansion.treeAtPath body path = some (.atom reference) →
            NLisp.CExpansion.treeAtPath copiedBody path =
              some (.atom ⟨selectedAtom.name, reference.origin,
                instantiateGeneratedToken fresh (offsetBase + localIndex)⟩))) := by
  obtain ⟨constructor₁, parameters₁, body₁, copiedParameters₁, copiedBody₁,
      patternAtoms₁, copiedAtoms₁, sourceAt₁, outputAt₁, sourceShape₁,
      copiedShape₁, selectedResults₁⟩ :=
    copyCasesWithMacros_profile_selected_body_token_typed_descriptor
      interface result checked scrutineeType scopePath metadata sourceNames caseNames
      caseIndex patternLength indexBase offsetBase metadataExtracted namesExtracted
      caseNamesExtracted caseCount indexBaseEvidence offsetBaseEvidence materialized
      fuelBase origin fresh final renames copied (by assumption) name
      (⟨name, none, 0⟩) rfl
  obtain ⟨constructor₂, parameters₂, body₂, copiedParameters₂, afterPattern₂,
      copiedBody₂, afterBody₂, patternAtoms₂, copiedAtoms₂, sourceAt₂,
      outputAt₂, sourceShape₂, copiedShape₂, afterPatternEq₂, selectedPaths₂⟩ :=
    copyCasesWithMacros_profile_selected_body_path_token checked.sources fuelBase
      origin fresh final renames outputs caseIndex offsetBase patternLength copied
      (by assumption) caseCount patternNonempty
  have sourceRowEq : Tree.list [Tree.list (constructor₁ :: parameters₁), body₁] =
      Tree.list [Tree.list (constructor₂ :: parameters₂), body₂] :=
    Option.some.inj (sourceAt₁.symm.trans sourceAt₂)
  have sourceListsEq : [Tree.list (constructor₁ :: parameters₁), body₁] =
      [Tree.list (constructor₂ :: parameters₂), body₂] := by
    injection sourceRowEq
  have sourcePatternsEq : Tree.list (constructor₁ :: parameters₁) =
      Tree.list (constructor₂ :: parameters₂) := by
    injection sourceListsEq
  have sourceBindersEq : constructor₁ :: parameters₁ = constructor₂ :: parameters₂ := by
    injection sourcePatternsEq
  have parametersEq : parameters₁ = parameters₂ := (List.cons.inj sourceBindersEq).2
  have sourceBodyEq : body₂ = body₁ := by
    exact ((List.cons.inj ((List.cons.inj sourceListsEq).2)).1).symm
  have outputRowEq : Tree.list [Tree.list (constructor₁ :: copiedParameters₁), copiedBody₁] =
      Tree.list [Tree.list (constructor₂ :: copiedParameters₂), copiedBody₂] :=
    Option.some.inj (outputAt₁.symm.trans outputAt₂)
  have outputListsEq : [Tree.list (constructor₁ :: copiedParameters₁), copiedBody₁] =
      [Tree.list (constructor₂ :: copiedParameters₂), copiedBody₂] := by
    injection outputRowEq
  have outputPatternsEq : Tree.list (constructor₁ :: copiedParameters₁) =
      Tree.list (constructor₂ :: copiedParameters₂) := by
    injection outputListsEq
  have copiedBindersEq : constructor₁ :: copiedParameters₁ =
      constructor₂ :: copiedParameters₂ := by injection outputPatternsEq
  have copiedParametersEq : copiedParameters₁ = copiedParameters₂ :=
    (List.cons.inj copiedBindersEq).2
  have copiedBodyEq : copiedBody₂ = copiedBody₁ := by
    exact ((List.cons.inj ((List.cons.inj outputListsEq).2)).1).symm
  have sourceAtomsEq : patternAtoms₁ = patternAtoms₂ := by
    apply treeAtomList_injective
    calc
      patternAtoms₁.map Tree.atom = parameters₁ := sourceShape₁.symm
      _ = parameters₂ := parametersEq
      _ = patternAtoms₂.map Tree.atom := sourceShape₂
  have copiedAtomsEq : copiedAtoms₁ = copiedAtoms₂ := by
    apply treeAtomList_injective
    calc
      copiedAtoms₁.map Tree.atom = copiedParameters₁ := copiedShape₁.symm
      _ = copiedParameters₂ := copiedParametersEq
      _ = copiedAtoms₂.map Tree.atom := copiedShape₂
  refine ⟨constructor₁, parameters₁, body₁, copiedParameters₁, copiedBody₁,
    patternAtoms₁, copiedAtoms₁, sourceAt₁, outputAt₁, sourceShape₁,
    copiedShape₁, ?_⟩
  intro selectedAtom localIndex binder selected binderAt
  have selected₂ : patternBinderStackLookup name patternAtoms₂ copiedAtoms₂ =
      some (selectedAtom, localIndex) := by simpa [sourceAtomsEq, copiedAtomsEq] using selected
  have descriptor := selectedResults₁ selectedAtom localIndex binder selected binderAt
  rcases descriptor with ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq, _rootToken⟩
  refine ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq, ?_⟩
  intro path reference referenceName bodySafe atPath
  have bodySafe₂ : PatternReferenceTreeSafe macros patternAtoms₂ body₂ := by
    simpa [sourceAtomsEq, sourceBodyEq] using bodySafe
  have atPath₂ : NLisp.CExpansion.treeAtPath body₂ path = some (.atom reference) := by
    simpa [sourceBodyEq] using atPath
  have pathResult := selectedPaths₂ name selectedAtom reference localIndex
    (offsetBase + localIndex) path selected₂ referenceName rfl bodySafe₂ atPath₂
  rcases pathResult with ⟨copiedAtPath, copiedPath, _counter⟩
  simpa [copiedBodyEq] using copiedPath

/-- One accepted checker step whose matched template selects the supported
multi-case `match` branch inherits the joint token/descriptor theorem. The
copier's counter profile is obtained from the same checked typed case schedule;
the explicit fuel equation records the fuel available to the case scanner. -/
theorem checkStep_success_match_selected_token_typed_descriptor
    (interface result : BindingInterface) (rules : List (Nat × Tree))
    (origin fuel fresh final : Nat) (rule input output : Tree) (holes : Holes)
    (head : Atom) (scrutineeItems : List Tree) (firstCase secondCase : Tree)
    (tail : List Tree) (copiedScrutinee : Tree)
    (checked : CheckedMatchCaseSchedule (macroNames rules) holes
      (firstCase :: secondCase :: tail))
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (sourceNames caseNames : List String)
    (caseIndex patternLength indexBase offsetBase : Nat)
    (metadataExtracted : extractTypedMatchMetadataFromSources scrutineeType
      scopePath checked.sources 0 = some metadata)
    (namesExtracted : extractTypedMatchBinderNamesFromSources checked.sources 0 =
      some sourceNames)
    (caseNamesExtracted : extractTypedMatchCaseBinderNamesFromSources
      checked.sources caseIndex = some caseNames)
    (caseCount : (matchCaseBinderCounts checked.sources).get? caseIndex =
      some patternLength)
    (indexBaseEvidence : (matchCaseBinderIndexBases checked.sources).get? caseIndex =
      some indexBase)
    (offsetBaseEvidence : (matchCaseBinderOffsetBases checked.sources).get? caseIndex =
      some offsetBase)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result)
    (matched : matchRule rule input = some (holes,
      .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail)))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (headIsMatch : head.name = "match")
    (headNotMacro : (macroNames rules).contains "match" = false)
    (headNotHole : (lookup "match" holes).isNone = true)
    (scrutineeCopied : copyWithMacros (macroNames rules) (fuel - 1) origin holes [] fresh
      (.list scrutineeItems) = some (copiedScrutinee, fresh))
    (fuelPositive : 0 < fuel) (fuelBase : Nat)
    (scannerFuel : fuelBase + (firstCase :: secondCase :: tail).length = fuel - 1)
    (patternNonempty : 0 < patternLength)
    (name : String) (reference : Atom) (referenceName : reference.name = name) :
    (origin, rule) ∈ rules ∧
      Expands rules input output ∧
      ∃ (copiedCases : List Tree) (constructor : Tree) (parameters : List Tree)
          (body : Tree) (copiedParameters : List Tree) (copiedBody : Tree)
          (patternAtoms copiedAtoms : List Atom),
        output = .list (.atom head :: copiedScrutinee :: copiedCases) ∧
        (firstCase :: secondCase :: tail).get? caseIndex =
          some (.list [.list (constructor :: parameters), body]) ∧
        copiedCases.get? caseIndex =
          some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
        parameters = patternAtoms.map Tree.atom ∧
        copiedParameters = copiedAtoms.map Tree.atom ∧
        (∀ (selectedAtom : Atom) (localIndex : Nat) (binder : GeneratedBinding),
          patternBinderStackLookup name patternAtoms copiedAtoms =
            some (selectedAtom, localIndex) →
          result.generated.binders.get? (indexBase + localIndex) = some binder →
          ∃ item, metadata.get? (indexBase + localIndex) = some item ∧
            binder.offset = offsetBase + localIndex ∧ binder.name = name ∧
            binder.type = item.type ∧ binder.scopePath = item.scopePath ∧
            (body = .atom reference →
              copiedBody = .atom ⟨selectedAtom.name, reference.origin,
                instantiateGeneratedToken fresh (offsetBase + localIndex)⟩)) := by
  obtain ⟨member, copiedCases, casesCopied, outputShape, _finalCounter⟩ :=
    checkStep_success_match_cases_profiled_counter rules origin fuel fresh final rule input
      output holes head scrutineeItems firstCase secondCase tail copiedScrutinee
      checked.totalAdvance matched accepted headIsMatch headNotMacro headNotHole
      scrutineeCopied checked.sources.counterAdvancingAt fuelPositive
  have expands : Expands rules input output := by
    obtain ⟨stepHoles, template, stepMember, stepMatched, stepCopied⟩ :=
      ExpansionCertificate.checkStep_sound accepted
    exact .macroStep origin fuel fresh final rule input template output stepHoles
      stepMember stepMatched stepCopied
  have casesCopiedAtScannerFuel :
      copyCasesWithMacros (macroNames rules) (fuelBase +
        (firstCase :: secondCase :: tail).length) origin holes [] fresh
        (firstCase :: secondCase :: tail) = some (copiedCases, fresh + checked.totalAdvance) := by
    rw [scannerFuel]
    exact casesCopied
  obtain ⟨constructor, parameters, body, copiedParameters, copiedBody,
      patternAtoms, copiedAtoms, sourceCaseAt, outputCaseAt, sourceShape,
      copiedShape, selectedResults⟩ :=
    copyCasesWithMacros_profile_selected_body_token_typed_descriptor
      interface result checked scrutineeType scopePath metadata sourceNames caseNames
      caseIndex patternLength indexBase offsetBase metadataExtracted namesExtracted
      caseNamesExtracted caseCount indexBaseEvidence offsetBaseEvidence materialized
      fuelBase origin fresh (fresh + checked.totalAdvance) [] casesCopiedAtScannerFuel
      patternNonempty name reference referenceName
  exact ⟨member, expands, copiedCases, constructor, parameters, body, copiedParameters,
    copiedBody, patternAtoms, copiedAtoms, outputShape, sourceCaseAt, outputCaseAt,
    sourceShape, copiedShape, selectedResults⟩

/-- Accepted-checker form of the nested-path typed descriptor theorem. A
selected match binder's typed descriptor and copied token are returned from
the same checked step and the same shadowing-aware lookup. -/
theorem checkStep_success_match_selected_path_typed_descriptor
    (interface result : BindingInterface) (rules : List (Nat × Tree))
    (origin fuel fresh final : Nat) (rule input output : Tree) (holes : Holes)
    (head : Atom) (scrutineeItems : List Tree) (firstCase secondCase : Tree)
    (tail : List Tree) (copiedScrutinee : Tree)
    (checked : CheckedMatchCaseSchedule (macroNames rules) holes
      (firstCase :: secondCase :: tail))
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (sourceNames caseNames : List String)
    (caseIndex patternLength indexBase offsetBase : Nat)
    (metadataExtracted : extractTypedMatchMetadataFromSources scrutineeType
      scopePath checked.sources 0 = some metadata)
    (namesExtracted : extractTypedMatchBinderNamesFromSources checked.sources 0 =
      some sourceNames)
    (caseNamesExtracted : extractTypedMatchCaseBinderNamesFromSources
      checked.sources caseIndex = some caseNames)
    (caseCount : (matchCaseBinderCounts checked.sources).get? caseIndex =
      some patternLength)
    (indexBaseEvidence : (matchCaseBinderIndexBases checked.sources).get? caseIndex =
      some indexBase)
    (offsetBaseEvidence : (matchCaseBinderOffsetBases checked.sources).get? caseIndex =
      some offsetBase)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result)
    (matched : matchRule rule input = some (holes,
      .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail)))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (headIsMatch : head.name = "match")
    (headNotMacro : (macroNames rules).contains "match" = false)
    (headNotHole : (lookup "match" holes).isNone = true)
    (scrutineeCopied : copyWithMacros (macroNames rules) (fuel - 1) origin holes [] fresh
      (.list scrutineeItems) = some (copiedScrutinee, fresh))
    (fuelPositive : 0 < fuel) (fuelBase : Nat)
    (scannerFuel : fuelBase + (firstCase :: secondCase :: tail).length = fuel - 1)
    (patternNonempty : 0 < patternLength)
    (name : String) :
    (origin, rule) ∈ rules ∧ Expands rules input output ∧
      ∃ (copiedCases : List Tree) (constructor : Tree) (parameters : List Tree)
          (body : Tree) (copiedParameters : List Tree) (copiedBody : Tree)
          (patternAtoms copiedAtoms : List Atom),
        output = .list (.atom head :: copiedScrutinee :: copiedCases) ∧
        (firstCase :: secondCase :: tail).get? caseIndex =
          some (.list [.list (constructor :: parameters), body]) ∧
        copiedCases.get? caseIndex =
          some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
        parameters = patternAtoms.map Tree.atom ∧
        copiedParameters = copiedAtoms.map Tree.atom ∧
        (∀ (selectedAtom : Atom) (localIndex : Nat) (binder : GeneratedBinding),
          patternBinderStackLookup name patternAtoms copiedAtoms =
            some (selectedAtom, localIndex) →
          result.generated.binders.get? (indexBase + localIndex) = some binder →
          ∃ item, metadata.get? (indexBase + localIndex) = some item ∧
            binder.offset = offsetBase + localIndex ∧ binder.name = name ∧
            binder.type = item.type ∧ binder.scopePath = item.scopePath ∧
            (∀ (path : List Nat) (reference : Atom),
              reference.name = name → PatternReferenceTreeSafe (macroNames rules)
                patternAtoms body →
              NLisp.CExpansion.treeAtPath body path = some (.atom reference) →
              NLisp.CExpansion.treeAtPath copiedBody path =
                some (.atom ⟨selectedAtom.name, reference.origin,
                  instantiateGeneratedToken fresh (offsetBase + localIndex)⟩))) := by
  obtain ⟨member, copiedCases, casesCopied, outputShape, _finalCounter⟩ :=
    checkStep_success_match_cases_profiled_counter rules origin fuel fresh final rule input
      output holes head scrutineeItems firstCase secondCase tail copiedScrutinee
      checked.totalAdvance matched accepted headIsMatch headNotMacro headNotHole
      scrutineeCopied checked.sources.counterAdvancingAt fuelPositive
  have expands : Expands rules input output := by
    obtain ⟨stepHoles, template, stepMember, stepMatched, stepCopied⟩ :=
      ExpansionCertificate.checkStep_sound accepted
    exact .macroStep origin fuel fresh final rule input template output stepHoles
      stepMember stepMatched stepCopied
  have casesCopiedAtScannerFuel :
      copyCasesWithMacros (macroNames rules) (fuelBase +
        (firstCase :: secondCase :: tail).length) origin holes [] fresh
        (firstCase :: secondCase :: tail) = some (copiedCases, fresh + checked.totalAdvance) := by
    rw [scannerFuel]
    exact casesCopied
  obtain ⟨constructor, parameters, body, copiedParameters, copiedBody,
      patternAtoms, copiedAtoms, sourceCaseAt, outputCaseAt, sourceShape,
      copiedShape, selectedResults⟩ :=
    copyCasesWithMacros_profile_selected_path_typed_descriptor
      interface result checked scrutineeType scopePath metadata sourceNames caseNames
      caseIndex patternLength indexBase offsetBase metadataExtracted namesExtracted
      caseNamesExtracted caseCount indexBaseEvidence offsetBaseEvidence materialized
      fuelBase origin fresh (fresh + checked.totalAdvance) [] casesCopiedAtScannerFuel
      patternNonempty name
  exact ⟨member, expands, copiedCases, constructor, parameters, body,
    copiedParameters, copiedBody, patternAtoms, copiedAtoms, outputShape,
    sourceCaseAt, outputCaseAt, sourceShape, copiedShape, selectedResults⟩

end NLisp.ProofSharing
