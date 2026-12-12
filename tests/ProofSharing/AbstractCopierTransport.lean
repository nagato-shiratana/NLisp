import NLisp.ProofSharing.AbstractCopierTransport
import NLisp.ExpansionCertificate

open NLisp.ProofSharing
open NLisp.CMacroCopy
open NLisp.ExpansionCertificate

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin [] [] fresh (instantiateTree code body) =
      some (setTreeOrigin origin (instantiateTree code body), fresh) :=
  copyWithMacros_empty_environments_abstract_tree code macros origin fresh fuel
    body safe fuelEnough

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (bodies : List AbstractTree)
    (safe : NeutralCopyTreesSafe macros (instantiateAbstractTreeList code bodies))
    (fuelEnough : referenceListFuel (instantiateAbstractTreeList code bodies) ≤ fuel) :
    copyManyWithMacros macros fuel origin [] [] fresh
        (instantiateAbstractTreeList code bodies) =
      some (List.map (setTreeOrigin origin) (instantiateAbstractTreeList code bodies), fresh) :=
  copyManyWithMacros_empty_environments_abstract_trees code macros origin fresh fuel
    bodies safe fuelEnough

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    ∃ copied,
      copyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateTree code body) = some (copied, fresh) ∧
      CopierCopyTree macros (instantiateAbstractHoles code holes) [] origin
        (instantiateTree code body) copied :=
  copyWithMacros_abstract_external_holes_tree_structure code macros origin fresh fuel
    holes body safe fuelEnough

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateTree code body) =
      some (copyOutputWithHoles origin (instantiateAbstractHoles code holes)
        (instantiateTree code body), fresh) :=
  copyWithMacros_abstract_external_holes_tree_output code macros origin fresh fuel
    holes body safe fuelEnough

example (code : BindingCode) (origin : Nat)
    (holes : List (String × AbstractTree)) (body : AbstractTree) :
    copyOutputWithHoles origin
        (holes.map (fun (entry : String × AbstractTree) =>
          (entry.1, instantiateTree code entry.2)))
        (instantiateTree code body) =
      instantiateTree code (copyAbstractOutputWithHoles origin holes body) :=
  copyOutputWithHoles_commutes_instantiation code origin holes body

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateTree code body) =
      some (instantiateTree code (copyAbstractOutputWithHoles origin holes body), fresh) :=
  copyWithMacros_abstract_external_holes_instantiates code macros origin fresh fuel
    holes body safe fuelEnough

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin (instantiateAbstractHoles code holes)
        (instantiateAbstractRenames code renames) fresh (instantiateTree code body) =
      some (instantiateTree code
        (copyAbstractOutputWithEnvironments origin holes renames body), fresh) :=
  copyWithMacros_abstract_external_environments_instantiates code macros origin fresh
    fuel holes renames body safe fuelEnough

#print axioms copyWithMacros_abstract_external_environments_instantiates

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (bodies : List AbstractTree)
    (safe : NeutralCopyTreesSafe macros (instantiateAbstractTreeList code bodies))
    (fuelEnough : referenceListFuel (instantiateAbstractTreeList code bodies) ≤ fuel) :
    copyManyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateAbstractTreeList code bodies) =
      some (bodies.map (fun body =>
        instantiateTree code (copyAbstractOutputWithHoles origin holes body)), fresh) :=
  copyManyWithMacros_abstract_external_holes_instantiates code macros origin fresh fuel
    holes bodies safe fuelEnough

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (bodies : List AbstractTree)
    (safe : NeutralCopyTreesSafe macros (instantiateAbstractTreeList code bodies))
    (fuelEnough : referenceListFuel (instantiateAbstractTreeList code bodies) ≤ fuel) :
    ∃ copies,
      copyManyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateAbstractTreeList code bodies) = some (copies, fresh) ∧
      CopierCopyTrees macros (instantiateAbstractHoles code holes) [] origin
        (instantiateAbstractTreeList code bodies) copies :=
  copyManyWithMacros_abstract_external_holes_tree_structure code macros origin fresh fuel
    holes bodies safe fuelEnough

example (code : BindingCode) (body : AbstractTree) (fuel : Nat)
    (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    checkStep
      [(0, instantiateTree code (abstractLiteralMacroRule body))] 0 fuel 9 9
      (instantiateTree code (abstractLiteralMacroRule body))
      (instantiateTree code abstractLiteralMacroInput)
      (instantiateTree code (copyAbstractOutputWithHoles 0 [] body)) = true :=
  checkStep_literal_tree_instantiation code body fuel safe fuelEnough

example (code : BindingCode) (body argument : AbstractTree) (fuel : Nat)
    (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    checkStep
      [(0, instantiateTree code (abstractHoleMacroRule body))] 0 fuel 9 9
      (instantiateTree code (abstractHoleMacroRule body))
      (instantiateTree code (abstractHoleMacroInput argument))
      (instantiateTree code
        (copyAbstractOutputWithHoles 0 [("x", argument)] body)) = true :=
  checkStep_hole_tree_instantiation code body argument fuel safe fuelEnough

example (code : BindingCode) (parameters arguments : List AbstractTree)
    (holes : List (String × AbstractTree)) (body : AbstractTree) (fuel : Nat)
    (matchedAbstract : abstractHoleEntries parameters arguments = some holes)
    (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    checkStep
      [(0, instantiateTree code (abstractParameterizedMacroRule parameters body))]
      0 fuel 9 9
      (instantiateTree code (abstractParameterizedMacroRule parameters body))
      (instantiateTree code (abstractParameterizedMacroInput arguments))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) = true :=
  checkStep_parameters_tree_instantiation code parameters arguments holes body fuel
    matchedAbstract safe fuelEnough

private def twoParameterRows : List AbstractTree :=
  [.atom ⟨"x", none, .rigid 710⟩, .atom ⟨"y", none, .rigid 711⟩]

private def twoParameterArguments : List AbstractTree :=
  [.atom ⟨"left", none, .external 0⟩,
    .list [.atom ⟨"right", none, .external 1⟩]]

private def twoParameterBody : AbstractTree :=
  .list [.atom ⟨"x", none, .rigid 710⟩,
    .list [.atom ⟨"y", none, .rigid 711⟩, .atom ⟨"literal", none, .rigid 712⟩]]

private def twoParameterHoles : List (String × AbstractTree) :=
  [("x", .atom ⟨"left", none, .external 0⟩),
    ("y", .list [.atom ⟨"right", none, .external 1⟩])]

private def identityMacroParameter : List AbstractTree :=
  [.atom ⟨"x", none, .rigid 720⟩]

private def identityMacroBody : AbstractTree :=
  .atom ⟨"x", none, .rigid 720⟩

private def identityMacroLiteral : AbstractTree :=
  .atom ⟨"value", none, .external 2⟩

private def identityMacroInnerCall : AbstractTree :=
  abstractParameterizedMacroInput [identityMacroLiteral]

private def identityMacroFirstArguments : List AbstractTree :=
  [identityMacroInnerCall]

private def identityMacroSecondArguments : List AbstractTree :=
  [identityMacroLiteral]

private def identityMacroFirstHoles : List (String × AbstractTree) :=
  [("x", identityMacroInnerCall)]

private def identityMacroSecondHoles : List (String × AbstractTree) :=
  [("x", identityMacroLiteral)]

example (code : BindingCode) :
    checkStep
      [(0, instantiateTree code
        (abstractParameterizedMacroRule twoParameterRows twoParameterBody))]
      0 20 9 9
      (instantiateTree code
        (abstractParameterizedMacroRule twoParameterRows twoParameterBody))
      (instantiateTree code (abstractParameterizedMacroInput twoParameterArguments))
      (instantiateTree code
        (copyAbstractOutputWithHoles 0 twoParameterHoles twoParameterBody)) = true := by
  have safe : NeutralCopyTreeSafe ["m"] (instantiateTree code twoParameterBody) := by
    simp [NeutralCopyTreeSafe, instantiateTree, instantiateAtom,
      counterNeutralListHead, macroNames, twoParameterBody]
    decide
  have fuelBound : referenceTreeFuel (instantiateTree code twoParameterBody) ≤ 20 := by
    simp [referenceTreeFuel, treeNodeCount, instantiateTree, instantiateAtom,
      twoParameterBody]
  apply checkStep_parameters_tree_instantiation code twoParameterRows
    twoParameterArguments twoParameterHoles twoParameterBody 20
  · rfl
  · exact safe
  · exact fuelBound

def unrelatedParameterizedRule : Tree :=
  .list [.list [.atom ⟨"other", none, 801⟩], .atom ⟨"other", none, 801⟩,
    .atom ⟨"other", none, 801⟩, .atom ⟨"replacement", none, 802⟩]

def secondUnrelatedParameterizedRule : Tree :=
  .list [.list [.atom ⟨"elsewhere", none, 811⟩], .atom ⟨"elsewhere", none, 811⟩,
    .atom ⟨"elsewhere", none, 811⟩, .atom ⟨"replacement", none, 812⟩]

example (code : BindingCode) :
    NLisp.CExpansion.Expands
      [(7, unrelatedParameterizedRule),
        (0, instantiateTree code
          (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 803⟩)))]
      (instantiateTree code (abstractParameterizedMacroInput []))
      (instantiateTree code
        (copyAbstractOutputWithHoles 0 [] (.atom ⟨"value", none, .rigid 803⟩))) := by
  have safe : NeutralCopyTreeSafe ["other", "m"]
      (instantiateTree code (.atom ⟨"value", none, .rigid 803⟩)) := by
    simp [NeutralCopyTreeSafe, instantiateTree, instantiateAtom]
  have fuelEnough : referenceTreeFuel
      (instantiateTree code (.atom ⟨"value", none, .rigid 803⟩)) ≤ 20 := by
    simp [referenceTreeFuel, treeNodeCount, instantiateTree, instantiateAtom]
  let rules := [(7, unrelatedParameterizedRule),
    (0, instantiateTree code
      (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 803⟩)))]
  have selectedInRules : (0, instantiateTree code
      (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 803⟩))) ∈ rules := by
    simp [rules]
  have safeInRules : NeutralCopyTreeSafe (macroNames rules)
      (instantiateTree code (.atom ⟨"value", none, .rigid 803⟩)) := by
    simpa [rules, macroNames, unrelatedParameterizedRule,
      abstractParameterizedMacroRule, abstractLiteralMacroHead,
      instantiateTree, instantiateAtom] using safe
  have chain : ParameterizedExpansionChainInEnvironment code rules []
      (.atom ⟨"value", none, .rigid 803⟩)
      (abstractParameterizedMacroInput [])
      (copyAbstractOutputWithHoles 0 [] (.atom ⟨"value", none, .rigid 803⟩)) :=
    .one [] [] 20 selectedInRules rfl safeInRules fuelEnough
  simpa [rules] using expands_parameters_finite_chain_in_environment code rules
    [] (.atom ⟨"value", none, .rigid 803⟩)
    (abstractParameterizedMacroInput [])
    (copyAbstractOutputWithHoles 0 [] (.atom ⟨"value", none, .rigid 803⟩)) chain

example (first second : BindingCode) :
    (NLisp.CExpansion.Expands
        [(7, unrelatedParameterizedRule),
          (0, instantiateTree first
            (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 823⟩)))]
        (instantiateTree first (abstractParameterizedMacroInput []))
        (instantiateTree first
          (copyAbstractOutputWithHoles 0 [] (.atom ⟨"value", none, .rigid 823⟩)))) ∧
      (NLisp.CExpansion.Expands
        [(8, secondUnrelatedParameterizedRule),
          (0, instantiateTree second
            (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 823⟩)))]
        (instantiateTree second (abstractParameterizedMacroInput []))
        (instantiateTree second
          (copyAbstractOutputWithHoles 0 [] (.atom ⟨"value", none, .rigid 823⟩)))) := by
  have firstSelected : (0, instantiateTree first
      (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 823⟩))) ∈
      [(7, unrelatedParameterizedRule),
        (0, instantiateTree first
          (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 823⟩)))] := by
    simp
  have secondSelected : (0, instantiateTree second
      (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 823⟩))) ∈
      [(8, secondUnrelatedParameterizedRule),
        (0, instantiateTree second
          (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 823⟩)))] := by
    simp
  have firstSafe : NeutralCopyTreeSafe ["other", "m"]
      (instantiateTree first (.atom ⟨"value", none, .rigid 823⟩)) := by
    simp [NeutralCopyTreeSafe, instantiateTree, instantiateAtom]
  have secondSafe : NeutralCopyTreeSafe ["elsewhere", "m"]
      (instantiateTree second (.atom ⟨"value", none, .rigid 823⟩)) := by
    simp [NeutralCopyTreeSafe, instantiateTree, instantiateAtom]
  have firstFuel : referenceTreeFuel
      (instantiateTree first (.atom ⟨"value", none, .rigid 823⟩)) ≤ 20 := by
    simp [referenceTreeFuel, treeNodeCount, instantiateTree, instantiateAtom]
  have secondFuel : referenceTreeFuel
      (instantiateTree second (.atom ⟨"value", none, .rigid 823⟩)) ≤ 20 := by
    simp [referenceTreeFuel, treeNodeCount, instantiateTree, instantiateAtom]
  let chain := PairedParameterizedExpansionChain.one
    (first := first) (second := second)
    (firstRules := [(7, unrelatedParameterizedRule),
      (0, instantiateTree first
        (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 823⟩)))])
    (secondRules := [(8, secondUnrelatedParameterizedRule),
      (0, instantiateTree second
        (abstractParameterizedMacroRule [] (.atom ⟨"value", none, .rigid 823⟩)))])
    (parameters := []) (body := .atom ⟨"value", none, .rigid 823⟩)
    [] [] 20 20 firstSelected secondSelected rfl firstSafe secondSafe firstFuel secondFuel
  exact expands_paired_parameters_finite_chain first second _ _ []
    (.atom ⟨"value", none, .rigid 823⟩) _ _ chain

example (first second : BindingCode) :
    (NLisp.CExpansion.Expands
        [(7, unrelatedParameterizedRule),
          (0, instantiateTree first
            (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
        (instantiateTree first
          (abstractParameterizedMacroInput identityMacroFirstArguments))
        (instantiateTree first identityMacroLiteral)) ∧
      (NLisp.CExpansion.Expands
        [(8, secondUnrelatedParameterizedRule),
          (0, instantiateTree second
            (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
        (instantiateTree second
          (abstractParameterizedMacroInput identityMacroFirstArguments))
        (instantiateTree second identityMacroLiteral)) := by
  let firstRules := [(7, unrelatedParameterizedRule),
    (0, instantiateTree first
      (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
  let secondRules := [(8, secondUnrelatedParameterizedRule),
    (0, instantiateTree second
      (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
  have firstSelected : (0, instantiateTree first
      (abstractParameterizedMacroRule identityMacroParameter identityMacroBody)) ∈ firstRules := by
    simp [firstRules]
  have secondSelected : (0, instantiateTree second
      (abstractParameterizedMacroRule identityMacroParameter identityMacroBody)) ∈ secondRules := by
    simp [secondRules]
  have firstSafe : NeutralCopyTreeSafe (macroNames firstRules)
      (instantiateTree first identityMacroBody) := by
    simp [firstRules, macroNames, unrelatedParameterizedRule,
      abstractParameterizedMacroRule, abstractLiteralMacroHead, identityMacroBody,
      NeutralCopyTreeSafe, instantiateTree, instantiateAtom]
  have secondSafe : NeutralCopyTreeSafe (macroNames secondRules)
      (instantiateTree second identityMacroBody) := by
    simp [secondRules, macroNames, secondUnrelatedParameterizedRule,
      abstractParameterizedMacroRule, abstractLiteralMacroHead, identityMacroBody,
      NeutralCopyTreeSafe, instantiateTree, instantiateAtom]
  have firstFuel : referenceTreeFuel (instantiateTree first identityMacroBody) ≤ 3 := by
    simp [referenceTreeFuel, treeNodeCount, identityMacroBody, instantiateTree,
      instantiateAtom]
  have secondFuel : referenceTreeFuel (instantiateTree second identityMacroBody) ≤ 3 := by
    simp [referenceTreeFuel, treeNodeCount, identityMacroBody, instantiateTree,
      instantiateAtom]
  have chainOne : PairedParameterizedExpansionChain first second firstRules secondRules
      identityMacroParameter identityMacroBody
      (abstractParameterizedMacroInput identityMacroFirstArguments)
      (copyAbstractOutputWithHoles 0 identityMacroFirstHoles identityMacroBody) := by
    exact .one identityMacroFirstArguments identityMacroFirstHoles 3 3 firstSelected
      secondSelected rfl firstSafe secondSafe firstFuel secondFuel
  have joins : copyAbstractOutputWithHoles 0 identityMacroFirstHoles identityMacroBody =
      abstractParameterizedMacroInput identityMacroSecondArguments := by
    simp [copyAbstractOutputWithHoles, identityMacroFirstHoles, identityMacroBody,
      identityMacroInnerCall, abstractParameterizedMacroInput,
      identityMacroSecondArguments, identityMacroLiteral, abstractLiteralMacroHead,
      lookup]
  have chain : PairedParameterizedExpansionChain first second firstRules secondRules
      identityMacroParameter identityMacroBody
      (abstractParameterizedMacroInput identityMacroFirstArguments) identityMacroLiteral := by
    exact .append chainOne identityMacroSecondArguments identityMacroSecondHoles 3 3
      firstSelected secondSelected rfl firstSafe secondSafe firstFuel secondFuel joins
  have result := expands_paired_parameters_finite_chain first second firstRules secondRules
    identityMacroParameter identityMacroBody
    (abstractParameterizedMacroInput identityMacroFirstArguments) identityMacroLiteral chain
  simpa [firstRules, secondRules] using result

/-- The first invocation captures and returns an inner call unchanged; the
second invocation expands that captured call. This is a concrete two-step
`Expands` composition for one reusable abstract rule. -/
example (code : BindingCode) :
    NLisp.CExpansion.Expands
      [(0, instantiateTree code
        (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
      (instantiateTree code
        (abstractParameterizedMacroInput identityMacroFirstArguments))
      (instantiateTree code identityMacroLiteral) := by
  apply expands_parameters_two_steps_instantiation code identityMacroParameter
    identityMacroFirstArguments identityMacroSecondArguments
    identityMacroFirstHoles identityMacroSecondHoles identityMacroBody 3 3
  · rfl
  · rfl
  · simp [NeutralCopyTreeSafe, instantiateTree, instantiateAtom, identityMacroBody]
  · simp [NeutralCopyTreeSafe, instantiateTree, instantiateAtom, identityMacroBody]
  · simp [referenceTreeFuel, treeNodeCount, instantiateTree, instantiateAtom,
      identityMacroBody]
  · simp [referenceTreeFuel, treeNodeCount, instantiateTree, instantiateAtom,
      identityMacroBody]
  · simp [copyAbstractOutputWithHoles, identityMacroFirstHoles, identityMacroBody,
      identityMacroInnerCall, abstractParameterizedMacroInput, identityMacroSecondArguments,
      identityMacroLiteral, abstractLiteralMacroHead, lookup]

/-- One abstractly checked step can be replayed under two distinct binding
codes; the resulting concrete derivations share syntax structure while their
external token realizations follow their respective codes. -/
example (first second : BindingCode) :
    NLisp.CExpansion.Expands
        [(0, instantiateTree first
          (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
        (instantiateTree first
          (abstractParameterizedMacroInput identityMacroSecondArguments))
        (instantiateTree first identityMacroLiteral) ∧
      NLisp.CExpansion.Expands
        [(0, instantiateTree second
          (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
        (instantiateTree second
          (abstractParameterizedMacroInput identityMacroSecondArguments))
        (instantiateTree second identityMacroLiteral) := by
  apply expands_parameters_finite_chain_cross_instantiations first second
    identityMacroParameter identityMacroBody
    (abstractParameterizedMacroInput identityMacroSecondArguments)
    identityMacroLiteral
  refine .one identityMacroSecondArguments identityMacroSecondHoles 3 ?_ ?_ ?_
  · rfl
  · exact True.intro
  · simp [referenceTreeFuel, treeNodeCount, identityMacroBody, instantiateTree,
      instantiateAtom]

example (code : BindingCode) :
    NLisp.CExpansion.Expands
      [(0, instantiateTree code
        (abstractParameterizedMacroRule twoParameterRows twoParameterBody))]
      (instantiateTree code (abstractParameterizedMacroInput twoParameterArguments))
      (instantiateTree code
        (copyAbstractOutputWithHoles 0 twoParameterHoles twoParameterBody)) := by
  have safe : NeutralCopyTreeSafe ["m"] (instantiateTree code twoParameterBody) := by
    simp [NeutralCopyTreeSafe, instantiateTree, instantiateAtom,
      counterNeutralListHead, macroNames, twoParameterBody]
    decide
  have fuelBound : referenceTreeFuel (instantiateTree code twoParameterBody) ≤ 20 := by
    simp [referenceTreeFuel, treeNodeCount, instantiateTree, instantiateAtom,
      twoParameterBody]
  apply expands_parameters_tree_instantiation code twoParameterRows
    twoParameterArguments twoParameterHoles twoParameterBody 20
  · rfl
  · exact safe
  · exact fuelBound

example (first second : BindingCode)
    (firstRules secondRules : List (Nat × NLisp.CMacroCopy.Tree))
    (tree : AbstractTree) :
    NLisp.CExpansion.Expands firstRules
        (instantiateTree first (.list [tree]))
        (instantiateTree first (.list [tree])) ∧
      NLisp.CExpansion.Expands secondRules
        (instantiateTree second (.list [tree]))
        (instantiateTree second (.list [tree])) := by
  let derivation : ReusableParameterizedDerivation first second firstRules secondRules
      (.list [tree]) (.list [tree]) :=
    .congList [] [] tree tree (.trans (.refl tree) (.refl tree))
  exact reusableParameterizedDerivation_sound first second firstRules secondRules
    (.list [tree]) (.list [tree]) derivation

example (first second : BindingCode) :
    ∃ firstCertificate secondCertificate,
      NLisp.ExpansionCertificate.check
        [(0, instantiateTree first
          (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
        firstCertificate = true ∧
      NLisp.ExpansionCertificate.check
        [(0, instantiateTree second
          (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
        secondCertificate = true := by
  let firstRules : List (Nat × Tree) := [(0, instantiateTree first
    (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
  let secondRules : List (Nat × Tree) := [(0, instantiateTree second
    (abstractParameterizedMacroRule identityMacroParameter identityMacroBody))]
  have firstSelected : (0, instantiateTree first
      (abstractParameterizedMacroRule identityMacroParameter identityMacroBody)) ∈ firstRules := by
    simp [firstRules]
  have secondSelected : (0, instantiateTree second
      (abstractParameterizedMacroRule identityMacroParameter identityMacroBody)) ∈ secondRules := by
    simp [secondRules]
  have firstSafe : NeutralCopyTreeSafe (macroNames firstRules)
      (instantiateTree first identityMacroBody) := by
    trivial
  have secondSafe : NeutralCopyTreeSafe (macroNames secondRules)
      (instantiateTree second identityMacroBody) := by
    trivial
  have firstFuel : referenceTreeFuel (instantiateTree first identityMacroBody) ≤ 3 := by
    simp [referenceTreeFuel, treeNodeCount, instantiateTree, instantiateAtom,
      identityMacroBody]
  have secondFuel : referenceTreeFuel (instantiateTree second identityMacroBody) ≤ 3 := by
    simp [referenceTreeFuel, treeNodeCount, instantiateTree, instantiateAtom,
      identityMacroBody]
  let chain : PairedParameterizedExpansionChain first second firstRules secondRules
      identityMacroParameter identityMacroBody
      (abstractParameterizedMacroInput identityMacroSecondArguments) identityMacroLiteral :=
    .one identityMacroSecondArguments identityMacroSecondHoles 3 3
      firstSelected secondSelected rfl firstSafe secondSafe firstFuel secondFuel
  let macroDerivation : ReusableParameterizedDerivation first second firstRules secondRules
      (abstractParameterizedMacroInput identityMacroSecondArguments) identityMacroLiteral :=
    .macroStep identityMacroParameter identityMacroBody
      (abstractParameterizedMacroInput identityMacroSecondArguments) identityMacroLiteral chain
  let contextDerivation : ReusableParameterizedDerivation first second firstRules secondRules
      (.list [abstractParameterizedMacroInput identityMacroSecondArguments])
      (.list [identityMacroLiteral]) :=
    .congList [] [] _ _ macroDerivation
  let derivation : ReusableParameterizedDerivation first second firstRules secondRules
      (.list [abstractParameterizedMacroInput identityMacroSecondArguments])
      (.list [identityMacroLiteral]) :=
    .trans contextDerivation (.refl (.list [identityMacroLiteral]))
  obtain ⟨firstCertificate, secondCertificate, _firstSource, _firstTarget,
      firstAccepted, _secondSource, _secondTarget, secondAccepted⟩ :=
    reusableParameterizedDerivation_checked_certificates first second firstRules secondRules
      (.list [abstractParameterizedMacroInput identityMacroSecondArguments])
      (.list [identityMacroLiteral]) derivation
  exact ⟨firstCertificate, secondCertificate, firstAccepted, secondAccepted⟩

example (first second : BindingCode) :
    ∃ template,
      checkTemplate [(0, abstractParameterizedMacroRule
        [.atom ⟨"x", none, .rigid 930⟩] (.atom ⟨"x", none, .rigid 930⟩))]
          first template = true ∧
      checkTemplate [(0, abstractParameterizedMacroRule
        [.atom ⟨"x", none, .rigid 930⟩] (.atom ⟨"x", none, .rigid 930⟩))]
          second template = true ∧
      ∃ source target,
        NLisp.CExpansion.Expands
          (instantiateRuleEnvironment first [(0, abstractParameterizedMacroRule
            [.atom ⟨"x", none, .rigid 930⟩] (.atom ⟨"x", none, .rigid 930⟩))])
          (instantiateTree first source) (instantiateTree first target) ∧
        NLisp.CExpansion.Expands
          (instantiateRuleEnvironment second [(0, abstractParameterizedMacroRule
            [.atom ⟨"x", none, .rigid 930⟩] (.atom ⟨"x", none, .rigid 930⟩))])
          (instantiateTree second source) (instantiateTree second target) := by
  let parameter : AbstractTree := .atom ⟨"x", none, .rigid 930⟩
  let body : AbstractTree := parameter
  let literal : AbstractTree := .atom ⟨"value", none, .external 0⟩
  let nested := abstractParameterizedMacroInput [literal]
  let source := abstractParameterizedMacroInput [nested]
  let middle := copyAbstractOutputWithHoles 0 [("x", nested)] body
  let target := copyAbstractOutputWithHoles 0 [("x", literal)] body
  let rules := [(0, abstractParameterizedMacroRule [parameter] body)]
  have safe : NeutralCopyTreeSafe ["m"] (instantiateTree first body) := by
    trivial
  have enough : referenceTreeFuel (instantiateTree first body) ≤ 10 := by
    simp [body, parameter, referenceTreeFuel, treeNodeCount, instantiateTree,
      instantiateAtom]
  have joins : middle = abstractParameterizedMacroInput [literal] := by
    simp [middle, body, parameter, nested, abstractParameterizedMacroInput,
      copyAbstractOutputWithHoles, lookup, abstractLiteralMacroHead]
  have matchedNested : abstractHoleEntries [parameter] [nested] =
      some [("x", nested)] := by
    simp [abstractHoleEntries, parameter, nested]
  have matchedLiteral : abstractHoleEntries [parameter] [literal] =
      some [("x", literal)] := by
    simp [abstractHoleEntries, parameter, literal]
  let chain : ParameterizedExpansionChain first [parameter] body source target :=
    .append (.one [nested] [("x", nested)] 10 matchedNested safe enough)
      [literal] [("x", literal)] 10 matchedLiteral safe enough joins
  obtain ⟨template, firstSource, firstTarget, firstAccepted,
      secondSource, secondTarget, secondAccepted⟩ :=
    ParameterizedExpansionChain.exists_shared_checked_template first second
      [parameter] body source target chain
  have firstSemantic := checkTemplate_sound rules first template firstAccepted
  have secondSemantic := checkTemplate_sound rules second template secondAccepted
  rw [firstSource, firstTarget] at firstSemantic
  rw [secondSource, secondTarget] at secondSemantic
  exact ⟨template, firstAccepted, secondAccepted, source, target,
    firstSemantic, secondSemantic⟩

example (first second : BindingCode) :
    ∃ template source target,
      checkTemplate [(0, abstractParameterizedMacroRule
        [.atom ⟨"x", none, .rigid 930⟩] (.atom ⟨"x", none, .rigid 930⟩))]
          first template = true ∧
      checkTemplate [(0, abstractParameterizedMacroRule
        [.atom ⟨"x", none, .rigid 930⟩] (.atom ⟨"x", none, .rigid 930⟩))]
          second template = true ∧
      NLisp.CExpansion.Expands
        (instantiateRuleEnvironment first [(0, abstractParameterizedMacroRule
          [.atom ⟨"x", none, .rigid 930⟩] (.atom ⟨"x", none, .rigid 930⟩))])
        (instantiateTree first source) (instantiateTree first target) ∧
      NLisp.CExpansion.Expands
        (instantiateRuleEnvironment second [(0, abstractParameterizedMacroRule
          [.atom ⟨"x", none, .rigid 930⟩] (.atom ⟨"x", none, .rigid 930⟩))])
        (instantiateTree second source) (instantiateTree second target) := by
  let parameter : AbstractTree := .atom ⟨"x", none, .rigid 930⟩
  let body : AbstractTree := parameter
  let literal : AbstractTree := .atom ⟨"value", none, .external 0⟩
  let nested := abstractParameterizedMacroInput [literal]
  let source := abstractParameterizedMacroInput [nested]
  let middle := copyAbstractOutputWithHoles 0 [("x", nested)] body
  let target := copyAbstractOutputWithHoles 0 [("x", literal)] body
  let abstractRules := [(0, abstractParameterizedMacroRule [parameter] body)]
  let firstRules := instantiateRuleEnvironment first abstractRules
  let secondRules := instantiateRuleEnvironment second abstractRules
  have firstSelected : (0, instantiateTree first
      (abstractParameterizedMacroRule [parameter] body)) ∈ firstRules := by
    simp [firstRules, abstractRules, instantiateRuleEnvironment]
  have secondSelected : (0, instantiateTree second
      (abstractParameterizedMacroRule [parameter] body)) ∈ secondRules := by
    simp [secondRules, abstractRules, instantiateRuleEnvironment]
  have firstSafe : NeutralCopyTreeSafe (macroNames firstRules)
      (instantiateTree first body) := by trivial
  have secondSafe : NeutralCopyTreeSafe (macroNames secondRules)
      (instantiateTree second body) := by trivial
  have firstEnough : referenceTreeFuel (instantiateTree first body) ≤ 10 := by
    simp [body, parameter, referenceTreeFuel, treeNodeCount, instantiateTree,
      instantiateAtom]
  have secondEnough : referenceTreeFuel (instantiateTree second body) ≤ 10 := by
    rw [← referenceTreeFuel_instantiate_code_eq first second body]
    exact firstEnough
  have matchedNested : abstractHoleEntries [parameter] [nested] =
      some [("x", nested)] := by
    simp [abstractHoleEntries, parameter, nested]
  have matchedLiteral : abstractHoleEntries [parameter] [literal] =
      some [("x", literal)] := by
    simp [abstractHoleEntries, parameter, literal]
  have joins : middle = abstractParameterizedMacroInput [literal] := by
    simp [middle, body, parameter, nested, abstractParameterizedMacroInput,
      copyAbstractOutputWithHoles, lookup, abstractLiteralMacroHead]
  let firstPrefix : PairedParameterizedExpansionChain first second firstRules secondRules
      [parameter] body source middle :=
    .one [nested] [("x", nested)] 10 10 firstSelected secondSelected matchedNested
      firstSafe secondSafe firstEnough secondEnough
  let firstAligned : FuelAlignedPairedParameterizedExpansionChain first second
      firstRules secondRules [parameter] body source middle :=
    .one [nested] [("x", nested)] 10 10 firstSelected secondSelected matchedNested
      firstSafe secondSafe firstEnough secondEnough rfl
  let aligned : FuelAlignedPairedParameterizedExpansionChain first second
      firstRules secondRules [parameter] body source target :=
    .append firstPrefix firstAligned [literal] [("x", literal)] 10 10
      firstSelected secondSelected matchedLiteral firstSafe secondSafe
      firstEnough secondEnough rfl joins
  obtain ⟨template, firstAccepted, secondAccepted, firstExpansion,
      secondExpansion⟩ :=
    PairedParameterizedExpansionChain.exists_shared_checked_template_sound first second
      firstRules secondRules abstractRules [parameter] body source target aligned rfl rfl
  exact ⟨template, source, target, firstAccepted, secondAccepted,
    firstExpansion, secondExpansion⟩

example (first second : BindingCode) :
    ∃ body source target,
      NLisp.CExpansion.Expands
          (instantiateRuleEnvironment first
            [(0, abstractParameterizedMacroRule [] body)])
          (instantiateTree first source) (instantiateTree first target) ∧
        NLisp.CExpansion.Expands
          (instantiateRuleEnvironment second
            [(0, abstractParameterizedMacroRule [] body)])
          (instantiateTree second source) (instantiateTree second target) := by
  let body : AbstractTree := .atom ⟨"value", none, .rigid 907⟩
  let abstractRules := [(0, abstractParameterizedMacroRule [] body)]
  let source := abstractParameterizedMacroInput []
  let target := copyAbstractOutputWithHoles 0 [] body
  have selected : (0, instantiateTree first
      (abstractParameterizedMacroRule [] body)) ∈
      instantiateRuleEnvironment first abstractRules := by
    simp [instantiateRuleEnvironment, abstractRules]
  have safe : NeutralCopyTreeSafe
      (macroNames (instantiateRuleEnvironment first abstractRules))
      (instantiateTree first body) := by
    trivial
  have fuelEnough : referenceTreeFuel (instantiateTree first body) ≤ 20 := by
    simp [referenceTreeFuel, treeNodeCount, body, instantiateTree, instantiateAtom]
  let chain : ParameterizedExpansionChainInEnvironment first
      (instantiateRuleEnvironment first abstractRules) [] body source target :=
    .one [] [] 20 selected rfl safe fuelEnough
  refine ⟨body, source, target, ?_⟩
  exact expands_parameters_environment_chain_cross_instantiations first second
    abstractRules [] body source target chain

example (first second : BindingCode) :
    ∃ firstCertificate secondCertificate,
      NLisp.ExpansionCertificate.check
        (instantiateRuleEnvironment first
          [(0, abstractParameterizedMacroRule
            [.atom ⟨"x", none, .rigid 930⟩]
            (.atom ⟨"x", none, .rigid 930⟩))]) firstCertificate = true ∧
      NLisp.ExpansionCertificate.check
        (instantiateRuleEnvironment second
          [(0, abstractParameterizedMacroRule
            [.atom ⟨"x", none, .rigid 930⟩]
            (.atom ⟨"x", none, .rigid 930⟩))]) secondCertificate = true := by
  let parameter : AbstractTree := .atom ⟨"x", none, .rigid 930⟩
  let body : AbstractTree := parameter
  let literal : AbstractTree := .atom ⟨"value", none, .external 0⟩
  let nested := abstractParameterizedMacroInput [literal]
  let source := abstractParameterizedMacroInput [nested]
  let middle := copyAbstractOutputWithHoles 0 [("x", nested)] body
  let target := copyAbstractOutputWithHoles 0 [("x", literal)] body
  let abstractRules := [(0, abstractParameterizedMacroRule [parameter] body)]
  let rules := instantiateRuleEnvironment first abstractRules
  have selected : (0, instantiateTree first
      (abstractParameterizedMacroRule [parameter] body)) ∈ rules := by
    simp [rules, abstractRules, instantiateRuleEnvironment]
  have safe : NeutralCopyTreeSafe (macroNames rules) (instantiateTree first body) := by
    trivial
  have enough : referenceTreeFuel (instantiateTree first body) ≤ 10 := by
    simp [body, parameter, referenceTreeFuel, treeNodeCount, instantiateTree,
      instantiateAtom]
  have firstChain : ParameterizedExpansionChainInEnvironment first rules
      [parameter] body source middle := by
    exact .one [nested] [("x", nested)] 10 selected rfl safe enough
  have joins : middle = abstractParameterizedMacroInput [literal] := by
    simp [middle, body, parameter, nested, abstractParameterizedMacroInput,
      copyAbstractOutputWithHoles, lookup, abstractLiteralMacroHead]
  have chain : ParameterizedExpansionChainInEnvironment first rules [parameter]
      body source target :=
    .append firstChain [literal] [("x", literal)] 10 selected rfl safe enough joins
  obtain ⟨firstCertificate, secondCertificate, _firstSource, _firstTarget,
      firstAccepted, _secondSource, _secondTarget, secondAccepted⟩ :=
    parameterized_chain_checked_certificates_cross_instantiations first second
      abstractRules [parameter] body source target chain
  exact ⟨firstCertificate, secondCertificate, firstAccepted, secondAccepted⟩

#print axioms copyWithMacros_empty_environments_abstract_tree
#print axioms copyManyWithMacros_empty_environments_abstract_trees
#print axioms copyWithMacros_abstract_external_holes_tree_structure
#print axioms copierCopyTree_empty_renames_holes_output
#print axioms copyWithMacros_abstract_external_holes_tree_output
#print axioms copyOutputWithHoles_commutes_instantiation
#print axioms copyWithMacros_abstract_external_holes_instantiates
#print axioms copyManyWithMacros_abstract_external_holes_instantiates
#print axioms copyManyWithMacros_abstract_external_holes_tree_structure
#print axioms checkStep_literal_tree_instantiation
#print axioms checkStep_hole_tree_instantiation
#print axioms checkStep_parameters_tree_instantiation
#print axioms expands_parameters_tree_instantiation
#print axioms expands_parameters_two_steps_instantiation
#print axioms expands_parameters_finite_chain
#print axioms expands_parameters_finite_chain_cross_instantiations
#print axioms checkStep_parameters_tree_instantiation_in_environment
#print axioms expands_parameters_tree_instantiation_in_environment
#print axioms expands_parameters_finite_chain_in_environment
#print axioms expands_paired_parameters_finite_chain
#print axioms expands_parameters_environment_chain_cross_instantiations
#print axioms parameterized_chain_checked_certificates_cross_instantiations
#print axioms pairedParameterizedChain_checked_certificates
#print axioms reusableParameterizedDerivation_checked_certificates
#print axioms reusableParameterizedDerivation_sound

example (code : BindingCode) (rules : List (Nat × Tree))
    (source middle target : AbstractTree)
    (first : ParameterizedExpansionEdge code rules source middle)
    (second : ParameterizedExpansionEdge code rules middle target) :
    NLisp.CExpansion.Expands rules (instantiateTree code source)
      (instantiateTree code target) := by
  exact expands_heterogeneous_parameterized_chain code rules source target
    (.append (.one first) second)

#print axioms expands_heterogeneous_parameterized_chain

example (first second : BindingCode)
    (abstractRules : List (Nat × AbstractTree))
    (source middle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge first
      (instantiateRuleEnvironment first abstractRules) source middle)
    (secondEdge : ParameterizedExpansionEdge first
      (instantiateRuleEnvironment first abstractRules) middle target) :
    NLisp.CExpansion.Expands (instantiateRuleEnvironment second abstractRules)
      (instantiateTree second source) (instantiateTree second target) := by
  exact (expands_heterogeneous_parameterized_chain_cross_instantiations
    first second abstractRules source target (.append (.one firstEdge) secondEdge)).2

#print axioms expands_heterogeneous_parameterized_chain_cross_instantiations

example (code : BindingCode) (rules : List (Nat × Tree))
    (source middle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge code rules source middle)
    (secondEdge : ParameterizedExpansionEdge code rules middle target) :
    ∃ certificate : NLisp.ExpansionCertificate.Certificate,
      NLisp.ExpansionCertificate.source certificate = instantiateTree code source ∧
      NLisp.ExpansionCertificate.target certificate = instantiateTree code target ∧
      NLisp.ExpansionCertificate.check rules certificate = true := by
  exact heterogeneous_parameterized_chain_has_checked_certificate code rules
    source target (.append (.one firstEdge) secondEdge)

#print axioms heterogeneous_parameterized_chain_has_checked_certificate

example (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source middle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge first
      (instantiateRuleEnvironment first abstractRules) source middle)
    (secondEdge : ParameterizedExpansionEdge first
      (instantiateRuleEnvironment first abstractRules) middle target) :
    ∃ firstCertificate secondCertificate,
      NLisp.ExpansionCertificate.source firstCertificate = instantiateTree first source ∧
      NLisp.ExpansionCertificate.target firstCertificate = instantiateTree first target ∧
      NLisp.ExpansionCertificate.check
        (instantiateRuleEnvironment first abstractRules) firstCertificate = true ∧
      NLisp.ExpansionCertificate.source secondCertificate = instantiateTree second source ∧
      NLisp.ExpansionCertificate.target secondCertificate = instantiateTree second target ∧
      NLisp.ExpansionCertificate.check
        (instantiateRuleEnvironment second abstractRules) secondCertificate = true := by
  exact heterogeneous_parameterized_chain_checked_certificates_cross_instantiations
    first second abstractRules source target (.append (.one firstEdge) secondEdge)

#print axioms heterogeneous_parameterized_chain_checked_certificates_cross_instantiations

example (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source middle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge first
      (instantiateRuleEnvironment first abstractRules) source middle)
    (secondEdge : ParameterizedExpansionEdge first
      (instantiateRuleEnvironment first abstractRules) middle target) :
    ∃ firstCertificate secondCertificate,
      checkedSharedDAGEndpoints (instantiateRuleEnvironment first abstractRules)
        firstCertificate = some (instantiateTree first source, instantiateTree first target) ∧
      checkSharedDAG (instantiateRuleEnvironment first abstractRules) firstCertificate = true ∧
      checkedSharedDAGEndpoints (instantiateRuleEnvironment second abstractRules)
        secondCertificate = some (instantiateTree second source, instantiateTree second target) ∧
      checkSharedDAG (instantiateRuleEnvironment second abstractRules) secondCertificate = true := by
  exact heterogeneous_parameterized_chain_sharedDAG_cross_instantiations
    first second abstractRules source target (.append (.one firstEdge) secondEdge)

#print axioms heterogeneous_parameterized_chain_sharedDAG_cross_instantiations

example (code : BindingCode) (rules : List (Nat × Tree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain code rules source target) :
    ∃ certificate : SharedDAGCertificate, ∃ steps : Nat,
      checkedSharedDAGEndpoints rules certificate = some
        (instantiateTree code source, instantiateTree code target) ∧
      checkSharedDAG rules certificate = true ∧
      certificate.entries.length + 1 = 2 * steps :=
  HeterogeneousParameterizedExpansionChain.has_sharedDAG_withEntryCount
    code rules source target chain

#print axioms HeterogeneousParameterizedExpansionChain.has_sharedDAG_withEntryCount

example (first second : BindingCode)
    (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain first
      (instantiateRuleEnvironment first abstractRules) source target) :
    ∃ firstCertificate secondCertificate steps,
      checkedSharedDAGEndpoints (instantiateRuleEnvironment first abstractRules)
        firstCertificate = some (instantiateTree first source, instantiateTree first target) ∧
      checkSharedDAG (instantiateRuleEnvironment first abstractRules) firstCertificate = true ∧
      checkedSharedDAGEndpoints (instantiateRuleEnvironment second abstractRules)
        secondCertificate = some (instantiateTree second source, instantiateTree second target) ∧
      checkSharedDAG (instantiateRuleEnvironment second abstractRules) secondCertificate = true ∧
      firstCertificate.entries.length + 1 = 2 * steps ∧
      secondCertificate.entries.length + 1 = 2 * steps :=
  heterogeneous_parameterized_chain_sharedDAG_cross_instantiations_entryCount
    first second abstractRules source target chain

#print axioms heterogeneous_parameterized_chain_sharedDAG_cross_instantiations_entryCount

example (code : BindingCode) (rules : List (Nat × Tree))
    (source middle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge code rules source middle)
    (secondEdge : ParameterizedExpansionEdge code rules middle target) :
    ∃ certificate : SharedDAGCertificate,
      checkedSharedDAGEndpoints rules certificate = some
        (instantiateTree code source, instantiateTree code target) ∧
      checkSharedDAG rules certificate = true :=
  heterogeneous_two_edge_shared_dag code rules source middle target
    firstEdge secondEdge

#print axioms heterogeneous_two_edge_shared_dag

example (code : BindingCode) (rules : List (Nat × Tree))
    (source firstMiddle secondMiddle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge code rules source firstMiddle)
    (secondEdge : ParameterizedExpansionEdge code rules firstMiddle secondMiddle)
    (thirdEdge : ParameterizedExpansionEdge code rules secondMiddle target) :
    ∃ certificate : SharedDAGCertificate,
      checkedSharedDAGEndpoints rules certificate = some
        (instantiateTree code source, instantiateTree code target) ∧
      checkSharedDAG rules certificate = true :=
  heterogeneous_three_edge_shared_dag code rules source firstMiddle secondMiddle
    target firstEdge secondEdge thirdEdge

#print axioms heterogeneous_three_edge_shared_dag

example (code : BindingCode) (rules : List (Nat × Tree))
    (source middle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge code rules source middle)
    (secondEdge : ParameterizedExpansionEdge code rules middle target) :
    ∃ trace : ParameterizedExpansionTrace code rules source target,
      trace.toSharedDAGEntries.length + 1 = 2 * trace.stepCount := by
  let chain : HeterogeneousParameterizedExpansionChain code rules source target :=
    .append (.one firstEdge) secondEdge
  obtain ⟨trace⟩ := chain.toTrace code rules source target
  exact ⟨trace, trace.toSharedDAGEntries_length⟩

example (code : BindingCode) (rules : List (Nat × Tree))
    (source middle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge code rules source middle)
    (secondEdge : ParameterizedExpansionEdge code rules middle target) :
    ∃ certificate : SharedDAGCertificate,
      checkedSharedDAGEndpoints rules certificate = some
        (instantiateTree code source, instantiateTree code target) ∧
      checkSharedDAG rules certificate = true := by
  let chain : HeterogeneousParameterizedExpansionChain code rules source target :=
    .append (.one firstEdge) secondEdge
  exact chain.has_sharedDAG code rules source target

example (code : BindingCode) (rules : List (Nat × Tree))
    (source firstMiddle secondMiddle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge code rules source firstMiddle)
    (secondEdge : ParameterizedExpansionEdge code rules firstMiddle secondMiddle)
    (thirdEdge : ParameterizedExpansionEdge code rules secondMiddle target) :
    ∃ certificate : SharedDAGCertificate,
      checkedSharedDAGEndpoints rules certificate = some
        (instantiateTree code source, instantiateTree code target) ∧
      checkSharedDAG rules certificate = true :=
  HeterogeneousParameterizedExpansionChain.has_sharedDAG code rules source target
    (.append (.append (.one firstEdge) secondEdge) thirdEdge)

#print axioms HeterogeneousParameterizedExpansionChain.toTrace
#print axioms ParameterizedExpansionTrace.toSharedDAGEntries_length
#print axioms ParameterizedExpansionTrace.sharedDAG_checked
#print axioms HeterogeneousParameterizedExpansionChain.has_sharedDAG
#print axioms ParameterizedExpansionChain.exists_template_endpoints
#print axioms ParameterizedExpansionChain.checkTemplate_step
#print axioms ParameterizedExpansionChain.exists_shared_checked_template
#print axioms PairedParameterizedExpansionChain.exists_shared_checked_template
#print axioms PairedParameterizedExpansionChain.exists_shared_checked_template_sound

#print axioms verifySharedDAGAux_success_root_last
#print axioms verifySharedDAGAux_success_prefix_length
#print axioms ParameterizedExpansionEdgeData.verifyEntry
#print axioms verifySharedDAGAux_append_two

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) (bodies : List AbstractTree)
    (safe : NeutralCopyTreesSafe macros (instantiateAbstractTreeList code bodies))
    (fuelEnough : referenceListFuel (instantiateAbstractTreeList code bodies) ≤ fuel) :
    copyManyWithMacros macros fuel origin (instantiateAbstractHoles code holes)
        (instantiateAbstractRenames code renames) fresh
        (instantiateAbstractTreeList code bodies) =
      some (bodies.map (fun body =>
        instantiateTree code (copyAbstractOutputWithEnvironments origin holes renames body)),
        fresh) :=
  copyManyWithMacros_abstract_external_environments_instantiates code macros origin fresh
    fuel holes renames bodies safe fuelEnough

#print axioms copyManyWithMacros_abstract_external_environments_instantiates

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) (body : AbstractTree)
    (safe : MacroAwareCopyTreeSafe macros (instantiateAbstractHoles code holes)
      (instantiateTree code body))
    (macroNamesNotRenamed :
      MacroNamesNotRenamed macros (instantiateAbstractRenames code renames))
    (copied : Tree)
    (accepted : copyWithMacros macros fuel origin (instantiateAbstractHoles code holes)
      (instantiateAbstractRenames code renames) fresh (instantiateTree code body) =
        some (copied, fresh)) :
    copied = instantiateTree code
      (copyAbstractOutputWithEnvironments origin holes renames body) :=
  copyWithMacros_abstract_macroaware_environments_instantiates_of_success code macros
    origin fresh fuel holes renames body safe macroNamesNotRenamed copied accepted

#print axioms copyWithMacros_abstract_macroaware_environments_instantiates_of_success

example (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) (body : AbstractTree)
    (safe : MacroAwareCopyTreeSafe macros (instantiateAbstractHoles code holes)
      (instantiateTree code body))
    (macroNamesNotRenamed :
      MacroNamesNotRenamed macros (instantiateAbstractRenames code renames))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin (instantiateAbstractHoles code holes)
        (instantiateAbstractRenames code renames) fresh (instantiateTree code body) =
      some (instantiateTree code
        (copyAbstractOutputWithEnvironments origin holes renames body), fresh) :=
  copyWithMacros_abstract_external_environments_macroaware_instantiates code macros origin
    fresh fuel holes renames body safe macroNamesNotRenamed fuelEnough

#print axioms copyWithMacros_abstract_external_environments_macroaware_instantiates
#print axioms NLisp.ProofSharing.copyWithMacros_macroAware_tree_structure

example (code : BindingCode) (rules : List (Nat × Tree))
    (parameters arguments : List AbstractTree) (holes : List (String × AbstractTree))
    (body : AbstractTree) (fuel : Nat)
    (selected : (0, instantiateTree code
      (abstractParameterizedMacroRule parameters body)) ∈ rules)
    (matchedAbstract : abstractHoleEntries parameters arguments = some holes)
    (safe : MacroAwareCopyTreeSafe (macroNames rules)
      (instantiateAbstractHoles code holes) (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    NLisp.CExpansion.Expands rules
      (instantiateTree code (abstractParameterizedMacroInput arguments))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) :=
  expands_parameters_macroAware_instantiation_in_environment code rules parameters
    arguments holes body fuel selected matchedAbstract safe fuelEnough

#print axioms expands_parameters_macroAware_instantiation_in_environment

example (code : BindingCode) (rules : List (Nat × Tree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : MacroAwareParameterizedExpansionChainInEnvironment code rules
      parameters body source target) :
    NLisp.CExpansion.Expands rules (instantiateTree code source)
      (instantiateTree code target) :=
  expands_macroAware_parameters_finite_chain_in_environment code rules parameters body
    source target chain

#print axioms expands_macroAware_parameters_finite_chain_in_environment

noncomputable example (code : BindingCode) (macros : List String)
    (holes : List (String × AbstractTree)) (tree : AbstractTree)
    (safe : AbstractMacroAwareCopyTreeSafe macros holes tree) :
    MacroAwareCopyTreeSafe macros (instantiateAbstractHoles code holes)
      (instantiateTree code tree) :=
  safe.instantiate code macros holes tree

#print axioms AbstractMacroAwareCopyTreeSafe.instantiate

example (first second : BindingCode)
    (abstractRules : List (Nat × AbstractTree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : MacroAwareParameterizedExpansionChainInEnvironment first
      (instantiateRuleEnvironment first abstractRules) parameters body source target) :
    MacroAwareParameterizedExpansionChainInEnvironment second
      (instantiateRuleEnvironment second abstractRules) parameters body source target :=
  MacroAwareParameterizedExpansionChainInEnvironment.recode
    first second abstractRules parameters body source target chain

#print axioms MacroAwareParameterizedExpansionChainInEnvironment.recode

example (first second : BindingCode)
    (abstractRules : List (Nat × AbstractTree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : MacroAwareParameterizedExpansionChainInEnvironment first
      (instantiateRuleEnvironment first abstractRules) parameters body source target) :
    NLisp.CExpansion.Expands (instantiateRuleEnvironment first abstractRules)
        (instantiateTree first source) (instantiateTree first target) ∧
      NLisp.CExpansion.Expands (instantiateRuleEnvironment second abstractRules)
        (instantiateTree second source) (instantiateTree second target) :=
  expands_macroAware_parameters_cross_instantiations first second abstractRules
    parameters body source target chain

#print axioms expands_macroAware_parameters_cross_instantiations
