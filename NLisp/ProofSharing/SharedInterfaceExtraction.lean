import NLisp.ProofSharing.InterfaceExtraction
import NLisp.ProofSharing.SharedDAG

/-! # Rule dependencies for compressed shared-DAG certificates

This module extracts the set of macro rules named by a shared certificate
table. Repeated rows are retained by the trace extractor but represented once
in a well-formed binding interface. -/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy

/-- A shared proof may reuse only a dependency that decodes as a complete
typed syntax-rules contract whose macro name and arity match the cached
dependency record. -/
def checkTypedRuleDependencyRecord (dependency : RuleDependency) : Bool :=
  match typedRuleContractInfo? dependency.rule with
  | none => false
  | some info => decide
      (info.macroName = dependency.macroName ∧
        info.parameterNames.length = dependency.arity)

theorem checkTypedRuleDependencyRecord_sound (dependency : RuleDependency)
    (accepted : checkTypedRuleDependencyRecord dependency = true) :
    ∃ info, typedRuleContractInfo? dependency.rule = some info ∧
      info.macroName = dependency.macroName ∧
      info.parameterNames.length = dependency.arity := by
  unfold checkTypedRuleDependencyRecord at accepted
  cases decoded : typedRuleContractInfo? dependency.rule with
  | none => simp [decoded] at accepted
  | some info =>
      simp only [decoded] at accepted
      exact ⟨info, rfl, (of_decide_eq_true accepted).1,
        (of_decide_eq_true accepted).2⟩

theorem typedRuleContractInfo_metadata_agrees
    (pattern : Atom) (parameters contracts : List Tree)
    (outputConstructor : Atom) (outputType body : Tree)
    (info : TypedRuleContractInfo)
    (decoded : typedRuleContractInfo?
      (.list [.list (.atom pattern :: parameters), .list contracts,
        .list [.atom outputConstructor, outputType], body]) = some info) :
    ruleDependencyMetadata?
      (.list [.list (.atom pattern :: parameters), .list contracts,
        .list [.atom outputConstructor, outputType], body]) =
      some (info.macroName, info.parameterNames.length) := by
  have fields := typedRuleContractInfo?_retains_rule_fields pattern parameters
    contracts outputConstructor outputType body info decoded
  unfold ruleDependencyMetadata? ruleDependencyParameterInfo?
  simp [fields.1, fields.2.1, info.parameterNamesUnique]

theorem typedRuleContractInfo_metadata_agrees_any
    (rule : Tree) (info : TypedRuleContractInfo)
    (decoded : typedRuleContractInfo? rule = some info) :
    ruleDependencyMetadata? rule =
      some (info.macroName, info.parameterNames.length) := by
  cases rule with
  | atom atom => simp [typedRuleContractInfo?] at decoded
  | list outer =>
      cases outer with
      | nil => simp [typedRuleContractInfo?] at decoded
      | cons first rest1 =>
          cases rest1 with
          | nil => simp [typedRuleContractInfo?] at decoded
          | cons second rest2 =>
              cases rest2 with
              | nil => simp [typedRuleContractInfo?] at decoded
              | cons third rest3 =>
                  cases rest3 with
                  | nil => simp [typedRuleContractInfo?] at decoded
                  | cons body rest4 =>
                      cases rest4 with
                      | cons extra more => simp [typedRuleContractInfo?] at decoded
                      | nil =>
                          cases first with
                          | atom atom => simp [typedRuleContractInfo?] at decoded
                          | list patternParts =>
                              cases patternParts with
                              | nil => simp [typedRuleContractInfo?] at decoded
                              | cons pattern parameters =>
                                  cases pattern with
                                  | list children =>
                                      simp [typedRuleContractInfo?] at decoded
                                  | atom pattern =>
                                      cases second with
                                      | atom atom =>
                                          simp [typedRuleContractInfo?] at decoded
                                      | list contracts =>
                                          cases third with
                                          | atom atom =>
                                              simp [typedRuleContractInfo?] at decoded
                                          | list outputParts =>
                                              cases outputParts with
                                              | nil =>
                                                  simp [typedRuleContractInfo?] at decoded
                                              | cons outputConstructor outputTail =>
                                                  cases outputConstructor with
                                                  | list children =>
                                                      simp [typedRuleContractInfo?] at decoded
                                                  | atom outputConstructor =>
                                                      cases outputTail with
                                                      | nil =>
                                                          simp [typedRuleContractInfo?] at decoded
                                                      | cons outputType outputRest =>
                                                          cases outputRest with
                                                          | cons extra more =>
                                                              simp [typedRuleContractInfo?] at decoded
                                                          | nil =>
                                                              exact typedRuleContractInfo_metadata_agrees
                                                                pattern parameters contracts
                                                                outputConstructor outputType body
                                                                info decoded

def extractSharedDAGRuleUses : List SharedDAGEntry → List (Nat × Tree)
  | [] => []
  | .macroStep origin _ _ _ rule _ _ :: rest =>
      (origin, rule) :: extractSharedDAGRuleUses rest
  | _ :: rest => extractSharedDAGRuleUses rest

theorem verifySharedDAGAux_ruleUses_are_declared
    (rules : List (Nat × Tree)) (entries : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules))
    (root : Option (VerifiedSummary rules))
    (result : List (VerifiedSummary rules) × Option (VerifiedSummary rules))
    (accepted : verifySharedDAGAux rules entries verifiedPrefix root = some result) :
    ∀ key, key ∈ extractSharedDAGRuleUses entries → key ∈ rules := by
  induction entries generalizing verifiedPrefix root result with
  | nil => simp [extractSharedDAGRuleUses]
  | cons entry rest ih =>
      simp only [verifySharedDAGAux] at accepted
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => simp [checked] at accepted
      | some summary =>
          simp only [checked] at accepted
          have tailUses := ih (verifiedPrefix ++ [summary]) (some summary) result accepted
          cases entry with
          | macroStep origin fuel fresh final rule input output =>
              intro key member
              simp only [extractSharedDAGRuleUses, List.mem_cons] at member
              rcases member with head | tail
              · cases head
                simp only [verifySharedDAGEntry] at checked
                split at checked
                · obtain ⟨_, _, declared, _, _⟩ :=
                    ExpansionCertificate.checkStep_sound (by assumption)
                  exact declared
                · contradiction
              · exact tailUses key tail
          | refl tree =>
              simpa [extractSharedDAGRuleUses] using tailUses
          | congList pre suffix childIndex =>
              simpa [extractSharedDAGRuleUses] using tailUses
          | trans firstIndex secondIndex =>
              simpa [extractSharedDAGRuleUses] using tailUses

/-- Every macro row in an accepted shared DAG names a declared rule. -/
theorem acceptedSharedDAG_ruleUses_are_declared
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true) :
    ∀ key, key ∈ extractSharedDAGRuleUses certificate.entries → key ∈ rules := by
  unfold checkSharedDAG at accepted
  cases verified : verifySharedDAGAux rules certificate.entries [] none with
  | none => simp [verified] at accepted
  | some result =>
      exact verifySharedDAGAux_ruleUses_are_declared rules certificate.entries
        [] none result verified

theorem extractRuleDependencyRecords_exists_of_metadata
    (keys : List (Nat × Tree))
    (metadataComplete : ∀ key, key ∈ keys →
      ∃ metadata, ruleDependencyMetadata? key.2 = some metadata) :
    ∃ dependencies, extractRuleDependencyRecords keys = some dependencies := by
  induction keys with
  | nil => exact ⟨[], rfl⟩
  | cons key tail ih =>
      rcases key with ⟨origin, rule⟩
      have headMetadata := metadataComplete (origin, rule) (by simp)
      have tailMetadata : ∀ item, item ∈ tail →
          ∃ metadata, ruleDependencyMetadata? item.2 = some metadata := by
        intro item member
        exact metadataComplete item (List.mem_cons_of_mem _ member)
      obtain ⟨tailDependencies, tailExtracted⟩ := ih tailMetadata
      obtain ⟨metadata, metadataExtracted⟩ := headMetadata
      rcases metadata with ⟨name, arity⟩
      refine ⟨(⟨origin, name, arity, rule⟩ : RuleDependency) :: tailDependencies, ?_⟩
      simp [extractRuleDependencyRecords, extractRuleDependency,
        metadataExtracted, tailExtracted]

theorem extractRuleDependencyRecords_typed_of_metadata
    (keys : List (Nat × Tree))
    (typedMetadata : ∀ key, key ∈ keys →
      ∃ info, typedRuleContractInfo? key.2 = some info ∧
        ruleDependencyMetadata? key.2 =
          some (info.macroName, info.parameterNames.length)) :
    ∃ dependencies,
      extractRuleDependencyRecords keys = some dependencies ∧
      ∀ dependency, dependency ∈ dependencies →
        ∃ info, typedRuleContractInfo? dependency.rule = some info ∧
          info.macroName = dependency.macroName ∧
          info.parameterNames.length = dependency.arity := by
  induction keys with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons key tail ih =>
      rcases key with ⟨origin, rule⟩
      obtain ⟨info, typedHead, metadataHead⟩ := typedMetadata (origin, rule) (by simp)
      have tailTypedMetadata : ∀ key, key ∈ tail →
          ∃ info, typedRuleContractInfo? key.2 = some info ∧
            ruleDependencyMetadata? key.2 =
              some (info.macroName, info.parameterNames.length) := by
        intro key member
        exact typedMetadata key (List.mem_cons_of_mem _ member)
      obtain ⟨tailDependencies, tailExtracted, tailTyped⟩ := ih tailTypedMetadata
      let headDependency : RuleDependency :=
        ⟨origin, info.macroName, info.parameterNames.length, rule⟩
      refine ⟨headDependency :: tailDependencies, ?_, ?_⟩
      · simp [extractRuleDependencyRecords, extractRuleDependency,
          headDependency, metadataHead, tailExtracted]
      · intro dependency member
        simp only [List.mem_cons] at member
        rcases member with same | member
        · cases same
          exact ⟨info, typedHead, rfl, rfl⟩
        · exact tailTyped dependency member

/-- If every declared rule has extractable name/arity metadata, a successful
shared-DAG check always yields a dependency list whose keys are exactly the
macro rows used by the table. -/
theorem extractAcceptedSharedDAGRuleDependencies
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true)
    (metadataComplete : ∀ origin rule, (origin, rule) ∈ rules →
      ∃ metadata, ruleDependencyMetadata? rule = some metadata) :
    ∃ dependencies,
      extractRuleDependencyRecords (extractSharedDAGRuleUses certificate.entries) =
        some dependencies ∧
      ruleDependencyKeys dependencies = extractSharedDAGRuleUses certificate.entries := by
  have declared := acceptedSharedDAG_ruleUses_are_declared rules certificate accepted
  have usesMetadata : ∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
      ∃ metadata, ruleDependencyMetadata? key.2 = some metadata := by
    intro key member
    obtain ⟨origin, rule⟩ := key
    obtain ⟨metadata, metadataOk⟩ := metadataComplete origin rule
      (declared (origin, rule) (by simpa using member))
    exact ⟨metadata, metadataOk⟩
  obtain ⟨dependencies, extracted⟩ := extractRuleDependencyRecords_exists_of_metadata
    (extractSharedDAGRuleUses certificate.entries) usesMetadata
  exact ⟨dependencies, extracted,
    extractRuleDependencyRecords_keys _ _ extracted⟩

theorem extractAcceptedTypedSharedDAGRuleDependencies
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true)
    (typedRules : ∀ origin rule, (origin, rule) ∈ rules →
      ∃ info, typedRuleContractInfo? rule = some info) :
    ∃ dependencies,
      extractRuleDependencyRecords (extractSharedDAGRuleUses certificate.entries) =
        some dependencies ∧
      ruleDependencyKeys dependencies = extractSharedDAGRuleUses certificate.entries ∧
      ∀ dependency, dependency ∈ dependencies →
        ∃ info, typedRuleContractInfo? dependency.rule = some info ∧
          info.macroName = dependency.macroName ∧
          info.parameterNames.length = dependency.arity := by
  have declared := acceptedSharedDAG_ruleUses_are_declared rules certificate accepted
  have typedUses : ∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
      ∃ info, typedRuleContractInfo? key.2 = some info ∧
        ruleDependencyMetadata? key.2 =
          some (info.macroName, info.parameterNames.length) := by
    intro key member
    obtain ⟨origin, rule⟩ := key
    obtain ⟨info, decoded⟩ :=
      typedRules origin rule (declared (origin, rule) (by simpa using member))
    exact ⟨info, decoded,
      typedRuleContractInfo_metadata_agrees_any rule info decoded⟩
  obtain ⟨dependencies, extracted, typedDependencies⟩ :=
    extractRuleDependencyRecords_typed_of_metadata
      (extractSharedDAGRuleUses certificate.entries) typedUses
  exact ⟨dependencies, extracted,
    extractRuleDependencyRecords_keys _ _ extracted, typedDependencies⟩

noncomputable def sharedDAGRuleFootprintAgrees
    (certificate : SharedDAGCertificate) (dependencies : List RuleDependency) : Bool :=
  (extractSharedDAGRuleUses certificate.entries).all
      (fun key => decide (key ∈ ruleDependencyKeys dependencies)) &&
    dependencies.all (fun dependency =>
      decide ((dependency.origin, dependency.rule) ∈
        extractSharedDAGRuleUses certificate.entries))

noncomputable def checkSharedDAGRuleFootprint (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) (dependencies : List RuleDependency) : Bool :=
  sharedDAGRuleFootprintAgrees certificate dependencies &&
    dependencies.all (fun dependency =>
      checkTypedRuleDependencyRecord dependency &&
        decide ((dependency.origin, dependency.rule) ∈ rules))

theorem extractAcceptedTypedSharedDAGRuleDependencies_pass_footprint
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true)
    (typedRules : ∀ origin rule, (origin, rule) ∈ rules →
      ∃ info, typedRuleContractInfo? rule = some info) :
    ∃ dependencies,
      extractRuleDependencyRecords (extractSharedDAGRuleUses certificate.entries) =
        some dependencies ∧
      checkSharedDAGRuleFootprint rules certificate dependencies = true := by
  obtain ⟨dependencies, extracted, keysExact, typedDependencies⟩ :=
    extractAcceptedTypedSharedDAGRuleDependencies rules certificate accepted typedRules
  have declared := acceptedSharedDAG_ruleUses_are_declared rules certificate accepted
  have footprint : sharedDAGRuleFootprintAgrees certificate dependencies = true := by
    unfold sharedDAGRuleFootprintAgrees
    simp only [Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro key member
      simp [keysExact, member]
    · apply List.all_eq_true.mpr
      intro dependency member
      apply of_decide_eq_true
      have keyMember : (dependency.origin, dependency.rule) ∈
          ruleDependencyKeys dependencies := by
        exact List.mem_map.mpr ⟨dependency,
          by simpa [ruleDependencyKeys] using member, rfl⟩
      rw [keysExact] at keyMember
      simp [keyMember]
  have recordsValid : dependencies.all (fun dependency =>
      checkTypedRuleDependencyRecord dependency &&
        decide ((dependency.origin, dependency.rule) ∈ rules)) = true := by
    apply List.all_eq_true.mpr
    intro dependency member
    simp only [Bool.and_eq_true]
    constructor
    · obtain ⟨info, decoded, nameEq, arityEq⟩ := typedDependencies dependency member
      unfold checkTypedRuleDependencyRecord
      rw [decoded]
      simp [nameEq, arityEq]
    ·
      have keyMember : (dependency.origin, dependency.rule) ∈
          ruleDependencyKeys dependencies := by
        exact List.mem_map.mpr ⟨dependency,
          by simpa [ruleDependencyKeys] using member, rfl⟩
      rw [keysExact] at keyMember
      simp [declared (dependency.origin, dependency.rule) keyMember]
  refine ⟨dependencies, extracted, ?_⟩
  simp only [checkSharedDAGRuleFootprint, Bool.and_eq_true]
  exact ⟨footprint, recordsValid⟩

theorem sharedDAGRuleFootprintAgrees_sound
    (certificate : SharedDAGCertificate) (dependencies : List RuleDependency)
    (accepted : sharedDAGRuleFootprintAgrees certificate dependencies = true) :
    (∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
        key ∈ ruleDependencyKeys dependencies) ∧
      (∀ dependency, dependency ∈ dependencies →
        (dependency.origin, dependency.rule) ∈ extractSharedDAGRuleUses certificate.entries) := by
  simp only [sharedDAGRuleFootprintAgrees, Bool.and_eq_true] at accepted
  have usedKeys := List.all_eq_true.mp accepted.1
  have declaredKeys := List.all_eq_true.mp accepted.2
  constructor
  · intro key member
    exact of_decide_eq_true (usedKeys key member)
  · intro dependency member
    exact of_decide_eq_true (declaredKeys dependency member)

theorem checkSharedDAGRuleFootprint_sound
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (dependencies : List RuleDependency)
    (accepted : checkSharedDAGRuleFootprint rules certificate dependencies = true) :
    (∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
        key ∈ ruleDependencyKeys dependencies) ∧
      (∀ dependency, dependency ∈ dependencies →
        (dependency.origin, dependency.rule) ∈ extractSharedDAGRuleUses certificate.entries) ∧
      (∀ dependency, dependency ∈ dependencies →
        (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
            info.macroName = dependency.macroName ∧
            info.parameterNames.length = dependency.arity) ∧
          (dependency.origin, dependency.rule) ∈ rules) := by
  simp only [checkSharedDAGRuleFootprint, Bool.and_eq_true] at accepted
  obtain ⟨footprint, validRecords⟩ := accepted
  obtain ⟨covers, noUnused⟩ :=
    sharedDAGRuleFootprintAgrees_sound certificate dependencies footprint
  have eachValid := List.all_eq_true.mp validRecords
  refine ⟨covers, noUnused, ?_⟩
  intro dependency member
  have valid := eachValid dependency member
  rcases (show checkTypedRuleDependencyRecord dependency = true ∧
      decide ((dependency.origin, dependency.rule) ∈ rules) = true by
        simpa only [Bool.and_eq_true] using valid) with ⟨typed, inRules⟩
  exact ⟨checkTypedRuleDependencyRecord_sound dependency typed,
    of_decide_eq_true inRules⟩

/-- A previously accepted rule-footprint check supplies enough checked
metadata to reconstruct the table's dependency records directly. This needs
no typing assumption about unused rules in the environment. -/
theorem extractSharedDAGRuleDependencies_of_checkedFootprint
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (checkedDependencies : List RuleDependency)
    (accepted : checkSharedDAGRuleFootprint rules certificate checkedDependencies = true) :
    ∃ dependencies,
      extractRuleDependencyRecords (extractSharedDAGRuleUses certificate.entries) =
        some dependencies ∧
      ruleDependencyKeys dependencies = extractSharedDAGRuleUses certificate.entries ∧
      ∀ dependency, dependency ∈ dependencies →
        (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
          info.macroName = dependency.macroName ∧
          info.parameterNames.length = dependency.arity) ∧
        (dependency.origin, dependency.rule) ∈ rules := by
  have footprint := checkSharedDAGRuleFootprint_sound rules certificate
    checkedDependencies accepted
  have usedInfo : ∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
      (∃ info, typedRuleContractInfo? key.2 = some info ∧
        ruleDependencyMetadata? key.2 =
          some (info.macroName, info.parameterNames.length)) ∧ key ∈ rules := by
    intro key member
    rcases key with ⟨origin, rule⟩
    have covered := footprint.1 (origin, rule) member
    simp only [ruleDependencyKeys, List.mem_map] at covered
    rcases covered with ⟨dependency, dependencyMember, keyEq⟩
    cases keyEq
    rcases footprint.2.2 dependency dependencyMember with
      ⟨⟨info, decoded, _, _⟩, inRules⟩
    have metadata := typedRuleContractInfo_metadata_agrees_any
      dependency.rule info decoded
    refine ⟨⟨info, ?_, ?_⟩, ?_⟩
    · exact decoded
    ·
      have ruleProjection : (dependency.origin, dependency.rule).2 = dependency.rule := rfl
      rw [ruleProjection]
      exact metadata
    · exact inRules
  have extractedTyped := extractRuleDependencyRecords_typed_of_metadata
    (extractSharedDAGRuleUses certificate.entries) (by
      intro key member
      exact (usedInfo key member).1)
  obtain ⟨dependencies, extracted, typedDependencies⟩ := extractedTyped
  have keysExact := extractRuleDependencyRecords_keys _ _ extracted
  refine ⟨dependencies, extracted, keysExact, ?_⟩
  intro dependency member
  have typed := typedDependencies dependency member
  have keyMember : (dependency.origin, dependency.rule) ∈
      ruleDependencyKeys dependencies := by
    exact List.mem_map.mpr ⟨dependency,
      by simpa [ruleDependencyKeys] using member, rfl⟩
  rw [keysExact] at keyMember
  exact ⟨typed, (usedInfo (dependency.origin, dependency.rule) keyMember).2⟩

/-- Shared-DAG acceptance, non-overlapping fresh intervals, and the exact
set of used rule dependencies can be checked as one Boolean gate. -/
noncomputable def checkSharedDAGWithRuleFootprintFresh
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (dependencies : List RuleDependency) : Bool :=
  checkSharedDAG rules certificate && checkSharedDAGFresh certificate &&
    checkSharedDAGRuleFootprint rules certificate dependencies

theorem checkSharedDAGWithRuleFootprintFresh_sound
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (dependencies : List RuleDependency)
    (accepted : checkSharedDAGWithRuleFootprintFresh rules certificate dependencies = true) :
    checkSharedDAG rules certificate = true ∧
      NLisp.CExpansion.disjointIntervals certificate.freshIntervals = true ∧
      (∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
          key ∈ ruleDependencyKeys dependencies) ∧
      (∀ dependency, dependency ∈ dependencies →
          (dependency.origin, dependency.rule) ∈ extractSharedDAGRuleUses certificate.entries) ∧
      (∀ dependency, dependency ∈ dependencies →
          (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
              info.macroName = dependency.macroName ∧
              info.parameterNames.length = dependency.arity) ∧
            (dependency.origin, dependency.rule) ∈ rules) := by
  simp only [checkSharedDAGWithRuleFootprintFresh, Bool.and_eq_true] at accepted
  obtain ⟨dagAndFresh, footprintAccepted⟩ := accepted
  obtain ⟨dagAccepted, freshAccepted⟩ := dagAndFresh
  have footprint := checkSharedDAGRuleFootprint_sound rules certificate
    dependencies footprintAccepted
  exact ⟨dagAccepted, (checkSharedDAGFresh_iff certificate).mp freshAccepted,
    footprint.1, footprint.2.1, footprint.2.2⟩

/-- Check a shared DAG with freshness while deriving dependency records from
its own macro rows. No producer-supplied dependency list is part of this
gate. -/
noncomputable def checkSharedDAGWithExtractedRuleFootprintFresh
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate) : Bool :=
  checkSharedDAG rules certificate && checkSharedDAGFresh certificate &&
    match extractRuleDependencyRecords (extractSharedDAGRuleUses certificate.entries) with
    | none => false
    | some dependencies => checkSharedDAGRuleFootprint rules certificate dependencies

theorem checkSharedDAGWithExtractedRuleFootprintFresh_sound
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAGWithExtractedRuleFootprintFresh rules certificate = true) :
    checkSharedDAG rules certificate = true ∧
      NLisp.CExpansion.disjointIntervals certificate.freshIntervals = true ∧
      ∃ dependencies,
        extractRuleDependencyRecords
            (extractSharedDAGRuleUses certificate.entries) = some dependencies ∧
        checkSharedDAGRuleFootprint rules certificate dependencies = true ∧
        (∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
          key ∈ ruleDependencyKeys dependencies) ∧
        (∀ dependency, dependency ∈ dependencies →
          (dependency.origin, dependency.rule) ∈ extractSharedDAGRuleUses certificate.entries) ∧
        (∀ dependency, dependency ∈ dependencies →
          (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
              info.macroName = dependency.macroName ∧
              info.parameterNames.length = dependency.arity) ∧
            (dependency.origin, dependency.rule) ∈ rules) := by
  unfold checkSharedDAGWithExtractedRuleFootprintFresh at accepted
  cases extracted : extractRuleDependencyRecords
      (extractSharedDAGRuleUses certificate.entries) with
  | none => simp [extracted] at accepted
  | some dependencies =>
      simp only [extracted, Bool.and_eq_true] at accepted
      obtain ⟨⟨dagAccepted, freshAccepted⟩, footprintAccepted⟩ := accepted
      have footprint := checkSharedDAGRuleFootprint_sound rules certificate
        dependencies footprintAccepted
      exact ⟨dagAccepted, (checkSharedDAGFresh_iff certificate).mp freshAccepted,
        dependencies, rfl, footprintAccepted, footprint.1,
        footprint.2.1, footprint.2.2⟩

/-- Combine direct DAG verification with a structurally well-formed interface
whose rule footprint is exactly the set of macro rows used by the table. -/
noncomputable def checkSharedDAGWithRuleInterface (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) (interface : BindingInterface) : Bool :=
  checkSharedDAG rules certificate &&
    checkInterfaceStructure interface &&
    checkSharedDAGRuleFootprint rules certificate interface.ruleDependencies

theorem checkSharedDAGWithRuleInterface_sound
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (interface : BindingInterface)
    (accepted : checkSharedDAGWithRuleInterface rules certificate interface = true) :
    checkSharedDAG rules certificate = true ∧
      interface.StructurallyWellFormed ∧
      (∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
          key ∈ ruleDependencyKeys interface.ruleDependencies) ∧
      (∀ dependency, dependency ∈ interface.ruleDependencies →
          (dependency.origin, dependency.rule) ∈ extractSharedDAGRuleUses certificate.entries) ∧
      (∀ dependency, dependency ∈ interface.ruleDependencies →
          (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
              info.macroName = dependency.macroName ∧
              info.parameterNames.length = dependency.arity) ∧
            (dependency.origin, dependency.rule) ∈ rules) := by
  simp only [checkSharedDAGWithRuleInterface, Bool.and_eq_true] at accepted
  obtain ⟨dagAndStructureAccepted, footprintAccepted⟩ := accepted
  obtain ⟨dagAccepted, structureAccepted⟩ := dagAndStructureAccepted
  have footprint := checkSharedDAGRuleFootprint_sound rules certificate
    interface.ruleDependencies footprintAccepted
  exact ⟨dagAccepted, checkInterfaceStructure_sound interface structureAccepted,
    footprint.1, footprint.2.1, footprint.2.2⟩

end NLisp.ProofSharing
