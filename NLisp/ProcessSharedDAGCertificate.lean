import NLisp.ProcessCertificate
import NLisp.ProofSharing.SharedInterfaceExtraction

/-! # Source certificates backed by a directly checked expansion DAG

This process-certificate boundary accepts the shared table directly. It does
not require a materialized legacy tree certificate. Freshness is checked over
all macro-step rows in the table, which is conservative when a table contains
unreferenced rows.
-/

namespace NLisp.ProcessCertificate

open NLisp.CExpansion NLisp.CBindingWalk NLisp.ProofSharing

structure CheckedSharedExpansion extends CheckedSource where
  expanded : List CMacroCopy.Tree
  annotated : List CBindingWalk.Node
  scopeFuel : Nat
  localCertificate : SharedDAGCertificate
  ruleDependencies : List RuleDependency
  localCertificate_endpoints :
    checkedSharedDAGEndpoints (CExpansion.sourceRules 0 normalized) localCertificate =
      some (.list (CExpansion.programForms normalized), .list expanded)
  localCertificate_fresh : checkSharedDAGFresh localCertificate = true
  localCertificate_ruleFootprint : checkSharedDAGRuleFootprint
    (CExpansion.sourceRules 0 normalized) localCertificate ruleDependencies = true
  same_syntax : annotated.map CBindingWalk.Node.erase = expanded
  scope_checks : ∃ sites,
    CBindingWalk.references scopeFuel annotated CBindingWalk.builtinEnvironment = some sites ∧
      ∀ site ∈ sites, CBindingWalk.Corresponds site

/-- Producer-facing process certificate that omits a rule-dependency list.
The checker derives and validates dependencies directly from the shared-DAG
macro rows. -/
structure CheckedAutoSharedExpansion extends CheckedSource where
  expanded : List CMacroCopy.Tree
  annotated : List CBindingWalk.Node
  scopeFuel : Nat
  localCertificate : SharedDAGCertificate
  localCertificate_endpoints :
    checkedSharedDAGEndpoints (CExpansion.sourceRules 0 normalized) localCertificate =
      some (.list (CExpansion.programForms normalized), .list expanded)
  localCertificate_autoFootprint : checkSharedDAGWithExtractedRuleFootprintFresh
    (CExpansion.sourceRules 0 normalized) localCertificate = true
  same_syntax : annotated.map CBindingWalk.Node.erase = expanded
  scope_checks : ∃ sites,
    CBindingWalk.references scopeFuel annotated CBindingWalk.builtinEnvironment = some sites ∧
      ∀ site ∈ sites, CBindingWalk.Corresponds site

theorem source_expands_with_scopes_shared (certificate : CheckedSharedExpansion) :
    certificate.text.toUTF8.data.data = certificate.bytes ∧
    SourceReader.readWithFuel certificate.lexFuel certificate.parseFuel certificate.text =
      some certificate.parsed ∧
    SourceReader.normalize certificate.parsed = some certificate.normalized ∧
    CExpansion.Expands (CExpansion.sourceRules 0 certificate.normalized)
      (.list (CExpansion.programForms certificate.normalized)) (.list certificate.expanded) ∧
    certificate.annotated.map CBindingWalk.Node.erase = certificate.expanded ∧
    (∃ sites, CBindingWalk.references certificate.scopeFuel certificate.annotated
        CBindingWalk.builtinEnvironment = some sites ∧
      ∀ site ∈ sites, CBindingWalk.Corresponds site) := by
  have checked := checkedSharedDAGEndpoints_sound
    (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
    (.list (CExpansion.programForms certificate.normalized)) (.list certificate.expanded)
    certificate.localCertificate_endpoints
  exact ⟨certificate.bytes_match, certificate.parses, certificate.normalizes,
    checked.2, certificate.same_syntax, certificate.scope_checks⟩

theorem source_expands_with_scopes_and_freshness_shared
    (certificate : CheckedSharedExpansion) :
    certificate.text.toUTF8.data.data = certificate.bytes ∧
    SourceReader.readWithFuel certificate.lexFuel certificate.parseFuel certificate.text =
      some certificate.parsed ∧
    SourceReader.normalize certificate.parsed = some certificate.normalized ∧
    CExpansion.Expands (CExpansion.sourceRules 0 certificate.normalized)
      (.list (CExpansion.programForms certificate.normalized)) (.list certificate.expanded) ∧
    CExpansion.disjointIntervals
      certificate.localCertificate.freshIntervals = true ∧
    certificate.annotated.map CBindingWalk.Node.erase = certificate.expanded ∧
    (∃ sites, CBindingWalk.references certificate.scopeFuel certificate.annotated
        CBindingWalk.builtinEnvironment = some sites ∧
      ∀ site ∈ sites, CBindingWalk.Corresponds site) := by
  have checked := checkedSharedDAGEndpoints_sound
    (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
    (.list (CExpansion.programForms certificate.normalized)) (.list certificate.expanded)
    certificate.localCertificate_endpoints
  have fresh := (checkSharedDAGFresh_iff certificate.localCertificate).mp
    certificate.localCertificate_fresh
  exact ⟨certificate.bytes_match, certificate.parses, certificate.normalizes,
    checked.2, fresh, certificate.same_syntax, certificate.scope_checks⟩

theorem source_expands_with_scopes_auto_shared
    (certificate : CheckedAutoSharedExpansion) :
    certificate.text.toUTF8.data.data = certificate.bytes ∧
    SourceReader.readWithFuel certificate.lexFuel certificate.parseFuel certificate.text =
      some certificate.parsed ∧
    SourceReader.normalize certificate.parsed = some certificate.normalized ∧
    CExpansion.Expands (CExpansion.sourceRules 0 certificate.normalized)
      (.list (CExpansion.programForms certificate.normalized)) (.list certificate.expanded) ∧
    certificate.annotated.map CBindingWalk.Node.erase = certificate.expanded ∧
    (∃ sites, CBindingWalk.references certificate.scopeFuel certificate.annotated
        CBindingWalk.builtinEnvironment = some sites ∧
      ∀ site ∈ sites, CBindingWalk.Corresponds site) := by
  have checked := checkedSharedDAGEndpoints_sound
    (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
    (.list (CExpansion.programForms certificate.normalized)) (.list certificate.expanded)
    certificate.localCertificate_endpoints
  exact ⟨certificate.bytes_match, certificate.parses, certificate.normalizes,
    checked.2, certificate.same_syntax, certificate.scope_checks⟩

theorem source_expands_with_scopes_and_freshness_auto_shared
    (certificate : CheckedAutoSharedExpansion) :
    certificate.text.toUTF8.data.data = certificate.bytes ∧
    SourceReader.readWithFuel certificate.lexFuel certificate.parseFuel certificate.text =
      some certificate.parsed ∧
    SourceReader.normalize certificate.parsed = some certificate.normalized ∧
    CExpansion.Expands (CExpansion.sourceRules 0 certificate.normalized)
      (.list (CExpansion.programForms certificate.normalized)) (.list certificate.expanded) ∧
    CExpansion.disjointIntervals certificate.localCertificate.freshIntervals = true ∧
    certificate.annotated.map CBindingWalk.Node.erase = certificate.expanded ∧
    (∃ sites, CBindingWalk.references certificate.scopeFuel certificate.annotated
        CBindingWalk.builtinEnvironment = some sites ∧
      ∀ site ∈ sites, CBindingWalk.Corresponds site) := by
  have checked := checkedSharedDAGEndpoints_sound
    (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
    (.list (CExpansion.programForms certificate.normalized)) (.list certificate.expanded)
    certificate.localCertificate_endpoints
  have footprint := checkSharedDAGWithExtractedRuleFootprintFresh_sound
    (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
    certificate.localCertificate_autoFootprint
  exact ⟨certificate.bytes_match, certificate.parses, certificate.normalizes,
    checked.2, footprint.2.1, certificate.same_syntax, certificate.scope_checks⟩

/-- The checked process wrapper retains the exact typed rule dependency
footprint used by the shared DAG. Every macro row is covered, no dependency
is unused, each dependency decodes as a typed rule contract with matching
name/arity, and each `(origin, rule)` pair belongs to the normalized source
rule environment. -/
def SharedRuleFootprint (certificate : CheckedSharedExpansion) : Prop :=
    (∀ key, key ∈ extractSharedDAGRuleUses certificate.localCertificate.entries →
      key ∈ ruleDependencyKeys certificate.ruleDependencies) ∧
    (∀ dependency, dependency ∈ certificate.ruleDependencies →
      (dependency.origin, dependency.rule) ∈
        extractSharedDAGRuleUses certificate.localCertificate.entries) ∧
    (∀ dependency, dependency ∈ certificate.ruleDependencies →
      (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
        info.macroName = dependency.macroName ∧
        info.parameterNames.length = dependency.arity) ∧
      (dependency.origin, dependency.rule) ∈
        CExpansion.sourceRules 0 certificate.normalized)

theorem shared_rule_footprint (certificate : CheckedSharedExpansion) :
    SharedRuleFootprint certificate :=
  checkSharedDAGRuleFootprint_sound
    (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
    certificate.ruleDependencies certificate.localCertificate_ruleFootprint

/-- Every carried rule dependency decodes back to its ordered typed input
contracts and result type. The input contracts can be represented as
zero-based `HoleContract` rows without losing their type sequence. -/
theorem shared_typed_rule_hole_contracts (certificate : CheckedSharedExpansion) :
    ∀ dependency, dependency ∈ certificate.ruleDependencies →
      ∃ info, typedRuleContractInfo? dependency.rule = some info ∧
        info.macroName = dependency.macroName ∧
        info.parameterNames.length = dependency.arity ∧
        info.holeContracts.map HoleContract.type = info.inputTypes ∧
        SequentialHoleSlotsFrom 0 (info.holeContracts.map HoleContract.slot) := by
  intro dependency member
  have checkedFootprint := checkSharedDAGRuleFootprint_sound
    (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
    certificate.ruleDependencies certificate.localCertificate_ruleFootprint
  have contractInfo := (checkedFootprint.2.2 dependency member).1
  obtain ⟨typedInfo, decoded, nameMatches, arityMatches⟩ := contractInfo
  exact ⟨typedInfo, decoded, nameMatches, arityMatches,
    typedInfo.holeContracts_types, typedInfo.holeContracts_slotsSequential⟩

/-- The validated process wrapper can reconstruct a dependency row for every
macro table row, preserving occurrence order and duplicates. Each row remains
typed and declared in the normalized source environment. -/
theorem reconstructed_shared_rule_dependencies (certificate : CheckedSharedExpansion) :
    ∃ dependencies,
      extractRuleDependencyRecords
        (extractSharedDAGRuleUses certificate.localCertificate.entries) =
          some dependencies ∧
      ruleDependencyKeys dependencies =
        extractSharedDAGRuleUses certificate.localCertificate.entries ∧
      ∀ dependency, dependency ∈ dependencies →
        (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
          info.macroName = dependency.macroName ∧
          info.parameterNames.length = dependency.arity) ∧
        (dependency.origin, dependency.rule) ∈
          CExpansion.sourceRules 0 certificate.normalized := by
  exact extractSharedDAGRuleDependencies_of_checkedFootprint
    (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
    certificate.ruleDependencies certificate.localCertificate_ruleFootprint

/-- Dependency rows are reconstructible from the new producer-facing
certificate without any producer-supplied dependency list. -/
def AutoSharedRuleFootprint (certificate : CheckedAutoSharedExpansion) : Prop :=
  ∃ dependencies,
    extractRuleDependencyRecords
        (extractSharedDAGRuleUses certificate.localCertificate.entries) =
          some dependencies ∧
    ruleDependencyKeys dependencies =
      extractSharedDAGRuleUses certificate.localCertificate.entries ∧
    ∀ dependency, dependency ∈ dependencies →
      (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
        info.macroName = dependency.macroName ∧
        info.parameterNames.length = dependency.arity) ∧
      (dependency.origin, dependency.rule) ∈
        CExpansion.sourceRules 0 certificate.normalized

theorem reconstructed_auto_shared_rule_dependencies
    (certificate : CheckedAutoSharedExpansion) :
    ∃ dependencies,
      extractRuleDependencyRecords
        (extractSharedDAGRuleUses certificate.localCertificate.entries) =
          some dependencies ∧
      ruleDependencyKeys dependencies =
        extractSharedDAGRuleUses certificate.localCertificate.entries ∧
      ∀ dependency, dependency ∈ dependencies →
        (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
          info.macroName = dependency.macroName ∧
          info.parameterNames.length = dependency.arity) ∧
        (dependency.origin, dependency.rule) ∈
          CExpansion.sourceRules 0 certificate.normalized := by
  obtain ⟨_dagAccepted, _freshAccepted, dependencies, _extracted,
      footprintAccepted, _coverage, _noUnused, _valid⟩ :=
    checkSharedDAGWithExtractedRuleFootprintFresh_sound
      (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
      certificate.localCertificate_autoFootprint
  exact extractSharedDAGRuleDependencies_of_checkedFootprint
    (CExpansion.sourceRules 0 certificate.normalized) certificate.localCertificate
    dependencies footprintAccepted

end NLisp.ProcessCertificate
