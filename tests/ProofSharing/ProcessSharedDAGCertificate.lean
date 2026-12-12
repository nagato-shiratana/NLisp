import NLisp.ProcessSharedDAGCertificate

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ProofSharing
  NLisp.ProcessCertificate

example (certificate : CheckedSharedExpansion) :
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
        (dependency.origin, dependency.rule) ∈ sourceRules 0 certificate.normalized :=
  reconstructed_shared_rule_dependencies certificate

#print axioms reconstructed_shared_rule_dependencies

example (certificate : CheckedSharedExpansion) :
    ∀ dependency, dependency ∈ certificate.ruleDependencies →
      ∃ info, typedRuleContractInfo? dependency.rule = some info ∧
        info.macroName = dependency.macroName ∧
        info.parameterNames.length = dependency.arity ∧
        info.holeContracts.map HoleContract.type = info.inputTypes ∧
        SequentialHoleSlotsFrom 0 (info.holeContracts.map HoleContract.slot) :=
  shared_typed_rule_hole_contracts certificate

#print axioms shared_typed_rule_hole_contracts
#print axioms TypedRuleContractInfo.holeContracts_slotsSequential

example (certificate : CheckedAutoSharedExpansion) :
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
        (dependency.origin, dependency.rule) ∈ sourceRules 0 certificate.normalized :=
  reconstructed_auto_shared_rule_dependencies certificate

#print axioms checkSharedDAGWithExtractedRuleFootprintFresh_sound
#print axioms reconstructed_auto_shared_rule_dependencies
