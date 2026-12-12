# Proof sharing implementation plan and audit

This document tracks the research task **“証明共有・圧縮証明書の設計、実装および形式検証”** against the current repository. It is a dependency plan, not a claim that the listed results already exist. The normative source and existing Lean semantics remain authoritative; the proposed shared certificate is an additional layer.

## Phase 0 — repository audit

### Baseline and inspected artifacts

| Area | Existing artifact and verified boundary |
| --- | --- |
| Language contract | `SPECIFICATION.md` defines NLisp 0.2, including fixed-arity typed syntax-rules macros, static origins, hygienic binders, `lambda`, parallel `let`, and `match`. `README.md` and `IMPLEMENTATION.md` describe the C17 implementation and verifier behavior. |
| Formal/research state | `LEAN_FORMAL_SPECIFICATION.md` documents the Lean subset. `RESEARCH_FORMALIZATION.md` and `REMAINING_TASKS.md` explicitly distinguish proved local results from the open global freshness, non-capture, typed simulation, and complete-C claims. |
| Typed expression layer | `NLisp/TypedExpansion.lean` has intrinsically typed `Expr`, `Ren`, `Sub`, and substitution/erasure results. It has no representation of C macro-origin or token-identity metadata. |
| Existing reuse result | `NLisp/LocalCertificateReuse.lean` proves type preservation when a typed expression is transported through a typed substitution. It models hole duplication abstractly; it does not prove correspondence to `CMacroCopy`, binder identity allocation, expansion rule selection, or full derivation transport. |
| Identity/scope layer | `NLisp/ScopedSyntax.lean` uses numeric binding identities and type-indexed scopes; `NLisp/CNameResolution.lean` connects resolved names to these identities. `RESEARCH_FORMALIZATION.md` records the three identity classes modulo 3 and `freshId(k)=3k+2`. Existing scope theorems are not a general interface extractor for proof reuse. |
| Concrete copier | `NLisp/CMacroCopy.lean` defines `Atom(name, origin, token)`, `Tree`, and fuel-bounded copying. It carries source origin and token fields directly. `NLisp/MacroContractPreservation.lean` is the main, large body of conditional copier, counter, binder-token, and typed-step lemmas; theorem statements and premises must be audited individually before reuse. |
| Binder walk | `NLisp/CBindingWalk.lean` reconstructs name-resolution observations and checks reference correspondence. It is a final-tree checker; it does not itself abstract a derivation or prove generic transport. |
| Expansion relation | `NLisp/CExpansion.lean` defines finite `Expands` and root/copy transition relations. This is the baseline semantic relation to which shared certificates must connect. |
| Tree certificate | `NLisp/ExpansionCertificate.lean` defines `refl`, `congList`, `macroStep`, and `trans`; `check_sound` proves finite `Expands`. `checkStep` recomputes rule matching and copy from the concrete rule set. `checkFresh` additionally checks intervals. The format is a tree and stores concrete endpoint trees at steps. |
| Typed simulation | `NLisp/MacroStepSimulation.lean` and `NLisp/MacroContractPreservation.lean` compose typed edge evidence under explicit premises. They are not an unconditional C-edge typing theorem. `NLisp/ProcessCertificate.lean` connects source parsing, normalization, finite expansion, scope checks, and interval freshness, but explicitly does not assert end-to-end type preservation. |
| Size/cost | `NLisp/CertificateSize.lean` defines self-delimiting natural/string measures and proves bounds for its named measures. `checkWithMatchCost` and `checkFreshWithMatchCost` deliberately leave parts of `copyWithMacros` and payload comparison outside their operational cost. These bounds cannot be reused as a complete compressed-checker complexity theorem without extending the model. |
| C/Python boundary | `src/nlisp.c` assigns source/fresh identities and records macro traces. `tools/verify_lean.py` supports `auto`, `core`, `types`, `poly`, and `termination`, bundles process certificates, and has independent replay that does not invoke the C expander. It has no shared-certificate format or compression CLI. |
| Tests/examples | `tests/` and `examples/` cover the existing implementation and process-certificate workflows. No `ProofSharing` test suite or benchmark harness existed at audit start. |

The specified files plus related modules (`CNameResolution`, binder-certificate composition, macro termination/reference model, source reader, and process certificate) were inspected. `rg --files` found no pre-existing `NLisp/ProofSharing` or `PROOF_SHARING_*` artifacts at audit start.

### Baseline evidence

- `lake build` using `.tools/lean-4.8.0/bin/lake`: succeeded before proof-sharing changes (59 targets; existing linter warnings only).
- `ctest --test-dir build --output-on-failure`: 30/33 passed. `lean_bridge`, `macro_termination`, and `poly_bridge` failed because `tools/verify_lean.py` reports that the C `check_call` inference-order contract is missing. `lean_bridge` also has an axiom-audit expectation mismatch: the existing `NLisp.preservation` theorem reports `[propext]` while the test expects “does not depend on any axioms”. The current diff does not touch those files; treat these as existing baseline issues to investigate before final integration.
- After adding the focused proof-sharing test to CTest, `lake build` passed (62 targets) and `ctest --test-dir build -R lean_proof_sharing_abstraction --output-on-failure` passed (the focused test and its `lean_build` fixture: 2/2). The full CTest suite has not yet been rerun.
- After adding the exact-DAG baseline, `.tools/lean-4.8.0/bin/lake build` passed (67 targets), and `ctest --test-dir build -R 'lean_proof_sharing_' --output-on-failure` passed (the Lean build fixture plus all six proof-sharing tests: 7/7). `tests/ProofSharing/CompressedCertificate.lean` checks the template-only acceptance path and the general direct-checker soundness theorem; no complete reuse-transport test is claimed yet.
- After adding `SharedDAG`, `.tools/lean-4.8.0/bin/lake build` passed (68 targets), and the same focused CTest selection passed 8/8 including the actual `trans`-reference reuse test. `git diff --check` is clean.
- Latest verification: `.tools/lean-4.8.0/bin/lake build NLisp` passed (71 targets); `ctest --test-dir build -R '^lean_proof_sharing_' --output-on-failure` passed 11/11 including the `lean_build` fixture; `git diff --check` passed. The actual-macro family theorem shows strict encoded-bit savings for every depth ≥16, with `#print axioms` reporting `[propext, Quot.sound, Classical.choice]`. The new shared-DAG cost/result theorem agrees with the direct checker's Boolean result, and per-entry cost bounds are verified; their axiom audits inherit `[propext, Quot.sound, Classical.choice]` from current equality/certificate infrastructure.
- Latest verification: `.tools/lean-4.8.0/bin/lake build NLisp` passed (73 targets); `ctest --test-dir build -R '^lean_proof_sharing_' --output-on-failure` passed 13/13, including the `lean_build` fixture and branched reference-tree/pattern-composition examples; `git -c core.whitespace=cr-at-eol diff --check` passed because the existing CMake/Lean import files use CRLF. `copyManyWithMacros_reference_trees` and `copyPatternWithMacros_atom_environment_reference_body` have no custom axioms or sorry; both audits report `[propext, Classical.choice, Quot.sound]` through the inherited C tree equality/copier infrastructure. Existing actual-macro family bit savings and shared-DAG cost/result checks remain verified as recorded below.
- Current incremental verification after strengthening the family bridge: `.tools/lean-4.8.0/bin/lake env lean tests/ProofSharing/SharingFamilies.lean` passed; the CTest proof-sharing selection passed 11/11 including the build fixture; `git diff --check` passed. `unfold_doublingDAG_legacy_check` also reports `[propext, Quot.sound, Classical.choice]`, inherited from existing tree equality/checker infrastructure. This is family-specific evidence, not the still-open general DAG-unfolder correspondence.
- Current incremental verification after connecting the deeper macro-call profile: `.tools/lean-4.8.0/bin/lake build NLisp.ProofSharing.Instantiation`, `.tools/lean-4.8.0/bin/lake env lean tests/ProofSharing/Abstraction.lean`, and all 11 proof-sharing CTests passed; `git diff --check` passed. The profile theorem's axiom set remains `[propext, Classical.choice, Quot.sound]` from the reused existing evidence. The new nested macro-call example only verifies this syntax case and does not establish full classifier completeness.
- Current incremental verification after connecting let profile offsets to actual copied binder tokens: the Instantiation module built; `tests/ProofSharing/Abstraction.lean` passed including the concrete counter-4/token-17 example; all 11 proof-sharing CTests passed; `git diff --check` passed. `CheckedBindingSchedule.copy_token_offsets` reports `[propext, Quot.sound, Classical.choice]` through existing list/certificate equality machinery. This establishes exact let-binder token offsets for recognized source profiles, while offset paths/reference roles and other binder forms remain open.
- Current incremental verification after adding match pattern-binder offsets: `Instantiation` built, the abstraction test passed with a concrete `copyCasesWithMacros` run at counter 4 producing binder token 17 at relative offset 0, all 11 proof-sharing CTests passed, and `git diff --check` passed. The match token-schedule, interval-bound, and concrete-copy connection theorems report `[propext, Quot.sound, Classical.choice]`, inherited from existing equality/copy-profile infrastructure. This covers the recognized recursive case-source grammar; it does not extract syntax paths or binding-reference roles, and is not the general hygienic transport theorem.
- Latest verification after connecting accepted macro steps to mixed structural-copy evidence: mutually recursive success-inversion theorems `copyManyWithMacros_tree_success_structure` and `copyWithMacros_tree_success_structure` derive the structural relation and fresh-counter preservation from successful copier execution itself; no structural fuel lower bound is assumed. `checkStep_success_copy_structure` consequently needs only an accepted step and a matched-template ordinary-dispatch condition, and also returns `final = fresh` on this restricted path. The concrete accepted macro-step instance passes through the checker and copier relation. `ReferenceTree.lean` reports `[propext, Quot.sound]` for the two inversion theorems and bridge; focused Lean test passed, ProofSharing CTest passed 13/13, and CRLF-aware `git diff --check` passed. Macro-call/special-form dispatch and typed/general environment transport remain open.
- Latest incremental verification after adding root macro-call copying: `CopierCopyTree.macroCall` records the unchanged macro head identity with updated origin and the recursively copied argument relation. `copyWithMacros_macro_call_success_structure` uses the production `copyWithMacros_root_macro_call_parts` theorem plus the success-inversion theorem for ordinary argument trees; it proves counter preservation without a fuel bound. A concrete root macro call with a copied literal argument passes. The direct Lean test and full ProofSharing CTest selection passed (13/13), and CRLF-aware `git diff --check` passed. This does not yet cover macro calls nested inside their arguments or special-form dispatch, and `checkStep_success_copy_structure` still assumes its matched template takes ordinary dispatch.
- Latest incremental verification after checker integration for a macro-call template: `checkStep_success_macro_call_structure` now derives the root macro-call copier relation directly from an accepted `ExpansionCertificate.checkStep`, supplied match evidence, macro registration, non-substitution, and ordinary-safe arguments. A concrete accepted outer macro step whose copied template is a call to a second registered macro passes. Its axiom audit is `[propext, Quot.sound, Classical.choice]` (the choice dependency comes through `checkStep_sound`); no custom axioms are introduced. This is still a root dispatch case: nested macro calls inside arguments and `lambda`/`let`/`match` specialized copying are not covered. Rerun integration build and CTests for this incremental change.
- Latest verification: `copyWithMacros_macro_call_one_nested_argument` composes two actual root macro-call copies when the outer call has one inner macro-call argument and the inner call's arguments take ordinary dispatch. `checkStep_success_nested_macro_call_structure` transports this through a successfully checked tree-certificate step. The concrete fixture includes `m → (n (n z))`, with both `m` and `n` registered, and the checker-produced output agrees with the nested copier relation. Direct Lean validation passed; axiom audit for the nested bridge is `[propext, Quot.sound, Classical.choice]` via existing checker soundness. `.tools/lean-4.8.0/bin/lake build NLisp` succeeded (73 targets), ProofSharing CTest passed 13/13, and CRLF-aware `git diff --check` passed. Arbitrarily deep/multiple nested calls and special forms remain unproved.
- Latest verification: generalized from one nested call to any finite single-argument macro-call chain using `macroCallChain`/`macroCallChainOutput` and `copyWithMacros_macro_call_chain_success_structure`. For depth `d`, the theorem uses fuel `baseFuel + 2*d + 1`, derives each head's registered/non-hole dispatch from the chain assumptions, preserves head tokens, updates origins, and relates the terminal ordinary-dispatch copy. A three-head `m → n → n → z` execution fixture passes; axiom audit reports `[propext, Quot.sound, Classical.choice]`. `.tools/lean-4.8.0/bin/lake build NLisp` succeeded (73 targets), ProofSharing CTest passed 13/13, and CRLF-aware `git diff --check` passed. This is an unbounded-depth proof for linear single-argument chains, not arbitrary branching/multiple macro-call arguments or special forms.
- Latest verification: `checkStep_success_macro_call_chain_structure` connects the arbitrary-depth single-argument chain theorem to the independent tree-certificate checker. It uses an accepted `checkStep`, exact matcher evidence, per-head macro registration/non-hole conditions, terminal ordinary-dispatch safety, and the explicit `2*depth+1` fuel lower bound. The three-head chain is checked through an accepted macro-step fixture; theorem axioms are `[propext, Quot.sound, Classical.choice]`. `.tools/lean-4.8.0/bin/lake build NLisp` passed (73 targets), ProofSharing CTest passed 13/13, and CRLF-aware `git diff --check` passed. Branching call arguments and special forms remain open.
- Latest incremental verification after exercising multi-argument root calls: a checker-accepted root macro step now has a regression fixture with three arguments, including nested branching ordinary lists. It passes through `checkStep_success_macro_call_structure`; this validates the already-general list-argument path, but does not establish nested macro calls in multiple branches or special-form dispatch. Direct `ReferenceTree.lean` elaboration passed, `.tools/lean-4.8.0/bin/lake build NLisp` passed (73 targets), the ProofSharing CTest selection passed 13/13, and CRLF-aware `git -c core.whitespace=cr-at-eol diff --check` passed. General mixed-dispatch success inversion, typed transport, C/Python integration, and full T2/T3 obligations remain open.
- Latest verification: `MacroAwareCopyTreeSafe` now inductively admits arbitrary mixtures of ordinary-list congruence and registered, non-substituted macro-call dispatch. A suffix-strengthened mutual induction proves `copyWithMacros_dispatch_success_structure`: any successful copy in this subset yields `CopierCopyTree` evidence and unchanged fresh counter. `checkStep_success_dispatch_structure` carries that result from an accepted independent tree-certificate step without a fuel side condition. A concrete accepted template exercises nested calls in separate branches. Direct Lean test compilation and all 13 ProofSharing CTests passed. Both new theorems report `[propext, Quot.sound]`; no custom axiom was added. `lambda`/`let`/`match` dispatch and typed/general derivation transport remain open.
- Integration update: `MacroAwareCopyTreeSafe` and its list form convert into the existing `RecursiveMacroCopySource`/`RecursiveMacroCopySources` evidence, and `deriveRecursiveMacroCopySource_succeeds` proves executable classifier acceptance. The branching nested-call regression now verifies this classifier path alongside the accepted `checkStep` bridge. Conversion is by structural evidence construction; the classifier theorem reports `[propext, Classical.choice, Quot.sound]`, inherited from its existing source-evidence interface. This reaches automatic recursive-template classification for macro/ordinary syntax but still excludes dedicated special-form copy evidence and does not prove semantic interface compatibility.
- Latest verification: dedicated `CopierLetCopyEvidence` now records a successful C `let` decomposition, parsed/distinct binding names, copied binding list, extended rename environment, a `CounterAdvancingBindingsAt` profile, the body copy relation, and the resulting output shape. `copyWithMacros_let_dispatch_success_structure` uses the existing `copyWithMacros_let_derived_decomposition` and binding counter theorem to prove the root counter advances by the profile total; `checkStep_success_let_dispatch_structure` connects it to an accepted tree-certificate step. `CopierLetCopyEvidence.interface_offsets` connects that profile to `CheckedBindingSchedule` and generated-offset evidence. Empty-binding and one-binding examples pass; the latter places a registered macro call in the initializer, checks that copying retains the call while copying its argument, and verifies that the binder allocated at relative offset 0 from fresh counter 30 receives token 95 and its body reference is renamed to that token. This is macro-call-aware copying, not a proof that the initializer macro has been expanded at this step. After that fixture, `lake build NLisp.ProofSharing.ReferenceTree`, direct test compilation, all 13 registered `lean_proof_sharing_` CTests, and CRLF-aware `git diff --check` passed. Axiom audits report `[propext, Quot.sound, Classical.choice]` through existing decomposition/source evidence. Actual macro expansion within initializers and richer binder metadata/path extraction remain open.
- Latest verification: the one-default-case `match` dispatch now has `copyWithMacros_match_default_profiled_counter`, which reuses `MacroTermination.copyWithMacros_match_default_parts` and `copyCasesWithMacros_advancingAt_counter` to derive case output shape and total fresh-counter advance from a neutral scrutinee copy plus an existing `CounterAdvancingCasesAt` profile. `checkStep_success_match_default_profiled_counter` lifts this through accepted `checkStep` evidence and returns rule membership. A closed fixture with a literal scrutinee and empty-pattern default case passes. Both the direct test and focused module build pass; the 13 ProofSharing CTests pass, and `git -c core.whitespace=cr-at-eol diff --check` passes. Axiom audit is `[propext, Quot.sound, Classical.choice]` through existing checker soundness. This covers only the one-default-case shape with externally supplied case profile and neutral scrutinee evidence; constructor patterns, multiple cases, typed metadata extraction, and general match dispatch remain open.
- Latest incremental verification: added `copyWithMacros_match_cases_profiled_counter` and its `checkStep_success_match_cases_profiled_counter` bridge for templates with at least two cases. The proof composes existing match decomposition and `CounterAdvancingCasesAt` evidence to account for all cases and their fresh-counter usage. A concrete two-default-case fixture passes with counter 40 unchanged; theorem axiom audits are `[propext, Quot.sound, Classical.choice]` via existing checker soundness. The full focused build, direct `ReferenceTree.lean` validation, all 13 ProofSharing CTests, and CRLF-aware diff check pass. Constructor-pattern allocation and a concrete checker-accepted multi-case fixture remain unverified; so do automatic typed metadata extraction, arbitrary match dispatch shapes, and connection to general derivation transport.
- Latest incremental verification: the multi-case fixture now includes a constructor pattern binding `x`, a body reference to `x`, and a default case. The `CheckedMatchCaseSchedule` derived from those actual cases reports offset `[0]`; its copier token theorem matches the emitted token 125 (fresh counter 40, one binder), while the checker bridge accepts the corresponding macro step and returns the profiled case output/counter. Direct Lean validation, focused module build, all 13 ProofSharing CTests, axiom audit, and CRLF-aware diff check pass. This establishes one constructor-pattern binder plus default case; it does not yet cover multi-binder constructor patterns, nested pattern forms, or automatic typed metadata extraction for all supported types.
- Latest verification: arbitrary finite flat lists of captured parameter atoms now have a symbolic-fuel production `checkStep` theorem and an explicit `CExpansion.Expands` bridge (`checkStep_captured_list_body_instantiation`, `expands_captured_list_body_instantiation`). The proof retains explicit hole lookup and ordinary-dispatch premises and does not cover nested syntax or binders. The DAG structural-unfolder correspondence is now proved for the full `SharedDAGCertificate` table and agrees with legacy tree-checker acceptance (`checkSharedDAG_unfolded_legacy_check`); its audit reports `[propext, Quot.sound, Classical.choice]`. A trans-entry endpoint comparison bound now charges the encoded endpoint tree sizes (`sharedDAGEntryCheckCost_trans_le_bits_plus_endpointBits`), with the same inherited axiom set. Negative tests cover forward/missing/self references and mismatched trans endpoints. `lake build NLisp` passed and all 14 registered proof-sharing CTests passed; CRLF-aware `git diff --check` passed. General interface transport, full T1, complete cost accounting, serialized certificates, C/Python integration, and the full negative/benchmark suite remain open.
- Latest incremental verification: exercised sequential freshness composition in a concrete `let` whose first initializer is a `lambda` with a generated parameter, followed by another `let` binder. The derived schedule is `[1, 0]`, hence generated offsets `[0, 2]`; from fresh counter 30 the copier emits binder tokens 95 and 101, while the initializer lambda's parameter receives token 98 and its body reference resolves to 98. `CopierLetCopyEvidence.interface_offsets` checks the concrete outer binder token list against a well-formed interface carrying offsets `[0, 2]` and total advance 3. Direct Lean validation, focused build, all 13 ProofSharing CTests, existing axiom audit, and CRLF-aware diff check pass. This is a concrete profile/interface connection for one allocating initializer; it does not prove general type/scope metadata extraction, macro-body expansion, or whole-derivation transport.
- Latest incremental verification: the sequential-let fixture now runs `extractLetBindingMetadata` over its actual syntax, obtains typed descriptors for `x` and `z`, and materializes them with the derived profile into a structurally well-formed interface with offsets `[0, 2]` and total advance 3. The copied token sequence is then checked against that generated interface. Lean module build, direct test compilation, all 13 ProofSharing CTests, axiom audit, and CRLF-aware diff check pass. The lexical scope path is still supplied by the caller, and this fixture only exercises the `Integer` annotation; general source traversal, macro contract validation, and whole-derivation transport remain open.
- Latest incremental verification: added `materializeCheckedLetBindingInterface`, which takes a `CheckedBindingSchedule` directly and combines its `offsetProfile` with syntax-derived let metadata; its structure-soundness theorem reuses `materializeLetBindingInterface_structure_sound`. The sequential-let regression now uses this checked-schedule API. `lake build NLisp.ProofSharing.Instantiation`, direct ReferenceTree validation, full Lean build, all 13 ProofSharing CTests, axiom audit, and CRLF-aware diff check pass. This remains a checked adapter for the recognized typed-let grammar, with scope path supplied by the caller; it does not establish general derivation transport or complete interface compatibility.
- Current incremental verification after connecting let/match offsets to the interface shape: `Instantiation` builds with `checkGeneratedOffsetEvidence` and soundness theorem, plus `CheckedBindingSchedule.offset_evidence` and `CheckedMatchCaseSchedule.offset_evidence`. These state that a recorded generated-offset list and total counter advance agree with the concrete recursive copier profile. This is a checked adapter requiring the interface's descriptor list to be supplied; automatic names/types/scope paths and complete interface extraction remain open.
- The abstraction regression test now exercises both adapter theorems with concrete `offsetInterface [0] 1` records and the actual let/match profile schedules. The focused proof-sharing CTest selection passed 11/11 after this addition.
- Strengthened the offset adapter: it now also requires `checkInterfaceStructure` to accept, and `checkGeneratedOffsetEvidence_sound` derives `StructurallyWellFormed` along with exact counter-count and offset-list equality. The let/match adapter theorems take the structural-check result explicitly. `Instantiation` builds, the abstraction regression compiles, and focused CTest passes 11/11.
- Proved `relativeBindingOffsets_nodup` using a small explicit pairwise-distinct predicate, and exposed it as `CheckedBindingSchedule.offsets_distinct`. The abstraction test uses this theorem on the concrete let profile. This proves offset uniqueness for recognized let schedules; the analogous match case-list uniqueness proof, descriptor extraction, and semantic interface completeness remain open.
- Closed the corresponding match offset uniqueness proof: `matchCaseBinderOffsets_distinct` and `CheckedMatchCaseSchedule.offsets_distinct` prove distinctness across pattern binders and later cases, using the per-case counter shifts. `tests/ProofSharing/Abstraction.lean` applies it to the concrete match profile; `lake build NLisp.ProofSharing.Instantiation` and the direct abstraction compile pass. Automatic descriptor extraction and full interface semantics remain open.
- Unified let and match counter evidence in `GeneratedOffsetProfile` (offset list, counter advance, distinctness, and interval bounds). Both checked schedule types now produce this profile, and `checkGeneratedOffsetProfile` has a soundness theorem that returns structural interface validity plus exact offset/counter agreement and the profile's uniqueness/bounds. Concrete let and match regression examples exercise both adapters.
- Added negative executable interface cases for duplicate offsets, an offset outside the generated interval, a mismatched offset sequence, and an incorrect counter-advance total. These test the interface profile adapter only; they do not replace the broader T2 indistinguishability proofs or the full certificate mutation suite.
- Added `GeneratedBindingMetadata`, `materializeGeneratedBindings`, and `materializeFreshProfile`: a checked offset profile is paired positionally with name/type/scope metadata, and mismatched list lengths return `none`. Proved that successful materialization preserves the offset sequence and counter total. Concrete tests cover successful materialization and a length mismatch.
- Refactored structural checks into non-generated and generated portions. A materialized profile now proves its generated `FreshProfile` structurally well-formed; `materializeBindingInterface` installs it, and `materializeBindingInterface_structure_sound` proves whole-interface structural acceptance given the non-generated fields' structural check. A concrete let-profile test reaches actual `checkInterfaceStructure` acceptance. This is still shape/fresh-offset validation, not semantic interface compatibility or general scope-path discovery.
- Added the first syntax-driven metadata extractor for typed let bindings: `extractLetBindingMetadata` recognizes `((name Type) initializer)` rows, preserves the binder spelling, parses supported types through `MacroContractPreservation.readType`, and takes the lexical scope path from its caller. `materializeLetBindingInterface` composes extraction with profile installation; the Abstraction test proves end-to-end checker acceptance and rejects an unknown type. This covers the fixed let-row grammar only; general scope-path discovery, full match metadata, macro-expanded binder metadata, and semantic compatibility remain open.
- Added `extractMatchCaseBinderNames` for the recognized `((Constructor binder*) body)` case grammar. It returns spellings in copier/profile order, skips empty patterns, and rejects non-atomic binder syntax. A concrete `Cons x` example and malformed binder rejection compile. This name-only helper remains available for constructors outside the typed built-in cases described below.
- Extended match extraction for the typed calculus' built-in cases: `extractTypedMatchCaseMetadata` assigns `Cons` binders the element/list types from a list scrutinee, and `Some` binders the element type from an option scrutinee. It tags each case path with its case index and feeds `materializeTypedMatchBindingInterface`. Tests cover two `Cons` binders, an option mismatch rejection, and `Some` metadata; a concrete `Cons` example reaches whole-interface structural acceptance. Other constructors still need an explicit typing environment, and the grammar/type model remains limited to these typed built-ins.
- Tightened match provenance by adding `extractTypedMatchMetadataFromSources` and `materializeCheckedMatchBindingInterface`. The metadata extractor consumes the exact `RecursiveMacroCopyProfileCaseSources` stored by `CheckedMatchCaseSchedule`, rather than taking case rows independently from the offset profile. Tests confirm source-derived `Cons` metadata and end-to-end structural acceptance from that checked schedule. Unsupported patterns or a metadata/offset count mismatch fail explicitly.
- Current branch: `main`; starting worktree was clean at commit `7caae94`.
- Latest verification: added a nested-list `checkStep` origin-necessity witness: the correct copied output is accepted, changing only the inner leaf's origin is rejected, and recursively origin-erased observations are equal (`checkStep_nested_copied_origin_necessary`). `lake build NLisp.ProofSharing.InterfaceNecessity`, direct `Necessity.lean` elaboration, all 14 `lean_proof_sharing_` CTests, and CRLF-aware `git diff --check` passed. The nested checker theorem depends on `[propext, Quot.sound]` through existing tree equality decisions. This strengthens the targeted T2 witness but does not establish general interface necessity/minimality or T1.
- Latest family increment: `SharingFamilies.lean` now contains three concrete terminating branching rules and proves each production checker step plus the resulting finite expansion to a four-leaf inert tree. Full `lake build NLisp`, direct `SharingFamilies.lean` elaboration, all 14 `lean_proof_sharing_` CTests, and CRLF-aware `git diff --check` passed. The theorem audits report `[propext, Quot.sound]` from the existing production checker and tree equality. This is not a parametric exponential family and does not yet construct or size a shared DAG certificate for the terminating expansion.
- Latest integration verification: the concrete terminating `m1` case is accepted by the direct `SharedDAG` checker using two contextual references to the same checked `m0` expansion; the generic DAG/tree correspondence produces a legacy-accepted unfolded tree. Rule-footprint auto-extraction preserves exact ordered keys on successful extraction. Full `lake build NLisp`, direct rule-extraction and family Lean elaboration, all 14 proof-sharing CTests, and CRLF-aware `git diff --check` passed. The terminating DAG fixture still lacks a depth-parametric/asymptotic proof.

### Design decisions recorded from the audit

1. Keep `ExpansionCertificate.Certificate` and its checker unchanged as the tree baseline. Shared certificates will have their own syntax, checker, and unfolding semantics.
2. Keep `TypedExpansion.Expr` substitution as a reusable lemma only. A transport theorem must additionally preserve NLisp binding identities, macro origins/rule selection, fresh allocation, and the existing `CExpansion.Expands` relation.
3. Treat the C/Python producer as untrusted. The shared Lean checker must validate template summaries rather than trust serialized claims.
4. Cost claims will include all work actually performed by the shared checker. Existing partial `checkFreshWithMatchCost` bounds are not evidence for that claim.
5. Start with fixed type contracts and fixed-arity declarative rules. Reject/Unknown unsupported certificates; never silently fall back to accepting a partial proof. The existing tree workflow remains available.

## Dependency graph and completion gates

```text
Phase 0 audit
  → Phase 1 abstract bindings/syntax/instantiation
  → Phase 2 interfaces + derivation templates + extraction
  → Phase 3 T1 transport soundness
  → Phase 4 T2 distinguishability, counterexamples, minimality
  → Phase 5 DAG certificate + unfolding + direct checker + soundness
  → Phase 6 encoded bit size + complete cost model + T3 families
  → Phase 7 generator, independent CLI replay, compatibility
  → Phase 8 negative suite, benchmarks, research reports
```

Each gate requires target-module compilation, root `lake build`, relevant Lean tests, and an axiom audit for every advertised main theorem. A phase remains open if its checker only validates a supplied summary without deriving that summary from the certificate.

## Work items

### Phase 0 — audit (complete)

- [x] Inspect current normative specification, Lean semantics, certificates, cost model, C implementation, Python verifier, tests, and examples.
- [x] Record what `LocalCertificateReuse` proves and what it does not connect to.
- [x] Preserve the concrete tree certificate as a baseline rather than replacing its meaning.
- [x] Record baseline `lake build` and CTest result.

### Phase 1 — abstraction and instantiation (in progress)

- [x] Define abstract binding classes for builtin, rigid, external-slot, and generated-offset identities, preserving printed name and macro origin separately.
- [x] Define abstract atoms/trees and an explicit identity-preserving concrete-to-abstract encoding witness. This is not yet an environment-derived role classifier; that remains a required strengthening before T1.
- [x] Define a concrete instantiation carrying an injective external-slot map, fixed rigid IDs, and a relative fresh counter; prove role-residue preservation and injectivity on valid abstract bindings.
- [x] Extend per-atom witness-based abstraction to a partial whole-tree classifier, with explicit failure when a token has no valid role witness.
- [x] Prove conditional whole-tree round-trip for role-witness abstraction (`realizeAbstractTree_abstractTreeUsing`): any successful abstraction returns the original concrete tree under the same `BindingInstantiation`. The theorem requires explicit `BindingWitness` values for all encountered atoms and does not prove classifier completeness for arbitrary syntax.
- [x] Formalize the concrete generated-token schedule `3 * counter + 2`, relative offsets, interval disjointness in either allocation order, distinct-offset non-collision, and non-collision with the builtin/source residue classes; connect each element of `CMacroCopy.counterTokens` to a relative offset. The two child-interval lemmas are `disjoint_generated_intervals_either_order` and `generated_offsets_no_collision`; tests check both interval orderings.
- [x] Reuse the existing deep executable recursive profile classifier (including its match-aware pass) and prove that a returned profile's successful `copyWithMacros` run ends at `fresh + advance`.
- [x] Add a deterministic let binding-schedule extractor from recursive profile evidence and convert the schedule to relative generated-token offsets; prove offset bounds by the composed fresh advance and the `3 * counter + 2` realization equation.
- [x] Connect a recursively derived let schedule to the exact binder-token list emitted by successful `copyBindingsWithMacros`; verify a concrete run where counter 4 emits token 17 at relative offset 0.
- [x] Derive relative offsets for match pattern binders from recursive case profiles, prove every offset lies within the case fresh advance, and connect them to the exact `copyCasesWithMacros` output token sequence.
- [ ] Establish completeness for the full required fixed-arity typed macro-body grammar and derive explicit generated-binder descriptors (not just the final counter advance).
- [ ] Prove identifier-reference and binder-reference preservation, not only equality of printed names.
- [ ] State the supported boundary condition for a template: fixed macro rules/contracts and an explicit external-binding interface.

Current Lean modules: `NLisp/ProofSharing/AbstractSyntax.lean` proves exact abstract/instantiate round-trip and token-identity distinction under supplied `BindingCode` laws. `BindingInterface.lean` defines candidate boundary fields and only checks structural uniqueness/offset bounds; it is not yet a semantic interface checker. `Instantiation.lean` mirrors the `3 * counter + 2` C copier schedule and proves relative interval bounds, generated-token injectivity, disjoint intervals, and no collision with `% 3 = 0` builtin or `% 3 = 1` source tokens. Every element of the existing `CMacroCopy.counterTokens` list is shown to have a relative offset. `BindingInstantiation` now carries an injective external-slot map, fixed rigid IDs, and a fresh base; valid abstract bindings realize injectively, with residue classes separating builtins/generated IDs and an explicit disjointness condition separating external from rigid IDs. `abstractAtomUsing` accepts a concrete per-token role witness and `realizeAtom_abstractAtomUsing` proves exact atom round-trip. `abstractTreeUsing` and `abstractTreesUsing` perform partial whole-tree abstraction with explicit failure; `realizeAbstractTree_abstractTreeUsing` now proves conditional whole-tree round-trip for any successful witness-based abstraction in the same instantiation. The theorem reports `[propext, Quot.sound]`; this does not establish role-classifier completeness or transport to a different environment. `deriveCopyCounterProfile` now reuses `MacroContractPreservation.deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls`, whose profile evidence proves the final counter for successful copies. Lean examples cover an atom, a one-row match, one macro call, a nested macro call, a macro call whose argument is a match, and a match body containing a macro call. New `deriveLetBindingSchedule` and `deriveLetBindingOffsets` functions turn recognized let binding-source evidence into a concrete initializer schedule and generated-token offsets; the offsets are proved below the schedule's total fresh advance. `advancingBindingTokens_eq_relativeOffsets` proves that realizing these offsets uses the same `freshToken(k)=3*k+2` formula as the existing concrete token schedule. Crucially, `copyBindings_profiled_token_sequence` proves the concrete `copyBindingsWithMacros` output binder-token list follows the extracted schedule, and `CheckedBindingSchedule.copy_token_offsets` connects that actual output to the relative offsets. A concrete copier example verifies the generated binder token 17 equals offset 0 from base counter 4. Axiom audits report `[propext, Classical.choice, Quot.sound]` through existing list/certificate equality machinery. This is still partial: offsets currently describe let and match-pattern binders only, not full syntax-path/reference descriptors; classifier completeness for the required grammar and cross-environment transport remain open. These results are Phase 1 foundations, not evidence for derivation transport or T1.

The follow-up `BindingInstantiation.realize_eq_iff_of_valid` and `abstractAtomUsing_binding_eq_iff` results now strengthen the identity argument: for two valid bindings in one instantiation, equality of their realized token IDs is equivalent to equality of the abstract binding references. With explicit witnesses for two concrete atoms, abstract-reference equality is equivalent to equality of the original token IDs. This specifically rules out same-spelling conflation at the token-identity layer; both new theorem audits report only `[propext]`. The Abstraction source test passes. This is not yet binder/reference preservation in syntax: it does not establish lexical resolution, declaration-to-use correspondence, path-sensitive visibility, or cross-instantiation renaming.

The match-binder extension reuses `RecursiveMacroCopyProfileCaseSources.tokenSchedule`. `matchCaseBinderOffsets` composes parameter offsets across cases while shifting later cases by the body advances; `matchCaseBinderOffsets_lt_total` proves interval bounds, and `CheckedMatchCaseSchedule.copy_token_offsets` connects the offsets to the actual `copyCasesWithMacros` output. `tests/ProofSharing/Abstraction.lean` checks a concrete match case where counter 4 emits token 17 at offset 0. This still omits binder syntax paths and binding-reference roles, and it does not cover every possible case body/profile grammar.

The supported typed-match path now also extracts binder names and types from the same checked recursive case-source evidence held by `CheckedMatchCaseSchedule`. For the currently recognized `Cons`/`Some` patterns, `extractTypedMatchMetadataFromSources_length` and `CheckedMatchCaseSchedule.typedMetadata_length` prove that successful metadata extraction yields exactly as many descriptors as generated offsets. `materializeGeneratedBindings_complete` and `materializeCheckedMatchBindingInterface_complete` then show that the interface builder succeeds for every such successful extraction; the structural checker accepts the result. Unknown shapes/types still fail explicitly. This closes a mismatch/failure gap for these supported patterns only; it does not prove semantic interface compatibility, general pattern typing, or T1 transport.

`materializedCheckedMatch_binders_match_copied_tokens` now composes those results with `CheckedMatchCaseSchedule.copy_token_offsets`: if the typed metadata materializes and C `copyCasesWithMacros` succeeds, the interface binder offset sequence is exactly the checked profile offset sequence, and the concrete copied token sequence is exactly that interface binder sequence realized at the invocation's fresh base. The theorem is tested and its axiom audit reports `[propext, Quot.sound, Classical.choice]` through the existing C profile/tree machinery. This connects allocation order to metadata order, but does not yet prove that body identifier occurrences resolve to those binders.

### Phase 2 — interfaces and derivation templates

- [ ] Define `BindingInterface` from derivation dependencies: rule identities/selection, hole contracts, external slots, rigid origins/bindings, generated interval profile, visibility, and typed input/output boundary.
- [x] Extract the exact `(origin, rule)` footprint from every macro step in an existing checked tree certificate; prove every derivation use is included and every extracted dependency is declared in the checked rule environment (`InterfaceExtraction`).
- [x] Prove the extracted footprint preserves multiplicity exactly: its list length equals the number of macro-step constructors in the tree derivation (`extractRuleDependencies_length`). Repeated rule uses are therefore not silently collapsed into a set. Full binding/hole/type interface extraction remains open.
- [x] Add the executable rule-only interface projection checker `checkRuleDependencyFootprint`. It requires the declared ordered `(origin, rule)` records to equal the certificate's extracted footprint exactly, validates each macro name/arity against the retained rule tree, and checks each rule is in the environment. Soundness and completeness for this restricted rule projection are proved and tested; their axiom audits are `[propext, Quot.sound]`. It does not validate binding identities, hole types, freshness, visibility, or input/output type contracts.
- [x] Add `extractCertificateRuleDependencies`, which automatically reconstructs ordered rule records from the certificate footprint and derives name/arity from each retained rule AST. `extractRuleDependencyRecords_keys` proves that successful extraction preserves the exact `(origin, rule)` sequence (including multiplicity); its audit reports `[propext]`. A checked-certificate theorem establishing extraction succeeds for all accepted certificates remains open.
- [x] Add an executable, fuel-bounded structural traversal of abstract binding references from rule bodies, endpoints, list contexts, and composed subderivations; project external slots, rigid identities, generated offsets, and builtin identities (`TemplateFootprint`). Prove that every syntactic binding occurrence is present whenever extraction succeeds; the external-slot projection inherits this coverage theorem. It returns `none` on budget exhaustion rather than silently truncating. Nested examples exercise all four classes and exhaustion. Traversal axiom audits report `[propext]`; occurrence coverage reports `[propext, Quot.sound]`. No `Classical.choice`, custom axiom, or `sorry` is involved.
- [ ] Extend the rule footprint into complete `extractInterface` evidence for holes, bindings, origins, visibility, generated binders, and type boundaries; do not accept an unchecked claimed dependency list.
- [ ] Implement interface composition/`mergeInterface` and an executable `checkInterface`.
- [x] Define an abstract multi-step `DerivationTemplate` mirroring all existing `Certificate` constructors and abstract every syntax payload using one `BindingCode` (`ProofSharing.DerivationTemplate`).
- [x] Define the abstract counterpart of `CExpansion.holeEntries`/`matchRule` and prove `matchRule_instantiation`: rule-shape dispatch, macro-head selection, hole extraction, and selected template commute with identity instantiation. This is a local rule/hole transport lemma (`ProofSharing.RuleTransport`); it does not transport `copyWithMacros`, fresh counters, or complete derivations.
- [x] Derive `matchRule_success_cross_instantiations`: two identity realizations of the same abstract call and rule agree on whether matching succeeds. Hole values and template token identities are transported separately by `matchRule_instantiation`; this theorem does not assert they are numerically equal across environments.
- [x] Prove `checkStep_literal_body_instantiation` and `checkStep_literal_body_cross_instantiations`: an actual production `ExpansionCertificate.checkStep` accepts the same abstract zero-argument macro rule under any two `BindingCode` realizations when its body is one non-hole literal atom and the expected output is the realized atom with updated origin. This transports a concrete finite macro step through the existing literal-copy lemma. It is a restricted T1 case: it has no holes, binders, nested syntax, or symbolic variation of fuel/counters, and does not establish whole-derivation transport.
- [x] Extend the single-step case to one captured external argument with `checkStep_hole_body_instantiation` and `checkStep_hole_body_cross_instantiations`. The macro rule binds one named parameter, the input supplies an abstract `.external 0` atom, and the body consists of that parameter. `matchRule` extracts the corresponding concrete hole and the existing `CMacroCopy.hole_keeps_argument` fact proves the copier result under each binding realization. The production `checkStep` accepts both concrete steps. This is still a one-parameter atom-body case with fixed counters; it does not establish nested hole substitution or arbitrary body transport.
- [x] Connect the accepted one-parameter result to the existing semantic relation: `expands_hole_body_instantiation` applies `ExpansionCertificate.checkStep_sound` and constructs `CExpansion.Expands.macroStep`; `expands_hole_body_under_two_instantiations` supplies the corresponding finite semantic derivation in each environment. This is the concrete semantic endpoint of the restricted example, not the general `derivation_transport_sound` theorem.
- [x] Prove symbolic-fuel copying for arbitrary finite lists of hole-resolved atoms (`copyManyWithMacros_hole_atom_pairs`). Fuel is explicit: copying `n` siblings requires `n + 1 ≤ fuel`, matching the production copier's one-level decrease at each sibling and its final empty-tail case. Use the lemma to prove `checkStep_two_hole_body_instantiation` for a macro whose body is a two-element list containing distinct external slots, then connect acceptance to `CExpansion.Expands` and prove the corresponding step in any two `BindingCode` realizations. This covers only atom-list hole bodies with no nested sublists, literal atoms, or generated binders; it is a symbolic-fuel slice rather than the general recursive copier transport theorem.
- [x] Generalize the production checker/semantic bridge to any finite body list of captured parameter atoms (`checkStep_captured_list_body_instantiation`, `expands_captured_list_body_instantiation`). The proof states the actual hole-lookup obligations and ordinary-list dispatch guard, uses fuel `n + 2` for `n` body references, and proves the accepted step belongs to `CExpansion.Expands`. This remains limited to a flat list of hole references: it does not transport nested trees, literal/generated atoms, binders, or arbitrary derivation templates. The axiom audit reports `[propext, Quot.sound, Classical.choice]` via existing checker/copier infrastructure.
- [x] Prove `copyWithMacros_hole_atom_instantiation`: when the transported hole table contains the instantiated argument, the actual C copier copies a captured template atom to that argument and leaves the counter unchanged. This connects matcher-produced hole transport to copier behavior for one atom; no recursive congruence/macro-call transport has been established.
- [x] Reuse `MacroContractPreservation.copyWithMacros_literal_fuel_renames` to prove `copyWithMacros_literal_atom_instantiation`: an atom absent from the transported holes and rename environment keeps its instantiated token identity during literal copy, while its origin is updated to the active macro origin. This supports free/literal atom transport, but still does not cover binders or recursive body copying.
- [x] Prove `binder_success_generated_offset_zero` from `CMacroCopy.binder_success_counter`: every successful single binder advances the counter by one and emits exactly `instantiateGeneratedToken fresh 0`. Two-binder sequence evidence is now covered below; arbitrary binder lists, scope, and general generated-reference transport remain open.
- [x] Prove `copyWithMacros_renamed_atom_identity`: when a body reference's spelling resolves in the actual copier rename environment, copying returns the stored renamed token, preserves the reference origin, and consumes no counter. This establishes the local lookup-to-reference behavior; the remaining gap is to connect the checked binder schedule and extracted metadata to entries in that environment for arbitrary nested bodies.
- [x] Close the singleton pattern case with `binder_success_records_rename` and `copyPatternWithMacros_singleton_lookup_offset`: successful copying of one atom binder records its generated atom under the source spelling, makes that entry retrievable from the final rename environment, and assigns exactly relative offset zero. The two-binder case below also establishes ordering and lookup under distinct names; arbitrary-length shadowing/order, nested scope paths, and full case-body traversal remain open.
- [x] Compose the previous result with actual atom copying in `copyPatternWithMacros_singleton_body_reference`: when the one-atom body reference has the binder's spelling, copying it returns the emitted binder token and preserves the reference origin. This proves the supported singleton pattern/reference case under explicit successful binder evidence; nested compound bodies and general match-copy decomposition remain open.
- [x] Prove `copyWithMacros_singleton_list_renamed_reference`: a renamed body reference survives one ordinary list-congruence layer with the binder token and origin preserved. The proof uses `counterNeutralListHead` and `copyNeutralList_uses_copyMany`; it assumes the head is not a macro/dispatch form. Arbitrary nested bodies, successful `let`/`match` copying, and automatic profile extraction are still open.
- [x] Generalize the previous lemma to `copyManyWithMacros_renamed_references` and `copyWithMacros_renamed_reference_list`: any flat list of atom references is copied sequentially with stable fresh counter, and each emitted reference uses its corresponding rename-environment atom while retaining its own origin. The outer list theorem requires the actual `counterNeutralListHead` guard to select ordinary list copying. This still does not cover nested list elements, fresh binder schedule extraction, successful `let`/`match` dispatch, or arbitrary `copyPatternWithMacros`/`copyBindingsWithMacros` composition.
- [x] Connect a successful singleton pattern binder to a flat body list in `copyPatternWithMacros_singleton_body_reference_list`: any number of references with the binder's spelling resolve through the produced rename environment to that binder's generated token; individual origins are preserved and the reference copy consumes no additional fresh IDs. The list must satisfy the real counter-neutral dispatch guard. Arbitrary binder counts, arbitrary branching bodies, and end-to-end match-case copying remain open.
- [x] Extend that result by one recursive syntax layer in `copyWithMacros_nested_renamed_reference_list` and `copyPatternWithMacros_singleton_nested_body_reference_list`: an outer list containing the flat reference list is copied through its own `copyMany`, then through the inner list copier, preserving the binder token and per-reference origin. The arbitrary-depth theorem follows next; arbitrary branching trees and full match-case copying remain open.
- [x] Generalize the unary nested-list case to arbitrary depth in `copyWithMacros_nested_reference_depth` and `copyPatternWithMacros_singleton_nested_body_reference_depth`. For any depth, a body consisting of a flat atom-reference list wrapped in singleton lists preserves the selected rename atoms, origins, and fresh counter; the required fuel is `references.length + 2 + 2 * depth`. The innermost flat list must satisfy the production dispatch guard. This does not cover branching arbitrary syntax trees or mixed literals/holes/macro calls.
- [x] Add successor-fuel sequential decomposition and assembly lemmas for real pattern copying (`copyPatternWithMacros_cons_parts_succ`, `copyPatternWithMacros_cons_build_succ`). Each step exposes its concrete `binder` result and passes the returned rename environment and counter to the tail copy.
- [x] Prove `copyPatternWithMacros_atom_environment` for atom-only patterns of any length: successful copying produces only atom outputs, advances by the source count, and leaves exactly the reverse-order generated rename entries ahead of the incoming environment. Add `lookup_patternBinderRenamePairs_eq`, `patternBinderRenamePairs_lookup_none_of_absent`, and `copyPatternWithMacros_atom_environment_lookup`: under distinct source names, the actual successful copy's final environment lookup follows source/copy positional lookup and falls through to the incoming environment when no source name matches. `ReferenceTree.copyManyWithMacros_reference_trees` handles arbitrary finite branching trees whose atoms all resolve through the rename environment and whose lists all select the ordinary dispatch branch; it returns a structural input/output relation with linear-in-constructor-count fuel. `copyPatternWithMacros_atom_environment_reference_body` composes this arbitrary branching traversal with any successful atom-only pattern copy, when all body atom names occur in the pattern. `copyManyWithMacros_tree_structure` generalizes to rename, hole substitution, and literal-origin update in production priority order. The mutually recursive success-inversion theorems derive this relation and fresh-counter preservation from successful copy execution without a fuel lower-bound premise. `copyWithMacros_macro_call_success_structure` covers a root macro call whose arguments satisfy the ordinary-tree condition, preserving its head token while updating origin and relating copied arguments. `checkStep_success_copy_structure` connects accepted macro steps under ordinary dispatch; `checkStep_success_macro_call_structure` connects an accepted step whose matched template root is a registered, unsubstituted macro call. Tests cover mixed atoms, root macro calls, and accepted ordinary/macro-call checker paths. Nested macro calls inside arguments, special-form dispatch, generated references across nested scopes, and complete let/match body traversal remain open.
- [x] Prove `copyPatternWithMacros_two_binder_lookup` and `copyPatternWithMacros_two_binder_nested_body_depth`: two distinct actual pattern binders are both present in the final rename environment at offsets 0 and 1, and any-depth unary nested-list body references to either spelling resolve to the correct generated atom. This remains limited to exactly two binders and the stated neutral nested-list body grammar; arbitrary pattern lengths, branching syntax, shadowing duplicates, and full match-copy integration remain open.
- [x] Reuse `copyPatternWithMacros_token_sequence` and `counterTokens_eq_relativeOffsets` to prove `copyPatternWithMacros_profile_offsets`: any successful fixed pattern copy emits the full sequential relative offset list, regardless of binder spellings. This gives the match-pattern allocation schedule directly; it does not yet describe binder scope paths or occurrences in the case body.
- [x] Abstract and instantiate the complete rule environment using the same `BindingCode`; prove rule-environment round-trip.
- [x] Prove preservation of the existing tree-certificate check result when both a concrete certificate and its rule environment are abstracted and instantiated.
- [x] Add a freshness-aware exact-template checker `checkTemplateFresh`; its soundness returns both `Expands` and pairwise-disjoint recorded fresh intervals by reusing `ExpansionCertificate.checkFresh_sound_with_intervals`. This is still tied to one exact instantiation and does not prove binder-level non-capture or cross-environment transport.
- [x] Prove `checkTemplateFresh_implies_checkTemplate`: the stricter checker’s acceptance implies acceptance by the ordinary direct template checker. This records the projection from global interval-gated checking to the existing local derivation checker; it does not establish transport or binder-level freshness.
- [x] Define `MacroFreeWellFormed` using abstract endpoint equality at each trans node, and prove `checkTemplateFresh_macroFree`: a macro-free structural derivation with abstractly joined endpoints checks under every `BindingCode`, with an empty fresh-interval profile. The new `macroFreeWellFormed_endpoints_eq` and `macroFreeWellFormed_realized_endpoints_eq` show this class can only express identity derivations: its accepted endpoints are equal under every instantiation. It therefore does not provide nontrivial expansion transport; macro steps and binder transport remain uncovered.
- [ ] Prove transport to arbitrary compatible rule/binding environments; current theorem covers only the exact abstract/instantiate round trip.
- [x] Add `checkTemplateDirect`, which traverses the template constructors directly and checks transitivity against direct template endpoints without constructing an `ExpansionCertificate`; prove its Boolean result agrees with the existing checker on the instantiated certificate.
- [ ] Add backward template references and verified summaries so a body is checked once and subsequent uses consume a validated summary.
- [ ] Prove extraction covers all used bindings/rules and interface composition preserves child boundaries.

`DerivationTemplate`'s current theorem audit reports `[propext, Quot.sound]`, inherited through the existing concrete tree checker and its noncomputable tree equality. The abstraction/instantiation correspondence itself also reports these dependencies because the certificate-check round trip is in the same module audit. No custom axiom or `sorry` was introduced; eliminating or explicitly accepting these standard axiom dependencies remains part of the trust audit.

The extracted rule-footprint coverage theorem reports `[propext, Quot.sound]` because its checked-environment result invokes the existing `ExpansionCertificate.checkStep_sound`; the pure traversal-membership theorem reports `[propext]`. These results cover only exact `(origin, rule)` payloads and do not establish semantic compatibility of transported rules.

### Phase 3 — T1 transport soundness

- [x] Lift the production arbitrary-branching neutral-tree copier theorem to abstract trees (`AbstractCopierTransport.copyWithMacros_empty_environments_abstract_tree`, plus the list form). Under an arbitrary `BindingCode`, empty hole/rename environments, the actual `NeutralCopyTreeSafe` dispatch condition, and explicit `referenceTreeFuel`, copying exactly recursively updates atom origins and preserves the fresh counter. This handles nested and branching ordinary literal trees, but excludes substitutions, macro-call/special-form dispatch, generated binders, and full derivation transport.
- [x] Add `copyWithMacros_renamed_atom_binding_witness`: if a concrete rename entry agrees in spelling and token with a concrete atom that has a `BindingWitness`, production copying preserves that exact `abstractAtomUsing` binding after `realizeAtom`. The axiom audit is `[propext, Quot.sound]`, inherited from equality and the existing copier. This is an operational binding/reference bridge under an explicit lookup and identity-match premise; it does not infer the premise for arbitrary nested binder scopes, copied parameters, or source-template references.
- [x] Generalize this to `copyWithMacros_renamed_reference_realizes_binding`, where the source occurrence may have a different original token and the realized abstract atom carries the renamed binder's internal name, the source occurrence's origin, and the binding realized by the rename target. `copyPatternWithMacros_singleton_body_reference_realizes_generated` composes it with a successful singleton pattern copy: any same-spelled body reference, regardless of its original token, copies as `.generated 0` at the invocation's fresh base. The general rename lemma audits to `[propext, Quot.sound]`; the singleton binder composition inherits `[propext, Classical.choice, Quot.sound]`. This proves the singleton lexical bridge, not general nested-scope lookup or arbitrary binder-list transport.
- [x] Generalize singleton binder/reference transport to arbitrary finite atom-only patterns. `patternBinderCopyLookup_token_offset` connects positional name lookup with the `counterTokens` allocation sequence; `copyPatternWithMacros_atom_environment_generated_lookup` connects that result to the successful production pattern-copy environment; `copyPatternWithMacros_atom_environment_reference_realizes_generated` proves that any reference whose spelling occurs in a distinct-name pattern resolves to its corresponding `.generated offset` under a fresh-base-matched `BindingInstantiation`, regardless of its original token. All are tested and axiom-audited; dependencies are inherited `[propext, Quot.sound, Classical.choice]` for the environment/profile path. This still excludes compound patterns, duplicate-name shadowing, recursively nested binder scopes, and whole `let`/`match` derivation transport.
- [x] Generalize the let binder/name/offset connection to arbitrary finite atom-name binding rows. `copyBindingsWithMacros_atom_environment` proves that successful production copying leaves exactly the emitted binders' rename pairs, in stack order, over the initial environment. `copyBindingsWithMacros_atom_environment_generated_lookup` composes this with `CheckedBindingSchedule.copy_token_offsets`: for any distinct atom binder names in the rows, a lookup in the actual final rename environment returns the emitted atom at the corresponding non-contiguous schedule offset, and that offset is below the total fresh advance. Initializers may themselves allocate binders. Axiom audits are `[propext, Quot.sound]` for the environment theorem and `[propext, Quot.sound, Classical.choice]` for the schedule-to-offset theorem (the latter inherits existing checked-profile machinery). The test uses a two-binding let whose first lambda initializer advances the counter; it verifies `x → offset 0/token 95` and `z → offset 2/token 101`. This covers atom-name rows with a checked schedule and distinct names; compound binder syntax, shadowing, typing preservation, and whole derivation transport remain open.
- [x] Extend the downstream abstract copier bridge to captured abstract holes while keeping renames empty: `copyWithMacros_abstract_external_holes_tree_structure` and its list form accept arbitrary abstract hole tables, use one `BindingCode` for body and captures, and return the production `CopierCopyTree`/`CopierCopyTrees` derivation. That structural derivation carries the exact per-atom rename miss, hole lookup success, or literal fallback evidence; each theorem requires the production ordinary-dispatch and fuel conditions. This does not transport generated binders or prove arbitrary complete derivation transport. Its axiom audit is `[propext, Classical.choice, Quot.sound]` through the pre-existing structural copier relation.
- [x] Prove `copyOutputWithHoles_commutes_instantiation`: on arbitrary branching abstract bodies with captured named holes and no rename environment, the exact production ordinary-copy output is the realization of one abstract copying function. Hole lookup commutes with instantiating the hole table, hole payloads retain their abstract binding identity, and literal atoms receive the same macro-origin update. The theorem's axiom audit is `[propext]`. This strengthens the symbolic copying slice across arbitrary `BindingCode` realizations, but requires the real concrete body to satisfy `NeutralCopyTreeSafe`; it excludes rename hits, special-form/macro dispatch, generated binders, and whole derivation/composition transport.
- [x] Compose that correspondence with the actual `copyWithMacros` result as `copyWithMacros_abstract_external_holes_instantiates`: for every ordinary-dispatch-safe instantiation, the production copier returns exactly the instantiated abstract copy result with the same fresh counter. This provides a concrete copier endpoint for a later `Expands` macro-step transport theorem; it still does not handle binders, recursive macro/special-form dispatch, or symbolic transport of the dispatch/fuel premises.
- [x] Extend the captured-hole copier correspondence to recursively nested registered macro calls under `MacroAwareCopyTreeSafe`. From any successful production `copyWithMacros` run with empty renames, `copyWithMacros_abstract_external_holes_macroaware_instantiates_of_success` proves that the emitted concrete result is the instantiated abstract hole-copy result. A regression exercises a registered `m` call whose argument is the captured external slot `x`; module build and the direct Abstraction test pass, with inherited `[propext, Quot.sound]`. The theorem assumes successful execution and does not expand the nested macro call or cover special forms, binders, or general derivation composition.
- [x] Compose the macro-aware copy result with the independent production tree-step checker as `checkStep_success_macroaware_abstract_output`: accepted `checkStep` evidence and a matched macro-aware-safe abstract template yield the selected rule membership, exact instantiated abstract copy output, and unchanged fresh counter. This closes the checker-to-copy output bridge for this binder-free macro-call dispatch slice; it still assumes checker acceptance and does not prove arbitrary compatible-environment acceptance or whole-derivation transport.
- [x] Connect that accepted macro-aware step to `CExpansion.Expands` as `expands_checkStep_success_macroaware_abstract_output`, preserving the production matched holes/copier evidence and replacing the concrete endpoint by the proved abstract output realization. This verifies the semantic endpoint for a single accepted checker step; arbitrary derivation composition and generated-binder/freshness typing obligations remain open.
- [x] Lift the arbitrary-body copy correspondence through actual `ExpansionCertificate.checkStep` for a binder-free zero-argument literal macro: `checkStep_literal_tree_instantiation` proves that rule matching and the production copier accept the instantiated symbolic output for any branching body satisfying `NeutralCopyTreeSafe` and the explicit fuel bound. The body may contain captured-hole-free nested ordinary lists; all list dispatch must remain in the supported ordinary branch. Axiom audit: `[propext, Quot.sound, Classical.choice]` via checker/copy success infrastructure. This is a complete one-step checker case, not full `Expands` derivation transport; holes, binders, recursive macro expansion, special forms, and cross-environment symbolic fuel remain open.
- [x] Extend that one-step result to a single captured argument with `checkStep_hole_tree_instantiation`: the actual matcher builds the parameter-to-argument hole table, and the production copier accepts the instantiation of `copyAbstractOutputWithHoles` for arbitrary branching bodies. The body still requires ordinary-dispatch safety and sufficient fuel; captures are substituted structurally and are not recursively expanded. Axiom dependencies remain `[propext, Quot.sound, Classical.choice]`. This proves one rule/match/copy step with substitution, but not parameter identity allocation, generated binder transport, nested macro expansion, or composition across multiple steps.
- [x] Generalize the checker-level substitution case to arbitrary fixed arity with `checkStep_parameters_tree_instantiation`: for any parameter and argument lists whose abstract `abstractHoleEntries` walk succeeds, the concrete production matcher returns exactly that instantiated hole table, and `checkStep` accepts the instantiated abstract-copy result. This retains the arbitrary branching body, ordinary-dispatch safety, and fuel premises; it does not itself model typing contracts or generated lexical binders. Axiom audit: `[propext, Quot.sound, Classical.choice]`.
- [x] Connect the arbitrary-arity accepted macro step to the core semantic relation with `expands_parameters_tree_instantiation`. It calls `ExpansionCertificate.checkStep_sound` and constructs `CExpansion.Expands.macroStep`, exposing concrete rule membership, matched holes, and the exact production copier result. Axiom dependencies remain `[propext, Quot.sound, Classical.choice]`. This closes the checker-to-semantics connection for the restricted one-step path; full derivation, typing, freshness, and generated-binder transport remain open.
- [x] Extend the exact result theorem to sibling sequences as `copyManyWithMacros_abstract_external_holes_instantiates`; for arbitrary finite abstract body lists with a safe ordinary dispatch and sufficient production list fuel, the actual sibling copier returns the map of instantiated abstract copy results and preserves the initial fresh counter. This is not yet a macro-step theorem because the rule matcher, recursive dispatch, and binder renaming are outside this supported boundary.
- [ ] Define `ValidDerivation` by the existing expansion relation, with separate freshness, binding-origin, non-capture, and typing obligations.
- [ ] Prove rule, binding, origin, substitution, freshness, type, congruence, transitivity, and composition transport.
- [ ] Prove expansion/instantiation commutation under the chosen conservative compatibility conditions.
- [ ] Prove `derivation_transport_sound` without rechecking the template body per instantiation; audit its axioms.
- [ ] Connect the result to `CExpansion.Expands` and make the C-copy correspondence premises explicit.

T1 scope-check extension (2026-12-12): the generated-pattern typed-reference
bridge now accepts an arbitrary outer `ScopedSyntax.Scope` tail and checks a
reference through the generated binder at the head. The regression uses a
nonempty outer binding of another type, so the result is not restricted to a
singleton context. A new `valid_cons_of_identity_not_mem` theorem shows that
a fresh head identity extends a valid tail scope; `generatedHeadScope_valid`
connects this to the generated-token schedule. More specifically,
`instantiateGeneratedToken_gt_baseFresh` proves each generated token is above
the base fresh token, and `generatedHeadScope_valid_of_bounded_tail` derives
the no-collision premise from a bound on every identity in the outer scope.
`generatedHeadScope_valid_of_encoded_counter_bound` accepts the existing
`ScopeIdentitiesBelowEncodedCounter` invariant directly, connecting this result
to the scope/counter relation used by checker-driven C steps.
`generatedHeadScope_valid_of_scopeCounterStateRelation` now consumes the full
`ScopeCounterStateRelation` plus the C/typed counter equality and derives this
scope bound internally. `copyPatternWithMacros_typed_scope_reference_state_valid`
composes that state relation with the successful production pattern copy and
typed reference check, returning the copier's binder/offset, copied reference,
typed-use acceptance, and validity of the concrete scope headed by that token.
`copyPatternWithMacros_typed_scope_reference_abstracted` adds a `BindingCode`
whose generated-role realization agrees with the invocation instantiation; it
also proves that the copied atom abstracts to precisely `.generated offset`.
A generic regression invokes this theorem for any `BindingCode` satisfying
that compatibility premise.
The regression checks generated token 17 against outer identity 42 and checks
the bounded-tail path at base 4. A second regression constructs an actual
`ScopeCounterStateRelation` at C fresh counter 4, with outer identity 12 and a
typed integer machine state; the composed copy theorem accepts the generated
reference and returns the concrete valid scope. The target module build,
direct test, and focused CTest pass; the latest run passed 2/2 with the cached
`lean_build` fixture in 1.00 second and the focused test in 2.94 seconds. The
structural validity lemma audit is `[propext, Quot.sound]`; the generated-token bound and
scope/counter adapter audits are `[propext, Quot.sound, Classical.choice]`
through existing token arithmetic; both composed copied-reference theorems
have the same axiom set. The two transport theorem audits remain
`[propext, Quot.sound, Classical.choice]`. General derivation-derived
freshness premises, nested binder-path extraction, and complete T1 transport
remain open.

### Phase 4 — T2 necessity and minimality

- [x] Define an atom-level reuse request, an identity-preserving validity judgment, and an observation that omits only the C atom's numeric token identity; define checker soundness/completeness independently of checker acceptance.
- [x] Prove the generic indistinguishability theorem and a concrete, axiom-free atom identity witness (`InterfaceNecessity.indistinguishable_implies_no_checker`, `binding_identity_necessary_for_atom_observation`). This is limited to atom identity under that stated observation; it is not a result about the complete template/environment observation model or other interface fields.
- [x] Characterize abstract observation sufficiency exactly: a sound-and-complete Boolean checker exists iff validity is constant on every observation fiber (`observation_checker_exists_iff_consistent`). The converse constructs a noncomputable checker by choosing a representative from each fiber, so it is a mathematical characterization, not an executable implementation. Every existing good/bad witness refutes consistency for its stated observation; complete-interface sufficiency and minimality remain open.
- [x] Connect the production tree-certificate composition-boundary witness to the exact criterion: omitting endpoint token identity merges two individually accepted reflexive children while the `trans` certificate is rejected. `trans_boundary_not_observation_consistent` refutes consistency directly, and `trans_boundary_checker_criterion_false` derives nonexistence of any sound-and-complete observer-only Boolean checker from `observation_checker_exists_iff_consistent`. This is for the fixed composition observation and does not establish complete-interface sufficiency/minimality.
- [x] Add a second mechanically checked freshness witness: the same generated token is fresh in one destination scope and collides in another when the scope is omitted from the observation (`freshness_scope_necessary_for_token_observation`). This is a token-level scope-membership judgment, not yet a full NLisp derivation/template counterexample.
- The freshness witness now uses actual `ScopedSyntax.Scope` values and requires `ScopedSyntax.Valid`. Both destination scopes are valid singleton scopes; the good scope contains identity 16 and the bad scope identity 17. The candidate is `freshToken 5 = 3 * 5 + 2`, and `freshGeneratedRequest_matches_binder_output` computes the actual `CMacroCopy.binder` call at counter 4 to produce counter 5 and token 17. Axiom audits report `[propext]` through the existing scope/binder computation. `Instantiation.counterToken_has_relative_offset` also connects scheduled tokens to `CMacroCopy.counterTokens`; general composition into a full macro expansion derivation remains open.
- [x] Add a rule-selection witness retaining an abstract active-origin projection, the concrete rule AST, and input while omitting the selected origin. Its validity uses the existing `CExpansion.matchRule`; the selected origin is checked against the projection. `rule_origin_necessary_for_selection_observation` is axiom-free. Define `ruleOriginProjection` from the actual `(origin, rule)` list used by `checkStep`, prove `ruleOriginProjection_spec`, and instantiate the good/bad pair and impossibility theorem with a one-rule environment. The concrete theorem has `[propext, Quot.sound]` through the existing noncomputable `Tree` equality decision procedure; the abstract theorem remains axiom-free.
- [x] Strengthen the rule-origin witness to use the actual `ExpansionCertificate.checkStep`: with the same concrete self-loop macro rule, input, output, fuel, and fresh counters, origin 0 is accepted and origin 1 is rejected because the rule list contains only origin 0. Hiding only the origin makes the observations equal, so `checkStep_rule_origin_necessary` rules out a sound-and-complete observation-only checker. The axiom audit reports `[propext, Quot.sound]`, inherited from the existing concrete rule/tree equality machinery.
- [x] Make the production-origin observation recursively erase origin metadata through arbitrarily nested tree lists (`eraseTreeOrigins_nested_example`, no axiom dependency). The current good/bad `checkStep` witness still uses an atom output; this change generalizes the observation function, not the witness family.
- [x] Add a second production `checkStep` origin-necessity pair whose copied result is a nested list and whose invalid variant changes only an interior atom's origin (`checkStep_nested_copied_origin_necessary`). The recursively origin-erased observations agree, while Lean proves the actual checker accepts/rejects the respective outputs. The witness uses the existing concrete tree equality decision procedure and reports `[propext, Quot.sound]`; this is still a targeted witness, not a complete interface-minimality result.
- [x] Add the corresponding actual-checker witness for generated binding identity: a successful `let` copy creates a binder and reference with token `3 * 31 + 2`; changing both output tokens while preserving names, origins, and shape is rejected by `ExpansionCertificate.checkStep`. The observation erases output tokens only, so `checkStep_binding_identity_necessary` proves that no sound-and-complete checker over that observation can distinguish the valid and invalid requests. The concrete proof is checked in `tests/ProofSharing/Necessity.lean`; the stated observation retains rules, origin, counters, rule syntax, and input. This proves necessity for the generated-token field under this explicit concrete observation, not for every possible full interface encoding.
- [x] Add an NLisp typed-calculus witness that a result-type contract cannot be omitted from a term-only observation: the same erased integer literal has a derivation at `.integer` and no derivation at `.boolean`; `type_contract_necessary_for_term_observation` applies the generic impossibility theorem. The witness and axiom audit are included in `tests/ProofSharing/Necessity.lean`. This establishes necessity only for the stated `HasType` observation model, not yet for a complete macro reuse request.
- [x] Add a concrete `CExpansion.matchRule` witness that hole-substitution data cannot be omitted from a request observation retaining the rule, input, and template. For the same `choose` rule/call, the matcher produces `x ↦ left`; the request claiming `x ↦ right` is rejected. `hole_substitution_necessary_for_match_observation` instantiates the indistinguishability theorem. This is matcher-level evidence, not yet a complete transported-template certificate counterexample.
- [x] Add an `NLisp.ScopedSyntax.Scope` visibility witness: the same referenced identity is present in one valid scope and absent in another, while an identity-only observation cannot distinguish the requests. `binding_visibility_necessary_for_scope_observation` proves the restricted judgement necessary. This is scope-membership evidence and does not yet prove visibility transport for generated C syntax.
- [x] Maintain the evidence classification for candidate fields under each explicitly stated restricted observation. These results do not classify the full template/environment interface: `Necessary` is scoped to each witness below, and rule name/arity is `Derivable` from a retained rule AST for the supported rule shape.
- [x] For the exact abstract payload observation (instantiated rule environment plus every derivation-template payload), characterize the complete finite role footprint: `realizedRuleAndTemplate_eq_iff_combinedExtractedFootprintAgreement` proves exact necessity and sufficiency, and `checkTemplate_transport_of_combinedExtractedFootprint` transports checker acceptance and `Expands` from agreement on that union. This covers the composition boundaries encoded by `DerivationTemplate` and every rule-tree occurrence in the supplied environment. The focused module/test and `[propext, Quot.sound]` audit are recorded above. This does not yet extract the complete typed `BindingInterface` from arbitrary `CTypedStep`/C syntax or establish whole-T1 transport.
- [ ] Extend that abstract payload classification through typed contracts, generated-binder scope/freshness, and the complete `BindingInterface` observation for arbitrary reusable expansion derivations.
- [ ] Mechanize good/bad request counterexamples for every remaining full-model classification; existing restricted-model pairs are already machine checked and listed below.
- [ ] Define sufficient interface subsets and prove inclusion-minimality only for the fixed encoding/observation model; distinguish this from bit-optimality.

Current T2 classification (fixed observation models only):

| Information | Status | Evidence / scope |
| --- | --- | --- |
| Atom binding identity | Necessary | `binding_identity_necessary_for_atom_observation`: source/target atoms with identical names and origins but different `CMacroCopy.Atom.token` are indistinguishable when token identities are omitted, although only the first preserves the binding identity. This is an atom-level witness, not yet the complete template/environment observation model. |
| Generated-name realization schedule | Necessary (generated atom) | `realizeAtomUsingGeneratedName_eq_iff_at_generated` proves that two realizations of the same generated abstract atom are equal exactly when their name functions agree at its offset, with the token schedule and other atom fields held fixed. A concrete fresh-0/fresh-5 witness rejects reusing the wrong name schedule. This is a realization-field necessity result, not the full interface minimality theorem. |
| Generated fresh-base counter | Necessary (fixed offset) | `instantiateGeneratedToken_base_eq_iff` proves equal realized token IDs at the same relative offset iff the bases are equal. A fresh-0/fresh-5 negative example distinguishes the concrete identities. This is a schedule-level necessity result; composition-boundary and full-interface minimality remain open. |
| Atom definition-site origin | Necessary | `macro_origin_necessary_for_atom_observation`: source/target atoms with identical names and token identities but different origins are indistinguishable when origins are omitted, although only the first preserves origin metadata. This is an atom-level witness, not yet the complete template/environment observation model. |
| Generated-token destination-scope freshness | Necessary (typed-scope model) | `freshness_scope_necessary_for_token_observation`: both requests use token 17, which is generated by the concrete `CMacroCopy.binder` run in `freshGeneratedRequest_matches_binder_output`; one valid `ScopedSyntax.Scope` excludes it and the other contains it. Observing only the candidate token makes the requests indistinguishable. The theorem reports `[propext]` through the existing scope/binder computation. A production `checkFresh` good/bad request witness under a complete macro derivation remains open. |
| Selected origin for a concrete macro rule | Necessary | `checkStep_rule_origin_necessary` uses the production `ExpansionCertificate.checkStep` on an actual matching self-loop macro rule: origin 0 is accepted, origin 1 rejected, while rule environment, syntax, counters, and endpoints are identical. Hiding only origin makes the observations equal. The theorem depends on `[propext, Quot.sound]` via existing tree equality decisions. The separate abstract rule-selection result is axiom-free. |
| Production `checkStep` generated binding identity | Necessary | `checkStep_binding_identity_necessary` has a successful `let` body copy with the concrete token `3 * 31 + 2`; changing both output tokens is rejected. Its observation erases output tokens but retains the rule set, selected origin, counters, rule, and input. This is a concrete production-checker witness, though the erasure is restricted to its stated `let` output shape. |
| Production `checkStep` copied origin | Necessary | `checkStep_copied_origin_necessary` and `checkStep_nested_copied_origin_necessary` retain the rule set, syntax shape, token identities, counters, and selected rule, and erase only output origins. Actual `checkStep` accepts the good output and rejects the changed-origin output, including an interior leaf in the nested witness. |
| `Certificate.trans` boundary binding identity | Necessary (composition request model) | `trans_boundary_binding_identity_necessary` uses two individually accepted reflexive child certificates. When their boundary atoms have the same spelling/origin but different tokens, the composed checker rejects; erasing boundary tokens makes both child observations identical. Audit: `[propext, Quot.sound]`. This closes a concrete composition-boundary witness, not sufficiency/minimality for complete reusable derivations. |
| Rule dependency macro name and arity | Derivable (from retained rule tree) | `ruleDependencyMetadata?` and `checkRuleDependencyRecord_sound` mechanically reconstruct/validate the pattern name and parameter count from the concrete rule AST. This applies to the rule shape used by `CExpansion.matchRule`; it does not imply the rule identity or origin is redundant. |
| Type contract | Necessary (typed-calculus model) | `type_contract_necessary_for_term_observation` distinguishes an integer literal checked at integer type from the same term claimed at boolean type when the observation omits the expected type. It is not yet tied to a complete macro-reuse request. |
| Hole substitution | Necessary (matcher request model) | `hole_substitution_necessary_for_match_observation` uses the actual `CExpansion.matchRule`: the concrete rule/input/template determine `x ↦ left`, while a request claiming `x ↦ right` is invalid. This is matcher-level, not full template transport. |
| Binding visibility | Necessary (typed-scope model) | `binding_visibility_necessary_for_scope_observation` proves a reference visible in one valid `ScopedSyntax.Scope` and absent in another when only the identity is observed. Production generated-C-syntax visibility transport remains open. |
| Full interface sufficiency, complete rule-dependency coverage, and composition-boundary sufficiency | Unresolved | No single observation model and decision procedure has yet been proved sufficient for arbitrary reusable expansion derivations. Full-model `Derivable`/`Redundant` classifications and interface minimality therefore remain open. |
| Exact abstract rule-environment and derivation-template payload | Necessary and sufficient | `realizedRuleAndTemplate_eq_iff_combinedExtractedFootprintAgreement` characterizes equality of both realized payloads exactly by agreement on the union of extracted rule/template roles. `checkTemplate_transport_of_combinedExtractedFootprint` transports `checkTemplate` acceptance and `CExpansion.Expands` using that finite union. This is the complete abstract payload model; typed-interface extraction, generated-binding scope/freshness, and whole-T1 transport remain open. |
| Fields recoverable from other interface data / redundancy | Unresolved | No reconstruction or sufficiency proof exists yet. |

### Phase 5 — compressed certificate and checker

- [x] Add an initial exact-sharing DAG checker with backward-only references. `NLisp/ProofSharing/CompressedCertificate.lean` stores previously checked templates as proof-carrying entries and reuses those entries under the same rule environment and `BindingCode`; forward/missing references fail because lookup is restricted to the already-verified prefix.
- [x] Add `SharedDAG`, where `trans` and `congList` entries directly reference earlier verified summaries and the checker stores only endpoint trees plus `Expands` evidence. `checkSharedDAG_sound` proves root soundness without reconstructing a nested `Certificate`; the test reuses one prior summary twice in `trans` and rejects a missing reference.
- [ ] Extend the baseline to a versioned DAG certificate with explicit interface/instantiation data and transport across compatible environments.
- [x] Define `unfoldCertificate` for the exact-DAG baseline and prove checker/unfolded-tree correspondence (`checkExactDAG_iff_unfolded`).
- [x] Implement deterministic structural `unfoldSharedDAGCertificate` for `SharedDAG`, expanding its explicit table references into `Certificate` nodes. Reduction examples confirm that a shared `trans` reference unfolds into two copies of the referenced reflexivity certificate and that this particular unfolded certificate is accepted by the legacy tree checker.
- [x] Prove `unfoldSharedDAGAux_length`: any successful structural unfolding appends exactly one certificate-list entry per DAG entry, including each resolved reference node. This establishes list-length growth only; it does not yet bound the expanded tree size, relate the result to direct verification, or prove output-checker acceptance.
- The length theorem's current axiom audit reports `[propext, Classical.choice, Quot.sound]`, inherited through the noncomputable certificate equality/reference machinery; no project-defined axiom or admitted proof is used.
- [x] Prove structural-unfolder correspondence: accepted DAG entries unfold to certificates with the verified summary's endpoints and acceptance by the legacy tree checker (`verifyEntry_unfold_matches`, `verifyUnfoldAux_matches`, `checkSharedDAG_unfolded_legacy_check`). The proof carries a paired summary/certificate-prefix invariant through direct and structural traversals. Focused module and test checks passed; axiom audit is `[propext, Quot.sound, Classical.choice]`, inherited from existing checker/certificate equality infrastructure.
- [ ] Implement a total direct `checkCompressed` for generalized certificates that does not unfold derivations and reconstructs/validates template summaries itself.
- [ ] Reject invalid references/cycles, mismatched boundaries, rule/hole/type changes, and generated-ID collisions.
- [x] Prove direct-checker soundness and correspondence to accepted tree certificates for the exact-environment `SharedDAG` constructors; audit axioms. This does not cover interface transport, typing, freshness profiles, or serialized versions.

Current Phase 5 baseline results: `CompressedCertificate.lean` is an exact-sharing table whose references alias a prior template; it does not place references inside derivation composition. `SharedDAG.lean` adds references as actual `trans`/`congList` children. Its direct verifier carries endpoint summaries and `Expands` evidence without constructing a nested tree certificate. `checkSharedDAG_sound` proves root semantic soundness. The structural unroller now has a proved correspondence with the direct verifier: accepted entries unfold to legacy-accepted tree certificates with matching endpoints. `chooseTreeCertificateWitness` remains a separate noncomputable witness selector and is not used by structural unfolding. Focused tests cover repeated references and malformed forward, missing, self, and endpoint-mismatch references. Still open: binding-interface templates, arbitrary compatible instantiation, explicit freshness summaries connected to derivations, versioned serialization, complete malformed-certificate rejection coverage, and the end-to-end generalized `checkCompressed`.

### Phase 6 — T3 size and checker cost

- [x] Add an initial encoded-size function for the current exact-environment `SharedDAGCertificate`, charging entry tags, tree/list payloads, macro counters, reference indices, entry-list length, and list terminator; prove the entry count is bounded by this bit measure (`ProofSharing.CertificateSize.sharedDAGEntriesLength_le_bits`). The theorem audits to `[propext, Quot.sound, Classical.choice]` through the existing tree encoding. It does not yet include generalized interfaces/instantiations, nor prove compression against the unfolded tree format.
- [x] Define a repeated-reference certificate family whose DAG entry list grows linearly with depth while its corresponding recursively defined certificate has `2^(depth+1)-1` nodes; prove the tree checker accepts the recursive certificates when the reflexive base is accepted (`ProofSharing.SharingFamilies`). The node-count proof audits to `[propext, Classical.choice, Quot.sound]`; the checker proof audits to `[propext, Quot.sound]`.
- [x] Connect the repeated-reference family to the actual `unfoldSharedDAGAux` operation and prove its unfolded certificate has `2^(depth+1)-1` nodes (`ProofSharing.SharingFamilies.unfold_doublingDAG`, `unfold_doublingDAG_nodeCount`). This proves exponential growth in the explicit tree unfolding relative to the linear entry count; a bit-level compressed-vs-uncompressed asymptotic theorem and acceptance by the compressed verifier for this family remain open. `#print axioms` reports `[propext, Classical.choice, Quot.sound]` through the current certificate size/count infrastructure.
- [x] Prove that structural unfolding of the repeated-reference family is accepted by the legacy tree checker at every depth (`unfold_doublingDAG_legacy_check`), assuming only that its reflexive seed checks. This closes the unroller-to-tree-check bridge for this family; the general arbitrary-DAG correspondence remains open.
- [x] Prove a bit-size lower bound for the concrete doubling family: its encoded shared certificate requires at least `depth+1` bits because each entry contributes positive size (`ProofSharing.SharingFamilies.doublingDAG_bits_atLeast_entries`). This is only a lower bound, not the required upper bound or compression-ratio theorem.
- [x] Derive the exact current `sharedDAGBits` expression for the doubling family and prove a quadratic upper bound using the self-delimiting natural-number encoding (`doublingDAG_bits_exact`, `doublingDAG_bits_le_quadratic`). The bound includes the seed tree payload and each reference index; the tree-side lower bound is proved separately below. The consolidated asymptotic comparison theorem remains open.
- [x] Reuse `CertificateSize.certificateNodeCount_le_bits` to prove that the unfolded tree certificate uses at least `2^(depth+1)-1` encoded bits (`doublingUnfoldedCertificate_bits_lower_bound`). Together with the quadratic shared-size upper bound, this establishes an exponential-versus-quadratic size separation for this abstract certificate family up to the constants and exact `O` formulation still to be finished.
- [x] Prove a concrete strict bit-size win at depth 16 for the fixed `seed` atom (`doublingFamily_seed_depth16_compresses`): the shared encoding is at most 763 bits while the unfolded tree encoding is at least `2^17-1` bits. This is a concrete witness; a uniform asymptotic comparison theorem and a program family driven by actual macro expansion rules remain open.
- [x] Extend that strict size win to every depth `k ≥ 16` for the fixed seed (`doublingFamily_compresses_from_depth16`), by proving the polynomial bound stays below the exponential lower bound. This establishes a uniform separation for the abstract repeated-reference DAG family, although the family still must be realized from actual NLisp macro rules before it meets the full program-family requirement.
- [x] Construct an actual `CExpansion` macro rule (`loopingMacroRule`) whose `checkStep` is accepted and whose finite macro-step derivation is a self-loop; prove the direct DAG checker accepts its repeated-reference tables and that unfolding yields a certificate with `2^(depth+1)-1` nodes (`loopingMacroDAG_accepted`, `loopingMacroDAG_unfolded_certificate`, `loopingMacroDAG_unfolded_nodeCount`). This is a valid finite derivation family following NLisp's rule checker, but the macro does not terminate, so it is not the required completed-program exponential family. A terminating duplicating macro family with DAG reuse remains open.
- [x] Add a concrete terminating three-level branching macro fixture: `m2` expands to two `m1` calls, each expands to two `m0` calls, and `m0` produces an inert atom. Each production `checkStep` is accepted and `terminatingBranchingMacro_expands_to_four_leaves` proves the actual `CExpansion.Expands` derivation. `terminatingBranchingDAG1` reuses the same checked `m0` summary twice through actual `congList` references; `checkSharedDAG` accepts it and the generic unfolding theorem yields a legacy-accepted tree certificate. This is a finite depth-2 witness only; a depth-parametric family, generated-binder case, and asymptotic encoded-size comparison remain open.
- [x] Generalize the terminating branching expansion to arbitrary depth in `TerminatingFamily.lean`: `terminatingMacroFamily_expands` proves finite production-semantics expansion and `terminatingExpandedTree_leafCount` proves exactly `2^depth` inert leaves. `terminatingFamilyDAGEntries` constructs a parameterized table that references the previous level's summary twice; concrete depths 0, 1, and 2 are accepted by the actual `checkSharedDAG` in the Lean test. `terminatingFamilyDAG_bits_ge_leaf_count` proves that, under the current concrete-endpoint encoding, this table costs at least `2^depth` bits because a context entry stores the previous full tree. This is a formal limitation of the current DAG format, not evidence for the intended symbolic-interface compressed checker; uniform DAG acceptance and compact symbolic summaries remain open.
- [x] Add `GeneratedBinderFamily.lean`: an actual finite branching macro expansion duplicates a lower-level call, and those calls copy a typed lambda binder at consecutive fresh counters. `generatedBinderBranch_expands` proves the production `Expands` derivation, `generatedBinderBranchDAG_accepted` checks the corresponding seven-entry concrete DAG, and the two copied binder identities are 5 and 8 (`3 * 1 + 2`, `3 * 2 + 2`) despite sharing one canonical abstract shape. This is a useful witness for the required transport case, not a compressed sharing result: the present concrete-endpoint DAG stores both child macro steps separately. The module is now imported from `NLisp.lean` and has a dedicated CTest source.
- [x] Prove an encoded-bit comparison for the actual `loopingMacroRule` family: its shared DAG is strictly smaller than the unfolded tree certificate for all depths ≥16 (`loopingMacroDAG_compresses_from_depth16`). The argument bounds the shared representation quadratically and the tree representation below by its node count. This remains a finite derivation for a self-looping, nonterminating macro, so it does not establish the required terminating program family.
- [x] Refactor `verifySharedDAGAux` to isolate one-entry checking as `verifySharedDAGEntry`; prove `verifySharedDAGAux_append`, carrying the checked prefix and root across concatenated tables. Use the lemma with endpoint/index invariants in the repeated-reference family proof.
- [x] Prove the repeated-reference family is accepted by the actual `checkSharedDAG` for all depths (`ProofSharing.SharingFamilies.doublingDAG_verifies`, `doublingDAG_accepted`). The induction carries the final root at the last prefix index and proves both endpoints remain the seed tree.
- [ ] Define encoded bit sizes for syntax, names, types, natural indices, interfaces, instantiations, references, and certificate structure.
- [ ] Instrument every direct-checker operation, including scans, comparisons, summary construction, compatibility, freshness, composition, and ref resolution.
- [x] Add a result-equivalent cost semantics for the current exact-environment DAG traversal (`SharedDAGCost.checkSharedDAGWithCost_result`). It charges each entry, bounded index-scan lengths, match/membership cost, syntax payload node construction, and trans endpoint comparison. Per-entry bounds now relate reflexive checks to entry bits, macro steps to `2 × entryBits + ruleCount`, congruence entries to `entryBits + prefixLength`, and trans entries to `entryBits + 2 × prefixLength + endpointComparisonCost`; the macro-parameter/tree-size relation is exposed from `CertificateSize`. This remains a partial operation model: `copyWithMacros` internals, atom/string comparison bit costs, and any future generalized interface/freshness checks are not included; no complete polynomial bit-size bound is claimed yet.
- [x] Bound the trans-entry endpoint comparison cost by the encoded bit sizes of the compared summary trees (`sharedDAGEntryCheckCost_trans_le_bits_plus_endpointBits`). This replaces the opaque endpoint equality-cost term for this entry case only. It does not complete the whole-checker polynomial bit-cost theorem; `copyWithMacros`, string comparisons, and all other operation accounting remain open.
- [ ] Prove complete cost/result agreement and a polynomial bit-size bound; instrument constructed summaries and avoid implicit constant-time big-integer/string operations. Partial progress: `SharedDAGCost.checkSharedDAGWithCost_cost_le_quadratic_totalBits` now bounds the existing explicit operation model by `2N + 4N²`, where `N = rulesBits rules + sharedDAGBits certificate`. Its operation/result agreement is proved for the current exact-environment checker, but copier internals, atom/string comparison bit costs, and generalized interface/freshness operations are still outside the model.
- [ ] Prove compression bounds against the existing tree format, including when sharing loses due to interface overhead. Added parametric `sharedDAGBitsWithInterface` accounting with an exact break-even theorem: DAG savings are canceled when encoded interface bits reach `treeCertificateBits - sharedDAGBits`. The generic `sharedDAG_reflexivity_bits_gt_tree` proves the current DAG framing is larger than the legacy tree encoding for any single tree with no repeated structure, and this remains true with arbitrary nonnegative interface bits. For the depth-16 doubling family, `doublingFamily_seed_depth16_with_interface_compresses` proves compression persists with up to 130307 interface bits (DAG ≤763 bits; unfolded tree ≥131071 bits). The interface size is not serialized/measured in the current format, and general-family encoded comparisons remain open.
- [ ] Construct and prove repeated-use, generated-binder exponential expansion, and non-shareable families with full encoded costs.

### Phase 7 — C/Python integration

- [x] Add an untrusted history-to-DAG compressor and retain existing tree mode. `shared_expansion_correspondence_proof` converts the recorded C history to backward references; direct `checkSharedDAG` validates it, while tree mode remains the default. Integration coverage includes CLI generation and independent replay with a deliberately nonexistent C executable.
- [ ] Add an explicit `tree|shared` format selector, sharing strategy, statistics, and resource limits without breaking current `--mode` behavior. The new `--expansion-format tree|shared` selector is implemented and tested for shared generation and termination-mode rejection; the legacy `--shared-expansion-certificate` remains accepted and its independent-replay test passes. Existing conversion/certificate limits still apply. A user-selectable strategy and unified stats output remain open.
- [x] Independent replay does not run C for already generated shared certificates: `tests/lean_bridge.py` passes `--independent` with `--nlisp NO_SUCH_EXECUTABLE` and checks acceptance.
- [ ] Complete semantic-invalidity versus resource-limit classification across every shared replay path. Direct tests show shared generation over either the C expansion-step limit or Python conversion-step budget returns `Unknown` (exit 7) without publishing output. Independent replay rejects a malformed shared proof body with exit 1 under the default policy; replaying that same bundle with a lower conversion policy returns `Unknown` (exit 7) before mutation. An invalid expansion-format manifest returns exit 1 even when the conversion policy is also too low, since format validation precedes policy replay. The targeted tests pass: `LeanBridge.test_shared_dag_conversion_limit_is_unknown_and_publishes_nothing` and `LeanBridge.test_shared_dag_replay_conversion_policy_limit_is_unknown`. Other malformed shared-manifest/DAG rejection and policy combinations remain to be audited.
- [x] Keep structural unfolding as a testing/correspondence path; the production shared checker does not reconstruct a tree certificate. `SharedDAG.lean` proves direct/unfolded correspondence, and the generated Lean proof uses `checkedSharedDAGEndpoints` on the DAG.

### Phase 8 — evaluation and reporting

- [ ] Complete negative mutations for every interface and DAG invariant. `tests/ProofSharing/Negative.lean` checks forward/missing/self references, mismatched trans endpoints, duplicate rule-dependency keys, hole slots, external slots, rigid identities, generated offsets, offsets outside the declared fresh interval, wrong fresh counters, generated binding identity, type annotation changes, source/result mismatches, and the `checkSharedDAGFresh` overlap/adjacency boundary. It now also checks the list-level typed scoped-use gate with a positive generated-token control (fresh base 4 realizes offset 0 as token 17), rejects an otherwise type-correct scope that resolves to identity 20, and rejects a generated binding declared at `[1]` when used at `[]`. Semantic destination-scope freshness for complete DAG expansion records and resource-limit cases remain open. Direct Lean elaboration and focused negative CTest pass; that CTest passes 2/2 including `lean_build`.
- [ ] Add reproducible benchmark families and capture toolchain, environment, repetitions, time, memory, proof bits, node counts, interface bits, and checker steps. The 2026-12-12 current-verifier samples include `factorial` and `macros` in `benchmarks/tree-vs-shared-dag-factorial-macros-2026-12-12.csv` (one run) and `benchmarks/tree-vs-shared-dag-factorial-macros-repeats2-2026-12-12.csv` (two runs), plus `polymorphism` in `benchmarks/tree-vs-shared-dag-polymorphism-2026-12-12.csv` (one run). Every generation/reexecution/independent check passed. `interface_bits` remains `not_measured`, and alpha-normalized DAG, rule-lemma reuse, and interface-based sharing comparisons are not implemented.
- [ ] Compare tree, exact DAG, alpha-normalized DAG, rule-lemma reuse, and interface-based sharing with equal trust boundaries.
- [ ] Write formalization, theorem map, complexity, experiments, and limitations documents; clearly label implemented/tested/proved.

## Unresolved mathematical risks

- A local substitution theorem cannot by itself transport rule selection, definition-site resolution, generated-binder freshness, or whole derivations. T1 requires a semantic compatibility condition strong enough to preserve these facts.
- If template bodies contain concrete external identities not represented by the interface, re-instantiation is unsound. Extraction completeness is therefore a theorem obligation, not a generator convention.
- Fresh intervals ensure distinct generated IDs only when references to earlier generated bindings and external slots are tracked separately. Interval disjointness alone does not imply non-capture.
- A compressed representation may be larger or slower when interface/instantiation metadata dominates. T3 must include these fields and exhibit a non-sharing family.
- `checkStep` currently recomputes the concrete copier; its current cost model is partial. The proposed checker must not claim shared verification while doing an equivalent full expansion per reference.

## Latest verification (2026-12-04)

- `.tools/lean-4.8.0/bin/lake build NLisp` passed after adding `TerminatingFamily` (74 targets).
- `lake env lean tests/ProofSharing/TerminatingFamily.lean` passed; axiom audits list only inherited `[propext, Quot.sound, Classical.choice]` dependencies.
- After CMake reconfiguration, `ctest --test-dir build -R '^lean_proof_sharing_' --output-on-failure` passed 15/15.

### Follow-up verification (2026-12-05)

- Added `BindingInstantiation.realize_eq_iff_of_valid` and `abstractAtomUsing_binding_eq_iff`: for two valid abstract bindings under the same `BindingInstantiation`, realized token equality iff abstract-reference equality; with per-atom `BindingWitness` proofs, abstracted binding-reference equality iff original concrete token equality. This provides a machine-checked identity-preservation result beyond spelling equality, but does not establish lexical binder/use resolution, visibility, or cross-instantiation transport. The direct `Abstraction.lean` test passed; both new theorem audits report `[propext]`. The focused CTest run passed `lean_build` (90.55s) and `lean_proof_sharing_abstraction` (4.90s), 2/2 total.
- The source snapshot changed after the last Termux transfer. A current reconnect attempt to the configured SSH endpoint was refused on port 8022; therefore this lemma has local verification only and must be transferred/retested when the Termux SSH service returns.
- Connected the existing singleton pattern-binder copier theorem to `BindingWitness`: `singleton_binder_body_reference_same_abstract_binding` proves that the emitted binder token and same-spelled body reference both carry abstract reference `.generated 0` under an instantiation whose fresh base matches the copier base. `RuleTransport.lean` builds, the direct `tests/ProofSharing/RuleTransport.lean` source test passes, and its axiom audit is `[propext, Quot.sound, Classical.choice]` inherited through the production copier evidence. Its CTest selection passes `lean_build` (38.59s) and `lean_proof_sharing_rule_transport` (3.73s), 2/2. This is one binder and one body reference under a name-based rename environment; general nested scope paths, shadowing, and whole-program resolution remain open. A fresh reconnect after this change was also refused on port 8022, so this incremental source remains unverified on Termux.
- Generalized that bridge to an arbitrary flat list of same-spelled body references with `singleton_binder_body_reference_list_abstract_bindings`. The theorem returns the actual `copyWithMacros` result and proves each copied occurrence abstracts to the binder's `.generated 0` identity. The direct RuleTransport source test passes; the theorem has the same inherited standard axiom dependencies `[propext, Quot.sound, Classical.choice]`. CTest passed the build fixture (38.90s) and RuleTransport test (3.94s), 2/2. The source update still cannot be transferred because SSH port 8022 is refusing connections.
- Lifted the binder/reference bridge to arbitrary finite nesting depth with `singleton_binder_nested_body_reference_depth_abstract`: at every depth, the production copier result matches `nestedRenamedReferenceList`, and every member reference abstracts to the emitted binder's `.generated 0` identity. The direct RuleTransport test passed and audited the theorem's dependencies as `[propext, Quot.sound, Classical.choice]` from the existing copier derivation. CTest passed `lean_build` (38.95s) and `lean_proof_sharing_rule_transport` (3.99s), 2/2. SSH port 8022 remained connection-refused after this source change, so Termux validation is pending.
- Added `two_binder_nested_body_depth_abstract`, combining the real two-binder pattern-copy/lookup theorem with two `BindingWitness` values. For distinct binder names and body references classified as one of those names, the copier preserves the correct generated offset (`.generated 0` or `.generated 1`) at every finite nested-list depth. The direct RuleTransport source test passes; its axiom audit is `[propext, Quot.sound, Classical.choice]` inherited from the two-binder production copier proof. CTest passed the build fixture (38.98s) and RuleTransport test (4.31s), 2/2. The result assumes distinct names and does not cover shadowing or arbitrary lexical-scope resolution. SSH port 8022 was again connection-refused after this source change; transfer and Termux verification remain pending.

- Added `checkTemplateDirect_macroFree`: any `MacroFreeWellFormed` derivation template checks successfully under every abstract rule environment and every `BindingCode`; transitivity obligations follow from the abstract endpoint join. This gives a proved reuse boundary for structural/reflexive derivations, while explicitly excluding macro-step behavior, typing, external-hole compatibility, and generated-binder freshness. The module build and direct test pass; its axiom audit is `[propext, Quot.sound]`, inherited through the existing tree endpoint equality decision. Targeted CTest passed both `lean_build` (90.17s) and `lean_proof_sharing_derivation_template` (0.68s).
- Re-ran the full 49-test CTest suite with the source tree restored to a cleanly building state. 48/49 passed in 1435.83s. `lean_bridge` passed all 30 cases in 600s; `macro_termination` passed 7/7; the macro-reference and source-reader tests passed; all 16 proof-sharing tests passed. `poly_bridge` alone failed: certificate-generation subprocesses for `polymorphism` and `math_macros` each reached their 180s timeout, while `polymorphic_recursion` passed. This confirms the remaining failure is generator/checker resource performance, not a broken Lean build. The unbounded local `polymorphism` run previously ended with status 137, so increasing the timeout alone is not yet justified.

- Re-ran `.tools/lean-4.8.0/bin/lake build NLisp`; all 76 targets passed.
- Re-ran the ProofSharing CTest selection after integrating the generated-binder family and abstract copier transport; all 17/17 tests passed. Both new modules are imported by `NLisp.lean`, and each has a dedicated CTest source.
- `AbstractCopierTransport.lean` now includes the captured-hole extension (`copyWithMacros_abstract_external_holes_tree_structure` and its sibling-list theorem): arbitrary abstract capture tables and branching ordinary-dispatch bodies use the same `BindingCode`, with empty renames. Their result is paired with the actual `CopierCopyTree` relation, which records exact hole lookup and fallback evidence. Axiom audits list `[propext, Classical.choice, Quot.sound]` from the existing structural copier proof.
- Added `checkStep_final_fresh_counter_necessary` in `InterfaceNecessity.lean`: with the actual production `checkStep`, the valid generated-binding request consumes one fresh counter (30 to 31), while a request differing only in its claimed final counter (32) is rejected. Once the final counter is omitted from the observation, the valid and invalid requests are indistinguishable, so no sound-and-complete observer-only checker exists. `tests/ProofSharing/Necessity.lean` audits its axioms as `[propext, Quot.sound]`. This proves necessity under the stated request/observer model; it does not rule out deriving the counter from other evidence instead of storing it.
- `ParametricGeneratedBinderFamily.lean` now proves the actual base lambda copier step, recursive generated-binder expansion, and fresh-token schedule; see the dated progress entries below. It still does not provide a reusable compressed DAG or polynomial-size bound.
- `poly_bridge` now gets past the former Part39 memory failure with per-body `native_decide`. In Part42, generated `source_decodes` is now changed to an explicit `decodeProgramWithGlobals` goal and rewritten using the source header function/global projections; an omitted fuel argument was caught and corrected. The focused CLI run for this latest version is still in progress, so end-to-end success has not yet been verified. The last full CTest run remains 44/47 and has not been rerun after the bridge fixes.
- Full `ctest --test-dir build --output-on-failure` completed in 700 seconds: 44/47 passed. The only failing CTest entries were `lean_bridge`, `macro_termination`, and `poly_bridge`. The first two shared the same stale source-pattern check (`check_call` expected `check_expr`, while C uses `check_expr_at`); `poly_bridge` also exposed a missing-`token_identity` `KeyError`, two 180-second generation timeouts, and a generated modular Lean proof type mismatch. The axiom-audit assertion that `NLisp.preservation` has no axioms also failed within `lean_bridge` because it reports `[propext]`.
- The complete proof-sharing research goal remains open, especially T1 transport, full T2 item-by-item necessity/sufficiency, generalized interface-aware DAG checking, full cost bounds, C/Python integration, and experiments.
- The terminating-family DAG table was then added; its depths 0–2 pass direct Lean checker examples. The follow-up full `lake build NLisp` passed (74 targets) and the proof-sharing CTest selection passed 15/15; `git -c core.whitespace=cr-at-eol diff --check` also passes.
- The current exact-DAG representation's terminating-family size lower bound was then added. The full `lake build NLisp` passed (74 targets), the direct family Lean test passed, and all proof-sharing CTests passed (15/15); its axiom audit reports only inherited `[propext, Quot.sound, Classical.choice]`.
- Updated `verify_c_type_argument_call_inference` to match the current path-aware C calls to `check_expr_at`; `LeanBridge.test_bundle_resource_policy_is_unknown` passes with the corrected drift check. All seven `tests/macro_termination.py` cases pass after the fix.
- Fixed `PolyExporter` to reject declarations missing numeric binding identities with a clear `ValueError`; its focused top-level-capture test passes. The `NLisp.preservation` axiom audit now allows its reported standard `propext`, and that focused audit test passes. `python3 -m py_compile tools/verify_lean.py` and CRLF-aware `git diff --check` pass.
- After the source-pattern fix, `poly_bridge` was run end-to-end: two example-generation subcases exceeded their 180-second limits, a type-correct-operation mutation hit a generated modular proof type mismatch (`Lean.ofReduceBool ... true`), and the top-level-capture `KeyError` was fixed afterward. A focused `lean_bridge.test_single_file_replays_without_original_source` run then exceeded its 30-second subprocess limit. These are unresolved latency/integration failures, and the full suite has not been rerun after the fixes.
- Full CTest has not been rerun after correcting the C source-pattern and binding-metadata checks. The LeanBridge axiom-audit mismatch, poly-mode generated-proof issue, and end-to-end Python/C integration therefore remain open.

### Remote Linux verification (2026-12-05)

- The authorized Termux host now has a Debian Trixie aarch64 PRoot environment with elan and Lean 4.8.0. The current source snapshot was transferred with SCP, excluding `.git`, `.lake`, `.tools`, and local build directories; no repository history or credentials were transferred.
- `lake build NLisp` completed successfully on that environment: all 76 targets built.
- Ran every `tests/ProofSharing/*.lean` file directly using `lake env lean`; all 16 source tests completed without errors. Their `#print axioms` output includes Lean's standard `propext`, `Quot.sound`, and `Classical.choice`; no project-defined axiom was observed in the output. This is a focused source-test run, not the full CTest suite.
- During the parallel initial build, available RAM temporarily fell below 200 MiB and swap usage rose, but the process recovered and completed. A later sample showed about 2.1 GiB available. This confirms that the remote environment can build the current Lean target, although it is not guaranteed to outperform the local host for every memory-heavy proof.
- The remote tree is a transferred snapshot, not a synchronized checkout. Re-transfer changed files before later remote verification; keep the local tree as the source of truth unless changes are explicitly copied back.
- Re-transferred the current local tree on 2026-12-05 (excluding `.git`, `.lake`, `.tools`, and local build directories) after the local integration fixes. `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build NLisp` passed locally (76 targets), and the same current source snapshot passed `lake build NLisp` in Debian PRoot (76 targets).
- Ran all 16 files matching `tests/ProofSharing/*.lean` individually with `lake env lean`; all passed. The run reported about 1.4 GiB available RAM afterward and 1.6 GiB swap in use. The initial loop attempt had an incorrectly escaped diagnostic label; the confirmed rerun explicitly counted 16 files before executing them.
- Local CTest proof-sharing selection `ctest --test-dir build -R '^lean_proof_sharing_' --output-on-failure` passed 17/17, including the `lean_build` fixture. CRLF-aware `git diff --check` passed.
- Full `ctest --test-dir build --output-on-failure` ran all 49 tests: 47 passed, and only `lean_bridge` plus `poly_bridge` failed. `lean_bridge` had 29/30 unittest cases pass; `test_single_file_replays_without_original_source` exceeded its internal 30-second timeout. A direct replay of the same recursive-expansion input succeeded in 33.1 seconds. Raised only the process-certificate generation/replay test timeout to 90 seconds; the focused test then passed in 64.3 seconds. The full CTest suite has not yet been rerun with that test adjustment.
- `poly_bridge` had two generation subcases time out at 180 seconds (`polymorphism` and `math_macros`); the polymorphic-recursion case and the two other unit tests passed. An unbounded local run of `polymorphism` ended after 216 seconds with status 137, which `verify_lean.py` correctly reported as `Unknown: no certificate issued` after Lean was killed. The local host then showed 3.7 GiB total RAM, about 2.0 GiB available, and 1.3/3.0 GiB swap used. These are unresolved resource/performance failures, not successful certificate checks.
- Transferred the updated tree again to Termux, installed the missing `libgmp-dev` in Debian PRoot after approval, and built the ARM64 C executable. The Termux poly run advanced through generated Lean module `Part48` without status 137; sampled available memory varied from 1.0 to 1.8 GiB with 2.4–2.6/6.0 GiB swap used. The SSH host then closed the connection and began refusing port 8022, before a result could be collected. Treat this run as interrupted and unverified; the remote state must be checked when the host reconnects.
- Changed `tests/lean_bridge.py` to use a 90-second timeout only for process-certificate generation/replay, based on the measured 33.1-second generation cost. Its formerly failing focused replay test now passes in 64.3 seconds. `python3 -m py_compile tests/lean_bridge.py` and CRLF-aware `git diff --check` pass. No full CTest rerun has yet established the updated suite result.
- This refresh still verifies only the Lean library and focused source tests. The full CTest suite, C/Python integration, benchmark execution, and proof-sharing claims listed as open above remain unverified or incomplete.
- Follow-up Termux resource check for `polymorphism` (same live SSH command session): the Lean process was still active after 10m36s, using about 2.10 GiB RSS; Debian reported 259 MiB available and 4.0/6.0 GiB swap used. No generated output file existed yet, so this is still an in-progress run, not a successful remote verification. Continue polling this exact session and process; do not count it as a pass unless the verifier exits successfully and produces the certificate.
- The same SSH command session then ended with exit status 255 because the Termux host closed the connection; a fresh connection attempt received `Connection refused` on port 8022. The in-flight `polymorphism` result is therefore interrupted and unverified. No output artifact was observed before disconnect. Resume remote validation only after SSHD is reachable, and first inspect whether the remote Lean process/output survived.
- Fixed Python shared-DAG generator aliasing: its `refl` entry held the mutable `current` list, which subsequent edits changed and made a later `trans` endpoint fail. It now snapshots the list before mutation. The focused Lean bridge test connecting generated DAG, direct checker, and endpoints passed; full `lean_bridge` CTest passed (2/2 including Lean build fixture; 616.88s). Python bytecode compilation passed. This prototype is not yet exposed as a production CLI mode, and the modified source remains unverified on Termux because port 8022 continues to refuse connections.
- SSH to Termux recovered. Copied the current 2.1 MiB source archive into fresh Debian PRoot checkout `/root/NLisp-verify`; SHA-256 of `tools/verify_lean.py` and `tests/lean_bridge.py` matched local. Debian Lean 4.8.0 aarch64 `lake build` passed all 76 targets, CMake configured and built `nlisp`, and all 17 ProofSharing CTests passed in 93.90s. The Python shared-DAG generator/checker/endpoints test passed in 18.15s after using `/root/lake-wrapper`: `/usr/bin/lake` resolves to `/usr/bin/elan`, and Python's path canonicalization otherwise breaks `lake env`. The first attempt had no CTests because `BUILD_TESTING` was disabled in the reused remote CMake cache; reconfiguring with `-DBUILD_TESTING=ON` fixed test discovery. This remote snapshot matches the local Python bridge code but is not a full CTest run. Termux memory at reconnect: 5.4 GiB total, 1.6 GiB available, 1.0/6.0 GiB swap used.

- Latest Termux retry of the polymorphism certificate reached generated module
  `Part49` of 51, but memory reached 63 MiB free / 289 MiB available with
  3.2/6.0 GiB swap used. SSH port 8022 then refused connections before the
  result/status file could be read. The retry remains unverified; inspect the
  existing remote status before any rerun.
- Extended `tests/ProofSharing/Negative.lean` with interface mutations for
  duplicate external slots, duplicate generated-binder offsets, and an offset
  equal to the fresh-profile count. The direct `lake env lean` compilation
  passed, and `ctest --test-dir build -R '^lean_proof_sharing_negative$'
  --output-on-failure` passed both the Lean build fixture and negative test
  (2/2, 1.08s). These exercise the structural checker only; semantic
  freshness/type/source mutations remain open. The local change is newer than
  the remote Termux snapshot and has not been transferred because SSH is
  refusing connections.
- Extended the same negative suite to reject duplicate rule-dependency keys,
  hole-contract slots, and rigid binding identities. Direct Lean elaboration
  passed and the focused CTest selection passed 2/2 (Lean build fixture plus
  negative suite, 0.92s). A subsequent SSH status check still could not reach
  the Termux host (`failure`/socket operation not permitted), so no remote
  result was collected.
- Refactored generated poly certificates to prove Named-to-PolyIR lowering
  per function and connect the resulting runtime definitions explicitly.
  `polymorphic_recursion.nlisp` passed certificate generation and independent
  replay with `--nlisp NO_SUCH_EXECUTABLE`; C/Python independent replay thus
  passed without invoking the C executable. The heavier `polymorphism` source
  still exits status 137 at isolated `sourceBodyLowered1` (the `map` body,
  Part44); `math_macros` exits status 137 at isolated `sourceBodyLowered0`
  (Part52). The local host reached about 71 MiB available and 2.5/3.0 GiB
  swap during these runs. This shows module splitting alone cannot fix the
  kernel normalization cost; a structural or executable lowering
  correspondence is needed. The negative-suite CTest still passes 2/2 after
  these edits, Python bytecode compilation passes, and CRLF-aware diff check
  passes. SSH to Termux remains connection-refused, so these new local sources
  have not been retransferred.
- Added `DistinctIds`, `position_eq_index_of_getElem?`, and
  `lower_var_eq_of_getElem?` to connect a binding identity selected by
  `ExpansionLowering.checkExpr` to the corresponding de Bruijn index. The
  derived `Named.checked_local_atom_lowering` is instantiated in
  `tests/NameLowering.lean`; both `lake build NLisp.NamedDecoder` and direct
  Lean elaboration of that test pass. Its axiom set is
  `[propext, Quot.sound, Classical.choice]`, inherited from the current
  lowering/equality infrastructure. This is a local-variable bridge only; the
  full recursive checker/decoder/lowering correspondence required to discharge
  the remaining poly `rfl` costs is still open. The exact Termux SSH check
  continues to return `Connection refused`, and this source change is newer
  than the saved remote snapshot.
  `ctest --test-dir build -R '^lean_NameLowering$' --output-on-failure` passed
  2/2, including the full Lean build fixture (203.76s) and the registered
  `lean_NameLowering` test (7.50s). CRLF-aware `git diff --check` also passed.
- Added `NLisp/ExecutableLowering.lean`, an `Option`-returning fuel-recursive
  implementation whose under-fuel behavior rejects with `none`. Unlike the
  first structurally recursive experiment, the generated lowering reports
  only `[propext]` in its axiom audit and compiles to code. A checker-backed
  theorem proves its local-variable case agrees with the existing identity to
  de Bruijn-index lowering; the test exercises success and exhaustion. The
  general successful-result theorem for all constructors is not yet proved,
  and the poly generator does not use it. After adding it to `NLisp.lean`,
  `lake build NLisp` passed (76/77 targets built) and the registered CTest
  selection passed 2/2 (`lean_build` 0.34s, `lean_NameLowering` 7.63s).
  Termux has not received this change.
- Strengthened the executable lowering evidence with
  `ExecutableLowering.lowerFuel_variable_spec`, covering every positive fuel
  and arbitrary identity environments. The direct `NameLowering` test passes
  with `#print axioms` showing `[propext]` for both the executable lowering and
  variable specification. A first all-constructor success-soundness proof via
  one `simp_all` fuel induction exceeded Lean's recursion/heartbeat limits;
  the Option-success theorem remains open and needs explicit constructor
  decomposition. No poly generator integration is claimed. After this theorem
  addition, `ctest --test-dir build -R '^lean_NameLowering$'
  --output-on-failure` passed 2/2 (fixture 0.91s, test 7.34s), the CRLF-aware
  diff check passed, and the latest Termux SSH probe was refused on port 8022.
  A later retry with `maxRecDepth 4096` and `maxHeartbeats 2,000,000` took
  about four minutes and still exceeded simp's maximum steps/heartbeat at the
  same point. That failed theorem was removed and `lake build
  NLisp.ExecutableLowering` passed afterward. Next proof attempt must manually
  extract each recursive Option result or use a proof-carrying output.
  Added `lowerManyFuel_cons_success`, which proves successful nonempty list
  lowering yields separate successful head and tail results. Local Lean 4.8.0
  `lake build NLisp.ExecutableLowering` passes with this decomposition. The
  all-constructor theorem and generator integration are still open; Termux
  source sync remains blocked by SSH `Connection refused`. The focused CTest
  selection then passed 2/2 (`lean_build` 0.95s, `lean_NameLowering` 7.56s),
  and the CRLF-aware diff check passed.
  Replaced the unsuccessful nested `Expr.rec` attempt with
  `lowerManyFuel_success_spec`: list-level correspondence is proved assuming
  per-expression correspondence for each positive budget. The zero-fuel and
  empty-list cases are explicit and the module builds locally. The expression
  premise still needs a proof for all constructors, so full executable
  soundness remains open. Focused CTest passed 2/2 (`lean_build` 0.97s,
  `lean_NameLowering` 7.85s); SSH retry was refused on port 8022. Added
  `#print axioms` for both list lemmas: each reports `[propext, Quot.sound]`;
  the executable variable theorem remains `[propext]`. With those audits,
  CTest passed 2/2 again (`lean_build` 0.30s, `lean_NameLowering` 7.85s).
  Added a direct SharedDAG negative case for a macro step with the right
  generated output but a wrong final fresh counter. The actual checker reduces
  this certificate to `false`; direct Lean elaboration passed, and focused
  CTest passed 2/2 (`lean_build` 0.30s, negative test 0.96s). This covers one
  freshness mutation at the DAG boundary; type and source mutations remain
  open. A generic all-constructor `simp_all` proof attempt stayed CPU-bound
  near 550 MiB RSS for 30 seconds and was removed; `lake build
  NLisp.ExecutableLowering` then passed. Use explicit Option result extraction
  for the next correspondence attempt.
  The current factorial benchmark first exposed a modular audit bug:
  `expandedProgram_notStuck` was in the generated preamble, compiled in the
  first module, but omitted from its axiom audit. `check_lean_modular` now audits
  preamble theorem names in the first module and compares exact-once name
  counts independent of order. A focused regression with preamble and
  namespaced theorems passed, followed by successful certificate generation
  and all four benchmark modes. Raw result:
  `benchmarks/legacy-tree-linux-smoke-2026-12-05.csv`. The harness records
  toolchain/platform, environment digest, repetitions, syntax/certificate node
  counts, proof bits, timings, and sampled RSS. Shared interface bits are
  unavailable for this legacy format and checker steps remain uninstrumented;
  one example/repetition is only a smoke measurement, so comparative
  evaluation remains open.
  Tested a canonical-output wrapper for `lowerFuel`, then removed it because
  Lean 4.8.0 cannot generate executable code for the nested `Expr.rec` in
  `Named.lower`. The wrapper would have made the new lowering non-executable.
  Restored the constructor-recursive fuel implementation; its module build
  passes. A future correspondence proof must keep an executable output
  construction or replace `Named.lower` with a codegen-supported mutual
  recursion and prove that implementation equivalent. The focused registered
  CTest selection passed 2/2 after restoration (`lean_build` 1.06s,
  `lean_NameLowering` 7.62s).
  After the audit fix, `examples/polymorphic_recursion.nlisp` generated and
  passed a Lean poly certificate and then passed independent replay without
  running C. This confirms the audit change on a polymorphic path; larger
  `polymorphism`/`math_macros` resource failures and shared-format integration
  remain open.

Follow-up: added `MacroAwareParameterizedExpansionChainInEnvironment.recode_when_safe`.
For two `BindingCode`s instantiating one shared abstract rule environment, it
transports a whole nested-macro chain when the destination code supplies
`MacroAwareCopyTreeSafe` for every hole environment produced by a successful
match of the fixed parameter list.
Rule selection is transported by abstract rule membership and the reference
fuel bound is code-invariant. Lean 4.8.0 build and direct regression
elaboration passed; the theorem's axiom audit is `[propext, Quot.sound]`.
This is conditional on destination copy-safety and does not yet derive that
obligation from a code-independent binder interface; special-form dispatch and
generated-binder scope/freshness are still open.

Follow-up: introduced `AbstractMacroAwareCopyTreeSafe` with a code-independent
dispatch guard over spellings and hole keys. Its `instantiate` construction
derives concrete copier safety for any `BindingCode`, including preservation of
protected registered macro heads. The macro-aware finite-chain relation now
stores the abstract predicate, so `MacroAwareParameterizedExpansionChainInEnvironment.recode`
no longer needs destination-specific safety evidence. Lean 4.8.0 module build
and direct regression elaboration pass. The `instantiate` construction axiom
audit is `[propext]`; chain recoding is `[propext, Quot.sound]`. This still
excludes special-form dispatch and generated-binder scope/freshness.
Added `expands_macroAware_parameters_cross_instantiations`, which packages
the production `Expands` results in both realizations from one abstract chain;
its audit is `[propext, Quot.sound, Classical.choice]`. The regression file
elaborates this paired semantic result.
  Added two direct `checkSharedDAG` negative fixtures: a generated binder
  token changed by one and a copied `let` annotation changed from `Integer` to
  `Boolean`. Both reduce to rejection through production `checkStep`; direct
  Lean elaboration passed and CTest passed 2/2 (`lean_build` 0.35s, negative
  test 1.42s). This checks exact output integrity for the mutated fields, not
  general type preservation. Broader source/type/scope mutations remain open.
  Added a copied-literal-value mutation and a positive control using the
  unchanged generated output. Direct Lean elaboration passed and the focused
  negative CTest selection passed 2/2 including `lean_build` (0.36s and
  1.91s). Exact checker comparison is now exercised for binder token, type
  annotation, and literal value. Arbitrary type/scope preservation remains
  unproved; SSH port 8022 was still refusing connections, so remote memory and
  Lean verification remain pending.
  The full registered `lean_proof_sharing_` CTest selection subsequently passed
  17/17 in 34.84s including the build fixture, and the CRLF-aware diff check
  passed. Full repository tests and the broader open research requirements
  remain outstanding.
  Full `ctest --test-dir build --output-on-failure` completed 2026-12-06 in
  1400.14s with 48/49 passing. `lean_bridge` passed (565.12s), and all Lean,
  proof-sharing, and runtime tests passed. `poly_bridge` alone failed (620.16s):
  `polymorphism` and `math_macros` hit their 180s subprocess timeouts, while
  `polymorphic_recursion` passed. Peak observed Lean RSS was about 1.77GiB;
  host available RAM briefly fell to about 697MiB with 1.1GiB swap used.
  SSH port 8022 still refused connections, so Termux memory/build evidence is
  missing. Investigate poly modular-verifier runtime and preserve this failure
  in the final test audit; do not treat the repository test suite as green.
  A fresh direct `polymorphic_recursion` poly verification using the current
  four-declaration module split passed in 68.95s (59.96s user, 7.66s system),
  producing `/tmp/nlisp-poly-recursion-baseline.lean`. This is a passing-path
  runtime baseline; its peak RSS was not measured.
  A direct `polymorphism` run without the CTest timeout ended after 217.61s
  with Lean status 137 at modular Part44. Observed RSS was about 2.27GiB while
  available memory fell to 132MiB and swap use reached about 2.3GiB. The
  generated 80,980-byte proof has 57 chained modules; reconstructing the exact
  split maps Part44 to the 195-byte `sourceBodyLowered1 := by rfl` theorem.
  This points to accumulated imported environment/resource pressure, although
  there is no kernel OOM log proving the termination cause. Redesign the
  module import/audit strategy before relaxing the 180s bridge timeout.
  Added module index, module source size, and declaration names to abnormal
  Lean-process diagnostics. The focused failure-context regression and the
  preamble-axiom-audit regression both passed in 9.28s. This is diagnostic
  support only; the accumulated environment memory problem remains open.
  Shared-DAG CLI integration is now implemented end-to-end: a direct checked
  shared expansion certificate is accepted by `ProcessSharedDAGCertificate`,
  bundle metadata records `shared-dag-v1`, and independent replay regenerates
  and checks that proof without invoking C. The focused CLI/generation/replay
  test passed (48.50s), and `lake build NLisp` passed all 78 targets. Follow-up
  remains on generalized typed/source preservation, the full binding-interface
  sufficiency and necessity theorems, cost/size guarantees, and comparative
  benchmarks. Termux verification still awaits an SSH listener on port 8022.
  The harness now compares tree and shared-DAG formats for certificate
  generation, reexecution replay, and independent replay. The one-run Lean
  4.8.0 Linux smoke data is saved at
  `benchmarks/shared-dag-linux-smoke-2026-12-06.csv`: factorial bundle size was
  +4.4% for DAG with essentially tied runtime; macros size was +0.08%, with
  generation/replay roughly 27% faster. This is exploratory single-run
  evidence only; interface payload and checker-step instrumentation are still
  missing, and repeated multi-machine comparison remains needed.
  The generator now interns repeated list subtrees as named `Tree` definitions
  in the shared-DAG proof source. Three runs per encoding on `macros` passed
  generation, reexecution replay, and independent replay. Raw results are in
  `benchmarks/shared-dag-macros-linux-repeat3-2026-12-06.csv`: total bundle
  size 233,395 -> 227,233 bytes (-2.64%); median generation 70.14 -> 59.37s,
  reexecution verification 70.59 -> 59.39s, independent verification 71.51 ->
  59.25s. RSS samples remained similar. This is evidence for one example, not
  a bound; the factorial sample still grew in size.
  After the user reopened SSH, the local source archive was copied into a
  separate Termux shared-home verification directory. Debian PRoot reported
  Lean 4.8.0 aarch64. Clean `lake build NLisp` completed; CMake configured and
  the C `nlisp` executable built; ProofSharing CTest passed 17/17 in 96.11s,
  and the seven C runtime tests passed. Termux had 5.4GiB RAM, 6GiB swap, and
  1.2–2.6GiB available RAM during compilation; swap use reached about 1.9GiB
  and the maximum observed Lean RSS was about 640MiB. CMake used Termux Python
  3.13.13 via the shared path. On task resumption, the current source snapshot
  was rebuilt in a fresh `build-resume` directory: Lean succeeded, CMake and
  the C target succeeded, ProofSharing CTest passed 17/17 in 96.76s, and the
  runtime `run` tests passed 7/7 in 26.56s. A stale CMake cache first failed
  because it named a different source path; the fresh build directory fixed
  this. Full remote repository CTest and a repeated multi-device benchmark
  remain outstanding. During synchronization, the archive was also extracted
  into Termux `~/NLisp` by a path mistake, updating that directory's source to
  the local snapshot; local `/home/nagatoyuki/NLisp` remains canonical, and
  compilation/tests ran from the separate verification copy.
  After adding `copyOutputWithHoles_commutes_instantiation` and composing it
  with the production copier as `copyWithMacros_abstract_external_holes_instantiates`,
  the source was transferred again to that verification copy. Debian PRoot
  rebuilt `NLisp.ProofSharing.AbstractCopierTransport`, and the matching CTest
  passed 2/2 (including its Lean build dependency). Locally, the module build,
  direct regression file, and matching CTest also passed; the bridge audit
  reports `[propext, Classical.choice, Quot.sound]`. The subsequent sibling-list
  `copyManyWithMacros_abstract_external_holes_instantiates` extension was also
  rebuilt locally and remotely, and its focused CTest passed 2/2 on each.
  The final local `lake build NLisp` passed all 78 targets, and
  `git -c core.whitespace=cr-at-eol diff --check` passed.
  The subsequent rename-to-abstract-binding and singleton generated-reference
  theorems were rebuilt from the latest snapshot in Debian PRoot; focused
  RuleTransport CTest passed 2/2 there, including `lean_build`.
  The final full local `lake build NLisp` passed all 78 targets, followed by a
  clean CRLF-aware `git diff --check`.
  The arbitrary atom-only-pattern offset/reference extension was subsequently
  synchronized to the Termux verification copy; its Debian PRoot RuleTransport
  build succeeded and focused CTest passed 2/2.
  The final local `lake build NLisp` passed all 78 targets, followed by a clean
  CRLF-aware `git diff --check`.
  Latest let-body increment: `let_atom_body_reference_realizes_binding` and
  its `CopierLetCopyEvidence.atom_body_reference_realizes_binding` wrapper now
  connect the copied body atom, the concrete extended rename lookup, and an
  abstract binding realization. The wrapper's axiom audit is `[propext]`.
  `lake build NLisp.ProofSharing.ReferenceTree` and direct compilation of
  `tests/ProofSharing/ReferenceTree.lean` passed. The rename lookup and its
  correspondence to a particular generated name/offset remain premises or
  separate open obligations; this is not whole-let transport. Termux's
  dedicated Debian PRoot copy rebuilt `NLisp.ProofSharing.ReferenceTree`,
  elaborated its direct regression source, and passed the focused CTest 2/2.
  The local focused CTest also passed 2/2, and CRLF-aware `git diff --check`
  passed.
  Latest binder-name step: `CMacroCopy.binder_atom_success_records_lookup`
  extracts from a successful atom binder the exact source-name-to-generated-
  atom environment entry and one-step counter advance. Its axiom audit is
  `[propext]`; a closed counter-30/token-95 regression example passes.
  `lake build NLisp.ProofSharing.RuleTransport` built all 15 dependencies,
  direct RuleTransport elaboration passed, and local focused CTest passed 2/2
  (full build fixture 446.20 s). The latest source snapshot was transferred to
  the dedicated Termux copy; Debian PRoot rebuilt RuleTransport, elaborated
  the direct test, and passed CTest 2/2 (full build fixture 263.00 s). During
  remote verification Lean RSS was about 597 MiB for the large copier import;
  while full targets ran in parallel, available RAM was about 1.5 GiB. This is
  a single-binder environment fact and is not yet an arbitrary-let-list
  name/offset correspondence theorem.

### Termux reconnection and ReferenceTree revalidation (2026-12-06)

- SSH to `u0_a288@192.168.40.62:8022` succeeded with the configured pinned
  host key and identity. The local canonical tree was archived and transferred
  to the dedicated `NLisp-local-verify-20261206` copy; Debian PRoot reported
  Lake 5.0.0 with Lean 4.8.0.
- On that latest snapshot, `lake build NLisp.ProofSharing.ReferenceTree` and
  direct elaboration of `tests/ProofSharing/ReferenceTree.lean` succeeded.
  Focused CTest `lean_proof_sharing_reference_tree` passed 2/2 (the build
  fixture and focused regression, 7.75s total). Afterward `free -h` reported
  5.4 GiB RAM total, 2.6 GiB available, and 1.4 GiB of 6.0 GiB swap used.
  This confirms that the auxiliary environment can check the current module
  and regression source; it does not validate the full repository suite or
  overcome proof-scope gaps in T1.
- The earlier one-row `copyBindingsWithMacros` attempt was removed after its
  proof did not elaborate. It was superseded by the arbitrary atom-row result
  recorded below; no theorem from the failed attempt is claimed. T1 remains
  incomplete because whole-derivation transport, typing/freshness preservation,
  cross-scope shadowing, and composition across rule/macro dispatch are open.
- Strengthened the concrete `sequentialLetBindings` regression: in addition
  to matching emitted binder tokens `[95, 101]` with interface offsets `[0, 2]`,
  it now proves the actual final rename environment maps `x` to token 95 and
  `z` to token 101. The first initializer is a lambda that consumes an
  additional fresh counter, so the second binder's offset is non-contiguous.
  The test obtains the environment equality by comparing the successful
  production `copyBindingsWithMacros` result with its computed concrete tuple.
  Local direct Lean elaboration and focused CTest passed 2/2 (8.67s total).
  The updated snapshot was retransferred to the dedicated Termux copy; Debian
  PRoot direct elaboration and focused CTest passed 2/2 (7.87s total). At the
  end of remote validation, 2.6 GiB of 5.4 GiB RAM was available. This is a
  strengthened executable regression for one two-binding case, not yet a
  universally quantified name-to-offset theorem.

### General atom-row let transport (2026-12-06)

- Added `copyBindingsWithMacros_atom_environment` and
  `copyBindingsWithMacros_atom_environment_generated_lookup` in
  `NLisp/ProofSharing/RuleTransport.lean`. For any successful copy over
  `AtomBindingRows`, the first theorem characterizes the complete final rename
  environment as the emitted source/copy pairs in stack order followed by the
  initial environment. With a `CheckedBindingSchedule` and distinct source
  names, the second theorem proves that looking up any source binder in the
  actual final environment yields its emitted atom at the corresponding
  non-contiguous generated offset, below the total fresh advance. Initializer
  copies may themselves allocate binders. Scope: binder names must be atoms,
  names must be distinct, and the counter schedule must be checked. This does
  not prove typing or whole derivation transport.
- Axiom audits: the exact rename-environment theorem uses
  `[propext, Quot.sound]`; the schedule-to-offset theorem uses
  `[propext, Quot.sound, Classical.choice]` through existing checked-profile
  machinery. No custom axiom or `sorry` was introduced.
- The ReferenceTree regression applies the general theorem to two sequential
  bindings where the first initializer is a lambda. It proves `x` resolves to
  generated offset 0/token 95 and `z` to offset 2/token 101. Local direct
  elaboration succeeded; focused RuleTransport and ReferenceTree CTest passed
  3/3 including the full build fixture (13.64s final focused run). CRLF-aware
  `git diff --check` passed.
- The latest snapshot was transferred to the separate Termux verification
  copy. Debian PRoot (Lake 5.0.0, Lean 4.8.0) rebuilt RuleTransport, elaborated
  the test, and passed ReferenceTree CTest 2/2 (65.10s including build) and
  RuleTransport CTest 2/2 (6.20s). Post-run memory was 2.7 GiB available of
  5.4 GiB RAM, with 1.6 GiB of 6.0 GiB swap used. This does not verify the full
  repository suite or close the remaining derivation-transport obligations.

### Generated let-body reference bridge (2026-12-06)

- Added `CopierLetCopyEvidence.atom_body_reference_realizes_generated` in
  `NLisp/ProofSharing/ReferenceTree.lean`. It composes the arbitrary atom-row
  environment/offset theorem with the successful copied-let body relation: when
  the body is a reference to one of the distinct atom binders, the copied body
  equals its concrete `BindingInstantiation` realization at the generated
  offset found in the production rename environment.
- The sequential-let regression exercises this bridge for `z`: the lambda in
  the earlier initializer advances the schedule, the actual body lookup selects
  token 101, the generated offset is 2, and the copied body equals its
  instantiation. Direct Lean elaboration and local focused CTest passed; focused
  CTest was 3/3 including the build fixture (18.92s).
- The latest snapshot was retransferred and checked in Termux Debian PRoot
  (Lean 4.8.0): ReferenceTree target build and direct Lean elaboration passed;
  focused CTest passed 3/3 (27.24s). Post-run memory: 2.6 GiB available of
  5.4 GiB RAM; 1.5 GiB of 6.0 GiB swap used. The bridge's audit depends on
  `[propext, Quot.sound, Classical.choice]`, inherited from checked schedule
  selection; no custom axiom or `sorry` was added. Full derivation transport
  and its typing/freshness obligations remain open.

### Arbitrary literal-body checker step (2026-12-06)

- Added `checkStep_literal_tree_instantiation` in
  `NLisp/ProofSharing/AbstractCopierTransport.lean`. It lifts arbitrary
  branching abstract-body copying through the real rule matcher and
  `ExpansionCertificate.checkStep` for a zero-argument literal macro. Its
  premises require ordinary-dispatch safety at every concrete list node and
  the explicit production fuel bound; the result is the instantiation of the
  abstract origin-updated body. This is one complete `checkStep` transport
  branch, without substitutions, generated binders, recursive expansion, or
  special-form cases.
- Direct Lean elaboration passed, the theorem audit reports
  `[propext, Quot.sound, Classical.choice]`, focused CTest passed 2/2 including
  the build fixture (2.81s), and CRLF-aware `git diff --check` passed. The
  latest snapshot was transferred to Termux; Debian PRoot Lean 4.8.0 rebuilt
  `AbstractCopierTransport`, elaborated the direct test, and passed focused
  CTest 2/2 (10.77s). Post-run memory: 2.2 GiB available of 5.4 GiB RAM and
  1.5 GiB of 6.0 GiB swap used. This remains a single binder-free macro-step
  case and does not discharge full T1 derivation transport.

### Captured-hole checker step (2026-12-06)

- Added `checkStep_hole_tree_instantiation`, which combines the production
  `matchRule` result for a one-parameter macro with
  `copyWithMacros_abstract_external_holes_instantiates`. For every body
  satisfying ordinary-dispatch safety, the accepted `checkStep` output is the
  concrete instantiation of the same abstract body with its captured argument
  substituted. This lifts the checker-level result to one actual substitution
  and arbitrary branching body shape. Capture trees are inserted unchanged;
  recursive macro expansion within them is outside this step.
- The theorem's audit remains `[propext, Quot.sound, Classical.choice]`.
  Direct Lean elaboration passed and focused local CTest passed 2/2, including
  the build fixture (2.90s); `git diff --check` passed. Termux Debian PRoot
  verification also passed: target build and direct Lean elaboration succeeded,
  and focused CTest passed 2/2 (8.65s). Post-run memory was 2.2 GiB available
  of 5.4 GiB RAM with 1.5 GiB of 6.0 GiB swap used.

### Fixed-arity checker transport (2026-12-06)

- Added `checkStep_parameters_tree_instantiation`. It is parameterized over
  arbitrary abstract parameter and argument lists and an explicit successful
  `abstractHoleEntries` result. The proof uses `matchRule_instantiation` to
  show that the concrete rule matcher creates the same abstractly specified
  captured-hole environment, then composes with the production copier
  commutation theorem. This is arbitrary-arity substitution for one
  binder-free macro step, not yet typed substitution or a multi-step proof.
- Axiom dependencies: `[propext, Quot.sound, Classical.choice]`. Local direct
  Lean elaboration passed and focused CTest passed 2/2 (2.77s including the
  build fixture); `git diff --check` passed. The latest snapshot was also
  checked in Termux Debian PRoot with Lean 4.8.0: target build, direct
  elaboration, and focused CTest passed 2/2 (9.90s). Post-run memory was
  2.3 GiB available of 5.4 GiB RAM, with 1.5 GiB of 6.0 GiB swap used.
- Added a closed two-parameter regression: `x` captures an atom and `y`
  captures a nested list, and both references occur in a branching body. The
  actual `checkStep` is proved accepted for arbitrary `BindingCode`, with the
  expected abstract substitution table and concrete fuel bound. Local direct
  Lean elaboration and focused CTest passed 2/2 (2.76s); CRLF-aware diff check
  passed. The latest snapshot was transferred to Termux and verified with Lean
  4.8.0: target build and direct elaboration passed, focused CTest passed 2/2
  (4.83s), and post-run memory was 2.3 GiB available of 5.4 GiB RAM with
  1.5 GiB of 6.0 GiB swap used.
- Added direct `SharedDAGCertificate.checkSharedDAGFresh` boundary negatives:
  overlapping half-open generated intervals are rejected, while adjacent
  intervals are accepted. The direct Negative.lean elaboration passed and the
  focused negative/transport CTest selection passed 3/3 including the build
  fixture (4.40s); CRLF-aware `git diff --check` passed. The latest snapshot was
  transferred and verified in Termux Debian PRoot: direct Lean elaboration of
  both transport and negative tests passed; focused CTest passed 3/3 (7.68s).
  Post-run available memory was 1.7 GiB of 5.4 GiB RAM and 1.2 GiB of 6.0 GiB
  swap was used.

### Explicit `Expands` witness for parameterized macro transport (2026-12-06)

- Added `expands_parameters_tree_instantiation`. From the arbitrary-arity
  checker theorem, it invokes `ExpansionCertificate.checkStep_sound` and
  constructs an explicit `CExpansion.Expands.macroStep` witness. This records
  the concrete rule membership, the actual matcher-produced hole table, and
  the `copyWithMacros` equality, so the T1 result crosses the boolean-checker
  boundary into the existing operational semantics.
- The closed two-parameter atom/nested-list regression now also proves the
  resulting `Expands` proposition. Local direct elaboration and focused CTest
  passed 2/2 (3.63s); the theorem audit is
  `[propext, Quot.sound, Classical.choice]`. The latest snapshot was verified
  in Termux Debian PRoot with Lean 4.8.0: module build and direct elaboration
  of transport and negative tests passed; focused CTest passed 3/3 (12.29s).
  Post-run memory was 1.6 GiB available of 5.4 GiB RAM with 1.2 GiB of 6.0
  GiB swap used.

### Two-step captured-call composition (2026-12-06)

- Added `expands_parameters_two_steps_instantiation`, composing two transported
  invocations of one abstract parameterized rule through an explicit abstract
  endpoint equality. A concrete regression has the first invocation capture
  and return an inner macro call unchanged, then expands that call in the
  second step, proving an actual two-step `CExpansion.Expands` chain.
- Direct Lean elaboration and focused CTest passed 2/2 (3.75s); the two-step
  theorem audit reports `[propext, Quot.sound, Classical.choice]`. Termux
  Debian PRoot also rebuilt the module, elaborated the direct test, and passed
  focused CTest 2/2 (9.26s) with Lean 4.8.0. Post-run memory was 1.7 GiB
  available of 5.4 GiB RAM, with 1.2 GiB of 6.0 GiB swap used.

### Finite-chain composition for one abstract parameterized rule (2026-12-06)

- Generalized the two-step example to the inductive relation
  `ParameterizedExpansionChain` and theorem
  `expands_parameters_finite_chain`. Each link carries successful abstract
  hole matching, ordinary-dispatch safety, sufficient concrete fuel, and an
  explicit abstract endpoint join. Induction composes the production
  checker-to-`CExpansion.Expands` theorem for every finite chain length.
- Local `lake build NLisp.ProofSharing.AbstractCopierTransport`, direct test
  elaboration, and focused CTest passed; CTest was 2/2 including the build
  fixture (4.23s). `#print axioms` reports
  `[propext, Quot.sound, Classical.choice]`, inherited from the existing
  checker soundness path. This remains one fixed binder-free rule with one
  `BindingCode` and externally supplied joins/safety/fuel evidence; it does
  not prove general rule changes, generated-binder or typing transport, nor
  interface inference. The latest snapshot was transferred to the dedicated
  Termux copy and verified under Debian PRoot Lean 4.8.0: module build and
  direct elaboration passed; focused CTest passed 2/2 including the build
  fixture (11.89s). Post-run memory was 2.1 GiB available RAM of 5.4 GiB,
  with 1.7 GiB swap used of 6.0 GiB.

### Cross-binding-code finite-chain reuse (2026-12-06)

- Proved that `treeNodeCount`, the actual neutral dispatch guard, and
  `referenceTreeFuel` are invariant under changing `BindingCode` while keeping
  the abstract tree fixed. `ParameterizedExpansionChain.recode` therefore
  moves a checked finite chain to another identity realization without
  repeating its abstract hole-match or endpoint-join arguments.
- Added `expands_parameters_finite_chain_cross_instantiations`, which returns
  actual `CExpansion.Expands` derivations in both codes from the same chain.
  A concrete external-atom example is included. Local target build, direct
  test elaboration, and focused CTest passed; CTest was 2/2 including the build
  fixture (3.87s). The theorem's axiom set remains
  `[propext, Quot.sound, Classical.choice]` through checker soundness. The
  newest snapshot was transferred to the dedicated Termux copy and verified
  under Debian PRoot Lean 4.8.0: module build and direct elaboration passed;
  focused CTest passed 2/2 including the build fixture (10.43s). Post-run
  memory was 2.1 GiB available RAM of 5.4 GiB, with 1.7 GiB swap used of
  6.0 GiB. The result still fixes one binder-free macro rule and does not
  infer compatibility from a `BindingInterface`; generated binders, typing,
  and general multi-rule derivations remain open.

### Generated-offset interface realization (2026-12-06)

- Added `checkGeneratedOffsetProfile_realizes_generated_tokens`. When the
  interface offset gate accepts a checked profile, every listed generated
  binder offset is within the declared fresh interval, realized generated
  token IDs are pairwise distinct, and none collides with a source-class token
  (`token % 3 = 1`). A concrete abstraction test applies the theorem to the
  profiled atomic let schedule. The axiom audit is
  `[propext, Quot.sound, Classical.choice]`, inherited from profile
  classification and list equality.
- Local `lake build NLisp.ProofSharing.Instantiation`, direct
  `Abstraction.lean` elaboration, and focused CTest passed; CTest was 2/2
  including the build fixture (99.36s). The latest snapshot was transferred to
  the dedicated Termux copy and verified under Debian PRoot Lean 4.8.0: module
  build and direct elaboration passed; focused CTest passed 2/2 including the
  build fixture (74.52s). Post-run memory was 2.1 GiB available RAM of 5.4
  GiB, with 1.6 GiB swap used of 6.0 GiB. This proves generated identity
  freshness from the recorded offset profile; type, name, scope-path, rule,
  and external-slot compatibility are not established by it.

### Typed-let interface metadata to copied-binder correspondence (2026-12-06)

- Added `materializeGeneratedBindings_metadata` and
  `materializeFreshProfile_metadata`, then composed them with checked let
  schedules in `materializedCheckedLet_binders_match_copied_bindings`. For a
  successfully extracted and materialized typed-let interface plus an
  accepted C `copyBindingsWithMacros` run, the interface's binder name/type/
  scope-path sequence equals the extracted source metadata, and its realized
  fresh-token sequence equals the actual emitted binder-token sequence.
- A concrete one-binding typed-let regression verifies name `x`, type
  `Integer` parsed as `.integer`, empty scope path, offset 0, and emitted token
  17 at fresh base 4. Axiom audit is `[propext, Classical.choice, Quot.sound]`
  through the existing checked copier profile. Local module build, direct
  `Abstraction.lean` elaboration, and focused CTest passed 2/2 including the
  build fixture (98.69s). The newest snapshot was transferred to the dedicated
  Termux copy and verified under Debian PRoot Lean 4.8.0: module build and
  direct elaboration passed; focused CTest passed 2/2 including the build
  fixture (70.42s). Post-run memory was 2.1 GiB available RAM of 5.4 GiB,
  with 1.6 GiB swap used of 6.0 GiB. This is a typed-let grammar result under
  a caller-supplied scope path and checked profile; automatic scope discovery,
  arbitrary binder forms, and whole derivation type preservation remain open.

### Typed-match interface metadata to copied-binder correspondence (2026-12-06)

- Added `materializedCheckedMatch_metadata_matches_extraction` and the
  combined `materializedCheckedMatch_binders_match_copied_metadata`. For
  supported typed match cases, the interface binder name/type/scope-path list
  is exactly the metadata extracted from the same checked recursive copier
  sources; the existing offset theorem and C `copyCasesWithMacros` token
  sequence complete the three-way correspondence.
- The concrete `Cons x xs` test uses scrutinee type `List Integer` and checks
  metadata `(x, Integer, [0])`, `(xs, List Integer, [0])`, offsets 0 and 1,
  and emitted tokens 17 and 20 at fresh base 4. The combined theorem's axiom
  set is `[propext, Quot.sound, Classical.choice]`. Local module build, direct
  `Abstraction.lean` elaboration, and focused CTest passed 2/2 including the
  build fixture (99.94s). The latest snapshot was revalidated in Termux Debian
  PRoot with Lean 4.8.0: module build, direct elaboration, and focused CTest
  passed 2/2 (6.37s). Post-run memory was 2.1 GiB available RAM (5.4 GiB
  total) and 1.7 GiB swap used (6.0 GiB total).
  Supported constructor typing and caller-supplied outer scope path remain
  limitations; arbitrary constructor environments and whole match typing
  preservation remain open.

### C/Python expansion-format selector (2026-12-06)

- Added `--expansion-format tree|shared` to `tools/verify_lean.py`; tree stays
  the default and `--mode` selection is unchanged. The old
  `--shared-expansion-certificate` flag is retained as a hidden compatibility
  alias. README documents the selector and current scope: the compressor uses
  the single structural strategy, and no unified stats output is provided yet.
- Added CLI tests for shared-format generation and rejection with
  `--mode termination`. Both passed (2 tests, 26.543s). The existing test of
  the legacy flag also passed: it generated a shared certificate, checked the
  recorded format and direct checker proof, and independently replayed it with
  `--nlisp NO_SUCH_EXECUTABLE` (1 test, 52.394s). Python bytecode compilation
  passed. The broad `lean_bridge` CTest was interrupted after running without
  output for several minutes; the targeted integration tests above passed.
- The latest snapshot was transferred to the dedicated Termux copy and checked
  in Debian PRoot with Lean 4.8.0/Lake 5.0.0. Python bytecode compilation and
  all three targeted CLI tests passed in 535.758s with
  `NLISP_TEST_TIMEOUT=300`; the independent replay test confirms the shared
  certificate verifies with `--nlisp NO_SUCH_EXECUTABLE`. Post-run memory was
  2.1 GiB available RAM (5.4 GiB total) and 1.7 GiB swap used (6.0 GiB total).
  The run used the dedicated `NLisp-local-verify-20261206` copy, leaving the
  local repository as the canonical source. The broad `lean_bridge` CTest is
  still unverified as a whole.

### T1 step transport in an extended rule environment (2026-12-06)

- Added `checkStep_parameters_tree_instantiation_in_environment` and
  `expands_parameters_tree_instantiation_in_environment`. A selected
  parameterized rule at origin 0 can now be transported when it is a member of
  an arbitrary concrete rule list; all rules contribute to the production
  macro-dispatch guard, represented by an explicit `NeutralCopyTreeSafe`
  premise. A test includes an unrelated second macro rule and proves the
  selected step in the full environment.
- Both new theorems audit to `[propext, Quot.sound, Classical.choice]`, through
  the existing production checker soundness and copier machinery. Local module
  build and direct test elaboration passed; focused CTest passed 2/2 (4.66s).
  The changed module and test were copied to the dedicated Termux verification
  tree; Debian PRoot Lean 4.8.0 build, direct elaboration, and focused CTest
  passed 2/2 (14.67s). Post-run memory was 2.0 GiB available RAM (5.4 GiB
  total) and 1.6 GiB swap used (6.0 GiB total).
- This removes the singleton-rule-list restriction for a single transported
  step, but still requires the selected abstract rule shape, origin 0, and a
  separately supplied dispatch-safety premise. Finite-chain composition in
  varying rule environments, generated binders, type preservation, and full
  derivation transport remain open.

### Finite-chain composition in an arbitrary fixed rule environment (2026-12-06)

- Added `ParameterizedExpansionChainInEnvironment`, whose edges each carry
  selected-rule membership, an abstract fixed-arity hole match, dispatch
  safety under the entire concrete environment, and a copier fuel bound.
  `expands_parameters_finite_chain_in_environment` composes the production
  `Expands` steps using explicit abstract endpoint joins.
- Reworked the unrelated-rule example to construct the environment-indexed
  chain itself, so it exercises the new composition path. The theorem's axiom
  set is `[propext, Quot.sound, Classical.choice]`. Local module build and
  direct test elaboration passed; focused CTest passed 2/2 (5.07s). The latest
  source and test were transferred to Termux Debian PRoot with Lean 4.8.0;
  build, direct elaboration, and focused CTest passed 2/2 (11.67s). Post-run
  memory was 2.0 GiB available RAM (5.4 GiB total), with 1.6 GiB swap used
  (6.0 GiB total).
- The rule environment is fixed across the chain, and each edge still uses
  the same parameterized rule at origin zero. Varying environments, generated
  binder and type transport, and arbitrary `Expands` derivations remain open.

### Paired chain reuse across two rule and identity environments (2026-12-06)

- Added `PairedParameterizedExpansionChain`, which shares the abstract
  parameter/argument match and abstract endpoints while recording separate
  selected-rule membership, full-environment dispatch safety, and sufficient
  fuel for each of two destination `BindingCode`s and rule lists.
  `expands_paired_parameters_finite_chain` proves that the same chain yields
  `Expands` in both environments, composing each side independently.
- The test uses different token encodings and distinct extra macro rules in
  the two environments. Local build and direct test elaboration passed;
  focused CTest passed 2/2 (4.86s). Termux Debian PRoot Lean 4.8.0 revalidation
  passed build, direct elaboration, and focused CTest 2/2 (14.88s). Post-run
  memory was 2.0 GiB available RAM (5.4 GiB total), with 1.6 GiB swap used
  (6.0 GiB total). The theorem audits to `[propext, Quot.sound,
  Classical.choice]`.
- This is a conditional two-environment sufficiency theorem: it requires the
  destination rule-membership and copier-safety evidence per edge. It does not
  derive those facts from `BindingInterface`, validate typed compatibility,
  or transport generated binders and arbitrary expansion derivations.
- Added a concrete two-step test using the same abstract identity macro in
  two distinct `BindingCode`s and different unrelated rule entries. The first
  copied body returns a nested macro call, which is joined to the second
  invocation; both destination derivations are produced by the paired chain
  theorem. Local focused CTest passed 2/2 (5.13s), and Termux Debian PRoot
  Lean 4.8.0 passed build, direct elaboration, and CTest 2/2 (4.55s). Remote
  post-run memory was 2.0 GiB available RAM and 1.6 GiB swap used. This tests
  the append constructor across environments, while compatibility evidence
  remains explicit at each edge.

### BindingInterface rule evidence to T1 rule selection (2026-12-06)

- Added `BindingInterface.ruleDependency_mem_of_checked_footprint`. Given a
  dependency recorded in the interface and an accepted
  `checkRuleDependencyFootprint`, it derives that exact `(origin, rule)` pair
  is present in the concrete macro environment. The test uses a one-rule
  certificate and a populated `BindingInterface`; the axiom set is
  `[propext, Quot.sound]` through the existing footprint soundness theorem.
- Local module build, direct elaboration, and focused CTest passed 2/2
  (1.70s). Termux Debian PRoot Lean 4.8.0 revalidation passed build, direct
  elaboration, and focused CTest 2/2 (11.65s); post-run memory was 2.0 GiB
  available RAM and 1.7 GiB swap used.
- This supplies the T1 selected-rule membership premise from a semantically
  checked interface footprint. It does not establish structural interface
  validation alone as sufficient, nor derive hole matching, dispatch safety,
  freshness, visibility, or typed compatibility.

### Typed hole-slot schema consistency (2026-12-06)

- Added `checkHoleContractsAgainstInputs`: hole contract slots must be exactly
  `0 .. inputTypes.length - 1`, and their declared types must match
  `inputTypes` in order. This consistency gate is now included in
  `BindingInterface.nonGeneratedStructureWellFormedBool`; it rejects both a
  mistyped slot and a skipped slot. The soundness theorem returns both list
  equalities and audits to `[propext]`.
- Added positive and negative checks for a valid integer slot, a type mismatch,
  a nonzero initial slot, and the corresponding `checkInterfaceStructure`
  decisions. The changed `BindingInterface.lean`, extraction module, and test
  were transferred to Termux. Full local `ctest --test-dir build -R
  '^lean_proof_sharing_' --output-on-failure` passed 17/17 in 146.27s; the same
  suite passed in Termux Debian PRoot Lean 4.8.0, 17/17 in 163.20s. Remote
  post-run memory was 2.1 GiB available RAM and 1.7 GiB swap used.
- This verifies internal interface consistency only. It does not establish
  that the concrete captured argument terms inhabit those types or that
  substitution preserves a typed derivation.

### Abstract matcher preserves positional hole slots (2026-12-06)

- Added `abstractParameterNames` and `abstractHoleEntries_preserves_order` in
  `RuleTransport.lean`. If the abstract matcher succeeds, the hole table's
  key projection equals the pattern's atom parameter names in order, and its
  value projection equals the argument list in order. Together with the
  `BindingInterface` slot/type alignment checker, this connects positional
  contracts to the name-indexed substitution map used by the copier.
- A two-parameter example checks `x → left` and `y → [right]`, preserving
  names and argument tree order. The theorem audits to `[propext]`. Local
  module build, direct test elaboration, and focused CTest passed 2/2
  (47.14s including `lean_build`). Termux Debian PRoot Lean 4.8.0 passed the
  same checks 2/2 (39.50s); post-run memory was 2.0 GiB available RAM and
  1.7 GiB swap used.
- This establishes positional/name correspondence, not that the concrete
  argument terms have the interface's declared types. Type preservation for
  actual substitution remains open.

### BindingInterface boundary to typed macro-contract substitution (2026-12-06)

- Added `BindingInterface.checkMacroContract`, requiring its ordered hole
  schema, input type list, and output type to agree with a
  `TypedExpansion.MacroContract`. Its soundness theorem exposes each equality.
  `BindingInterface.macroContractInstantiation_hasType` then uses the existing
  typed substitution theorem to prove the instantiated contract body has the
  interface's declared output type in the destination context.
- Tests include a one-hole integer identity contract, a rejected boolean
  output declaration, and the instantiated body after replacing the hole with
  integer 42. The two bridge theorems audit to `[propext]`. Local module build,
  direct elaboration, and focused CTest passed 2/2 (108.26s including
  `lean_build`). Termux Debian PRoot Lean 4.8.0 passed the same checks 2/2
  (76.73s); post-run memory was 2.0 GiB available RAM and 1.7 GiB swap used.
- This proves type preservation for the typed contract's intrinsic
  substitution. It does not yet prove that the production C copier output is
  related to that instantiated typed body for arbitrary matched arguments.

### Interface slots aligned with matcher-produced holes (2026-12-06)

- Added `BindingInterface.abstractMatch_aligns_typed_contract_slots` in
  `RuleTransport.lean`. Given a checked interface/typed-contract boundary and
  a successful abstract match, it simultaneously proves: slot indices are
  `0 .. arity-1`; slot types equal the contract argument types; hole names
  equal the pattern parameter names in order; and captured trees equal the
  actual argument trees in order.
- The concrete two-slot test uses types `[Integer, List Integer]`, names
  `[x, y]`, and captures `[left, [right]]`. The theorem audits to
  `[propext]`. Local module build, direct test elaboration, and focused CTest
  passed 2/2 (47.69s). Termux Debian PRoot Lean 4.8.0 passed build, direct
  elaboration, and focused CTest 2/2 (37.55s); post-run memory was 2.0 GiB
  available RAM and 1.7 GiB swap used.
- This establishes slot/name/value ordering across the typed contract and C
  matcher. It does not prove that each concrete captured tree is represented
  by the typed substitution expression at the same position; that relation
  and C output preservation remain open.

### Checked interface output type on a production-backed CTypedStep (2026-12-06)

- Added `BindingInterface.cTypedStep_preserves_interface_output_type` in
  `RuleTransport.lean`. For a production-backed `CTypedStep`, a checked
  interface/contract boundary yields the existing C `Expands` derivation,
  types the erased typed output at the interface's declared output type, and
  retains the C-output/typed-output correspondence.
- The new theorem audits to `[propext]`. Local `lake build
  NLisp.ProofSharing.RuleTransport`, direct elaboration of
  `tests/ProofSharing/RuleTransport.lean`, and focused CTest passed; the CTest
  selection was 2/2 in 48.34s including `lean_build`. Termux Debian PRoot
  Lean 4.8.0 passed the updated build, direct elaboration, and focused CTest
  2/2; post-run memory was 2.0 GiB available RAM and 1.7 GiB swap used.
- This connects the checked output type to an already-established typed C
  step. It does not derive that step's captured-hole correspondence premise
  from the interface and typed substitution, so arbitrary matched captures
  and general derivation transport remain open.

### Typed argument reads survive named capture-table construction (2026-12-06)

- Added `TypedArgumentReads` and `TypedCaptureReads` plus
  `BindingInterface.matchedCaptures_preserve_typed_argument_reads` in
  `RuleTransport.lean`. If each concrete argument tree reads at its ordered
  typed slot, and the matcher's captured-value projection equals that argument
  list, the name-indexed capture table retains those read/type/erasure proofs
  position by position. The theorem also returns that interface input types
  equal the types of the typed invocation slots.
- Added a concrete one-slot boolean literal regression case. The new theorem
  audits to `[propext, Quot.sound, Classical.choice]`; the latter two come via
  the typed syntax erasure/equality layer. Local module build and direct test
  elaboration passed; focused CTest passed 2/2 in 46.56s including
  `lean_build`. Termux Debian PRoot Lean 4.8.0 passed build, direct test
  elaboration, and focused CTest 2/2; post-run memory was 2.0 GiB available
  RAM and 1.7 GiB swap used.
- This propagates per-invocation parser evidence through positional capture
  construction. At this point the read terms are not yet linked to a
  `TypedMacroStep.substitution`; the following result adds that link under an
  explicit per-invocation premise. Neither result by itself builds a full
  `CTypedStep` from a typed source derivation.

### Typed capture evidence aligned to a macro step substitution (2026-12-06)

- Added `typedSubstitutionSlots` and the axiom-free
  `typedSubstitutionSlots_types` theorem. The conversion enumerates a typed
  substitution in contract order, mapping each dependent `Var` to its erased
  replacement term.
- Added
  `BindingInterface.matchedCaptures_correspond_to_typed_substitution`, which
  specializes the capture propagation theorem to a `TypedMacroStep`. Under
  per-invocation typed reads showing each concrete source argument equals the
  corresponding substitution image, the result carries those exact reads and
  erasure equalities to the matcher's named hole table, and proves the slot
  type list equals the interface input type list.
- Added `holeEntries_preserves_argument_order` for the production
  `CExpansion.holeEntries`, with a concrete two-argument payload regression.
  The slot enumeration theorem is axiom-free; the capture propagation and
  substitution alignment theorems audit to `[propext, Quot.sound,
  Classical.choice]`; the production order theorem audits to `[propext]`.
  Local build/direct test and focused CTest passed (2/2, 46.99s). Termux
  Debian PRoot Lean 4.8.0 passed the same checks (2/2, 5.77s for CTest);
  post-run memory was 2.0 GiB available RAM and 1.7 GiB swap used.
- The remaining invocation premise is substantial: the source argument trees
  must be shown by a typed source elaboration/parser theorem to read as the
  substitution images. This result does not infer that from the interface
  types alone, nor yet construct a `CTypedStep` and transport a full derivation.

### Name lookup recovers typed capture evidence (2026-12-06)

- Added `lookupTypedCaptureSlot` and
  `TypedCaptureReads.lookup_typed_capture_slot`. The aligned lookup scans
  capture rows and typed slots in lockstep using the same first-match order as
  production `CMacroCopy.lookup`. Given a successful production lookup, the
  theorem returns the corresponding slot and its typed read/erasure proof.
- A direct one-hole regression queries the name `argument` and recovers the
  boolean slot/read evidence. The theorem audits to `[propext, Quot.sound,
  Classical.choice]`, inherited through typed syntax erasure/equality.
  Local build, direct test elaboration, and focused CTest passed 2/2 in
  46.43s. Termux Debian PRoot Lean 4.8.0 passed the same checks 2/2 in 6.70s;
  post-run memory was 2.0 GiB available RAM and 1.7 GiB swap used.
- This recovers the slot corresponding to a named capture. Matching that
  recovered position to a particular `Var` in a duplicate-hole preservation
  witness still requires a name-to-contract-slot assignment, which the current
  `HoleContract` schema does not itself contain.

### Named capture position tied to a typed substitution variable (2026-12-06)

- Added `typedSubstitutionSlots_get_var`: lookup in the enumerated substitution
  slots at a typed de Bruijn variable's index yields that variable's exact type
  and erased substitution image. Its audit reports `[propext]`.
- Extended `lookup_typed_capture_slot_index` to return the slot at the
  reported position in addition to the capture read evidence and bounds.
  Added `TypedCaptureReads.lookup_matches_substitution_var`, which combines
  named capture lookup, typed reads, and the substitution slot enumeration.
  Under the explicit premise that the successful name lookup position equals
  the typed variable index, it proves the captured tree reads as that exact
  substitution image. A concrete one-argument regression exercises the
  theorem. Its audit reports `[propext, Quot.sound, Classical.choice]` from
  the existing read/lookup layer.
- Local `lake build NLisp.ProofSharing.RuleTransport` and direct elaboration of
  `tests/ProofSharing/RuleTransport.lean` passed. After SCP transfer, Termux
  Debian PRoot Lean 4.8.0 passed the same direct elaboration and focused CTest
  2/2 (`lean_build` and `lean_proof_sharing_rule_transport`, 5.65s total).
  Local focused CTest also passed 2/2 in 48.04s. Termux post-run memory was
  1.8 GiB available RAM and 1.7 GiB swap used.
- Still open: derive the premise that a matched parameter's name lookup index
  equals the corresponding `TypedHoleDuplicationCondition` variable index
  from the selected rule AST and its parameter ordering. The theorem keeps
  this obligation explicit; it does not infer the typed argument parse from
  interface types alone, construct a complete typed step, or transport a
  whole expansion derivation.
- Added `cParameterNames` and `holeEntries_preserves_parameter_names` for the
  production `CExpansion.holeEntries`; successful matching preserves the
  parameter-name sequence in the generated hole table. A two-parameter
  production regression passes, and this ordering theorem audits to
  `[propext]`. Local and Termux Debian PRoot Lean 4.8.0 module builds, direct
  elaboration, and focused CTest passed 2/2 (47.91s locally; 6.43s remotely).
  Termux post-run memory was 1.8 GiB available RAM and 1.7 GiB swap used. This
  proves name-list order, but not yet the first-match index equation in the
  presence of repeated parameter names or the link from a typed variable to a
  printed parameter name.
- Added a negative edge-case regression showing that the production matcher
  accepts duplicate parameter names and `CMacroCopy.lookup` resolves the name
  to the first captured argument. Local direct elaboration and Termux direct
  elaboration plus focused CTest passed (2/2; 6.65s remotely); post-run memory
  was 1.8 GiB available RAM and 1.7 GiB swap used. This confirms that simple
  positional-name alignment is insufficient without a uniqueness condition
  or an explicit first-match name-to-slot map.
- Added `firstParameterIndex` and proved that `lookupTypedCaptureSlotIndex`
  returns the first occurrence, including when names repeat. The
  parameter-level composition `lookup_matches_substitution_var_by_parameters`
  now combines the actual production parameter walk, its ordered name list,
  typed capture reads, substitution slot enumeration, and an explicit
  `firstParameterIndex name names = some v.index` assignment. A one-argument
  regression uses this composition; duplicate-name examples confirm first
  index 0. The first-index theorem audits to `[propext, Quot.sound,
  Classical.choice]`, inherited through the existing tree equality/read layer.
  The parameter composition audits to `[propext, Quot.sound,
  Classical.choice]`. Local build/direct elaboration/focused CTest passed
  (2/2, latest CTest 7.20s); Termux Debian PRoot Lean 4.8.0 passed the same
  checks (2/2, 6.50s), ending with 1.8 GiB available RAM and 1.6 GiB swap
  used. The typed name-to-variable assignment remains an explicit premise:
  current interface fields do not encode it, and full selected-rule AST
  extraction plus derivation transport are not yet proved.
- Added concrete checks that `[x, x]` maps `x` to position zero, and changed
  the one-argument capture regression to use the production-parameter
  composition theorem rather than supplying a raw lookup position. Local
  build/direct elaboration/focused CTest and Termux Debian PRoot Lean 4.8.0
  build/direct elaboration/focused CTest all pass (2/2 locally in 7.20s and
  remotely in 6.50s). Termux ended with 1.8 GiB available RAM and 1.6 GiB swap
  used. The parameter composition audits to
  `[propext, Quot.sound, Classical.choice]`.
- Confirmed the C source parser rejects repeated typed-macro parameter names
  (`src/nlisp.c`, duplicate check in the `syntax-rules/typed` parser) and added
  a Python CLI regression for that rejection. Strengthened Lean's
  `ruleDependencyMetadata?` so interface rule dependencies require atom
  parameters with distinct names; it now exposes the ordered parameter names
  and arity. `ruleDependencyMetadata?_parameter_names` proves accepted
  metadata carries a duplicate-free name list, and
  `BindingInterface.ruleDependency_parameter_names_unique_of_checked_footprint`
  derives that fact from an accepted interface footprint. The duplicate AST
  accepted by the raw C matcher is rejected by the interface footprint
  checker. Axiom audit: `[propext, Quot.sound, Classical.choice]` for the
  footprint theorem. Local CTest passed 4/4 (syntax, build fixture, RuleTransport,
  InterfaceExtraction; 9.65s). After SCP transfer, Termux Debian PRoot Lean
  4.8.0 passed build, direct Lean checks, and those CTests 4/4 (23.75s); final
  memory was 1.8 GiB available RAM and 1.6 GiB swap used. The typed contract's
  variable-to-name assignment and whole-derivation transport are still open.
- Added `cTypedInputContracts?` and `typedRuleContractInfo?` to decode the
  rule's ordered `(name, Syntax type)` inputs and output type. The extractor
  rejects an input contract row whose name is out of parameter order. Added
  `BindingInterface.checkMacroContractAgainstRule`; its soundness theorem
  returns the exact agreement between the selected rule's input/output types,
  the typed `MacroContract`, and the interface boundary. Positive tests cover
  an integer identity rule; negative tests cover an out-of-order input name
  and mismatched boolean types. The theorem audits to
  `[propext, Classical.choice, Quot.sound]`. Local CTest passed 3/3
  (`syntax_run`, `lean_build`, `lean_proof_sharing_interface_extraction`; 3.74s).
  Termux Debian PRoot Lean 4.8.0 passed module build, direct test elaboration,
  and focused CTest 2/2 (8.74s); post-run memory was 1.8 GiB available RAM
  and 1.7 GiB swap used. This matches the rule's ordered type contract to the
  interface. The mapping from a particular named template occurrence to its
  typed `Var`, and general derivation transport, remain open.

- Composed the rule-AST checker with the production `CExpansion.holeEntries`
  walk in `BindingInterface.checkedRuleMatch_preserves_typed_captures`.
  Given the checked typed rule contract, a successful positional match, and
  typed reads for this invocation's arguments, the theorem returns the
  extracted AST type boundary and typed read evidence for the actual captured
  hole table. Added a Boolean identity-rule regression exercising that
  composition. `RuleTransport` module build and direct test elaboration passed;
  local focused CTest passed 2/2 (`lean_build` and
  `lean_proof_sharing_rule_transport`; 47.63s), and CRLF-aware
  `git diff --check` passed. Termux Debian PRoot Lean 4.8.0 module build and
  direct test elaboration passed; final memory was 1.8 GiB available RAM and
  1.7 GiB swap used. Remote CTest was not counted: the configured remote build
  tree reported no tests for the earlier narrow selection. This closes the
  AST-to-capture boundary only; mapping a particular template occurrence to
  its typed `Var`, transporting the full derivation, and T1 sufficiency remain
  open. The composed result inherits `[propext, Quot.sound, Classical.choice]`
  through the typed-read transport lemmas.
- Added a typed parameter-row environment and `NamedParameterVar`, then proved
  `NamedParameterVar.of_firstParameterIndex`: the first occurrence of a
  parameter name determines the corresponding de Bruijn variable, including
  the C lookup's first-match behavior. `readTyped_parameter_atom` and
  `readTyped_typedRuleParameter_atIndex` prove that a non-literal parameter
  atom in the checked rule's ordered typed rows is read as that variable.
  `TypedCaptureReads.typedRuleTemplateAtom_matches_invocation` composes this
  with `holeEntries` and invocation read evidence, showing that this template
  occurrence uses the captured argument's typed substitution image at the
  same slot. Regression coverage exercises a two-parameter second-slot lookup
  and a checked Boolean rule end to end. Local RuleTransport CTest passed 2/2
  (`lean_build` and `lean_proof_sharing_rule_transport`; 50.09s), and
  CRLF-aware `git diff --check` passed. Termux Debian PRoot Lean 4.8.0 module
  build and direct test elaboration passed; available RAM was 1.8 GiB and swap
  use 1.6 GiB. Remote CTest remains unavailable in the configured build tree
  (`No tests were found`). Axiom audit for the composed occurrence theorem:
  `[propext, Quot.sound, Classical.choice]`. This covers atomic parameter
  occurrences with explicit non-literal side conditions; general compound
  templates, binder scopes, whole-derivation transport, and T1 sufficiency
  remain open.
- Refined `TypedRuleContractInfo` to retain the ordered `(name, type)` input
  rows and prove their name/type projections equal the rule parameter list
  and contract input types. `NamedParameterVar.of_firstParameterIndex` now
  constructs the typed de Bruijn variable from the first name occurrence;
  `readTyped_typedRuleParameter_atIndex` derives the variable from the checked
  rule metadata and index. Regression tests cover both the two-slot second
  argument and a checked one-slot AST. Local RuleTransport CTest passed 2/2
  (`lean_build`, `lean_proof_sharing_rule_transport`; 8.60s). Termux Debian
  PRoot Lean 4.8.0 build and direct test elaboration passed; available RAM
  after verification was 1.8 GiB and swap use was 1.6 GiB. The AST-index
  theorem audits to `[propext, Quot.sound, Classical.choice]`; deriving the
  template's complete compound expression and transporting all derivations
  remain open.
- Added `readTyped_parameter_add`, composing two named parameter reads through
  the actual integer-add branch of `MacroContractPreservation.readTyped`. A
  regression verifies that `(+ x y)` in a two-slot integer parameter context
  reads as addition over `.var .zero` and `.var (.succ .zero)`. The theorem
  audit is `[propext, Quot.sound, Classical.choice]`. Local RuleTransport
  CTest passed 2/2 (`lean_build` and `lean_proof_sharing_rule_transport`;
  51.48s). Termux Debian PRoot Lean 4.8.0 module build and direct test
  elaboration passed; available RAM was 1.8 GiB and swap use 1.6 GiB. This
  establishes compound source-template reading only; equality between a
  copied compound invocation and its substituted contract expression remains
  open, along with binder constructs and whole-derivation transport.
- Closed one narrow part of that gap with `twoHoleIntegerAdd_copy_matches_substitution`:
  named parameter assignments now derive the two source reads, the production
  `supportedCopy` result is related to typed capture reads, and explicit
  substitution-image equalities establish that the copied `(+ x y)` reads as
  the substituted contract expression. A concrete two-integer regression is
  included; the theorem audit is `[propext, Quot.sound, Classical.choice]`.
  Local focused CTest passed 2/2 (`lean_build` and
  `lean_proof_sharing_rule_transport`; 50.65s on the first run and 9.50s on
  the incremental rerun). Termux Debian PRoot Lean 4.8.0 module build and the
  direct regression elaboration passed; available RAM was 1.8 GiB and swap
  use was 1.6 GiB. The theorem covers only a two-hole integer addition with
  explicit typed capture and substitution evidence; arbitrary compound
  templates, binders, rule-selection integration, and full derivation
  sufficiency remain open. Remote CTest was not counted because this remote
  build tree has no registered tests.
- Generalized the integer binary slice to `IntegerBinaryOperator` with `add`,
  `sub`, and `mul`. `readTyped_parameter_integerBinary` composes typed
  parameter reads for all three production reader branches, and
  `twoHoleIntegerBinary_copy_matches_substitution` uses the corresponding
  `TypedIntegerTemplateEvidence` constructor to prove one generic two-capture
  copy/substitution theorem. A regression polymorphic over the operator covers
  all three cases. Local focused CTest passed 2/2 (`lean_build` and
  `lean_proof_sharing_rule_transport`; 49.39s); direct Lean elaboration also
  passed. Termux Debian PRoot Lean 4.8.0 build and final direct test passed;
  available RAM was 1.8 GiB and swap use was 1.6 GiB. The theorem audit stays
  `[propext, Quot.sound, Classical.choice]`. This still handles one binary
  node with two parameter holes; nested operator trees, other typed forms,
  binder transport, and whole-derivation sufficiency remain open.
- Added `TypedIntegerParameterOccurrence` and
  `nestedAddMulThreeHole_copy_matches_substitution` for the nested template
  `(+ (* x y) z)`. The proof composes source-side `readTyped`, recursive
  typed template evidence, the production `supportedCopy`, capture reads, and
  the de Bruijn substitution images. Its regression instantiates `(+ (* x y)
  x)`, deliberately reusing the first parameter occurrence, and passes direct
  local Lean elaboration plus focused CTest 2/2 (`lean_build` and
  `lean_proof_sharing_rule_transport`; 49.95s). Termux Debian PRoot Lean 4.8.0
  module build and direct regression elaboration passed; available RAM was
  1.8 GiB and swap use was 1.6 GiB. The nested theorem audit is
  `[propext, Quot.sound, Classical.choice]`. This verifies one nested
  add-multiply shape and repeated-name lookup at this stage; the following
  entry generalizes the integer subset to arbitrary depth. Other typed forms,
  binder transport, and full T1 remain open.
- Replaced the nested-only ceiling for this integer subset with
  `IntegerTemplateSyntax.source_typed_template_substitution` and
  `IntegerTemplateSyntax.copy_substitutes`. The non-indexed syntax grammar
  admits arbitrary-depth `+`, `-`, and `*` trees. A resolver maps each
  parameter key to a `TypedIntegerParameterOccurrence`, and
  `integerSyntaxResolverMatches` requires each used key to agree with the
  resolved parameter name. Induction derives source `readTyped`, the existing
  recursive `TypedIntegerTemplateEvidence`, and equality with typed
  substitution; the final theorem composes this with production
  `supportedCopy`. The nested repeated-name regression now also passes through
  this generic theorem. Local RuleTransport CTest passed 2/2
  (`lean_build` and `lean_proof_sharing_rule_transport`; 49.95s). Termux Debian
  PRoot Lean 4.8.0 module build and direct test passed; available RAM was
  1.8 GiB and swap use was 1.6 GiB. Both generic theorem audits are
  `[propext, Quot.sound, Classical.choice]`. This closes arbitrary-depth
  integer arithmetic templates under explicit leaf resolution and typing;
  other types/operators, binder transport, automatic interface-to-resolver
  construction, and whole-derivation T1 remain open.

- Corrected the integer-template transport contract after checking it against
  `TypedCaptureReads`: invocation evidence gives equality of erased terms, not
  equality of typed expressions. `TypedIntegerParameterOccurrence.image` and
  the arbitrary-depth copy theorem now state the supported erased equality;
  the copied result still has its exact typed `readTyped` expression. The
  nested and generic regressions cover that distinction. Local direct Lean
  elaboration passed and focused CTest passed 2/2 (50.76s). The updated source
  and regression were SCP-transferred and built/test-elaborated in Termux
  Debian PRoot Lean 4.8.0; available RAM was 1.8 GiB, swap use 1.6 GiB. The
  axiom audit remains `[propext, Quot.sound, Classical.choice]`. This makes
  the theorem composable with current capture evidence, but does not yet
  construct its leaf resolver from checked rule/interface data or establish
  whole-derivation T1.

- Added `integerParameterOccurrence_of_rule_capture`, which assembles one
  `TypedIntegerParameterOccurrence` from checked rule rows, the production
  `holeEntries` match, aligned typed capture reads, a source atom's lexical
  side conditions, and its checked first-match index. The actual captured
  expression, typed read, capture lookup witness, and erased substitution
  image are derived rather than supplied independently. A regression builds
  an occurrence for a checked one-parameter integer rule. The lemma audits to
  `[propext, Quot.sound, Classical.choice]`; direct Lean elaboration and
  focused CTest passed (2/2, 51.10s). Updated sources passed Termux Debian
  PRoot Lean 4.8.0 build and direct elaboration; available RAM was 1.7 GiB
  and swap use 1.6 GiB. The theorem covers one named leaf at a time; extracting
  a total resolver for every used syntax leaf, binder integration, and
  whole-derivation T1 remain open.
- Strengthened that bridge with `NamedParameterVar.index_eq_firstParameterIndex`:
  the first-match index is now proved from the typed checked-row assignment
  itself. `integerParameterOccurrence_of_rule_capture` uses retained contract
  row alignment and matcher name alignment to derive the invocation slot; its
  caller no longer repeats a separate index premise. The one-parameter integer
  regression still elaborates, and focused local CTest passed 2/2 (51.11s).
  The synchronized module passed Termux Debian PRoot Lean 4.8.0 build and
  direct regression; available RAM was 1.8 GiB and swap use 1.6 GiB. Direct
  Lean elaboration after the proof change passed. Total resolver extraction,
  binder integration, and whole-derivation T1 remain open.
- Added a finite typed-occurrence table, a first-match lookup, and
  `integerSyntaxEntriesMatch`, which requires coverage only for parameter
  leaves that actually occur in the syntax. `entries_imply_resolver_matches`
  derives the old resolver-consistency premise. `entries_match_implies_nonempty`
  proves the table has a first entry, and
  `entries_imply_table_resolver_matches` uses that entry as the total-resolver
  fallback; coverage proves the fallback is not used at a leaf. The repeated-
  name `(+ (* x y) x)` regression now obtains its resolver from entries for
  `x` and `y` and passes through the arbitrary-depth copy/substitution theorem.
  The bridge audit is
  `[propext, Quot.sound, Classical.choice]`. Local focused CTest passed 2/2
  (51.05s); Termux Debian PRoot Lean 4.8.0 build and direct regression passed,
  with 1.8 GiB available RAM and 1.6 GiB swap used. This connects occurrence
  evidence to a covered syntax tree, but deriving the entry table from an
  entire checked rule AST and full T1 derivation transport remain open.
- Added the fuel-bounded `parseIntegerTemplate?` parser from production
  `Tree` nodes into `IntegerTemplateSyntax`. It accepts atom leaves and
  exactly binary `+`, `-`, `*` forms; unsupported operators and arities return
  `none`. Tests parse the nested `(+ (* x y) x)` tree and reject malformed
  arity and an unsupported `quote` form. Fuel is explicit because `Tree` has
  no `SizeOf` instance in this development; insufficient fuel safely returns
  `none`. The parser audits to no axioms. Local focused CTest passed 2/2
  (57.40s); Termux Debian PRoot Lean 4.8.0 build and direct regression passed,
  with 1.8 GiB available RAM and 1.6 GiB swap used. This connects the integer
  syntax theorem to concrete Tree shapes, but checked-rule AST integration,
  typed occurrence-table extraction from parsed leaves, and full T1 remain
  open.
- Proved `parseIntegerTemplateFuel_sound`: for every fuel, input Tree, and
  successful parse result, `integerSyntaxRepresentsTree` records the exact
  accepted shape, preserves the operator atom, and preserves each parameter
  leaf name. The parser itself remains axiom-free; this soundness theorem audits
  to `[propext, Quot.sound]`. A generic regression exercises the theorem for
  any successful call, in addition to the concrete nested parse/copy case.
  Local focused CTest passed 2/2 (50.75s); updated source and test passed
  Termux Debian PRoot Lean 4.8.0 build and direct elaboration, with 1.8 GiB
  available RAM and 1.6 GiB swap used. This proves shape/name preservation for
  the parser, not that every well-typed integer rule AST is accepted or that
  typed occurrence tables are extracted from all parsed leaves.
- Composed that parser result with production copying in a regression that
  accepts a `term` under `parseIntegerTemplate? 20 nestedIntegerTree = some
  term`, then proves `supportedCopy` succeeds for the corresponding typed
  integer template. This links a concrete Tree, parser output, covered
  occurrence table, and the copy theorem. Local focused CTest passed 2/2
  (11.36s); after SCP of the updated regression, Termux Debian PRoot Lean 4.8.0
  direct elaboration passed, with 1.8 GiB available RAM and 1.6 GiB swap used.
  This is one fixed nested input; a parser theorem for all accepted Trees and
  automatic occurrence-table construction from checked rule metadata remain
  open.
- `TypedRuleContractInfo` now retains the checked rule's actual template body,
  and `checkedIntegerTemplate?` parses that body while requiring an Integer
  output contract and requiring every leaf to name a declared Integer input.
  `checkedIntegerTemplate?_sound` proves successful extraction preserves the
  parser result and both type conditions; its audit is `[propext]`. Regression
  examples accept the nested `(+ (* x y) x)` rule body and reject an undeclared
  leaf and a Boolean input used as an integer leaf. Local `lake build
  NLisp.ProofSharing.RuleTransport` and direct `RuleTransport.lean` elaboration
  passed. Focused local CTest passed 2/2 (51.42s). After SCP synchronization,
  Termux Debian PRoot Lean 4.8.0 module build and direct test passed; available
  RAM was 1.8 GiB and swap use 1.6 GiB after the run. This tightens checked-
  AST-to-validated-integer-syntax extraction; it still does not derive the
  typed occurrence table, handle binder scopes, or prove whole-derivation T1.
- Added `NamedParameterVar.of_typed_row_mem`, which constructs the de Bruijn
  variable for a member of a unique ordered `(name, type)` row list, and
  `IntegerTemplateSyntax.leaf_has_typed_integer_variable`, which derives the
  Integer row for any used leaf from the checked-template guard and the checked
  rule's unique, aligned input rows. Concrete `x` and second-slot `y` examples
  pass. Both theorem audits are `[propext, Quot.sound]`. Local
  `lake build NLisp.ProofSharing.RuleTransport` and direct test elaboration
  passed; focused CTest passed 2/2 (51.85s). After SCP synchronization,
  Termux Debian PRoot Lean 4.8.0 module build and direct test passed; post-run
  available RAM was 1.8 GiB and swap use was 1.6 GiB. This removes the
  caller-supplied name-to-variable assignment for an individual integer leaf.
  It does not yet produce the capture/read/substitution portion of the
  `TypedIntegerParameterOccurrence` or assemble a complete occurrence table.
- Composed that variable derivation with the production capture bridge as
  `integerParameterOccurrence_of_checked_leaf`. For one used leaf, checked
  integer-template evidence now supplies its typed row and de Bruijn variable;
  the theorem then combines `CExpansion.holeEntries`, positional typed capture
  reads, and the substitution image to construct a complete
  `TypedIntegerParameterOccurrence` without a caller-provided
  `NamedParameterVar`. A concrete checked `(+ (* x y) x)` rule with production
  captures for `x` and `y` exercises the `x` occurrence. The theorem audit is
  `[propext, Quot.sound, Classical.choice]`. Local module build and direct
  test elaboration passed; focused CTest passed 2/2 (52.78s). After SCP sync,
  Termux Debian PRoot Lean 4.8.0 module build and direct test passed; post-run
  available RAM was 1.8 GiB and swap use 1.6 GiB. This automates one leaf's
  type/capture evidence, but recursive collection of all leaves into a table
  and whole-derivation T1 remain open.
- Strengthened the checked-template leaf guard to require a lexical identifier,
  then added `integerParameterOccurrence_of_checked_leaf_from_matcher`. For any
  used leaf, it now obtains the capture tree by preserving the production
  matcher's parameter-key order and doing the actual C-copy lookup; the caller
  no longer supplies the leaf atom, its literal exclusions, or the lookup
  witness. A regression exercises `x` in `(+ (* x y) x)`. The theorem audit is
  `[propext, Quot.sound, Classical.choice]`. Local module build, direct test
  elaboration, and focused CTest passed (2/2, 54.26s including `lean_build`).
  After SCP transfer, Termux Debian PRoot Lean 4.8.0 module build and direct
  test passed; post-run available RAM was 1.8 GiB and swap use was 1.6 GiB.
  This still constructs only a requested leaf, not the recursive all-leaf
  occurrence table, and does not establish whole-derivation T1.
- Closed the occurrence-table extraction gap for the supported integer
  grammar. `integerOccurrenceEntriesOfNames` preserves name order and
  duplicates, and its lookup theorem establishes first-match name agreement.
  `checkedIntegerTemplate_occurrence_table` composes the per-leaf matcher
  theorem for every parameter name in a checked syntax tree and proves
  `integerSyntaxEntriesMatch` for the resulting finite table. A regression
  covers every leaf of `(+ (* x y) x)`, including repeated `x`. The new table
  theorem audits to `[propext, Quot.sound, Classical.choice]`. Local module
  build, direct test elaboration, and focused CTest passed (2/2, 54.62s,
  including `lean_build`). After SCP synchronization, Termux Debian PRoot
  Lean 4.8.0 module build and direct test passed; post-run available RAM was
  1.8 GiB and swap use was 1.6 GiB. This table is for the
  `+`/`-`/`*` integer subset with the supplied invocation typed-read evidence;
  it does not address binders or prove whole-derivation T1.
- Composed the generated resolver and table coverage into
  `checkedIntegerTemplate_copy_substitutes`. This theorem now returns an
  actual `supportedCopy` result, the typed output read, and the source-to-target
  substitution equality without a caller-supplied occurrence table or
  resolver-matching premise. A regression obtains the copied output for
  `(+ (* x y) x)`; its audit is `[propext, Quot.sound, Classical.choice]`.
  Local module build and direct elaboration passed, followed by focused CTest
  (2/2, 54.19s including `lean_build`). After SCP synchronization, Termux
  Debian PRoot Lean 4.8.0 module build and direct test passed; available RAM was
  1.8 GiB and swap use was 1.6 GiB. This composes parser-checked integer AST,
  matcher captures, all-leaf typed occurrences, and production copying for
  this grammar; binder cases, other types, and full derivation T1 remain open.
- Added `checkedIntegerRule_copy_substitutes`, which starts from successful
  `checkedIntegerTemplate? fuel info` extraction of the retained production
  rule body. The integer-leaf guard now comes from parser/contract soundness
  rather than a supplied proof. The regression invokes it on the checked
  `(+ (* x y) x)` rule. Its audit is `[propext, Quot.sound, Classical.choice]`.
  Local module build, direct test elaboration, and focused CTest passed (2/2,
  54.08s including `lean_build`). After SCP transfer, Termux Debian PRoot Lean
  4.8.0 module build and direct test passed; post-run available RAM was 1.8
  GiB and swap use was 1.6 GiB. The checked rule body now reaches production
  copying and the typed substitution result for this integer subset; the
  invocation still supplies successful matcher and typed-read evidence, and
  whole derivation transport remains open.
- Extracted the general order-preserving read transfer as
  `TypedArgumentReads.toCaptures` and used it in
  `checkedIntegerRule_copy_substitutes_of_typed_arguments`. The typed integer
  copy can now start from positional typed reads and the production
  `holeEntries` equation; it derives capture reads and slot agreement itself.
  The regression uses `TypedArgumentReads` for the two argument trees rather
  than a manually supplied capture-read proof. Audits for the transfer and
  wrapper are `[propext, Quot.sound, Classical.choice]`. Local module build,
  direct regression elaboration, and focused CTest passed (2/2, 55.05s);
  Termux Debian PRoot Lean 4.8.0 build and direct regression passed, with 1.7
  GiB available RAM and 1.6 GiB swap used. This narrows the invocation premise
  to typed argument reads, while automatic source typing, rule selection, and
  full derivation transport remain open.
- Added the proved bridge `classifyIntegerBinary` from the production C
  recursive template classifier to a supported binary template: when the
  operator is arithmetic, not a macro or hole, and both children classify,
  the full list classifies to the corresponding literal-head supported list.
  A regression specializes it to `(+ left right)` with literal children.
  The theorem audit is `[propext, Classical.choice, Quot.sound]`. Local
  `lake build NLisp.ProofSharing.RuleTransport` and direct regression
  elaboration passed. After SCP sync, the Debian PRoot Lean 4.8.0 module build
  and direct regression passed; post-run memory was 1.5 GiB available RAM and
  1.4 GiB swap used. This composes classifier results at one binary node; the
  structural induction from a checked integer syntax tree to the classifier,
  connecting it to `copyWithMacros`, and whole-derivation T1 remain open.
- Proved `integerSyntaxSourceTree_classifier_agrees` by structural induction
  for arbitrary-depth `+`/`-`/`*` integer syntax rebuilt from the typed
  occurrence resolver. It requires resolver-name agreement and that arithmetic
  heads are neither macro names nor hole names. A nested `(+ (* x y) x)` test
  derives resolver agreement from the complete matcher-built occurrence table
  and proves the exact production classifier result. Its audit is
  `[propext, Quot.sound, Classical.choice]`. Local module build and direct test
  elaboration passed; after SCP, the same Lean 4.8.0 PRoot module build and test
  passed with 1.5 GiB available RAM and 1.4 GiB swap use. This generates the
  recursive classification premise needed by existing recursive-copy
  correctness theorems, but has not yet composed an actual root expansion's
  `copyWithMacros` result with the typed substitution theorem or transported a
  complete derivation.
- Generalized classifier agreement to `integerSyntaxRepresentsTree_classifier_agrees`.
  It proves the production classifier result for every parsed integer source
  tree represented by the parser's shape/operator/leaf-name relation, without
  requiring parameter-token identity to match the canonical typed occurrence
  tokens. The `(+ (* x y) x)` regression exercises the original parsed tree,
  derives all capture lookups from the typed resolver, and audits to
  `[propext, Classical.choice, Quot.sound]`. Also added
  `integerSyntaxResolverMatches_name_of_mem`, which derives name agreement for
  any used leaf from the structural resolver premise. Local module build and
  direct tests passed; after SCP, Termux Debian PRoot Lean 4.8.0 module build
  and tests passed, with 1.5 GiB available RAM and 1.4 GiB swap used. The root
  root step theorem now consumes successful parser output and derives the
  representation relation internally. Extracting capture conditions directly from
  arbitrary checked rule/interface and invocation evidence, plus multi-step
  and binder derivation transport, remain open.
- Added `parseIntegerTemplate?_sound` as the parser-facing wrapper around
  `parseIntegerTemplateFuel_sound`, preserving the representation relation for
  every successful `parseIntegerTemplate?` call. The nested original-tree
  classifier regression now obtains its shape/name relation directly from
  successful parsing. Audit: `[propext, Quot.sound]`. Local module build and
  direct regression passed; Termux Debian PRoot Lean 4.8.0 build and direct
  regression passed in the latest synchronized run. This makes the root
  template-representation premise derivable from parser success; typed capture
  coverage, rule/interface integration, and full derivation T1 remain open.
- Added `RootExpansionEvidence.integerSyntax_copy_substitutes`. For one
  successful root expansion, when its matched holes agree with the typed
  occurrence environment and its raw template successfully parses to the
  integer syntax, the resolver/operator side conditions hold, it composes the
  structural classifier theorem, production
  `classifiedRecursiveTemplate_copyResult`, and typed supported-copy theorem.
  The conclusion gives the root output's typed integer read, preservation of
  the fresh counter, and equality to typed substitution. Its audit is
  `[propext, Quot.sound, Classical.choice]`. Local module build and direct
  regression elaboration passed; after SCP synchronization, Termux Debian PRoot
  Lean 4.8.0 module build and direct regression passed; `free -h` reported
  1.5 GiB available RAM and 1.4 GiB swap used. This proves a conditional single-root-step bridge;
  deriving all premises from a parsed checked rule and transporting arbitrary
  multi-step/binder-containing derivations remain open.
- Generalized the root-copy composition as `rootExpansion_typedIntegerCopy_substitutes`.
  It accepts any `TypedIntegerTemplateEvidence` and a production recursive
  classification result, then proves the C root output has the evidence's
  integer type and that the fresh counter is preserved. Audit:
  `[propext, Quot.sound, Classical.choice]`. Local module build and direct
  regression elaboration passed; after SCP sync, Termux Debian PRoot Lean 4.8.0
  module build and direct regression passed with 1.5 GiB available RAM and
  1.4 GiB swap use. This removes the integer-syntax-specific requirement at
  the final C-root composition boundary; producing typed evidence/classifier
  premises from arbitrary checked rules and transporting full derivations
  remain open.

- Re-synchronized the latest `RuleTransport.lean` and direct regression test to
  Termux by SCP after the root theorem was changed to index its occurrence
  resolver directly by `root.holes`. The full current project archive was overlaid on the Termux verification copy;
  Debian PRoot Lean 4.8.0 completed `lake build NLisp` and
  `lake env lean tests/ProofSharing/RuleTransport.lean` with exit status 0.
  The direct test printed the expected axiom audits, including
  `[propext, Quot.sound, Classical.choice]` for the single-root theorem.
  `free -h` after the full build: 5.4 GiB total, 3.8 GiB used, 702 MiB free,
  1.5 GiB available;
  6.0 GiB swap total, 1.4 GiB used. This verifies only the targeted module and
  test, not the full project or full T1.

- The registered proof-sharing CTest suite exposed one stale test constructor in
  `tests/ProofSharing/InterfaceExtraction.lean`: adding the retained
  `templateBody` field to `TypedRuleContractInfo` had not been reflected in its
  example. The example now supplies the exact body from `typedMetadataRule`.
  The focused test passes, then `ctest --test-dir build -R
  'lean_proof_sharing_' --output-on-failure` passed all 17/17 tests (including
  `lean_build`, rule transport, certificate size/cost, binder family, and
  negative tests). The first run was 16/17 and identified this failure; the
  rerun after the fix was fully green.

- Re-synchronized the post-fix full project archive to Termux. In Debian PRoot
  with Lean 4.8.0, `lake build NLisp`, direct elaboration of
  `tests/ProofSharing/InterfaceExtraction.lean`, and direct elaboration of
  `tests/ProofSharing/RuleTransport.lean` all exited 0. Post-build `free -h`
  reported 5.4 GiB RAM total, 389 MiB free, 1.6 GiB available, and 1.4 GiB
  swap used. This confirms the corrected example and T1 regression module on
  the secondary environment; the registered CTest suite was run locally.

- Added `RootExpansionEvidence.matched_rule_parts`. Given only the root
  certificate's stored matcher equation plus the syntactic shapes of a
  four-field rule and atom-headed invocation, it derives the rule/call head
  name agreement, the exact production `holeEntries` equation, and equality
  between the selected body and `root.template`. This gives a reusable
  inversion point for checked-rule-to-root integration; it does not yet decode
  `typedRuleContractInfo?`, derive typed invocation reads, or establish full T1.
  Direct Lean elaboration of `RuleTransport.lean` passed after proof iteration.

- Composed the matcher inversion and checked-integer rule copier into
  `RootExpansionEvidence.checkedIntegerRule_copy_substitutes`. From a checked
  integer template plus rule/invocation shapes and typed positional argument
  reads, it derives the selected root body's successful parse, obtains the
  occurrence resolver automatically, and proves the root output's integer
  read, fresh-counter preservation, and erased substitution equality. The
  direct axiom audit reports `[propext, Quot.sound, Classical.choice]`. It
  still requires the checked `TypedRuleContractInfo`, parameter-name alignment,
  typed invocation reads, and side conditions excluding macro/hole dispatch
  on `+`, `-`, and `*`; it does not transport a multi-step derivation.
  Local `lake build NLisp.ProofSharing.RuleTransport` and direct regression
  elaboration passed. The full registered proof-sharing CTest suite then passed
  all 17/17 tests.

- After batching the current source, test, and documentation archive to Termux,
  Debian PRoot Lean 4.8.0 passed `lake build
  NLisp.ProofSharing.RuleTransport` and direct elaboration of
  `tests/ProofSharing/RuleTransport.lean`, including the new theorem's axiom
  audit. `free -h` after verification reported 5.4 GiB total RAM, 574 MiB
  free, 1.5 GiB available, and 1.4 GiB swap in use.

- Added `typedRuleContractInfo?_retains_rule_fields`, which proves that a
  successful typed metadata decode retains the macro head, exact parameter
  names, and body. Added `cParameterNames_eq_source` to identify the decoder's
  atom-parameter walk with the production matcher-side walk.
  `RootExpansionEvidence.checkedRuleAST_copy_substitutes` now starts from a
  successful decoder result plus the rule's structural shape and derives the
  body/parameter alignment before invoking the checked-root bridge. Its result
  also records that the selected macro head equals the decoded contract name.
  Audit: `[propext, Classical.choice, Quot.sound]`. The existing checked
  invocation reads and arithmetic-head dispatch side conditions remain explicit;
  this is still one root step, without binder or multi-step transport.
  `lake build NLisp.ProofSharing.RuleTransport`, direct RuleTransport test
  elaboration, and all 17 registered proof-sharing CTests passed.

- Final batched Termux synchronization included the AST-decoder wrapper and
  updated records. In Debian PRoot Lean 4.8.0, full `lake build NLisp` and
  direct `RuleTransport.lean` regression elaboration exited 0. After the run,
  `free -h` reported 5.4 GiB total RAM, 796 MiB free, 1.5 GiB available, and
  1.4 GiB swap used.

- Re-ran the registered C/Python and macro integration selection:
  `ctest --test-dir build -R '^(builtins_run|syntax_run|global_initialization|independent_certificate|lean_bridge|macro_termination|macro_reference_bridge|macro_reference_bridge_diagnostics|source_reader|poly_bridge)$' --output-on-failure`. Ten of eleven tests passed in 1453.82s. `lean_bridge` passed in 676.34s; `macro_termination` in 49.18s; both macro-reference tests and source_reader passed. `poly_bridge` failed in 627.83s: `polymorphic_recursion` passed, while `polymorphism` and `math_macros` each hit the existing 180s subprocess timeout during certificate generation. This reproduces the documented poly-verifier resource bottleneck; do not report the C/Python suite as green.

- Re-extracted the `polymorphism` poly proof without invoking its expensive
  Lean checker. The current generator emits an 80,980-byte proof with 105
  audited theorems; `sourceBodyLowered0` through `sourceBodyLowered3` still use
  `by rfl`. This confirms the earlier diagnosis at the current source revision
  and localizes a possible optimization target. No replacement proof was added
  yet; the poly integration failure remains open.


- The user requested batching Termux transfers because desktop authorization
  windows are brief. Future verification transfers should accumulate source
  changes and send one worktree archive before a build, rather than asking for
  repeated per-file access. The current snapshot was synchronized once as a
  1.4 MiB archive (excluding `.git`, `.tools`, and build outputs), and five
  local/remote SHA-256 checks matched. On this exact snapshot, focused
  RuleTransport build, all 78 targets in `lake build NLisp`, and all 16 direct
  Lean regression files completed without reported errors. Termux Debian PRoot
  uses Lean 4.8.0. Parallel build memory dipped to 208 MiB available/2.7 GiB
  swap; after the completed build, memory recovered to 3.1 GiB available/1.1
  GiB swap. The 180-second poly bridge timeout and missing general invocation
  evidence are still unresolved.

- Added `ExecutableLowering.lowerFuel_success_spec`, a mutual structural
  specification for successful expression and expression-list lowering under
  a size bound. Focused `lake build NLisp.ExecutableLowering` and direct
  `tests/NameLowering.lean` elaboration passed. The theorem's axiom audit is
  `[propext, Quot.sound, Classical.choice]`.
- Tried connecting generated poly bodies through this executable lowering.
  `native_decide` fails because `PolyIR.Term` has no `DecidableEq` (Float is
  opaque and does not provide it); a bounded result equality proved by `rfl`
  still ended with status 137 at the large map body, even using fixed fuel
  4096. Replacing `rfl` on the original `Named.lower` equality with `simp`
  instead reaches max recursion depth 4096 at the first body. Reverted the
  generator experiment. Remaining work: generate a compositional body
  correspondence or a sound executable structural comparator that avoids
  normalizing the whole body, then rerun `poly_bridge`.
- Batched the new specification and regression test to Termux. Local and
  remote SHA-256 matched for `NLisp/ExecutableLowering.lean`,
  `tests/NameLowering.lean`, and both research records. Under Debian PRoot Lean
  4.8.0, `lake build NLisp.ExecutableLowering` and
  `lake env lean tests/NameLowering.lean` completed without errors. Post-run
  memory: 5.4 GiB RAM total, 2.3 GiB available, 934 MiB swap used.
- Reconnected on 2026-12-07 and recopied the research records. The remote
  Debian PRoot run completed the full `lake build NLisp` (78 targets), then
  elaborated `tests/NameLowering.lean` with axiom output. Post-build memory:
  2.3 GiB available and 939 MiB swap used. The full remote CTest suite and
  poly bridge are still outstanding.
- Added `RootExpansionEvidence.checkedRuleAST_copy_substitutes_interface`.
  It connects a selected root rule to a declared interface dependency and
  carries the checked interface output type together with the one-step copied
  output and erased-substitution result. The rule and origin equalities,
  dependency membership, invocation typed reads, and integer-head dispatch
  exclusions are explicit. Local module build and direct RuleTransport test
  elaboration passed; axiom audit: `[propext, Classical.choice, Quot.sound]`.
  A path-preserving batch was transferred to Termux. Local/remote SHA-256
  matched for the source, test, and both records. Debian PRoot Lean 4.8.0
  passed `lake build NLisp.ProofSharing.RuleTransport` and direct test
  elaboration with the axiom audit. Post-run memory was 2.0 GiB available and
  885 MiB swap used. Local registered ProofSharing CTest then passed 17/17 in
  55.60s, including the negative tests. Full remote CTest and poly bridge
  remain outstanding.
- Added `ReusableParameterizedDerivation` to compose paired macro-chain
  evidence with reflexivity, one-hole list contexts, and transitivity.
  `reusableParameterizedDerivation_sound` realizes the composed proof in both
  binding/rule environments; audit: `[propext, Quot.sound, Classical.choice]`.
  The regression module build and direct test passed; registered
  `lean_proof_sharing_abstract_copier_transport` passed 2/2. This remains a
  parameterized copier subset and still needs a bridge from general interface
  checks and `DerivationTemplate` macro nodes.
- The new composition layer, regression, and records were then transferred to
  Termux in one archive. SHA-256 matched for all four files. Debian PRoot
  Lean 4.8.0 passed the focused module build and direct regression elaboration;
  post-run memory was 2.0 GiB available and 885 MiB swap used.
- Added an abstract-tree round-trip/injectivity lemma and
  `ParameterizedExpansionChainInEnvironment.recode`. Given one source chain,
  shared abstract rule lists, and equal macro-name lists, it transports rule
  membership and derives destination safety/fuel; the resulting semantic
  theorem proves expansion under both environments. The new regression and
  local focused CTest passed 2/2. Axiom audit remains standard
  `[propext, Quot.sound, Classical.choice]`. This is still binder-free and
  not yet derived from arbitrary `BindingInterface` evidence. Transferred the
  two changed Lean modules, regression, and records to Termux in one archive;
  all five hashes matched. Debian PRoot Lean 4.8.0 passed full `lake build
  NLisp` (78 targets) and direct test elaboration. Post-run memory: 1.9 GiB
  available, 892 MiB swap used. Full remote CTest and poly bridge are open.
- Reconfigured the Termux Debian PRoot CMake build from `BUILD_TESTING=OFF`
  to `ON`, then ran the entire registered ProofSharing CTest selection.
  `lean_build` plus all 16 ProofSharing checks passed (17/17 total) in 99.86s,
  including negative tests. CTest lists 49 total tests; the remaining
  application/bridge tests were not part of this run. Post-run memory was
  1.8 GiB available with 905 MiB swap used. No source changes were made.
- Proved `macroNames_instantiateRuleEnvironment_eq` for any pair of
  `BindingCode`s and shared abstract rule list. Removed the caller-supplied
  `macroNamesAgree` condition from chain recoding and the cross-instantiation
  expansion theorem; it is now derived from structure/name preservation.
  Focused module build and direct regression elaboration passed, and focused
  CTest passed 2/2 (including `lean_build`). The recoding theorem's axiom audit
  remains `[propext, Quot.sound, Classical.choice]`. Termux verification also
  passed: all four transferred file hashes matched, Debian PRoot Lean 4.8.0
  passed the focused build and direct regression elaboration, and CTest passed
  2/2 including `lean_build`. Post-run memory was 1.8 GiB available with
  927 MiB swap used. Then the full local ProofSharing CTest selection passed
  17/17 in 56.50s, including `lean_build` and negative tests.
- The full local CTest suite executed all 49 tests in 1488.36s: 48/49 passed.
  This includes all ProofSharing tests, `lean_bridge`, C macro tests, and
  compiler examples. `poly_bridge` timed out after 180s per generated proof
  for the `polymorphism` and `math_macros` examples; its third subtest passed.
  The remaining integration issue is generated poly-mode proof elaboration
  time, not a failure in the other registered test groups.
- Profiled the `polymorphism` certificate through the same modular checker:
  rendering took 0.03s for an 80,980-byte proof and 105 audited theorems.
  Most modules took 1–4s, but Lean exited 137 in the isolated 359-byte module
  containing `VerifiedPolyProgram.sourceBodyLowered1`. This identifies the
  large definitional-reduction proof as a resource failure in addition to the
  outer 180s timeout. Next step is a compositional source/body correspondence
  or a verified structural comparator; simply increasing the timeout is not
  considered a fix.

- Followed up on the proposed map-body shape lemma. The first generated term
  omitted the two binder identities required by `Named.Expr.matchList`; Lean
  rejected that syntax, so it was not treated as proof evidence. After adding
  the head/tail identities (202 and 205), an isolated Lean 4.8.0 compilation
  of `Part44` ran for about 80 seconds and exited with status 137 without a
  diagnostic. Thus splitting the decoded body from lowering with a plain
  `rfl` shape lemma does not yet solve the resource failure. The same
  generated proof's `Part2` (`globalIRChecked_ok`) was compiled separately in
  19.6 seconds and passed with the expected `[propext, Quot.sound,
  Classical.choice]` audit, so the earlier apparent stop at Part2 was an
  observation issue rather than a reproducible failure there. No repository
  source was changed for this experiment. The next proof attempt must avoid
  normalizing the decoded source body as one expression and use a genuinely
  structural decoder/lowering correspondence.

- Tested making the map header body concrete before decoding. Lean 4.8 does
  not support `deriving instance DecidableEq` for this imported nested `Node`
  type, so that route was abandoned; a temporary edit to the declaration was
  reverted after the focused build rejected it. A direct `rfl` body-projection
  lemma also failed to finish: the user-service cgroup's `oom_kill` counter
  increased from 35 to 36 during the isolated Part44 run. This confirms an
  actual memory kill for whole-header reduction. `NLisp/CBindingWalk.lean` is
  restored; the experiment left no source-code change.

- Re-synchronized the full current worktree to Termux in one 2.2 MiB archive;
  SHA-256 matched for `tools/verify_lean.py`, `NLisp/CBindingWalk.lean`, and
  `tests/poly_bridge.py`. Debian PRoot Lean 4.8.0 completed the CMake target
  build. The `lean_build` CTest fixture passed in 660.21s. The first
  `poly_bridge` CTest attempt failed before its Python cases because CMake's
  `NLISP_LAKE` resolved to `/usr/bin/elan`; an explicit Lake wrapper fixed
  that, and canonical `/data/data/...` paths fixed the PRoot shared-home path
  mismatch. With those environment fixes, all three `poly_bridge.py` cases
  exceeded their 180s subprocess limits (the harness took 770.085s total and
  left Lean descendants running).
- Ran the `polymorphic_recursion` example directly with no 180s wrapper. Its
  70 KiB Lean certificate passed all 41 modular parts on Termux Debian PRoot
  Lean 4.8.0. Certificate-only replay with `--independent` and
  `--nlisp NO_SUCH_EXECUTABLE` also passed. This demonstrates the case is
  valid but its current integration-test timeout is too short on Termux.
- Ran `polymorphism` directly on Termux. Lean reached the isolated Part44
  `sourceBodyLowered1` theorem at about 2.0 GiB RSS; Termux then reported only
  74 MiB available RAM and 5.3 GiB swap in use. SSH was closed by the remote
  host, and subsequent port-8022 connection attempts were refused. The proof
  result is unknown; do not count this as a pass or as a Lean diagnostic.
- Updated `tests/poly_bridge.py` so timed-out verifier subprocesses run in a
  fresh process group and all Lean/Lake descendants are killed on timeout.
  `python3 -m py_compile tests/poly_bridge.py` passed, and an isolated
  parent/child timeout probe confirmed the child does not survive. The
  existing 180s timeout remains pending a safe rerun and timing decision.

- Added a permanent `poly_bridge` regression test that launches a parent and
  delayed-writing child, forces a 0.2s timeout, and verifies the child cannot
  create its marker afterward. The focused test passed (1/1 in 0.917s), in
  addition to the earlier `py_compile` and standalone process-tree probe.
  Termux is still unreachable, so this latest test-source change is pending
  the next batched transfer.
- 2026-12-07: rechecked Termux SSH; port 8022 returned `Connection refused`,
  preventing the pending batched transfer and remote memory check. Locally,
  Lean 4.8.0 `lake build NLisp.ProofSharing.SharedDAGCost` passed (dependency
  linter warnings only). Whole-DAG aggregate complexity and accounting for
  `copyWithMacros` remain open; this build validates existing per-entry cost
  lemmas only.
- 2026-12-07: ran `ctest --test-dir build -R '^lean_proof_sharing_' --output-on-failure`;
  all 17 proof-sharing Lean tests passed in 57.00s. This includes the focused
  shared-DAG cost test, compressed-certificate tests, generated sharing
  families, and negative tests. It is not a full-project CTest run.
- 2026-12-07: added `sharedDAGEntryCostBudget`, a verified-prefix recursive
  budget, and `checkSharedDAGWithCost_cost_le_budget`. The aggregate bound
  sums per-visited-entry encoded size, rule-table scan size, verified-prefix
  scan size, and resolved `trans` endpoint sizes; rejected rows are charged.
  `lake build NLisp.ProofSharing.SharedDAGCost`, the focused CTest, and direct
  Lean axiom audit passed. The theorem reports `[propext, Quot.sound,
  Classical.choice]`. `copyWithMacros` work is still omitted and no closed
  formula solely in certificate bits has been derived.
- 2026-12-07: re-ran the C/Python/Lean shared-certificate end-to-end test
  `LeanBridge.test_shared_dag_cli_certificate_and_independent_replay`; it
  passed in 50.377s, including independent replay with an invalid C executable
  path. A fresh Termux probe still returned `Connection refused` on port 8022.
- 2026-12-07: re-ran `LeanBridge.test_expansion_format_selector_shared`; it
  passed in 25.512s and confirmed the generated bundle records `shared-dag-v1`.
- 2026-12-07: changed the checked rule footprint from list equality with the
  macro-step trace to bidirectional membership. One interface dependency can
  now cover repeated uses of the same rule, while `checkInterfaceStructure`
  still rejects duplicate interface rows. Added a repeated-macro-step
  regression. The module build, direct Lean test, and focused CTest passed
  (2/2 CTest entries; first 115.79s including a rebuild, then 2.25s after the
  build cache was current). Axiom audit for
  footprint soundness/completeness: `[propext, Quot.sound]`. Other interface
  fields and generalized transport remain open.
- 2026-12-07: after the rule-footprint API change, the complete proof-sharing
  CTest selection passed 17/17 in 169.71s (116.27s `lean_build` fixture plus
  all 16 downstream tests). This confirms the changed theorem API compiles and
  all registered proof-sharing regressions still pass.
- 2026-12-07: added `SharedInterfaceExtraction.lean` to extract macro-rule
  dependencies directly from compressed DAG entries and check bidirectional
  set coverage, metadata, declared-rule membership, direct DAG acceptance,
  and interface structural well-formedness. A valid two-use macro DAG is
  accepted with one dependency row. Soundness axiom audit: `[propext,
  Quot.sound]`. The module is imported by `NLisp.lean`; its focused CTest
  passed 2/2, and all proof-sharing CTests passed 18/18 in 54.68s.
- 2026-12-07: the Python shared-DAG generator now deduplicates rule records by
  origin and exact rule AST and emits a Lean `ruleFootprint_checked` proof.
  The generated proof directly runs `checkSharedDAGRuleFootprint`; malformed
  macro-rule shapes fail closed. `py_compile`, the generator/direct-checker
  regression (12.846s), and CLI bundle generation plus independent replay
  (52.333s) passed. It still emits only the rule-dependency slice; full
  external-binding, visibility, freshness, type, and transport evidence remain
  open.
- 2026-12-07: the generated DAG proof now also proves
  `checkSharedDAGWithRuleFootprintFresh`, combining direct DAG acceptance,
  pairwise-disjoint recorded intervals, and exact used-rule footprint
  coverage. The soundness theorem reports `[propext, Quot.sound]`. Lean test
  and axiom audit, Python `py_compile`, generator regression, and CLI
  generation plus independent replay passed (2 Python tests, 67.892s).
  The focused registered CTest then passed 2/2 in 1.26s. This does not prove
  destination-scope non-capture or transport freshness.
- 2026-12-07: added a generated-proof negative mutation that deletes the
  emitted rule-footprint list while preserving the DAG. Lean rejected the
  altered proof; the positive and negative generator test passed (27.361s),
  and `py_compile` passed.
- 2026-12-07: the shared-DAG footprint checker now requires each dependency to
  decode as a typed rule contract and match its cached macro name/arity. An
  untyped matcher-shaped rule is rejected; a typed two-use rule remains
  accepted. The focused CTest passed 2/2 (1.97s), and Python generation plus
  independent replay passed 2 tests in 81.518s. Axiom audit adds
  `Classical.choice` to `[propext, Quot.sound]`. This still does not prove the
  decoded macro body is well-typed or interface-compatible across environments.
- 2026-12-07: benchmark output now records unique shared rule-dependency
  count and UTF-8 source-text bits for the generated Lean `ruleFootprint`
  expression. A one-repeat shared-DAG `macros` run completed generation,
  reexecution verification, and independent verification (4 rows each); the
  footprint had 4 rows and 13,240 source-text bits. Full interface encoding
  remains unmeasured; this source-text proxy is neither wire size nor a formal
  size bound, and checker steps remain uninstrumented.
- 2026-12-07: added and registered `benchmark_certificate_metrics`, which
  creates a process-certificate bundle and asserts the rule-dependency count
  and exact UTF-8 source-text bit metric. Direct execution and its focused
  CTest passed. Another Termux probe returned `Connection refused`; remote
  memory sampling and transfer are still unavailable.
- 2026-12-07: rebuilt `NLisp.ProofSharing.SharedDAGCost` and reran the
  benchmark regression plus the complete proof-sharing CTest selection;
  19/19 passed in 55.93s (including the Lean build fixture). A stronger
  aggregate polynomial bound that separates dynamic endpoint-comparison
  payloads has not yet been derived; the verified cost guarantee remains the
  existing traversal-aligned accumulated budget.
- 2026-12-07: full local CTest ran all 51 tests; 50 passed and `poly_bridge`
  failed after 546.99s. `polymorphism` and `math_macros` each exceeded the
  fixed 180s generation timeout; `polymorphic_recursion` and the other three
  bridge checks passed. Every ProofSharing test, the negative suite, and
  `lean_bridge` passed. Large `sourceBodyLowered* : ... := by rfl` reductions
  remain the poly-mode performance bottleneck; timeout relaxation alone is
  not a correctness or performance solution.
- 2026-12-07: tested replacing the generated `sourceBodyLowered*` proof's
  `rfl` with `native_decide` on `polymorphism.nlisp` under a process-group
  timeout. Lean could not synthesize `Decidable` for equality of
  `Named.lower ...` and `PolyIR.erase ...`; the generated failed theorem
  reported `Lean.ofReduceBool` and `sorryAx`, so the verifier rejected it after
  147.92s (sampled child peak RSS 1.40 GiB). The generator was restored to
  `rfl`; no invalid certificate was accepted. This rules out a direct tactic
  swap as the performance fix. A decomposition into decoder/body lowering
  lemmas or another proof-producing representation is still required.
- Added a `poly_bridge` regression that explicitly feeds the generated-axiom
  audit a theorem depending on `sorryAx` and requires rejection. The targeted
  unittest and Python syntax compilation passed. This protects the verifier's
  axiom boundary exercised by the failed `native_decide` experiment; it does
  not improve the outstanding proof-generation performance. After the test
  source change, the Termux SSH probe was refused on port 8022, so it was not
  transferred for remote execution.
- 2026-12-07: connected shared rule-footprint evidence to
  `CheckedSharedExpansion`. The process certificate now stores its unique
  typed `RuleDependency` rows and checks exact macro-row coverage, no unused
  rows, typed rule metadata, and source rule membership. Generated bundles
  export `source_shared_rule_footprint`. `lake build
  NLisp.ProcessSharedDAGCertificate`, the shared CLI certificate plus
  independent replay test (54.091s), and the direct-checker positive/missing
  footprint regression (27.197s) passed. This closes only the rule-footprint
  process boundary; full binding data, macro-body typing, and environment
  transport remain open. The umbrella `lake build NLisp` passed all 79
  targets, Python syntax checks and CRLF-aware diff checks passed. The latest
  Termux attempt again returned `Connection refused`, so these changed sources
  have not yet been remotely transferred or checked.
- 2026-12-07: added a typed literal-macro positive control and four shared-DAG
  footprint mutations to `Negative.lean`: altered row origin, altered
  dependency origin, altered cached macro name, and an alternative typed rule
  AST with the same origin/name/arity but a different body. The positive
  certificate passes; all four mutations are rejected. Direct Lean elaboration and the
  registered negative CTest passed 2/2 including `lean_build`. This moves the
  production origin-necessity evidence to the compressed rule-dependency
  checker boundary. The new process-level footprint theorem's axiom audit is
  `[propext, Classical.choice, Quot.sound]`, inherited from the existing
  decoder and equality checker; no new axiom or `sorry` was added. A latest
  SSH retry after this test still returned `Connection refused`.
  After adding the exact-rule-AST mutation, SSH was retried once more and
  again returned `Connection refused`; no post-change transfer was possible.
- 2026-12-07: reran a one-repeat tree-v1/shared-dag-v1 `macros` comparison
  after the rule-footprint integration. Both certificates passed generation,
  replay verification, and independent verification. The persisted CSV is
  `benchmarks/tree-vs-shared-dag-macros-linux-repeat1-2026-12-07.csv`. Tree:
  233,555 bytes, 74.81s generation, 74.37s replay, 73.02s independent check.
  Shared-DAG: 229,699 bytes, 65.03s, 64.47s, 64.17s respectively; proof body
  source bits decreased 6.28%, total source bits 1.65%. Each measurement is
  one sample, peak sampled RSS is about 847 MB for both, and full interface
  wire size/checker steps remain unavailable. This provides a concrete
  comparison but not a formal size or checking-cost bound.
- 2026-12-07: the benchmark harness now flushes partial results and records
  command status, elapsed time, and sampled peak RSS on failure. Its regression
  passed. On `match_nested_macro_calls`, tree-v1 completed generation and both
  verification modes (105,145 bytes; 65.61s, 57.09s, 56.61s). Shared-DAG
  generation hit a process status 137 after 219.22s at 2,198,441,984 sampled
  peak RSS; the CLI reported `Unknown` and issued no certificate. The partial
  CSV is `benchmarks/match-nested-macro-calls-resource-limit-linux-2026-12-07.csv`.
  This records an actual resource-limit case and must not be presented as a
  paired performance win/loss.
  After these changes, SSH to the configured Termux host was retried and again
  returned `Connection refused`; the changed harness and test could not be
  transferred for Debian PRoot verification.
  `python3 tests/benchmark_certificates.py` passed 2/2,
  `ctest --test-dir build -R '^benchmark_certificate_metrics$'` passed 1/1,
  Python syntax compilation passed, and CRLF-aware `git diff --check` passed.
- 2026-12-07: `ParameterizedExpansionChainInEnvironment` now yields a
  legacy `Certificate` with its realized source/target and direct checker
  acceptance. A second theorem recodes the chain between two `BindingCode`
  instances sharing the same abstract rule list and returns an accepted
  certificate in each environment. A two-step test passes a nested macro call
  through a captured argument, then expands it. Direct Lean elaboration and
  `ctest --test-dir build -R '^lean_proof_sharing_abstract_copier_transport$'`
  passed (2/2 including `lean_build`). The theorem audit is
  `[propext, Quot.sound, Classical.choice]`, inherited from existing checker
  soundness. This still covers binder-free parameterized chains, not arbitrary
  templates or full T1 sufficiency.
  The post-change Termux SSH probe returned `Connection refused` on port 8022;
  the updated Lean source, test, and records remain local pending reconnection.
- 2026-12-07: lifted the paired parameterized-chain certificate theorem
  through all constructors of `ReusableParameterizedDerivation`. The result
  returns accepted certificates for both concrete rule environments and
  preserves realized endpoints under reflexive edges, list contexts, macro
  chains, and transitivity. A regression embeds a captured-argument macro
  step in a list context and composes a reflexive edge. Module build, direct
  Lean elaboration, and focused CTest passed (2/2 including `lean_build`).
  The theorem audit remains `[propext, Quot.sound, Classical.choice]` from
  existing checker soundness/equality. This still covers only the declared
  binder-free parameterized derivation relation; arbitrary templates and
  generated binders remain open. Termux transfer awaits restored SSH access.
  SSH was retried after the composed-certificate change and again returned
  `Connection refused`; updated files remain local.
- Integrated `ParametricGeneratedBinderFamily.lean` into `NLisp.lean` and added
  a registered CTest source. For every pair of fresh counters,
  `generatedBaseStep_reuses_abstract_output` shows that both production
  `checkStep` invocations accept their generated-binder base steps and that
  the outputs share the canonical abstract lambda shape. Module build, direct
  Lean elaboration, and focused CTest passed (2/2 including `lean_build`); the
  audit is `[propext, Quot.sound, Classical.choice]`. This remains one lambda
  template and shape canonicalizer, not general derivation transport or a
  compressed-size proof. SSH was retried and port 8022 refused the connection,
  so this source has not been transferred to Termux.
- Strengthened that module with `generatedExpansionTree_shared_shape_with_distinct_ids`:
  for every depth and fresh base, all `2^depth` actual expansion leaves have
  one canonical abstract lambda shape, their concrete binder-token list is
  the left-to-right offset map, and token realization is injective. The
  module rebuild, dedicated direct elaboration, and focused CTest all passed
  (2/2 including `lean_build`); the theorem audit contains only `[propext,
  Classical.choice, Quot.sound]`. It remains specific to the binary test
  family and does not yet prove once-only verification or a general compressed
  certificate size bound.
- Connected the one-binder base fixture to the real interface schema: its
  singleton typed `FreshProfile` passes structural well-formedness, and the
  binder token extracted from `generatedBaseOutput fresh` is exactly
  `instantiateGeneratedToken fresh 0`. This is fixture-level alignment of the
  declared offset and copier schedule; full scope-path extraction and
  environment compatibility remain open. Direct elaboration and focused
  CTest passed (2/2 including `lean_build`); the two new theorem audits are
  `[propext]`.
- Packaged the generated-binder base step as two full `ExpansionCertificate`
  values in `generatedBaseStep_crossInstantiation_certificates`. The theorem
  proves exact endpoints, production-checker acceptance in both fresh
  environments, token realization from the shared offset-zero profile, and
  equality of abstract output shapes. It covers this base rule only, not
  recursive certificate transport with sibling scopes; build and its direct
  source/CTest regression passed (2/2 including `lean_build`).
- Added `generatedExpansionTreeCertificate`, an explicit `Certificate` for
  the full recursive family. The endpoint theorem matches the actual expanded
  tree; its acceptance theorem uses the production checker for every
  `level ≤ depth` and threads the disjoint left/right fresh ranges. This is an
  expanded tree certificate, not a compressed DAG. Its exact constructor
  count is `6 * 2^level - 5`. Module build, direct source elaboration, and
  focused CTest passed (2/2 including `lean_build`); its audit uses only
  `[propext, Quot.sound, Classical.choice]` inherited from production checker
  soundness.
- Added a family-specific `GeneratedFamilyDAGCertificate` storing depth, fresh
  base, and one copy of each rule row. The checker validates the complete rule
  table and one production step per level; the soundness proof uses those row
  checks and fresh-counter invariance to establish acceptance of the unfolded
  full tree certificate. It has `depth+1` rule rows versus
  `6·2^depth−5` tree certificate nodes, and rejects a missing rule table. This
  is not integrated into generic `checkSharedDAG`; rule bit size and runtime
  costs remain open. Module build, direct elaboration, and focused CTest
  passed (2/2 including `lean_build`). The soundness audit is
  `[propext, Quot.sound, Classical.choice]`; missing-table rejection uses
  `[propext, Quot.sound]`.
- Added extraction and offset-schedule proofs for generated binder spellings,
  alongside the existing token schedule. The combined
  `checkGeneratedFamilyDAG_sound_with_binding_schedule` theorem says any
  accepted family certificate unfolds to a production-checked tree while
  recovering each leaf's concrete printed name and token from its relative
  offset. This is specific to the family's `#%nlisp` naming algorithm. Module
  build, direct elaboration, and updated focused CTest passed (2/2 including
  `lean_build`); theorem audits list only `[propext, Quot.sound,
  Classical.choice]` inherited from checker soundness.
- Added generic atom-level generated-name abstraction and realization in
  `Instantiation.lean`. Instantiations with different generated spellings and
  token identities reduce to one relative-offset atom, then realize back to
  their own concrete atoms. Tree abstraction rejects generated spellings
  that disagree with the supplied offset schedule. Module build, direct test
  elaboration, and focused CTest passed (2/2 including `lean_build`).
  `git diff --check` reports trailing whitespace across multiple pre-existing
  modified files in this working tree. Generic derivation and DAG transport
  remain open.
- Added the first negative regression for generated-name abstraction: a
  valid generated-token witness paired with a name that does not match the
  offset schedule must yield `none`. The direct Abstraction Lean source test
  passes. A whole-tree abstraction/realization theorem is still open; the
  current proved realization bridge is at atom granularity.
- Proved `realizeAbstractTreeUsingGeneratedNames_abstractTreeUsingGeneratedNames`:
  every successful checked generated-name tree abstraction realizes to its
  original concrete tree, including nested lists. The proof composes the
  generated atom round-trip with structural recursion over trees and lists.
  Its `#print axioms` audit reports `[propext, Classical.choice, Quot.sound]`.
  Direct source elaboration and focused CTest passed (2/2 including the Lean
  build fixture). Macro derivation and generic DAG transport remain open. A
  post-change SSH check was refused on port 8022, so this version is not yet
  transferred to Termux.
- Added `checkedGeneratedTreeSharing_sound`, which composes two successful
  generated-name abstractions yielding one shared abstract tree with each
  instantiation's realization theorem. The recovered concrete trees are
  exactly the two originals. This is syntax-level sharing sufficiency only;
  transporting `Expands` and production certificates still depends on proving
  macro rule and copier compatibility. Its axiom audit reports
  `[propext, Classical.choice, Quot.sound]`; direct source elaboration and
  focused CTest passed (2/2 including the Lean build fixture). Retrying the
  configured SSH connection after this change still returns connection
  refused on port 8022. The regression now exercises a nested list containing
  repeated generated atoms across fresh bases 0 and 5, proving the same
  abstract tree realizes to both concrete structures. Recompiled the direct
  Lean test after that regression change, reran focused CTest (2/2, with the
  build fixture), and passed the whitespace check on the touched files.
- Added the exact atom-level necessity theorem
  `realizeAtomUsingGeneratedName_eq_iff_at_generated`: for a fixed generated
  abstract offset and token instantiation, concrete atom equality is
  equivalent to equality of the two name schedules at that offset. The
  fresh-0/fresh-5 example demonstrates that a mismatched schedule cannot
  recover the same concrete atom. Its axiom audit is `[propext]`. Module build,
  direct source elaboration, and focused CTest passed (2/2); the post-change
  SSH retry was refused on port 8022.
- Added `instantiateGeneratedToken_base_eq_iff`, proving that at one relative
  offset, generated token identity determines the fresh base exactly. The
  fresh-0/fresh-5 counterexample and `#print axioms` audit were added to the
  Abstraction regression; the theorem reports `[propext]`. Module build,
  direct elaboration, and focused CTest passed (2/2 including `lean_build`);
  Termux SSH again refused port 8022 after the source change.
- Re-audited the repeated `macros` comparison rather than combining it with
  the later post-integration single sample: the 2026-12-06 file has three
  paired runs per format under one environment hash, with 2.64% smaller
  certificates and 15.4–17.1% lower median times for shared-DAG. This is
  already documented in the report and remains an earlier implementation
  state; interface bits and checker steps are still unmeasured. A fresh SSH
  probe on 2026-12-07 returned `Connection refused` on port 8022, so no memory
  sample or post-change Termux transfer/build could be collected.
- Lifted the generated-name necessity result from atoms to abstract trees.
  `realizeAbstractTreeUsingGeneratedNames_eq_iff_agreeOnTree` states that,
  with one fixed token instantiation, equality of two concrete realizations
  is equivalent to agreement of their name schedules at every generated
  offset used by the abstract tree. A nested repeated-offset counterexample
  demonstrates that changing the name at offset 0 breaks equality. The new
  theorem's axiom audit is `[propext]`. The direct Abstraction Lean source
  test passed, and `ctest --test-dir build -R 'lean_proof_sharing_abstraction'
  --output-on-failure` passed 2/2, including the complete `lake build` fixture
  (121.39s). This is a syntax-level necessity result for the name schedule;
  it does not establish generated-token-base equality across instantiations
  or transport of `Expands`/production derivations. Termux SSH is still
  refused, so the new source has not been transferred there.
- Generalized syntax-level realization necessity across two distinct
  `BindingInstantiation`s with
  `realizeAbstractTreeUsingGeneratedNames_eq_iff_bindingsAgreeOnTree`.
  For each abstract atom in the tree, it requires equality of realized token
  identities, and for generated roles equality of the scheduled spelling.
  Thus the theorem exposes external-slot mappings and generated fresh bases
  as required information alongside names. Negative examples reject equal
  abstract trees after changing either the fresh base or an external-slot
  identity map. The theorem's axiom audit is `[propext]`; the direct
  `Abstraction.lean` elaboration and focused CTest both pass. The latter
  passed 2/2 including `lean_build` (120.85s on the final run). Further
  decomposed the compatibility predicate as
  `realizationRequirementsAgreeOnTree`: builtin/rigid roles are fixed, used
  external slots require equal identity mappings, and used generated offsets
  require equal fresh bases and names. The combined realization theorem and
  both predicate-equivalence audits report `[propext]`. Direct source tests
  cover the changed fresh base and changed external map. This remains a
  syntax-level characterization of an already supplied abstract tree; it
  does not prove interface extraction completeness or `Expands`/certificate
  transport.
  The latest Termux SSH retry after these source changes still returned
  `Connection refused`, so no updated transfer or Debian PRoot build was
  possible. A subsequent retry after the role-specific reuse predicate and
  final CTest run also returned `Connection refused`.
- Connected the role-specific syntactic criterion to the actual
  `BindingInterface` fields. `interfaceCoversAbstractTreeBindings` requires
  every used external slot and generated offset to be listed. Given matching
  mappings for declared external slots, each environment's generated names
  matching the declared binder names, and equal fresh bases only when the
  tree uses generated binders,
  `BindingInterface.realizationRequirements_of_tree_coverage` derives the
  explicit reuse requirements;
  `BindingInterface.realizations_equal_of_tree_coverage` derives equality of
  the concrete realizations. A regression uses a structurally accepted
  interface with one external slot and one generated binder. The new
  predicate theorem and combined equality theorem audit as
  `[propext, Quot.sound]`; the stronger necessary-and-sufficient syntax
  theorem remains `[propext]`. Module build and direct Lean regression passed;
  focused abstraction CTest passed 2/2 including `lean_build` in 120.93s.
  The coverage proof, type correctness, and lexical visibility remain
  explicit premises/obligations and are not derived from production macro
  semantics. A final SSH retry after this source change again returned
  `Connection refused` on port 8022.
- Made binding-reference coverage executable. `checkInterfaceTreeBindingCoverage`
  checks external slots and generated offsets against the interface lists;
  `checkInterfaceForAbstractTree` combines that result with the structural
  interface check. Soundness lemmas feed the checked result into
  `BindingInterface.realizations_equal_of_checked_abstract_tree`. The
  positive fixture passes both checks and derives equal realizations. The
  negative fixture omits a used external slot: `checkInterfaceStructure`
  still accepts its schema, while the combined tree-specific check rejects
  it. The checker soundness and checked sufficiency audits are
  `[propext, Quot.sound, Classical.choice]`. `lake build
  NLisp.ProofSharing.Instantiation` and direct Abstraction elaboration passed;
  focused CTest passed 2/2 including `lean_build` (121.04s). A post-change
  SSH retry again returned `Connection refused` on port 8022. Type correctness
  and lexical visibility are still not part of this tree-coverage checker.
- Added a distinct `TypedBindingUse` input carrying abstract binding role,
  spelling, type, definition origin, and lexical scope path. The executable
  `checkTypedBindingUse` requires rigid identity/name/type/origin agreement,
  external slot/name/type/origin agreement plus declaration-path visibility,
  and generated offset/name/type agreement plus binder-path visibility.
  `checkTypedBindingUse_sound` audits as `[propext]`; prefix-test reflection is
  also `[propext]`. Regression examples accept a visible nested occurrence
  and reject a sibling-scope occurrence, type mismatch, and origin mismatch.
  Lean 4.8.0 module build and direct `tests/ProofSharing/Abstraction.lean`
  elaboration passed. This still does not extract `TypedBindingUse` records
  from the typed expansion derivation or prove they describe every identifier
  occurrence; that integration remains an open obligation. The checker is
  sound for supplied typed use records, not yet a semantic interface checker.
  The subsequent focused CTest run passed 2/2 (`lean_build` 128.46s and
  `lean_proof_sharing_abstraction` 7.69s; total 136.18s). A fresh Termux probe
  again failed before authentication with `Connection refused` on port 8022;
  no updated source transfer or remote memory sample was possible.
- Strengthened the typed-use checker from one-way soundness to exact
  reflection: `checkTypedBindingUse` now computes the decidable
  proposition-level admission predicate directly, and
  `checkTypedBindingUse_eq_true_iff` proves acceptance iff that predicate.
  Both soundness and completeness audits are `[propext]`; the direct
  Abstraction elaboration passed after the change. The proposition is
  decidable using the list equality instances and the reflected scope-prefix
  relation. This removes implementation/specification drift within the
  supplied-use checker, but it does not produce those use records from
  production expansions.
- Added reflexivity and transitivity laws for `ScopePathPrefix`, with tests
  for same-path visibility and visibility inherited through a nested path.
  The checker/criterion reflection and these scope laws now pass the focused
  CTest end to end: 2/2 tests passed (`lean_build` 39.42s,
  `lean_proof_sharing_abstraction` 7.80s; total 47.24s). The preceding run
  failed because the test was edited while its build fixture was already in
  flight; the clean rerun passed on the latest source state.
  `scopePathPrefix_refl` and `_trans` have no axiom dependencies; direct
  Abstraction elaboration confirms these audits. The post-change SSH probe
  again returned `Connection refused` on port 8022, so no current-source
  transfer, remote verification, or memory reading could be made.
- Connected one checked typed use to `BindingInstantiation`: the executable
  `checkTypedBindingUseRealization` validates the role's realization against
  the observed concrete identity and the role's validity condition. The
  combined `checkTypedBindingUseAtIdentity` checks both interface admission
  and concrete realization; soundness yields an interface-admission proof and
  a valid role witness for that exact token. The reverse theorem uses the
  corresponding witness whose role is the occurrence's abstract binding.
  Axiom audits for soundness/completeness and witness extraction are
  `[propext, Quot.sound]`. Regression examples cover external-slot success,
  wrong-token rejection, and scope rejection; direct Abstraction elaboration
  and `lake build NLisp.ProofSharing.Instantiation` passed. The identity is
  still a supplied argument: extraction of typed occurrences and their
  resolved identities from the production expansion remains open.
  Focused CTest on this combined checker passed 2/2: `lean_build` 113.83s,
  Abstraction 8.07s, 121.94s total.
- Added `resolveScopedVariable` within the ProofSharing layer. Given a
  `ScopedSyntax.Var Γ t`, it computes the binding record at that de Bruijn
  position; type and identity lemmas connect the resolved record to `t` and
  `ScopedSyntax.bindingId`. `checkTypedBindingUseAtScopedVar` now takes such a
  typed variable and uses its actual resolved identity. Its soundness theorem
  returns interface admission, a role witness realizing that identity, and
  agreement of the resolved binding's type. Tests exercise head/tail lookup
  and an accepted scoped external use. The added scope resolver stays outside
  the baseline semantics module. `lake build NLisp.ProofSharing.Instantiation`
  and direct Abstraction elaboration passed; focused CTest passed 2/2
  (`lean_build` 111.69s, Abstraction 7.96s; total 119.67s). This still does not
  extract printed name, origin, abstract role, or structural path from
  production expansion evidence.
- Added `TypedScopedBindingUse` and an executable list checker over a supplied
  occurrence footprint. The all-occurrences soundness theorem shows every
  listed item is admitted by the interface and has a valid binding role
  realizing the identity of its typed scoped variable; completeness is proved
  from per-item acceptance. The audits are `[propext, Quot.sound]`. Tests check
  repeated valid uses, a rejected sibling-scope use, and the completeness
  direction. Module build and direct abstraction elaboration passed; focused
  CTest passed 2/2 (`lean_build` 110.80s, Abstraction 8.16s; total 118.98s).
  Coverage of the actual expansion's identifiers remains open because the
  occurrence footprint is still supplied separately.
  Direct elaboration after adding the resolver axiom audit also passed; the
  resolver type and identity lemmas have no axiom dependencies.
- Added an exhaustive structural collector over the typed `Expr` grammar.
  `collectTypedVariableOccurrences` retains each occurrence's type context,
  type, de Bruijn variable, and child-index path, including binder bodies.
  `collectCTypedStepOutputOccurrences` applies it to the typed output carried
  by an actual `CTypedStep`; `TypedVariableOccurrence.toTypedScopedBindingUse`
  transports the variable into a supplied scoped environment when the context
  types agree. The AST therefore determines the occurrence type and path, but
  name, origin, role classification, and environment identity still require
  corresponding semantic metadata. Tests cover `ite` branches and a lambda
  body, plus conversion to a checked external use. `lake build
  NLisp.ProofSharing.Instantiation` and direct Abstraction elaboration pass;
  the preceding focused CTest passed 2/2 (`lean_build` 111.81s, Abstraction
  8.17s; total 119.99s). The newly added CTypedStep wrapper was module-built
  after that CTest. A full proof that this collector's path occurrences match
  every atom of the C output under `output_corresponds` is still open.

- Follow-up CTest on the latest source, including the CTypedStep wrapper, passed 2/2: `lean_build` 45.73s, Abstraction 8.98s; total 54.72s. The Termux SSH retry still returned `Connection refused` on port 8022, so this source revision was not transferred or checked remotely. `git diff --check` reports widespread trailing whitespace across the repository diff, including unrelated modified files; it was left untouched rather than normalizing unrelated line endings.

- Proved `collectTypedVariableOccurrences_length`: the collector returns exactly one record per typed AST variable node, including under binders; the count is independent of the starting structural path. `lake build NLisp.ProofSharing.Instantiation` passed. The focused CTest on this change passed 2/2 (`lean_build` 115.16s, Abstraction 8.50s; total 123.68s). This establishes cardinality of the typed-side traversal only; correspondence to concrete C output atoms and their identities remains open.

- Added a concrete indistinguishability result for occurrence paths in the typed binding interface. The same external slot, name, type, and macro origin is admitted below its declared path `[0]` but rejected in sibling path `[1,1]`; erasing `scopePath` makes these requests identical, so no checker over the erased observation can be both sound and complete. `lake build NLisp.ProofSharing.InterfaceNecessity` and direct Lean 4.8.0 elaboration of `tests/ProofSharing/Necessity.lean` passed. The theorem audit reports `[propext]`.

- Proved an acceptance-side lower bound for the current DAG checker cost: an accepted table charges at least one unit for every entry (`checkSharedDAGWithCost_cost_ge_entries`). The proof shows successful verification cannot skip a row; rejected rows still pay their attempted entry cost. `sharedDAGEntryCheckCost_positive` and the recursive successful-prefix theorem establish it. `lake build NLisp.ProofSharing.SharedDAGCost` passed, direct Lean 4.8.0 test elaboration passed, and focused CTest passed 2/2 (`lean_build` 0.92s, shared-DAG cost test 2.07s; total 3.00s). Axiom audit: `[propext, Quot.sound, Classical.choice]`, inherited from the existing verified-summary/checker infrastructure. This lower bound complements, but does not close, the whole-checker polynomial bit-cost analysis or account for copier internals and big-integer/string comparison costs.

- CTest registration for the path-necessity result was also exercised: `lean_proof_sharing_necessity` passed 2/2 including the lean_build fixture (0.35s + 1.45s; total 1.82s). A fresh Termux SSH probe to `u0_a288@192.168.40.62:8022` again returned `Connection refused`; no transfer or remote memory/build check was possible.

- Strengthened the cost result with `checkSharedDAGWithCost_cost_ge_entries`: acceptance charges at least one unit per table row. The positive entry charge and successful-prefix induction prove every row was visited. `lake build NLisp.ProofSharing.SharedDAGCost`, direct test elaboration, and focused CTest passed (2/2; `lean_build` 0.92s, cost test 2.07s; total 3.00s). Audit: `[propext, Quot.sound, Classical.choice]` via existing checker infrastructure.

- Replaced the per-trans-row endpoint-size pair by a single maximum over the verified prefix. `verifiedPrefixEndpointBits_get_le` bounds every selected summary endpoint by that maximum, and `sharedDAGEntryCheckCost_le_prefixBound` now gives a uniform row bound: `2 * entryBits + ruleCount + 2 * prefixLength + 2 * prefixEndpointMaxBits`. The proof covers all entry constructors; trans rows use the prefix maximum, while refl/macro/congruence rows satisfy the same budget. The SharedDAGCost module builds and focused CTest passes 2/2 (`lean_build` 0.84s, test 2.14s; total 3.00s). This bounds each row but not yet the sum of prefix endpoint maxima across a full accepted table, nor omitted copier/string/integer work.

- CTest was rerun after adding the prefix-maximum bound and its regression example: 2/2 passed (`lean_build` 0.37s, shared-DAG cost test 2.18s; total 2.57s).

- Proved a cumulative endpoint-growth bound for successful direct DAG verification. For each accepted row, the new summary endpoint node maximum is at most the previous prefix maximum plus the row endpoint payload nodes (`verifySharedDAGEntry_endpointNodes_le`). The payload is bounded by that row encoded bits; induction over successful verification yields `verifiedPrefixEndpointNodes finalPrefix ≤ sharedDAGBits certificate` (`verifySharedDAGAuxWithCost_finalEndpointNodes_le_bits`). This bounds concrete endpoint growth across the entire checked table by the transmitted DAG bit size. The SharedDAGCost build and focused CTest passed 2/2 (`lean_build` 7.36s, cost test 2.56s; total 9.93s). The new theorem audits report `[propext, Quot.sound, Classical.choice]` through existing VerifiedSummary/checker witnesses.

- Added and tested `verifySharedDAGAuxWithCost_success_prefix_length`: every successfully checked DAG row appends exactly one `VerifiedSummary`; final prefix length is initial prefix length plus entry count. Combined with the endpoint-node growth bound, this establishes both the payload-growth and row-count invariants needed for the next whole-table cost proof. Latest focused CTest passed 2/2 (`lean_build` 0.37s, shared-DAG cost test 2.89s; total 3.28s). Axiom audit is `[propext, Quot.sound, Classical.choice]` through the existing summary verifier.

- Added the static-envelope theorem for successful verification and bounded the envelope by `2B + B*(ruleCount + 4B)`, with `B = sharedDAGBits certificate`. Focused CTest passed 2/2 (lean_build 1.04s, cost test 2.80s; total 3.86s). Limitation: this remains an abstract checker-operation count; copying internals, string comparisons, and big-integer bit costs are not modeled. Termux is still pending because port 8022 has refused connections.

- Connected the polynomial envelope to the accepted public checker: `checkSharedDAGWithCost_cost_le_quadratic` proves cost `≤ 2B + B*(ruleCount + 4B)` whenever the certificate is accepted. Added a regression example and axiom print. Lean 4.8.0 direct elaboration and focused CTest passed (2/2; total 4.08s). The theorem audits as `[propext, Quot.sound, Classical.choice]` through the pre-existing verified-summary/checker chain. The cost semantics still omits concrete copier internals and machine-level string/integer costs.

- Re-ran all registered ProofSharing tests after this theorem: CTest passed 19/19 in 61.51s, including negative cases and both DAG checkers. This verifies the integrated Lean proof-sharing selection, not C/Python integration, general typed transport, or Termux execution.

- Ran the `macros` comparison once through `tools/benchmark_certificates.py` (tree and shared DAG; normal and independent verification). Both formats passed. Certificate bytes were 233,555 (tree) vs 229,699 (DAG), a 1.65% reduction; generation took 75.24s vs 66.08s, independent verification 75.32s vs 64.93s, with about 853 MB sampled peak RSS for both. Raw CSV is saved in `benchmarks/tree-vs-shared-dag-macros-linux-repeat1-2026-12-07.csv`. This is one local Linux run; it is not enough to claim a stable speedup. The shared-DAG example has 39 syntax-tree definitions, so size improvement is modest for this workload.

- Proved accepted shared-DAG rule-use rows are declared in the rule environment, then added `extractAcceptedSharedDAGRuleDependencies`: under total matcher-metadata validity for declared rules, extraction always succeeds and preserves the exact ordered use-key sequence, including duplicates. The concrete two-row repeated-macro example elaborates; the focused shared-interface CTest passes 2/2 (2.74s). This is rule-footprint extraction only; extracting binding, hole, visibility, and type boundaries remains open.

- Full ProofSharing CTest passed 19/19 after the extraction change (61.15s). Termux SSH was retried with the configured strict host-key settings; port 8022 again returned `Connection refused`, so no transfer, remote memory reading, or Debian Lean check occurred.

- Connected accepted shared-DAG extraction to typed rules. The generalized `typedRuleContractInfo_metadata_agrees_any` proves that typed decoder success itself implies matching matcher name/arity metadata. `extractAcceptedTypedSharedDAGRuleDependencies` preserves exact keys while certifying every extracted dependency's typed name/arity, and the extracted list is proved to pass the existing rule-footprint gate. The repeated typed macro example and focused CTest passed 2/2 (3.00s, then 3.19s after generalization). Axiom audit: `[propext, Quot.sound, Classical.choice]`. It remains unproved that every rule in a parsed NLisp process certificate satisfies the typed decoder.

- Proved the extracted typed dependency list passes `checkSharedDAGRuleFootprint` itself, not just the lower-level decoder properties. The theorem covers exact ordered use coverage, membership, and typed record validity. Direct test elaboration and focused CTest passed 2/2 (3.44s; 3.19s after generalization). The unresolved premise is proving typed decoder success for every actual source rule from parsing/normalization.

- Added `extractSharedDAGRuleDependencies_of_checkedFootprint`: from an already accepted shared-DAG footprint, reconstruct the exact ordered table dependency records, show each decoded as typed and declared, and avoid requiring unused environment rules to be typed. The repeated-rule example elaborated; focused CTest passed 2/2 (3.66s). Axiom audit: `[propext, Quot.sound, Classical.choice]`. This is reconstruction after the footprint check, so the producer-supplied dependency list is still needed to invoke that gate.

- Connected that theorem to `CheckedSharedExpansion` as `reconstructed_shared_rule_dependencies` and registered a process-wrapper Lean test. It proves exact extracted row keys, typed rule metadata, and normalized-source membership from the wrapper's validated footprint. The new CTest passed 2/2 (1.78s total); axiom audit `[propext, Classical.choice, Quot.sound]`. The current wrapper still stores producer-supplied `ruleDependencies`; removing that input format and deriving its validity at ingestion remains open.

- After registering the wrapper test, the complete ProofSharing selection passed 20/20 in 63.48s, including the `lean_build` fixture.

- Added `CheckedAutoSharedExpansion`, whose checker derives the typed rule footprint from DAG macro rows and does not accept a producer-supplied dependency list. Its soundness path checks DAG acceptance, freshness, extraction success, exact use coverage, typed metadata, and source-rule membership. The process wrapper test passed 2/2; the complete 20-test ProofSharing selection passed in 63.55s. This is Lean-side only; the serialized C/Python producer/verifier still uses the supplied rule dependency list and needs integration work.

## Current audit update (2026-12-07)
- Added `readTypedAtom_buildsInterfaceOccurrence`, composing the real `readTyped` result for a nonliteral C atom with the reader's selected de Bruijn index and a witnessed interface role. It constructs the typed occurrence at root path `[]`, ties it to the exact C name entry, and proves its origin equals the interface role's origin. The identity-103/external-slot-33/origin-`some 2` regression passes. Direct Abstraction elaboration passes; this theorem's axiom audit is `[propext, Quot.sound, Classical.choice]`. Follow-up axiom probes show the dependency comes from the complete `readTyped` dispatcher (and `readTypedLet`), rather than the lexical literal routines: `readFloatLiteral` audits as `[propext, Quot.sound]`, while `readCharacterLiteral` has no axioms. Focused CTest passed 2/2 (`lean_build` 123.29s, Abstraction 12.76s; total 136.07s). Transferred r24 source/test/records; all four SHA-256 values matched. Debian PRoot Lean 4.8.0 built all 13 targets and elaborated Abstraction successfully. Remote memory: 5.4 GiB RAM, 1.6 GiB available, 1.6/6.0 GiB swap used. A final records-only archive was uploaded to Termux, but extraction/hash confirmation of that updated record copy remains pending.
- Proved `interfaceOriginOfEntry_eq_of_valid_binding`: if an interface role is a candidate, valid, and realizes the selected C entry identity, the executable identity search returns that unique role and the origin adapter returns that role's interface origin. Added the concrete identity-103/external-slot-33/origin-`some 2` regression. The theorem audit is `[propext, Quot.sound]`; module build and direct Abstraction elaboration pass. Focused CTest passed 2/2 (`lean_build` 120.97s, Abstraction 12.22s; total 133.23s). Transferred r23 source/test/records; all four SHA-256 values matched. Debian PRoot Lean 4.8.0 built all 13 targets and elaborated Abstraction successfully. Remote memory: 5.4 GiB RAM, 1.6 GiB available, 1.6/6.0 GiB swap used. A final records-only sync with this remote result is pending. The statement is conditional on role membership and interface metadata; it does not prove complete production metadata extraction.
- Removed the arbitrary origin callback from `resolveTypedOccurrenceFromInterface`. `interfaceOriginOfBinding` obtains external/rigid origins from their matching interface rows and assigns `none` to builtin/generated roles; `interfaceOriginOfEntry` first uses the verified finite identity classifier. The resolver now derives both role and origin from the same selected entry plus interface, and the regression confirms external slot 33's origin is `some 2`. Module build and direct Abstraction elaboration pass; focused CTest passed 2/2 (`lean_build` 121.32s, Abstraction 11.93s; total 133.26s). Transferred r22 source/test/records with all four SHA-256 values matching; Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated Abstraction successfully. Remote memory: 5.4 GiB RAM, 1.7 GiB available, 1.6/6.0 GiB swap used. A records-only synchronization with the remote result is pending. This makes origin policy deterministic relative to an already materialized interface, not evidence that production expansion metadata was extracted completely.
- Replaced the dependent-sigma classifier payload with `ValidBindingRoleResolution`, a named record. The first audit still showed `Classical.choice`; tracing the cause showed both search theorems used `by_cases` without the finite decidability instance for `BindingInstantiation.Valid`. Supplying that instance by cases on `AbstractBinding` removed `Classical.choice`: finite-search complete/sound and interface-classifier sound/unique now audit as `[propext, Quot.sound]`. Direct Abstraction elaboration passed; focused CTest passed 2/2 (`lean_build` 121.50s, Abstraction 12.10s; total 133.63s). Transferred r21 source/test/records; all four SHA-256 hashes matched. Debian PRoot Lean 4.8.0 built all 13 targets and elaborated Abstraction successfully. Remote memory after build: 5.4 GiB RAM, 1.7 GiB available, 1.6/6.0 GiB swap used. A records-only synchronization with the remote result remains pending. This reduces axiom reliance but does not remove `propext` or `Quot.sound`.
- Added search soundness and role uniqueness: every successful finite search returns an interface candidate with a valid role and exact realization, and if another valid role in the same instantiation realizes the same identity then `realize_eq_iff_of_valid` forces it to equal the returned role. The Abstraction regression states the concrete classifier output is external slot 33 and uses the uniqueness theorem to prove it. Local module build and direct Lean elaboration pass; focused CTest passed 2/2 (`lean_build` 116.70s, Abstraction 11.48s; total 128.24s). The soundness/uniqueness audits include `[propext, Quot.sound, Classical.choice]`. Transferred r20 source/test/records in one archive; all four SHA-256 values matched. Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated Abstraction successfully. Remote memory after build: 5.4 GiB RAM / 1.7 GiB available; swap 1.6/6.0 GiB used. A final record sync with this remote result remains pending.
- Proved `findValidBindingRoleRealizing_complete` for the finite search and lifted it to `classifyInterfaceBindingIdentity_complete`: any valid interface candidate whose realization equals the selected identity guarantees successful classification. The Abstraction regression now derives acceptance from membership of external slot 33 in the candidate list, then verifies that the witnessed occurrence resolves identity 103. Local module build and direct Abstraction elaboration passed; focused CTest passed 2/2 (`lean_build` 114.74s, Abstraction 11.31s; total 126.12s). The theorem's axiom audit reports `[propext, Quot.sound]`, inherited from the current dependent identity/equality representation. Transferred r19 source/test/records as one archive; all four local/remote SHA-256 hashes matched. Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated Abstraction successfully. Remote memory after build was 5.4 GiB RAM / 1.7 GiB available and swap 1.6/6.0 GiB used. A final records-only archive that includes this remote result remains to be synchronized.

- Added finite interface-driven identity classification. `classifyInterfaceBindingIdentity` searches only builtin, external, rigid, and generated roles enumerated by the concrete interface; each returned role carries `BindingInstantiation.Valid` and exact identity realization evidence. `resolveTypedOccurrenceFromInterface` connects this search directly to the selected C name entry, removing the arbitrary caller-supplied role-classifier callback for this path. Abstraction regression resolves entry identity 103 to external slot 33 and proves realization. Local module build and direct Abstraction elaboration passed; focused CTest passed 2/2 (`lean_build` 114.70s, Abstraction 11.36s; total 126.08s). The classifier and resolver audit as `[propext, Quot.sound]`. r18 source/test/records batch was transferred and verified on Termux with matching hashes; Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated Abstraction successfully. RAM was 5.4 GiB total / 1.7 GiB available and swap 1.6/6.0 GiB used. A post-verification records-only archive was prepared with these CTest results, but two SSH/SCP attempts were refused, so Termux's copy of the records still reflects the earlier r18 record state. The interface search is complete only when the correct abstract role is represented in that interface; origin extraction remains caller supplied, and end-to-end `Expands` transport remains open. Remote CTest and C/Python integration remain unrun.

- Added `WitnessedTypedOccurrenceResolution` and `resolveTypedOccurrenceFromEntriesWithWitness`. The selected C name entry now carries its index-selection proof, name/origin agreement, abstract-role validity, and equality between the role realization and the exact entry identity. The role classifier must return a validity/realization witness; origin remains an explicit caller policy because `CNameResolution.Entry` stores no origin. A regression selects identity 4 as external slot 0. Local module build and direct Abstraction elaboration passed; focused CTest passed 2/2 (126.57s). For r17, all four source/test/record hashes matched after transfer. Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated Abstraction successfully; axiom audit includes `[propext, Quot.sound, Classical.choice]` on the resolver-list length theorem. RAM remained 5.4 GiB total with 1.6 GiB available and 1.6/6.0 GiB swap used. Remote CTest and C/Python integration remain unrun.

- The serialized C/Python shared-DAG process path now uses `CheckedAutoSharedExpansion` semantics and derives typed rule dependencies from macro rows with `checkSharedDAGWithExtractedRuleFootprintFresh`; no producer-supplied rule dependency sidecar is serialized. The direct-checker generator and CLI certificate/independent replay tests pass locally (2/2, 65.72s on the current tree).
- Current broad verification: local full CTest excluding `lean_bridge` passed 51/52 in 807.18s; the sole failure is `poly_bridge`, where two proof examples exceed their 180s command timeout. An unbounded standalone run of `polymorphism.nlisp` ended with Lean status 137 in generated module Part44 after 3:29.79, indicating a memory/resource limit. All registered ProofSharing tests passed in that run. The full `lean_bridge` suite was not completed; its current kernel axiom audit and both shared-DAG integration cases pass individually.
- The source archive was transferred to Termux and the Debian PRoot Lean 4.8.0 module build and both shared-interface/process wrapper Lean test files pass. Python/CMake integration was not tested remotely because Debian lacks Python and the Termux-shared Android Python cannot link there. See `PROOF_SHARING_REPORT.md` for memory, axiom, benchmark, and run details.
- Additional current C/Python rejection-path checks passed: altered Lean certificate rejection, generated `sorryAx`/extra-axiom rejection, and termination/shared-format incompatibility (the last case was repeated). Four invocations passed in 7.44s.
- Reduced generated poly proof import depth by introducing `CProgramSyntax.forms`, reused by `CProgramScope`, and moving poly proof blocks before independent name/copy/termination/process correspondence blocks. Post-change shared-DAG generator, CLI independent replay, and format-selector checks passed 3/3; `polymorphic_recursion.nlisp` poly verification passed (67.68s). Larger poly checks remain resource-limited: `polymorphism.nlisp` is killed at Part14 and `math_macros.nlisp` at Part10 while checking `sourceBodyLowered`. A `native_decide` proof experiment was reverted because the expression equality has no `Decidable` instance; the axiom gate caught the failed proof's `sorryAx`.
- After the poly proof ordering change, retransferred the latest 2.3 MiB source archive. The `tools/verify_lean.py` SHA-256 matched across local and Termux. Debian PRoot Lean 4.8.0 rebuilt `NLisp.ProcessSharedDAGCertificate` and elaborated both shared-interface and process-certificate test files successfully.
- The later type-mode regression check caught that generated expansion evidence for builtins depends on `CCopyCorrespondence`. The final block order now places name/copy correspondence before expansion while retaining the early poly block. `LeanBridge.test_all_builtin_type_certificates` passed (124.66s), as did both shared-DAG generator/CLI replay tests (67.46s). The latest 2.3 MiB archive was retransferred; local/remote `tools/verify_lean.py` hashes match, and remote Lean 4.8.0 build plus both focused Lean files pass.
- [x] Reconnect to Termux SSH and confirm Debian Lean/memory; rerun the local one-example tree vs shared-DAG benchmark and preserve its CSV. Results are recorded in the report. The two benchmark runs have different environment hashes, so a controlled multi-run comparison remains open.
- Added an occurrence-indexed resolver adapter. On successful resolution of the typed AST traversal, a projection theorem proves every original occurrence appears exactly once and in order; the CTypedStep wrapper applies the adapter to the certified typed output. The Instantiation module build and Abstraction regression elaboration pass, with no axioms for the projection theorem. The remaining hard obligation is extracting correct names, roles, origins, and concrete lexical scopes from production C/typed correspondence rather than supplying resolver metadata.
- Refined the projection proof after its initial axiom audit exposed `propext`: constructor-level Option equality elimination now yields an axiom-free theorem. The registered local abstraction CTest passed 2/2; the latest source was retransferred and Debian PRoot Lean 4.8.0 rebuilt the module and elaborated the regression with the same zero-axiom audit.
- Formalized a reader limitation: `readTyped_eq_of_same_atom_name` proves equal-spelling C atoms decode identically even when their tokens/origins differ. The test elaborates; its audit is `[propext, Quot.sound, Classical.choice]` via the reader stack. This demonstrates why an identity-bearing resolver input is necessary; it does not construct the correct resolver input.
- Added a constructive C-environment bridge. `typedEnvironmentOfNameEntries` mirrors `CNameResolution.Entry` order, and a successful `findName` lookup now proves the typed lookup's de Bruijn variable resolves to that entry's concrete identity. The duplicate-name regression confirms front entry identity 11 wins over shadowed identity 22. Module build and Abstraction CTest passed 2/2 (132.42s); the theorem audit is `[propext]`. Still open: proving production typed environments and every reader output path correspond to the actual copied C tree and full typed scope.
- Retransferred this revision to Termux; hashes match for the module and Abstraction test. Debian PRoot Lean 4.8.0 module build and direct Lean regression elaboration passed, with the same `[propext]` dependency for the C `findName` bridge.
- Extended C name-entry resolution by a typed AST de Bruijn index. The exact entry now determines identity, name, and lexical scope; role/origin remain caller policies. Regression interface check, local direct Lean elaboration, and focused CTest passed 2/2 (9.77s). Axiom audits: resolver/index selection `[propext]`; occurrence projection has no axioms. Reconnected Termux, recorded 5.4 GiB RAM / about 1.3 GiB available / 900 MiB swap used, transferred the current tree, checked matching source hashes, and passed Debian PRoot Lean 4.8.0 build and direct Abstraction elaboration. Production C output-tree alignment and remote C/Python replay remain open.
- Connected the actual `readTyped` atom branch to the C name environment: for non-literal names, decoding from `typedEnvironmentOfNameEntries` yields the de Bruijn variable and identity chosen by `findName`. The concrete `v` regression, local Lean build/elaboration and focused CTest passed 2/2 (128.75s; build fixture 118.46s). Axiom audit `[propext, Quot.sound, Classical.choice]` comes from the typed lexical reader. Latest source hashes match after Termux transfer, and Debian PRoot Lean 4.8.0 build/direct regression elaboration pass. General compound-tree alignment, automatic role/origin extraction, and full typed derivation transport remain open.
- Retained the selected C entry's exact list index through `lookupTyped` and `readTyped`, then proved the occurrence resolver returns the matching name/scope annotation. A duplicate `v` regression confirms front-to-back shadow resolution end-to-end for one atom. Local build, direct Lean elaboration and CTest passed (2/2, 127.78s); Termux hashes matched and Debian PRoot Lean 4.8.0 build/direct regression passed. Axiom audits are recorded in the report. Compound-tree/path alignment, production environment construction, role/origin derivation and general typed derivation transport remain outstanding.
- Added a compositional alignment case for `(+ left right)`: successful variable operand reads yield the nested builtin application, whose typed occurrence paths are `[0,1]` and `[1]`; the source C operands are at `[1]` and `[2]`. The regression resolves two distinct operands and checks the source `treeAtPath` results plus the typed AST occurrence list. Local Lean build/direct elaboration, focused CTest 2/2 (127.99s), and Termux Debian PRoot build/direct elaboration passed; hashes matched. The typed AST path theorem is axiom-free; reader recursion inherits `[propext, Quot.sound, Classical.choice]`. Only the addition case is covered; other reader constructors, production C correspondence, binders, and role/origin extraction remain open.
- Added axiom-free conditional AST occurrence enumeration and a regression example for its three branch paths. Directly simplifying `readTypedOutput` for `if` hit Lean's simplifier limit; concrete reader reduction hit status 137, so that proof attempt was removed and recorded as a reader-computation resource limitation. After cleanup, local module build/direct elaboration and focused CTest passed 2/2 (127.00s; then 9.94s with cached build for the isolated test). The final isolated test was transferred to Termux; local/remote hashes match, and Debian PRoot Lean 4.8.0 build/elaboration passed. No typed reader-to-source alignment is claimed for conditionals.
- Tried a further equation-lemma proof for the conditional reader with increased heartbeats; it still failed under mutual-reader simplification and was removed. Restored source hashes are identical to the Termux-verified archive, local module build/direct test passed, and focused CTest passed 2/2 (10.04s with cache). Conditional readTypedOutput correspondence remains an explicit open item.
- Added a necessity witness over the actual `readTyped` result: equal-spelling atoms with distinct token identities are observationally equal to the reader, though complete atom-preservation validity differs. Local module/direct test and focused CTest passed (2/2, 4.17s cached). Axiom audit: `[propext, Quot.sound, Classical.choice]`. Retransferred revision r3; hashes matched; Debian PRoot Lean 4.8.0 built all 14 targets and directly elaborated Necessity with exit code 0. This establishes indispensability only when the checker observes reader output alone; identity can still be carried by separate certificate evidence.
- Re-audited benchmark provenance. The preserved 24-row macros comparison contains three repetitions per format under one NLisp executable hash and one environment hash; median generation, re-execution verification, and independent verification are 70.139/70.586/71.506 s for tree versus 59.368/59.391/59.254 s for shared DAG, with a 2.64% smaller serialized bundle. The old “controlled comparison open” note concerned combining separate runs with differing hashes and is clarified in the report. Broader workloads and empirical-to-formal cost linkage remain open.
- Updated the benchmark harness to hash the NLisp executable, verifier, harness, and input source for successful and failed rows; the focused Python tests passed 3/3. Ran a fresh paired macros comparison and preserved all 8 successful rows. Shared DAG reduced bundle size 2.46%, proof-body source 9.33%, and measured generation/re-execution/independent verification times 15.12%/13.95%/12.62% in this single-repeat sample. Full measurements and hashes are in the report and CSV. Multiple representative workloads and repeated runs under an identical environment remain needed for stronger claims.
- Transferred the Python-only harness update to Termux as archive r4. Local/remote SHA-256 values matched for the harness and regression file; Termux Python ran the focused benchmark tests successfully (3/3). Lean sources did not change in this step.
- Continued the conditional reader proof investigation in isolated scratch files: helper factoring and targeted unfolding still triggered the simp step limit, while symbolic `rfl` could not resolve the branch-name equality. No failed experiment was left in source; a reader refactor or explicit branch equation is still needed.
- Added `collectTypedVariableOccurrences_paths_extend_base`, proved by induction over every typed-expression constructor, plus a regression for conditional variable occurrences rooted at `[4, 7]`. Local module build and direct Abstraction elaboration passed; CTest passed 2/2 (124.94s including the Lean build fixture). The theorem's audited axiom set is `[propext]`. It gives subtree path-prefix preservation but not yet source-tree alignment, path uniqueness, or binding identity/provenance extraction.
- Resumed Termux SSH and retransferred the r6 source snapshot. Local/remote SHA-256 matched for `Instantiation.lean` and `Abstraction.lean`; Debian PRoot Lean 4.8.0 built all 13 targets and elaborated the direct Abstraction test successfully. The path theorem again audited as `[propext]`. Sampled Termux memory was 5.4 GiB total, about 1.2 GiB available, with 1.2 GiB swap in use. This confirms the Lean snapshot only; broader C/Python integration and large workloads remain unverified there.
- Derived `collectTypedVariableOccurrences_path_length_ge_base` from the subtree path-prefix theorem and added a conditional AST regression under `[4, 7]`. Local module build and direct test elaboration pass; the theorem audit is `[propext]`. Focused CTest passed 2/2 (`lean_build` 116.07s; Abstraction 9.99s). Retransferred archive r7 and matched local/remote hashes for both changed Lean files; Debian PRoot Lean 4.8.0 built all 13 targets and elaborated the test successfully. During compilation `free -h` showed 5.4 GiB RAM, 1.2 GiB available, and 1.3/6.0 GiB swap used; `/proc/swaps` was inaccessible in PRoot. Path uniqueness and alignment to source C trees remain open, as do remote C/Python integration checks.
- Proved `collectTypedVariableOccurrences_paths_pairwise_distinct` for every typed expression constructor using distinct child-edge indices, and added a conditional AST regression. The theorem audit is `[propext]`; local module build/direct test and CTest passed (2/2, 126.17s). Archive r8 hashes match for the module and Abstraction test; Debian PRoot Lean 4.8.0 built all 13 targets and elaborated the test. This closes typed-side path uniqueness; matching all paths to source C output trees and recovering production identity/origin remain open.
- Final r9 cleanup changed only unused proof-case binder names. Rebuilt and reran the direct Abstraction test locally and in Debian PRoot Lean 4.8.0; final hashes match (`Instantiation.lean` `abe9924752569e5927b6163e2bb86c7c4b8a7d5bc51e8efa4d6f797728159bd0`, `Abstraction.lean` `610b37c1f3d7eb6f8005d1d6da1059b21117c4251dd9903bcd47c7cd040a84b4`). Final local focused CTest passed 2/2 (124.94s). Path uniqueness is verified on the final source; the remaining open items are source C-tree alignment and production identity/origin extraction.
- Added the C-tree path-composition law and used it to prove typed addition occurrence paths map to their original operand subtrees (`[0,1] ++ suffix` to C path `[1] ++ suffix`; `[1] ++ suffix` to `[2] ++ suffix`). The successful `readTyped` addition regression now checks the translation for every typed variable occurrence. Local module build/direct test passed and final focused CTest passed 2/2 (190.56s). r10 local/remote hashes match for `CExpansion.lean`, `Instantiation.lean`, and `Abstraction.lean`; Debian PRoot Lean 4.8.0 built all 13 targets and elaborated the regression. New theorem audits are `[propext]`. This proves structural path translation for `+`, while source node token identity/origin/role and the other Reader constructors remain open.
- Generalized source-path alignment to binary curried builtin applications with a variable-free function expression, then specialized the theorem to both `-` (integer result) and `<` (boolean result). Added `readTyped_sub_of_variable_operands` and `readTyped_lt_of_variable_operands`, plus regressions that show the actual reader result, every typed occurrence path, and translation to the original source operand trees. Module build and direct Abstraction elaboration passed; focused CTest passed 2/2 (`lean_build` 113.22s, Abstraction 10.41s; total 123.64s). The preceding r11 Termux build/direct test passed on the unchanged path-composition revision. These newest `-`/`<` additions still require batched transfer and Termux verification. Operator path alignment is now covered for `+`, `-`, and `<`; other operators/readers, concrete token/provenance extraction, and full derivation transport remain open.
- Completed the batched r12 Termux transfer for the subtraction/comparison lemmas, regression, and both research records. All four local/remote SHA-256 hashes matched. Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated `Abstraction.lean` with exit code 0. `free -h` before/after showed 5.4 GiB RAM total, 1.6 GiB available at both samples, and 1.6 GiB of 6.0 GiB swap used. This verifies the transferred Lean revision and regression; no remote CTest or C/Python replay was run.
- Re-ran the current shared-DAG C/Python bridge cases with the correct harness invocation: `test_shared_dag_cli_certificate_and_independent_replay` and `test_expansion_format_selector_shared` passed 2/2 in 84.47s. Independent replay still succeeds with `--nlisp NO_SUCH_EXECUTABLE`. A preliminary unittest invocation had passed selector names as the verifier's positional arguments and failed; it was corrected, and that failed invocation does not indicate a product defect.
- Added `CrossInstanceTypedScopedBindingUse` and `checkTypedScopedBindingUses_crossInstantiation_sound`. From an accepted source footprint, the theorem transports interface admission to a target scope when each source-valid abstract role remains valid and each target scoped variable resolves to that role's target realization. The example shifts an external slot from token 4 to token 7; a negative example rejects a target scope that still claims token 4. Direct Abstraction elaboration passed; audit is `[propext, Quot.sound]`. Focused CTest passed 2/2 (`lean_build` 114.97s, Abstraction 10.68s; total 125.67s). This proves a binding-footprint sufficiency condition, not `Expands` derivation or copier transport. The newest source/test change still needs Termux transfer and verification.
- Completed the batched r13 transfer of the cross-instantiation theorem, positive/negative regression, and both records. All four local/Termux hashes matched. Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated Abstraction successfully; the theorem audit remained `[propext, Quot.sound]`. `free -h` samples showed 5.4 GiB RAM, 1.6 GiB available, and 1.6/6.0 GiB swap used before and after. This verifies the binding-footprint result on ARM64; it does not establish cross-environment `Expands` derivation transport or remote CTest/C/Python integration.
- Re-ran the complete registered Lean ProofSharing selection on the current source: 20/20 tests passed in 67.34s, including the cross-instantiation regression, all interface and DAG negative tests, shared-DAG soundness/cost, generated-binder families, and copier transport. This is the ProofSharing suite only; the full project CTest still has the documented `poly_bridge` resource/timeout issue.
- Strengthened the occurrence-footprint result to an iff theorem: when abstract-role validity agrees in both environments and each concrete scoped identity equals that environment's realization, the two interface-use checkers return the same Boolean. A single-external-slot example exercises the iff at identities 4 and 7. The direct Abstraction test and focused CTest passed; CTest 2/2 (`lean_build` 113.89s, Abstraction 10.67s; total 124.57s). The iff theorem audits as `[propext, Quot.sound]`. This is an iff for the supplied typed binding footprint, not for full macro derivations. This latest increment awaits Termux synchronization.
- Batched r14 to Termux with the iff theorem, regression, and records. All four SHA-256 hashes matched; Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated Abstraction with exit code 0. The soundness and iff theorem audits both report `[propext, Quot.sound]`. Remote `free -h` before/after showed 5.4 GiB total RAM, 1.6 GiB available, and 1.6/6.0 GiB swap in use. This verifies r14 on ARM64; remote CTest and C/Python integration remain unrun.
- Added `TypedVariableOccurrence.toCrossInstanceTypedScopedBindingUse`, constructing a paired record from the same actual typed-AST occurrence and two `TypedOccurrenceResolution` values. It requires agreement on abstract binding role, spelling, and origin, then transports the occurrence's de Bruijn variable into each typed scope. Reworked the 4→7 external-slot regression to use this constructor; the mismatched-token negative remains. Module build and direct test passed; focused CTest passed 2/2 (`lean_build` 114.54s, Abstraction 11.03s; total 125.58s). Full occurrence-list pairing from two resolver traversals and extraction of their correct metadata policies remain open. This revision is pending Termux verification.
- Transferred r15 in one source/test/records batch. All four SHA-256 hashes matched locally and on Termux. Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated the paired-occurrence regression successfully; the cross-instantiation theorem audits remain `[propext, Quot.sound]`. `free -h` showed 5.4 GiB total RAM, 1.6 GiB available, and 1.6/6.0 GiB swap used before and after. This verifies the single-occurrence resolver constructor on ARM64; remote CTest and C/Python remain unrun.
- Focused CTest on the resolver-pairing and length regression passed 2/2 (`lean_build` 0.32s, Abstraction 11.08s; total 11.44s). Termux synchronization remains pending.
- Completed r16 synchronization of the resolver-pairing implementation, regression, and records. All four local/Termux hashes matched. Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated Abstraction successfully. The length theorem audit is `[propext, Classical.choice, Quot.sound]`. `free -h` showed 5.4 GiB RAM total, 1.6 GiB available, and 1.6/6.0 GiB swap used before and after. This verifies paired occurrence traversal on ARM64; full T1 transport and remote CTest/C/Python integration remain unproved/unrun.
- Added heterogeneous parameterized-edge composition: each edge existentially carries its own parameters, body, successful hole match, selected production rule, dispatch-safety proof, and fuel bound. A finite chain of such possibly different invocations now yields actual `CExpansion.Expands` evidence; a two-edge theorem regression composes independent edge witnesses. Local target build and direct test elaboration passed. Transferred both Lean files to Termux `NLisp-verify-r7`; local/remote SHA-256 values matched, and Debian PRoot Lean 4.8.0 target build plus direct test elaboration passed (exit 0). Arbitrary non-parameterized dispatch, generated binders, type preservation, and interface inference remain open.
- Generalized the heterogeneous parameterized chain across binding-code realizations of one abstract rule environment. Each edge transports its own selected rule membership, macro-name dispatch safety, and reference-fuel bound; induction yields a second concrete `Expands` derivation. Regression composes two independent edge witnesses and projects the second environment. The new theorem audits as `[propext, Quot.sound, Classical.choice]`. Local module build/direct test elaboration passed and focused CTest passed 2/2 (7.92s). Transferred source, test, and records to Termux `NLisp-verify-r7`; all four local/remote SHA-256 values matched. Debian PRoot Lean 4.8.0 target build and updated direct test elaboration passed. Termux post-run memory was 5.4 GiB RAM, 1.7 GiB available, and 1.6/6.0 GiB swap used. Generated-binder transport, type preservation, and typed interface evidence remain open.
- Reified a heterogeneous parameterized edge as a legacy `macroStep` certificate and composed finite chains with `.trans`, proving the total legacy checker accepts the result. Added a regression constructing a checked certificate from two independent edge witnesses; direct elaboration and focused CTest passed 2/2 (7.21s). The axiom set remains `[propext, Quot.sound, Classical.choice]`. Transferred source/test/records to Termux `NLisp-verify-r7`; all four SHA-256 values matched. Debian PRoot Lean 4.8.0 target build and regression elaboration passed. Termux post-run memory was 5.4 GiB RAM, 1.7 GiB available, 1.6/6.0 GiB swap used. A compressed shared-DAG certificate for this chain remains open.
- Connected the two-edge heterogeneous parameterized case directly to `SharedDAGCertificate`: the producer emits two checked macro rows plus `.trans 0 1`, and proves both `checkSharedDAG = true` and exact checked root endpoints. The regression is polymorphic in edge contents. Axiom audit: `[propext, Quot.sound, Classical.choice]`. Local target build and direct test elaboration passed; focused CTest passed 2/2 (7.24s). Transferred source/test/records to Termux `NLisp-verify-r7`; all four local/remote SHA-256 values matched. Debian PRoot Lean 4.8.0 target build and direct regression elaboration passed. Termux post-run memory was 5.4 GiB RAM, 1.6 GiB available, and 1.6/6.0 GiB swap used. Arbitrary-length table production and measured size reduction remain open.
- Extended heterogeneous shared-DAG construction from two to three edges. The table records each checked macro step once, then `.trans 0 1` and `.trans 2 3`; the direct checker accepts it and the root endpoints are the whole chain's endpoints. The theorem audit is `[propext, Quot.sound, Classical.choice]`. Local build/direct test passed; focused CTest passed 2/2 (7.17s). Transferred source/test/records to Termux `NLisp-verify-r7`; all four local/remote SHA-256 values matched. Debian PRoot Lean 4.8.0 target build and regression elaboration passed. Arbitrary-length generation and a size-reduction result remain open.
- Added an arbitrary finite data-carrying `ParameterizedExpansionTrace`, a sequential shared-DAG table layout, and the exact row-count invariant `length + 1 = 2 * stepCount`; regression converts a two-edge heterogeneous proof chain to a trace. Local target build/direct elaboration passed. Axiom audits: chain-to-trace `[Classical.choice]`, row count `[propext, Classical.choice, Quot.sound]`. Transferred Lean source and test to Termux `NLisp-verify-r7`; both hashes matched. Debian PRoot Lean 4.8.0 target build and direct regression elaboration passed; memory was 5.4 GiB RAM, 1.7 GiB available, swap 1.6/6.0 GiB. The generated table's arbitrary-length checker-acceptance proof is still outstanding.
- Added generic successful-traversal invariants for shared DAGs: the returned root is the final verified summary, and prefix length grows by one per accepted row. These justify the generated table's previous-root and new-step indices. SharedDAG and AbstractCopierTransport target builds plus direct regression elaboration passed. Axiom audits: `[propext, Quot.sound]` and `[propext, Quot.sound, Classical.choice]` respectively. Still open: proving the arbitrary-length trace table itself checker-accepted.
- Added `ParameterizedExpansionEdgeData.toVerifiedSummary` with a proof that its macroStep passes the verifier, plus generic `verifySharedDAGAux_append_two` for appending an accepted step and composition row. Local target build and direct regression elaboration passed. Axiom audits: edge `[propext, Quot.sound, Classical.choice]`; append `[propext, Quot.sound]`. Trace-generated trans lookup/join and arbitrary-length checker acceptance remain open.
- Proved arbitrary-length `ParameterizedExpansionTrace.sharedDAG_checked` and the public heterogeneous-chain `has_sharedDAG` producer, with exact endpoints and accepted `checkSharedDAG` output. Added two-edge and three-edge trace regressions plus row accounting. Axiom audits: `[propext, Quot.sound, Classical.choice]` for checked trace/producer and `[Classical.choice]` for extracting edge witnesses. Factored trans summary construction required downstream updates in SharingFamilies and SharedDAGCost. Local Lean target build passed; focused CTest passed 2/2 (`lean_build` 12.54s, regression 7.67s). Transferred all seven changed files to Termux `NLisp-verify-r7`; hashes matched. Debian PRoot Lean 4.8.0 built the 41-target dependency set and directly elaborated the regression. Memory after run: 5.4 GiB RAM, 2.4 GiB available, swap 2.0/6.0 GiB. General typed derivation transport, size reduction, and C/Python integration remain open.
- Extended atom-only pattern reference transport to duplicate binder names: a newest-first stack lookup matches the concrete rename list and tracks the selected binder index; arbitrary branching reference trees now produce `ReferenceCopyTree` under that environment. Regression examples verify duplicate-name shadowing and offset 1. Axiom audit: `[propext, Quot.sound, Classical.choice]`. Local focused CTest passed 2/2 (`lean_build` and `lean_proof_sharing_reference_tree`). Transferred all five source/test/report files to Termux `NLisp-verify-r7` with matching hashes; Debian PRoot Lean 4.8.0 built the 17-target dependency set and elaborated the direct regression file. Post-run memory: 5.4 GiB total, 2.3 GiB available, swap 1.9/6.0 GiB. This verifies the T1 reference-copy increment only. Pending: connect the selected offset to generated typed binding metadata. Whole match and derivation transport remain open.
- Connected the shadowing-selected pattern position to the actual contiguous `CMacroCopy` token allocation: `patternBinderStackLookup_token_offset` identifies its generated offset, and new copier lemmas show final-environment lookup and body-reference realization by `.generated offset` under matching fresh bases, without distinct binder names. The regression confirms the second duplicate spelling selects offset 1; `#print axioms` gives `[propext, Quot.sound, Classical.choice]` for the copier theorems. Local focused CTest passed 2/2. Termux received the module, regression, and research records with matching SHA-256 values; Debian PRoot Lean 4.8.0 built the 16-target dependency set and elaborated the regression with axiom audits. Memory after verification: 5.4 GiB total, 2.2 GiB available, swap 1.9/6.0 GiB. Remaining for T1: bind this selected identity to the matching typed `GeneratedBinding` descriptor and scope/type metadata, then transport complete nested match/derivation traces.
- Added `materializeGeneratedBindings_get?_correspondence`: at each index the materialized generated offset and its extracted name/type/scope metadata remain aligned, including duplicate names. Abstraction regression confirms index 1 carries offset 2 and the second `x` descriptor with its distinct type and scope path. `Instantiation` builds and focused CTest passes 2/2 (`lean_build` 119.92s, Abstraction 12.91s). The theorem axiom audit is `[propext]`. Termux hashes matched for the module, regression, and records; Debian PRoot Lean 4.8.0 built the 13-target dependency set and elaborated Abstraction. Memory: 5.4 GiB total, 2.2 GiB available, swap 1.9/6.0 GiB. This provides the generic positional typed-descriptor bridge; selecting this row from the copier's shadowing index in a complete match trace remains open.
- Added source-driven match metadata name-order preservation: the extracted typed descriptor names equal the checked profile's binder spellings in copier order, including duplicate spellings. Regression for `Cons x xs` confirms both projections yield `["x", "xs"]`. Axiom audits: pair construction `[propext]`; typed source extraction `[propext, Quot.sound]`. Local focused CTest passed 2/2 (`lean_build` 121.10s, Abstraction 13.00s). Termux hashes matched; Debian PRoot Lean 4.8.0 built 13 targets and elaborated Abstraction. Post-run memory: 5.4 GiB total, 2.2 GiB available, swap 1.8/6.0 GiB. Remaining: connect a specific case-local shadowing index through prior-case fresh advances to its exact interface descriptor, and transport the complete body/derivation.
- Proved `sequentialBinderOffsets_get?` and connected the shadowing-selected pattern index to a materialized typed descriptor with `patternBinderStackLookup_materialized_typed_descriptor`, including offset/name/type/scope. The duplicate-`x` regression selects index 1 and its Boolean descriptor at scope `[1]`. Axiom audit: `[propext, Quot.sound, Classical.choice]`. Local focused RuleTransport CTest passed 2/2; Termux Debian PRoot Lean 4.8.0 built 16 targets and elaborated the regression; source/test hashes matched; memory was 5.4 GiB total, 2.1 GiB available, 1.8/6.0 GiB swap used. Remaining: derive metadata and cumulative offsets jointly from the actual checked match schedule and transport complete body/derivation.
- Added per-case binder counts, flattened descriptor index bases, generated-offset bases, and `matchCaseBinderOffsets_case_local_index`. The theorem lifts a local pattern position across arbitrary preceding supported cases while accounting separately for descriptor count and copier counter advances. A two-`Cons` regression maps the second case's local index 1 to flattened descriptor index 3 and generated offset 3. Axiom audit: `[propext, Classical.choice, Quot.sound]`. Local Instantiation/RuleTransport builds and direct Lean elaborations passed. A focused CTest attempt was cancelled while silent; it is not counted as passing. Current Termux revision intentionally remains older per user instruction; transfer is paused. Remaining: derive case row/count/base evidence with the selected typed descriptor and prove complete body/derivation transport.
- Closed the selected case-local binder to materialized typed descriptor bridge for the supported checked `Cons`/`Some` match grammar. `patternBinderStackLookup_checkedMatch_typed_descriptor` composes the shadowing lookup, source-derived case names and type metadata, checked match count/index/offset bases, C `copyCasesWithMacros` success, and interface materialization. The two-case regression proves that second-case `ys` at local index 1 selects descriptor index 3, offset 3, type `List Integer`, scope `[1]`; copied binder tokens are 23 and 26. Axiom audit: `[propext, Quot.sound, Classical.choice]`. Instantiation/RuleTransport builds and direct Lean regressions passed; latest focused CTest remains unrun after its earlier interrupted attempt. Transfer is still paused. Full body/derivation transport and broader grammar remain open.
- Added `copyPatternWithMacros_atom_selected_reference_body_shadowing`: for any successful atom-pattern copy, the actual recursive copier output for a same-spelled atom body reference uses the binder selected by the stack-aware lookup, including duplicate names. A parametric regression elaborates the connection; module build and direct `ReferenceTree.lean` elaboration passed. Axiom audit is `[propext, Quot.sound, Classical.choice]`. This is still limited to reference-only bodies and is not yet composed with checked-match typed descriptors or whole derivation transport. CTest was not rerun, and Termux transfer remains paused.
- Added token-schedule conclusions for that body bridge and shifted them over prior match-case counter advances. A `y`/`ys` copied pattern at counter 6 proves the shadowing-selected body reference emits `#%nlisp8`/token 26; with root counter 4 and case shift 2, this is global offset 3, matching the checked-match descriptor regression. `lake build NLisp.ProofSharing.ReferenceTree` and direct test elaboration passed; focused `lean_proof_sharing_reference_tree` CTest passed 2/2 (including `lean_build`, 23.02s); axiom audit `[propext, Quot.sound, Classical.choice]`. Full derivation transport and deriving local pattern-copy evidence from the enclosing match-copy output remain open. No Termux transfer for this increment.
- Added `copyCasesWithMacros_profile_extract_bound_pattern`, recursively deriving an indexed case's source row, local `copyPatternWithMacros` success, rename environment, and body-copy success directly from the full successful `copyCasesWithMacros` run. It proves the extracted pattern copy starts at the checked profile's `fresh + offsetBase`, accounting for earlier pattern and body advances. A two-case successful copier regression extracts the second case at offset base 2 from root counter 4. Module build and direct test elaboration pass; focused `lean_proof_sharing_reference_tree` CTest passed 2/2 (including `lean_build`, 22.85s); axiom audit `[propext, Classical.choice, Quot.sound]`. Direct `ReferenceTree.lean` elaboration also passed. Transfer remains paused. Composing its extracted pattern atoms/body with typed descriptor evidence and whole derivation transport remain open.
- Added `copyWithMacros_atom_fuel_irrelevant`, proving that a copied atom's result is independent of any positive fuel value. This bridges scanner-profile fuel to `referenceTreeFuel` for extracted atom bodies; a regression compares the actual generated `ys` body reference at fuel 1 and 12. `lake build NLisp.ProofSharing.ReferenceTree`, direct ReferenceTree test elaboration, and focused CTest all passed (2/2, 22.34s). Its axiom audit is `[propext, Classical.choice, Quot.sound]`. A generalized composition theorem connecting the extracted pattern/body, shifted token, and typed descriptor is still open; transfer remains paused.
- Added `patternNames_success_atom_list`: successful production name extraction proves a pattern's exact atom records can be recovered and that their names preserve the same order. The `y`/`ys` regression elaborates, the theorem audit is `[propext]`, ReferenceTree builds and direct test elaboration passes, and focused CTest passes 2/2 (22.64s). This provides the atom-list conversion needed by the shadowing lookup/descriptor chain. A single generalized theorem combining this conversion with the extracted case copy, shifted selected token, and typed descriptor remains open; transfer remains paused.
- Extended whole-case extraction to return successful `patternNames` evidence, then added `copyCasesWithMacros_profile_extract_bound_pattern_atoms` to recover source and copied binder atom lists, their Tree-list shapes, and the actual rename environment from that extraction. Audit: `[propext, Classical.choice, Quot.sound]`. ReferenceTree module build/direct test passed; focused RuleTransport and ReferenceTree CTests passed 3/3 (33.32s with `lean_build`). At that point a concrete proof feeding these recovered atoms into typed descriptor transport remained open; it is closed for the two-case regression in the following entry. Transfer remains paused.
- Composed the whole-scan atom extractor with body token realization and typed descriptor selection in the two-case `Cons` regression. `treeAtomList_injective` recovers exact source/copied binder identities from case rows; `copyWithMacros_atom_fuel_irrelevant` aligns the extracted body call with the reference-tree token theorem; the same recovered binders select descriptor index 3/offset 3 (`ys`, `List Integer`, scope `[1]`). Extended atom extraction to return the `afterPattern = fresh + offsetBase + patternAtoms.length` counter equality. Direct RuleTransport elaboration passed. Focused CTest passed 3/3 (`lean_build`, RuleTransport, ReferenceTree; 43.26s total). This verifies the concrete T1 chain, not a generalized arbitrary-schedule or complete-derivation theorem. No Termux transfer.
- Added `copyPatternWithMacros_atom_case_body_reference_shifted_token_at_fuel`, composing the shifted-token result with atom-copy fuel independence. The scanner's actual positive fuel and extracted body success now directly imply the copied token and unchanged body counter. The two-case T1 regression calls this theorem; its axiom audit is `[propext, Quot.sound, Classical.choice]`. Direct RuleTransport/ReferenceTree elaboration and focused CTest passed 3/3 (`lean_build`, RuleTransport, ReferenceTree; 42.91s). One generalized theorem composing arbitrary checked schedules with typed descriptor recovery, plus full derivation transport, remains open. Transfer is paused.
- Added `copyCasesWithMacros_profile_selected_body_atom_token`: for any nonempty profile-selected case, successful whole-case scanning yields its atom binder lists and body copy; a shadowing-aware selected atom reference is proved to carry the generated token at `fresh + caseOffset + localIndex`. Axiom audit: `[propext, Classical.choice, Quot.sound]`. The two-case regression now calls it for the second case and confirms it produces the same `ys` token 26 as the typed descriptor path. Direct RuleTransport elaboration and focused CTest passed 3/3 (`lean_build`, RuleTransport, ReferenceTree; 34.55s). A single theorem returning both typed descriptor and token result, plus complete derivation transport, remains open; transfer remains paused.
- Added `patternNames_eq_matchPatternBinderNames` and `extractTypedMatchCaseBinderNames_case_row`, then composed them with whole-case extraction in `T1Composition.lean` as `copyCasesWithMacros_profile_extract_case_names_match`. The two-case regression now derives its `caseNamesMatch` premise for typed descriptor selection from the successful copier/profile evidence. Axiom audits: `[propext, Quot.sound]` for row alignment, `[propext, Classical.choice, Quot.sound]` for the composition. T1Composition built; direct RuleTransport elaboration and focused CTest passed 3/3 (`lean_build`, RuleTransport, ReferenceTree; 50.00s). A theorem jointly returning arbitrary-case token and typed descriptor, and full derivation transport, remain open; Termux transfer remains paused.
- Added `copyCasesWithMacros_profile_selected_body_token_typed_descriptor`, which composes whole-case atom/body extraction, profile-derived token transport, case-name alignment, and checked typed descriptor recovery. It identifies the two extraction paths' source/copied atom lists by their shared case rows and returns, for each successful lookup with a materialized descriptor, both the descriptor fields and actual body token. The two-case regression consumes this single theorem for `ys` (offset 3, `List Integer`, scope `[1]`, token 26). Axiom audit: `[propext, Quot.sound, Classical.choice]`. T1Composition built; direct RuleTransport elaboration and focused CTest passed 3/3 (`lean_build`, RuleTransport, ReferenceTree; 37.52s). Complete derivation transport and broader proof-sharing obligations remain open; Termux transfer remains paused.
- Added an accepted `ExpansionCertificate.checkStep` regression calling `checkStep_success_match_selected_token_typed_descriptor` for a two-case `Some`/default fixture. The example links checker acceptance, checked schedule, typed descriptor `x : Integer` at scope `[0]`, selected binder offset 0, and generated body token `#%nlisp41`/125. Direct Lean 4.8.0 elaboration passed, and focused CTest passed 3/3 (`lean_build`, RuleTransport, ReferenceTree; 38.60s). Axiom audit: `[propext, Quot.sound, Classical.choice]`. This is one supported match step, not complete `Expands` derivation transport; general syntax, necessity/minimality, compressed-certificate costs, C/Python integration, and full benchmark coverage remain open. Termux transfer is paused.
- Added a recursive `DerivationRealizationAgreement` condition and proved `instantiateDerivation_agrees`, `checkTemplate_agrees`, and `checkTemplate_transport`. The condition states that both binding codes realize every tree/context payload identically and that the encoded rule environments agree. Thus one accepted template yields an accepted check and `Expands` witness in the second realization. Target Lean build and direct regression elaboration passed. Full `lake build NLisp` passed (80/81 targets built, one cached target reused); focused CTest passed 2/2 (`lean_build`, `lean_proof_sharing_derivation_template`; 1.22s), and the full registered ProofSharing Lean CTest suite passed 20/20 (83.27s, including negative tests). Axiom audits: `[propext]` for certificate equality and `[propext, Quot.sound]` for checker/semantic transport. This condition is not yet derived from `BindingInterface` or typed hygienic binding correspondence and is not a minimality theorem. Termux transfer remains paused.
- Rebuilt `nlisp` and ran the C/Python/Lean integration paths. Targeted `lean_bridge.py` cases for hygienic lambda/let/match correspondence and shared-DAG certificate generation plus independent replay (with `--nlisp NO_SUCH_EXECUTABLE`) passed in 35.55s and 56.21s. The benchmark-metrics unit test passed; CTest `macro_reference_bridge`, `macro_reference_bridge_diagnostics`, and `source_reader` passed 3/3 (95.25s). A broader 36-case `lean_bridge.py` run was interrupted and is not counted as passing. Verified the Dec 8 provenance CSV's NLisp and harness digests match current files. Its single `macros` run: tree vs shared-DAG sizes 233,670 vs 227,919 bytes (2.46% reduction); generation 79.53 vs 67.50s; independent verification 77.86 vs 68.04s. Timing is a one-run observation. Checker-step and interface-bit metrics remain unmeasured, and this benchmark does not replace formal cost proofs.
- The benchmark harness now reports `checker_steps` as accepted-certificate structural visits (tree certificate nodes or shared-DAG entries), with `no_certificate_run` marked not applicable. This count excludes per-record operations and copier internals, which are treated separately in the Lean cost model. Added tree and DAG metric tests; `python3 tests/benchmark_certificates.py` passed 4/4 and benchmark-metrics CTest passed 1/1. Re-ran the `macros` tree-vs-DAG comparison with one repetition; all 8 result rows succeeded and both Lean certificates plus CSV are preserved under `benchmarks/tree-vs-shared-dag-macros-metrics-2026-12-08/`. Tree/DAG: 233,822/228,067 bytes; 27/39 record visits; generation 76.51/66.61s; reexecution verification 76.22/66.14s; independent verification 76.49/66.34s. This is a single run and shows that reduced file size did not reduce the number of checker records for this example. Exact input/tool hashes are in the CSV. Broader repeated benchmark coverage remains open.
- Added a composition-boundary necessity witness in `InterfaceNecessity.lean`: two reflexive child certificates are independently accepted in both requests, but the second source token matches the first target only in the valid composition. The observation erases boundary token identity and therefore cannot distinguish them; the full `Certificate.trans` checker can. `trans_boundary_binding_identity_necessary` audits as `[propext, Quot.sound]`. Module build, direct Necessity elaboration, and focused CTest passed (1/1, 1.65s). This closes one fixed composition-boundary counterexample, not complete interface sufficiency/minimality.
- Extended `checkStep_success_match_selected_token_typed_descriptor` to return the semantic `CExpansion.Expands` step derived from the accepted production `checkStep`. Its concrete two-case `Some`/default regression now retains that exact input/output derivation together with the selected generated token and checked type descriptor. `lake build NLisp.ProofSharing.T1Composition` and direct `ReferenceTree.lean` elaboration passed; axiom audit `[propext, Quot.sound, Classical.choice]`. Cross-binding-code transport and arbitrary derivation composition remain open. Termux transfer remains paused.
- Proved `ParameterizedExpansionChain.exists_shared_checked_template`: a finite two-invocation captured-argument chain yields one abstract `DerivationTemplate` accepted by the production template checker under both `BindingCode` realizations, with matching endpoints. `checkTemplate_sound` yields `Expands` in both concrete rule environments. The regression is a concrete two-step chain; direct elaboration and focused CTest passed 2/2 (`lean_build`, abstract copier transport; 7.83s). Endpoint existence is axiom-free; checker/template theorem audits `[propext, Quot.sound, Classical.choice]`. Generated binders, typed-interface-derived evidence, arbitrary dispatch, and general heterogeneous derivation templates remain open. Termux transfer remains paused.
- Generalized shared-template checker acceptance to `PairedParameterizedExpansionChain.exists_shared_checked_template`, where each concrete rule environment is explicitly equated to realization of the same abstract rule list. Added `FuelAlignedPairedParameterizedExpansionChain` because the shared template stores one fuel value per edge. A concrete two-edge captured-argument regression checks acceptance in both environments. Direct elaboration and focused CTest passed 2/2 (8.83s); axiom audit `[propext, Quot.sound, Classical.choice]`. Generating paired evidence from typed interfaces, generated lexical-binder handling, and arbitrary derivation templates remain open. Transfer remains paused.
- Added the soundness corollary `PairedParameterizedExpansionChain.exists_shared_checked_template_sound`, which returns concrete `Expands` derivations in both paired rule environments via `checkTemplate_sound` and the explicit rule-list equalities. The regression result now includes both expansions. Direct elaboration and focused CTest passed 2/2 (8.55s); axiom audit `[propext, Quot.sound, Classical.choice]`.
- Added `CheckedTypedTemplateFootprint` and `BindingOccursTemplate.covered_by_checked_typed_occurrence`. Complete abstract-template binding extraction plus an explicit coverage map to checked scoped typed uses implies interface admission, valid realization at the actual variable identity, and exact type agreement. A concrete generated-offset-0 descriptor/instantiation regression passed direct elaboration and focused CTest 2/2 (1.19s); theorem audit `[propext, Quot.sound]`. Producing the coverage map from typed expansion derivations, and deriving paired rule compatibility from the interface, remain open. Transfer remains paused.
- Added `resolveCTypedStepOutputOccurrences_covers_checked`: each typed variable in an actual certified `CTypedStep` output is covered by the successful occurrence resolver, and successful typed-interface checking gives admission, concrete identity realization, and exact type agreement. `lake build NLisp.ProofSharing.Instantiation`, direct Abstraction elaboration, and focused CTest passed (2/2: `lean_build` 134.85s, Abstraction 15.04s); the theorem audit is `[propext, Quot.sound]`. `git diff --check` passed. This closes typed-AST occurrence coverage but does not relate it to `DerivationTemplate` paths, so footprint coverage remains an explicit premise. Termux transfer remains paused.
- Added `ResolvedCTypedTemplateFootprint` plus `checkedTypedTemplateFootprintOfResolvedCTypedStep`. The footprint's typed-use rows are derived from a successful full resolver traversal, and a proved invariant ties every resolver row to a variable occurrence in the actual certified typed output; template-role coverage and interface acceptance are explicit constructor premises. Module build, direct TemplateFootprint elaboration, and focused CTest passed (2/2: `lean_build` 1.12s, TemplateFootprint 0.85s); axiom audit `[propext, Quot.sound]`. The missing result remains deriving role-to-occurrence coverage from the copier/template correspondence.
- Added `termAtPath` and `collectTypedVariableOccurrences_erasure_selects_variable`, proving all traversed variable paths select the same de Bruijn variable in the erased term across all typed-expression constructors. A nested option-match regression checks the bound variable at path `[2]`; module build, direct Abstraction elaboration, and CTest passed (2/2: `lean_build` 131.82s, Abstraction 14.79s). Axiom audit `[propext]`. Remaining: provide structural C-tree-to-erased-term path correspondence for the supported reader/copier semantics; the generic `CTypedStep.output_corresponds` relation does not imply it. Termux transfer remains paused.
- Added `abstractTreeAtPath`, path-preservation and selected-subtree/suffix composition theorems, then lifted `collectTypedBinaryApplication_occurrence_paths_align_source` to abstract template trees. This proves path agreement into abstract binding-role storage for the supported typed binary application, given selected source subtrees and the no-variable function position. `AbstractSyntax` and `Instantiation` builds plus CTest passed (2/2: `lean_build` 162.17s, Abstraction 14.77s; 176.98s total); axiom audits `[propext]`. The first root build found a duplicate `abstractTreeList` declaration, fixed by renaming the helper; final complete build passed. General `readTyped` grammar correspondence and name-resolution-to-classification alignment remain open. Termux transfer remains paused.
- Added the axiom-free `abstractAtom_binding_eq_of_realizes` and `checkedTypedUse_matchesAbstractAtom`; combined them with binary operand path alignment in `checkedBinaryOperandOccurrence_hasAbstractRole`. Given a resolved scoped-ID/token match, a successful interface check, selected operand leaf evidence, and code/instantiation realization agreement, the result ties the typed use role to the abstract atom at its template path. Instantiation build, direct Abstraction elaboration, and CTest passed (2/2: `lean_build` 137.79s, Abstraction 14.99s; 152.82s total). Axiom audits: classifier lemma none; checker combinations `[propext, Quot.sound]`. Deriving the explicit leaf and realization-agreement premises from the full reader/copy semantics remains open. Termux transfer remains paused.
- Proved `readTyped_atom_variable_result_selects_entry`: for an actual successful typed atom read, the result variable's de Bruijn index selects the same concrete name-table entry found by the reader. Added a duplicate-name regression showing selection of identity 103 at index 0. The theorem audit is `[propext, Quot.sound, Classical.choice]`; focused CTest passed 2/2 (`lean_build` 47.32s, Abstraction 14.96s; 62.28s). The remaining bridge is from that selected entry identity to the copied atom token and then across all reader forms. Termux transfer remains paused.
- Correction after inspecting the annotated C model: the earlier conditional atom-token corollary was removed because `CBindingWalk.Node.atom` carries a raw per-occurrence token separately from its resolved `selected` identity. Added `CBindingWalk.accepts_atom_selected_entry` and `readTyped_atom_result_matches_accepted_site`; together they show that a checked site's selected identity equals the identity of the entry actually read as a typed variable. A regression deliberately uses atom token 501 and selected/name-entry identity 103. Audits: `[propext]` and `[propext, Quot.sound, Classical.choice]`. The Instantiation build and direct Abstraction and ExpansionLowering elaborations pass. The latest CTest invocation has not produced a current-revision result; an earlier `LastTest.log` entry was confirmed to predate this correction and is not counted. Still needed: structural site-to-occurrence transport through traversal and copier/reader composition. Transfer remains paused.
- Proved `CBindingWalk.walk_atom_nonliteral_site_shape`: a successful nonliteral atom walk yields exactly one site preserving atom spelling, the distinct `selected` identity, the origin-selected environment, and caller environment. Regression uses raw token 501 versus selected 103; axiom audit `[propext, Quot.sound]`. `lake build NLisp.CBindingWalk`, direct `ExpansionLowering.lean`, and direct `Abstraction.lean` elaborations passed. CTest result remains unverified for the current revision. Leaf provenance is closed; structural list/binder/match traversal and typed occurrence-path alignment remain open. Transfer remains paused.
- Composed leaf walking, checking, and typed reading in `readTyped_identity_of_walked_atom_site`: if `walk` emits the specific site, the site is accepted, and the same atom reads as a typed variable, the actual returned variable has `site.selected` as its scope identity. The regression uses atom token 501 versus selected identity 103. Axiom audit `[propext, Quot.sound, Classical.choice]`; Instantiation module build and direct Abstraction elaboration passed. Site-to-occurrence alignment beyond the leaf case remains open; current-revision CTest is unverified. Transfer remains paused.
- Added structural origin relations (`ContainsAtomSelection`, `SiteOriginatesFromNode(s)`) and proved `walkMany_sites_originate_from_nodes`: given provenance for successful child walks whose nodes occur in the input list, concatenated sites preserve a witness to an input atom. Added a singleton nonliteral atom-list regression with distinct raw token and selected identity. Axiom audit `[propext, Quot.sound, Classical.choice]`; CBindingWalk and Instantiation builds plus direct ExpansionLowering/Abstraction elaborations pass. The general child `walk` provenance theorem for all constructors, especially binder and match recursion, remains open; current-revision CTest is unverified. Transfer remains paused.
- Discharged the provenance premise for flat atom lists and ordinary application-shaped roots with `walk_atom_sites_originate_from_node`, `walkMany_atomList_sites_originate`, and `walk_ordinaryAtomList_sites_originate`. Literal atoms correctly contribute no sites; nonliterals preserve spelling and selected identity. The concrete atom-list regression passes. Axiom audits are `[propext, Quot.sound, Classical.choice]`; direct ExpansionLowering elaboration, Instantiation build, and Abstraction elaboration pass. Binder/match special forms remain open; current-revision CTest remains unverified. Transfer remains paused.
- Added lambda-body and `if`/`begin` child-list provenance composition, plus concrete regressions preserving token 501 separately from selected identity 103. Theorem audits are `[propext, Quot.sound]`; CBindingWalk module build and direct ExpansionLowering elaboration passed. This increment has not had CTest or Termux verification; provenance premises remain conditional and let/match/full reader-to-role alignment remain open.
- Added `walk_let_sites_originate_from_bindings_and_body`, composing binding and body sites through the successful let walk while using the actual final binding environment. An empty-binding let regression passes; theorem audit `[propext, Quot.sound]`, CBindingWalk and downstream Instantiation builds, and direct ExpansionLowering/Abstraction elaborations pass. General provenance for nonempty binding values and match-case walks remains open; no CTest or Termux check was run.
- Generalized let binding provenance with `bindingValueNodes` and recursive `walkBindings_sites_originate_from_source`; the let constructor now derives its binding-value premise from child-walk provenance limited to those values. Added a nonempty-binding regression (raw token 501, selected identity 103). Audits are `[propext, Quot.sound, Classical.choice]`; CBindingWalk/Instantiation builds and direct ExpansionLowering/Abstraction elaborations pass. Match-case and reader-to-role alignment remain open. Focused CTest showed `lean_build` start but no completion record, so CTest remains unverified; Termux transfer remains paused.
- Added `matchCaseBodyNodes`, recursive `walkCases_sites_originate_from_source`, and dispatcher-level match provenance composition. A `Some`-case regression retains raw token 501 separately from selected identity 103. Audits are `[propext, Quot.sound, Classical.choice]`; CBindingWalk/Instantiation builds and direct ExpansionLowering/Abstraction elaborations pass. The case-body provenance premise remains explicit; CTest has no completion record and Termux checks remain pending.
- Added unary typed-occurrence source-path alignment plus concrete `readTyped` theorems/regressions for `not` and `to-float`. The variable's typed path suffix maps to the source argument subtree at child `[1]`; `checkedUnaryOperandOccurrence_hasAbstractRole` combines that path with typed-interface admission and realization agreement. Path audit `[propext]`, reader audits `[propext, Quot.sound, Classical.choice]`, checked-role audit `[propext, Quot.sound]`; Instantiation build and direct Abstraction elaboration pass. Binder-aware path lifting, source token/site extraction, CTest and Termux verification remain open.
- Added `checkedMatchOptionOccurrence_hasAbstractRole` for all three match-option components. It composes typed path alignment with selected source trees, explicit atom/token witnesses, interface checking, and realization agreement to identify each checked use's abstract role. Instantiation build and direct Abstraction elaboration pass; axiom audit `[propext, Quot.sound]`. Token/site witness and realization agreement are still premises; Termux transfer remains paused.
- Added `CBindingWalk.eraseChildren_eq_map` and `erase_list_eq_map`, then proved `cBindingWalk_nodeAtPath_erases` and `cBindingWalk_siteOriginates_erased_path`. Walk provenance now yields a concrete atom leaf in the erased C tree; a nested-list Abstraction regression passes while preserving raw token 501 versus selected identity 103. CBindingWalk and Instantiation builds plus direct ExpansionLowering/Abstraction elaborations pass; the new audits are `[propext]`, and CRLF-aware `git diff --check` passes. Matching this C-tree path to `readTyped` occurrence paths and automatically deriving token/site evidence remain open; no Termux transfer was made.
- A direct full `readTypedOutput` match-option parser regression was attempted, but Lean exited with status 137 before producing diagnostics during elaboration. The resource-intensive example was removed and is not counted as a pass. Factor parser-result equations and compose the smaller reader cases before retrying end-to-end path alignment.

### Current audit update (2026-12-10)

- Added a structural theorem from successful `bindingsInTemplateFuel` output to `DerivationRealizationAgreement`: if the two codes realize every extracted template binding identically, every rule/input/output/context tree payload in the derivation template realizes identically. `checkTemplate_transport_of_extractedFootprint` then reuses the existing checker transport theorem and returns both target acceptance and `CExpansion.Expands`. The theorem audit is `[propext, Quot.sound]`; direct Lean 4.8.0 module and test elaborations pass. The realized rule environment equality remains a separate premise, so this is not full interface sufficiency or transport across changed external/generated identities. Files were transferred and the remote module build/direct test returned success, but a separate Termux stdin axiom query reported `unknown constant` for the new declarations; remote theorem-level verification remains unresolved, and the user asked to defer further SSH work.
- Duplicated the complete 1.5 GiB NLisp tree into `/home/nagatoyuki/NLisp`, switched `~/NLisp` to that local copy, and preserved the SD copy at `/mnt/sd-archive/nagatoyuki/NLisp` through `~/NLisp-sd-link`. Recursive non-Git content comparison passed at copy time; subsequent TemplateFootprint implementation work was made only in the home copy, leaving the SD tree as an earlier snapshot. Home free space is about 733 MiB after the local Lake build.
- Extended TemplateFootprint extraction and transport to rule environments. The local module build completed 16/16 targets, direct test elaboration exited 0, and new theorem axiom audits report `[propext, Quot.sound]`. Focused CTest passed 2/2: the full Lean build fixture completed in 497.53 seconds and the target test in 1.20 seconds. SSH/Termux transfer and verification are deferred at the user's request.
- The converse/minimal-footprint direction remains open. An attempted mutually recursive theorem did not elaborate because Lean 4.8.0 rejected the nested `AbstractTree`/`List` termination and dependent constructor equalities; the attempted declarations were removed, so no unverified code remains. Next approach should use an explicit mutual recursor or an auxiliary structural equality relation. SSH/Termux remains deferred.
- Revalidated the retained rule/template footprint revision after removing the failed converse attempt: `lake build NLisp.ProofSharing.TemplateFootprint` succeeded, direct `lake env lean tests/ProofSharing/TemplateFootprint.lean` exited 0 and printed the existing axiom audit, and CRLF-aware `git diff --check` passed for the source and research records. The focused CTest 2/2 result above is from this same retained Lean source revision.
- Completed the converse with the explicit mutual `BindingOccursTree.rec` eliminator, avoiding nested size termination. Exact tree equality forces realization equality at each occurring atom; this lifts through lists and `DerivationTemplate`. `derivationRealizationAgreement_iff_footprintAgreement` now proves exact realization agreement iff all template-occurring identities agree. Added a generic negative regression for differing realizations at a relevant occurrence. `lake build NLisp.ProofSharing.TemplateFootprint` passed (16/16), direct test elaboration exited 0, and focused CTest passed 2/2 (2.11s total). Tree/list necessity theorem audits are `[propext]`; the template necessity theorem is `[propext]`; the iff theorem is `[propext, Quot.sound]`. This is a necessity theorem for exact template realization, not global minimality of the typed interface. Termux remains deferred.
- Proved completeness for the fuel-bounded abstract-tree, tree-list, and derivation-template binding extractors. A successful template extraction now has an exact membership iff with `BindingOccursTemplate`; a companion theorem states `DerivationRealizationAgreement` iff the realized identities agree on the returned list. The new complete/membership/iff theorem audits are `[propext, Quot.sound]`. Module build 16/16, direct test elaboration, focused CTest 2/2 (2.02s), and CRLF-aware `git diff --check` all passed. Fuel exhaustion still returns `none`, and this exact syntactic footprint does not automatically establish typed-use coverage from production reader/copier output.
- Extended exactness to rule-environment footprints: `bindingsInRuleEnvironmentFuel_mem_iff_occurs` proves the successful extracted list contains precisely the roles occurring in the macro-rule trees. Also proved the converse from equality of realized rule environments and `instantiateRuleEnvironment_eq_iff_extractedFootprintAgreement`. Audits: the converse is `[propext]`; the iff is `[propext, Quot.sound]`. Updated module build and direct test passed; focused CTest passed 2/2 (2.47s). SSH remains deferred.
- Added `BindingOccursTree.of_abstractTreeAtPath_atom`, converting successful selection of an abstract atom at any path into a witness that its binding occurs in the enclosing tree. A nested `[1, 0]` regression passed. This consumes the abstract-leaf evidence available from typed-reader path lemmas and carries it into the footprint relation; the generated atom token and full reader/copier path bridge remain explicit, so this does not yet derive `ResolvedCTypedTemplateFootprint.coversResolved`. Axiom audit `[propext]`; module build 16/16, direct test elaboration, focused CTest 2/2 (4.16s total), and CRLF-aware `git diff --check` passed. SSH remains deferred.
- Lifted abstract path occurrence evidence through `BindingOccursTemplate.macroInput_of_abstractTreeAtPath` and `.macroOutput_of_abstractTreeAtPath`. A generic successful-extraction regression confirms selected input atoms occur in `bindingsInTemplateFuel` output. Axiom audits `[propext]`; module build 16/16, direct test elaboration, focused CTest 2/2 (2.32s), and CRLF-aware diff check passed. Reader/copier-to-payload path and token/site derivation remain open; `coversResolved` remains explicit. SSH remains deferred.
- Full local verification: `lake build NLisp` passed 81/81 and proof-sharing CTest passed 20/20. Full CTest completed 52/53 in 1338.64s; only `poly_bridge` failed, with two of five subcases killed by status 137 while compiling `sourceBodyLowered` in generated Part14/Part10. The other three poly cases passed. Host memory was low; investigate reducing the single-body lowering equality check's peak memory. This is a resource failure, not a Lean proof diagnostic. Pre-2026-12-10 benchmark CSVs are not fresh measurements of the current tree. SSH remains deferred.
- Changed generated `sourceBodyLowered` proofs to rewrite by `NLisp.Named.lower_eq` before `rfl`. The factorial poly certificate still passed, but a direct rerun of `polymorphism` reproduced status 137 at Part14 / `sourceBodyLowered1`; this rewrite alone does not solve the peak. Next derive a structural correspondence theorem from checked `ExpansionLowering.checkExpr` or split it over subexpressions. The full CTest result above predates this generator edit.
- Added the decoder/checker/erasure leaf composition `Named.decodeExpr_local_variable_lowering`: a local atom decoded as `.var selected` and accepted as typed `.var index` maps through `Named.lower` to the exact `PolyIR.erase` result. Its audit is `[propext, Quot.sound, Classical.choice]`; `lake build NLisp.NamedDecoder`, direct `tests/NameLowering.lean`, and focused CTest passed (2/2; full build fixture 207.49s and target test 9.16s). Compound constructors and lists remain to be composed before this can replace whole-body `rfl`.
- Added `decodeExprLoweringAgreement` for expressions and lists and the application-constructor composition lemma `decodeExpr_application_lowering`. With the parent `.app` decoder equation and function/argument lowering agreements supplied, it derives the parent typed-erasure agreement; module build and direct NameLowering test pass, audit `[propext, Quot.sound, Classical.choice]`. A direct generic proof of the fuel-recursive application decoder equation by `simp` exceeded simp steps and was removed. Parent decode evidence and all child agreements are still premises; automatic constructor coverage remains open.
- Added the list composition helpers `decodeExprs_cons_success`, `decodeExprs_cons_lowering`, and `decodeExprsLoweringAgreement.cons`. Direct NameLowering elaboration exited 0 and confirmed the audits `[propext, Quot.sound]` for successful list decoding and `[propext, Quot.sound, Classical.choice]` for lowering composition. CRLF-aware diff check passes. This composes supplied element evidence but does not yet derive it automatically from decoder syntax; the generated large-body proof and its OOM remain unresolved. SSH/Termux is postponed pending user authentication.
- Tested `native_decide` as a replacement for the large generated body equality. It cannot synthesize `Decidable` either for the equality containing `Named.lower` or after rewriting to `PolyIR.erase`; focused generic bridge runs fail with that elaboration diagnostic on all three generic examples. Restored the previous `rw [NLisp.Named.lower_eq]; rfl` generator. No final verification is claimed for this failed experiment; the structural proof split remains necessary. SSH remains postponed.
- Added `decodeExprs_cons_inv`, which turns a successful nonempty list decode into successful head and tail decoder equations via `Option.bind_eq_some`, without unfolding recursive children. `lake build NLisp.NamedDecoder` and direct NameLowering elaboration pass; the two-literal inversion regression passes; audit `[propext, Quot.sound]`; CRLF-aware diff check passes. This is decoder evidence only; connecting actual parent application branches and recursively proving checker/erasure agreement remains open. SSH stays postponed.
- Tried one fresh factorial poly-certificate recheck after restoring the generator, but its command session became unobservable: no subprocesses were present and no output arrived. Stopped that stalled session with exit 130, so this attempt is not a test result. Re-run later with an observable session; current verification remains the Lean module build and direct NameLowering test.
- Added `decodeExprsLoweringAgreement.cons_inv`, extracting head and tail agreements from an agreed nonempty list. It uses `decodeExprs_length` and the inverse decoder-list theorem, then splits the lower/erase list equality. The two-literal agreement regression elaborates; module build and direct test pass; audit `[propext, Quot.sound, Classical.choice]`; CRLF-aware diff check passes. This provides recursive child agreements but still does not extract child decoder calls from the parent expression decoder or derive typed child checks.
- Focused CTest for the new NameLowering regression passed 2/2: `lean_build` 211.82s and `lean_NameLowering` 9.20s (221.07s total). `poly_bridge` was not included and its large-case resource issue remains open.
- Added `ExpansionLowering.checkExprs_cons_inv` and composed it with `decodeExprsLoweringAgreement.cons_inv` as `cons_inv_checked`, splitting decoder success/lowering equality and checker success into matching child premises. The two-literal regression and direct ExpansionLowering/NameLowering elaborations pass; both module builds pass. Axiom audits include inherited `[propext, Quot.sound, Classical.choice]`; diff check passes. Parent expression decode still must expose its child decoder results to make this drive the full recursive source-body proof.
- Verified the combined list-level checker/decoder changes against the umbrella build: `lake build NLisp` exited 0 and reported `Build completed successfully` (last progress line `[80/81] Built NLisp`). Direct ExpansionLowering and NameLowering elaborations passed. This is not a current full CTest or poly_bridge run; the large body OOM is still outstanding.
- Investigated extracting the parent application decoder equation without changing the implementation. `unfold decodeExpr` and `simp only [decodeExpr]` both hit Lean 4.8's simp-step limit, including when the local simp `maxSteps` configuration was raised. Lean's displayed generated equation `decodeExpr.eq_3` is specialized to a fixed four-element list and cannot be referenced in a proof term (`unknown identifier` after equation generation reports its own simp failure); it does not provide the generic list application equation needed here. No source theorem or generator was changed. Next viable route is to refactor the mutually recursive decoder around an explicit dispatch helper or prove a bounded case split over the reserved list-head forms. SSH remains postponed.
- Resolved the parent-application decoder equation blocker by replacing the nested list-head condition chain with `ExprListHead` classification and a nonrecursive callback-based `decodeExprListStep`. The original macro forms and recursive child behavior are preserved. Added `decodeExpr_list_application` for the production decoder and `decodeExpr_list_application_inv`, which extracts successful function and argument decodes from a successful parent application. The theorem audit is `[propext, Quot.sound]`. `lake build NLisp.NamedDecoder` passed and direct `tests/NameLowering.lean` elaboration passed with a generic application regression. The generic app branch is now structurally exposed; recursive lowering/checker child agreement for the entire production syntax is not yet proved. No SSH/Termux transfer.
- Revalidated the application-branch decoder refactor end to end: `lake build NLisp` completed successfully (80/81 targets rebuilt with the umbrella target passed), direct `tests/NameLowering.lean` elaboration passed, and both `decodeExpr_list_application` and its inverse audit as `[propext, Quot.sound]`. CRLF-aware `git diff --check` passes for the changed decoder, test, and research notes. Full `poly_bridge`/CTest and generic checker/lowering recursion remain open.
- Refactored the production typed source checker to use the same public `ExprListHead` classifier as the named decoder and a nonrecursive callback-based `checkExprListStep`. Added `checkExpr_list_application` and `_inv`, so checker acceptance of a generic application splits into the function check with `allowInference=true` and the argument-list check. Composed those with decoder inversion and the lower/erase application equation in `Named.decodeExpr_application_lowering_inv`; both child lowering agreements and checker premises are recovered. Axiom audit: checker theorems `[propext, Quot.sound, Classical.choice]`; combined theorem `[propext, Quot.sound, Classical.choice]`. Direct `ExpansionLowering.lean` and `NameLowering.lean` elaborations passed; `lake build NLisp` completed successfully (80/81 target progress, umbrella built). CRLF-aware diff check passed. This closes the aligned application node when its decoded named result is already known to be `.app`; extracting that shape from an arbitrary `decodeExprLoweringAgreement`, all other syntax constructors, current full CTest/poly_bridge, and Termux verification remain open. SSH remains deferred.
- Added `lower_app_shape`, which recovers the named application constructor and both child lowering equalities from a single lower/erase application equality by rewriting only the outer constructor. `decodeExprLoweringAgreement_application_inv` now starts from the general existential agreement and combines that shape result with decoder and checker inversion, so callers no longer supply the named `.app` decoder result separately. The generic regression in `tests/NameLowering.lean` passes and the theorem audit is `[propext, Quot.sound, Classical.choice]`; direct test elaboration and CRLF-aware diff check passed. Still open: the same recursive composition for the remaining syntax constructors, full current CTest/poly_bridge, and Termux verification. SSH remains deferred.
- Added `.some`-branch decoder and checker inversion theorems. A successful decoder result exposes the recursive value decode; a successful typed check exposes both `readType` agreement and the child check. Then added `lower_some_shape` and `decodeExprLoweringAgreement_some_inv`, deriving the child agreement and check from a general parent agreement without assuming a Named `.some` result shape. Regressions use `(Some Integer 4)`; direct `NameLowering.lean` elaboration passes. Axiom audits: decoder `[propext, Quot.sound]`, checker `[propext, Quot.sound, Classical.choice]`, composed agreement `[propext, Quot.sound, Classical.choice]`. Focused module builds passed sequentially; simultaneous Lake builds briefly raced while creating build outputs, so final verification was rerun sequentially. Other syntax constructors remain open. SSH/Termux remains deferred.
- Added matching inversion and composition theorems for `.cons`: decoder success exposes head/tail results, checker success exposes type-read equality and both child checks, and `lower_cons_shape` splits the erasure equality. `decodeExprLoweringAgreement_cons_inv` now derives both child agreements and checks from only the parent agreement and acceptance. The `(Cons Integer 1 (Nil Integer))` regression and direct NameLowering elaboration pass. Audits: decoder `[propext, Quot.sound]`; checker and composed theorem `[propext, Quot.sound, Classical.choice]`. Sequential `ExpansionLowering` and `NamedDecoder` builds pass. Other syntax constructors, full CTest/poly_bridge, and Termux verification remain open; SSH/Termux is deferred.
- Added the same parent-to-children composition for `.ite`: all three decoder results, checker results, and lower/erase child equalities are recovered from general parent lowering agreement and checker acceptance. The `(if true 1 2)` regression elaborates; theorem audit `[propext, Quot.sound, Classical.choice]`. Sequential `ExpansionLowering` and `NamedDecoder` builds, direct `NameLowering.lean` elaboration, and diff check pass. Remaining constructors and full integration/Termux verification remain open; SSH stays deferred.
- Added `begin` decomposition: the decoder gives the first expression plus rest-list result, the checker yields corresponding child/list evidence, and `lower_begin_shape` aligns both lowering results. `decodeExprLoweringAgreement_begin_inv` derives both agreements and checks from the general parent premises. `(begin 1 2 3)` regression passes; audit `[propext, Quot.sound, Classical.choice]`. Focused module builds and direct NameLowering elaboration pass. Other constructors and full integration/Termux verification remain open; SSH stays deferred.
- Added the nullary-child `Nil` constructor proof: decoder success is fixed by its head tag, the lowering equality forces the named `nil` shape, and checker acceptance yields the type annotation read. `decodeExprLoweringAgreement_nil_inv` composes these facts from the general agreement. `(Nil Integer)` regression and direct test elaboration pass; composed audit `[propext, Quot.sound, Classical.choice]`. Focused module builds pass. Remaining syntax constructors and full integration/Termux verification remain open; SSH stays deferred.
- Added the corresponding `None` proof: decoder shape is fixed, lowering forces the named `none` constructor, and checker acceptance yields the type read. The general parent agreement theorem and `(None Integer)` regression pass direct elaboration; audit `[propext, Quot.sound, Classical.choice]`. Focused module builds pass. Remaining constructors and full integration/Termux verification remain open; SSH stays deferred.
- Added lambda decoder/checker inversion and `decodeExprLoweringAgreement_lambda_inv`. Successful typed parameter parsing is proved to return the same binder identity list as the named decoder, so the theorem derives child lowering agreement and checker acceptance under `parameters.map Prod.fst ++ locals`. Added a generic parent-to-body regression and axiom audits. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` pass; decoder/identity agreement uses `[propext, Quot.sound]`, checker and composed theorem use `[propext, Quot.sound, Classical.choice]`. SSH/Termux remains deferred; other constructors, full integration tests, and remaining research claims are open.
- Added typed let identity/value alignment (`letParts_of_readBindings`), decoder inversion, checker inversion, lower/erase shape inversion, and `decodeExprLoweringAgreement_letMany_inv`. The result derives initializer-list agreement/checking in the outer context and body agreement/checking under the parsed binder IDs. Added a generic regression and `#print axioms` audits. Sequential `lake build NLisp.ExpansionLowering`, `lake build NLisp.NamedDecoder`, and direct `lake env lean tests/NameLowering.lean` pass. The decoder/alignment lemmas audit to `[propext, Quot.sound]`; checker, lower-shape, and composed theorems audit to `[propext, Quot.sound, Classical.choice]`. Other constructors, full integration tests, and remaining research claims are open; SSH/Termux remains deferred.
- Added `lower_matchList_shape` and `lower_matchOption_shape`, which recover target, empty-case, and bound full-case lowerings from erased IR equality. The full match decoder/checker child decomposition is still open. `lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` pass; both shape audits are `[propext, Classical.choice, Quot.sound]`. SSH/Termux remains deferred.
- Completed `matchList` end-to-end parent decomposition. Decoder inversion exposes target/empty/full decodes and the two parsed binder IDs; checker inversion exposes the same case parse and child checks; composition aligns those IDs with the named expression and lowering contexts. Added a generic regression and axiom audits. `lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` pass. Decoder audit `[propext, Quot.sound]`; checker and composed theorem audit `[propext, Quot.sound, Classical.choice]`. `matchOption` currently has lower-shape and checker inversion only; its decoder inversion/composition remain open. SSH/Termux remains deferred.
- Extended the generic regression and axiom audit for `checkExpr_list_matchOption_inv`. It exposes the option case parse, value binder ID, target/None checks in the outer context, and Some-body check under the parsed ID. `lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` pass. The decoder inversion attempt exposed an important priority interaction: the production decoder tries `Nil`/`Cons` cases before `None`/`Some`; a valid option theorem must rule out the earlier successful list parse, rather than simplifying only the option parser. Decoder inversion and composed `matchOption` parent theorem remain open. SSH/Termux remains deferred.
- Added `ExpansionLowering.caseParts_success_inv`, recovering the exact case-node shape and head-tag equality from a successful case parse. Added a generic regression and axiom audit. `lake build NLisp.ExpansionLowering` passes; next use is to prove incompatible `Nil/Cons` and `None/Some` case parses cannot both succeed, enabling the outstanding option decoder inversion. SSH/Termux remains deferred.
- Strengthened the parser inversion with `caseParts_tag_unique`: one node cannot successfully parse under two different case tags. Added a generic regression and axiom audit; `lake build NLisp.ExpansionLowering` passes. This gives tag exclusivity for matching the same case node, but lifting it through the two-case ordering/fallback in `casesParts` is still needed before proving list/option parser disjointness.
- Completed option-match child decomposition. Added `casesParts_success_inv` for standard and swapped case order, proved `casesParts_list_option_disjoint` using tag uniqueness, added `decodeExpr_list_matchOption_inv`, and composed it with checker inversion and `lower_matchOption_shape` as `decodeExprLoweringAgreement_matchOption_inv`. The theorem aligns the Some binder ID across decoder, checker, and named lowering contexts. Generic regression and axiom audits are added; focused module builds pass. Full direct regression elaboration is the current verification step. SSH/Termux remains deferred.
- Proved completeness for `checkInterfaceTreeBindingCoverage` and packaged soundness/completeness as `checkInterfaceTreeBindingCoverage_eq_true_iff`. This establishes that the executable reference-coverage check accepts exactly the trees whose external slots and generated offsets are declared by the interface; builtin and rigid references remain unconstrained by this coverage layer. Added a generic iff regression and axiom audits. `lake build NLisp.ProofSharing.Instantiation` and direct elaboration of `tests/ProofSharing/Abstraction.lean` pass. Full interface completeness for types, lexical visibility, and cross-environment realization compatibility remains open; SSH/Termux is deferred.
- Added `checkInterfaceForAbstractTree_eq_true_iff`, giving the exact acceptance condition for the combined structural and reference-coverage checker. A generic iff regression and axiom audit pass after rebuilding `NLisp.ProofSharing.Instantiation`; direct Abstraction regression elaboration also passes. This still does not establish interface typing, lexical visibility, or cross-environment derivation transport.
- Made typed input boundaries exact: `checkHoleContractsAgainstInputs_eq_true_iff` characterizes acceptance by contiguous ordered slots and equality of declared hole types with `inputTypes`; `BindingInterface.checkMacroContract_eq_true_iff` then characterizes acceptance by schema validity plus exact input/output type agreement with the typed macro contract. Generic regression examples and axiom audits pass. Rebuilt `NLisp.ProofSharing.Instantiation`; direct `tests/ProofSharing/Abstraction.lean` elaboration passes. This validates contract boundary consistency, not typing of concrete captured arguments or full derivation transport. SSH/Termux remains deferred.
- Revalidated the interface-coverage and typed-contract additions through registered CTest selection `ctest --test-dir build -R '^lean_NameLowering$' --output-on-failure`: dependency test `lean_build` passed in 440.44 s and `lean_NameLowering` passed in 16.34 s (2/2, 456.87 s total). This was a local full Lean build plus focused NameLowering CTest, not the full CTest suite or Termux verification.
- Added `ProofSharing.CheckedInterface`: a combined executable checker requiring structural well-formedness, exact typed macro-contract agreement, admission of each supplied scope-indexed `TypedBindingUse` (including visibility), and coverage of external/generated references in the abstract tree. Proved `checkTypedBindingUses_eq_true_iff` and `checkInterfaceForTypedTree_eq_true_iff`; added generic iff audits plus accepted/hidden-use regressions. `.tools/lean-4.8.0/bin/lake build NLisp.ProofSharing.CheckedInterface NLisp` and direct `lake env lean tests/ProofSharing/Abstraction.lean` pass. The use list is explicit input: proving production extraction returns every use, and transporting a full derivation under compatible environments, remain open. No Termux transfer.
- Strengthened the combined boundary with `checkInterfaceForResolvedTypedTree`, which consumes `TypedScopedBindingUse` records and checks each occurrence's interface admission, lexical scope, concrete `ScopedSyntax.bindingId` realization through `BindingInstantiation`, and type, alongside contract/schema and tree-reference coverage. Added `checkTypedScopedBindingUses_eq_true_iff` and the combined checker iff theorem, plus accepted token-4 and rejected token-101 regressions. Rebuilt `NLisp.ProofSharing.CheckedInterface` and `NLisp`; direct Abstraction elaboration and axiom audits pass. This still trusts the supplied occurrence list and lacks complete derivation-template occurrence extraction/cross-environment transport.
- Connected `ResolvedCTypedTemplateFootprint` to `checkInterfaceForResolvedTypedTree` with `ResolvedCTypedTemplateFootprint.accepts_interface_boundary`. A production CTypedStep resolver footprint now supplies the scoped typed-use check directly; structural schema validity, macro contract acceptance, and selected abstract-tree reference coverage remain explicit inputs. `lake build NLisp.ProofSharing.TemplateFootprint` and direct `tests/ProofSharing/TemplateFootprint.lean` elaboration with the new axiom audit pass. The outstanding gap is deriving the coverage premise that links every abstract template binding to the resolved typed output occurrences; the current structure still records that condition explicitly.
- Replaced the footprint's trusted coverage proposition field with executable `checkTemplateBindingCoverage`; proved `checkTemplateBindingCoverage_eq_true_iff` and updated the resolved-CTypedStep constructor and coverage theorem to consume its accepted certificate. The one-role generated-reference regression passes. `lake build NLisp.ProofSharing.TemplateFootprint`, direct TemplateFootprint test elaboration/axiom audits, and CRLF-aware `git diff --check` pass. This makes the coverage condition machine-checkable once supplied, but `coversResolved` remains a premise: deriving that semantic bridge from production typed output is still open. Termux remains deferred because authentication is pending.
- Added `ProofSharing.InterfaceSize` with a prefix-coded bit measure for every current `BindingInterface` field: rule identifiers/names/arities/trees, hole slots/types, external and rigid metadata, visibility/scope paths, generated offsets/profile, input types, and output type. Natural numbers and strings reuse the repository's `naturalBits`/UTF-8 accounting, while rule trees reuse `treeBits`; added a positivity theorem and nested-type regression. `.tools/lean-4.8.0/bin/lake build NLisp.ProofSharing.InterfaceSize NLisp`, direct test elaboration, and CTest selection `lean_proof_sharing_interface_size` (2/2 including `lean_build`) pass. The positivity audit reports `[propext, Quot.sound, Classical.choice]` through the existing tree-size encoding. This is interface payload accounting only: complete shared-certificate encoded size, direct-checker operation instrumentation, and a polynomial bound remain open. SSH/Termux remains deferred.
- Added `ProofSharing.TypedReaderPaths` with conditional inversions for the unary `not` and `to-float` reader branches. Given the matching operator head, success at the typed output reconstructs the argument reader result with its exact type and expression; a concrete `not true` regression and theorem-application regression pass. `lake build NLisp` passed, direct test elaboration passed, and CTest selection `lean_proof_sharing_typed_reader_paths` passed 2/2 including `lean_build`. Both audits report `[propext, Quot.sound, Classical.choice]` via existing typed-reader equality machinery. Inferring the head tag from success without the explicit premise and aligning these reader paths with production C output and template roles remain open. SSH/Termux remains deferred.
- Strengthened those unary inversions: `readTyped_not_success_inv` and `readTyped_toFloat_success_inv` now derive the operator head spelling and exact typed argument result from the successful typed output alone, using the result type to rule out the competing unary dispatch. Generic regressions exercise both inversion theorems, while the `not true` fixture also checks a concrete decode. The root `lake build NLisp`, direct test elaboration, and CTest selection `lean_proof_sharing_typed_reader_paths` pass (2/2 including `lean_build`). All four audited variants report `[propext, Quot.sound, Classical.choice]`. This closes head-tag inversion only for these unary readers; mapping their typed paths to production C output paths and abstract template roles remains open. SSH/Termux remains deferred.
- Composed each unary reader inversion with `collectTypedUnaryApplication_occurrence_paths_align_source`: successful `not`/`to-float` reads now yield the exact typed argument reader result and show that every typed operand occurrence lies below child path `[1]` in the source C call, with suffix selection preserved. Added generic path-alignment regressions and audits for both wrappers. `lake build NLisp`, direct `TypedReaderPaths.lean` elaboration, and focused CTest pass (2/2 including `lean_build`); the wrapper audits retain `[propext, Quot.sound, Classical.choice]`. This establishes one reader-constructor path bridge, not full recursive alignment for variables inside the argument or a production CTypedStep/template-role coverage theorem. SSH remains deferred.
- Added `GeneratedFamilyCodeCost`, a costed checker for the terminating generated-binder family. Its result is proved equal to the existing checker; the model charges encoded rule-table comparison and sums `checkStepWithMatchCost` bounds for every representative row, including a Boolean row-combiner charge. The aggregate cost is bounded by that full-scan budget. Lean 4.8.0 `lake build NLisp` succeeded, direct test elaboration and axiom audit passed, and focused CTest passed 3/3 (`lean_build` plus the generated-family code and cost tests). The inherited axiom set is `[propext, Quot.sound, Classical.choice]`. Internal `copyWithMacros` work remains excluded as in the underlying step-cost model; full checker bit-complexity and generic shared-certificate bounds remain open. Termux transfer remains deferred at the user's request.
- Added a negative `TemplateFootprint` regression showing why the semantic `coversResolved` premise cannot be discharged from the existing output-only collector in general: the executable template footprint includes bindings in macro rule/input/output, while a legitimate literal output has no typed variable occurrences, so the required coverage checker rejects an empty output-use list. The fixture verifies the binding occurs specifically in the macro input and that full footprint extraction returns the rule, input, and output roles. Direct elaboration and focused CTest passed; the focused selection including `lean_NameLowering` and `lean_proof_sharing_template_footprint` passed 3/3 with `lean_build`. This is a confirmed interface gap, not a completed extractor: coverage needs typed input and per-step derivation evidence as well as output occurrences.
- Completed the pending direct `tests/NameLowering.lean` elaboration for `matchOption` decomposition. `lake build NLisp.NameLowering` and direct elaboration passed; theorem audits for decoder, checker, and composed inversion report `[propext, Quot.sound, Classical.choice]`. The source-body proof remains incomplete for type application and any additional integration theorem not covered by these constructor inversions. Termux remains deferred.
- Added `collectTypedSubstitutionInputOccurrences`, which enumerates every variable occurrence in typed contract substitution images and prefixes paths with formal argument indices. Proved each selected contract-argument variable is included, then exposed the collector on `CTypedStep` with a completeness theorem. Added identity-substitution path and completeness regressions to `tests/ProofSharing/Abstraction.lean`; generic and CTypedStep completeness audits report `[propext, Classical.choice, Quot.sound]`. `lake build NLisp.ProofSharing.Instantiation`, direct Abstraction elaboration, and focused CTest passed; selection `lean_proof_sharing_abstraction` passed 2/2 including `lean_build`. This covers typed substitutions but does not map them to concrete C input paths, macro holes, or abstract template roles; `CTypedStep` lacks a general input-correspondence field. The end-to-end input/template bridge remains open.
- T1 nested path now reaches the accepted checker and typed descriptor. Added `copyCasesWithMacros_profile_selected_path_typed_descriptor` and `checkStep_success_match_selected_path_typed_descriptor`, retaining the existing root-atom theorem for compatibility. The new checker theorem returns rule membership, `Expands`, checked case output, typed descriptor metadata, and the copied selected token at any supplied body path, under `PatternReferenceTreeSafe`. Added a concrete two-level nested-list `match` regression at path `[0,0]` through an accepted `checkStep`. `lake build NLisp` passed (85/86 targets replayed/built), and `ctest --test-dir build -R '^lean_proof_sharing_reference_tree$' --output-on-failure` passed 2/2, including `lean_build`. Direct test axiom audit reports `[propext, Quot.sound, Classical.choice]` for both new T1 composition theorems; the body-path scanner theorem reports the same set. This closes the selected generated-match-reference checker case under the explicit path-safety premise, not general full-derivation T1 transport. Typed input-role correspondence, arbitrary derivation composition, C/Python integration, full cost and benchmark obligations remain open. SSH/Termux remains deferred.
- Began closing the typed-input/C-hole boundary in `RuleTransport.lean`: `CTypedStep.matched_input_arguments_preserve_typed_reads` inverts `CTypedStep.matched` under the explicit standard rule/input shapes (with the two middle rule fields independent), obtains the exact production `holeEntries` relation, then transfers per-argument `TypedArgumentReads` to `TypedCaptureReads` using payload-order preservation. Added a concrete one-argument boolean `CTypedStep` fixture; CTest `lean_proof_sharing_rule_transport` passed 2/2 including `lean_build` after the rule-shape generalization. Axiom audit: `[propext, Quot.sound, Classical.choice]`. This is a verified typed-read-to-matched-hole bridge for supplied invocation reads; it does not yet derive those reads from the full scoped input expression, connect occurrence paths to abstract template input roles, or populate a field automatically on `CTypedStep`.
- Added `readTyped_add_success_inv` to invert successful `+` decoding into the exact typed reads of its left and right operands (conditional on the reader's `+` dispatch head), then composed that result with `collectTypedAddition_occurrence_paths_align_source` as `readTyped_add_occurrence_paths_align_source`. Every typed variable occurrence in either successfully decoded operand is now located below the corresponding concrete C argument child with its suffix preserved. Added generic regression applications and axiom audits in `tests/ProofSharing/TypedReaderPaths.lean`; `lake build NLisp.ProofSharing.TypedReaderPaths` and direct test elaboration pass. Axiom set remains `[propext, Quot.sound, Classical.choice]`. Other binary reader heads, recursive closure across arbitrary nested reader syntax, and mapping occurrences to template roles/CTypedStep slots remain open; SSH/Termux remains deferred.
- Generalized the addition path decomposition to an arbitrary typed constructor prefix and composed it through the unary `to-float` reader. `readTyped_toFloat_add_occurrence_paths_align_source` now carries a successful nested `(to-float (+ left right))` read through two source-tree levels: typed occurrence paths `[1,0,1]` and `[1,1]` correspond to C argument paths `[1,1]` and `[1,2]`, with the same nested suffix selecting the same subtree. Added a generic theorem-application regression and axiom audit. `lake build NLisp.ProofSharing.TypedReaderPaths` and direct test elaboration pass; path helper audit `[propext]`, composed reader/path theorem `[propext, Quot.sound, Classical.choice]`. This demonstrates one two-level composition, not arbitrary recursive reader coverage or template-role/CTypedStep integration. SSH/Termux remains deferred.
- Connected a successful `+` read's left variable operand to `CNameResolution`: `readTyped_add_left_variable_selects_nameEntry` returns its concrete source path `[1]`, ordered environment index, and selected binding identity, using the existing atom-reader identity theorem. This is specialized to a name environment interpreted entirely as integer-typed, the integer addition reader, and an explicitly selected entry with the atom's lexical non-literal conditions. Added a generic regression application and axiom audit; focused module build and test-file elaboration pass. Axiom set `[propext, Quot.sound, Classical.choice]`. Right-operand symmetry, non-integer/type-tag generalization, recursive identity resolution under nested reader forms, and CTypedStep/template-role integration remain open. SSH/Termux remains deferred.
- Added the symmetric right-operand theorem `readTyped_add_right_variable_selects_nameEntry`: a successful addition read now ties a direct variable on either side to the matching C argument path (`[1]` or `[2]`), ordered entry index, and selected identity. Added its generic regression application and axiom audit. Both left and right variants remain specialized to integer-typed name environments and require selected-entry plus lexical premises. Focused Lean module build and direct test elaboration pass; both theorem audits report `[propext, Quot.sound, Classical.choice]`. General type interpretation and CTypedStep/template-role integration remain open. SSH/Termux is deferred.
- Composed both direct-variable name-resolution theorems through `(to-float (+ left right))`. `readTyped_toFloat_add_left_variable_selects_nameEntry` maps the selected variable to full-input path `[1,1]`; the right-side theorem maps it to `[1,2]`. Both retain the ordered entry index and concrete binding identity from the nested reader success and atom-level C name lookup. Generic regressions exercise both compositions, and axiom audits report `[propext, Quot.sound, Classical.choice]`. Focused module build and direct test elaboration pass. These nested results still use integer-interpreted C environments, require selected-entry and lexical premises, and are not connected to CTypedStep's contract slots or a general cross-environment interface. SSH/Termux remains deferred.
- Added `CTypedStep.matched_single_input_read_preserves_typed_reads`, which constructs the positional `TypedArgumentReads` evidence from an actual successful `readTyped` equation and an explicit equality between that reader expression and the step's typed substitution image, then invokes the production matcher-to-capture theorem. Regressed it on the concrete one-argument boolean CTypedStep; direct `RuleTransport.lean` elaboration and module build pass. Axiom set `[propext, Quot.sound, Classical.choice]`. Multi-argument automatic read collection and deriving substitution equality from complete input/template correspondence remain open; SSH/Termux remains deferred.
- Added recursive `readTypedArguments` plus `TypedArgumentReads.of_readTypedArguments`, and `CTypedStep.matched_input_reader_results_preserve_typed_reads`. This handles arbitrary positional arity when the full reader result list equals the step's typed substitution slots, then reuses matcher payload-order preservation to produce capture reads. A two-boolean read-list regression and generic wrapper example pass direct elaboration; axiom set `[propext, Quot.sound, Classical.choice]`. The equality with substitution slots remains a premise, so deriving it from template input-role correspondence and automatically attaching evidence to `CTypedStep` remain open; SSH/Termux remains deferred.
- Added `BindingInterface.matchedCaptures_preserve_reader_results`. It takes a successful executable read of all invocation arguments, derives `TypedArgumentReads`, checks their type list against the macro contract, and transports them through a capture table with matching payload order. The existing Boolean interface fixture exercises this result without manually constructing inductive reader evidence. `lake build NLisp.ProofSharing.RuleTransport` and direct `tests/ProofSharing/RuleTransport.lean` elaboration pass; audit `[propext, Quot.sound, Classical.choice]`. Term equality with a typed step's substitution still requires the explicit agreement premise in the CTypedStep-specific result; connecting this to template input roles is open. SSH/Termux remains deferred.
- Re-ran focused CTest after the reader-to-interface composition: `ctest --test-dir build -R '^lean_proof_sharing_rule_transport$' --output-on-failure` passed 2/2 (`lean_build` 55.20s, `lean_proof_sharing_rule_transport` 23.73s; 78.97s total). SSH/Termux remains deferred.
- Added a negative `CTypedStep` fixture showing the exact missing input invariant: it retains the same input, successful matcher result, copied result, holes, and an accepted Boolean interface contract while using `.bool false` as the typed substitution for a source argument read as `.bool true`. Lean proves that this capture cannot satisfy `TypedCaptureReads`; the reader evidence axiom audit is `[propext, Quot.sound, Classical.choice]`. Thus the interface's types and C match/copy fields alone do not imply term-level substitution agreement. Direct `tests/ProofSharing/RuleTransport.lean` elaboration passes. The positive CTypedStep transport still correctly requires the missing agreement premise; SSH/Termux remains deferred.
- Re-ran focused CTest after adding the negative fixture: 2/2 passed (`lean_build` 0.29s, `lean_proof_sharing_rule_transport` 24.44s; 24.73s total). SSH/Termux remains deferred.
- Full current CTest run completed: 56/57 tests passed in 1408.47s. `lean_bridge`, macro termination/reference bridge diagnostics, source reader, all ProofSharing Lean tests (including the negative suite), and runtime tests passed. `poly_bridge` alone failed two of its five examples with resource result status 137 while compiling generated `VerifiedPolyProgram.sourceBodyLowered1` (polymorphism) and `sourceBodyLowered0` (math_macros); the other three subcases passed. This reproduces the large source-body lowering proof memory issue. A trial changing that generated proof to `native_decide` failed because Lean cannot synthesize `Decidable` for the Named-to-PolyIR expression equality, and was reverted. The full CTest failure remains open; the required fix is a compositional decoder/checker-to-lowering theorem rather than a larger one-shot reduction. SSH/Termux remains deferred.
- Added forward composition lemmas `decodeExprLoweringAgreement.application`, `.some`, `.ifThenElse`, and `.cons`. Each constructs a parent agreement from child agreements and the production decoder equation, pairing `Named.lower_eq` with `PolyIR.erase`; this complements existing parent-to-child inversions. Generic theorem-application regressions and axiom audits are in `tests/NameLowering.lean`. `lake build NLisp.NamedDecoder`, direct `tests/NameLowering.lean`, and focused CTest `ctest --test-dir build -R '^lean_NameLowering$' --output-on-failure` pass (2/2; `lean_build` 210.51s, `lean_NameLowering` 16.70s). Axiom sets are `[propext, Quot.sound, Classical.choice]`. These constructor combinators do not yet extract child agreements from source checker evidence or construct the sourceBody lowering proof; the `poly_bridge` OOM remains open. SSH/Termux remains deferred.
- Added `decodeExprLoweringAgreement.localVariable`, packaging the existing checked local-variable lowering result into the agreement relation required by recursive composition. A concrete checked-variable regression and `#print axioms` audit were added to `tests/NameLowering.lean`. `lake build NLisp.NamedDecoder` passed (15 targets, 25.78s), and direct `.tools/lean-4.8.0/bin/lake env lean tests/NameLowering.lean` passed (17.22s); the theorem audit is `[propext, Quot.sound, Classical.choice]`. This gives the recursive proof a checker-backed leaf case, but the other leaves, full recursive synthesis, and generated `sourceBodyLowered` integration are still open. A renewed `poly_bridge` attempt did not yield a result: the verifier/Lean processes disappeared before producing a certificate, while host swap was nearly full (2.9/3.0 GiB); this is evidence of resource pressure, not a confirmed OOM event. SSH/Termux remains deferred.
- Narrowed the generated `sourceBodyLowered` simplifier to only `Named.lower_eq`, `Named.lowerMany_eq`, `Named.position`, `PolyIR.erase`, and `PolyIR.eraseList`, avoiding unrelated global simp lemmas. A representative nested application/addition lowering equality compiles with this exact simp set (direct Lean exit 0); `tools/verify_lean.py` passes `py_compile`, and CRLF-aware diff check passes. A subsequent end-to-end run on a tiny poly program again lost its verifier/Lean processes without output/certificate and was stopped; this is not evidence that generated theorem compiles. Large `poly_bridge` cases and compositional theorem integration remain unverified. SSH/Termux remains deferred.
- Added forward agreement constructors for `begin`, `Nil`, and `None`. `begin` combines the first-child and rest-list agreements through the decoder equation and `lower_eq`; `Nil` and `None` prove agreement directly because the annotation is erased. Regression examples for all three forms and axiom audits were added. `lake build NLisp.NamedDecoder` passed (15 targets, 24.25s) and direct `lake env lean tests/NameLowering.lean` passed (17.35s). Each theorem audit reports `[propext, Quot.sound, Classical.choice]`. Seven source constructors now have forward child-to-parent agreement constructors, but they still do not synthesize child agreements from the whole-body checker result or integrate with generated `sourceBodyLowered`. Full `poly_bridge` remains unverified; SSH/Termux is deferred.
- Added `decodeExprLoweringAgreement.lambda`, composing a body agreement under `parameters.map Prod.fst ++ locals` with a successful typed `readParameters` result. `parameterIds_of_readParameters` aligns the operational decoder's binder IDs; the checked parameter type list supplies the erased lambda arity equality. A zero-parameter lambda regression and axiom audit were added. `lake build NLisp.NamedDecoder` passed (15 targets, 24.23s), and direct `lake env lean tests/NameLowering.lean` passed (17.53s). The theorem audit is `[propext, Quot.sound, Classical.choice]`. Forward composition now covers eight source forms, but the body agreement is still a premise, no whole-body recursive theorem derives it from source checking, and `sourceBodyLowered`/`poly_bridge` remain unverified. SSH/Termux remains deferred.
- Added `decodeExprLoweringAgreement.letMany`, composing typed `readBindings`, the decoder/reader `letParts` identity-and-input correspondence, an initializer-list agreement in the outer locals, and a body agreement under the new binder IDs. A one-binding concrete regression exercises both scopes. `lake build NLisp.NamedDecoder` passed (15 targets, 24.35s), and direct `lake env lean tests/NameLowering.lean` passed (17.94s). The axiom audit is `[propext, Quot.sound, Classical.choice]`. Forward composition now covers nine source forms. These lemmas still take child agreements as inputs; extracting them recursively from `source_lowering_checked` and discharging generated `sourceBodyLowered` remain open. SSH/Termux remains deferred.
- Added the production `decodeExpr_list_matchOption` success equation, exposing the target, empty case, Some binder, and full case after establishing the list-case parser fails. Added `decodeExprLoweringAgreement.matchOption` to compose three branch agreements under their correct scopes and verified parser binder identity. A concrete None/Some match regression and axiom audit were added. `lake build NLisp.NamedDecoder` passed (15 targets, 24.34s), and direct `lake env lean tests/NameLowering.lean` passed (19.19s). The agreement theorem audit is `[propext, Quot.sound, Classical.choice]`. Forward composition now covers ten forms; the whole-body checker recursion and generated source-body theorem integration remain open. SSH/Termux remains deferred.
- Added `decodeExpr_list_matchList`, exposing the production Nil/Cons decoder branch through `decodeMatchListStep`, and `decodeExprLoweringAgreement.matchList`, which combines target/empty/full branch agreements and aligns both binder IDs with the parser. A concrete list-match using the tail binder and an axiom audit were added. `lake build NLisp.NamedDecoder` passed (15 targets, 25.05s), and direct `lake env lean tests/NameLowering.lean` passed (19.63s). The agreement audit is `[propext, Quot.sound, Classical.choice]`. Forward composition now covers eleven forms; checker-driven recursive synthesis and generated `sourceBodyLowered` integration remain open. SSH/Termux remains deferred.

- Added `checkFunctions_head_body_checked` and `checkFunctions_head_signature_checked`, projecting head body/signature checker results from whole-function-list acceptance. `.tools/lean-4.8.0/bin/lake build NLisp.ExpansionLowering` passed; CRLF-aware diff check passed. The extraction currently handles an aligned list’s first function only. General indexed extraction and alignment of `checkProgram`’s `readHeader` output with generated source headers remain open. SSH/Termux remains deferred.

- Generalized checker evidence extraction with `FunctionBodiesChecked` and `checkFunctions_bodies_checked`; acceptance now yields checked-body evidence for every aligned header/signature/body row. `.tools/lean-4.8.0/bin/lake build NLisp.ExpansionLowering` passed. The theorem still consumes an already parsed and aligned list; `checkProgram` parser alignment, recursive decoder agreement synthesis, and generated `sourceBodyLowered` integration remain open. SSH/Termux remains deferred.

- Added `checkProgram_bodies_checked`: whole-program acceptance now returns the concrete `readHeader` list and reusable checked-body evidence for all aligned entries. `.tools/lean-4.8.0/bin/lake build NLisp.ExpansionLowering` passed; CRLF-aware diff check passed. The generated source-header alignment and recursive decoder/lowering composition remain open. SSH/Termux remains deferred.

- `checkProgram_bodies_checked` now composes parser extraction with `checkFunctions_bodies_checked`: a successful program check returns its exact parsed header list and evidence for every body. `lake build NLisp.ExpansionLowering` passed after the addition. Remaining: align those headers with generated source headers and derive named-decoder/lowering agreement recursively from each checked body, including leaves and all special forms. SSH/Termux remains deferred.

- Added checker-driven base case `decodeExprLoweringAgreement.checkedBool` and a regression/axiom audit. `lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` passed. Audit: `[propext, Quot.sound, Classical.choice]` via existing lowering equality. Other leaves and recursive whole-body agreement synthesis remain open. SSH/Termux remains deferred.
- Latest verification: changed checker-coupled `.some`, `.cons`, `.application`, `.ifThenElse`, `.begin`, `.lambda`, and `.letMany` agreement inputs into builders from successful child-check proofs. Parent checker inversion now supplies the exact child proofs to those builders; ordinary forward combinators continue to consume established agreements. Regression examples in `tests/NameLowering.lean` were updated and pass. `lake build NLisp.NamedDecoder`, direct test-file elaboration, and CRLF-aware `git diff --check` pass. Axiom dependencies remain `[propext, Quot.sound, Classical.choice]`. The general recursive theorem constructing all child agreements from a whole expression check, and its connection to `sourceBodyLowered`, remain open. SSH/Termux is deferred.
- Added `decodeExprsLoweringAgreement.ofChecked`, a fuel induction that synthesizes agreement for a checked list from a pointwise expression builder, including the empty-list base case. This directly supplies the list recursion for application arguments, `begin` tails, and parallel-let initializers. `lake build NLisp.NamedDecoder` and `lake env lean tests/NameLowering.lean` passed; an axiom audit is recorded. The theorem's dependencies are inherited `[propext, Quot.sound, Classical.choice]`. Full expression recursion over all checker branches and the `sourceBodyLowered` replacement remain open; SSH/Termux remains deferred.
- Added and verified `ExpansionLowering.checkExpr_atom_int_inv`, exposing selected identity zero, lexical integer recognition, and exact parsed integer from a successful integer atom check. `lake build NLisp.ExpansionLowering` and direct `tests/ExpansionLowering.lean` elaboration passed; the axiom audit is `[propext, Quot.sound, Classical.choice]` via existing checker support. Decoder branch priority/non-overlap and the decoder-to-lowering agreement are still open. SSH/Termux remains deferred.
- Added `Lexical.integerLiteral_not_floatLiteral`, proving the integer and float grammars are disjoint, and added its projection/audit to `tests/ExpansionLowering.lean`. The focused `lake build NLisp.Lexical` and direct test elaboration pass; its axioms are `[propext, Classical.choice, Quot.sound]` through existing equality infrastructure. Together with `checkExpr_atom_int_inv`, this rules out the float decoder branch for accepted integer atoms. String/character prefix and keyword exclusions plus construction of the final integer decoder/lowering agreement remain open; SSH/Termux remains deferred.
- Added `decodeExprLoweringAgreement.checkedInt`, composing successful integer checking and the proven float/integer disjointness into a decoder/lowering agreement. The remaining earlier-branch exclusions are explicit premises (keywords, quoted string, character literal), pending derivation from source lexer invariants. A concrete `42` test, `#print axioms`, `lake build NLisp.NamedDecoder`, direct `tests/NameLowering.lean` elaboration, and CRLF-aware diff check pass. Axiom audit: `[propext, Quot.sound, Classical.choice]`. Full all-atom synthesis and automatic branch-exclusion evidence remain open; SSH/Termux remains deferred.
- Follow-up: proved `Lexical.integerLiteral_not_keywords` and removed the three keyword-exclusion arguments from `checkedInt`; they now follow from successful integer checking. `lake build NLisp.Lexical`, `lake build NLisp.NamedDecoder`, and direct `tests/NameLowering.lean` elaboration pass. The concrete integer agreement regression still passes. Only string/character prefix exclusions remain as `checkedInt` premises in this branch; full atom synthesis remains open. SSH/Termux remains deferred.
- Added checker-driven `decodeExprLoweringAgreement.checkedUnit` with a unit regression and axiom audit; it rules out the decoder's preceding boolean branches. `lake build NLisp.NamedDecoder`, direct `lake env lean tests/NameLowering.lean`, and CRLF-aware diff check passed. Axiom set: `[propext, Quot.sound, Classical.choice]`. Remaining leaves and recursive synthesis are open. SSH/Termux remains deferred.
- Added checker-driven `.checkedNil` and `.checkedNone` agreement results. They return the validated annotation read together with the existing forward decoder/lowering agreement; regressions added. `lake build NLisp.NamedDecoder`, direct `lake env lean tests/NameLowering.lean`, and CRLF-aware diff check passed. Recursive child-bearing forms and additional atom leaves remain open. SSH/Termux remains deferred.
- Added checker-coupled `.checkedSome` and `.checkedCons` constructors, combining typed checker inversions with child agreements to return parent agreement plus validated annotation and child checks. Added concrete regressions. `lake build NLisp.NamedDecoder`, direct `lake env lean tests/NameLowering.lean`, and CRLF-aware diff check passed. Full checker-driven recursion for all constructors remains open. SSH/Termux remains deferred.
- Added checker-coupled `.checkedApplication`, `.checkedIfThenElse`, and `.checkedBegin`; each returns the appropriate child checker facts and parent agreement from child agreements. Axiom audits added. `lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` passed. Audit dependencies are `[propext, Quot.sound, Classical.choice]`. Checker-driven recursion still needs synthesized child agreements and wrappers for remaining forms. SSH/Termux remains deferred.
- Added checker-coupled `.checkedLambda` and `.checkedLetMany`. They align typed reader output and checker-produced binders, then return annotation/type metadata, scoped body checks, initializer checks, and parent agreement. Added empty-parameter/empty-binding regressions and axiom audits. `lake build NLisp.NamedDecoder`, direct `lake env lean tests/NameLowering.lean`, and CRLF-aware diff check passed. Remaining child agreements are premises. SSH/Termux remains deferred.
- Added checker-coupled `.checkedMatchList` and `.checkedMatchOption`. They use checker-derived case parser output and binder IDs, return scoped child checks, and accept branch-agreement functions indexed by those checks. Axiom audits added. `lake build NLisp.NamedDecoder`, direct `lake env lean tests/NameLowering.lean`, and CRLF-aware diff check passed; audit dependencies `[propext, Quot.sound, Classical.choice]`. Full recursive synthesis remains outstanding. SSH/Termux remains deferred.
- Added `decodeExprsLoweringAgreement.checkedCons`, a list recursion combinator that inverts `checkExprs`, invokes checker-indexed head/tail agreement builders, and constructs the list agreement. `lake build NLisp.NamedDecoder`, direct `lake env lean tests/NameLowering.lean`, and CRLF-aware diff check passed. The whole-expression child builders and leaf coverage remain open. SSH/Termux remains deferred.
- Added `ExpansionLowering.checkExpr_atom_float_inv`, exposing selected identity zero and the exact checker Boolean that compares the parsed float with the expected typed value. This deliberately retains the Boolean form because Lean 4.8 has no `LawfulBEq (Option Float)` instance, so a successful `==` cannot generally be converted to propositional equality. `lake build NLisp.ExpansionLowering` and direct `lake env lean tests/ExpansionLowering.lean` pass; the axiom audit is `[propext, Quot.sound, Classical.choice]`. Full float decoder/lowering agreement is still open, along with numeric-token priority exclusions and the remaining recursive synthesis.
- Added `Lexical.floatLiteral_not_keywords` and `Named.decodeExprLoweringAgreement.checkedFloat`. The latter composes checker success with the exact `readFloatLiteral atom.name = some value` parser result and string/character branch exclusions to establish decoder/lowering agreement for a float leaf. This keeps the non-lawful float-BEq gap explicit instead of claiming checker-only sufficiency. `lake build NLisp.Lexical NLisp.NamedDecoder`, direct `lake env lean tests/NameLowering.lean`, and CRLF-aware `git diff --check` pass. The agreement audit is `[propext, Quot.sound, Classical.choice]`; deriving the exact parser equality from the checker path and whole-expression recursion remain open. Termux remains paused.
- Extended T1's actual checker-certificate result from a uniform parameterized chain to a heterogeneous chain whose macro edge may carry its own parameters and body. `heterogeneous_parameterized_chain_checked_certificates_cross_instantiations` recodes the chain to the second realization of one abstract rule environment and produces separately checked legacy certificates with the corresponding realized endpoints in both environments. `lake build NLisp.ProofSharing.AbstractCopierTransport` and direct elaboration of `tests/ProofSharing/AbstractCopierTransport.lean` pass; the theorem audit is `[propext, Quot.sound, Classical.choice]`. This remains the binder-free parameterized-copy slice and does not yet discharge interface-driven extraction or full derivation-template transport. Termux remains paused.
- Added the corresponding shared-DAG result for heterogeneous chains. `heterogeneous_parameterized_chain_sharedDAG_cross_instantiations` materializes two direct-checker-accepted SharedDAG certificates over one shared abstract rule environment, with roots in each realization. The module build and direct regression elaboration pass; its audit remains `[propext, Quot.sound, Classical.choice]`. This proves reusable shared-DAG construction across the two identity realizations within the existing binder-free parameterized-copy slice, but does not prove a binding-interface-derived whole-derivation transport. Termux remains paused.
- Added `checkTemplate_transport_of_combinedExtractedFootprint`. It combines the separately extracted rule-environment and derivation-template footprints into one finite list; agreement of two binding realizations on every role in that combined list derives both rule-environment equality and template realization agreement, then transports checker acceptance and `Expands`. `lake build NLisp.ProofSharing.TemplateFootprint`, direct `tests/ProofSharing/TemplateFootprint.lean` elaboration, and CRLF-aware diff checking pass. The new theorem audit is `[propext, Quot.sound]`. This makes the finite binding sufficiency condition explicit, while deriving its agreement premise from the complete typed BindingInterface extraction and full CTypedStep derivation remains open. Termux remains paused.
- Added the matching necessity theorem `realizedRuleAndTemplate_eq_iff_combinedExtractedFootprintAgreement`. For successful rule and template footprint extractions, equality of the realized rule environment plus `DerivationRealizationAgreement` is equivalent to exact realization agreement on the combined role list. The focused TemplateFootprint build and direct regression elaboration pass; audit `[propext, Quot.sound]`. Thus every role in the finite union is necessary for exact payload reuse and sufficient for it. This characterizes exact-equality reuse; the broader BindingInterface-to-whole-derivation transport remains open. Termux remains paused.
- Added `HeterogeneousParameterizedExpansionChain.has_sharedDAG_withEntryCount`. From any finite heterogeneous chain, it returns a direct-checker-accepted SharedDAG certificate, exact realized endpoints, and a step count `n` with `entries.length + 1 = 2*n`. Thus the sequential representation has exactly `2*n-1` rows (one macro invocation row per step plus one trans-composition row after the first). The AbstractCopierTransport build and direct regression elaboration pass; axiom dependencies are `[propext, Quot.sound, Classical.choice]`. The count is in terms of the materialized trace step count; a bit-size bound for arbitrary heterogeneous payloads remains open. Termux remains paused.
- Added `heterogeneous_parameterized_chain_sharedDAG_cross_instantiations_entryCount`: recoding a heterogeneous chain across two binding realizations yields checker-accepted certificates whose row counts are equal, both exactly `2*n-1`. The module build and direct test elaboration pass; the axiom audit is `[propext, Quot.sound, Classical.choice]`. Next extend the existing exact bit-encoding and checker-cost bounds to these generated certificates with explicit per-edge payload sizes. Termux remains paused.
- Added `GeneratedDAGCost.lean` and `heterogeneous_parameterized_chain_sharedDAG_cross_instantiations_costed`. It composes the two-realization construction and exact `2*n-1` row counts with `sharedDAGBits` and the existing quadratic `checkSharedDAGWithCost` theorem, giving each realization an explicit cost bound in its actual encoded bits. `lake build NLisp.ProofSharing.GeneratedDAGCost`, umbrella `lake build NLisp`, direct test elaboration, CMake reconfiguration, and focused CTest passed; CTest reported 2/2 including the `lean_build` fixture. Axiom dependencies are `[propext, Quot.sound, Classical.choice]`. The model still excludes internal `copyWithMacros` work per its existing cost contract, and the table's encoded size remains expressed from its concrete payloads rather than bounded by an abstract rule-size parameter. Termux remains paused.
- Changed `ResolvedCTypedTemplateFootprint` to resolve the union of `collectCTypedStepInputOccurrences` and `collectCTypedStepOutputOccurrences`, and added completeness lemmas showing every input and output occurrence is represented in the resolved rows. Added both projections to the Abstraction regression file. `lake build NLisp.ProofSharing.Instantiation`, `lake build NLisp.ProofSharing.TemplateFootprint`, direct Abstraction and TemplateFootprint elaborations, and focused CTest all pass (3/3 including `lean_build`, 186.41s). The new completeness lemmas depend only on `[propext]`; the existing footprint constructor audit remains `[propext, Quot.sound]`. This closes the output-only omission for input-side roles, but concrete typed-input/C-path correspondence and `coversResolved` are still explicit obligations. Termux remains paused.
- Added `TypedArgumentReads.get?_read`, which extracts a concrete reader result with its exact type and erased term from any aligned argument/slot index. This provides the positional list lemma needed before translating recursive typed argument paths to C subtrees. `lake build NLisp.ProofSharing.RuleTransport`, direct `tests/ProofSharing/RuleTransport.lean` elaboration, umbrella CTest fixture, and focused RuleTransport CTest passed (2/2 including `lean_build`, 83.45s). Its axiom audit is `[propext, Quot.sound, Classical.choice]`, inherited from the propositional reader-evidence relation. A concrete two-argument Boolean example checks index 1. Mapping arbitrary recursive typed paths to selected C leaves and then abstract template roles remains open. Termux remains paused.
- Added `TypedArgumentReads.get?_variable_read`: when a selected erased slot is `.var i`, the concrete argument's successful typed read must itself be `.var v` with `v.index = i`. `lake build NLisp.ProofSharing.RuleTransport`, direct RuleTransport regression elaboration, and focused CTest pass; CTest reported 2/2 including `lean_build` (80.36s). The regression applies the theorem generically over any indexed typed-read list. The new theorem has axiom dependencies `[propext, Quot.sound, Classical.choice]`, inherited from `TypedArgumentReads`. Concrete recursive path translation and abstract role resolution are still open. Termux remains paused.
- Added `TypedArgumentReads.directVariableArgument_has_abstract_role` in `TypedReaderPaths.lean`. For a direct `.var` argument slot, its typed read selects the corresponding name-table entry, the C input list path is exactly `[index+1]`, and agreement between the validated instantiation identity and `BindingCode` yields the same abstract binding role for the C atom. The theorem keeps name-table selection, token identity, and realization agreement explicit. `lake build NLisp.ProofSharing.TypedReaderPaths`, direct test elaboration with the axiom audit, and CTest passed (2/2 including `lean_build`, 4.13s). Axiom dependencies are `[propext, Quot.sound, Classical.choice]`. This closes the root-variable argument case; recursive expression subpaths, generated/local binding cases, and whole-template `coversResolved` remain open. Termux remains paused.
- Added checker-driven `decodeExprLoweringAgreement.checkedString` and `.checkedCharacter`, with concrete quoted-string and character-literal regressions and axiom audits. Then reduced their premises: exact parser success now rules out the earlier boolean/unit keyword branches internally, so the string case retains only its quote-prefix condition and the character case retains its character-prefix and quote-exclusion conditions. `lake build NLisp.NamedDecoder`, `lake env lean tests/NameLowering.lean`, and CRLF-aware diff checking pass. Both audits report `[propext, Quot.sound, Classical.choice]`. Proving the prefix conditions from parser success in Lean 4.8's substring-based `String.startsWith`, and integrating all leaf builders into whole-expression recursive synthesis, remain open. Termux remains paused.
- Attempted a fresh `macros` benchmark locally through `tools/benchmark_certificates.py`, first for both formats and then only for `shared-dag-v1`. Neither attempt produced a CSV row or captured exit status; process inspection showed no benchmark/Lean/verifier process remaining when the sessions were closed. At that time local memory was 3.7 GiB total, 884 MiB available, with 2.8/3.0 GiB swap used. No fresh measurement is claimed; a completed measurement with recorded resource use remains open. No Termux transfer was made.
- Audited the existing eight-row `tree-vs-shared-dag-macros-linux-provenance-2026-12-08.csv`: all rows succeeded and it records one sample per format. Tree-v1 generation was 79.526 s / 233,670 bytes; shared-dag-v1 was 67.499 s / 227,919 bytes (2.46% smaller). Independent verification was 77.864 s versus 68.038 s; measured peak RSS was 844–852 MiB. The NLisp executable hash matches current `build/nlisp`; verifier/harness hashes differ from current files, and checker steps were not instrumented. These are historical single-run measurements, not a fresh reproducible benchmark. The four `tests/benchmark_certificates.py` unit tests pass; report diff check passes. Fresh current-harness benchmark remains open.
- Made `tools/benchmark_certificates.py` checkpoint each completed row to an atomically replaced CSV (flush + fsync + `os.replace`), preserving earlier results through externally terminated later measurements. Added tests for successive checkpoints and failed replacement preserving the previous CSV. `python3 tests/benchmark_certificates.py` passes 6/6; `py_compile` and CRLF-aware `git diff --check` pass. A fresh end-to-end benchmark remains open.
- Retried one `macros` shared-DAG run with the checkpointing harness. Its successful `no_certificate_run` row was persisted (13.266 ms, sampled RSS 2,543,616 bytes, current harness SHA `85ac4177daf02c172756f1fda6a08f8b6ed89fdadc60ad239582948db3085413`); the certificate-generation row was not produced and the process had exited by inspection. This verifies partial-row preservation in the real harness, but is not a tree/shared-DAG comparison. The registered CTest `benchmark_certificate_metrics` passes 1/1 (0.51s), in addition to the 6 Python unit tests.
- Summarized the 24-row legacy `shared-dag-macros-linux-repeat3-2026-12-06.csv`: three runs per mode/format, constant sizes 233,395 bytes tree vs 227,233 bytes DAG (2.64% smaller); median generation 70.139 s vs 59.368 s (15.36% lower); median independent verification 71.506 s vs 59.254 s (17.13% lower). Generation median RSS was about 836 MB vs 837 MB. Executable hash matches current binary, but this file has no verifier/harness hashes or row status codes, so it is historical evidence only. Fresh current-harness benchmark remains open.
- Added a 300-second per-command timeout and process-group termination to the benchmark harness. A regression reproducing a parent process that exits while a child holds stdout/stderr pipes now returns a controlled timeout and kills the descendant. Seven Python benchmark tests, `py_compile`, registered CTest `benchmark_certificate_metrics` (1/1), and diff checks pass. A current shared-DAG benchmark now records the first successful row, then records `certificate_generation` as failed with exit 124 at 300.013 seconds and sampled peak RSS 697,749,504 bytes; the failing command is `verify_lean.py` certificate generation. No certificate artifact was produced. Fresh current-harness tree-vs-DAG comparison remains open.
- Completed the full Lean 4.8.0 build after the previous benchmark timeout: all 87 targets built successfully, command exit 0. The rebuild included the expensive `MacroContractPreservation` target. Then ran the current harness for `macros`, one sample per format, saving complete provenance CSVs for tree-v1 and shared-dag-v1. Every generation and verification mode succeeded. Certificate sizes are 234,746/228,991 bytes (DAG 2.45% smaller). DAG generation, reexecution verification, and independent verification were 12.02%, 13.84%, and 12.34% faster in this one-run comparison; peak RSS was similar. DAG checker-record count is 39 versus 27 tree nodes, so those raw counts do not compare per-record cost. Repeated samples remain necessary. The earlier 300-second timeout does not reproduce with an up-to-date Lean build; this does not establish benchmark stability or prove rebuild time was the sole cause. Termux transfer remains deferred.
- Re-ran `ctest --test-dir build -R '^poly_bridge$' --output-on-failure` after the completed full build. `lean_build` passed (0.32 s), but `poly_bridge` failed in 349.23 s: all three generic examples reached `sourceBodyLowered0`, where the generated `simp only` proof hit `maxRecDepth 4096`. The verifier rejected the result (exit 7); no certificate was issued, and its unsupported `sorryAx` diagnostic was caught. The current blocker is therefore structural proof construction, not the old status-137 resource result. Replace the generated large normalization with a recursive decoder/checker-to-lowering theorem and derive the parser and binder invariants it needs. Termux remains deferred.
- Added `decodeExprLoweringAgreement.checkedInt_of_decoded`: exact integer decoder output plus successful typed checking now derives the decoder's earlier keyword/string/character exclusions internally, removing two parser-prefix premises from the checked integer leaf case for compositional use. `lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` passed; the axiom audit is `[propext, Quot.sound, Classical.choice]`. Focused CTest passed 2/2 (`lean_build` 211.55 s, `lean_NameLowering` 23.08 s). Full checker-driven recursive synthesis and `sourceBodyLowered` replacement remain open. Termux remains deferred.
- Extended the fresh `macros` comparison to two repetitions per format with the current executable, verifier, harness, and Lean environment. All 16 rows succeeded. Tree-v1/shared-DAG sizes were stable at 234,746/228,991 bytes (DAG 2.45% smaller). Mean generation was 75.181/64.919 s (13.65% lower), reexecution verification 74.077/64.541 s (12.88% lower), and independent verification 74.432/64.825 s (12.91% lower); sampled RSS ranges were similar across formats. Raw CSV with all statuses and provenance hashes is saved as `benchmarks/tree-vs-shared-dag-macros-current-harness-repeat2-2026-12-10.csv`. This is still a small two-run, single-host, single-example sample. Termux remains deferred.
- Added `Named.readPrimitive_ne_float`, proving the primitive decoder fallback cannot return a floating-point literal. Added a direct negative theorem use and `#print axioms` audit in `tests/NameLowering.lean`; the theorem depends only on `[propext]`. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` and direct elaboration of `tests/NameLowering.lean` passed. This excludes one branch in exact float decoder inversion; checker-driven float agreement and the recursive `sourceBodyLowered` replacement remain open. Termux remains deferred.
- Added `Named.readPrimitive_result_ne_float`, which combines a successful primitive lookup with a separately exposed `.float` result shape. This matches the identifier fallback's inversion context. A negative regression and axiom audit were added; the audit is `[propext]`. Lean target build and direct `tests/NameLowering.lean` elaboration passed. The full decoder inversion and `sourceBodyLowered` replacement remain open. Termux remains deferred.
- Added decodeExpr_atom_float_result_inv: exact float output from the ordered atom decoder determines the parser result and rules out prior keyword/string/character branches and all non-float fallbacks, including integer, variable, and primitive results. Added decodeExprLoweringAgreement.checkedFloat_of_decoded, composing exact decoder output with successful typed float checking, plus a 2.5 inverse regression and generic composition regression with axiom audits. lake build NLisp.NamedDecoder and direct lake env lean tests/NameLowering.lean passed. New theorem audits are [propext, Quot.sound, Classical.choice]. This closes the float leaf builder; whole-expression recursive synthesis and generated sourceBodyLowered integration remain open. Termux remains deferred.
- Added `readPrimitive_ne_character`, `decodeExpr_atom_character_result_inv`, and checker-coupled `decodeExprLoweringAgreement.checkedCharacter_of_decoded`. Exact character output now supplies the selected identity, character prefix, and exclusion of the preceding quoted-string branch; the primitive fallback is ruled out explicitly. Added inverse and generic composition regressions with axiom audits. Lean 4.8.0 `lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` pass. Audited dependencies are `[propext, Quot.sound, Classical.choice]`. Other atom resolution, complete recursive synthesis from whole-body checker evidence, and generated `sourceBodyLowered` integration remain open. SSH/Termux remains deferred.
- Added `decodeExprLoweringAgreement.checkedLocalVariable`, requiring lexical-identifier, global-ID absence, and primitive-ID absence facts alongside the successful local-slot check. A negative regression demonstrates why those hypotheses cannot be omitted: for an arbitrary node spelling `true` and local identity 0, `checkExpr` accepts `.var 0` while `decodeExpr` returns `.bool true`. `lake build NLisp.NamedDecoder` and direct test-file elaboration pass; theorem audit is `[propext, Quot.sound, Classical.choice]`. Deriving these three boundary facts from generated source/walk evidence remains open, as does whole-body recursive synthesis. SSH/Termux remains deferred.
- Added `ExpansionLowering.binder_success_identity_lexical`: any successful source binder parse returns the atom's raw token identity and proves its spelling passes `Lexical.identifier`. Added a concrete regression and axiom audit. `.tools/lean-4.8.0/bin/lake build NLisp.ExpansionLowering` and direct elaboration of `tests/ExpansionLowering.lean` pass. Audit dependencies are `[propext, Classical.choice, Quot.sound]`. This establishes the lexical/name part for binder declarations; tying each accepted reference site's spelling and selected identity to the matching local binder, plus global/primitive disjointness, remains open. SSH/Termux remains deferred.
- Added `ExpansionLowering.binder_success_entry_agreement`, extending the binder result to the exact `CBindingWalk.Entry` spelling and identity produced by `CBindingWalk.entry`. Its regression and axiom audit pass with `lake build NLisp.ExpansionLowering` and direct `tests/ExpansionLowering.lean` elaboration; the audit is `[propext, Classical.choice, Quot.sound]`. This is pointwise evidence only; list-level parameter-context correspondence and the reference-site lookup bridge remain open. SSH/Termux remains deferred.
- Added `bindParameters_identities_of_readParameters`, proving that a successful typed parameter list and CBindingWalk parameter environment produce identical local-ID sequences, with the walk's reverse insertion order and the incoming context preserved. A concrete one-parameter regression and axiom audit were added. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` pass; the audit is `[propext, Quot.sound, Classical.choice]`. Reference-site accepted lookup still needs to be transported to this context and the checker's selected ID. SSH/Termux remains deferred.
- Added `parameterEntries_of_readParameters`, `bindParameters_of_parameterEntries`, and their composition `bindParameters_checked_context`. The composed theorem returns the exact reverse-inserted CBindingWalk local environment, aligns its IDs with typed checker locals, and proves every binder entry name is a lexical identifier. A concrete one-parameter regression and axiom audit pass. `lake build NLisp.NamedDecoder` and direct test-file elaboration pass; dependencies are `[propext, Quot.sound, Classical.choice]`. Accepted reference-site lookup and global/primitive ID disjointness remain open. SSH/Termux remains deferred.
- Added `findName_entry_name` and `findName_entry_mem`, then used them in `CBindingWalk.accepts_atom_lexical_of_environment`: an accepted source reference inherits lexical-identifier validity from the exact resolved environment entry. `bindParameters_checked_context_lexical` carries parameter lexical validity through CBindingWalk's reverse insertion and append to an already lexical outer environment. `accepted_parameter_reference_lexical` composes that result with an accepted reference site whose `site.environment` is the constructed parameter context. `walked_parameter_reference_lexical` now derives that site/environment equality from the actual nonliteral atom walk when `atom.origin = none`, removing the equality and name-alignment premises from the caller. A one-parameter regression for both compositions was added to `tests/NameLowering.lean`; Lean 4.8.0 builds of `NLisp.CBindingWalk` and `NLisp.NamedDecoder` and direct elaboration of that test file pass. Both composition theorem audits report `[propext, Quot.sound, Classical.choice]`. This covers the local-origin-none atom leaf given a lexical outer environment. Captured-origin sites, outer-environment lexicality from whole-program evidence, global/primitive ID disjointness, general recursive `sourceBodyLowered` synthesis, and remaining integration/evaluation work are open; SSH/Termux remains deferred.
- Proved `entry_lexical`, `globals_lexical`, and `builtinEnvironment_lexical`. Added `references_global_environment_lexical`, `definitionScopes_lexical`, and `references_environments_lexical`, showing that a successful whole-program reference walk can only use a lexical global environment and lexical captured-definition environments, assuming lexical builtins. Added `walked_global_parameter_reference_lexical`, composing the actual origin-none atom walk with the global environment built by `globals`; its only source-side scope premise is `outerEnvironment = globalEnvironment`. Empty-program/builtin-environment regressions and axiom audits were added. Lean 4.8.0 builds of `NLisp.CBindingWalk` and `NLisp.NamedDecoder` and direct `tests/NameLowering.lean` elaboration pass. The audits are `[propext]` for builtin lexicality and `[propext, Classical.choice, Quot.sound]` for environment construction and the composed leaf. The references theorem establishes both global and captured environments lexical, but full `walkProgram` recursion still needs to transport those environment invariants to each emitted site; global/primitive ID disjointness and recursive `sourceBodyLowered` synthesis also remain open. SSH/Termux remains deferred.
- Added `walk_atom_site_environment_lexical`, which proves the exact environment recorded for a walked atom is lexical from either the caller environment (`origin = none`) or the selected captured definition environment (`origin = some index`). Added `accepted_walked_atom_lexical`, composing the site shape with accepted name resolution so lexicality follows for an actual walked site. A captured-origin regression uses builtin `+`, captured environment index 0, and a caller environment containing the selected builtin. `lake build NLisp.CBindingWalk` and direct elaboration of `tests/NameLowering.lean` pass; both theorem audits are `[propext, Quot.sound]`. This closes the captured-origin atom leaf assuming the caller and all definition environments are lexical. Recursive propagation through compound `walk` forms, global/primitive identity disjointness, and the main T1 synthesis remain open.
- Added two decoder/checker collision counterexamples in `tests/NameLowering.lean`: for an arbitrary annotated local node, `checkExpr` accepts `.var 0` when the selected identity also appears in a global header or is primitive identity 3, while `decodeExpr` returns `.global 0 []` or the addition primitive. This records why `checkedLocalVariable` needs both global-absence and primitive-absence information, sharpening the T2 information-necessity evidence. The full test file elaborates under Lean 4.8.0; existing `checkedLocalVariable` audit remains `[propext, Quot.sound, Classical.choice]`. These are boundary counterexamples only, not a general minimal-interface theorem.
- Added `CBindingWalk.bindParameters_lexical`: a successful parameter-binding walk preserves lexicality of the incoming environment and each newly parsed binder. A one-parameter regression over the builtin environment was added to `tests/NameLowering.lean`; `lake build NLisp.CBindingWalk` and direct elaboration pass. Its audit is `[propext, Quot.sound, Classical.choice]`. This provides the binder-context preservation lemma needed for the `walk`/`walkMany` mutual induction; it does not yet prove lexicality for emitted sites through compound forms.
- Added `CBindingWalk.bindPatterns_lexical`, proving the corresponding environment property for the list-valued pattern binder used by match cases. A two-binder regression elaborates in `tests/NameLowering.lean`; `lake build NLisp.CBindingWalk` and direct test-file elaboration pass. The theorem audit is `[propext, Quot.sound, Classical.choice]`. Together the parameter and pattern results cover the binder extension sites used by lambda, let setup, and match-case traversal, but compound-walk lexical propagation remains open.
- Added `CopierLetCopyEvidence.body_path_reference_realizes_generated`, lifting the generated-binder/reference-token relation from an atom-only let body to any ordinary nested syntax path, provided the body is `ReferenceTreeSafe` under the actual let-extended rename environment. Its result includes both schedule membership and the strict bound `offset < checked.totalAdvance`. The focused ReferenceTree module builds, and direct elaboration of `tests/ProofSharing/ReferenceTree.lean` passes with an axiom audit `[propext, Quot.sound, Classical.choice]` inherited from existing copier/token evidence. The test suite also exercises a nested `[0, 0]` reference path through a selected match-pattern binder and now asserts the path result. This does not yet prove recursive typed-interface extraction or whole-derivation T1 transport.
- Added `readTyped_not_variable_has_abstract_role` in `TypedReaderPaths.lean`. A successful boolean `not` read whose operand is a variable now connects the collected typed occurrence at `[1]` to the concrete C argument atom at `[1]`, the selected `CNameResolution` identity, and its abstract binding role under the supplied identity-realization agreement. `lake build NLisp.ProofSharing.TypedReaderPaths` and direct Lean 4.8.0 elaboration of `tests/ProofSharing/TypedReaderPaths.lean` pass; the theorem audit is `[propext, Quot.sound, Classical.choice]`, inherited from the existing reader/name-resolution bridge. This composes one unary reader constructor with a variable leaf; generic recursive alignment across all reader constructors, generated binder paths, and full T1 extraction remain open.
- Added `readTyped_add_left_variable_has_abstract_role` and `readTyped_add_right_variable_has_abstract_role`, composing successful `+` reader inversion with the existing left/right operand name-entry bridges. They identify typed occurrence paths `[0,1]` and `[1]`, concrete source paths `[1]` and `[2]`, selected scope identities, and abstract roles under realization agreement. Lean module build, direct `TypedReaderPaths.lean` elaboration, axiom audits, and CRLF-aware diff checking pass; both audits are `[propext, Quot.sound, Classical.choice]` through existing reader/name-resolution results. Recursive typed-expression-to-C subtree path alignment remains open.
- Composed both addition cases through an outer `to-float`: `readTyped_toFloat_add_left_variable_has_abstract_role` and its right-operand counterpart connect typed paths `[1,0,1]` and `[1,1]` to source paths `[1,1]` and `[1,2]`, preserving selected identity and abstract role. The module build, direct test elaboration, audits, and diff check pass; dependencies remain `[propext, Quot.sound, Classical.choice]`. This verifies one two-constructor reader composition, while arbitrary recursive constructor/path derivation and the full template coverage bridge remain open.
- Added and generalized `collectTypedConditional_occurrence_paths_align_source` to any incoming AST `basePath`. For any variable occurrence under a typed `.ite`, it classifies condition/then/else membership, decomposes the AST path into `basePath ++ childIndex ++ suffix`, and proves the suffix selects the same subtree under the matching C child path. A regression uses a nonempty base path `[4]` and a then-branch variable. The theorem audit is `[propext]`; module build, direct test elaboration, and diff checking pass. Typed-reader success inversion for `if` and combining each child result with resolved binding roles are the next obligations.
- Added `collectTypedConditional_occurrence_paths_align_source_at`, lifting that classification through an arbitrary selected conditional path in a larger C root tree. The regression places the conditional at root path `[1]`, keeps typed prefix `[4]`, and checks the then-variable at the composed root path `[1,2]`. Build and direct test elaboration pass; the audit is `[propext, Classical.choice, Quot.sound]` through the existing `treeAtPath` path-composition theorem. Reader inversion for `if` and role resolution remain open.
- Added `readTypedOutput_if_dispatch` and `readTypedOutput_if_success_inv` to `TypedReaderPaths.lean`. With the reader head fixed to `if`, successful output inversion now recovers the exact typed reads of condition, then branch, and else branch without unfolding the mutual reader equation wholesale. `.tools/lean-4.8.0/bin/lake build NLisp.ProofSharing.TypedReaderPaths` passes; the theorem audit is `[propext, Quot.sound, Classical.choice]`, inherited from the existing typed reader. The focused test file now requests its axiom audit, but direct elaboration was killed with status 137 under current memory pressure, so that test-level audit is not yet verified. Role resolution for all three conditional branches, arbitrary recursive reader-path synthesis, and complete T1 remain open. Termux transfer remains deferred.
- Added `readTypedOutput_if_occurrence_paths_align_source`, composing accepted `if` reader inversion with `collectTypedConditional_occurrence_paths_align_source`. For any variable occurrence in the typed `.ite`, the theorem returns all three exact branch read results and identifies branch-local occurrence membership, typed path prefix, and the corresponding concrete C child path. `.tools/lean-4.8.0/bin/lake build NLisp.ProofSharing.TypedReaderPaths` passes. The focused test requests an axiom audit, but that large source test has not yet been re-elaborated after this addition. This closes the structural reader-to-path composition for one conditional node; recursive composition through enclosing nodes, resolved binding roles for conditional branches, and complete T1 remain open. Termux transfer remains deferred.
- Follow-up verification for the `if` path composition: after the full Lean fixture completed, direct elaboration of `tests/ProofSharing/TypedReaderPaths.lean` passed and its audit reported `[Quot.sound, propext, Classical.choice]` for `readTypedOutput_if_occurrence_paths_align_source`. The registered CTest selection passed 2/2 (`lean_build` plus `lean_proof_sharing_typed_reader_paths`, 406.15s total). The prior status-137 attempts were transient resource failures; the test is now verified. Outer recursive composition, branch binding-role resolution, and full T1 remain open.
- Added `readTypedOutput_if_occurrence_paths_align_source_at`. It lifts the successful conditional reader inversion and all three branch path results through an arbitrarily selected conditional subtree in a root C tree, preserving the branch read results and adding the enclosing concrete path. `lake build NLisp.ProofSharing.TypedReaderPaths`, direct `tests/ProofSharing/TypedReaderPaths.lean` elaboration, and CTest (`lean_build` plus the focused test, 2/2 in 12.88s) pass. The audit is `[Quot.sound, propext, Classical.choice]`. This handles one arbitrary enclosing path selection; recursive typed reader composition and resolved branch binding roles remain open.
- Added `readTypedOutput_nestedIf_occurrence_paths_align_source`. When a successfully read outer `if` has an inner `if` as its then branch, it inverts the outer read, applies the conditional subtree result at C path `[2]`, and returns the inner condition/then/else reads plus occurrence paths rooted at `[2,1]`, `[2,2]`, or `[2,3]`. The module build, direct test-file elaboration, and focused CTest all pass; CTest reported 2/2 in 7.26s. The axiom audit is `[Quot.sound, propext, Classical.choice]`. This proves a two-level conditional composition, not arbitrary recursive traversal or branch binding-role resolution; complete T1 remains open.
- Added `collectTypedVariableOccurrences_prefix`, proving for every typed expression that adding a common path prefix maps every collected occurrence by changing only its `path` field. Lean module build and direct test elaboration pass; the axiom audit is `[propext]`. Focused CTest passed 2/2 (7.75s, including `lean_build`). This generic collector law is foundational for arbitrary-depth composition; it does not itself connect the typed prefix to the concrete C tree or close T1.
- Added `IfThenReadFrame` and list-composition results for arbitrary nested then-branch conditionals: `readTypedOutput_wrapIfThenFrames` transports successful output reads through any frame list; `collectTypedVariableOccurrences_wrapIfThenFrames` prefixes typed occurrence paths by one `[1]` per frame; `treeAtPath_wrapIfThenFrames` prefixes corresponding C paths by one `[2]` per frame; and `readTypedOutput_wrapIfThenFrames_transports_occurrence` combines these with a body-level occurrence-to-atom path premise. Lean 4.8.0 module build, direct test elaboration, and focused CTest pass (2/2 in 8.68s). All four theorem audits report `[Quot.sound, propext, Classical.choice]`, inherited from the current tree/read infrastructure. This gives arbitrary-depth preservation for a linear if-then frame chain, while condition/else occurrences, other AST constructors, full binding-role extraction, and whole-derivation T1 remain open.
- Generalized the conditional-chain result to `IfBranchReadFrame`, where every frame can select either the then or else branch. `readTypedOutput_wrapIfBranchFrames`, `collectTypedVariableOccurrences_wrapIfBranchFrames`, `treeAtPath_wrapIfBranchFrames`, and `readTypedOutput_wrapIfBranchFrames_transports_occurrence` now compose successful typed reads and matching typed/C-tree path prefixes across an arbitrary finite sequence of either branch choice. Direct Lean 4.8.0 elaboration of `tests/ProofSharing/TypedReaderPaths.lean` passes; all four audits report `[Quot.sound, propext, Classical.choice]`. Focused CTest passed 2/2 (`lean_build` plus `lean_proof_sharing_typed_reader_paths`) in 20.38s, and CRLF-aware `git diff --check` passed. This covers selected leaf occurrences along a fixed conditional branch chain; occurrences in a frame's condition or unselected sibling, other AST constructors, binding-role extraction, and whole-derivation T1 remain open. Termux transfer remains deferred.
- Reproduced the current `poly_bridge` failures: its 342.87s run failed two generic-program cases (one status-137 OOM in `all_bodies_check`, one recursion-depth failure in `sourceBodyLowered0`) and timed out on `math_macros`. Added `Surface.DefinitionsChecked`, `elaborateDefinitions_isSome_of_checked`, and `elaborateProgram_isSome_of_checked` so aligned per-definition successes compose without recomputing the full `elaborateProgram` check. The helper module builds. Updated `PolyExporter` to emit a separate `native_decide` check for each closed function body and assemble those proofs with the new theorem. A standalone Lean 4.8.0 fixture for all four bodies in `polymorphism` passes, and the full generated certificate now advances beyond the former `all_bodies_check` OOM to `sourceBodyLowered0`. That theorem still fails because the existing whole-body `simp only` exceeds maximum recursion depth. A `lowerFuel`/`native_decide` workaround was rejected because `sourceBody0` is noncomputable and Lean cannot synthesize `Decidable`; the generator was restored to its prior lowering proof while retaining per-body checker splitting. `python3 -m py_compile tools/verify_lean.py` and `lake build NLisp.SurfaceChecker` pass. Full `poly_bridge` remains open; the next step is to compose the existing checker-driven `decodeExprLoweringAgreement.checked*` constructor lemmas recursively for each source body. No Termux transfer was performed.
- Added `decodeExprLoweringAgreement.checkedLocalVariable_of_decoded`, an API bridge for the recursive proof: once checked decoding has already established the exact local-variable result, the checker-driven lowering agreement no longer needs separate lexical-name, global-absence, or primitive-absence premises. Added a regression and `#print axioms` audit in `tests/NameLowering.lean`. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` and direct Lean 4.8.0 elaboration of `tests/NameLowering.lean` pass; the audit is `[propext, Quot.sound, Classical.choice]`, inherited from the local lowering theorem. This does not yet synthesize agreement recursively or integrate with generated `sourceBodyLowered`; `poly_bridge` and full T1 remain open. Termux transfer remains deferred.

- Investigated replacing the recursion-heavy generated lowering proof with `ExecutableLowering.lowerFuel`. Direct C export and direct `render_proof` generation work, but invoking the full CLI exceeded 60 seconds in its preflight checks. A bounded standalone Lean 4.8.0 fixture with an explicit identity-function header compiled: simplifying the ordered decoder with lexical/keyword exclusions proves `decodeExprChecked ... = some (.var id)`, and the exact decoded result then proves lowering to the corresponding PolyIR variable. A trial `native_decide` on the whole `Expr` equality fails because `Expr` contains `Float` and has no synthesized `Decidable` equality; this matches the earlier generator failure. This is only a one-leaf fixture: extracting the body node from `readProgramHeaders` and integrating a recursive agreement proof into `sourceBodyLowered` remain open. The full CLI attempt was terminated by its 60-second timeout, so no certificate result was obtained. Termux transfer remains deferred.

- Added `readHeader_poly_body` and `readHeader_plain_body`, which recover the original body node from a successful parse of either supported function-header shape. Added `readProgramHeaders_cons_function_inv` to invert a successful mixed-program parse when its first form is a function, exposing the order-adjusted header row. `.tools/lean-4.8.0/bin/lake build NLisp.ExpansionLowering` and direct elaboration of `tests/ExpansionLowering.lean` pass. The readHeader projection audits report `[propext, Classical.choice, Quot.sound]` through parser support; the list inversion reports `[propext, Quot.sound]`. These lemmas expose parser rows and body nodes but are not yet wired to generated `sourceBodyLowered` or recursive lowering agreement.

- Added `functionProgramHeaders` and `readProgramHeaders_of_readHeaders`. Given a successful `forms.mapM (readHeader fuel)`, the theorem constructs the exact mixed-program result with order-adjusted function rows and an empty globals table. This composes parser results for any finite all-function list. `lake build NLisp.ExpansionLowering` and direct elaboration of `tests/ExpansionLowering.lean` pass; the new theorem audit is `[propext, Quot.sound]`. It gives the all-rows alignment needed to connect original body forms with `decodedHeaders`, but generated row selection and `sourceBodyLowered` integration remain pending.

- Added `checkedMatchOptionNode_of_checkedDecode`, aligning typed-checker and named-decoder `Some` binder IDs and obtaining checked decoder facts for target, `None`, and `Some` children from the parent layout invariant. Migrated the option-match regression to this exact-parent bridge. `lake build NLisp.NamedDecoder` and direct Lean 4.8.0 elaboration of `tests/NameLowering.lean` pass; axiom audit `[propext, Quot.sound, Classical.choice]`. CTest `lean_NameLowering` passed 2/2 (`lean_build` 237.72s, focused test 57.35s); CRLF-aware diff check passes. List matches, arbitrary recursive child construction, whole-body synthesis, and `sourceBodyLowered` remain open. Termux transfer remains deferred.

- Added `checkedMatchListNode_of_checkedDecode`, aligning both `Cons` binder IDs between the typed checker and named decoder and checking the full branch under the two-binder scope. Migrated the list-match regression to the exact-parent bridge, with a `Nil` target, integer empty branch, and head-binder reference. Lean 4.8.0 module build and direct `tests/NameLowering.lean` elaboration pass; axiom audit `[propext, Quot.sound, Classical.choice]`. CTest `lean_NameLowering` passed 2/2 (`lean_build` 237.72s, focused test 57.35s); CRLF-aware diff check passes. General recursive child construction, whole-body synthesis, and `sourceBodyLowered` remain open. Termux transfer remains deferred.

- Tightened `checkedLetManyNode_of_checkedDecode` so recursive builders receive the exact initializer/body results fixed by the parent decoder. Added `decodeExprsLoweringAgreement.checkedSingletonInt_of_checkedDecode` and migrated the nonempty one-binding regression to the exact-parent bridge; it checks an integer initializer outside the new scope and the bound variable inside it. `lake build NLisp.NamedDecoder` and direct Lean 4.8.0 elaboration of `tests/NameLowering.lean` pass. The helper audit is `[propext, Quot.sound, Classical.choice]`; CRLF-aware diff check passes. General expression-list builders, arbitrary nonempty let schedules, exact-parent match proofs, recursive whole-body synthesis, and `sourceBodyLowered` integration remain open. Termux transfer remains deferred.

## T1 lambda callback follow-up (2026-12-11)

Revalidated the current `NLisp.NamedDecoder` module with `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder`; it succeeds. The remaining exact-parent lambda bridge still accepts a caller-supplied primitive agreement callback. An initial inversion attempt by unfolding `checkPrimitive` directly expanded its generated multi-constructor match and produced unusably large equality goals, so this callback cannot safely be removed by naive unfolding. Refactored the checker into a selected-identity-first `primitiveBodyMatches` dispatch without changing its intended cases, then added `checkPrimitive_selected_ids`, which proves that acceptance selects one of the fourteen built-in identities. Extended the `primitive` table to cover those same fourteen typed lambda shapes and added `checkPrimitive_eq_primitive`, which recovers the exact source lambda from an accepted check. Then added `decodeExpr_atom_lambda_readPrimitive` and `readPrimitive_lowering_eq_of_checkPrimitive`; these derive the primitive result and lowering equation from an exact checked decode, so `checkedLambdaNode_of_checkedDecode` no longer takes a caller-supplied primitive-agreement callback. The tests now include a concrete checked integer-add primitive atom. `.tools/lean-4.8.0/bin/lake build NLisp.ExpansionLowering`, `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder`, direct elaboration of `tests/ExpansionLowering.lean`, and direct elaboration of `tests/NameLowering.lean` pass. A saved elaboration audit confirms the three new `NamedDecoder` lemmas report `[propext, Quot.sound, Classical.choice]`; no custom axiom was added. General recursive synthesis for arbitrary source bodies and generated `sourceBodyLowered` integration remain open; Termux transfer remains deferred.

## T1 exact scalar leaf wrappers (2026-12-11)

Added `checkedBoolNode_of_checkedDecode` and `checkedUnitNode_of_checkedDecode`. Each uses exact checked-decoder evidence to expose the raw decoder witness and composes the existing keyword-specific lowering proof. Added concrete exact-decoder regressions for `true` and `unit`, plus axiom audits. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` and direct elaboration of `tests/NameLowering.lean` pass; both new audits report `[propext, Quot.sound, Classical.choice]`. These make two scalar leaf cases uniform for a future recursive agreement builder, but that builder and `sourceBodyLowered` integration remain open.

## T1 mapped-list agreement builder (2026-12-11)

Added `decodeExprsChecked_cons_inv` and the generic `decodeExprsLoweringAgreement.ofCheckedMap`. Given checker acceptance, exact checked decoding, and a per-element checked leaf builder, it constructs agreement for a list mapped from any source-value type. A concrete two-element Bool list regression now uses this builder with `checkedBoolNode_of_checkedDecode`; it replaces the previously manual list recursion for this case and records the generic theorem's axiom audit. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` and direct Lean 4.8.0 elaboration of `tests/NameLowering.lean` pass. This advances recursive synthesis for mapped leaf lists; heterogeneous syntax lists, full recursive body synthesis, and `sourceBodyLowered` integration remain open. Termux transfer remains deferred.

Follow-up: migrated the two-argument application and `begin` regression callbacks from hand-written list-length/cons proofs to `ofCheckedMap`, and supplied exact decoder witnesses to the Bool leaf wrapper in the `begin` case. Direct `.tools/lean-4.8.0/bin/lake env lean tests/NameLowering.lean` passes after the migration. These fixtures now exercise arbitrary list length through the generic proof, though the repository still lacks a single recursive builder that dispatches every `Surface.Expr` constructor automatically.

Added `decodeExprLoweringAgreement.checkedGlobalNode_of_checkedDecode`. It handles both accepted forms of a typed global reference: a direct global atom and a polymorphic explicit type-application list. The latter uses checker shape inversion to prove the type-application dispatch and then composes the exact parent decoder result; the former reuses the checked global-atom bridge. Reworked the existing polymorphic `id` regression to use this arbitrary-node adapter. Lean 4.8.0 `lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` pass. The theorem audit is in the test file; its dependencies are the existing `[propext, Quot.sound, Classical.choice]` machinery. This unifies the global-reference boundary only; it does not complete recursive body synthesis or generated `sourceBodyLowered` integration. Termux remains deferred.

Added exact checked-decoder adapters for typed `Nil` and `None` nodes, then tested them on concrete `Nil Integer` and `None Integer` syntax. The new adapters derive the raw decoder result from `decodeExprChecked`, reuse checker shape inversion for the source annotation, and return the lowering agreement without caller-supplied shape facts. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` and direct `.tools/lean-4.8.0/bin/lake env lean tests/NameLowering.lean` pass. Their audits report `[propext, Quot.sound, Classical.choice]`, inherited from the checked lowering/decoder infrastructure. This closes two exact leaf cases only; full constructor dispatch and `sourceBodyLowered` integration remain open. Termux transfer remains deferred.

The Nil/None adapter proof explicitly substitutes the node shape recovered from the source checker before comparing it with the raw decode projection; both constructor identity and source type annotation are retained. A first test attempt used `decide` for `decodeExprChecked`, which lacks a `Decidable` instance for this recursive function; the regression now derives the exact result from `decodeExpr_list_nil`/`decodeExpr_list_none` and unfolds only the checked wrapper.

Also migrated the concrete `some`, `cons`, `if`, application-function, and nonprimitive lambda-body Bool callbacks to `checkedBoolNode_of_checkedDecode`, consuming the exact child decoder equations already supplied by their parent bridges. Direct `lake env lean tests/NameLowering.lean` succeeds after the migrations. This confirms those parent combinators can use exact leaf adapters end-to-end on nested examples; recursive construction for arbitrary child syntax is still the missing step.

The option- and list-match fixtures now also pass their exact child decoder results to the new `None` and `Nil` adapters instead of unpacking checker shape and type-read evidence by hand. The full `NameLowering.lean` elaboration passes after this change. Together these examples exercise exact leaf adapters through conditionals, constructors, applications, lambdas, and both match forms; they remain examples, not a complete recursive theorem for all source expressions.

## T1 child-fuel adapters and current regression status (2026-12-11)

Added fuel-polymorphic checked-decoder adapters for Boolean, `Nil`, and `None` child expressions. A parent callback can now use the child decoder equation at its inferred fuel instead of needing a fixed `fuel + 1` theorem. The `Nil` and `None` adapters first recover the exact two-node source shape from the checker, then align its agreement with the checked decoder result. Updated mapped-list fixtures to provide the source payload list explicitly, since Lean cannot invert `List.map` to infer that payload list from the checked expression list. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder`, direct `lake env lean tests/NameLowering.lean`, and `ctest --test-dir build -R '^lean_NameLowering$' --output-on-failure` pass; CTest reports 2/2 (`lean_build` 0.74s, `lean_NameLowering` 60.69s). The new adapters still inherit `[propext, Quot.sound, Classical.choice]`. This closes the child-fuel callback issue for the exercised fixtures only; recursive synthesis over every `Surface.Expr` constructor, whole-body synthesis, and `sourceBodyLowered` integration remain open. Termux transfer remains deferred.

Migrated the one-binding `letMany` initializer builder from the singleton-int special case to `ofCheckedMap` over `Int`, using `checkedIntNode_of_checkedDecode` for each initializer. The exact body decoder continues through the bound-local adapter. Direct `lake env lean tests/NameLowering.lean` passes, so the generic mapped-list synthesis now also sits under the parallel-let parent bridge. The test has one initializer; arbitrary initializer expressions and all-source-body synthesis remain open.

Added `checkedGlobalNode_of_checkedDecodeAtFuel` for use from recursive child callbacks. Fuel zero is eliminated by the checker; positive fuel delegates to the arbitrary-node global theorem, covering both direct atoms and explicit type applications. The polymorphic `id` regression now invokes the fuel-polymorphic adapter. Built `NLisp.NamedDecoder`; `ctest --test-dir build -R '^lean_NameLowering$' --output-on-failure` passes 2/2 (`lean_build` 0.72s, `lean_NameLowering` 55.69s). The theorem audit reports `[propext, Quot.sound, Classical.choice]`, inherited from the exact parent/type-application and global-index infrastructure. A first CTest run exposed that `DistinctIds` is an inductive without a `Decidable` instance; the singleton-header test now constructs its proof directly. General recursive synthesis and generated `sourceBodyLowered` integration remain open; Termux stays deferred.

Added a direct-atom regression through the same arbitrary-node/fuel-polymorphic global adapter, complementing the polymorphic type-application fixture. Focused CTest passes again, 2/2 (`lean_build` 0.70s, `lean_NameLowering` 55.58s). This verifies both branches of the newly unified global case; recursive synthesis over the remaining constructors and `sourceBodyLowered` integration remain open.

Added `ExpansionLowering.FunctionBodiesChecked.body_at`, projecting the typed body-check result at any aligned header/signature/body index. A single-function regression obtains `FunctionBodiesChecked` from accepted `checkProgram` evidence and uses the indexed projection to recover its checked body. `lake build NLisp.ExpansionLowering` and direct Lean 4.8.0 elaboration of `tests/ExpansionLowering.lean` pass; the theorem audit reports `[propext, Quot.sound, Classical.choice]` through the existing checker evidence. A subsequent focused CTest attempt did not execute any test: `LastTest.log` contains only start/end markers, no CTest/Lean process remains, and host swap was 3.0 GiB used with 184 KiB free. Treat the CTest result as unavailable, not passed. This creates the checker-evidence projection needed for generated per-body proofs, but those proofs are not yet integrated into `verify_lean.py`, and recursive lowering synthesis remains open. No Termux transfer was made.

- Updated `tools/verify_lean.py` to use one shared fuel (`max(512, syntax_nodes + 1)`) for poly-mode source checking, header reading, and checked decoding. For all-function programs, generated certificates now derive `sourceAllBodiesChecked` from `checkProgram_bodies_checked`, aligned with the exact `sourceRawHeaders` parse result. `python3 -m py_compile tools/verify_lean.py` and CRLF-aware `git diff --check` pass. The attempted focused `poly_bridge` CTest did not produce a test result: the test log has only start/end markers and Lean/CTest processes are absent; memory is at 3.3/3.7 GiB with 3.0 GiB swap nearly full. Do not treat it as passed. This exposes reusable per-body checker evidence to the generator, but it does not yet replace the large `sourceBodyLowered` simplification with recursive agreement proofs; generated-certificate validation remains pending.

- Follow-up verification of the shared-fuel/sourceAllBodiesChecked generator change: Python syntax checks and CRLF-aware diff checks pass. Focused `ctest --test-dir build -R ^poly_bridge$ --output-on-failure` completed after 560.87s with the `lean_build` fixture passing but `poly_bridge` failing: the `polymorphism` and `math_macros` examples were killed with status 137 while checking the pre-existing `VerifiedPolyProgram.program_erasure` declaration; `polymorphic_recursion` timed out at its 180s limit. Thus none of these failures reached the newly generated `sourceAllBodiesChecked` theorem, so the generator proof remains unverified; they are resource/timeout outcomes, not evidence of a theorem error. The independent small smoke attempt also ended status 137 at the same earlier declaration. The test now checks for the generated theorem in each successful certificate.

- Strengthened the `ExpansionLowering` regression to mirror the generated `sourceAllBodiesChecked` proof exactly: it obtains checker evidence from `checkProgram_bodies_checked`, aligns the parsed header list with the independently constructed `sourceRawHeaders`, substitutes that equality, and projects the indexed body check with `FunctionBodiesChecked.body_at`. Direct `.tools/lean-4.8.0/bin/lake env lean tests/ExpansionLowering.lean` passes, including the axiom audit (`[propext, Quot.sound, Classical.choice]` inherited from checker infrastructure); Python syntax and CRLF-aware diff checks pass. This validates the generic evidence-transfer proof shape locally, but not the full generated poly certificate, whose earlier `program_erasure` stage still hits resource limits.

- Independently validated the actual generated `sourceAllBodiesChecked` proof for `examples/polymorphism.nlisp`: rendered a poly proof, extracted only its required generated declarations (signature/body tables, function forms, source checker acceptance, all raw-header parse witnesses, and header-list equality), and ran `.tools/lean-4.8.0/bin/lake env lean /tmp/nlisp-sourceAllBodiesChecked.lean`. Lean 4.8.0 elaboration passed for the 16,066-byte isolated generated file, including `source_lowering_checked` by `native_decide` and the new whole-program-to-indexed-body evidence bridge. This verifies the newly emitted theorem slice; the full poly certificate remains unverified because its earlier `program_erasure` declaration is killed/times out before reaching this slice. The temporary extracted file is under `/tmp`, not part of the repository.

- Extended poly certificate generation to emit `sourceBodyCheckerAccepted{i}` for every function. Each theorem projects exactly the indexed checker result from `sourceAllBodiesChecked`, with explicit header/signature/body indices. Rendered the real `polymorphism.nlisp` certificate and independently compiled an isolated 17,906-byte Lean file containing all four generated per-body projections; Lean 4.8.0 succeeds. Added a `poly_bridge` assertion that the generator emits one such theorem per expected function. `python3 -m py_compile tools/verify_lean.py tests/poly_bridge.py` and CRLF-aware diff checking pass. Full `poly_bridge` still cannot reach these declarations because its earlier `program_erasure` module is resource-bound; the new evidence path is verified in isolation, and `sourceBodyLowered` has not yet been migrated to use it.

- The first isolated compilation of the generated indexed projections exposed an implicit-index metavariable: Lean could not infer the lookup index from `simp` alone. Fixed the generator to pass explicit `(index := i)`, header, signature, and body arguments to `FunctionBodiesChecked.body_at`. Re-rendered the polymorphism certificate, extracted the generated slice including four per-body theorems, and recompiled it successfully with Lean 4.8.0 (17,906 bytes). This verifies each indexed projection rather than only the shared evidence theorem. `poly_bridge` asserts the per-function theorem count; full integration remains open because `sourceBodyLowered` still uses the previous simplification proof and the full certificate hits resource limits earlier.

- Revalidated after the explicit-index fix: the real poly generator now emits shared checker evidence and one indexed projection theorem per function. The extracted `polymorphism.nlisp` slice, including source checker acceptance, raw header parsing/alignment, `sourceAllBodiesChecked`, and all four `sourceBodyCheckerAccepted{i}` proofs, elaborates successfully under Lean 4.8.0. The whole certificate and the conversion from these checker projections into decoder/lowering agreement remain outstanding.

- Added `Surface.elaborateDefinitions_body_at` in `NLisp/PolymorphicSafety.lean`: a successful recursive elaboration now projects, at any `Fin` function-table index, an input body lookup and equality with the elaborated definition's stored source expression. A one-function regression consumes the theorem in `tests/PolymorphicSafety.lean`. `.tools/lean-4.8.0/bin/lake build NLisp.PolymorphicSafety` and direct elaboration of `tests/PolymorphicSafety.lean` pass; the new theorem audit is `[propext, Quot.sound, Classical.choice]` through the existing `elaborateDefinition_expression`/checker machinery. This establishes pointwise source-body preservation without unfolding the entire checked program. It is groundwork for replacing resource-heavy `program_erasure`; the list-level erasure equality and full poly certificate are still open.

- Added `Surface.elaborateDefinitions_body_at` in `NLisp/PolymorphicSafety.lean`: a successful recursive elaboration now projects, at any `Fin` function-table index, an input body lookup and equality with the elaborated definition's stored source expression. A one-function regression consumes the theorem in `tests/PolymorphicSafety.lean`. `.tools/lean-4.8.0/bin/lake build NLisp.PolymorphicSafety` and direct elaboration of `tests/PolymorphicSafety.lean` pass; the new theorem audit is `[propext, Quot.sound, Classical.choice]` through the existing `elaborateDefinition_expression`/checker machinery. This establishes pointwise source-body preservation without unfolding the entire checked program. The list-level erasure equality and full poly certificate are still open.

- Added the program-level wrapper `Surface.elaborateProgram_body_at`. Given exact successful `elaborateProgram = some program` evidence, it exposes the same input-body lookup and stored-expression equality at an index of the dependent `PolyIR.Program`. A generic indexed regression was added alongside the lower-level `elaborateDefinitions_body_at` test. Lean 4.8.0 `lake build NLisp.PolymorphicSafety` and direct `tests/PolymorphicSafety.lean` elaboration pass; its axiom audit is `[propext, Quot.sound, Classical.choice]`. This removes the need for downstream callers to manually unpack the program option. The list-level erasure proof is still open.


- Added `Surface.elaborateProgram_signatures`, deriving the exact signature-table equality from successful program elaboration; Lean 4.8.0 `lake build NLisp.PolymorphicSafety` and direct `tests/PolymorphicSafety.lean` elaboration pass, with the new theorem audited as `[propext, Quot.sound, Classical.choice]`.
- Replaced generated poly `program_erasure`'s large `rfl` reduction with indexed source-body preservation proofs. The exporter now obtains successful program evidence, uses `elaborateProgram_signatures` plus `elaborateProgram_body_at` for every function, and reconstructs erasure pointwise. Generated proof prefixes for one-function and two-function programs compile under Lean 4.8.0; Python syntax and CRLF-aware diff checks pass. An attempted four-function `polymorphism.nlisp` prefix compilation terminated under host memory/swap exhaustion before yielding a result, so full-example integration remains unverified. The earlier full `poly_bridge` resource failure should be retried only when host memory is available.
- Added a `poly_bridge` source-level assertion that every generated function has a corresponding `programBodyEq{i}` theorem, so future full bridge runs check the new proof path is emitted for all functions. `python3 -m py_compile tools/verify_lean.py tests/poly_bridge.py`, generated polymorphism theorem-count check, and CRLF-aware `git diff --check` pass.
- Follow-up on generated `program_erasure` memory use: removed explicit unfolding of the `bodies` list from the simplification step; the generated two-function proof prefix still compiles under Lean 4.8.0. Recompiled a diagnostic prefix for the actual four-function `polymorphism.nlisp` using an explicit axiom for `all_bodies_check`, to isolate source-check computation; Lean was still terminated with status 137. This shows the remaining four-function verification pressure is not solely the generated per-function `native_decide` checks. Python syntax and CRLF-aware diff checks pass; full poly bridge and four-function prefix remain unverified under current host memory/swap pressure (about 3.1/3.7 GiB RAM and 3.0/3.0 GiB swap used).

- Current continuation: `NLisp/Erasure.lean` now contains `Program.erase_eq_eraseDefinitions_of_body_at`, an extensional indexed proof that reduces whole-program erasure equality to signature/body length alignment and pointwise body preservation. The generated poly proof uses it through one `program_body_at` lemma instead of expanding the complete body table. Rechecked `.tools/lean-4.8.0/bin/lake build NLisp.Erasure` (pass), `python3 -m py_compile tools/verify_lean.py tests/poly_bridge.py` (pass), and CRLF-aware `git diff --check` (pass). An end-to-end `polymorphic_recursion.nlisp` verification was started but has not returned or produced a certificate; no verifier/Lean process is visible and host memory is down to about 246 MiB available with swap essentially full. Treat this as pending, not a pass or a confirmed Lean proof failure. The generic erasure lemma is therefore module-verified, while generated-certificate integration and the full T1 lowering-agreement synthesis remain unverified/open; Termux is deferred.
- Fixed a verifier liveness issue found while investigating the pending poly run: `run_lean_command` previously called unbounded `subprocess.run`, so an overloaded Lean invocation could wait indefinitely. It now gives each Lean/lake command a 180-second deadline, launches a fresh process group, and kills/reaps the full group on timeout before returning `UnknownResult`. Added `LeanBridge.test_lean_timeout_kills_descendant_processes`; it passes and proves a child cannot outlive a timed-out invocation. The existing `PolymorphicBridge.test_timeout_kills_verifier_descendants` also passes. `py_compile` and CRLF-aware diff checks pass. The stuck `polymorphic_recursion.nlisp` attempt was manually interrupted after repeated empty polls and no visible verifier/Lean process; it produced no certificate, so generated poly integration is still unverified. The timeout fix makes the next retry bounded but does not resolve T1's recursive lowering theorem or the memory ceiling.
- Added fuel-polymorphic checked-decoder/lowering adapters for unit, integer, float, string, character, and local-variable leaves. They handle arbitrary child fuel, refute the zero-fuel case from checker acceptance, and align the recursive checker agreement with the exact `decodeExprChecked` result. The Float adapter uses exact decoder evidence and does not rely on decidable Float equality. `.tools/lean-4.8.0/bin/lake env lean NLisp/NamedDecoder.lean` exits 0; direct elaboration of `tests/NameLowering.lean` exits 0 and prints all six axiom audits as `[propext, Quot.sound, Classical.choice]`. This fills the scalar/local leaves for a future fuel-recursive agreement builder; automatic constructor dispatch, complete body synthesis, and `sourceBodyLowered` generator integration remain open. The full poly verifier was not retried in this step; Termux remains deferred.
- Retried the two-function `polymorphic_recursion.nlisp` poly certificate using the bounded Lean runner. It exited `Unknown` with code 7 after the 180-second per-command deadline and issued no certificate. The timeout handler now includes the exact command in its diagnostic for the next isolation attempt. The timeout descendant-kill regression still passes; this is a confirmed timeout/resource result, not a Lean proof rejection. Full T1 synthesis and generated poly integration remain open.
- Isolated the preceding poly failure after warming the build cache: full `.tools/lean-4.8.0/bin/lake build` succeeds (87/87 targets). The two-function generated certificate compiles through Part15; Part16 isolates `VerifiedPolyProgram.sourceBodyLowered0`, where `simp only [Named.lower_eq, lowerMany_eq, position, erase, eraseList]` fails at Lean's maximum recursion depth. The generated module diagnostic reports `sorryAx`, so the certificate is rejected and no artifact is issued. This is an elaboration-resource failure in the old one-shot structural simplification, not a failed semantic correspondence. A bounded full retry returns code 7; generated proof-module inspection establishes the exact bottleneck. Replace that one-shot equality with the checker-driven recursive `decodeExprLoweringAgreement` construction before retesting. The verifier now adds the command representation to timeout errors. Termux remains deferred.
- Added `checkedGlobalAtom_of_checkedDecodeAtFuel`, which handles arbitrary recursive fuel and both ordinary and polymorphic inference mode for a checked global atom. It uses exact checked-decoder evidence to exclude literal/keyword decoder branches before applying the global identity agreement. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` and direct elaboration of `tests/NameLowering.lean` both exit 0; its `#print axioms` audit is `[propext, Quot.sound, Classical.choice]`. Together with the earlier six leaf adapters, this makes inferred polymorphic globals available as callback leaves for recursive application agreement. Full recursive dispatch, binder-context distinctness transport, and generated `sourceBodyLowered` integration remain open; the Part16 `simp` failure is unchanged.
- A root `lake build` after that adapter initially exceeded 180 seconds while recompiling the invalidated dependent library; the new `.olean` timestamps showed active progress, not a hang. Resuming with the updated build cache and a 600-second deadline completed successfully. Increased `run_lean_command`'s default bounded deadline from 180 to 600 seconds so first verification after a source change does not reject a progressing whole-library build prematurely; process-group cleanup remains in force. The focused NameLowering elaboration and verifier timeout-descendant test passed immediately before this root build. The generated poly body proof still requires replacement of its recursion-depth-heavy simplifier.
- Added fuel-indexed recursive adapters `checkedApplicationNode_of_checkedDecodeAtFuel` and `checkedConsNode_of_checkedDecodeAtFuel`. They accept parent-fuel checker and exact decoder evidence, then expose the corresponding child-fuel obligations and compose child lowering agreements; zero fuel is discharged from checker failure. This removes a recurring fuel arithmetic/conjunction-unpacking step from a generated recursive proof plan without using an axiom or increasing the admitted source grammar. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` passes after fixing the application builder's nested existential/conjunction projection. This is proof API groundwork only: it has not yet been consumed by `PolyExporter`, and the failing `sourceBodyLowered` synthesis, full T1, and poly bridge remain open.
- Added axiom audits for both new fuel-indexed application/Cons adapters to `tests/NameLowering.lean`; direct Lean 4.8.0 elaboration passes and both print `[propext, Quot.sound, Classical.choice]`. CRLF-aware `git diff --check` reports no whitespace errors. The adapters remain unconsumed by `PolyExporter`, so no end-to-end T1 or poly certificate result is claimed.
- Revalidated the complete Lean library after the fuel-indexed application/Cons adapters: `.tools/lean-4.8.0/bin/lake build` passes all 87 targets, and `ctest --test-dir build -R '^lean_proof_sharing_' --output-on-failure` passes all 25 registered proof-sharing tests (including the full-library fixture, T1/T2/T3 modules, abstract copier transport, and negative suite). This establishes no regressions in the currently registered proof-sharing gates; it does not exercise the outstanding poly source-body lowering proof, which still uses the old recursion-depth-limited simplifier.
- Investigated whether the poly `sourceBodyLowered` failure could be cleared by only raising Lean's recursion limit. The retained generated two-function module already used `maxRecDepth 4096`; compiling a temporary copy with `maxRecDepth 10000` progressed past the former depth threshold but failed with `deep recursion was detected at 'replace'`. Thus this is not a safe/simple option-only remedy: the generated one-shot simplifier must be structurally decomposed into child proofs. No repository proof configuration was changed by this experiment. A first draft of a restricted generic synthesis module was discarded after it failed elaboration; it is not part of the worktree.
- Added `decodeExprChecked_application_shape`: whenever `checkExpr` accepts a surface application and `decodeExprChecked` succeeds on that same node, it derives that the named result has the application constructor. The proof uses the checker's generic application-shape inversion, the production decoder's application equation, and successful child option cases; this directly supplies the missing constructor-shape fact for recursive T1 proof synthesis. `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` passes, and the `NameLowering.lean` axiom audit reports `[propext, Quot.sound, Classical.choice]`. CRLF-aware diff check is clean. Cons/ite/some shape inversion and actual `PolyExporter` use remain open.
- Extended checker-guided decoder-constructor inversion beyond applications with `decodeExprChecked_cons_shape`, `decodeExprChecked_ite_shape`, and `decodeExprChecked_some_shape`. Each takes a successful typed check and exact checked decode for the same node, inverts the source check's node layout, then uses the production decoder equation and successful child option cases to prove the named result has the matching constructor. `lake build NLisp.NamedDecoder` and direct Lean elaboration of `tests/NameLowering.lean` pass; all four shape theorem audits (application, Cons, ite, some) report `[propext, Quot.sound, Classical.choice]`. CRLF-aware diff check passes. These are reusable shape prerequisites, not yet a synthesized whole-body lowering proof; atom-shape inversion and `PolyExporter` integration remain open.
- Added `decodeExprChecked_bool_shape`, deriving the exact named Boolean result from the checker-provided reserved-atom spelling and the decoder's ordered keyword branch. It builds on `checkExpr_bool_shape`, then compares the raw decoder equation with the successful checked-decoder result. Target module build and `tests/NameLowering.lean` elaboration pass; the axiom audit is `[propext, Quot.sound, Classical.choice]`; CRLF-aware diff check passes. This fills Boolean leaves needed by the polymorphic recursion example's conditional, but integer/global/local atom shape and end-to-end body synthesis are still open.
- Investigated the next integer-literal shape case. The checker provides `Lexical.integerLiteral`, and the existing proof establishes disjointness from keywords and float syntax, but a direct proof that `String.startsWith` cannot select the string/character decoder branches needs an additional String/UTF-8 prefix lemma. A scratch proof over `String.mk chars` did not establish that prefix fact, so no unsupported integer theorem was added. The shape-completeness boundary is now explicit: Boolean and composite constructors are covered; numeric atom prefix/order inversion still needs a proven lexical lemma, followed by variable/global identity disjointness.
- `PolyExporter` now emits a candidate `Named.Expr` for each supported source body, proves the production `decodeExprChecked` result equals that candidate by reducing the parsed header body, derives decoder success from that exact shape, and rewrites the generated `sourceBodyLowered` proof to use the candidate. Python syntax checks pass. End-to-end generation and Lean checking of `examples/polymorphic_recursion.nlisp` passes with the new path, including both `sourceBodyNamedShape` and `sourceBodyLowered` theorems. `python3 tests/poly_bridge.py build/nlisp .tools/lean-4.8.0/bin/lake` ran all five tests: the polymorphic-recursion subcase passed, but `polymorphism` was killed with status 137 while reducing a later whole-body decoder shape, and `math_macros` exceeded its 180-second integration timeout. Thus this is verified on the smaller recursive case, not the full poly bridge. Replacing `native_decide` with exact-shape-derived success did not remove the large-body resource limit; nested child-wise derivation remains necessary. `py_compile` passes; full proof-sharing CTest suite was not rerun in this turn. SSH/Termux remains deferred.
- Tested reducing `source_decode_fuel` from its 512 floor to the total input syntax-node count plus one, with the same candidate-shape route. This did not improve `polymorphism` (status 137 at the same body shape) or `math_macros` (status 137 during the first checked-body shape), so the experiment was reverted. The 512 floor remains; evidence continues to point to whole-expression normalization, rather than the fuel numeral, as the resource bottleneck.
- Re-ran `examples/math_macros.nlisp` alone with the restored default 512 fuel and no 180-second integration harness timeout. Lean still terminated with status 137 in `sourceCheckedBody0_shape`, after the source header proofs. This confirms the integration timeout was not the only issue; whole-body candidate decoding itself exceeds the available memory on this example. The generated shape proof needs child-wise decoder equations before `math_macros` can pass.
- Added `decodeExprChecked_of_decodeExpr_aligned`, the forward direction complementing `decodeExprChecked_spec`: a child-wise raw decoder equation plus `letLayoutsAligned` reconstructs the exact checked decoder result. A concrete Boolean regression and its axiom audit are in `tests/NameLowering.lean`; `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` both pass. The audit is `[propext, Quot.sound, Classical.choice]` with no `sorryAx`. This supplies a small API boundary for the still-unimplemented AST-directed child-wise poly proof generator; it does not yet change the poly bridge result.
- Added `decodeExprChecked_int_shape` for literal atoms. Its proof uses the checker-provided integer parse and makes the earlier string/character-prefix exclusions explicit, because the decoder prioritizes those branches. A concrete `"12"` atom regression and its axiom audit are included; the final direct `tests/NameLowering.lean` elaboration passed, and the audit is `[propext, Quot.sound, Classical.choice]` without `sorryAx`. This improves integer-leaf inversion but does not prove those prefix exclusions for arbitrary expression nodes or integrate child-wise lowering synthesis.
- Continued the child-wise generated lowering path. The first end-to-end failure exposed two generator indexing bugs: the root context for every function reused the last function's record, and every `sourceBodyLowered` proof reused the last root theorem name. The generator now stores one root record and theorem name per body. `python3 -m py_compile tools/verify_lean.py` passes, and `examples/polymorphic_recursion.nlisp` now verifies end-to-end under Lean 4.8.0, publishing `/tmp/nlisp-poly-rec-lowering.lean`; that certificate contains the correct root contexts and per-function lowering theorem references. The generated `program_body_at` declaration was also restored to `private` to match the integration check. The subsequent full `poly_bridge` run completed 5 tests in 525.843s: three passed, the four-function `polymorphism` example exceeded its 180s test timeout, and `math_macros` was killed with status 137; the recursion subcase initially failed only the stale source-text assertion, then passed end-to-end on rerun. Thus recursive-body lowering is integrated and verified on the two-function recursive example, while larger examples remain resource-bound and the complete bridge is not green. Termux transfer remains deferred.
- Continued lowering-only diagnosis for `polymorphism.nlisp` after the child-wise decoder split. Restored a public generated `program_body_at` surface so cross-module Lean visibility is preserved, and retained the private form only where that was the repository's prior certificate contract. The generator now restores per-node type-variable and variable-index environments, emits lambda and let binder/identifier evidence, raises Lean recursion and heartbeat limits, raises the child Lean process stack limit, and reduces local-variable sublowering proofs with a direct `rfl` path. Direct `tests/NameLowering.lean` elaboration and `lake build NLisp.NamedDecoder` pass; CRLF-aware diff and Python syntax checks pass. A final end-to-end `polymorphism` verification remains in progress or blocked by shared host memory, and no success artifact is claimed for that example in this entry.
- Retried the generated `polymorphism.nlisp` certificate after splitting runtime-definition matches into one theorem per body and splitting generated Lean declarations one per module. The retry passed the earlier child decoder/lowering stages and reached `VerifiedPolyProgram.lowered_source_matches`, but the process was killed with status 137 in `NlispCertificate.Part214` (1621 bytes). No certificate was published. This confirms the remaining bottleneck has moved to the final whole-runtime-list composition and modular-import chain, not the earlier lambda/let leaf evidence. Direct Lean fixture/build checks and CRLF/Python checks remain passing.
- Retried the final lowering composition with both 16-declaration and one-declaration modular batches. The 16-declaration form reached `VerifiedPolyProgram.lowered_source_matches` in `NlispCertificate.Part29` (1626 bytes) and was killed with status 137; the one-declaration form reached the same theorem in `Part214` (1627 bytes) and was also killed. No certificate was published. The repeated result localizes the unresolved resource boundary to the cumulative modular environment and final runtime-list theorem, while the child-wise lowerer, body fixture, syntax checks, and CRLF diff checks remain implemented.
- Deferred the final generated runtime-list lowering theorem and proceeded on the independent gates. `polymorphic_recursion.nlisp` verifies end-to-end with the child-wise poly path. The proof-sharing CTest selection passes 27/27, `NameLowering.lean` elaborates successfully, CMake builds `nlisp`, and Python/CRLF checks pass. An isolated `math_macros.nlisp` poly retry was later killed with status 137 in `NlispCertificate.Part8` at `VerifiedPolyProgram.program_body_at`; no certificate was published. This keeps the final runtime-list theorem and the `math_macros` body bridge outside the deferred-proof scope while the rest of the implementation remains verified.
- Added a direct `decodeExpr_atom_global_of_facts` regression to `tests/NameLowering.lean`, using a concrete header whose identity resolves to global index 0. Direct Lean elaboration of the complete fixture exits 0, including the new `#print axioms` audit, and `.tools/lean-4.8.0/bin/lake build NLisp.NamedDecoder` completes successfully. Correcting the earlier session interpretation: a tracked full `polymorphism.nlisp` run completed the library build and reached generated proof checking, then returned `Unknown` because Lean exited 137 in `NlispCertificate.Part36` (3298 bytes). That module combined the four per-definition lowering equations with `lowered_source_matches`. `check_lean_modular` now isolates `lowered_source_matches_runtimeN` and `lowered_source_matches` as separate modules. Python syntax and CRLF-aware diff checks pass; the isolated retry has not yet produced a final certificate.

## Poly lower-table composition and end-to-end result (2026-12-12)

Added `NLisp.PolyIR.Program.erase_lookup` so each indexed runtime table entry can be proved directly from the aligned signature and body, without unfolding the entire erased program. The generator now emits a source-definition lookup theorem and a runtime lookup theorem per function, then proves `lowered_source_matches` by list extensionality, small length goals, and the already-proved pointwise lookups. This replaces the memory-heavy simplification of the complete runtime list. The modular checker now reuses a matching `.olean` in its temporary certificate module tree by importing it and rerunning the axiom audit; proof source changes still force elaboration again.

Evidence: `.tools/lean-4.8.0/bin/lake build NLisp.Erasure` passed; the direct generated `polymorphism.nlisp` run compiled and audited all 253 generated theorems, including `lowered_source_matches` (axioms: `[propext, Lean.ofReduceBool, Quot.sound, Classical.choice]`). The normal command `python3 -u tools/verify_lean.py examples/polymorphism.nlisp --mode poly --output /tmp/nlisp-polymorphism-verified.certificate --nlisp build/nlisp --lake .tools/lean-4.8.0/bin/lake` then completed successfully and published the certificate. The output was generated from C export, replayed, checked against the Lean environment, and kernel-checked. This resolves the previously repeated Part46 status-137 boundary for this example. It does not complete the research objective: full interface extraction/composition, arbitrary compatible-environment derivation transport and necessity, general compressed-certificate soundness/size/cost guarantees, and the broader negative/benchmark/documentation matrix remain open. Termux transfer remains deferred.

## T1 external rename transport for sibling copies (2026-12-12)

Extended the ordinary-dispatch copier result to sibling lists with both
captured-hole payloads and explicit external rename targets. The new
`copyManyWithMacros_abstract_external_environments_instantiates` composes the
production `copyManyWithMacros` traversal with a pointwise abstract-copy
commutation lemma; it retains the actual successor-fuel schedule and leaves
the fresh counter unchanged. This complements the single-tree theorem and
the existing hole-only sibling result. Lean 4.8.0
`lake build NLisp.ProofSharing.AbstractCopierTransport` and direct elaboration
of `tests/ProofSharing/AbstractCopierTransport.lean` pass. The axiom audit is
`[propext, Classical.choice, Quot.sound]`. It still assumes
`NeutralCopyTreesSafe`, so the boundary excludes macro-call/special-form
dispatch and binders allocated during the copy; this is not full T1 derivation
transport.

Follow-up: generalized copier output transport to macro-aware syntax with
explicit renames. `MacroNamesNotRenamed` states the dispatch invariant that
registered macro-call heads are protected and cannot be redirected through
the external rename table. The successful-copy theorem
`copyWithMacros_abstract_macroaware_environments_instantiates_of_success`
therefore handles nested macro calls, captured holes, and ordinary external
references in one result. Lean 4.8.0 target build and direct regression
elaboration pass; the axiom audit is `[propext, Quot.sound]`. This remains a
copier success theorem: rule matching, generated binder environments, and
freshness/scope preservation still need to be connected for full derivation
transport.

## T1 macro-aware copier success and semantic step (2026-12-12)

Added `copyWithMacros_macroAware_tree_structure` in `ReferenceTree`. Given
`MacroAwareCopyTreeSafe` and the existing `referenceTreeFuel` bound, it
constructs a successful production copy and a `CopierCopyTree` relation even
when registered macro calls occur recursively in the template. Its macro-call
branch derives the argument-list fuel bound, uses the production
head-preserving macro-call copier lemma, and proves the fresh counter is
unchanged. Built `NLisp.ProofSharing.ReferenceTree` with Lean 4.8.0.

Composed this forward theorem with explicit hole/rename output commutation to
prove `copyWithMacros_abstract_external_environments_macroaware_instantiates`,
without assuming copier success. Then added
`checkStep_parameters_macroAware_instantiation_in_environment` and
`expands_parameters_macroAware_instantiation_in_environment`: a selected
parameterized rule in an arbitrary rule environment now yields an accepted
production checker step and the corresponding `CExpansion.Expands` step even
when its template contains recursively nested registered macro calls. The
module build and direct regression elaboration pass; the semantic-step axiom
audit is `[propext, Quot.sound, Classical.choice]`. The grammar still excludes
dedicated let/lambda/match dispatch, and the result is one expansion step;
generated-binder scope/freshness and finite-chain recoding remain open.

Follow-up: defined `MacroAwareParameterizedExpansionChainInEnvironment` and
proved `expands_macroAware_parameters_finite_chain_in_environment`. Each
macro-aware edge is obtained from the new production `checkStep` bridge, and
abstract endpoint joins compose the concrete semantics with
`CExpansion.Expands.trans`. Lean 4.8.0 module build and direct regression
elaboration pass; axiom audit `[propext, Quot.sound, Classical.choice]`.
This composes nested-macro steps within one rule/binding environment; recoding
the chain across compatible environments and adding generated-binder
transport are still open.


## Rejection-inclusive SharedDAG operation bound (2026-12-12)

Added `verifySharedDAGAuxWithCost_le_globalEnvelope` to bound traversal cost
for both successful and prematurely rejected tables. Every intermediate
verified prefix is bounded by the input certificate endpoint payload. This
proves `checkSharedDAGWithCost_cost_le_quadratic_totalBits_unconditionally`,
with cost at most `2N + 4N²` for combined rule/certificate input size `N` in
the instrumented operation model. Lean 4.8.0 target build and direct test
passed; focused CTest passed 2/2, including `lean_build`. Axiom audit:
`[propext, Quot.sound, Classical.choice]`. The model still excludes the
internal copier work and atom/string comparison bit costs, so a full runtime
complexity guarantee remains open.


## Generated typed scope binding bridge (2026-12-12)

Added `checkTypedGeneratedBindingAtHead_complete` in `Instantiation.lean`.
A generated descriptor admitted by the interface, visible at the use path, is
accepted by the scoped typed-use checker when the typed scope head carries
`instantiateGeneratedToken freshBase offset`. The `Instantiation` module builds
with Lean 4.8.0. An isolated concrete regression with fresh base 4, offset 0,
and actual scope identity 17 elaborates, and direct elaboration of
`tests/ProofSharing/Negative.lean` passes. The axiom audit is `[propext,
Quot.sound]`. The focused CTest was not completed, so no CTest result is
claimed for this change. The bridge still assumes one declared generated
descriptor and a head-position scope; extracting typed scope paths from
arbitrary `let`, `lambda`, and `match` derivations remains open.


## Production generated-binder to typed-scope composition (2026-12-12)

Added `copyPatternWithMacros_atom_environment_typed_scope_reference` in a
separate `GeneratedScopeTransport` module. It starts from a successful actual
`copyPatternWithMacros` run, uses the final rename environment to copy a body
reference, and checks a typed scope containing that emitted binder token. Its
explicit `typedProfile` premise associates the produced token/relative offset
with an interface generated descriptor having matching name/type and a visible
scope path. This leaves interface extraction as a clear upstream obligation
instead of assuming a raw numeric identity. A concrete one-binder regression
uses fresh base 4 and verifies token 17 end to end. Lean 4.8.0 target build and
direct test pass; focused CTest passes 2/2 including `lean_build`. Axiom audit:
`[propext, Quot.sound, Classical.choice]`. Compound patterns, nested scope
paths, shadowing, and whole-derivation typed transport remain open.

Follow-up: `copyPatternWithMacros_materialized_typed_scope_reference` now
derives descriptor membership and offset/name/type/scope agreement from
materialized generated-binding metadata plus source-name alignment. This
removes the earlier per-result `typedProfile` premise. Its remaining local
premise says the selected source-position metadata has the use's type and a
visible scope path; deriving that premise from arbitrary copier derivations is
still open. Added the same concrete one-binder case for this route. Lean
4.8.0 direct elaboration and focused CTest pass; axiom audit remains
`[propext, Quot.sound, Classical.choice]`. The focused axiom audit attributes
`Classical.choice` to `patternBinderStackLookup_token_offset`; the typed
head-scope checker depends only on `[propext, Quot.sound]`. The full
`lake build` succeeds across 88 targets. A full CTest run was started but did
not yield a recoverable final result; the focused 2/2 CTest run remains the
verified CTest evidence.

Follow-up: extended the checked two-case `Cons` regression in
`tests/ProofSharing/RuleTransport.lean` so the shadowing-selected second-case
`ys` binder's copied token, materialized type/scope descriptor, and typed
scoped-use checker are exercised together. At fresh base 4 and offset 3, the
checker accepts the `.list .integer` use at scope path `[1]`. Direct Lean
elaboration passes; focused `lean_proof_sharing_rule_transport` CTest passes
2/2 including `lean_build`. This remains a concrete match-case integration
regression, not a proof for all occurrences in arbitrary derivations.
Added `copyCasesWithMacros_profile_selected_descriptor_typed_use` to
`T1Composition.lean`. It turns the checked schedule's selected descriptor
correspondence into a successful scoped-use check and aligns the expected
generated identity with the copier's fresh base. The concrete two-case test
uses this theorem now. The module build, direct test elaboration, focused
2/2 CTest, and diff check pass; full arbitrary-derivation extraction remains
open.

Follow-up (2026-12-12): added `InstantiationSize.lean` to encode the finite
instantiation data actually referenced by a `BindingInterface`: fresh base,
the concrete identity for each declared external slot, and rigid identities.
`bindingInstantiationBits_at_least_external_slots` proves the finite table
charges at least one bit per external slot; positivity is also proved. The
arbitrary `externalIdentity : Nat → Nat` function cannot itself have a finite
general encoding, so the size theorem explicitly measures only its interface
observations. Lean 4.8.0 module build, direct test elaboration, and focused
CTest pass (2/2 including `lean_build`). Axiom audit for both theorems is
`[propext, Quot.sound, Classical.choice]`, inherited through the imported
interface and certificate-size definitions. Full certificate size integration
and an end-to-end serialization agreement proof remain open.

Follow-up (2026-12-12): added `ReuseCertificateSize.lean`, which composes the
existing shared-DAG bit measure with the complete interface field measure and
the finite instantiation witness measure. It proves the exact break-even
condition against a tree certificate and the converse overhead bound. Module
build, direct Lean test, and focused CTest pass; the break-even theorem audit is
`[propext, Quot.sound, Classical.choice]`. This remains an abstract encoded-bit
model: the current Python-generated Lean source does not serialize these
reuse-data fields, and byte-for-byte wire-format agreement is still open.

Follow-up (2026-12-12): mirrored the Lean `sharedDAGBits` recurrence in the
Python shared-certificate generator. It now records `shared-dag-model-bits`
with each generated shared proof, and the benchmark parser reports that value
beside the actual Lean-source byte counts and shared payload byte counts. A
UTF-8 sample (including a two-byte atom name and every DAG entry constructor)
computes 198 bits in Python and Lean; the Python regression, direct Lean size test, generator/checker bridge
test on `examples/macros.nlisp`, and Python syntax checks pass. Adding a second
full-certificate `by decide` size proof exceeded Lean's 200000-heartbeat limit,
so the large-certificate test checks metadata emission while the numerical
cross-implementation equality remains covered by the compact regression.
This model counts the reconstructed Lean `SharedDAGCertificate` structure; it
does not equal emitted Lean source bytes or include named shared-tree aliases.
Follow-up measurement: reran one shared-DAG benchmark repetition for
`examples/macros.nlisp` after adding explicit rule dependency records to the
checked process-certificate structure. Generation, verification with C
reexecution, and independent verification all succeeded. The generated
certificate is 231432 bytes; proof body is 463648 bits; emitted shared-DAG
payload is 26712 bits; structural Lean/Python model is 23364 bits over 39
entries and four rule dependencies. Generation took 46.233 s, verification
with reexecution 46.421 s, and independent verification 46.281 s. Raw rows and
the generated Lean certificate are saved under
`benchmarks/shared-dag-model-size-macros-2026-12-12/`. This is a single-run,
single-example result, and the structural model does not count named shared
tree aliases.

Integration follow-up (2026-12-12): the shared process certificate now uses
`CheckedSharedExpansion` and carries the generator's `ruleFootprint` in its
`ruleDependencies` field. A Lean Boolean check verifies exact coverage of DAG
macro rows, rejects unused records, validates typed macro name/arity metadata,
and checks source-rule membership. The generator/checker test and the complete
CLI certificate plus independent replay test pass. The wider `BindingInterface`
fields (hole contracts, external/rigid/generated bindings, input/output types)
are not yet emitted in this process-certificate path.

Typed-contract follow-up (2026-12-12): `TypedRuleContractInfo` now derives a
zero-based `HoleContract` list from each dependency's ordered input types and
proves that slots are consecutive from zero and the list preserves the type
sequence. `shared_typed_rule_hole_contracts` shows this information is
recoverable for every checked process-certificate dependency, with macro name
and arity agreement. `ProcessSharedDAGCertificate` build and direct test pass;
the axiom audit is
`[propext, Classical.choice, Quot.sound]`. A concrete per-certificate
instantiation of this universal theorem made `recursive_expansion.nlisp`
generation exceed the 90-second test timeout, so it remains a reusable
library theorem rather than being redundantly emitted in every proof. The
process certificate still carries rule ASTs with the typed contract data;
explicit interface `holeContracts` serialization and binding-use extraction
remain open. After this Lean source change, the full `lean_build` CTest fixture
passed in 138.46s and `lean_proof_sharing_process_shared_certificate` passed;
the complete CLI generation and independent replay test passed afterward in
41.09s.

Interface-size follow-up (2026-12-12): `bindingInterfaceBits_ge_component_count`
proves the encoded interface size is at least the combined number of declared
rule dependencies, hole contracts, external bindings, rigid bindings,
generated-binder descriptors, and input types. The `InterfaceSize` target,
direct test elaboration, and focused CTest passed (2/2 including `lean_build`);
the axiom audit is `[propext, Quot.sound, Classical.choice]`. This is a
structural lower bound only; it does not discharge the complete bit-cost or
serialization requirements in Phase 6/7.

Typed-let follow-up (2026-12-12): `copyBindingsWithMacros_typed_scope_reference_state_valid`
connects a successful production binding copy and its checked allocation
schedule to a name-resolved generated binder, a declared typed interface use,
and a valid generated-head scope under `ScopeCounterStateRelation`. The
relative offset comes from the full schedule, so allocations in initializers
are accounted for. The target build, direct test elaboration, focused CTest
(2/2 including `lean_build`), and CRLF-aware whitespace check passed. Axiom
audit: `[propext, Quot.sound, Classical.choice]`. Automatic extraction of the
typed descriptor/scope path and complete T1 remain open.
The focused regression instantiates one real let binding at fresh base 4,
checks that `x` resolves to generated token 17, and accepts its integer use
with an outer scope identity 12.
`copyBindingsWithMacros_typed_scope_reference_abstracted` further proves the
copied atom abstracts to `.generated offset` for any `BindingCode` whose
realization agrees within the checked schedule's fresh interval; the test
exercises this bounded compatibility condition.

Verification update (2026-12-12): the root Lean build passed all 90 targets,
and the full registered ProofSharing CTest selection passed 28/28 tests in
178.71 seconds. The repository-wide 61-test CTest run is in progress at
`lean_bridge`; its result must be recorded before integration verification is
considered complete.
That first `lean_bridge` execution exposed three stale tests still mocking
`subprocess.run` after the verifier moved to `run_lean_command`/`Popen`, plus a
wrong-version fixture missing the required generated-certificate namespace.
All three tests were updated and their focused rerun passed; a fresh full CTest
run is still required because the active full run loaded the prior test code.

Verification follow-up (2026-12-12): the first repository-wide CTest run ended
with 59/61 passing. The `lean_bridge` failures were from the pre-fix test
process; the two `poly_bridge` examples still exposed a 180-second timeout on
`polymorphism`, a stale expectation that `program_body_at` be `private`, and
an OS kill (status 137) while compiling `math_macros` at
`VerifiedPolyProgram.program_body_at`. The generated theorem is public, so the
test now checks its actual declaration, and the per-example generation and
independent-recheck timeout is 600 seconds. Python syntax and diff checks pass;
the updated complete `poly_bridge` test has not run yet. The successful direct
polymorphism certificate recorded above remains separate evidence and does
not establish that the three-example bridge suite passes.

Resource/remote verification note (2026-12-12): the local host reported
3.7 GiB RAM, 712 MiB available, and 3.0 GiB of 3.0 GiB swap used; the current
session cgroup reports 40 historical OOM kills (the counter is not specific
to this test). A read-only Termux check using the documented key path could
not connect: `/tmp/nlisp_termax_id` is absent and 192.168.40.62:8022 returned
`No route to host`. No Termux memory result or SCP verification is available.
The fresh `lean_bridge` CTest target has now passed 2/2 (including its
`lean_build` fixture) in 922.89 seconds. The earlier `math_macros` status 137
has been cleared in direct and independent verification.

Poly-verifier follow-up (2026-12-12): `program_body_at` generation now uses
one specialized source-body preservation theorem per function plus a finite
index case split. The modular compiler isolates source decoder/lowering
theorems individually, and `Named.lower` for `if` uses its three child proofs
directly instead of a whole-expression `simp`. These changes let
`examples/math_macros.nlisp --mode poly` complete and publish a 266 KiB
certificate after the prior Part8 status 137 and a 600-second Part25 timeout.
The smaller `polymorphic_recursion` example also completes with the new proof
shape. Independent replay of the `math_macros` certificate passed with
`--independent --nlisp NO_SUCH_EXECUTABLE`, confirming that the replay does not
invoke the C expander. Python syntax checks pass. The first updated
`poly_bridge` CTest run reached the third example but was terminated by CTest's
25-minute default timeout. CMake now grants this multi-example test a
60-minute limit. The focused target then passed 2/2, including `lean_build`,
in 2342.39 seconds; all three examples completed generation and independent
replay. The repository-wide 61-test CTest run is now in progress.

Full integration verification (2026-12-12): the repository-wide CTest run
passed 61/61 in 3382.50 seconds. Within it, `lean_build` passed, `lean_bridge`
passed in 613.60 seconds, and the three-example `poly_bridge` passed in
2347.90 seconds. All registered Lean model and ProofSharing tests passed,
including negative certificates, interface/instantiation/reuse size bounds,
generated scope transport, and the typed copier transport. The C runtime
examples and rejection checks also passed. This verifies the local repository
state with Lean 4.8.0; Termux remains unverified because the device route and
documented private-key file were unavailable.

## T1 let binder source-position transport (2026-12-12)

- Added `patternBinderCopyLookup_profiled_token_offset_index`, which returns
  the copied binder's exact source-list index together with the sparse
  generated offset selected by name lookup. Added
  `copyBindingsWithMacros_atom_environment_generated_lookup_index` to carry
  that index through successful production copying and the checked let
  schedule. This is the missing positional bridge needed to join copied
  binders to same-order materialized typed metadata when initializer copies
  consume fresh counters. A sparse-offset regression (`[0, 3]`) verifies that
  lookup of the second binder returns index 1 and its offset. Lean 4.8.0
  `RuleTransport` build and direct `RuleTransport.lean` elaboration pass;
  `git diff --check` is clean. The bridge is not yet consumed by the typed
  let-scope theorem; deriving the type/scope facts from extracted metadata and
  closing whole-derivation T1 remain open.
- Added `materializedCheckedLet_columns_match` and its pointwise form
  `materializedCheckedLet_descriptor_at_index`. They prove that checked let
  materialization preserves schedule offsets and extracted name/type/scope
  metadata at the same descriptor index. A one-binder regression confirms
  both columns for the existing `x : Integer` let example. The
  `GeneratedScopeTransport` module build and direct regression elaboration
  pass under Lean 4.8.0. The next step is to combine the indexed copier lookup
  with the pointwise descriptor result to remove the caller-supplied
  `typedProfile` from the let typed-use theorem.
- Closed that step for the typed-reference theorem: new
  `copyBindingsWithMacros_materialized_typed_profile` constructs the
  descriptor membership/offset/name/type/scope profile from the indexed copy
  lookup and materialized columns. The caller supplies only the selected
  metadata item's occurrence-specific type and visibility fact. New
  `copyBindingsWithMacros_materialized_typed_scope_reference_state_valid`
  composes this profile with reference copying and scope-counter validity.
  A concrete one-binder let regression exercises the full wrapper. The new
  profile and wrapper axiom audits are `[propext, Classical.choice,
  Quot.sound]`. Lean 4.8.0 module build, direct test elaboration, and focused
  CTest passed (2/2 including `lean_build`, 75.29s); `git diff --check` is
  clean. Deriving the selected metadata's type and visibility from an
  arbitrary whole typed derivation, then composing all derivation constructors
  for T1, remain open.
- Re-ran the focused generated-scope CTest after adding the materialized
  typed-profile wrapper regression: 2/2 passed, including the cached
  `lean_build` fixture (5.23s total). The direct Lean test's new wrapper audit
  also reports `[propext, Classical.choice, Quot.sound]`.
- Added `typedNameEntryMetadataAtVar`: given the typed occurrence's context
  aligned with the interpreted ordered C name entries, it proves that
  metadata at the occurrence's de Bruijn index has exactly the occurrence's
  type. The metadata-to-entry type correspondence and lexical visibility
  remain explicit; this theorem isolates context-derived type evidence from
  source-path evidence. A one-entry regression passes, and the theorem's axiom
  audit is `[propext]`. The `GeneratedScopeTransport` CTest passed 2/2 after
  this addition (including rebuilt `lean_build`, 77.48s); direct elaboration
  and diff checks pass.
- Added `WitnessedTypedOccurrenceResolution.entry_type`, deriving the selected
  C entry's interpreted type from its witnessed de Bruijn selection and the
  explicit equation identifying the annotation scope with
  `CNameResolution.scope`. A one-entry witnessed regression elaborates, and
  its axiom audit reports `[propext]`. The focused CTest completed
  successfully: 2/2 tests, including `lean_build` (149.89s total). This
  confirms the type side of the witness-to-metadata bridge; source-path
  correspondence is still not represented by the typed derivation and remains
  an explicit premise. Whole-derivation T1 is open.
- Retried the documented Termux SSH check for remote `free -h`, Lean, and Lake
  versions. It could not connect: `/tmp/nlisp_termax_id` is absent in this
  environment and `192.168.40.62:8022` returns `No route to host`, including
  when retried outside the sandbox. Thus local CTest evidence remains valid,
  but the required device memory/toolchain verification and any device-side
  build are still unverified. No transfer was performed.
- Added `Named.letParts_get?_source_row`. For any successful `letParts` parse,
  the nth identity and initializer select a single nth source binding row, and
  the row's binder parses to that identity. A two-row regression checks index
  1 selects the second source binder and initializer. Lean 4.8.0 built
  `NLisp.NamedDecoder`, and direct `tests/NameLowering.lean` elaboration passed.
  The axiom audit is `[propext, Quot.sound]`. This establishes source-row
  positional identity for let extraction; the typed type/path correspondence
  and whole-derivation T1 still need composition.
- Composed successful typed `readBindings` output with that source-row theorem
  as `Named.readBindings_get?_source_row`. At a selected index it returns the
  original binder/type syntax row, the parsed binder identity, and the selected
  typed `(identity, type)` parameter row. A two-binding regression uses fuel 3
  and confirms index 1 returns the second `Integer` binder row. The
  `NLisp.NamedDecoder` build and direct `NameLowering.lean` elaboration pass;
  axiom audit remains `[propext, Quot.sound]`. This connects checked type
  output to the positional source row, but does not yet prove the raw type node
  parses to the selected type or establish lexical path visibility.
- Added `ExpansionLowering.readBindings_row_inv`, the one-row induction step
  for that missing type relation. A successful row parse now returns its raw
  binder and type nodes, exact binder identity, `readType` result, and recursive
  tail parse with both output columns in order. A second-row `Integer` example
  applies the lemma to the residual parse of a two-row let. The
  `NLisp.ExpansionLowering` build and direct `NameLowering.lean` elaboration
  pass; its axiom audit is `[propext, Quot.sound]`. Arbitrary-index iteration
  of this row lemma and path visibility remain open.
- Completed the arbitrary-index iteration as
  `ExpansionLowering.readBindings_get?_typed_row`. For a selected parameter
  and initializer at index `i`, it returns the exact source binding row,
  binder identity, and raw type node parsed to the selected type. The premise
  uses fuel `fuel + i + 1`, accounting for one reader-fuel unit per preceding
  row. A two-row regression proves index 1 selects the second binder and its
  source type parses as `Integer`. `lake build NLisp.ExpansionLowering` and
  direct `NameLowering.lean` elaboration pass; the axiom audit is
  `[propext, Quot.sound]`. Connecting this parser's fuel-indexed type to the
  generated-interface metadata reader and proving path visibility remain.
- The reader join is a real type-domain boundary: `ExpansionLowering.readType`
  returns `Surface.Ty` (including indexed type variables and n-ary function
  types), while generated let metadata uses
  `MacroContractPreservation.readType`, which returns `TypedExpansion.Ty`
  (binary function arrows and no type-variable constructor). They are not
  definitionally equal and cannot be joined by rewriting. The next type step
  needs an explicit partial translation for closed runtime types plus a
  theorem relating both readers on erased source rows; polymorphic variables
  must remain outside that translation unless the typed calculus is extended.
- Added `surfaceTyToTyped?`, then extended the atomic built-in reader lemma to
  recursive `sourceType_macroTypeReader_agree` and
  `sourceTypes_macroTypeReader_agree`. The theorems cover closed List, Option,
  n-ary Function and arbitrary type-list reads, preserving fuel decrease and
  erasing only binding-walk annotations. Type variables still fail conversion.
  List/Option/Function/list regressions and axiom audits pass with
  `[propext, Classical.choice, Quot.sound]` and no `sorryAx`. `lake build
  NLisp.ProofSharing.TypeReaderAgreement`, direct fixture elaboration, and the
  focused registered CTest pass. The full aggregate build attempt was
  terminated at 70/91 targets (exit 143). Connecting arbitrary let-row types,
  deriving path visibility, and complete T1 remain open.
- Continued after the Copilot structural proof rewrite: added
  `readBindings_get?_typeReaders_agree`, connecting any selected successful
  closed-type `readBindings` row to the exact raw source type node and both
  type readers. Atomic/List/Option/Function/type-list cases, type-variable
  rejection, and an `x : Integer` row regression pass. The recursive reader
  and row-join axiom audits report `[propext, Classical.choice, Quot.sound]`;
  no `sorry` or `admit` occurs in the module or fixture. Focused module build,
  direct fixture elaboration, focused CTest (1/1), and CRLF-aware diff check
  pass. Generated-interface metadata joining, lexical path visibility, and
  full T1 composition remain open.
- Added `TypedLetMetadataAgreement.extractLetBindingMetadata_single_row_type_agree`:
  for one source binding row, `extractLetBindingMetadata` consumes the same
  erased type node proved by the fuel-indexed checker reader, and the extracted
  `TypedExpansion.Ty` equals `surfaceTyToTyped?` of the source type. The
  `x : Integer` regression and direct fixture pass; audit is
  `[propext, Classical.choice, Quot.sound]`. `lake build
  NLisp.ProofSharing.TypedLetMetadataAgreement` and the existing focused
  type-reader CTest pass. Generalizing the extractor connection to arbitrary
  indexed rows and proving occurrence-path visibility are still required
  before this can discharge the general T1 metadata premise.
