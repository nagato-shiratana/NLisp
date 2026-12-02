# GPT6 handoff: generalize typed C macro simulation

## Current verified boundary

The following modules build successfully:

- `NLisp/MacroReferenceModel.lean`
- `NLisp/MacroContractPreservation.lean`
- `NLisp/MacroStepSimulation.lean`
- `tests/MacroContractPreservation.lean`

The explicit integer-hole/duplication/fresh-binder subset has these verified
connections:

1. `matchRule` success is packaged by `RootExpansionEvidence`.
2. `SupportedTemplate.shapeCorresponds` ignores hole occurrence tokens and
   atom origins while preserving hole names, literal tokens, and template
   shape. Literal tokens and the `addDup` `+` token are constrained because
   copying preserves them.
3. `copyWithMacros_hole_occurrence_corresponds` handles token 1/2 occurrences.
4. `output_corresponds_of_template_copy` derives output correspondence from a
   copy certificate and a typed output tree.
5. `CTypedStep.ofRoot_withTemplateCertificate` constructs a typed C step.
6. `CTypedTrace.moreCertified` composes certified steps into a finite trace.
   `CTypedStep.ofRoot_withTemplateEvidence` now generates the root's copy
   certificate directly from recursive template evidence, while retaining the
   typed-output interpretation and semantic contract obligations.
7. `copyWithMacros_hole_occurrence_corresponds_fuel` handles arbitrary positive
   fuel, origin, fresh counter, and occurrence token for a named hole.
8. `templateListCertificate_of_leafEvidence` generates a list certificate for
   literal/hole leaves, and `matchRule_to_leafSupportedCopies` carries that
   evidence through a successful match and successful list copy. The test suite
   exercises a concrete literal-plus-hole match template through this bridge,
   including a token-distinct hole matched by `shapeCorresponds`. This bridge
   still proves the canonical supported-copy result; it does not establish that
   copying the original C template produces that result.
9. `copyWithMacros_literal_fuel` gives the exact copy result for a literal
   atom at arbitrary positive fuel, origin, and fresh counter, assuming its
   name is not a hole. A macro-named atom is copied literally because macro
   dispatch applies to list heads, not standalone atoms.
10. `SupportedTemplateCopyEvidence` is inductive over literal, hole, neutral
    nested-list, and `addDup` evidence. The recursive bundle generates both
    copy specifications and dispatch-neutrality facts;
    `templateListCertificate_of_recursiveEvidence` and
    `matchRule_to_recursiveTemplateCertificate` lift it to list and
    successful-match certificates.
    The executable `classifySupportedTemplate` recursively chooses a hole
    when the matched hole environment resolves an atom, otherwise a literal,
    and rejects counter-unsafe list heads. Its soundness theorem
    generates shape correspondence and copy evidence for every accepted raw
    tree. `CTypedStep.ofRoot_withClassifiedTemplate` consumes that output and
    connects copying the original matched tree to the supported copy at the
    root's actual symbolic fuel.
    `classifySupportedTemplate_addDup` verifies that the duplicate-hole raw
    template is generated as a literal `+` plus two `x` holes whenever `+` is
    neither a macro nor a hole name. `classifySupportedTemplate_addDup_copySpec`
    lifts the classifier's evidence to an all-fuel copy specification for
    that generated nested-list representation.
11. `copyWithMacros_literal_shapeCorresponds` and
    `copyWithMacros_hole_shapeCorresponds` prove exact raw atom copy results
    for arbitrary positive fuel when a C atom corresponds to a supported
    literal or hole. `copyManyWithMacros_leafShape_corresponds` lifts these
    through a list of literal/hole leaves, and
    `copyWithMacros_neutral_leafList_shape_corresponds` proves that a successful
    raw neutral list copy equals its supported copy at the stated fuel bound.
12. `counterNeutralListHead_of_shapeCorresponds` transports neutral dispatch
    safety across corresponding list shapes. The mutual recursive theorem
    `copyWithMacros_shapeCorresponds_of_evidence` now handles arbitrary nested
    raw lists for literal/hole/list evidence, and
    `copyWithMacros_shapeCorresponds_from_evidence` derives the neutrality
    premise from evidence. The recursive raw shape-copy theorem now also
    handles `addDup` evidence, including arbitrary raw occurrence tokens for
    its two named holes. Its low-fuel case uses the general list-copy fuel
    lower bound.
13. `copyManyWithMacros_leafShape_corresponds` now accepts any fuel above the
    list-length bound, and `templateCopyCorresponds_addDup_symbolicFuel` proves
    the canonical duplicate-hole template correspondence for every fuel at
    least 5, arbitrary origin/fresh counters, any hole environment containing
    the named capture, and macro sets that do not contain `+`, provided `+` is
    not substituted as a hole. It does not assert success when the copy
    operation rejects.
14. `copyManyWithMacros_requires_fuel` proves the general lower bound
    `trees.length + 1 ≤ fuel` from any successful list-copy result. It is
    independent of template shape and can discharge the low-fuel rejection
    side of `addDup` evidence without unfolding each small fuel case.
15. `classifySupportedTemplate_complete` is complete for the recursive
    `SupportedTemplateCopyEvidence` grammar: every corresponding raw tree is
    accepted and mapped to a supported shape, including token-distinct hole
    occurrences and `addDup`. `matchRule_to_classifiedTemplate_of_evidence`
    connects that generated evidence to a successful rule match, provided the
    matched template has recursive supported evidence and a shape witness.
16. `CTypedStep.ofRoot_withEvidenceAndShape` consumes a root certificate and
    recursive template evidence, generates the raw-template classification,
    and proves its supported copy agrees with the C root output at the actual
    fuel, origin, and fresh counter. It still takes the typed output,
    duplication, and fresh-scope obligations explicitly.
17. Machine-edge witnesses now require the typed step's input/output trees to
    equal the source/target C machine trees. `CTypedMachineTrace.toCTypedTrace`
    forgets counters without losing the steps, and
    `CTypedTransitionAdapter.produce_typed_expansion` derives both a
    tree-level `CTypedTrace` and `Expands` from any finite `CTrace` plus such
    an adapter. The machine trace now indexes both endpoint states, so the
    resulting typed trace ends at the actual C trace endpoint.
18. `stepAtStructural_progressed_expands` proves every successful structural
    C step is represented by `Expands`, including recursive steps in list
    children. `CTrace.toExpands` lifts this to every finite C trace, and
    `run_completed_expands` proves the result of every completed reference
    model run is an `Expands` result for the full rule set.
19. `run_completed_cTrace` reconstructs a finite machine trace from every
    completed `run`; `CTypedTransitionAdapter.produce_typed_completed_run`
    then yields a typed trace ending at that exact output, provided the adapter
    discharges the per-edge typed and semantic obligations.
20. `run_fuelExhausted_cTrace` reconstructs the successful prefix and proves
    that exhaustion ends at fuel 0 with a redex still present.
21. `run_failed_cTrace` reconstructs the successful prefix and identifies the
    exact state where the structural step fails.
22. `RunOutcomeEvidence` and `run_hasOutcomeEvidence` package the three
    terminal cases into one proof-facing result: completed with `Expands`,
    fuel exhaustion with a remaining redex at fuel 0, or failure at its exact
    stopping state.
23. `classifySupportedTemplate_of_counterNeutralTree` generates classifier
    output, shape correspondence, and recursive copy evidence for every C
    `CounterNeutralTree`. `matchRule_to_classifiedTemplate_of_counterNeutralTree`
    and `matchRule_to_counterNeutralTemplateCopySpec` connect that producer to
    successful matches and generate an all-fuel copy specification without a
    caller-supplied template witness. Macro-headed and special-form roots are
    still outside this classifier's own `CounterNeutralTree` premise.
24. `CTypedStep.ofRoot_withCounterNeutralTemplate` now uses that producer to
    construct a typed C step directly from a root certificate and a
    `CounterNeutralTree` proof. It generates the supported template, recursive
    copy evidence, and copied output internally; the typed output relation,
    duplicated-hole condition, and fresh-scope boundary remain explicit
    semantic premises.
25. `templateListCertificate_of_specs_of_fuelBound` and
    `templateListCertificate_of_recursiveEvidence_of_fuelBound` generate list
    certificates for any symbolic fuel above the list-length bound, rather
    than fixing the certificate to exactly `length + 1`. This supports later
    proofs that derive sufficient fuel from successful C copies.
26. `copyManyWithMacros_shapeCorresponds_of_evidence` lifts recursive tree
    evidence to arbitrary successful list copies at their exact symbolic fuel.
    `classifySupportedTemplates_of_counterNeutralTrees` automatically builds
    argument evidence, and `matchRule_to_macroCallCopyEvidence` handles a
    successful match whose template is a literal macro-headed call when its
    arguments are counter-neutral. It uses the C root-call decomposition and
    proves the copied output equals the generated supported output. Nested
    macro-headed arguments and special-form roots remain unhandled.
27. `CTypedStep.ofRoot_withMacroCallTemplate` connects that macro-call copy
    result to a typed C step. It derives the argument templates from
    `CounterNeutralTrees`, uses the root certificate's successful copy, and
    passes the generated output to the typed-output relation. Duplication and
    fresh-scope obligations remain semantic premises.
28. `RecursiveMacroCopyEvidence` and `RecursiveMacroCopyListEvidence` define
   a mutually recursive grammar that permits literal macro calls at any depth,
   with recursively evidenced arguments. `classifyRecursiveMacroCopy` and
   `classifyRecursiveMacroCopies` implement the corresponding dispatch-aware
   classifier, including neutral-list checks for non-macro calls. Their
   termination measures compile. A soundness theorem connecting classifier
   success to this evidence grammar, and copy correspondence for the new
   grammar, are still outstanding.
29. `classifyRecursiveMacroCopy_of_macroCall` proves that the classifier's
   macro-call branch returns the literal-head template whenever its argument
   list classifier succeeds and the macro/head guards hold. This isolates and
   verifies the dispatch-precedence case; recursive evidence generation from
   arbitrary classifier output is still unproved.
30. `counterNeutralListHead_false_of_macroHead` makes the dispatch conflict
   explicit: a known macro head is never counter-neutral. The companion
   `classifyRecursiveMacroCopy_macroCall_guard` proves the boolean branch
   condition from the evidence guards. Both compile with the module; the
   neutral-list classifier soundness case can use these facts once recursive
   shape preservation is established.
31. The recursive evidence constructors now carry explicit raw/template shape
   correspondence, and `RecursiveMacroCopyEvidence.shapeCorresponds` plus
   `RecursiveMacroCopyListEvidence.shapeCorresponds` expose those witnesses.
   This supplies the structural fact needed to transfer neutral-head checks
   between raw trees and generated templates. The recursive classifier
   completeness proof and copy theorem remain outstanding.
32. `counterNeutralListHead_macroGuard_false_of_evidence` derives from
   template head safety plus shape correspondence that any raw atom head in a
   neutral list is not a known macro. This gives the key contradiction needed
   to rule out the classifier's macro-call branch in the neutral-list evidence
   case.
33. `counterNeutralListHead_dispatchGuard_false_of_evidence` packages that
   result as the exact boolean guard used by `classifyRecursiveMacroCopy`,
   incorporating the matched-hole check. This removes the dispatch split from
   the neutral-list induction case.
34. The mutual theorems `RecursiveMacroCopyEvidence.classifies` and
   `RecursiveMacroCopyListEvidence.classifies` now prove that every derivation
   in the recursive evidence grammar is accepted by the corresponding
   executable classifier and yields its indexed template. The proof handles
   the neutral-list/macro-call dispatch split using the guard contradiction.
   The converse classifier-soundness theorem and automatic evidence generation
   from arbitrary classifier output remain to be proved.
35. `RecursiveMacroCopyEvidence.copyCorresponds` and
   `RecursiveMacroCopyListEvidence.copyCorresponds` now prove exact symbolic
   fuel correspondence for arbitrary recursive evidence, including nested
   literal macro calls. Neutral lists use raw dispatch-safety transfer and C
   list-copy decomposition; macro calls use C root-call decomposition. This
   closes copy correctness conditional on an evidence derivation, but does not
   yet automatically derive evidence from classifier output or from all
   `matchRule` results.
36. `classifyRecursiveMacroCopy_neutralList_of_children` packages the neutral
   list branch in both directions locally: from a classified/evidenced child
   list and head safety, it produces the parent classifier result and parent
   recursive evidence. It covers empty lists, nested-list heads, and atom heads
   after excluding known macros through the dispatch guard. The full theorem
   that derives child evidence from classifier success is still open.
37. `classifyRecursiveMacroCopy_macroCall_of_children` similarly returns the
   macro-call classifier result and its `RecursiveMacroCopyEvidence` together
   from classified/evidenced arguments plus the known-macro and non-hole
   guards. Both list-root cases now have reusable evidence-producing lemmas;
   atom lookup cases and induction over arbitrary classifier output remain.
38. `classifyRecursiveMacroCopy_atom_sound` proves the leaf cases of the
   converse direction: every accepted atom is exactly its lookup-selected
   hole or literal, with matching shape and evidence. Together with the two
   list-root construction lemmas above, all individual classifier branches
   now have evidence-producing facts when their recursive list results are
   already evidenced. The missing step is a mutual induction that establishes
   those child list results from classifier success alone.
39. `matchRule_to_recursiveMacroCallCopyEvidence` connects an actual successful
   matcher result for a literal macro call to the recursive evidence path. Given
   evidence for its possibly nested arguments, it derives their classifier
   result, preserves their shape, and relates every successful root copy to the
   supported macro-call output at symbolic fuel. This extends the previous
   counter-neutral-arguments theorem; generation of the argument evidence from
   raw classifier success is still required for full automation.
40. `CTypedStep.ofRoot_withRecursiveMacroCallEvidence` now constructs a typed
   step for a root macro call with recursively evidenced (possibly nested)
   arguments. It derives exact copy correspondence from the root certificate
   and feeds the resulting supported tree into typed-output correspondence;
   typed output semantics, duplicated-hole behavior, and fresh-binder boundary
   remain explicit premises.
41. The full `lake build NLisp` target succeeds with the recursive macro-call
    evidence and typed-step adapter integrated. An attempted mutual converse
    theorem from classifier success to recursive evidence did not elaborate:
    the theorem-level mutual recursion needs explicit well-founded evidence for
    the tree/list cross-calls, and the first implementation also had an invalid
    branch parse. That experimental block was removed; the checked module is
    back to its prior compiling state. Local branch constructors and leaf
    soundness remain available, but automatic evidence generation is open.
42. A follow-up converse proof confirmed that recursion is asymmetric: the
    macro-call tree branch recurses on its argument tail, while the neutral-list
    fallback recurses on the full list. The theorem needs the same paired
    measures as the classifier (`recursiveMacroTreeMeasure` and
    `recursiveMacroTreesMeasure`) and explicit cross-measure decrease proofs.
    Classifier acceptance must also be split on the counter-neutral boolean
    before extracting a list template. The failed proof was removed, and the
    focused module build succeeds in the restored state.
43. `CTypedTransitionAdapter.produce_typed_expansion_withRelatedEnd` now
    returns the final related typed machine state together with the typed trace
    and `Expands`, so a proof can continue from the end of a finite C prefix.
    `produce_typed_completed_run_withRelatedEnd` carries the same result
    through a completed reference-model run and preserves the actual terminal
    C state. Its remaining fuel is intentionally left as the run's actual
    endpoint: a completed run can stop with positive fuel once no redex remains.
44. `produce_typed_fuelExhausted_run_withRelatedEnd` carries the typed endpoint
    relation through a fuel-exhausted run and retains the proved invariant that
    the final state has fuel 0 and a remaining redex. Completed and exhausted
    runs now both preserve stateful typed-simulation endpoints.
45. `classifyRecursiveMacroCopy_recursiveEvidence` and its list companion now
    prove the converse direction: every successful recursive classifier result
    constructs the indexed evidence, including nested literal macro calls. The
    mutual proof uses the classifier's paired tree/list measures and extracts
    output constructors by splitting on dispatch guards and the classifier's
    returned template.
46. `CTypedStep.ofRoot_withClassifiedRecursiveMacroCall` consumes that result
    directly for a successful root certificate. Given a successful argument
    classifier result, it constructs recursive evidence and delegates symbolic
    fuel copy correspondence to the existing recursive copy theorem; callers
    no longer provide an evidence derivation for nested macro-call arguments.
47. `CTypedStep.ofRoot_withFreshLambdaEvidence` connects the existing C lambda
    binder-freshening evidence to a typed root step. Explicit alignment fields
    ensure its fuel, origin, incoming fresh counter, hole environment, empty
    rename environment, lambda template, copied output, and final counter are
    the same as the root expansion certificate before the lambda's fresh-scope
    boundary is used by `CTypedStep`.
48. `CTypedAnyStep` and `CTypedAnyTrace` allow every edge to carry its own
    macro argument/result types. `CTypedAnyTransitionAdapter` produces this
    heterogeneous trace from a finite `CTrace` while preserving the endpoint
    state relation and the corresponding `TransitionTrace` of Lean machine
    states. The trace still requires an edge producer to discharge typing,
    output correspondence, duplication, and scope obligations.
49. `CTypedAnyTransitionAdapter.produce_typed_completed_run_withRelatedEnd`
    carries the heterogeneous result through a completed run, retaining the
    actual terminal C state, its related typed machine state, and the `Expands`
    derivation, plus the count-indexed Lean state-transition trace.
50. `CTypedStep.ofRoot_withClassifiedRecursiveTemplate` generalizes the typed
    root constructor from macro-call-only classification to any template
    accepted by `classifyRecursiveMacroCopy`. It builds the recursive evidence
    from classifier success, uses the exact symbolic-fuel copy theorem against
    `RootExpansionEvidence.copied`, and feeds the resulting supported output to
    the typed correspondence premise. Special-form templates remain outside
    this classifier's accepted grammar.
51. The heterogeneous trace producer now returns its Lean `TransitionTrace`
    instead of discarding the generated Lean edges. The completed-run theorem
    retains the C execution count so the Lean trace proves the same number of
    transitions as the source C trace.
52. `CTypedFreshLambdaEvidence.ofRoot` now derives the lambda branch's accepted
    copy from a successful root expansion and its explicit four-part template
    shape. `CTypedStep.ofRoot_withClassifiedLambdaTemplate` packages that
    evidence's fresh-binder boundary into a typed root step. Parameter-name
    decoding/distinctness, lambda dispatch guards, and the embedding/fresh-scope
    facts are still supplied explicitly; general special-form output typing is
    not yet generated automatically.
53. The heterogeneous adapter now lifts `fuelExhausted` and `failed` runs as
     well as completed runs. For fuel exhaustion, it returns the typed trace
     for the successful prefix, relates the endpoint at fuel zero, and retains
     the remaining-redex fact. For failure, it returns the typed successful
     prefix and relates it to the exact state where structural stepping fails.
     Edge typing and semantic obligations still come from the adapter.
54. `stepAtStructural_progressed_rootLocated` extracts a
    `RootExpansionEvidence` from any successful structural step and records
    the surrounding list position using `RootLocatedStep`/`RootLocatedItems`.
    `CStep.rootLocated` applies this to every finite-trace edge, including a
    rewrite found below the input's root. `RootLocatedStep.exists_root` also
    projects the successful root copy certificate. Root match/copy evidence
    and its location are derived from the C step; typed contract,
    correspondence, duplication, and scope evidence are still needed to
    construct `CTypedStep`.
55. `CStep.rootCertificate` now projects the located result to an existential
    root input/output and successful `RootExpansionEvidence` for any structural
    C edge. This is the direct edge-level input for a future typed producer;
    it does not itself provide the typed contract or lift typed correspondence
    through the recorded context.
56. `RecursiveMacroCopyEvidence.preservesCounter` and its list companion prove
    `final = fresh` for every successful copy in the recursive classifier
    grammar, for arbitrary symbolic fuel. The proof follows neutral-list and
    literal macro-call decompositions. `RootExpansionEvidence.classifiedRecursiveTemplate_preservesFresh`
    applies this to a classified successful root expansion. Lambda/let/match
    binder branches remain outside this grammar and may advance the counter.
57. `RootExpansionEvidence.classifiedRecursiveTemplate_cStep` combines that
    counter theorem with the root C-step certificate. A successful root copy
    accepted by the recursive classifier yields a `CStep` whose fresh counter
    is the original counter, while fuel decreases by one.
58. `CTypedStep.ofProgressed_withClassifiedRecursiveTemplate` now derives
    `RootExpansionEvidence` internally from a successful `tryRoot` result,
    then generates the recursive copy evidence and typed root boundary. The
    caller still supplies the classifier result, typed output interpretation,
    duplicate-hole condition, and binder-scope evidence. This covers root
    expansions in the recursive grammar; structural child contexts and special
    binder forms remain open.
59. `CTypedLocatedMachineEdgeWitness` and `CTypedLocatedTransitionAdapter`
    now express the missing nested-step boundary. Each edge retains its
    `CStep` and `RootLocatedStep` for the whole C trees, a root-level
    `CTypedStep` whose input/output are explicitly tied to the located root
    subtrees, and separately typed whole machine endpoints plus a Lean edge.
    `produce_typed_cTrace` lifts such witnesses over any finite `CTrace`, and
    `produce_typed_expansion` also returns `Expands` for the C endpoints. An
    adapter still has to generate the root contract, context-sensitive whole
    state typings, and Lean edge; the location proof does not establish those
    semantic obligations by itself.
60. The located edge witness now carries the actual
    `RootExpansionEvidence` indexed by the C source counters, root subtrees,
    and target counter. Its typed root boundary is required to agree on the
    root origin, fuel, fresh/final counters, rule, input/output, template, and
    hole environment. This ties the local typed contract to a successful copy
    certificate, rather than accepting an unrelated root-level typed step.
61. `RootLocatedStep.rootPackage` selects a root subtree pair and
    `RootExpansionEvidence` directly from that location proof.
    `CTypedLocatedMachineEdgeWitness.rootSelectionMatches` requires its
    package to equal this selected package, anchoring the typed root contract
    in the structural edge's located proof.
62. `CTypedLocatedTransitionAdapter.ofRootProducer` now builds the structural
    adapter from a root interpretation callback. It derives `RootLocatedStep`
    and the selected root package from each `CStep`, then assembles the
    located edge witness. The callback still supplies the root's typed
    contract and whole-state Lean interpretation, but callers no longer
    reconstruct the C location, root evidence, or their alignment by hand.
63. `CTypedStep.ofRoot_withSuccessfulRecursiveClassification` now takes the
    classifier's successful `isSome` result and extracts the generated
    `SupportedTemplate` internally. It then generates recursive copy evidence
    at the root's actual symbolic fuel and counters. The caller still supplies
    typed output correspondence, duplicate-hole semantics, and binder scope;
    roots rejected by the recursive classifier remain outside this constructor.
64. `CTypedLocatedTransitionAdapter.ofRecursiveRootProducer` combines that
    successful-classification constructor with `RootLocatedStep.rootPackage`.
    For a C edge whose located root is accepted by the recursive classifier,
    it generates the typed root boundary and all root-field alignment facts,
    then packages the caller's whole-state relation and Lean edge. Thus the
    heterogeneous trace producer can consume generated edges for this subset;
    classification completeness and the semantic callback obligations remain.
65. `CTypedLocatedTransitionAdapter.ofFreshLambdaRootProducer` is the parallel
    path for fresh-lambda roots. It generates lambda copy acceptance and
    `FreshBinderBoundary` from the located root certificate through
    `CTypedFreshLambdaEvidence.ofRoot`, then constructs the typed root edge.
    Parameter decoding/distinctness, embedding, fresh-scope validity, typed
    output interpretation, and whole-state Lean semantics remain explicit.
66. `classifyRecursiveMacroCopy_addDup` classifies the concrete duplicate-hole
    template when `+` is neither a macro nor a hole and `x` resolves in the
    hole environment. `SupportedTemplate.addDup_recursiveCopySpec` then uses
    the generated recursive evidence to prove output correspondence and
    `final = fresh` for arbitrary successful symbolic-fuel copies. The old
    fixed-fuel `addDup` certificate remains useful as a concrete example, but
    is no longer the only route for this template shape.
67. `matchRule_to_recursiveAddDupEvidence` connects an arbitrary successful
    `matchRule` result, provided its raw template has the duplicate-hole shape,
    to the recursive classifier result and generated recursive copy evidence.
    The same macro-dispatch and hole-lookup guards are explicit premises.
68. `CTypedStep.ofRoot_withClassifiedAddDup` now derives that duplicate-hole
    classification directly from a successful root certificate and constructs
    the typed boundary using the symbolic-fuel recursive copy proof. Typed
    output correspondence, duplicate-hole semantics, and binder scope remain
    explicit semantic premises.
69. `CTypedStep.ofRoot_withTypedIntegerAddDup` specializes this route to the
    typed integer `+` contract. A successful typed read of the captured hole
    and an equation for the contract output derive both the duplicated-hole
    condition and the generated copied-tree correspondence at symbolic origin
    and counters. Scope embedding and fresh-binding evidence remain explicit.
70. Scope boundaries now distinguish `noFreshBinder embedding` from
    `freshBinder boundary`. The typed integer `addDup` constructor uses only
    the former, while lambda-root evidence uses the latter. The recursive
    located-root producer accepts either boundary, and one-step/trace safety
    states preservation through the chosen embedding. Full `lake build NLisp`
    passes after this generalization.
71. The current source now includes the mutual converse theorem
    `classifyRecursiveMacroCopy_recursiveEvidence` (and its list companion),
    despite older notes above describing it as open. The mutual copy theorems
    already cover every derivation in this grammar at any symbolic fuel for
    which copying succeeds. New `RecursiveMacroCopyEvidence.copyResult` and
    `RecursiveMacroCopyListEvidence.copyResult` pair supported-output
    correspondence with counter preservation at that same fuel. The
    classified recursive root constructor consumes this paired result.
    This grammar still excludes special binder-sensitive `let` and `match`
    forms; lambda remains handled by its separate fresh-binder evidence path.
    Full `lake build NLisp` passes.
72. `classifyRecursiveMacroCopy_iff_evidence` and its list counterpart expose
    classifier/evidence equivalence in both directions. Thus every successful
    classifier result has generated recursive evidence, and every derivation
    in this recursive grammar is exactly accepted by the classifier. This
    closes the classifier-output-to-copy-evidence bridge for that grammar;
    binder-sensitive special forms and typed contract interpretation remain
    separate.
73. `TypedIntegerTemplateEvidence` recursively models integer captures and
    nested binary `+` templates. Its `supportedCopy_readTyped` theorem derives
    a successful typed read of every generated output tree. The new
    `CTypedStep.ofRoot_withTypedIntegerTemplateEvidence` connects this to the
    classifier-generated symbolic-fuel root copy and derives
    `typedCorresponds` for the C output from the typed contract's output
    equation. This covers nested integer arithmetic templates; the typed
    contract equation, duplicate-hole condition, and scope boundary remain
    explicit inputs. Full `lake build NLisp` passes.
74. `classifyTypedIntegerTemplate` is now a recursive checker over the integer
    expression output fragment. For a hole it consults the matched C hole and
    typed reader; for a literal `+` list it recursively checks both operands
    and returns the corresponding `MacroExpr` together with evidence. The
    `CTypedStep.ofRoot_withClassifiedTypedIntegerTemplate` constructor consumes
    that generated dependent result, avoiding hand construction of its
    recursive evidence. The contract output equation, duplicated-hole
    condition, and scope boundary are still required. Full `lake build NLisp`
    passes.
75. The typed reader and integer-template evidence now also cover binary `-`
    and `*` alongside `+`. Generated expression templates may nest any of
    these operations over typed captured holes; `supportedCopy_readTyped`
    proves their copied trees decode to the corresponding `MacroExpr`. Full
    `lake build NLisp` passes with the expanded reader.
76. The typed reader now also recognizes integer comparisons `<`, `<=`, `>`,
    `>=`, and `integer=` with boolean results. `TypedBooleanTemplateEvidence`
    proves generated comparison copies decode to their corresponding boolean
    `MacroExpr`, using the integer-template evidence for both operands.
    `classifyTypedBooleanTemplate` generates the boolean expression and
    evidence, and `CTypedStep.ofRoot_withClassifiedTypedBooleanTemplate`
    derives root output correspondence from the contract equation. Full
    `lake build NLisp` passes.
77. Boolean template evidence now composes recursively through unary `not`
    and binary `boolean=` in addition to integer comparisons. The checker
    generates nested boolean expressions and the read theorem verifies their
    copied trees. The classified boolean root constructor consumes this
    evidence and derives output correspondence from the typed contract's
    equation. Full `lake build NLisp` passes.
78. Floating-point output support now covers nested `float+`, `float-`,
    `float*`, and `float/` templates over captured typed floating holes.
    `classifyTypedFloatingTemplate` generates the expression evidence,
    `supportedCopy_readTyped` validates copied output, and the classified
    floating root constructor derives `typedCorresponds` from the macro
    contract output equation. Full `lake build NLisp` passes.
79. String output support now covers nested `string-append` templates over
    captured typed string holes. `classifyTypedStringTemplate` generates the
    expression evidence, `supportedCopy_readTyped` verifies the generated
    output, and `CTypedStep.ofRoot_withClassifiedTypedStringTemplate` derives
    output correspondence at the symbolic root copy using the contract output
    equation. Full `lake build NLisp` passes.
80. String comparison is now a boolean output fragment: `string=` templates
    recursively classify both operands with the string checker, and their
    copied trees decode to `Primitive.stringEq`. The classified string-equality
    root constructor derives output correspondence from the typed contract
    equation. Full `lake build NLisp` passes.
81. Character comparison now follows the same generated typed-evidence path:
    `character=` reads typed character operands, `classifyTypedCharacterEqualityTemplate`
    builds the `Primitive.charEq` expression from captured character holes, and
    `supportedCopy_readTyped` plus the classified root constructor prove the
    copied boolean output corresponds to the typed macro step. Full
    `lake build NLisp` passes.
82. Added `TypedHoleTemplateEvidence` and `classifyTypedHoleTemplate` as a
    type-generic path for macros whose output is a captured argument. The
    evidence works for any runtime `MacroTy` represented in the typed hole
    environment; its copy/read theorem supports the copied output, and
    `CTypedStep.ofRoot_withClassifiedTypedHoleTemplate` derives root output
    correspondence from the contract output equation. The focused
    `NLisp.MacroContractPreservation` target builds successfully.
83. `RootExpansionEvidence.classifiedRecursiveTemplate_copyResult` now states
    the symbolic-fuel copy theorem directly at the root boundary: every
    successful copy with a generated recursive classification equals the
    supported copy and preserves the fresh counter, for arbitrary `fuel`,
    `origin`, and `fresh`. The existing root fresh-counter theorem now projects
    from this paired result. Full `lake build NLisp` passes.
84. Added typed output support for `float=` over recursively classified
    floating templates. `TypedFloatingEqualityTemplateEvidence` composes with
    the existing floating arithmetic evidence; its classifier and
    `supportedCopy_readTyped` theorem produce a boolean interpretation, and
    the classified root constructor derives the C output correspondence from
    the typed contract equation. Full `lake build NLisp` passes.
85. Added the four floating-point ordering comparisons `float<`, `float<=`,
    `float>`, and `float>=` to the typed reader and generated output evidence.
    `TypedFloatingOrderTemplateEvidence` recursively classifies floating
    operands, proves copied trees read back as their boolean expressions, and
    feeds the classified root-step constructor. Full `lake build NLisp` passes.
86. Added `to-float` as a typed floating output template over recursively
    classified integer operands. The reader recognizes the unary form,
    `TypedFloatingTemplateEvidence` and its classifier build the conversion
    expression, and the copy/read theorem validates the copied result. Full
    `lake build NLisp` passes.
87. Added `GeneratedTypedTemplateEvidence` and
    `classifyGeneratedTypedTemplate` to dispatch automatically across the
    existing hole, integer, boolean, floating, string, character, and equality
    template evidence families. Its `supportedCopy_readTyped` theorem recovers
    a typed reader result for every generated case. The new
    `CTypedStep.ofRoot_withGeneratedTypedTemplate` combines this with the
    arbitrary-fuel recursive root copy theorem. Callers still establish that
    the generated expression is the contract output and supply the duplication
    and scope-boundary obligations; this does not cover let/match templates or
    make arbitrary C traces self-typing. Full `lake build NLisp` passes.
88. Added `copyWithMacros_let_decomposition` on the C copier side. Under the
    ordinary-let dispatch conditions and a successful copy, it extracts the
    exact `copyBindings` result (including the extended rename environment and
    intermediate fresh counter), the body copy in that environment, and the
    reconstructed output tree. This creates a binder-aware bridge point for
    the next let typing evidence; it does not yet interpret let outputs as
    `MacroExpr` or add match-case evidence. Focused `lake build NLisp.CMacroCopy`
    and full `lake build NLisp` pass.
89. Added `CTypedStep.ofRootWithTypedReader`, which packages a direct
    `readTyped environment output = some ...` equation into output
    correspondence and reuses the existing root/scope-boundary constructor.
    An attempted in-place `let` case in `readTyped` was removed because it
    disrupted existing equation simplifications. The constructor is therefore
    a reusable interface, not new let parsing or let evidence. Focused and
    full `lake build NLisp` both pass after the change.
90. Added a separate `readTypedSingleLet` reader for exactly one ordinary
    binding. It reads the initializer under the original typed hole environment
    and the body under a fresh variable plus lifted outer entries. Its
    `typedSingleLetCorresponds` relation and `CTypedStep.ofRootWithSingleLetReader`
    connect a successful read to root-step output correspondence. This is not
    recursive/multiple-binding let evidence and the caller still supplies the
    typed contract equality, duplication condition, and scope boundary.
    Focused and full `lake build NLisp` both pass.
91. Generalized the binder reader with recursive `readTypedLetBindings` and
    `readTypedLet`. Binding initializers are interpreted left to right under
    the environment extended by previous bindings; the body is interpreted
    under all local variables, and the result is a nested lambda-application
    expression. `typedLetCorresponds`, its reader theorem, and
    `CTypedStep.ofRootWithLetReader` connect a successful arbitrary finite
    binding-list read to root-step correspondence. The contract equality,
    duplicated-hole evidence, and scope boundary remain caller obligations;
    this does not generate evidence from arbitrary templates or cover match.
    Focused `lake build NLisp.MacroContractPreservation` passes.
92. Added `readTypedLetBindings_cons`, the compositional one-binding
    equation for let reading. Its premises separately expose annotation
    decoding, initializer reading in the current environment, and recursive
    tail reading in the extended environment; its conclusion constructs the
    nested lambda application. This provides the induction step needed to
    build typed evidence for a binding list. Focused
    `lake build NLisp.MacroContractPreservation` passes.
93. Added `readTypedOutput` and the single `typedOutputCorresponds` relation,
    which first accepts core-reader outputs and then falls back to ordinary
    let outputs. `CTypedStep.ofRootWithOutputReader` constructs a root step
    under this fixed relation, so a trace can compose ordinary and let output
    steps without changing its correspondence predicate. This still requires
    each root's typed contract, output-reader equation, duplication witness,
    and scope boundary; it does not yet automatically produce arbitrary C
    edges. Focused `lake build NLisp.MacroContractPreservation` passes.
94. Made `readTypedOutput` mutually recursive with its binding-list reader.
    Nested let initializers and let bodies are now read recursively, with a
    structural size measure checked by Lean. The reader still delegates
    non-let expression forms to the core reader, so a let nested under an
    arithmetic operand is outside this extension. The focused preservation
    module builds successfully.
95. Extended `readTypedOutput` to recurse through unary `not` and `to-float`
    forms, integer `+`, `-`, `*`, and integer comparisons `<`, `<=`, `>`, `>=`.
    These forms can now contain let expressions in their immediate operands;
    the core reader remains the fallback for other builtins. Focused
    `lake build NLisp.MacroContractPreservation` passes.
96. Extended the recursive output reader across the remaining builtin names
    recorded in `CBindingWalk`: integer equality/quotient/remainder, boolean
    equality, floating arithmetic/order/equality, string equality/append, and
    character equality, plus unary `float-truncate`. Operand types and option
    results follow `TypedExpansion.Primitive.type`. Focused
    `lake build NLisp.MacroContractPreservation` passes.
97. Added `classifyGeneratedTypedCopyOutput` to derive output-tree, type, and
    typed-expression evidence directly from a successful `supportedCopy` and
    `readTypedOutput`, with a specification theorem exposing both equations.
    `CTypedStep.ofRoot_withClassifiedTypedCopyOutput` then connects the
    existing recursive template classification and generated typed template
    evidence to the root step, eliminating a separate hand-supplied reader
    result for templates in the generated typed grammar. The caller still
    supplies the typed contract, equality to the generated output, duplicated
    hole condition, and scope boundary; unsupported generated forms still
    fail classification. Focused and full `lake build NLisp` both pass.
98. Extended the mutual recursive `readTypedOutput` reader to recognize
    four-element `if` forms as typed `Expr.ite` nodes. The condition must read
    as boolean and both branches must have the same inferred type. All three
    positions use the recursive output reader, so nested `if`, arithmetic, and
    finite `let` outputs work inside each other. This feeds the existing
    `classifyGeneratedTypedCopyOutput` path for copied supported templates;
    it does not prove the special-form C copy cases. A direct Lean compilation
    of the changed module and full `lake build NLisp` both pass.
99. Extended `readTypedOutput` for the canonical two-branch C `match` shapes:
    `Nil`/`Cons` over typed lists and `None`/`Some` over typed options. The
    reader infers the scrutinee type, checks the branch result types agree,
    and reads branch bodies in environments with pattern variables at the
    indices used by `Expr.matchList` and `Expr.matchOption`. This lets the
    general output-reader constructor interpret such an already-copied root
    output. It does not generate the C-side match-copy/fresh-pattern evidence,
    which is still needed to combine this reader with recursive template
    classification. A direct Lean compilation and full `lake build NLisp` pass.
100. Generalized `readType` to the ground types and constructors accepted by
     `ExpansionLowering.readType`: Boolean, Integer, Unit, Float, String,
     Character, nested List/Option, and curried Function types. The recursive
     output reader now interprets explicitly typed `Nil`, `None`, `Some`, and
     `Cons` expressions, checking element and tail types before constructing
     the typed list/option nodes. This enables those constructors inside
     conditional, let, and match outputs; it does not add type variables or
     prove their special-form C copy behavior. Direct Lean compilation and
     full `lake build NLisp` pass.
101. Extended the core `readTyped` atom case with the C literal spellings for
     booleans, unit, integers, binary64 floats, strings, and characters, using
     the existing `Lexical` decoders and `Expr.floatBits`. Since
     `readTypedOutput` delegates atoms and ordinary builtin trees to this
     reader, typed output classification can now interpret literal-bearing
     arithmetic and other supported builtin expressions without adding those
     literals to the hole environment. Direct Lean compilation and full
     `lake build NLisp` pass.
102. Added `CTypedLocatedReadableRootData` and
     `CTypedLocatedTransitionAdapter.ofReadableOutputRootProducer`. For each
     structurally located C edge, this constructor builds its typed root step
     from the actual copied root output using `readTypedOutput`, then aligns
     the root certificate fields and constructs the machine-edge witness.
     Unlike the recursive-template adapter, it does not require a successful
     supported-template classifier or a supported-copy output equation, so
     readable `if`, let, literal, list/option, and canonical match outputs can
     enter a trace. The producer still supplies the typed contract, reader
     equation, contract/output equality, duplicate-hole condition, scope
     boundary, and typed state/edge relation. Focused and full
     `lake build NLisp` pass.

Do not claim that this proves the whole C expander correct.

## Next implementation order

1. Extend recursive classification/evidence generation to all supported
   special forms and derive typed output interpretations for every generated
   output tree. Integer `addDup` now has a generated output-interpretation
   path. The current recursive converse covers literal/hole atoms,
   neutral lists, nested literal macro calls, and the guarded duplicate-hole
   shape. Lambda has a separate fresh-binder path; let/match C-copy evidence
   remains open. Typed output reading now includes finite let, conditionals,
   and canonical list/option match shapes. The generic
   `CounterNeutralTree` producer remains available for dispatch-neutral
   subtrees.
2. Reduce the semantic provider obligations in
   `CTypedLocatedTransitionAdapter.ofReadableOutputRootProducer`, especially
   deriving typed contracts, output reads, and scope/duplication conditions
   from macro definitions and state relations. The constructor now builds
   root certificates and edge alignment from each located C step. Both
   fixed-signature and heterogeneous finite-trace conversions yield a typed
   trace and `Expands` once their per-edge semantic producers are supplied.
3. Connect these terminal-state certificates to exporter JSON evidence. Keep
   the bridge status comparison (`completed`, `fuel-exhausted`, `failed`)
   separate from typed simulation.

## Completion criteria

- No `output_corresponds` or template-copy fact is silently assumed for the
  supported grammar.
- The `addDup` proof works for symbolic origin/fresh and arbitrary successful
  symbolic fuel, and its evidence is generated by the recursive producer.
- A finite supported C trace produces a `CTypedTrace` and an `Expands` proof.
- A concrete two-step trace test exercises the producer end to end.
- Tests cover token-distinct duplicate holes, fresh binders, and a two-step
  trace.
- The result document explicitly preserves the boundary between this subset
  and the unproved general C expander.

## Verification

103. Added `copyWithMacros_literal_fuel_renames`: symbolic fuel literal-copy
     correspondence now covers arbitrary initial rename environments when
     the literal's name is not mapped. The recursive `copyCorresponds`
     theorem still assumes an empty rename environment; generalizing it needs
     a recursive no-shadowing condition on every source atom and propagation
     of that condition through both tree and list evidence.
104. Added proof-only folds `treeAtomNames` / `treeListAtomNames` and the
     `NamesAvoidRenames` invariant, plus the tail restriction lemma. These
     definitions and the restriction lemma compile; the invariant can now be
     propagated by membership when generalizing recursive copy correspondence.
105. Generalized the mutual recursive `copyCorresponds` proof to
     `copyCorresponds_renames` for arbitrary symbolic fuel and arbitrary
     initial rename environments, under `NamesAvoidRenames` for all source
     atom names. Added the matching rename-aware hole copier lemma; the old
     empty-rename theorem remains as a corollary. `lake build
     NLisp.MacroContractPreservation` succeeds.
106. Added `matchRule_to_classifiedRecursiveCopyEvidence`. From one successful
     `matchRule`, macro names, and a successful recursive-classifier flag, it
     selects the template, creates its recursive evidence, and proves copy
     correspondence plus fresh-counter preservation for all symbolic fuels
     and non-shadowing rename maps. It
     is conditional on the current recursive classifier succeeding; dedicated
     C forms such as lambda/let/match still need evidence constructors before
     the all-template/all-matchRule requirement is met.
107. Added the combined `copyResult_renames` theorem for arbitrary symbolic
     fuel and non-shadowing rename environments. The classified `matchRule`
     producer now consumes this result directly; `lake build
     NLisp.MacroContractPreservation` succeeds.
108. Proved recursive-classifier completeness for `CounterNeutralTree` and
     added `matchRule_to_counterNeutralRecursiveCopyEvidence`. Thus successful
     matches returning any counter-neutral nested tree now get template,
     recursive evidence, copy correspondence, and counter preservation
     automatically. The general successful-classifier theorem already handles
     macro-call evidence when supplied; automatic dispatch evidence for nested
     macro calls and dedicated lambda/let/match forms remains open. Module
     build succeeds.
109. Added `RecursiveMacroCopySource`, a source-side dispatch relation for
     neutral lists and recognized macro calls, plus
     `classifyRecursiveMacroCopy_of_source` and
     `matchRule_to_recursiveCopySourceEvidence`. Nested macro-call/neutral
     trees now generate template and copy evidence recursively from dispatch
     evidence; lambda/let/match remain outside this relation. Module build
     succeeds.
110. Added `CTypedStep.ofRoot_withSourceReadableOutput`. Given source dispatch
     evidence, a successful typed output read, and the rule's typed contract /
     duplication / scope obligations, it chooses the template and recursive
     copy evidence itself, then proves the actual root output corresponds to
     the typed output. Added the executable `deriveRecursiveMacroCopySource`
     and `ofRoot_withDerivedSourceReadableOutput`, so the dispatch evidence is
     now generated from the C root and checked for success instead of being
     passed by hand. Module build succeeds.
111. Added `matchRule_to_derivedRecursiveCopyEvidence`: after one successful
     match, a successful dispatch-checker result now yields the selected
     template, recursive copy evidence, and arbitrary-fuel/non-shadowing copy
     correctness without requiring a source proof or template from the caller.
     Module build succeeds.
112. Made `RecursiveMacroCopySource` / `RecursiveMacroCopySources` data-valued
     inductives (`Type`) and proved `deriveSucceeds` in both directions of the
     source/tree mutual structure: any source dispatch derivation guarantees
     the executable `Option` checker succeeds. This establishes soundness of
     the generated dispatch check relative to the source relation. The checker
     completeness converse for every recursively classified template is still
     open, as are dedicated lambda/let/match source constructors and arbitrary
     C-trace typing. `lake build NLisp.MacroContractPreservation` succeeds.
113. Proved `RecursiveMacroCopyEvidence.sourceNonempty` and its list analogue,
     then added `classifyRecursiveMacroCopy_checker_complete` and
     `classifyRecursiveMacroCopies_checker_complete`. Every tree/list template
     accepted by the current recursive classifier is therefore accepted by
     the executable source dispatch checker. This closes checker completeness
     for the classifier's current neutral-list/literal-macro-call fragment;
     it does not extend that fragment to dedicated lambda/let/match dispatch.
     `lake build NLisp.MacroContractPreservation` succeeds.
114. Added `copyWithMacros_lambda_parameters_valid`: an accepted ordinary
     lambda copy now proves that `parameterNames` succeeds and the names are
     distinct. Added `CTypedFreshLambdaEvidence.ofRoot_derivingParameters`,
     which reads the successful root copy and derives these facts internally;
     callers no longer supply parsed parameter names or their distinctness
     proof. The caller still supplies the lambda template split and typed
     scope/fresh-binder facts, and this constructor does not cover let/match or
     arbitrary C traces. Module build succeeds.
115. Added `copyWithMacros_let_bindings_valid` and
     `copyWithMacros_let_derived_decomposition`. From one successful ordinary
     let copy, Lean now derives the parsed binding names, their distinctness,
     and the exact `copyBindings`/body phase results used by the existing let
     decomposition theorem. This removes those parser/distinctness witnesses
     from the let-copy boundary. It does not yet construct typed scope evidence
     for let or cover match/arbitrary C traces. Module build succeeds.
116. Added `CTypedMatchCasesCopyEvidence.ofRoot` for dedicated multi-case match
     templates. From a successful root copy and explicit match-dispatch guard
     facts, it obtains the scrutinee copy, post-scrutinee counter, complete
     case-scan result, and output shape from
     `copyWithMacros_match_cases_parts`. It covers the non-macro, non-hole
     `match` head and at least two case rows; one-case and hole-headed variants
     were completed in later entries, while typed branch/scope interpretation
     remains a separate obligation. Module build succeeds.
117. Generalized `CTypedMatchCasesCopyEvidence` to retain the case-row list and
     added `ofRoot_singleCase`. Both ordinary one-case default matches and
     multi-case matches now extract the same scrutinee/copyCases/output-shape
     package from root evidence when the match head is neither a macro nor a
     substitution hole. Hole-headed variants are covered in later entries;
     typed branch/scope proofs remain open. Module build succeeds.
118. Generalized the evidence guard to `not a macro head OR a substitution
     hole head`, matching C dispatcher precedence, and added
     `CTypedMatchCasesCopyEvidence.ofRoot_headHole`. A successful root copy of
     a multi-case match is now decomposed even when the literal `match` head
     is captured as a hole; the copy still preserves that head because the
     dedicated form runs before ordinary substitution. One-case hole-headed
     forms are covered in the next entry; typed branch/scope evidence remains
     open. Module build succeeds.
119. Added `CTypedMatchCasesCopyEvidence.ofRoot_singleCaseHeadHole`, completing
     the same root-derived scrutinee/case-scan package for one-case match forms
     whose `match` head is a substitution hole. The constructor extracts the
     replacement fact from `lookup` and uses the dedicated-dispatch precedence
     theorem. All one-/multi-case head-hole/nonmacro copy decomposition paths
     now have constructors; interpreting branches and proving scope/contract
     conditions are still open. Module build succeeds.
120. Added `copyWithMacros_let_hole_bindings_valid` and
     `copyWithMacros_let_hole_derived_decomposition`. A successful let copy
     with a `let` substitution hole now proves binding-name parsing and
     distinctness and yields the exact dedicated binding/body phase results,
     using special-form precedence. This complements the non-hole let
     decomposition, but typed let-scope generation and arbitrary let traces
     remain open. Module build succeeds.
121. Added `readTypedOutput_exists`, `chooseReadTypedOutput`, and
     `CTypedLocatedReadableRootDataAuto` in `MacroStepSimulation.lean`, plus
     `CTypedLocatedTransitionAdapter.ofReadableOutputRootProducerAuto`. A
     provider now states only that the actual C root output is readable; the
     result type, typed expression, and exact reader equation are selected and
     proved internally before using the existing located-edge adapter. Typed
     contract/output equality, scope conditions, and related target-state/
     Lean-edge semantics remain provider obligations. At this point the
     `CTypedStep` record still requires a duplicate-hole certificate. Focused
     `lake build NLisp.MacroStepSimulation` succeeds.
122. Generalized `CTypedStep.duplicatedHole` to an `Option` and added
     `ofRootWithScopeBoundaryOptional` / `ofRootWithOutputReaderOptional`.
     Existing constructors preserve their prior behavior by storing
     `some evidence`; the readable-output root data and adapters now accept
     `none`, so a typed C edge no longer needs to duplicate a macro hole just
     to enter `CTypedTrace`. The optional certificate remains inspectable via
     `c_step_duplicated_hole_corresponds` when present. Focused builds of
     `NLisp.MacroContractPreservation` and `NLisp.MacroStepSimulation` succeed.
123. Simplified `CTypedLocatedReadableRootDataAuto` for non-binding edges to
     take a scope embedding instead of a per-edge `CTypedScopeBoundary`; the
     adapter now constructs `.noFreshBinder` itself. Binder-introducing edges
     continue through the dedicated fresh-binder producer. Focused
     `lake build NLisp.MacroStepSimulation` succeeds.
124. Added `CTypedLocatedReadableRootDataStateAuto` and
     `ofReadableOutputRootStateProducerAuto`. This producer fixes the Lean
     target state's tree and fresh counter to `cTarget.tree` / `cTarget.fresh`
     and asks for only its typed term/type, typing proof, relation, and Lean
     edge. The local build of `NLisp.MacroStepSimulation` succeeds. It still
     does not derive the typed term or semantic edge, since those depend on
     the state relation and Lean machine specification.
125. Proved `RootExpansionEvidence.fuel_positive`: every successful root
     certificate has strictly positive symbolic copy fuel. Added
     `CTypedFreshLambdaEvidence.ofRoot_derivingParameters_autoFuel`, which
     chooses the predecessor fuel as `fuel - 1` and derives its decomposition
     from that root theorem, removing manually supplied fuel splitting from
     the lambda root evidence path. `lake build NLisp.MacroContractPreservation`
     succeeds. Typed binder/scope evidence and other special forms remain
     explicit.
126. Added `CTypedMatchCasesCopyEvidence.ofRoot_singleCase_autoFuel` and
     `ofRoot_autoFuel`. Successful one-case and multi-case match roots can now
     generate their phase decomposition directly at the root's symbolic fuel;
     the wrapper eliminates fuel zero from the root certificate and delegates
     using the predecessor. This covers nonmacro, non-hole match heads; the
     existing hole-headed constructors still expose predecessor fuel. Focused
     `lake build NLisp.MacroContractPreservation` succeeds.
127. Added auto-fuel wrappers for the hole-headed one-case and multi-case
     match constructors. Together with item 126, all four match-copy dispatch
     shapes now accept the root's actual symbolic fuel and derive its
     predecessor internally. `lake build NLisp.MacroContractPreservation`
     succeeds. These are C copy-phase certificates; typed branch interpretation
     and let/lambda scope obligations are not thereby discharged.
128. Added `copyWithMacros_let_root_decomposition`. Given a successful root,
     template shape and let dispatch guard, it derives positive fuel and
     packages binding-name parsing/distinctness, `copyBindings`, local renames,
     body copy, and output shape. It handles both ordinary let dispatch and a
     let head captured as a hole, without a caller-selected predecessor fuel.
     `lake build NLisp.MacroContractPreservation` succeeds. This does not yet
     derive typed let scope or its Lean transition.
129. Added `CTypedLetBindingsCopyEvidence` and `.ofRoot`. This turns the
     symbolic root decomposition into named fields for parsed/distinct binding
     names, copied bindings, local renames, intermediate fresh counter, body
     copy, and reconstructed C output. The constructor uses choice from the
     proved decomposition to retain the data in `Type`. Focused
     `lake build NLisp.MacroContractPreservation` succeeds; typed reader/scope
     and Lean-step obligations remain.
130. Added `bindingNames_success_rows` and
     `copyBindingsWithMacros_preserves_BindingRows`. A successful symbolic-
     fuel binding scan preserves the nested let-row layout, derived by
     sequentially applying `copyBindingsWithMacros_cons_parts` and threading
     each generated rename/fresh state into the recursive tail. The let
     evidence record now stores both source and copied row proofs. Focused
     `lake build NLisp.MacroTermination` and
     `lake build NLisp.MacroContractPreservation` succeed. This supplies
     structural input for typed let interpretation; initializer typing and
     scope preservation are still open.
131. Added `copyManyWithMacros_cons_parts_succ`, the successor-fuel analogue
     of the generic list splitter. It states child copies directly at `fuel`
     when the parent succeeds at `fuel + 1`, while preserving the intermediate
     fresh counter. Migrated the arbitrary-index list extraction proof,
     recursive `RecursiveMacroCopyEvidence` correspondence/counter proofs,
     and nested literal macro-call decomposition to this API. Existing
     arbitrary-fuel `copyManyWithMacros_cons_parts` remains for callers that
     have not split positive fuel. `lake build NLisp.CMacroCopy`,
     `lake build NLisp.MacroTermination`, and
     `lake build NLisp.MacroContractPreservation` succeed.
132. Extended successor-fuel decomposition through supported-template lists
     and migrated `templateCopiesCorresponds_cons` plus
     `copyManyWithMacros_shapeCorresponds_of_evidence` to split fuel before
     recursing, so head and tail proofs receive the same child fuel without a
     `fuel - 1` rewrite. Full `lake build NLisp` succeeds after these changes.
     The arbitrary-fuel theorem remains for callers that need to handle zero
     and successor uniformly; this is still a supported recursive-copy
     fragment, not a theorem for every possible C template.
133. Revalidated the direct successor decomposition after continuation:
     `lake build NLisp.MacroContractPreservation` and full
     `lake build NLisp` both succeed. Added `TemplateListCertificateSucc`,
     whose recursive fields state the available symbolic fuel for each
     sibling and thread the intermediate fresh counter, plus
     `templateCopiesCorresponds_of_succCertificate` and automatic generation
     from `SupportedTemplateCopyEvidence`. The generator requires positive
     base fuel and per-item structural copy evidence. The subtraction-indexed
     API remains for compatibility. This strengthens evidence generation for
     the supported template grammar; it does not classify every possible
     successful `matchRule` or discharge typed binder/scope and C-edge
     semantics.
134. Migrated the existing structural `TemplateListCertificate` generators
     through the successor-indexed API. Added a proved conversion from a
     successor certificate to the legacy certificate at `base + list.length`;
     the minimum-fuel and bounded-fuel spec generators now construct the
     successor certificate first and convert it, removing recursive
     `fuel - 1` from those proof bodies. `lake build
     NLisp.MacroContractPreservation` and full `lake build NLisp` succeed.
     This only migrates the supported-template list certificate path; the
     broader arbitrary C template and typed-edge obligations remain.
135. Added `templateCopiesCorresponds_cons_succ` and made the leaf-template
     `matchRule` path generate and consume `TemplateListCertificateSucc`
     directly. The arbitrary-fuel list theorem and leaf-certificate theorem
     now serve as compatibility wrappers. Focused and full `lake build NLisp`
     both succeed. General successful matches outside the leaf/counter-neutral
     fragment and binder/match/lambda semantic evidence still require work.
136. Added `copyWithMacros_let_root_decomposition_succ`, which takes a root
     certificate at `fuel + 1` and exposes binding/body copies at exactly
     `fuel`, with the intermediate fresh counter passed to the body. The
     old root-fuel theorem delegates to this successor API. Extended
     `CTypedLetBindingsCopyEvidence` to retain `childFuel` and the equation
     `childFuel + 1 = rootFuel`; its copy fields are indexed by `childFuel`.
     Focused `NLisp.MacroContractPreservation` and full `NLisp` builds succeed.
     This improves fuel bookkeeping for let copying but does not establish
     typed initializer/binder scope preservation or the corresponding Lean
     machine step.
137. Confirmed the root-derived `CTypedLetBindingsCopyEvidence.ofRoot` now
     stores its `fuel - 1` value as an explicit `childFuel`, proves
     `childFuel + 1 = rootFuel`, and uses that child fuel for the binding-row
     preservation proof. The underlying decomposition delegates to the
     successor API. Focused and full `NLisp` builds succeed. The evidence
     still contains syntactic let binding rows only; initializer typing,
     lexical scope extension, and a matching typed Lean transition are open.
138. Added `CTypedFreshLambdaEvidence.ofRoot_derivingParameters_succ` and
     changed its auto-fuel constructor to eliminate root fuel zero, then pass
     the exact child fuel from the successor case. The previous `(fuel - 1)`
     split is no longer used by that constructor; the explicit legacy
     constructor with a fuel equation remains available. Match-copy evidence
     already uses the same root-`fuel + 1`/child-`fuel` indexing. Focused and
     full `NLisp` builds succeed. Typed scope witnesses and lambda rename
     correspondence remain explicit inputs; this change only fixes symbolic
     fuel propagation.
139. Added explicit `parentFuel` and `fuelSplit : fuel + 1 = parentFuel` to
     `CTypedMatchCasesCopyEvidence`; all four match dispatch constructors fill
     the equation by reflexivity from their successor-indexed root split.
     Focused and full `NLisp` builds succeed. These fields record copy-phase
     fuel exactly, while typed branch interpretation and scope transitions
     remain unproved.
140. Added `classifyRecursiveMacroCopies_of_sources` and two macro-call root
     constructors. `ofRoot_withRecursiveMacroCallSources` generates the output
     templates and recursive evidence from source-side dispatch evidence;
     `ofRoot_withDerivedRecursiveMacroCall` derives that source evidence from
     the executable dispatch check. The constructor uses the successful root
     copy equation and recursive copy correspondence, without a caller-supplied
     copied tree. Focused and full `NLisp` builds succeed. The dispatch-check
     acceptance itself is still a premise, and this path covers literal macro
     calls with recursively supported arguments rather than all special forms.
141. Revalidated the recursive-source list generator after adapting it to the
     mutual inductive eliminator, and added
     `CTypedStep.ofRoot_withDerivedRecursiveMacroCall`. It turns successful
     execution of `deriveRecursiveMacroCopySources` into source evidence,
     generated templates, and nested copy evidence, then consumes the actual
     root copy equation. Focused `NLisp.MacroContractPreservation` and full
     `NLisp` builds succeed. This still needs the dispatch check to accept and
     a typed-output correspondence proof; it does not cover binder-special
     arguments outside `RecursiveMacroCopySources`.
142. Migrated `copyWithMacros_neutral_leafList_shape_corresponds`'s proof body
     to `copyWithMacros_neutral_leafList_shape_corresponds_succ`: neutral-list
     decomposition and leaf-list correspondence now use the exact symbolic
     child fuel directly. Kept the old theorem statement as a compatibility
     wrapper which eliminates zero fuel and delegates to the successor theorem.
     `lake build NLisp.MacroContractPreservation` succeeds. The CTyped trace,
     general successful-match template coverage, and full C/reference-model
     simulation remain open.
143. In `copyManyWithMacros_leafShape_corresponds`, removed recursive uses of
     `(fuel - 1)` after list decomposition. The proof now splits the symbolic
     child fuel as zero/successor (zero contradicts the derived tail bound),
     applies literal/hole copy lemmas at the exact successor child fuel, and
     recurses on the tail with that same fuel and the intermediate fresh
     counter. `lake build NLisp.MacroContractPreservation` succeeds. This is
     still the leaf-only case; binder-special forms and full arbitrary-tree
     dispatch remain open.
144. Added `CTypedLetBindingsCopyEvidence.ofRoot_succ` and routed the existing
     general-fuel constructor through it after eliminating root fuel zero.
     The evidence now records `childFuel = fuel` and the split equation by
     reflexivity, and obtains binding/body copies from
     `copyWithMacros_let_root_decomposition_succ` directly. The focused
     `NLisp.MacroContractPreservation` and full `NLisp` builds succeed. Typed
     initializer/scope interpretation is still open.
145. Removed the last `(fuel - 1)` from the counter-neutral macro-call
     constructor `CTypedStep.ofRoot_withMacroCallTemplate`. It now eliminates
     the impossible root-fuel-zero case and applies
     `copyWithMacros_root_macro_call_corresponds` at the exact predecessor
     introduced by successor elimination. `NLisp.MacroContractPreservation`
     and full `NLisp` builds succeed. The general typed source/output and
     trace obligations remain.
146. Added `CTypedStep.ofRoot_withAutoLambdaTemplate`, which derives parameter
     parsing, distinctness, predecessor fuel, successful copy, and fresh-binder
     evidence from the root certificate plus the lambda shape. It then builds
     the typed root step using the generated boundary. The constructor still
     requires the typed output relation and explicit source/target scope
     embedding facts. The focused module and full `NLisp` builds succeed.
147. Added `CTypedStep.withAutoLetTemplate` to return a generated
     `CTypedLetBindingsCopyEvidence` alongside the typed step built from the
     same root copy and `readTypedLet` equation. It preserves the distinction
     between derived C copy facts and still-explicit typed reader, contract,
     duplication, and scope-boundary premises. The focused module and full
     `NLisp` builds succeed.
148. Extended the let composition with `CTypedLetBinderTokenEvidence` and a
     generator from the binding-copy evidence. Under
     `MacroCounterSafeBindingInputs`, it derives token uniqueness, avoidance
     of source-token class 1, and the exact fresh-counter interval using the
     existing macro-safe token theorems. `withAutoLetTemplate` now returns
     this evidence dependently together with the let-copy certificate and
     typed step. Focused and full `NLisp` builds succeed.

149. Added `copyManyWithMacros_three_parts_succ` as the symbolic-fuel form of
     the three-element list decomposition. It applies
     `copyManyWithMacros_cons_parts_succ` directly and gives the head and tail
     the same exact child fuel, preserving the intermediate fresh counter.
     The old subtracting theorem remains as a compatibility wrapper that
     eliminates zero fuel and delegates to the successor result.
     Focused `NLisp.MacroContractPreservation` and full `NLisp` builds succeed. A root-derived
     match helper was explored but not retained: the current unindexed match
     evidence hides a `caseRows` equality behind existential projections, so
     its row-specific safety premise cannot be transported without changing
     the evidence type. Existing match binder-token generation remains
     verified; automatic root-to-typed-step match assembly is still open.

150. Migrated the proof body of `templateCopiesCorresponds_of_certificate` away
     from recursive `fuel - 1` reasoning. It now eliminates the impossible
     zero-fuel case and composes each cons cell with
     `templateCopiesCorresponds_cons_succ`, carrying the exact child fuel and
     intermediate fresh counter through the tail certificate.
     `lake build NLisp.MacroContractPreservation` succeeds; the certificate
     data type remains as a compatibility interface and still exposes its
     legacy subtracting indices.

151. Indexed `CTypedMatchCasesCopyEvidence` by its source case rows, making
     the row identity structural instead of recovering it from an existential
     projection. Added `CTypedStep.withAutoMatchTemplate`: for a successful
     root certificate and match shape, it splits the impossible zero-fuel
     case, selects ordinary versus hole-headed match dispatch, generates the
     case-copy evidence from the root, derives binder-token freshness from
     `MacroCounterSafeCases`, and constructs the typed step. The typed output
     reader/equality, duplication condition, scope boundary, and safe-case
     premise remain explicit semantic inputs. Focused and full `NLisp` builds
     succeed. This covers multi-case match forms; complete successful
     `matchRule`/template dispatch and arbitrary trace edge generation remain
     open.

152. Generalized `CTypedStep.withAutoMatchTemplate` from exactly two or more
     case rows to any nonempty case-row list. It now generates singleton or
     multi-case copy evidence for both ordinary `match` dispatch and the case
     where `match` is also a captured hole. The two root auto-fuel wrappers
     were aligned with the same list shape. Focused and full `NLisp` builds
     succeed. Empty-case lists and the typed reader/scope semantic premises
     remain outside this constructor.

153. Reworked the match auto-generator and its root auto-fuel constructors to
     accept a nonempty case list as `firstCase :: remainingCases`. The
     generator now splits `remainingCases`: singleton cases use the dedicated
     one-case decompositions, while longer lists use the multi-case
     decompositions, for both ordinary and hole-headed match dispatch.
     Focused and full `NLisp` builds succeed. `MacroCounterSafeCases`, typed
     output interpretation, duplicated-hole, and scope-boundary facts remain
     explicit premises; empty-case match forms are not covered.

154. Inspected `operations.copy` to audit empty-case `match` syntax. With only
     the head and scrutinee present, none of the dedicated lambda/let/match
     arity patterns applies; the C reference operation falls through to the
     ordinary list path (or the generic macro-head argument-copy path). This
     identified a gap because the generic supported-template classifier
     rejects `match` as a counter-neutral list head. The nonmacro/nonhole case
     is now connected by the proof recorded in entry 155.

155. Added `copyWithMacros_empty_match_uses_copyMany` in `CMacroCopy`: for a
     two-item list headed by literal `match`, when that head is neither a
     macro nor a substituted hole, successor-fuel C dispatch reduces to the
     ordinary list copier. In `MacroContractPreservation`,
     `copyWithMacros_emptyMatch_shapeCorresponds` uses this equation and the
     general `copyManyWithMacros_shapeCorresponds_of_evidence` theorem to
     derive supported-copy correspondence for any recursively evidenced
     scrutinee. The CMacroCopy target, focused preservation target, and full
     `NLisp` build succeed. At that point macro-headed and hole-headed short
     lists had not yet been joined into the supported-template theorem.

156. Added `copyWithMacros_emptyMatch_hole_shapeCorresponds` in
     `MacroContractPreservation`. It uses the substituted-head two-item
     `match` decomposition and the general symbolic-fuel list correspondence
     theorem to establish supported-copy correspondence for a hole-headed
     empty-case form, preserving the scrutinee's recursive evidence and exact
     final fresh counter.

157. Added `copyWithMacros_emptyMatch_macro_shapeCorresponds`. When `match`
     itself is a macro, the proof uses the root macro-call decomposition and
     singleton argument-list evidence to establish correspondence with a
     literal-headed supported template. The focused preservation build and
     full `lake build NLisp` both succeed (full build completed at 53/53).
     Typed reader/contract/scope composition and deriving all successful
     `matchRule` evidence remain open.

158. Added `copyWithMacros_emptyMatch_dispatch_shapeCorresponds`, which
     branches on the actual head-hole lookup and packages the supported-output
     proof for every empty-case `match` route. A substituted head produces a
     hole-headed supported list; an unsubstituted head selects the macro-call
     or ordinary-list proof according to the C dispatch guard. The
     `NLisp.MacroContractPreservation` target builds successfully. This gives
     automatic copy-output dispatch for this shape, while full typed
     reader/contract/scope assembly and arbitrary C-step adapter generation
     remain open.

159. Added `CTypedStep.withAutoEmptyMatchTemplate`. From the successful root
     copy, the dispatch correspondence theorem now supplies the output
     relation used to construct a `CTypedStep`; the caller no longer supplies
     a copy result or output equality. The recursive scrutinee evidence and
     shape, typed output interpretation, duplication condition, and scope
     boundary remain explicit. Focused preservation build and full
     `lake build NLisp` (53/53) succeed.

160. Migrated the recursive `SupportedTemplateCopyEvidence` list case off the
     subtracting compatibility theorem `templateCopiesCorresponds_cons` and
     onto `templateCopiesCorresponds_cons_succ` directly. Thus the evidence
     generator carries the exact child fuel through both head and tail, while
     preserving the intermediate fresh counter. Focused preservation build
     succeeds; old subtraction-indexed theorem definitions remain only for
     compatibility with older certificate interfaces.

161. Added `matchRule_to_recursiveTemplateSuccCertificate` and routed the
     legacy minimum-fuel `matchRule_to_recursiveTemplateCertificate` producer
     through it. Successful rule matches can now produce the successor-indexed
     copy certificate directly from per-template evidence; the compatibility
     result is only obtained afterward by index conversion. The focused
     preservation build succeeds. Automatic derivation of the per-template
     evidence from arbitrary successful `matchRule` results is still open.

162. Added `copyWithMacros_substitutedMacroHead_corresponds`. For a
     non-special-form list whose head name is replaced by a hole, the C
     substituted-head decomposition reduces copying to `copyMany`; recursive
     argument evidence plus a generated head-hole witness proves supported
     output correspondence. The theorem handles symbolic fuel directly and
     does not accept a manually supplied copy result.

163. Added `CTypedStep.ofRoot_withSubstitutedMacroHead`. Given recursive
     argument evidence and the root output's list shape, it derives the copy
     correspondence from `root.copied` and constructs the typed root step.
     The focused preservation build and full `lake build NLisp` (53/53)
     succeed; special-form heads remain handled by their dedicated paths.

164. Added `CTypedStep.ofRoot_withDerivedSubstitutedMacroHead`. It runs the
     executable recursive-dispatch checker on the macro call's arguments,
     generates their supported templates and copy evidence, and delegates to
     the root-copy correspondence constructor. This removes manual recursive
     argument evidence from the substituted-head case. The focused
     preservation build succeeds; the output's list shape, typed output
     interpretation, duplication condition, and fresh-binder boundary remain
     explicit. Focused preservation build and full `lake build NLisp`
     (53/53) succeed.

165. Audited the attempted composition from source-dispatch generation to
     generated typed-template evidence. The two classifiers do not have a
     proved compatibility theorem: source dispatch yields a supported copy
     template, while typed evidence depends on the target type environment and
     a successful typed-output read. A draft constructor that silently treated
     their results as the same template failed Lean's dependent type check and
     was removed. The focused `NLisp.MacroContractPreservation` build succeeds
     after removal. Existing `ofRoot_withDerivedSourceReadableOutput` remains
     the valid boundary: it derives source copy evidence automatically but
     still requires the caller's typed output interpretation and contract
     agreement. Proving a general typed-reader/classifier completeness bridge
     is still open.

166. Added `RootExpansionEvidence.matchRule_derivedRecursiveTemplate_copyResult`.
     For a successful root `matchRule` whose output passes the executable
     recursive-dispatch checker, it existentially generates the supported
     template and recursive evidence, then derives supported output equality
     and exact fresh-counter preservation from the root's symbolic-fuel copy.
     The theorem no longer asks the caller to supply the template, recursive
     evidence, or copy result. It remains conditional on checker acceptance;
     dedicated lambda/let/match grammars are still separate. Focused
     `NLisp.MacroContractPreservation` build and full `lake build NLisp`
     (53/53) succeed.

167. Added `CTypedStep.ofRoot_withAutoLambdaReader`. It combines the existing
     automatically derived lambda parameter freshening/scope certificate with
     a successful `readTyped` result for the copied output. The output
     correspondence is now constructed from the reader equation and the typed
     contract output equality instead of supplied as an independent relation
     proof. Contract/output equality and hole-duplication evidence remain
     semantic inputs. The focused preservation build and full `lake build
     NLisp` (53/53) succeed.

168. Extended the unified `readTypedOutput` fallback for four-element forms so
     lambda forms supported by the core `readTyped` reader are accepted there
     as well. Added `CTypedStep.ofRoot_withAutoLambdaOutputReader`, which joins
     that output relation with automatically derived lambda freshening and
     scope evidence. This allows reader-accepted lambda edges to use the same
     `typedOutputCorresponds` relation as let/match edges in mixed traces. The
     reader still only accepts its existing lambda syntax fragment. Focused
     preservation build and full `lake build NLisp` (53/53) succeed.

169. Extended the unified lambda reader to parse any nonempty list of
     `[name, type]` parameters. It checks each parameter annotation and the
     declared body result type, extends the typed environment in C rename
     order, and constructs nested `fn`/`lam` terms. The existing automatic
     lambda output-reader constructor now supports this multi-parameter
     fragment through the same reader interface. Focused preservation build
     and full `lake build NLisp` (53/53) succeed. A closed evaluator example
     was omitted after native reduction exhausted the build process memory;
     the general definition and downstream module graph are Lean-checked.

170. Added `CTypedMatchBinderTokenEvidence.freshBoundary`. Given a token
     recorded among copied match-case binders, a source-to-target embedding,
     and the condition that all target identities are `≤ afterScrutinee`, it
     derives token avoidance and constructs
     `FreshBinderBoundary` with a valid extended scope. This exposes a checked
     bridge from generated match binder-token evidence to typed scope evidence;
     obtaining the scope bound and selecting the token remain caller
     obligations. The proof uses the generated interval directly and does not
     assume a generic copy-counter monotonicity theorem. Focused preservation
     build and full `lake build NLisp` (53/53) succeed.

171. Audited whether the target-scope bound required by the match token
     boundary can be discharged from existing scope validity. It cannot:
     `ScopedSyntax.Valid` states only identity uniqueness, and
     `TypedMachineState` carries no scope identities. The generic trace
     adapter's `related` relation also imposes no link between scope identities
     and the C fresh counter. Therefore the bound remains a real simulation
     invariant to add to a concrete state relation; deriving it from `Valid`
     alone would be unsound. No completion claim is made for automatic match
     scope construction.

172. Added `ScopeIdentitiesBelowCounter` and
     `CTypedMatchBinderTokenEvidence.freshBoundary_ofBoundScope`. This makes
     match scope construction compositional: a caller with a scope bound at
     the initial C counter and a proved counter monotonicity fact through
     scrutinee copying can derive the boundary required by the typed step.
     Neither premise is assumed to follow from `Valid` or from the generic
     trace adapter; they remain explicit simulation obligations. The focused
     `lake build NLisp.MacroContractPreservation` succeeds.

173. Added `CTypedMatchCasesCopyEvidence.final_ge_afterScrutinee`. For the
     counter-safe match-case grammar, the existing exact counter equation now
     exposes that case copying never decreases the counter. This isolates the
     remaining scope-boundary gap to carrying the initial bound through
     scrutinee copying; the case-copy phase itself is accounted for. The
     focused preservation build succeeds.

174. Added `ScopeCounterStateRelation` and
     `matchFreshBoundary_ofStateRelation` to `MacroStepSimulation.lean`. The
     relation now states explicitly that C and typed machine states have the
     same fresh counter and that the target scope identities are bounded by
     it; this is enough to derive the match binder boundary once the
     scrutinee-copy monotonicity premise is supplied. The premise remains
     explicit because there is not yet a general successful-copy monotonicity
     theorem. Focused `lake build NLisp.MacroStepSimulation` succeeds.

175. Corrected the namespace on the generated case-binder token set and
     verified the complete `NLisp.MacroStepSimulation` target. An initial
     focused build exposed the namespace error; the corrected build completes
     successfully. No new semantic premise was hidden in the state relation.

176. Added `CTypedMatchCasesCopyEvidence.afterScrutinee_eq_fresh` and
     `matchFreshBoundary_ofCounterSafeScrutinee`. If the scrutinee belongs to
     the existing `MacroCounterSafeInitializer` grammar, its actual successful
     copy proves exact counter preservation, and the state-level scope bound
     then constructs the fresh binder boundary without a separate
     monotonicity assumption. A build first reported the earlier namespace
     error from an overlapping session; a subsequent clean
     `lake build NLisp.MacroStepSimulation` completed successfully with both
     new declarations.

177. Proved `RecursiveMacroCopySource.counterPreserving` and its list/member
     helper theorems. A successful recursive-dispatch certificate now proves
     exact counter preservation through neutral ordinary lists and nested
     macro calls, with the source certificate's hole environment fixed. This
     is necessary because `known`/`notHole` evidence is specific to that
     environment; it cannot soundly instantiate the older all-hole-environments
     predicate. Focused `lake build NLisp.MacroContractPreservation` succeeds.

178. Added `matchFreshBoundary_ofRecursiveScrutinee` and the checker-facing
     `matchFreshBoundary_ofDerivedRecursiveScrutinee`. An accepted recursive
     dispatch checker result now generates the source certificate, derives
     exact scrutinee counter preservation from its actual copy evidence, and
     constructs the typed fresh binder boundary from `ScopeCounterStateRelation`.
     Focused `lake build NLisp.MacroStepSimulation` succeeds.

179. Added `copyWithMacros_lambda_preserving_body_final_counter`. Under the
     existing symbolic-fuel lambda decomposition, exact parameter freshening
     plus a counter-preserving body proves the full lambda copy ends at
     `fresh + parameters.length`; the atomic-body-only theorem is no longer
     needed for this case. `NLisp.MacroTermination` builds successfully.

180. Added `CTypedMatchCasesCopyEvidence.final_ge_fresh_ofRecursiveScrutinee`.
     A recursive dispatch certificate proves the scrutinee phase preserves
     the counter; counter-safe case rows then show the complete match copy is
     nondecreasing, including its binder allocations. Focused
     `lake build NLisp.MacroContractPreservation` succeeds.

181. Added `RecursiveMacroCopyBindingSources` for let binding rows and a
     `RecursiveMacroCopyBindingPreservationsAt` result indexed by the actual
     hole environment. Its induction derives initializer counter preservation
     from each initializer's recursive dispatch certificate. This retains the
     hole-specific `known`/`notHole` facts and does not claim the stronger
     all-hole-environments property required by the legacy token lemmas.
     The fixed-hole token-sequence bridge is recorded below.

182. Added `CounterPreservingBindingsAt` and
     `copyBindingsWithMacros_preservingAt_token_sequence_and_counter`. The
     theorem proves both the binder token sequence and exact final counter
     equation when initializer preservation is known only at the concrete
     hole environment. `lake build NLisp.CMacroCopy` succeeds.

183. Reused the fixed-hole result in
     `CTypedLetBindingsCopyEvidence.binderTokenEvidence_ofRecursiveSources`
     and added `CTypedStep.withAutoLetTemplateOfRecursiveSources`. Recursive
     initializer dispatch certificates now generate binder token uniqueness,
     source-token avoidance, fresh-interval bounds, and the typed let step
     from the same root copy. `lake build NLisp.MacroContractPreservation`
     succeeds.

184. Added `deriveRecursiveMacroCopyBindingSources`, its success/completeness
     bridge, and `CTypedStep.withAutoLetTemplateOfDerivedRecursiveSources`.
     The let path now derives each initializer dispatch certificate from the
     binding rows instead of taking those certificates as manual inputs. The
     accepted classifier result constructs binding-token evidence and the
     typed step from the same successful root copy. The focused
     `lake build NLisp.MacroContractPreservation` succeeds. This checker still
     recognizes only the established recursive-dispatch grammar; dedicated
     special-form initializers and the whole C trace adapter remain open.

185. Added the fixed-hole `CounterPreservingCasesAt` interface and
     `copyCasesWithMacros_preservingAt_token_sequence_and_counter`, proving
     match binder-token uniqueness inputs and exact final counter accounting
     from body preservation at the actual hole environment. Added a recursive
     case-row classifier and a bridge that turns its accepted result into
     `CTypedMatchBinderTokenEvidence`. Both `lake build NLisp.CMacroCopy` and
     `lake build NLisp.MacroContractPreservation` succeed for these pieces.
     A combined match root-to-typed-step wrapper remains open: the existential
     root-derived match-copy package does not yet expose a usable equality
     between its stored holes and the root holes to transport the classifier
     evidence.

186. Added `CTypedMatchCasesCopyEvidence.binderTokenEvidence_ofDerivedSources`.
     Given an already root-derived match-copy certificate and acceptance by
     the executable case-source checker at that certificate's stored hole
     environment, the recursive source tree is now extracted automatically
     and converted into binder-token uniqueness, source-token avoidance, and
     fresh-interval evidence. `lake build NLisp.MacroContractPreservation`
     succeeds. This completes automatic evidence generation for the case-copy
     artifact itself, while the root-to-typed-step composition noted in #185
     remains unresolved.

187. Re-audited the match composition and list-fuel interfaces. The legacy
     `copyManyWithMacros_cons_parts` (`fuel - 1`) theorem has no internal Lean
     callers; recursive list decomposition uses
     `copyManyWithMacros_cons_parts_succ`. A direct attempt to carry
     `copyEvidence.holes = root.holes` through the match wrapper fails to
     reduce projections of the noncomputably chosen evidence, and the case
     classifier is declared later than that wrapper. The attempted wrapper
     change was reverted; the focused module build is green. Next design step:
     index/root-package the match evidence by its hole environment and place
     the checker-driven composition after the classifier declarations.

188. Tested carrying `copyEvidence.holes = root.holes` as the proposition of
     the existential generated by `withAutoMatchTemplate`. The proof cannot be
     discharged by unfolding the noncomputable `ofRoot*` constructors; the
     previous `rfl` attempt likewise failed. The temporary experiment was
     reverted. This confirms the equality must be built into a root-indexed
     package (or the match-copy record must be constructed inline with the
     root hole environment), rather than recovered after `Classical.choose`.

189. Added `CTypedMatchCasesCopyEvidenceAt` and its ordinary multi-case
     root constructor. Unlike the previous `ofRoot` API, this builds the copy
     record inline and proves `holesEq` while root holes are still explicit.
     Added `CTypedStep.withAutoMatchTemplateOfDerivedCaseSources`: for the
     ordinary multi-case path, an accepted recursive case checker now yields
     the source certificate, transports it through `holesEq`, and constructs
     binder-token evidence plus the typed step. `lake build
     NLisp.MacroContractPreservation` succeeds. Single-case and macro-head-hole
     dispatch are not yet covered by this new checker-driven wrapper.
190. Added root-indexed constructors for single-case regular and captured-hole
     dispatch, plus multi-case captured-hole dispatch. The new
     `withAutoMatchTemplateOfDerivedCaseSources_dispatch` branches on the
     actual head lookup and case-row count, constructs the matching root-indexed
     copy certificate, and turns an accepted checker result into binder-token
     evidence and a typed step for every match-dispatch branch. Focused
     `lake build NLisp.MacroContractPreservation` succeeds. The earlier
     multi-case regular-only helper remains as a narrower convenience API.
191. Audited the recursive copy-source grammar against the actual C copier.
     `RecursiveMacroCopySource` only certifies atoms, counter-neutral lists,
     and literal macro calls. The copier also dispatches lambda, let, and
     match, but these forms allocate binder identities or have path-dependent
     fresh-counter effects; they cannot be inserted into the current
     `CounterPreservingInitializerAt` grammar without invalidating the exact
     case-token interval accounting. General dispatch therefore needs a
     counter-transition certificate that records allocations and rename
     environments, not merely a larger counter-preserving syntax grammar.
192. Added symbolic fixed-hole counter equations for dedicated lambda and let
     copies in `MacroTermination`. A successful lambda copy with a
     counter-preserving body at the actual hole environment ends at
     `fresh + parameters.length`; a successful let copy with fixed-hole
     counter-preserving initializer rows and body ends at
     `fresh + bindings.length`. Both use the existing successor-fuel
     decomposition theorems and exact phase counter propagation.
     `lake build NLisp.MacroTermination` succeeds. These phase equations are
     components for, but do not yet constitute, the requested general
     allocation-and-rename transition certificate.
193. Added `CTypedMatchCasesCopyEvidence.final_eq_fresh_add_caseCount_ofRecursiveSources`
     and its executable-checker bridge. A recursively certified scrutinee
     preserves its counter; the checked case rows account for exactly their
     pattern-binder count, so the successful match ends at
     `fresh + counterPreservingCaseCount caseRows`. The proof uses the actual
     scrutinee and case copy equations from the root-derived evidence.
     `lake build NLisp.MacroContractPreservation` succeeds.
194. Added `copyWithMacros_let_binding_tokens_freshAt`. From the successor-
     fuel root let decomposition and fixed-hole initializer preservation, it
     derives the exact binding-copy result, binder-token uniqueness, source
     token avoidance, and token bounds through the counter returned to the
     body phase. `lake build NLisp.MacroTermination` succeeds. This removes
     the legacy all-hole-environments requirement for this let freshness
     interface; nested allocating initializers remain outside its premise.
195. Added `CTypedMatchCasesCopyEvidenceAt.final_eq_fresh_add_caseCount_ofDerivedSources`,
     which consumes scrutinee/case checker successes indexed by the root holes
     and transports both to the evidence's stored hole environment using the
     package's explicit equality. This connects the dispatch-level match
     certificate directly to exact fresh-counter accounting. The initial
     simp-based equality rewrite did not orient the dependent projections;
     explicit `rw [indexed.holesEq]` fixed both transports.
     `lake build NLisp.MacroContractPreservation` succeeds.
196. Extended the root-indexed match package with the explicit equality between
     its stored scrutinee items and the items from the root template. This lets
     the dispatch wrapper transport both executable checker results (scrutinee
     and case rows) through the noncomputably selected copy evidence. The
     checker-driven match dispatch result now packages copy evidence,
     binder-token evidence, exact fresh-counter accounting, and the typed step
     for every case-count/head-lookup branch. `lake build
     NLisp.MacroContractPreservation` succeeds. This still relies on the
     counter-preserving source grammar for scrutinee and case bodies; allocating
     nested special forms need the general transition certificate.
197. Added a delta-indexed `CounterAdvancingInitializerAt` and
     `CounterAdvancingBindingsAt`. The new
     `copyBindingsWithMacros_advancingAt_counter` composes each initializer's
     exact counter delta, the following let binder allocation, and the
     recursively copied tail. Added a `CounterAdvancingCasesAt` profile and
     `copyCasesWithMacros_advancingAt_counter`, which composes pattern binder
     allocations, allocating case bodies, and later case rows in C execution
     order. `copyWithMacros_let_advancingAt_body_final_counter` and
     `copyWithMacros_lambda_advancingAt_body_final_counter` connect these
     profiles to dedicated special-form decomposition, and
     `CTypedMatchCasesCopyEvidence.final_eq_fresh_add_advances` composes the
     scrutinee and case advances for an accepted match copy. Verified with
     `lake build NLisp.CMacroCopy`, `lake build NLisp.MacroTermination`,
     `lake build NLisp.MacroContractPreservation`, and the full `lake build
     NLisp`. These are compositional accounting lemmas; the recursive source
     classifier still does not automatically produce profiles for nested
     allocating forms, and full C trace implementation correspondence remains
     unfinished.
198. Connected executable recursive-source certificates to the delta profiles
     for the counter-neutral recursive subset: each source yields an initializer
     profile with advance 0, binding sources yield a profile indexed by binding
     count, and case sources yield a profile indexed by pattern-binder count.
     The all-branch checker-driven match dispatcher now derives its exact final
     counter through the general scrutinee-plus-cases profile theorem. The let
     binding evidence also exposes its exact `middle = fresh + bindings.length`
     equation through the generalized binding theorem, and binder-token
     generation consumes that equation. Verified with `lake build
     NLisp.MacroContractPreservation`. Profile generation still covers only the
     current recursive source grammar (atoms, counter-neutral lists, and macro
     calls); automatic lambda/let/match source profiles remain to be added.
199. Added `copyWithMacros_lambda_counterAdvancingAt_ofRecursiveBody`: a
     recursive source certificate for a lambda body now yields the whole
     lambda's parameter-count profile. Added
     `copyWithMacros_let_counterAdvancingAt_ofRecursiveSources`: recursive
     certificates for binding initializers and the body yield the full let
     profile through exact binding/body phase composition. Both are verified by
     `lake build NLisp.MacroContractPreservation`. These bridges consume
     recursive-source evidence as premises; the executable recursive source
     classifier itself still lacks dedicated lambda/let/match constructors.
200. Added a profile-bearing recursive source grammar and executable
     classifier for atoms, counter-neutral lists, literal macro calls, and
     dedicated lambda forms. Its mutual-recursion proof converts each profile
     into an exact `CounterAdvancingInitializerAt`: ordinary lists and literal
     macro calls use the successor-fuel list decomposition and sequential
     counter theorem; lambda bodies use the successor-fuel lambda theorem, so
     parameter allocations and nested body advances compose. Added a helper
     that packages classifier success with this counter evidence. Verified with
     `lake build NLisp.MacroContractPreservation`. Automatic profile
     classification still does not cover dedicated let/match forms, and this
     does not yet prove template/matchRule completeness or arbitrary C trace
     correspondence.
201. Added `RecursiveMacroCopyProfileLetSource` and an executable let
     classifier. It combines recursive initializer certificates with the
     profile-bearing body classifier, then derives the exact fresh-counter
     equation through the successor-fuel let decomposition. Verified with
     `lake build NLisp.MacroContractPreservation`.
202. Added profile-bearing match-case sources and an executable case-row
     classifier. Empty-pattern and bound-pattern rows carry recursively
     classified body advances; the conversion theorem produces the matching
     `CounterAdvancingCasesAt` profile, including pattern binder allocations.
     Verified with `lake build NLisp.MacroContractPreservation`. The main
     match dispatch still needs to combine the scrutinee profile, this case
     profile, and their copied output/scope evidence without caller-supplied
     copy assumptions.
203. Connected the new profile classifiers to
     `CTypedMatchCasesCopyEvidence.final_eq_fresh_add_advances`: when the
     classifier-derived scrutinee and case source certificates match the
     evidence's hole environment and syntax, the accepted match copy's final
     counter is the starting counter plus both advances. Verified with
     `lake build NLisp.MacroContractPreservation`. Output, binder-token, and
     scope evidence for allocating nested match bodies still require the
     general source-to-copy correspondence.
204. Generalized profile-bearing match case rows to use classifier-produced
     `CounterAdvancingInitializerAt` evidence directly for each body. The case
     classifier now uses a combined initializer profile producer that handles
     both recursively profiled trees and dedicated lets, so match cases can
     contain lets with recursively profiled lambda initializers and bodies.
     Verified with
     `lake build NLisp.MacroContractPreservation`. Arbitrarily nested
     allocating let initializers and output/scope correspondence remain open.
205. Replaced the let profile classifier's counter-neutral binding premise
     with `RecursiveMacroCopyProfileBindingSources`. Each well-formed binding
     initializer now carries a delta-indexed profile from the recursive
     classifier, and `CounterAdvancingBindingsAt` composes those deltas with
     one let-binder allocation per row. The let endpoint theorem now uses the
     actual binding advance instead of assuming it equals the number of rows.
     Verified with `lake build NLisp.MacroContractPreservation`.
206. Added a direct checker-style match counter theorem. Successful results
     from the combined initializer profile classifier and profile case-row
     classifier now suffice to produce the accepted match copy's exact final
     counter equation, without requiring callers to unpack or supply the
     intermediate profile sources. Verified with
     `lake build NLisp.MacroContractPreservation`.
207. Defined `RecursiveMacroCopyProfileCaseSources.tokenSchedule` and proved
     that accepted case copying emits exactly that pattern-binder token list.
     The schedule skips each case body's advance before positioning the later
     case binders; the proof combines pattern token/counter equations with the
     exact body profile and the successor case-copy decomposition. Verified
     with `lake build NLisp.MacroContractPreservation`. Uniqueness, source
     class avoidance, and interval bounds for this profile schedule are now
     proved; typed scope integration remains open.
208. Proved that the generated case-binder token schedule is duplicate-free,
     avoids source tokens by token class, and lies between the post-scrutinee
     counter and final case counter. Added a profile-driven
     `CTypedMatchBinderTokenEvidence` constructor and a checker-result wrapper
     that returns both this binder evidence and the exact final counter
     equation. Verified with `lake build NLisp.MacroContractPreservation`.
     Typed scope integration for allocating nested match bodies remains open.
209. Added `matchFreshBoundary_ofCounterAdvancingScrutinee` and its executable
     classifier wrapper in `MacroStepSimulation`. A successful scrutinee
     profile proves monotonicity to the post-scrutinee counter; combined with
     the C/typed state counter relation and profile-generated pattern-binder
     token evidence, it constructs a typed `FreshBinderBoundary`. Verified
     with `lake build NLisp.MacroStepSimulation`.
210. Added `matchFreshBoundary_ofDerivedProfiles`, which removes the remaining
     caller-supplied binder-token evidence from the profile-driven match scope
     bridge. It now derives case-binder tokens from the executable case-profile
     classifier and combines them with the scrutinee-profile classifier and
     C/typed scope-counter invariant to construct `FreshBinderBoundary`.
     Verified with `lake build NLisp.MacroStepSimulation` and the aggregate
     `lake build NLisp` (`Built NLisp`, 53/53).
211. Extended `CTypedMatchCasesCopyEvidenceAt` with an initial-fresh index and
     equality. The index preserves the counter across the noncomputable root
     decomposition, where projecting the record's fresh field is not
     definitionally reducible. Added `CTypedStep.withProfiledMatchOutputReader`:
     it builds multi-case match-copy evidence from the root certificate,
     derives binder-token evidence and both profile classifications, then
     supplies a typed root step for each generated case-binder token using the
     state scope/counter invariant. Verified with
     `lake build NLisp.MacroStepSimulation` and `lake build NLisp` (`Built
     NLisp`, 53/53).
212. Generalized `CTypedStep.withProfiledMatchOutputReader` across singleton
     and multi-case match forms and both dedicated dispatch routes: an ordinary
     match head or a match head captured as a macro hole. It selects the
     matching root-derived `CTypedMatchCasesCopyEvidenceAt` constructor, then
     uses the shared scrutinee/case profile classifiers to produce binder
     tokens and typed scope boundaries. Verified with the focused simulation
     module build and aggregate `lake build NLisp` (`Built NLisp`, 53/53).
213. Extended the profiled match result with the no-binder branch: when the
     generated case-token list is empty, it produces a typed root step using
     the existing scope embedding; when a token is present, it produces the
     fresh-binder boundary branch. This covers match case lists containing
     only empty patterns without requiring a nonexistent token. Verified with
     the focused simulation module build and aggregate `lake build NLisp`
     (`Built NLisp`, 53/53).
214. Added `CTypedStep.withProfiledLetOutputReader` and
     `letFreshBoundary_ofStateRelation`. The constructor derives root let-copy
     evidence and binding-token evidence from the successful copy and recursive
     binding classifier, then generates a fresh scope boundary for a selected
     copied binding token; an empty token list uses the ordinary embedding
     boundary. Verified with the focused simulation module build and aggregate
     `lake build NLisp` (`Built NLisp`, 53/53). Allocating binding initializers
     remain outside this token classifier's currently supported recursive
     source grammar.
215. Extended the let binding-copy token proof to symbolic per-initializer
     counter advances. `copyBindingsWithMacros_advancingAt_token_sequence`
     now computes the exact binder token schedule, and generic lemmas establish
     its uniqueness, reserved token class, and fresh-counter interval. Added
     profile-derived let binder evidence and switched
     `withProfiledLetOutputReader` to the profile classifier, so initializer
     copies that allocate names can be handled when they have a recursive
     profile certificate. Verified with `lake build NLisp.MacroStepSimulation`
     and aggregate `lake build NLisp` (`Built NLisp`, 53/53).
216. Broadened the profiled let binding-row checker to use
     `deriveRecursiveMacroCopyProfileInitializerCounterEvidence` for each
     initializer, so it also recognizes dedicated let initializers accepted by
     the let profile classifier. Switched `withProfiledLetOutputReader` to
     this checker and verified `lake build NLisp.MacroStepSimulation`. The
     dedicated let profile still uses the earlier binding classifier inside
     its own binding rows, so this does not yet establish unbounded nested-let
     classifier recursion.
217. Added a match initializer counter profile using the existing successor-
     fuel match decomposition theorems for singleton and multi-case dispatch,
     including a captured `match` head. Connected it to the profiled let
     binding checker and verified `lake build NLisp.MacroContractPreservation`
     and `lake build NLisp.MacroStepSimulation`. Case bodies and scrutinee
     profiles still use the earlier initializer classifier, so recursively
     nested match forms there are not yet covered. Re-ran aggregate
     `lake build NLisp` after this addition; it completed successfully
     (`Built NLisp`, 53/53).
218. Added a match-aware case-row classifier and switched
     `withProfiledMatchOutputReader` to the match-aware scrutinee and case
     classifiers. A root match can now generate its binder-token/scope
     evidence when its scrutinee or clause body is itself recognized by the
     nested match profile. Verified with the focused simulation-module build;
     deeper recursive match profiles remain open. Aggregate
     `lake build NLisp` also completed successfully (`Built NLisp`, 53/53).
219. Re-audited the actual C expansion path against the formal reference machine.
    The C copier can fail on generated-node, copy-depth, and fresh-identity limits,
    while the current `Operations`/`CStep` state does not represent those C resource
    counters. `check_macro_call` also places copying, recursive output checking,
    and trace recording in one operation; the Lean `CStep` abstracts a successful
    rule match and copy. Updated `MACRO_REFERENCE_MODEL_RESULTS.md` to make these
    missing simulation obligations explicit and prevent the sampled JSON bridge
    or conditional transition adapter from being presented as whole-C correctness.
    This is an audit finding, not a proof completion; the full C-to-Lean edge
    construction remains open.
220. Removed the two unused arbitrary-fuel template-list compatibility wrappers
    `copySupportedTemplates_cons_parts` and `templateCopiesCorresponds_cons`.
    Both stated recursive child fuel as `fuel - 1`, while their successor-indexed
    counterparts use the exact child fuel directly and thread the intermediate
    fresh counter. A repository-wide Lean search found no callers of the removed
    wrappers. Verified with `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build
    NLisp.MacroContractPreservation` (success). The let-root compatibility wrapper
    was then audited separately and removed in entry #221.
221. Removed the unused arbitrary-fuel `copyWithMacros_let_root_decomposition`
    wrapper as well. Its successor-indexed counterpart is the one consumed by the
    let-evidence generator, and a whole-repository Lean search found no other
    callers. Rebuilt `NLisp.MacroContractPreservation` after the removal; the
    target completed successfully. This eliminates that root-level `fuel - 1`
    wrapper from the proof API without changing the successor-indexed derivation.
222. Added the fuel-bound counterpart
    `templateListCertificateSucc_of_recursiveEvidence_of_fuelBound` alongside
    the existing direct base-1 generator. Recursive copy evidence now produces
    `TemplateListCertificateSucc` directly at any base induced by a sufficient
    total fuel bound. Rewired the old fuel-subtraction certificate APIs as
    compatibility wrappers built from successor certificates. Verified with
    `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build
    NLisp.MacroContractPreservation` (success).
223. Checked primary-source precedents for a reusable whole-expander theorem.
    Ullrich and de Moura's Lean hygiene paper describes the algorithm and its
    implementation, but does not provide a mechanized correctness theorem for
    the complete expander. CompCert's semantic-preservation theorem starts from
    preprocessed, parsed, typed C ASTs; its manual says preprocessing and macro
    expansion are performed by an external preprocessor. VST verifies Clight ASTs,
    so it could support a separate proof of selected C functions but does not
    supply the required Lean-model bridge. Sources: https://arxiv.org/abs/2001.10490,
    https://compcert.org/man/manual001.html,
    https://pmc.ncbi.nlm.nih.gov/articles/PMC7984526/ . This rules out a direct
    theorem import; the remaining implementation proof must establish the C-to-
    `Operations`/`CStep` simulation explicitly, or introduce a Clight proof layer
    and then prove its correspondence with Lean.
224. Audited resource parameters in `src/nlisp.c` against `MacroReferenceModel.run`.
    C defaults `max_expansions` to 10000 and `max_expansion_depth` to 128; it
    tracks `Arena.expansions` separately from recursive `Arena.copy_depth`.
    The Lean runner uses one `fuel` both to bound the number of root expansion
    steps and as the copy fuel passed through `stepAtStructural` to
    `copyWithMacros`. This is a semantic mismatch for deep templates under a
    large remaining expansion budget (and for low expansion budgets with a
    shallow-copy allowance). Recorded the mismatch in
    `MACRO_REFERENCE_MODEL_RESULTS.md`. A separate-budget model is now being
    added; migration of the existing public runner and its typed simulation are
    still required.
225. Added `tryRootAtCopyFuel`, `stepAtStructuralAtCopyFuel`, and `runAtCopyFuel`,
    plus `CStepAtCopyFuel`/`CTraceAtCopyFuel`. The new run function uses remaining
    expansion fuel only for the outer machine and keeps copy recursion fuel fixed
    across the trace, matching C's separation of expansion count and template
    copy depth at the reference-model level. Proved that every completed run of
    this new function yields a finite `CTraceAtCopyFuel`, and that an accepted
    root expansion at independent copy fuel yields `Expands.macroStep`.
    Verified with
    `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build NLisp.MacroReferenceModel`
    (success). At that point the old `run` and `CStep` were unchanged; the
    independent trace's `Expands` and typed-trace simulation remained open.
226. Proved that every progressed recursive structural step in the independent-
    copy-fuel model is an `Expands` step, then lifted this through
    `CStepAtCopyFuel` and `CTraceAtCopyFuel.toExpands`. Added
    `runAtCopyFuel_completed_expands`, composing completed-run-to-trace with
    trace-to-`Expands`. Verified with
    `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build NLisp.MacroReferenceModel`
    (success). This remains a reference-model theorem: the old runner, typed
    trace adapter, and actual C trace simulation are still outstanding.
227. Added `TypedTraceAdapterFor`, parameterized by an arbitrary machine edge
    relation, and a trace producer that preserves the per-edge `CTypedStep`, the
    Lean transition trace, and the final state relation. Added conversion from
    `CTraceAtCopyFuel` to the generic transition trace and
    `produce_typed_cTraceAtCopyFuel`, which yields the typed trace, Lean trace,
    related end state, and `Expands`. Verified with
    `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build NLisp.MacroStepSimulation`
    (success). This is still conditional on an adapter that proves each edge;
    deriving that adapter from actual C execution remains the central gap.
228. Inspected `check_macro_call` and the JSON trace printer in `src/nlisp.c`.
    `call_id` is assigned before checking macro arguments, but the trace event is
    appended only after recursively checking arguments and the copied output;
    nested macro events therefore appear before their caller in `sequence`.
    The event's `substitution` prints the copied tree without following child
    `expanded` links, while `result` follows those links to the recursively
    expanded output. This confirms C's exported array is a completion-event log,
    not a sequential rewrite trace. Naively interpreting it as `CTrace` cannot
    prove the required arbitrary-trace theorem; the proof must reconstruct
    nested parent/child expansion contexts and intermediate trees. Recorded
    this implementation-level constraint in `MACRO_REFERENCE_MODEL_RESULTS.md`.
229. Added `parent_call_id` to C macro completion events. `check_macro_call` now
    tracks the active macro call while checking arguments and recursively
    checking copied output, and restores the parent on every return after the
    context is pushed. The bridge reconstructs a nested `call_forest` from the
    postorder event array and rejects missing parents or parent/child completion
    order contradictions. `cmake --build build -j2` and
    `python3 -m py_compile tools/macro_reference_bridge.py` succeeded. This
    prepares explicit parent/child proof input; it does not yet prove C events
    correspond to Lean expansion edges.
230. Refined the event context to record whether a nested call occurred while
    its parent checked a macro argument or checked the copied/expanded output;
    argument events also carry the zero-based parent argument index. The bridge
    validates these tags while building the nested forest. Rebuilt the C target
    and ran `python3 -m py_compile tools/macro_reference_bridge.py`; both
    succeeded. This distinguishes pre-copy argument expansion from generated
    output expansion, but does not locate a nested event within the argument or
    output tree; contextual replacement paths remain necessary for a Lean proof.
231. Added explicit expression-index path propagation through C's expression
    checker. Each nested macro event now records the path to its input within
    the active parent argument or copied output tree. The bridge follows that
    path and checks that it selects the event's exact input tree. Fixed a root
    event path leak found by the `math_macros.nlisp` bridge run. Added the Lean
    `treeAtPath` plus `contextualizes_of_treeAtPath` to turn a checked path into
    a zipper proof, and `expands_at_treeAtPath` to lift a nested `Expands` step
    to its containing tree. Verified `lake build NLisp.CExpansion`, C
    rebuild, Python syntax compilation, and bridge runs for
    `recursive_expansion.nlisp`, `math_macros.nlisp`, `recursive_macros.nlisp`,
    and a temporary nested argument expression whose macro path was `[2]`; the
    runs reported matching final trees and valid nested paths. This still
    does not construct the event-to-`Expands` derivation, especially for the
    copied-hole argument expansions and the complete typed C edge.
232. Extended `tools/macro_reference_bridge.py` to generate a temporary Lean
    proof module for each event observed in the actual C trace. For each event,
    it instantiates the exact C rule, input, holes, template and output, proves
    successful `matchRule`, proves `copyWithMacros` at the exported fresh
    start/end and configured expansion depth, then constructs the corresponding
    `Expands.macroStep`. For nested events it also proves the reported path
    selects the nested input and lifts that expansion through the containing
    tree with `expands_at_treeAtPath`. Rebuilt the example proof during the
    bridge run and confirmed `recursive_expansion.nlisp` has 2/2 certified
    events, matching C/Lean final trees, and proven rank checks. This remains
    run-specific evidence: it does not cover every successful `matchRule`,
    compose the entire event forest (notably expansions copied through repeated
    holes), construct arbitrary `CTypedStep` records from C edges, or prove the
    C implementation as a whole.
233. Added `expands_macroStep_with_nested_output` to compose an outer macro
    expansion with an expansion selected inside its exact copied output. The
    bridge now emits a Lean composition theorem for every direct
    `expanded_output` child event, using the observed parent path and both
    event-edge proofs. `lake build NLisp.CExpansion NLisp.MacroReferenceModel`
    passed. Bridge proof generation passed for `recursive_expansion.nlisp`
    (2/2 event edges, 1 nested composition, all final trees equal) and
    `recursive_macros.nlisp` (7/7 event edges, 3 nested compositions, all final
    trees equal; overall `rank_status` remains `unproved`, while the static
    graph and rank check are proven). These compositions currently cover each
    direct nested edge separately; they do not yet fold all siblings into one
    final C trace, and argument-phase children still require expansion through
    copied hole occurrences.
234. Added `list_get?_set_ne` and `expands_list_set_two` in `NLisp/CExpansion.lean`.
    The latter combines expansions at two distinct direct indices while keeping
    the second selection valid after the first replacement. The bridge detects
    pairs of direct `expanded_output` children under one event and generates a
    single proof composing the parent macro step with both replacements. A
    temporary `/tmp/nlisp_siblings.nlisp` program produced two child events at
    paths `[1]` and `[2]`; generated proofs covered 3/3 events, 2 individual
    nested compositions, and 1 combined sibling composition, with all C/Lean
    final trees equal. `lake build NLisp.CExpansion` and Python syntax
    compilation passed. The initial implementation handled only two direct
    children; entry 235 records its generalization.
235. Generalized sibling composition to arbitrary group size and nested list
    paths. `ListExpansionUpdates` carries each current-list selection, child
    expansion edge, and next list state; `applyListExpansionUpdates` computes
    the final list, and `expands_list_expansionUpdates` proves the whole list
    expansion by transitivity. The bridge groups child events by their common
    `parent_path` prefix, proves selections remain valid after preceding
    replacements using `list_get?_set_ne`, and lifts the combined list proof
    through the parent output with `expands_macroStep_with_nested_output`.
    Verified a three-sibling root list (4/4 event proofs, 1 sibling group,
    matching final trees) and a nested case with two sibling groups at prefixes
    `[1]` and `[2]` (5/5 event proofs, 2 groups, matching final trees).
    `lake build NLisp.CExpansion`, Python syntax compilation and
    `git diff --check` passed. This still only combines output-phase children
    whose immediate common parent is a list; argument-phase expansions through
    duplicated template holes, whole-call-tree folding, arbitrary typed C
    edges, and the full implementation proof remain.
236. Added an argument-phase bridge for calls whose direct argument children
    each complete without nested calls and whose parent has no output-phase
    child. It uses the same `ListExpansionUpdates` certificate on the parent's
    input argument slots, replaces each hole value with the proved child
    result, and then generates a fresh `matchRule`/`copyWithMacros`/`Expands`
    proof for the parent call. This proves duplication through template holes
    from the copy computation itself: a temporary `twice` macro expanded
    `(twice (inc))` to `(+ 1 1)`, with 2/2 event edges and one argument
    composition; a two-argument macro expanded `(sum2 (inc) (inc))`, with
    3/3 edges and one composition. Both C/Lean final trees matched and the
    generated Lean modules compiled. This does not yet handle nested macro
    calls inside an argument, a child call that itself has children, or the
    interaction between argument-phase and output-phase children in one parent.
237. Extended the argument-phase proof from one direct argument event to any
    number of direct argument events at distinct argument positions. The bridge
    orders those updates, proves each lookup survives earlier updates, builds a
    `ListExpansionUpdates` certificate over the complete macro call input, and
    derives all updated hole values before proving the parent copy. Re-ran the
    two-argument fixture with the current generator: 3/3 event certificates,
    one combined argument composition, matching C/Lean final trees and a proven
    static rank check. This still excludes nested paths and parent calls that
    also contain output-phase events.
238. Added `setTreeAtPath`, `contextualizes_setTreeAtPath`, and
    `PathExpansionUpdates` in `NLisp/CExpansion.lean`. These carry successive
    expansion edges at arbitrary disjoint paths in a tree and prove the
    resulting root-level `Expands` relation. The bridge now uses them for
    argument-phase leaf calls nested inside argument expressions, updates the
    whole parent input at each observed path, then computes the updated holes
    and reproves the parent macro copy. Verified
    `(twice (+ (inc) (inc)))` with the `twice` template duplicating its hole:
    3/3 event certificates, one combined argument composition, and matching
    C/Lean final trees. Rechecked the two-argument fixture (3/3 certificates,
    one composition, matching trees), Python syntax compilation and
    `git diff --check`; `lake build NLisp.CExpansion` passed. This still
    requires each argument child to be a leaf event, excludes mixed
    argument/output-phase children, and does not construct the complete typed
    trace or prove the C implementation.
239. Migrated the primary `copyManyWithMacros_cons_parts` and
    `copyManyWithMacros_three_parts` theorem signatures to successor fuel:
    each now accepts a parent run at `fuel + 1` and exposes head/tail runs at
    exactly `fuel`, delegating to the existing successor proof rather than
    subtracting one. A repository-wide reference search found no internal
    callers relying on the old signatures. `lake build NLisp.CMacroCopy
    NLisp.MacroContractPreservation NLisp.MacroStepSimulation` passed. The
    separate legacy `TemplateListCertificate` recursion still uses
    `fuel - 1`; successor-indexed certificate constructors already exist, so
    that compatibility layer is the next fuel migration target. `CStep` fuel
    predecessor relations describe the transition semantics and are not copy
    decomposition wrappers.
240. Removed the subtraction recursion from `TemplateListCertificate` itself.
    Its zero case exposes child fuel 0 and its successor case exposes the
    predecessor as a named `childFuel`; the public proposition remains
    equivalent at each fuel, while successor conversion and certificate
    consumption use the case split directly. Added
    `RootExpansionEvidence.cStep_succ` and migrated the classified-template
    and `addDup` preservation step theorems to `fuel + 1 → fuel` state indices.
    No `fuel - 1` or `fuel - 2` remains in `CMacroCopy`,
    `MacroContractPreservation`, or `MacroTermination` copy proof sources.
    `lake build NLisp.MacroContractPreservation` passed after the changes.
241. Corrected the literal-copy theorem invocation in
    `tests/MacroContractPreservation.lean` to match the theorem's declared
    argument order; the test module now elaborates. Rebuilt
    `NLisp.CMacroCopy`, `NLisp.MacroContractPreservation`, and
    `NLisp.MacroStepSimulation`, then built all of `NLisp` (53/53 modules).
    The focused CTest set passed all four tests: `lean_build`,
    `macro_reference_bridge`, `macro_reference_bridge_diagnostics`, and
    `lean_MacroContractPreservation`. This verifies the recent successor-fuel
    migration and current bridge behavior, but does not close the recorded
    gaps: automatic evidence for every successful `matchRule`, arbitrary
    typed C trace construction from raw edges, and proof that the actual C
    expander implements the reference model remain incomplete.
242. Reused the existing `MacroTermination.copyWithMacros_lambda_parts`
    theorem instead of duplicating its proof. Added
    `CTypedFreshLambdaEvidence.copyParts`, which projects that theorem's
    sequential `copyParameters` result, extended rename environment and fresh
    counter, body copy at that exact state, and assembled output directly from
    root-derived accepted copy evidence.
    A concrete one-parameter test checks the generated `#%nlisp1` token 5,
    counter advance 0→1, and body rename. It also confirms the model's
    recursive parameter copier requires enough fuel for its list traversal.
    `lake build NLisp.CMacroCopy NLisp.MacroContractPreservation
    NLisp.MacroStepSimulation` and direct elaboration of
    `tests/MacroContractPreservation.lean` pass. This closes only the lambda
    copy decomposition interface using the existing proof; automatic
    typed contracts and scope evidence for all successful match rules and
    actual C implementation correspondence remain open.
243. Audited `src/nlisp.c`'s resource guard against the Lean copy budget. C
    increments `copy_depth` only around `copy_template` calls; lambda
    `copyParameters` traverses its parameter rows in a loop without consuming
    that depth, and sibling template children are likewise looped over while
    each child copy starts at the current depth. The Lean `operations` model
    structurally recurses through `copyParameters` and `copyMany`, consuming
    one fuel unit per row/sibling. Therefore the C `max_expansion_depth` value
    cannot simply be identified with Lean `copyFuel`: the new lambda example
    needs parent Lean fuel 3 for one parameter, while C's depth guard counts
    only the enclosing lambda and body copy calls. The eventual implementation
    correspondence must prove a structural-fuel bound for successful Lean
    copies and separately relate C depth-limit failure; no same-number fuel
    equivalence is claimed. This is a concrete remaining proof obligation for
    the C implementation bridge.
244. Made the resource mismatch executable and proof-checked with a 12-parameter
    lambda application. The C CLI ran the program successfully with
    `--max-expansion-depth 12` and returned `42`; CTest `syntax_run` passes with
    a regression case for this program. The matching Lean template returns
    `none` at copy fuel 12, while `(copyWithMacros ... 100 ...).map Prod.snd`
    computes to `some 12`; both facts are closed by `decide` in
    `tests/MacroContractPreservation.lean`. Python syntax compilation and
    `git diff --check` pass. This confirms C depth and Lean structural fuel
    cannot share a numeric index. The next implementation proof needs a
    sufficient Lean fuel bound from finite template size, then relate C's
    depth and node limits to that bound for every successful trace edge.
```sh
PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build NLisp
ctest --test-dir build -R 'lean_MacroContractPreservation|macro_reference_bridge|macro_reference_bridge_diagnostics' --output-on-failure
```
245. Added `NLisp/MacroCopyFuelBound.lean` and exposed it from `NLisp.lean`.
    The module proves an exact successor-fuel composition rule for a list head
    and tail, then proves sufficient structural fuel for copying any flat list
    of literal atoms (`atoms.length + 1`), with the returned fresh counter
    preserved. The atom step reuses the established `copyWithMacros_literal_fuel`
    theorem; no copy result is assumed. `lake build NLisp.MacroCopyFuelBound`
    and the integrated `lake build NLisp` both pass. This is a verified base
    case only: recursive arbitrary trees, binder-bearing forms and special-form
    dispatch still need a general sufficient-fuel theorem and exact fresh/rename
    propagation. The C-depth correspondence, generated evidence for all
    templates and successful match rules, and arbitrary finite C trace proof
    remain open.
246. Generalized the atom-list base case to arbitrary rename environments. The
    new `copiedLiteralAtom` specification matches CMacroCopy's precedence
    (rename first, otherwise preserve the atom with its new origin); the
    one-atom theorem proves this for any positive successor fuel, and
    `copyManyWithMacros_literalAtoms_renames_succeeds` composes it over lists
    with `atoms.length + 1` fuel while preserving `fresh`. Both the module and
    root `NLisp` target build successfully. Holes remain empty in this theorem;
    substitution, recursive lists/trees, binder allocation, special forms, and
    the C/trace correspondence remain outstanding.
247. Extended the atom-list fuel result to arbitrary `holes` and `renames`.
    `copiedAtomWithHoles` records the model's precedence: a rename wins first,
    otherwise a matching hole inserts its captured tree, otherwise the atom is
    retained with the requested origin. `copyWithMacros_literalAtom_succeeds`
    proves this exact result at any positive successor fuel, and
    `copyManyWithMacros_literalAtoms_withHoles_succeeds` composes it for an
    entire flat atom list at `atoms.length + 1`, preserving `fresh`. The module
    and root `NLisp` builds pass. This still does not recursively copy captured
    trees or cover list/special-form recursion, binder state, or C trace
    correspondence.
248. Added `copyWithMacros_shortAtomList_succeeds`: with no configured macro
    names and fewer than three atom children, list dispatch cannot enter the
    lambda/let/match or macro-call branches, so the outer list copy reduces to
    `copyMany`. The theorem uses one extra fuel layer around the proven atom
    list result and supports arbitrary holes and renames. `lake build
    NLisp.MacroCopyFuelBound` and `lake build NLisp` pass. This establishes the
    first list-valued tree case; recursive nested lists and the real macro and
    special-form branches still require proofs.
249. Generalized the list-valued atom-tree theorem from arity at most two to
    arbitrary arity, using the existing `copyNeutralList_uses_copyMany`
    dispatch theorem. `ordinaryAtomListHead` excludes the three special-form
    heads; with an empty macro-name set, this establishes that the outer list
    uses `copyMany`, whose exact hole/rename output and unchanged counter were
    already proved at `atoms.length + 1` fuel. The outer copy succeeds at
    `atoms.length + 2`. Both `lake build NLisp.MacroCopyFuelBound` and
    `lake build NLisp` pass. Recursive nested trees and nonempty macro sets,
    binder/special-form semantics, and C trace correspondence remain open.
250. Generalized `ordinaryAtomListHead` and
    `copyWithMacros_ordinaryAtomList_succeeds` to arbitrary configured macro
    name lists. The head condition now excludes both macro-call dispatch and
    the lambda/let/match branches; all child atoms still use the general
    holes/renames result, at outer fuel `atoms.length + 2`. Both the focused
    module and root `NLisp` builds pass. This still covers only flat atom
    children and a counter-neutral outer dispatch, not recursive nested trees
    or macro-call expansion itself.
251. Added arbitrary-extra-fuel forms for both atomic `copyMany` and ordinary
    atom-list tree copying. The former proves success whenever
    `atoms.length + 1 ≤ fuel`; the latter proves success whenever
    `atoms.length + 2 ≤ fuel`, with the same exact output and final counter.
    The list theorem passes its shared parent fuel to `copyMany` and uses the
    existing `copyNeutralList_uses_copyMany` dispatch result. Focused and root
    `NLisp` builds pass. These are still flat-atom input grammars; a mutually
    recursive proof for nested trees and recursive list fuel remains needed.
252. Added a shared-fuel proof for a two-level grammar: a `ShallowTree` is
    either one atom or an ordinary list of atoms, and
    `copyManyWithMacros_shallow_atFuel` copies lists of these trees whenever
    `sum(tree fuel costs) + 1 ≤ fuel`. The cost is 3 for an atom and
    `atomCount + 2` for an inner atom-list; the proof uses arbitrary-extra-fuel
    child theorems and successor composition, preserving the fresh counter.
    `copyWithMacros_shallowList_atFuel` lifts this to an outer neutral list with
    one further fuel layer. Focused and root builds pass. General recursive
    trees, nested special forms, and actual C trace correspondence remain.
253. Proved `copyWithMacros_macroCall_atomArguments_atFuel` for the actual
    macro-call dispatch. When the head is registered and not captured by a
    hole, atom arguments are copied at the available child fuel; CMacroCopy's
    existing `copyWithMacros_preserves_root_macro_call` then establishes the
    copied output (head origin updated, arguments copied) and unchanged fresh
    counter. The result holds whenever `argumentCount + 2 ≤ fuel`, including
    arbitrary hole and rename environments for arguments. Focused and root
    `NLisp` builds pass. This proves copy-stage macro-call construction, not
    subsequent macro expansion or arbitrary nested argument copying.
254. Added `copyWithMacros_emptyLambda_atomBody_atFuel` for the lambda
    dispatcher with no parameters and an atomic body. Given a literal lambda
    head (not a macro and not hole-substituted) and positive child fuel, the
    theorem constructs the actual successful copy: the empty parameter scan
    preserves renames/fresh, the body uses the atom copy theorem at the same
    symbolic child fuel, and the type payload is retained. Focused and root
    `NLisp` builds pass. Nonempty binder lists, recursive bodies and the other
    lambda/match/let cases remain unproved.
255. Added an actual one-parameter lambda copy theorem. The parameter must be
    a valid identifier and absent from holes; `copyParametersWithMacros_single_succeeds`
    constructs the fresh binder token, prepends the exact source-to-fresh rename,
    and advances the counter by one. The lambda theorem then copies an atom body
    under that updated environment at shared symbolic fuel, preserving the type
    payload and final counter. Focused and root `NLisp` builds pass. This covers
    one binder and atomic body only; multi-binder lists and recursive body
    evidence remain open.
256. Generalized the lambda success proof to any finite parameter list and a
    `ShallowTree` body. `copyParametersWithMacros_valid_atFuel` constructs every
    binder output, applies renames in source order with the newest binder at the
    front, and returns `fresh + parameterCount`; validity, hole absence, and
    distinct source names discharge binder and lambda guards. The lambda then
    copies its body under the exact resulting rename environment, with fuel
    `parameterCount + bodyFuelCost + 2`. Focused and root `NLisp` builds pass.
    Arbitrary recursive lambda bodies, let/match forms, and the global C trace
    correspondence remain open.
257. Proved a single wildcard `copyCases` run for a `ShallowTree` body. The
    case body copy and empty case-tail run are composed from explicit operation
    results, avoiding an assumed copy result. The body may be an atom or an
    ordinary flat atom list; the fresh counter is preserved.
258. Proved `copyWithMacros_match_atomScrutinee_wildcard_atFuel` for the generic
    match dispatch: with a literal nonmacro/nonhole `match` head, an atomic
    scrutinee, and one wildcard case with shallow body, the actual copy result
    preserves the head/pattern, copies both scrutinee and body, and leaves the
    fresh counter unchanged. Its sufficient fuel is `body.fuelCost + 2`.
    Focused and root `NLisp` builds pass. Match constructor-pattern cases,
    recursive scrutinees/bodies, macro expansion after copy, and arbitrary C
    trace correspondence remain open.
259. Proved `copyPattern_single_succeeds` and
    `copyCases_singleConstructor_oneBinder_shallow_succeeds`, then connected
    them to `copyWithMacros_match_atomScrutinee_constructor_oneBinder_atFuel`.
    The actual generic match dispatcher copies an atomic scrutinee, freshens
    the constructor case's single valid non-hole binder, copies the shallow
    body under the resulting local rename, and returns the incremented fresh
    counter. Focused and root `NLisp` builds pass. Recursive scrutinees and
    bodies, multiple constructor binders/cases, other special forms, and
    arbitrary C trace correspondence remain open.
260. Generalized pattern freshening to `copyPattern_valid_atFuel` for an
    arbitrary valid, hole-free binder list, with exact generated outputs,
    left-to-right fresh counter use, and accumulated rename environment.
    `copyCases_constructor_shallow_atFuel` now copies a constructor case with
    any finite distinct binder list and copies its body under the final local
    rename environment. `copyWithMacros_match_atomScrutinee_constructor_atFuel`
    connects this to generic match dispatch for an atomic scrutinee. Focused
    and root `NLisp` builds pass. Recursive terms, multiple cases, remaining
    special forms, and arbitrary C trace correspondence remain open.
261. Added `copyWithMacros_let_oneBinding_shallow_atFuel`. The generic let
    dispatcher copies a single binding value under the incoming rename map,
    freshens the binder, then copies a shallow body under the extended map and
    returns the incremented counter. The theorem requires a valid identifier
    absent from holes and uses symbolic fuel based on the larger of value and
    body costs. Focused and root `NLisp` builds pass. Multiple let bindings,
    recursive values/bodies, and the remaining end-to-end C proof are open.
262. Generalized let binding copying to `copyBindings_shallow_atFuel` for an
    arbitrary finite list. It threads fresh names left-to-right, copies each
    value in the unchanged outside environment, and returns the final rename
    map and counter. `copyWithMacros_let_shallowBindings_atFuel` connects this
    result to the generic let dispatcher and copies its body under all binder
    renames. Focused and root `NLisp` builds pass. Binding values and bodies
    are currently shallow, and the global C trace correspondence remains open.
263. Re-audited the list-copy fuel API and its callers. The legacy
    `copyManyWithMacros_cons_parts` remains only as a compatibility wrapper;
    all internal decomposition callers use `copyManyWithMacros_cons_parts_succ`.
    No `fuel - 1` expression remains in `CMacroCopy`, `MacroContractPreservation`,
    `MacroTermination`, or `MacroCopyFuelBound`. The one-binding let proof was
    also rewritten to name its predecessor fuel with `bindingFuel + 1`, removing
    its explicit subtraction. Focused and root `NLisp` builds pass. The global
    C trace proof and full expansion correspondence remain unfinished.
264. Generalized shallow let copying from one binding to an arbitrary finite
    binding list with `copyBindings_shallow_atFuel`, then proved
    `copyWithMacros_let_shallowBindings_atFuel`. Binder freshening proceeds
    left-to-right; each initializer uses the unchanged outside rename map;
    the body receives all accumulated binder renames. The bound is symbolic in
    the list's initializer costs and body cost. Focused and root `NLisp` builds
    pass. Initializers and body remain shallow, and arbitrary C trace
    correspondence is still open.
265. Added `templateListCertificateSucc_of_positiveFuelSpecs`, which builds
    the successor-indexed list certificate from per-template copy proofs at
    positive child fuel. Its fuel is expressed additively as
    `baseFuel + templates.length`. Added
    `matchRule_to_leafSupportedCopies_of_succFuel`, deriving output
    correspondence for a successful matchRule's leaf-only template list at
    any positive base fuel, without subtracting the list length. Focused
    `MacroContractPreservation` and root `NLisp` builds pass. General
    recursive binder-aware template evidence and arbitrary C trace
    correspondence remain open.
266. Extended the additive successor interface to recursively evidenced
    template lists with `matchRule_to_recursiveTemplateSuccCertificate_of_baseFuel`
    and `matchRule_to_recursiveTemplateCopiesCorresponds_of_succFuel`. For a
    successful `matchRule`, per-item `SupportedTemplateCopyEvidence` now yields
    the exact supported output correspondence at any positive base fuel and
    total fuel `baseFuel + templates.length`. Focused and root `NLisp` builds
    pass. This still concerns ordinary supported-template lists; binder-aware
    recursive special forms and arbitrary C trace correspondence remain open.
267. Added `matchRule_to_recursiveMacroCallCopyResult`. For a successful matchRule
    on a macro call with recursive argument evidence, it derives recursive
    classification, source/template shape correspondence, supported output
    correspondence, and unchanged fresh counter from the actual symbolic-fuel
    copy result. The theorem packages `RecursiveMacroCopyEvidence.copyResult`
    rather than relying on a separate output-only lemma. Focused
    `MacroContractPreservation` build passes. The full C trace adapter and
    end-to-end correspondence remain open.
268. Added `CTypedStep.withAutoLetTemplateOfDerivedProfiles`. For let copies whose
    initializers can allocate names, a successful profile classifier now
    generates the recursive binding profile and binder-token evidence from the
    actual root copy; callers no longer supply a hand-built binding-source
    proof. Focused `MacroContractPreservation` and root `NLisp` builds pass.
    Full C trace adapter construction and end-to-end implementation correspondence remain
    open.
269. Added `CTypedLocatedMachineTrace`, which retains every structural C edge,
    its located root expansion, its typed root step, and the corresponding Lean
    transition. `CTypedLocatedTransitionAdapter.produce_typed_located_cTrace`
    now constructs this trace from any finite `CTrace` and proves `Expands` for
    the exact endpoints. This closes the trace-evidence loss in the earlier
    located adapter induction; constructing a concrete adapter from the full C
    semantics and proving the end-to-end implementation correspondence remain
    open. Focused `MacroStepSimulation` build passes.
270. Removed the unused `RootExpansionEvidence.cStep` API whose target state was
    indexed using `fuel - 1`. The successor-indexed `cStep_succ` is the only
    root-certificate constructor now, matching `CStep`'s exact one-step fuel
    equation. Confirmed no remaining `fuel - 1` in the four target proof files
    and built `NLisp.MacroReferenceModel` plus root `NLisp`. The root C implementation simulation
    and construction of edge evidence from actual C semantics remain open.
271. Verified the checker-driven list-copy composition added in
    `MacroContractPreservation`: `classifyRecursiveMacroCopies_copyResult`
    derives supported output correspondence and exact fresh-counter
    preservation for every successful symbolic-fuel copy, and
    `matchRule_to_classifiedRecursiveListCopyResult` carries that result from a
    successful list-shaped `matchRule`. Both the focused module build and the
    full root `NLisp` build pass. Scope remains partial: the generic recursive
    classifier covers neutral lists and macro calls, while lambda, let, and
    match use separate evidence paths; a unified all-dispatch classifier and
    a concrete adapter derived from actual C edge semantics are still needed.
272. Added `CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch` and
    `CTypedProfileMatchDispatchResult`. For a successful root match copy, the
    successor/profile classifiers now generate the scrutinee counter profile
    and case-row profile (including profiled let/match case bodies), then
    derive binder-token evidence and the exact combined fresh-counter equation
    from that copy. Added the missing soundness bridge from successful
    `deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch`
    classification to its profile witness. Focused
    `MacroContractPreservation` and root `NLisp` builds pass. This extends the
    profile-accepted match paths; complete dispatch coverage and actual C-edge
    adapter construction remain open.
273. Broadened `CTypedStep.withAutoLetTemplateOfDerivedProfiles` to consume
    `deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch`, so binding
    initializers may use the extended nested let/match profile dispatch in
    addition to lambda and ordinary recursive-copy profiles. The generated
    binding profile still drives binder tokens from the actual root copy.
    Focused `MacroContractPreservation` and root `NLisp` builds both pass.
    The combined classifiers are not yet complete for every accepted C
    special-form/template, and the concrete C-edge adapter remains open.
274. Added `CTypedLetBindingsCopyEvidence.counterEquations_ofProfileSources`.
    From the generated binding profile and a body counter profile, it proves
    the exact sequence `middle = fresh + bindingAdvance`,
    `final = middle + bodyAdvance`, and the combined total. This exposes the
    initializer/binder/body threading from the accepted root-derived let copy
    instead of only returning binder-token facts. Focused
    `MacroContractPreservation` and root `NLisp` builds pass. Producing body
    profiles for every dispatch and deriving typed scope boundaries from C
    semantics remain open.
275. Added `CTypedLetBindingsCopyEvidence.counterEquations_ofDerivedProfiles`.
    When the executable binding and body profile classifiers succeed, it
    constructs their witnesses and returns the exact middle/final counter
    equations from the root-derived let copy without caller-supplied profile
    trees. Focused `MacroContractPreservation` and root `NLisp` builds pass.
    This remains conditional on those classifiers accepting the initializer
    and body; complete C dispatch coverage and C-edge typed simulation remain
    open.
276. Integrated the checker-derived let counter schedule into
    `CTypedStep.withAutoLetTemplateOfDerivedProfiles`. Its result now carries
    the generated binding/body advances, binder-token evidence, the exact
    intermediate and final counter equations, and the typed step from the
    same root copy. A successful body profile is required explicitly so the
    final equation is evidence-backed. Focused `MacroContractPreservation`
    and root `NLisp` builds pass. Full C dispatch classification and
    construction of typed scope/edge evidence from C semantics remain open.
277. Added `CTypedLetProfileDispatchResult.binderTokens_withinFinalInterval`.
    It transports each generated let-binding token's freshness interval from
    the intermediate binding counter through the profiled body to the final
    root counter. Focused `MacroContractPreservation` and root `NLisp` builds
    pass. This supplies a stronger binder-freshness fact for the let profile
    path; deriving a scope embedding and the actual C typed edge remains open.
278. Replaced the let binding-token class assumption with the existing
    `ScopeIdentitiesBelowCounter` invariant in
    `CTypedLetProfileDispatchResult.freshBoundary_ofBoundScope`. Since every
    generated token lies strictly above the initial fresh counter, a target
    scope bounded by that counter now yields `FreshBinderBoundary` directly;
    the embedding supplies scope validity. Focused
    `MacroContractPreservation` and root `NLisp` builds pass. Proving the
    bounded-scope invariant and embedding from actual C/typed state semantics
    remains open.
279. Added `ScopeIdentitiesBelowEncodedCounter` and
    `CTypedLetProfileDispatchResult.scopeBelowEncodedFinalCounter_ofBindingToken`.
    The latter derives a bound for the scope after adding a generated let
    binder, using the actual `3 * counter + 2` identity encoding and the
    profile-derived final counter interval. This corrects the raw-counter
    invariant: generated identities need not be `≤ final` but are bounded by
    `3 * final + 2`. Focused `MacroContractPreservation` and root `NLisp`
    builds pass. The machine state relation and match fresh-boundary path were
    updated in entry 280 to consume the encoded invariant; derivation of typed
    edge evidence from arbitrary C semantics remains open.
280. Changed `ScopeCounterStateRelation` to use
    `ScopeIdentitiesBelowEncodedCounter` and updated let/match fresh-boundary
    construction accordingly. The match token proof now compares the encoded
    bound `3 * afterScrutinee + 2` against the generated token interval, and
    the let binder proof uses `3 * fresh + 2` as its prior-scope bound. Removed
    the unused raw-counter scope invariant, which was not preserved by the C
    identity encoding. Focused `MacroStepSimulation` and root `NLisp` builds
    pass. A concrete C semantic producer for typed edges and full dispatcher
    coverage are still open.
281. Added `RootExpansionEvidence.final_ge_fresh_ofDerivedCounterProfile`,
    deriving `fresh ≤ final` for a successful root copy accepted by the
    executable initializer counter-profile classifier. Added
    `ScopeCounterStateRelation.transport`, which carries counter agreement and
    the encoded scope bound across a nondecreasing C counter transition.
    Focused `MacroStepSimulation` and root `NLisp` builds pass. Connecting this
    classifier condition to every successful root edge, and producing the
    typed term/edge semantics for arbitrary C states, remain open.
282. Added `ScopeCounterStateRelation.transportOfProfiledCStep`. It extracts
    `RootExpansionEvidence` from the actual structural `CStep` via
    `rootLocated.rootPackage`, uses that root's derived counter profile to
    prove counter monotonicity, and transports the encoded scope invariant
    when the typed state has the matching output counter. Focused
    `MacroStepSimulation` and root `NLisp` builds pass. This closes the
    invariant transport for classifier-accepted roots only; proving the
    classifier covers every successful copy and constructing typed output
    evidence from C semantics remain open.
283. Checked external proof sources for directly reusable macro-expansion
    theorems. Ullrich and de Moura's Lean macro paper, and Ullrich's thesis,
    provide a useful semantic-correspondence proof pattern for Lean's `do`
    notation, but do not state the symbolic-fuel/counter theorem for this C
    copier. Herman and Wand's hygiene theorem covers a different first-order
    Scheme semantics and proves hygiene through confluence; it does not supply
    this copier's sequential fresh-counter invariant. The staged-environment
    machine proposal motivates treating renaming environments as explicit
    machine state, but is a position paper rather than an importable proof.
    Therefore direct proof reuse remains the repository's successor-fuel
    decomposition (`copyManyWithMacros_cons_parts_succ`), lambda/let/match
    `*_parts` theorems, and the exact counter-advancement lemmas. External
    sources support the correspondence architecture, not a shortcut around
    the remaining C edge and classifier proofs.
284. Extended `RecursiveMacroCopyProfileSource` with `lambdaHoleHead`, so the
    executable profile classifier accepts successful lambda copies when the
    literal `lambda` head is present in the hole environment. Its counter proof
    follows the existing `copyWithMacros_lambda_hole_head_parts` decomposition,
    then composes `copyParameters_counter_with_macros` with the recursively
    derived body profile. Focused `MacroContractPreservation` and root `NLisp`
    builds pass. This covers the previously rejected lambda-head-hole path;
    let/match hole-head dispatch and arbitrary successful shapes remain open.
285. Reused `copyWithMacros_let_hole_head_parts` to add
    `copyWithMacros_let_hole_head_advancingAt_body_final_counter`, then added a
    let-head-hole profile source and counter classifier parallel to the
    existing ordinary-let profile. The existing binding advance and recursive
    body profile are threaded in the same order as ordinary let. Focused
    `MacroContractPreservation` and root `NLisp` builds pass. Binding values and
    bodies still need the broader `WithMatch` profiles for complete nested
    special-form coverage; match-head-hole and malformed fallback shapes
    remain open.
286. Added shared counter-composition lemmas for one-row and multiple-row
    match copies whose literal head is captured by a hole, then extended the
    match profile classifier to cover hole-bound match heads when `match` is
    not itself a macro name. Both the classifier-generated recursive case
    profile and the existing `copyCasesWithMacros_advancingAt_counter` theorem
    are reused. Focused `MacroContractPreservation` and root `NLisp` builds
    pass. This complements the already handled macro-name/head-hole branch;
    nested completeness and malformed dispatch fallbacks remain open.
287. Audited all remaining `fuel - ...` uses in the macro-copy proof files.
    The only such uses are the two generic list-certificate wrappers at
    `templateListCertificate_of_specs_of_fuelBound` and
    `templateListCertificate_of_recursiveEvidence_of_fuelBound`; both convert
    a caller's exact total-fuel bound into the additive successor certificate.
    Their successor-oriented counterparts already accept an explicit positive
    base fuel and require no subtraction, so those are the preferred APIs when
    callers can state the budget as `baseFuel + templates.length`. The wrappers
    have no repository call sites and preserve a useful exact-total-fuel
    interface; deleting them would not migrate a proof. The other observed
    `fuel - 1` uses are in GlobalIR evaluator proofs, outside the C macro copier.
    Focused preservation/simulation and root `NLisp` builds pass. This audit
    changes no theorem coverage: full symbolic-copy classifier coverage and
    construction of typed evidence from arbitrary C edges remain open.
288. Extended the match-aware initializer classifier with a let-body fallback.
    It reuses `copyWithMacros_let_advancingAt_body_final_counter`, the existing
    binding-source profile, and the match-aware initializer evidence for the
    let body. Thus a let whose binding initializers have ordinary profiles and
    whose body is accepted by either the ordinary or match profile now yields
    a checker-generated sequential counter proof. Focused
    `MacroContractPreservation` and root `NLisp` builds pass. This does not yet
    cover match profiles inside let binding initializers or a let nested under
    a match body, nor does counter evidence alone establish copy output,
    binder/scope validity, or arbitrary C-edge typing.
289. Added the matching let-head-hole fallback for let bodies accepted by the
    ordinary or match-aware initializer profile. It uses the existing
    `copyWithMacros_let_hole_head_advancingAt_body_final_counter` theorem and
    keeps the captured-head dispatch premise explicit. Focused
    `MacroContractPreservation` and root `NLisp` builds pass. Match profiles in
    let binding initializers and recursive let profiles under match remain
    uncovered, as do generated copy/output/scope evidence for all accepted
    shapes and the arbitrary C-edge simulation.
290. Reused `deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch`
    in a second-pass let classifier, so match-profiled initializer expressions
    in let binding rows are composed with the body's match-aware counter
    evidence using the established successor-fuel let decomposition. Added a
    deep initializer classifier and root `fresh ≤ final` theorem, then changed
    `ScopeCounterStateRelation.transportOfProfiledCStep` to consume this wider
    profile. Focused `MacroContractPreservation` / `MacroStepSimulation` and
    root `NLisp` builds pass. The classifier is still partial: deep let fallback
    currently requires the ordinary non-hole let-head dispatch, its nested
    components use the preceding classifier rather than an unrestricted
    mutually recursive derivation, and typed C-step/whole trace correspondence
    is not yet automatic.
291. Replaced the single-level deep-let fallback with a mutually recursive
    tree/binding classifier. It now derives each let binding value and body
    through the deep initializer classifier itself, so nested let binding
    initializers are handled recursively; both ordinary and hole-captured let
    heads use their existing counter decomposition theorems. Added an explicit
    measure lemma showing a let's binding-list measure is below the containing
    tree measure, and used per-definition termination proofs for the mixed
    recursion. Focused `MacroContractPreservation` and root `NLisp` builds
    pass. This improves recursion only for let dispatch: match branch bodies
    still enter the existing match-aware (bounded) classifier, and arbitrary
    successful copy/output, binder/scope, and C trace evidence remain open.
292. Verified the mutual deep classifier after moving each `termination_by` /
    `decreasing_by` proof beside its own definition. The tree-to-binding-list
    decrease is discharged by `recursiveMacroCopyProfileTreesMeasure_lt_let`;
    recursive value/body calls and list-tail calls use the explicit structural
    measure. Focused `MacroContractPreservation` and root `lake build NLisp`
    pass. This proves recursive nested-let counter profiles, but does not make
    match dispatch recursively deep or establish universal copy output,
    binder/scope evidence, or typed C-trace construction.
293. Added the ordinary-head match counter-composition lemmas for both a single
    default row and multiple case rows. Each uses the existing
    `copyWithMacros_match_*_parts` decomposition, the scrutinee's
    `CounterAdvancingInitializerAt`, and `copyCasesWithMacros_advancingAt_counter`
    to derive the exact sequential final-counter equation. The focused
    `MacroContractPreservation` build passes. These lemmas are reusable inputs
    for the pending match-aware mutual classifier; the classifier has not yet
    been refactored to call them, and no new match coverage is claimed here.
294. Connected the match composition lemmas in a match-aware deep initializer /
    case-source mutual classifier. It handles the match dispatch's one-row and
    multi-row shapes for both ordinary and hole-captured `match` heads, and
    derives scrutinee/case-body counter advances recursively from the deep let
    classifier. The root `fresh ≤ final` theorem and C-step scope/counter
    transport now consume this classifier. Focused preservation/simulation and
    root `lake build NLisp` pass. This covers the represented match shapes only;
    macro-head argument fallback and all possible nested alternations still
    require completeness work, and generated copy/output/binder/scope evidence
    and arbitrary typed C traces remain incomplete.
295. Added a deep macro-call argument fold using
    `CounterAdvancingTreesAt` and `copyManyWithMacros_advancingAt_counter`.
    When the older classifier cannot establish the root macro call, the new
    classifier decomposes the actual accepted copy with
    `copyWithMacros_root_macro_call_parts`, profiles its arguments recursively,
    and derives the exact final fresh counter. The C-edge scope/counter
    transport now consumes this macro-call-aware classifier. Focused
    preservation/simulation and root `lake build NLisp` pass. This closes the
    macro-call argument counter path for represented recursive profiles only;
    it does not establish full copy-output or binder/scope coverage, nor
    arbitrary typed C-trace correspondence.
296. Added a recursively applied lambda fallback between the match-aware deep
    initializer and macro-call classifiers. Ordinary `lambda` heads reuse
    `copyWithMacros_lambda_advancingAt_body_final_counter`; hole-captured heads
    reuse `copyWithMacros_lambda_hole_head_parts` plus the existing parameter
    counter theorem, then compose the deep body profile after parameter
    allocation. Macro-call arguments now use this lambda-aware profile
    recursively. Focused preservation/simulation and root `lake build NLisp`
    pass. This improves nested lambda dispatch coverage for accepted parameter
    shapes; lambda bodies with additional unsupported dispatch combinations,
    universal output/binder/scope evidence, and arbitrary typed C traces remain
    open.
297. Added a deep neutral-list fallback for lists outside macro-call and
    dedicated special-form dispatch. It profiles every child with the recursive
    macro/match/lambda/let classifier and reuses `copyNeutralList_uses_copyMany`
    plus `copyManyWithMacros_advancingAt_counter` to derive the list's exact
    counter effect. The neutral-list counter proof is a standalone helper, so
    recursion decreases into the list items rather than re-entering the same
    tree. Focused preservation and root `lake build NLisp` pass. This still
    does not cover substituted ordinary heads or every malformed/dispatch
    fallback, and it does not produce universal copy-output, binder/scope, or
    typed C-trace evidence.
298. Extended the deepest macro-call-aware counter classifier with a recursive
    let fallback. Its binding-value fold and body now recurse through the same
    deepest classifier, and it handles both ordinary and hole-captured literal
    `let` heads using the existing successor-fuel let decomposition theorems.
    This lets nested neutral lists and macro calls inside let initializers or
    bodies contribute exact counter advances at symbolic fuel. Focused
    `lake build NLisp.MacroContractPreservation` passes. It does not yet make
    match/lambda dispatch recursively compose with every deepest fallback, nor
    generate universal output/binder/scope evidence or arbitrary typed C
    traces.
299. Added a recursive lambda fallback to the same counter classifier. Both
    ordinary lambda heads and lambda heads captured by a hole now profile the
    body with the deepest classifier, then compose that result after parameter
    freshening using the existing lambda decomposition and
    `copyParameters_counter_with_macros` theorem. Focused
    `lake build NLisp.MacroContractPreservation` and root `lake build NLisp`
    pass. Match dispatch and
    unrestricted cross-form completeness remain open; this is still counter
    evidence only, not automatic output/binder/scope evidence.
300. Added a recursive match fallback for the list-shaped scrutinee dispatch,
    covering both a single case row and two-or-more case rows. The scrutinee
    and each case body now recurse through the deepest macro-call/let/lambda
    classifier, with fresh pattern binders composed by the existing
    `RecursiveMacroCopyProfileCaseSources` schedule and successor-fuel match
    counter lemmas. Focused `lake build NLisp.MacroContractPreservation`
    passes. Non-list scrutinees in C's generic multi-case path, all possible
    special-form alternations, generated output/binder/scope evidence, and
    arbitrary typed C traces remain unproved.
301. Generalized the multi-case match decomposition and counter-composition
    lemmas to arbitrary scrutinee trees. List scrutinees reuse the established
    list-specific decomposition; atomic scrutinees are proved through the C
    generic match dispatch. Both ordinary and hole-captured `match` heads are
    covered, and the deepest classifier now recursively profiles non-list
    scrutinees too. Focused `lake build NLisp.MacroContractPreservation` passes.
    This does not make malformed special-form fallbacks or every cross-form
    nesting complete, and remains a counter-only result.
302. Generalized the single-case match decomposition and counter-composition
    lemmas to arbitrary scrutinee trees, covering the generic C dispatch for
    atom scrutinees as well as the existing list-shaped special form. Both
    ordinary and hole-captured heads are supported, and the deepest classifier
    now recursively profiles the scrutinee and case body in either shape.
    Focused `lake build NLisp.MacroContractPreservation` and root
    `lake build NLisp` pass. The result remains limited to represented
    successful case-row shapes and counter evidence.
303. Corrected the deepest classifier's macro-call guard to test the actual
    conjunction of a known macro head and an unsubstituted head. If a macro
    name is captured by a hole, classification now continues into ordinary
    special-form dispatch instead of rejecting the template. This enables the
    recursive let/lambda/match profiles for those hole-headed cases when their
    represented syntax succeeds in C. Focused and root `lake build NLisp`
    pass. General malformed special-form fallback classification remains open.
304. Added successor-fuel `copyMany` evidence for short lists with at most one
    argument when the macro-call guard is bypassed. Let/match/lambda classifier
    fallbacks now recursively profile these short malformed/non-dispatch forms
    instead of rejecting every list whose special-form head is conservatively
    marked unsafe. Focused and root `lake build NLisp` pass. Longer malformed
    special forms and output/binder/scope reconstruction remain open.
305. Added a successor-fuel decomposition lemma for three-element lists whose
    literal head is `lambda` but whose two arguments do not satisfy the
    dedicated lambda dispatcher. The recursive counter classifier now profiles
    both arguments and composes their fresh-counter evidence through
    `copyManyWithMacros_cons_parts_succ`. Focused
    focused `lake build NLisp.MacroContractPreservation` and root
    `lake build NLisp` pass. This closes that represented fallback shape for
    counter evidence only; general output,
    binder, and scope reconstruction and arbitrary C-edge witness generation
    remain open.
306. Added the corresponding `let` fallback for exactly two arguments when
    the first is an atom rather than a binding list. The C dispatch then uses
    ordinary `copyMany`, and the recursive classifier now composes both child
    counter profiles through that successor-fuel decomposition. Focused
    `lake build NLisp.MacroContractPreservation` and root `lake build NLisp`
    pass. Successful binding
    list cases continue through the dedicated let proof; malformed binder
    structures and universal output/binder/scope evidence remain open.
307. Reused the existing ordinary-let and hole-headed-let validation lemmas
    to show that a successful dedicated let copy requires parseable, distinct
    binder names. The recursive classifier now emits zero-increment counter
    evidence for malformed binding lists and duplicate binder names, since
    those C copies cannot succeed. Focused
    `lake build NLisp.MacroContractPreservation` and root `lake build NLisp`
    pass. This only closes the
    counter implication for rejected let shapes; output, binder, scope, and
    arbitrary C-edge evidence remain separate obligations.
308. Added the successor-fuel `copyMany` fallback for literal `let` heads
    with at least three arguments. This dispatch cannot match the dedicated
    let arity; the classifier recursively profiles every argument and composes
    the exact fresh counter. Focused `lake build NLisp.MacroTermination`
    /`NLisp.MacroContractPreservation` and root `lake build NLisp` pass.
    Universal output/binder/scope evidence and all C-edge certificates remain
    open.
309. Added `copyMany` counter evidence for malformed lambda arities: exactly
    three arguments with an atomic first argument, and four or more arguments.
    Valid three-argument lambda forms still use the binder-aware lambda
    decomposition. Focused `lake build NLisp.MacroTermination`
    /`NLisp.MacroContractPreservation` and root `lake build NLisp` pass.
    Counter evidence for these shapes does not supply universal output,
    binder, or scope reconstruction.
310. Reused the successful-dispatch parameter-validation lemmas for both
    ordinary and hole-headed lambda copies. If `parameterNames` fails or the
    parsed parameter names are not distinct, the C copy cannot succeed; the
    recursive classifier now emits zero-increment counter evidence for those
    rejected dedicated-lambda shapes. Focused
    `lake build NLisp.MacroContractPreservation` and root `lake build NLisp`
    pass. This remains counter-only evidence.
311. Added `copyCasesWithMacros_success_caseRows` in `NLisp/MacroTermination.lean`.
    It proves that every successful case-copy scan has the exact default or
    nonempty-pattern row syntax required by the recursive case classifier;
    nonempty rows also carry the parser's distinct-name validation. The focused
    `NLisp.MacroTermination` build and a fresh root `lake build NLisp` pass.
    This gives a reusable success-shape theorem for match dispatch, but has not
    yet been wired into the recursive profile classifier and does not itself
    establish copy-output, binder/scope evidence, arbitrary C-edge witnesses,
    or whole-C simulation.
312. Added `copyManyWithMacros_cons_build_succ` alongside the existing
    `copyManyWithMacros_cons_parts_succ`. The pair now exposes both directions
    at symbolic successor fuel: split an accepted parent list copy into the
    head and tail runs, or assemble a parent result from those runs. The
    `MacroCopyFuelBound.copyManyWithMacros_cons_succ_of_parts` helper now
    delegates to the central assembly theorem instead of duplicating its proof.
    Focused `lake build NLisp.MacroCopyFuelBound` and root `lake build NLisp`
    pass. This removes the duplicated assembly proof but does not establish
    general copy-output correctness or whole-C simulation.
313. Added `copyManyWithMacros_cons_iff_parts_succ`, making the successful
    parent list copy equivalent to the sequential child-fuel head/tail runs,
    including the exact middle fresh counter and output concatenation. The
    forward direction reuses `copyManyWithMacros_cons_parts_succ`; the reverse
    uses `copyManyWithMacros_cons_build_succ`. Focused
    `lake build NLisp.MacroCopyFuelBound` and root `lake build NLisp` pass.
    This gives recursive proofs one compositional contract for both directions,
    but does not complete the general copy theorem or the C simulation.
314. Connected successful root match-copy evidence to the case-row validation
    theorem through `CTypedMatchCasesCopyEvidence.caseRowsValid`. A typed match
    certificate now yields `CaseRows`, including parser success and distinct
    pattern names, directly from its stored successful `copyCases` result.
    Focused `lake build NLisp.MacroContractPreservation` and root
    `lake build NLisp` pass. This closes a binder-shape evidence gap for the
    match certificate; recursive body output/scope evidence and universal
    C-transition simulation remain open.
315. Switched `CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch` from
    the older `WithMatch` classifiers to `DeepWithMacroCalls` for both the
    scrutinee and case rows. Added the missing correctness extractor for the
    deep case-source classifier. Thus, when these executable profiles accept,
    nested macro calls as well as represented lambda/let/match forms supply
    exact fresh-counter advances and case binder-token evidence to the
    root-derived typed match package. Focused
    `lake build NLisp.MacroContractPreservation` and root `lake build NLisp`
    pass. Classifier completeness for every successful copy, body output/scope
    evidence, and the complete C simulation remain unproved.
316. Made `caseRowsValid : MacroTermination.CaseRows caseRows` an explicit
    field of `CTypedProfileMatchDispatchResult`, populated from the successful
    root match-copy certificate. Deep-profile match results now package the
    actual output copy, parsed/distinct pattern-row evidence, exact counter
    equation, and binder-token evidence together. Focused
    `lake build NLisp.MacroContractPreservation` and root `lake build NLisp`
    pass. Typed case-body output/scope reconstruction and universal C-edge
    simulation are still open.
317. Added the base-case completeness lemma
    `deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_atom`:
    every atom is accepted by the deepest recursive counter classifier. Its
    proof reduces by definitional equality (`rfl`), avoiding broad simp
    unfolding across the staged classifier chain. Focused
    `lake build NLisp.MacroContractPreservation` and root `lake build NLisp`
    pass. This is a base case only; structural completeness for successful
    list, binder, match, and macro-call copies remains to prove.
318. Added `deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls_accepts_children`.
    It composes accepted initializer profiles into an accepted tree-list
    profile by following the same head-then-tail order as `copyManyWithMacros`.
    Together with the atom base case, this proves classifier acceptance for
    every flat list of atoms. Focused
    `lake build NLisp.MacroContractPreservation` and root `lake build NLisp`
    pass. This is list-profile composition, not yet completeness from arbitrary
    successful recursive copies or an explicit exact-zero theorem for the
    composed profile.
319. Proved that the deepest classifier assigns exact advance 0 to every
    atom (`..._atom_advance`) and to every flat list of atoms
    (`..._atomList_advance`). The list proof extracts head and tail `PSigma`
    profiles, proves both advances zero, and composes them in source order.
    Focused `lake build NLisp.MacroContractPreservation` and root
    `lake build NLisp` pass. General symbolic-copy completeness beyond atom
    lists remains open.
320. Connected the exact-zero atom-list profile to actual successful
    `copyManyWithMacros` runs in
    `copyManyWithMacros_atomList_preserves_counter_ofDeepProfile`. For any
    fuel, origin, holes, rename environment, and successful output, the final
    counter equals the starting counter; the profile is generated internally
    by the deep classifier. Focused `lake build NLisp.MacroContractPreservation`
    and root `lake build NLisp` pass. General special-form output/binder/scope
    evidence remains open.
