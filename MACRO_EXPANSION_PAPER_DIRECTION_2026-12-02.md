# NLisp macro expansion: paper direction for the 2026-12-04 application

## Recommended direction

Present this as a **machine-checked reference semantics and trace-level verification of NLisp macro expansion**, with a carefully stated boundary between the Lean model and the C implementation. The contribution is the proof architecture for hygienic copying, rule application, and finite expansion traces, together with an executable comparison path. Do not present it as a proof of the complete C expander.

## Candidate title

**A Lean Reference Model for Hygienic Macro Expansion in NLisp**

Alternative, if the trace model is the main emphasis: **Trace-Level Verification of NLisp Macro Expansion with a Lean Reference Model**.

## Research question

How much of an existing C macro expander's behavior can be captured in a Lean reference model, and which correctness claims can be proved about hygienic template copying and finite expansion traces without yet proving a simulation of every C implementation path?

## Claims supported by the current artifacts

- `CMacroCopy` defines a fuel-bounded model of the C template copier, including macro-call dispatch, hole substitution, rename environments, binder freshening, and let/lambda/match copying.
- For recursively classified templates and successful `matchRule` results accepted by the dispatch checker, Lean generates recursive copy evidence. At symbolic fuel, the generated supported copy matches the copier output and the fresh counter is preserved. The classifier handles the represented neutral, macro-call, lambda, let, and match profiles; it is not complete for every input shape or every interaction among dispatch forms.
- `MacroReferenceModel` represents finite expansion runs. A finite reference-model trace yields `Expands`; the independent-copy-fuel execution model separates macro-step fuel from recursive copy fuel.
- The typed simulation layer composes supplied typed edge evidence into a typed trace and an `Expands` proof. For the implemented typed-hole, duplication, and fresh-binder subset, it connects typed output and scope evidence to C-side copy certificates. Root-derived match-copy evidence also yields successful case-row parsing and distinct pattern-name facts from the actual `copyCases` result.
- The C/Python/Lean bridge compares observed C expansion events and can generate proofs for supported observed cases. This is evidence for those runs, not an all-input implementation theorem.

## Explicit limits

The following are open and must not appear as completed results:

1. A complete symbolic-fuel copy theorem covering every successful dispatch combination, with automatically generated output, binder, and scope evidence for every successful `matchRule` result.
2. An unconditional constructor of the typed edge evidence required by the trace adapter for each possible C transition.
3. A simulation proof relating the complete C implementation, including its copy-depth and expansion limits and event recording, to the Lean reference model.
4. A whole-C-expander correctness theorem.

The finite-trace theorem is a theorem about the Lean reference transition relation. The typed adapter theorem is conditional on per-edge evidence. Neither establishes that every real C execution has those Lean witnesses.

## Draft application abstract

NLisp expands macros in C using template copying, hole substitution, and fresh-name generation for binders. This work develops a Lean reference model for these operations and for finite macro-expansion traces. The model makes copy fuel, rename environments, fresh counters, rule matching, and expansion steps explicit. For a recursively classified family of templates, Lean constructs copy-correctness evidence at symbolic fuel, and successful finite reference-model traces imply a syntactic expansion relation. A typed simulation layer composes edge-level typing, output correspondence, and scope evidence for a defined subset involving typed holes, duplicated substitutions, and fresh binders. An executable bridge also compares selected C runs with the reference model. The current results verify the model and supported traces; they do not yet prove that every transition of the C implementation is simulated by the model. We describe the proof boundary and the remaining obligations for an eventual whole-implementation theorem.

## Decision for the 2026-12-04 deadline

This direction is suitable for an application **if the venue accepts an ongoing-work or preliminary-results submission** and the abstract states the limits above. The application can claim a formalized reference model, conditional trace theorems, a nontrivial verified typed subset, and an executable comparison bridge. It cannot claim completion of the full C correctness goal. Avoid promising that the remaining universal copy and C simulation proofs will be completed by the application deadline.

## Evidence to cite in the eventual paper

- `NLisp/CMacroCopy.lean`: copier operations and successor-fuel decomposition lemmas, including `copyManyWithMacros_cons_parts_succ`.
- `NLisp/MacroContractPreservation.lean`: recursive template evidence, root expansion evidence, typed C-step and typed trace results.
- `NLisp/MacroReferenceModel.lean`: reference execution and finite-trace-to-`Expands` results.
- `NLisp/MacroStepSimulation.lean`: conditional trace adapters and typed trace construction.
- `MACRO_REFERENCE_MODEL_RESULTS.md`: implementation/proof boundary, bridge behavior, and reproducibility commands.

## Submission recommendation

Submit this as preliminary or ongoing work only if the application category permits it. The contribution is concrete enough to describe: a compiled Lean reference model, proved symbolic-fuel decompositions and supported recursive counter profiles, a finite reference-trace theorem, conditional typed-trace composition, and a bridge for selected C runs. Keep the universal C-correctness theorem in the future-work section. For a one-month plan, promise a bounded end-to-end slice with automatically generated copy/output/binder/scope evidence for an explicitly enumerated family, then connect those certified transitions to the existing trace theorem. Treat that as a target rather than a guaranteed completion date.

The current worktree was checked on 2026-12-02. After adding the case-row success-shape theorem and an iff contract for successor-fuel list-copy decomposition/reassembly, focused `NLisp.MacroTermination` and `NLisp.MacroCopyFuelBound` builds and `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build NLisp` completed successfully. This verifies compilation of the Lean root target, not the open universal or C-simulation claims.

## 2026-12-04 application draft (Japanese)

### Proposed title

**NLispのCマクロ展開器に対するLean参照モデルと型付きトレース検証**

### Short abstract

NLispはCで実装されたマクロ展開器を持ち、テンプレート複製、穴の置換、束縛子のfresh name生成、および構文に応じた再帰コピーを行う。本研究では、これらの処理をfuel、rename環境、fresh counterを明示したLean参照モデルとして定式化し、コピー処理と有限展開トレースに関する機械検査済みの証明を構築する。成功した参照モデルの有限トレースから展開関係を導く定理に加え、型付きステップ証拠を持つ範囲では、出力の型とscope条件を保つトレースを合成できる。さらに、実C実行の選択例を参照モデルと照合する実行可能なブリッジを用意した。現段階の結果は参照モデル上の証明および明示された条件を満たすコピー・トレースに限定され、すべてのC実行をモデルへ対応付ける定理は未完成である。本発表では証明の構成、適用範囲、ならびにC実装全体のsimulationに残る課題を報告する。

### Application claims and evidence boundary

- **Completed and compilable:** the Lean C-copy model and successor-fuel list-copy decomposition/reassembly contract; finite reference-model traces imply `Expands`; typed trace constructors compose supplied per-edge evidence; selected typed-hole, duplication, and fresh-binder examples, including a deep-profile match result that packages successful copy, validated case rows, counter equation, and binder-token evidence; an executable bridge for comparing selected C runs.
- **In progress:** a recursive symbolic-fuel counter-evidence classifier for macro calls and lambda/let/match dispatch, including arbitrary match scrutinees, two-argument lambda/let fallbacks, and let forms rejected by the binder parser or duplicate-name check. The root-derived typed match dispatcher now consumes the deepest macro-call-aware profiles to construct counter and case binder-token evidence when they accept. Atoms and flat atom lists are proved to preserve the counter for every successful symbolic-fuel copy, and accepted child profiles compose in source order. A root-driven dispatcher entry now discharges both profile flags for the concrete family with an empty-list scrutinee and one default case whose body is an atom; its typed output and scope evidence remain supplied premises. Completeness from arbitrary successful recursive copies, universal copy-output, and scope evidence remain unproved.
- **Not established:** automatic typed witnesses for every C edge, an all-input symbolic-fuel copy theorem with generated output/binder/scope evidence, and a simulation theorem for the complete C implementation. Consequently, do not claim full C-expander correctness.

### One-month objective (proposal, not a result)

The defensible one-month target is to complete and report a **nontrivial end-to-end verified slice**: close the remaining supported symbolic-fuel copy cases, generate output/counter and scope evidence for a clearly enumerated template/rule family, and connect those certified steps through the existing typed trace machinery to `Expands`, with reproducible C comparison examples. This is a plausible research milestone, but it is not yet verified or guaranteed. The full theorem for every C dispatch path and every finite C trace should remain a longer-term objective unless the missing automatic per-edge construction is solved early.

### Submission note

Use the abstract above for an ongoing-work/preliminary-results category. If the application form asks for achieved results only, omit the one-month objective from the results field and label it explicitly as planned work. After adding the case-row success-shape theorem, focused `lake build NLisp.MacroTermination` and root `lake build NLisp` completed successfully on 2026-12-02. These builds establish Lean compilation of the current proof artifacts, not completeness of the open universal copy or C-simulation claims.

### Progress on 2026-12-03

`RootExpansionEvidence.emptyScrutinee_defaultLambdaAtomListProfiles` derives both match-profile acceptance flags from a successful root copy for a concrete nested family: an empty scrutinee and one default case whose body is a lambda with a flat atom-list body. The literal macro-call family accepts a flat atom-list scrutinee satisfying `counterNeutralListHead` and default case bodies that are literal macro calls with flat atom argument lists. This turn added `RootExpansionEvidence.atomListScrutinee_defaultLiteralMacroAtomArgsRowsProfiles`, supporting any number of such default rows (at least two) and deriving each row profile from its successful sequential copy at symbolic fuel. `copyCases_defaultLiteralMacroAtomArgs_success_profiles` handles the whole scan, including the per-row fresh counter threading. The typed dispatch wrapper returns case-row validity, counter equation, and binder-token evidence, but still requires typed-output correspondence, duplicate-hole evidence, and a scope boundary. These results cover selected shapes only; arbitrary nested body shapes and automatic output/scope/typed-edge evidence remain open. Direct Lean compilation of `MacroContractPreservation.lean` and `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build NLisp` both succeeded on 2026-12-03. The C↔Lean bridge reproduced `all_equal: true` for `examples/recursive_expansion.nlisp` (2 trace edges; rank proven), `examples/math_macros.nlisp` (4 trace edges; rank proven from actual call-tree edges), and the C match fixture `examples/match_macro_rows.nlisp`. These are selected execution checks, not typed evidence for arbitrary C traces or real match pattern binders.

The same turn added `copyCasesWithMacros_twoPatternLiteralMacroAtomArgs_success_profiles` and root-derived variants for both flat-list and atomic match scrutinees. The latter matches the fixture's surface shape `match items`: it derives the atom scrutinee profile plus case profiles for a constructor-only first row and a second constructor row with atom binders, each body a literal macro call with flat atom arguments. Typed wrappers now compile for both list and atom scrutinees. For the atom variant, the wrapper derives binder-token accounting and the final counter equation from successful copies and constructs a `CTypedStep`; typed-output correspondence, duplicate-hole evidence, and a scope boundary are still supplied premises. Automatic derivation of those premises and a connection from real C event rows to the typed wrapper remain open. Direct compilation of `MacroContractPreservation.lean` and the full `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build NLisp` both succeeded. The C fixture still passes its check and reference bridge; the bridge reports all three macro events equal, two nested-output compositions, and a proven call-tree rank.

The next extension adds case bodies where a literal macro call has one nested argument list of atoms. `deriveDeepProfile_literalMacroCall_atomListArgument` constructs the profile without a caller-supplied source or acceptance flag; the successful two-row case scan supplies binder parsing and counter threading. Root-derived profile and typed `CTypedStep` wrappers compile for an atomic match scrutinee in this family. The new `examples/match_macro_nested_args.nlisp` fixture passes C checking and the C↔Lean bridge (`all_equal: true`, 3 events, 2 nested-output compositions, proven rank). The body grammar is still restricted to one counter-neutral atom list, and typed-output correspondence, duplicate-hole evidence, and scope boundary are supplied premises.

The structural profile generator now handles any finite sequence of counter-neutral atom-list arguments and is connected to successful two-row case scans, root-derived match profiles, and a typed `CTypedStep` dispatcher. The new `examples/match_macro_multi_nested_args.nlisp` fixture passes C checking and bridge replay (`all_equal: true`, 3 events, 2 nested-output compositions, proven rank). Each argument is still limited to a one-level atom list, the match has exactly two constructor rows, and typed-output/scope obligations remain supplied premises.

An audit of the current Lean module confirms that the executable deep profile classifier already has mutually recursive dispatch for lambda, let, match, literal macro calls, case rows, bindings, and child lists. Existing copier decomposition results such as `copyManyWithMacros_cons_parts_succ`, `copyCasesWithMacros_success_caseRows`, and the `*_advancingAt_*_final_counter` lemmas are used to thread symbolic fuel and fresh counters. This does **not** yet prove the requested source-free general bridge: the broad typed match dispatcher still takes profile-acceptance flags, while root-derived theorems discharge them only for enumerated shapes. In particular, successful arbitrary nested body copies do not yet imply deep-profile acceptance automatically, and typed output/scope obligations are still premises. A fresh `lake build NLisp` completed on 2026-12-03, and replay of `examples/match_macro_multi_nested_args.nlisp` again reported `all_equal: true` for all three events, with graph and rank checks proven. The immediate proof gap remains the completeness direction from arbitrary successful recursive copy (including lambda/let/match combinations) to generated profile and output/binder/scope evidence; the working tree should not be described as satisfying the full goal until that connection and the trace-level end-to-end obligations are proved.

The lambda success-to-profile path now also covers a body that is a literal macro call taking any finite sequence of counter-neutral atom lists. `copyWithMacros_lambda_literalMacroAtomLists_success_deepProfile_and_counter` builds the body source from syntax, gets lambda parameter validity from the successful copy, and composes the body's inferred advance with parameter freshening using `copyWithMacros_lambda_advancingAt_body_final_counter`. The target module and full `lake build NLisp` both pass with this theorem. This extends automatic profile construction through one lambda-to-macro-call layer; it does not establish completeness for arbitrary nested lambda/let/match bodies or remove the general match dispatcher's acceptance flags.

The root-derived profile theorem and typed dispatcher were extended to a singleton default match case containing a lambda whose body is a literal macro call over any finite sequence of safe atom lists. The caller no longer supplies either profile-acceptance flag for that shape; typed-output correspondence, duplicate-hole evidence, and `CTypedScopeBoundary` remain explicit. A C fixture with two constructor rows and lambda/macro-call bodies, `examples/match_lambda_macro_body.nlisp`, passes `nlisp check` and the C↔Lean bridge (`all_equal: true`, 3 events, 2 edge compositions, graph/rank checks proven). The fixture exercises a broader match shape than the new singleton-default Lean dispatcher, so it is execution evidence rather than an end-to-end proof for that exact fixture.

The two-row lambda-body gap was subsequently closed for the explicitly bounded shape `match (atom-list-scrutinee)` with a constructor-only first pattern, a constructor-plus-atom-binders second pattern, and one lambda per row whose body calls a known literal macro with safe one-level atom-list arguments. `RootExpansionEvidence.atomListScrutinee_twoPatternLambdaLiteralMacroAtomListsProfiles` derives both acceptance flags from the successful root copy, and `CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_twoPatternLambdaLiteralMacroAtomLists` consumes them to construct the typed match-copy package and `CTypedStep`. `CTypedProfileMatchDispatchResult.singleStepExpands` connects any such dispatch result to a one-edge finite `CTypedTrace` and `Expands`. This does not discharge typed output correspondence, duplicate-hole, or scope-boundary premises from C evidence, nor cover arbitrary nested lambda bodies, let/match inside those bodies, or arbitrary case counts. As of 2026-12-03, the target Lean module and root build pass, and the lambda-body fixture plus three existing two-row fixtures pass C checking and C↔Lean bridge replay.

The next reusable proof layer accepts recursively nested counter-neutral lists and literal macro calls as the arguments of a lambda body's literal macro call. `CounterNeutralMacroTree` captures that restricted syntax without carrying fresh-counter or profile evidence; its conversion generates the zero-advance profile source. `copyWithMacros_lambda_literalMacroRecursiveNeutralArgs_success_deepProfile_and_counter` obtains lambda parameter validity from successful copying and derives the binder-only endpoint equation. At this stage the helper was not yet connected to a two-row case scan or root-derived typed dispatch; the following addition completes those links and supplies a C fixture.

That recursive-argument family is now connected through the two-row case scan, root-derived match profiles, and typed dispatcher: `copyCasesWithMacros_twoPatternLambdaRecursiveNeutralArgs_success_profiles`, `RootExpansionEvidence.atomListScrutinee_twoPatternLambdaRecursiveNeutralArgsProfiles`, and `CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_twoPatternLambdaRecursiveNeutralArgs`. The existing single-step trace lemma yields `Expands` from the dispatch result. The new `examples/match_lambda_recursive_args.nlisp` fixture passes C checking and bridge replay (5 events, `all_equal: true`, 2 nested-output and 2 argument compositions, graph check proven); its rank status is unproved. The Lean target and root build pass. This extends the verified typed-dispatch family to nested macro calls in lambda macro arguments, while typed output/scope premises remain explicit and allocating nested forms remain outside the grammar.

The new `examples/match_let_macro_body.nlisp` fixture puts a one-binding `let` in each match row,
with literal macro calls in both initializer and body. C checking succeeds and the C↔Lean bridge
replays five events with `all_equal: true`, four edge compositions, and proven graph/rank checks.
This adds a reproducible C example for let copying and fresh-binder allocation; it does not yet
extend the Lean root-derived typed match theorem to those case bodies. The remaining proof work is
to derive their recursive profiles from the successful sequential case copy and then discharge
typed-output and scope evidence automatically from the C-side witness.

The bounded Lean family has since been extended in `NLisp/MacroLetProfileBridge.lean`:
syntax for a one-binding let with literal `identity` calls in its initializer and body generates
deep-profile evidence; successful symbolic-fuel copying supplies the fresh-counter equation. For
an atomic scrutinee and one default case of exactly that shape, a root-derived theorem discharges
the profile flags, derives case binder-token evidence and constructs a typed step with a one-edge
`Expands` result. Both the target and root Lean builds pass. This theorem does not cover the
fixture's two constructor rows; typed-output, duplicate-hole and scope premises are still supplied,
and the arbitrary recursive-body completeness theorem remains open.

The let profile and typed dispatch have since been extended to the fixture's
two-row shape: the first row has a constructor-only pattern, the second has a
constructor with atom binders, and each body is the one-binding let with
literal `identity` calls. The dispatcher decomposes the successful symbolic-
fuel root copy, generates case profile/counter/binder-token evidence and
produces a `CTypedStep`; the existing `singleStepExpands` result supplies its
finite-trace `Expands` proof. Root Lean build and C↔Lean replay pass for the
fixture. Typed-output correspondence, duplicate-hole and scope conditions
remain premises, and the result does not establish completeness for arbitrary
nested bodies or arbitrary case lists.

The case-count restriction has since been removed for this enumerated let
family: `OneBindingIdentityLetCaseRow` describes constructor patterns with
atom binders and one generated let body, and the root-derived typed dispatcher
accepts any list of at least two such rows. It decomposes the successful match
copy into the first two rows and the tail, then derives the exact sequential
counter and binder-token evidence. This is a reusable finite-list result for
the stated row grammar; arbitrary nested bodies and automatic typed-output,
duplicate-hole, and scope evidence from C events are still outside the proof.

The supported scrutinee family now includes a literal macro call with one
atomic argument. The typed wrapper builds the neutral-argument evidence
internally, combines its generated scrutinee profile with any finite list of
the enumerated let rows, and delegates copy/counter/token construction to the
existing root-derived list-scrutinee dispatcher. The C fixture
`examples/match_macro_scrutinee_let_rows.nlisp` passes checking and bridge
replay (six traces, all C/reference results equal, graph/rank proven). This
remains evidence for that executable fixture, not automatic extraction of the
typed/scope premises from its C trace.

The typed nested-row fixture family now includes a second self-reading Lean
dispatch proof for `examples/match_typed_nested_let_rows.nlisp`. Each of its
two case bodies contains a one-binding let with literal `identity-int` calls
in both initializer and body. The copy allocates four fresh binders in
sequence across the two rows; `typedLetAutoDispatch_succeeds` and
`typedLetAutoDispatch_expands` prove reader-based typed-output recognition and
a finite `Expands` trace from the generated dispatch. The companion
`examples/match_typed_lambda_rows.nlisp` now has the same end-to-end result for
two lambda case bodies: the first calls `identity-int` on its lambda
parameter, while the second calls it on a freshly bound match-pattern
variable. `typedLambdaAutoDispatch_succeeds` and
`typedLambdaAutoDispatch_expands` prove reader-checked typed output, automatic
dispatch, and finite `Expands`; the root copy allocates lambda and pattern
binders sequentially. A third closed fixture,
`examples/match_typed_nested_match_rows.nlisp`, has a nested match in the
first outer case body. Its inner case binders are copied before the later
outer-row binders, and `typedNestedMatchAutoDispatch_expands` proves the
reader-checked automatic dispatch yields `Expands`. This demonstrates the
match-inside-match recursive classifier path alongside lambda and let. These
examples still do not establish completeness for arbitrary nested copy shapes
or derive every typed/scope premise directly from a C trace.

The generated case-row grammar now also permits a lambda body that calls a
literal macro over recursively counter-neutral arguments, and rows may mix
that form with the supported let body. Its typed dispatcher keeps the
arbitrary finite-row profile generation and list-scrutinee copy decomposition.
The combined C fixture `examples/match_macro_scrutinee_lambda_rows.nlisp`
passes checking and bridge replay (four traces, all results equal,
graph/rank proven). This remains an explicit grammar family: lambda parameter
distinctness and neutral argument structure are premises in its descriptors,
and it does not establish completeness for every successful nested copy.

The root match bridge now also has a self-reading entry point:
`CTypedStep.tryAutoMatchTemplateOfRoot` parses a successful
`RootExpansionEvidence`, derives profiles from its list scrutinee and every
case row, then builds the recursive copy, counter, binder-token, scope, and
typed-step evidence without caller-supplied structural profiles, copy output,
or acceptance flags. Its supported root shape is a list-valued scrutinee with
at least two rows and a dedicated nonmacro, nonhole `match` head; recursive
children must be accepted by the generated neutral/macro/lambda/let/match
profile classifiers, and typed output must be accepted by the reader and
correspond to the typed contract. The copied typed fixture
`examples/match_typed_nested_rows.nlisp` now has a closed Lean proof that this
outer dispatcher succeeds and yields an `Expands` trace. The module also has
separate profile-only probes for a lambda over a neutral `+` argument and for
a let body with literal macro calls in its initializer and body. Those probes
are distinct from the closed lambda, let, and nested-match fixture theorems
described above.
The 17-test C↔Lean bridge suite passes. The paper claim remains bounded to the
accepted profile grammar: this does not prove that every successful C
`matchRule` execution is classified or that every C event has typed/scope
evidence.
