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
- **In progress:** a recursive symbolic-fuel counter-evidence classifier for macro calls and lambda/let/match dispatch, including arbitrary match scrutinees, two-argument lambda/let fallbacks, and let forms rejected by the binder parser or duplicate-name check. The root-derived typed match dispatcher now consumes the deepest macro-call-aware profiles to construct counter and case binder-token evidence when they accept. Atoms and flat atom lists are proved to preserve the counter for every successful symbolic-fuel copy, and accepted child profiles compose in source order; completeness from arbitrary successful recursive copies, universal copy-output, and scope evidence remain unproved.
- **Not established:** automatic typed witnesses for every C edge, an all-input symbolic-fuel copy theorem with generated output/binder/scope evidence, and a simulation theorem for the complete C implementation. Consequently, do not claim full C-expander correctness.

### One-month objective (proposal, not a result)

The defensible one-month target is to complete and report a **nontrivial end-to-end verified slice**: close the remaining supported symbolic-fuel copy cases, generate output/counter and scope evidence for a clearly enumerated template/rule family, and connect those certified steps through the existing typed trace machinery to `Expands`, with reproducible C comparison examples. This is a plausible research milestone, but it is not yet verified or guaranteed. The full theorem for every C dispatch path and every finite C trace should remain a longer-term objective unless the missing automatic per-edge construction is solved early.

### Submission note

Use the abstract above for an ongoing-work/preliminary-results category. If the application form asks for achieved results only, omit the one-month objective from the results field and label it explicitly as planned work. After adding the case-row success-shape theorem, focused `lake build NLisp.MacroTermination` and root `lake build NLisp` completed successfully on 2026-12-02. These builds establish Lean compilation of the current proof artifacts, not completeness of the open universal copy or C-simulation claims.
