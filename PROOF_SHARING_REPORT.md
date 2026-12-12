# Proof Sharing for Typed Hygienic Macro Expansion: Status Report

**Status:** implementation and formalization in progress. This report records
the current evidence; it is not a claim that general binding-interface reuse
or end-to-end compressed certificates have been completed.

## Current poly certificate and tree/shared comparison (2026-12-12)

The `polymorphism.nlisp` certificate now passes the normal `verify_lean.py`
generation and verification path in tree format. Its generated proof compiles
and audits 253 Lean theorems. The formerly resource-bound
`lowered_source_matches` composition now uses per-function lookups and small
list-length goals; its audited dependencies are the existing standard axioms
`propext`, `Lean.ofReduceBool`, `Quot.sound`, and `Classical.choice`.

Ran `tools/benchmark_certificates.py` for one repetition of both formats on
this example, recording raw measurements in
`benchmarks/tree-vs-shared-dag-polymorphism-2026-12-12.csv`. Both certificate
generation, verification with C reexecution, and independent verification
passed. Tree measured 195,442 certificate bytes and 59.20 s generation; shared
DAG measured 209,763 bytes and 63.25 s. Sampled peak RSS was about 857 MB in
both cases. The shared proof contained 3 DAG entries; the tree proof contained
1 certificate node. This input has no macro trace steps, so the 7.3% shared
certificate size increase is an expected non-shareable case, not evidence of
a general compression gain. The harness records interface bits as
`not_measured`; the run uses one repetition and does not replace the required
multi-family, repeated-run evaluation. Lean 4.8.0 / Lake 5.0.0 were used.

## r29 three-edge heterogeneous chain checked by direct shared-DAG verifier (2026-12-08)

Extended direct shared-DAG construction to three heterogeneous parameterized
steps. The table contains three checked `macroStep` entries, a `.trans 0 1`
summary for the first two steps, and `.trans 2 3` to compose that summary with
the third step. The theorem proves the direct checker accepts the table and
reports the whole chain's source and target. Regression and axiom audit pass;
the theorem depends on `[propext, Quot.sound, Classical.choice]`. Local module
build and direct elaboration passed, and focused CTest passed 2/2 (`lean_build`
0.94s, transport test 6.23s; total 7.17s). Transferred source, test, and records
to Termux `NLisp-verify-r7`; all four local/remote SHA-256 values matched.
Debian PRoot Lean 4.8.0 built the target and elaborated the regression
successfully. A recursive arbitrary-length producer and size-reduction result
remain open.

## Structural shared-DAG size measurement (2026-12-12)

The Python generator now mirrors the Lean `sharedDAGBits` recurrence and writes
the resulting value as `shared-dag-model-bits` in generated proof metadata.
Benchmark metrics report this structural bit count alongside emitted
certificate bytes, proof-body bytes, and shared-DAG payload bytes. A UTF-8
sample with all four entry constructors agrees exactly at 198 bits between Python and Lean; the direct
Lean test, Python regression, generator/checker integration test on
`examples/macros.nlisp`, and Python syntax checks pass. A full `by decide`
equation for the larger macro example exceeded Lean's default 200000-heartbeat
limit, so the production proof does not include that redundant computation.
This count describes the reconstructed Lean DAG structure; it is not the
emitted source byte count and excludes the textual effect of named shared-tree
aliases. The complete wire-format size theorem remains open.

Reran one updated-harness shared-DAG measurement for `examples/macros.nlisp`
after adding the explicit rule dependency list to the checked process
certificate. Generation, verification with C reexecution, and independent
verification all passed. The artifact is 231432 bytes, its proof body is
463648 bits, its shared-DAG payload text is 26712 bits, and the structural
Lean/Python model reports 23364 bits over 39 entries with four rule
dependencies. Times were 46.233 s for generation, 46.421 s for verification
with reexecution, and 46.281 s for independent verification. Raw rows and the
emitted certificate are saved in
`benchmarks/shared-dag-model-size-macros-2026-12-12/`. This is a single-run,
single-example measurement, not a repeated benchmark result.

The shared process wrapper now uses `CheckedSharedExpansion` instead of the
auto-extraction wrapper and stores the emitted `ruleFootprint` in its checked
`ruleDependencies` field. Lean checks that every DAG macro row has a matching
record, no unused record is present, each typed macro name/arity matches its
rule AST, and each origin/rule pair belongs to the normalized source rule
environment. Both the generator/checker integration test and end-to-end CLI
generation plus independent replay pass. This wires the rule dependency slice
of the binding interface into the checked process structure. Hole contracts,
external/rigid/generated bindings, and input/output type fields remain to be
emitted and checked.

`TypedRuleContractInfo.holeContracts` derives zero-based hole descriptors from
each dependency's ordered input-type list. `shared_typed_rule_hole_contracts`
proves that every checked process dependency decodes to matching macro name
and arity, that the slots form a consecutive sequence from zero, and that the
hole-contract types retain exactly the input-type sequence. The process module
build and direct test pass; axiom dependencies are
`[propext, Classical.choice, Quot.sound]`. The theorem is kept generic instead
of being instantiated in every large generated certificate: adding that
per-certificate theorem pushed `recursive_expansion.nlisp` beyond the bridge's
90-second subprocess timeout. Explicit `BindingInterface.holeContracts`
serialization and binding-use extraction remain open. Following this Lean
change, the complete `lean_build` fixture passed in 138.46 s and the focused
process-certificate CTest passed (2/2 including `lean_build`). The complete
CLI generation and independent replay test passed afterward in 41.09 s.

The symmetric right-operand theorem,
`readTyped_add_right_variable_selects_nameEntry`, now maps a direct typed
variable to source path `[2]` and recovers its exact environment row and
binding identity. A theorem-application regression and axiom audit are
included; its audit matches the left theorem's
`[propext, Quot.sound, Classical.choice]`. Both sides still assume an
integer-only type interpretation and explicit selected-entry/lexical facts.
The construction is still specialized to three edges; a recursive arbitrary-
length producer and a size-reduction result remain open.

## r28 two-edge heterogeneous chain checked by direct shared-DAG verifier (2026-12-08)

Connected heterogeneous parameterized edges directly to
`SharedDAGCertificate` and the prefix-based `checkSharedDAG` verifier. The
new theorem constructs a table with two checked `macroStep` rows and one
`.trans 0 1` row; it proves both that the checker accepts this table and that
the reported root endpoints equal the realized abstract chain endpoints.
The regression is polymorphic over the two edges and their rule environment.
The theorem audit is `[propext, Quot.sound, Classical.choice]`. Local module
build and direct test elaboration passed; focused CTest passed 2/2 (`lean_build`
1.04s, transport test 6.19s; total 7.24s). Transferred source, test, and
records to Termux `NLisp-verify-r7`; all four local/remote SHA-256 values
matched. Debian PRoot Lean 4.8.0 built the target and elaborated the regression
successfully. Termux had 5.4 GiB RAM, 1.6 GiB available, and 1.6/6.0 GiB swap
used after the run. This establishes a direct shared-DAG checking path for
two heterogeneous parameterized steps. It does not yet show a size reduction
against the corresponding tree certificate or cover arbitrary-length
heterogeneous chains.

## r27 checked tree certificates for heterogeneous parameterized chains (2026-12-08)

Added `parameterized_edge_has_checked_certificate` and
`heterogeneous_parameterized_chain_has_checked_certificate`. Each edge is
reified as an existing `ExpansionCertificate.macroStep`; chain composition
uses the existing `.trans` certificate constructor and proves its join
equality, yielding a certificate accepted by the legacy total checker. The
regression builds a checked certificate for two independently supplied
parameterized edges, and the theorem audit is `[propext, Quot.sound,
Classical.choice]`. Local module build and direct test elaboration passed;
focused CTest passed 2/2 (`lean_build` 1.22s, transport test 5.96s; total
7.21s). Transferred source, regression, and records to Termux
`NLisp-verify-r7`; all four SHA-256 values matched. Debian PRoot Lean 4.8.0
built the target and elaborated the certificate regression successfully. This
is a tree certificate, not yet a compressed shared-DAG certificate. Termux
had 5.4 GiB RAM, 1.7 GiB available, and 1.6/6.0 GiB swap used after the run.

## r26 cross-instantiation of heterogeneous parameterized chains (2026-12-08)

Added `ParameterizedExpansionEdge.recode`, which transports each edge's
selected rule membership, copier dispatch-safety proof, and reference-fuel
bound between two `BindingCode` realizations of one abstract rule environment.
Induction lifts this to `HeterogeneousParameterizedExpansionChain.recode`,
allowing different parameterized rules and bodies at each step. The resulting
`expands_heterogeneous_parameterized_chain_cross_instantiations` theorem
produces actual `Expands` derivations in both concrete environments. The
regression composes two independently supplied edges and projects the second
environment's semantic derivation. Local target build and direct test
elaboration passed; focused CTest passed 2/2 (`lean_build` 1.47s, transport
test 6.43s; total 7.92s). The theorem audit is `[propext, Quot.sound,
Classical.choice]`, inherited from checker soundness. Transferred source, test,
and records to Termux `NLisp-verify-r7`; all four local/remote SHA-256 values
matched. Debian PRoot Lean 4.8.0 built the target and elaborated the updated
regression successfully. After the run Termux had 5.4 GiB RAM, 1.7 GiB
available, and 1.6/6.0 GiB swap used. The result remains limited to parameterized
macro edges; it does not transport generated binders or typed interface
evidence.

## r25 heterogeneous parameterized expansion composition (2026-12-08)

Added `ParameterizedExpansionEdge`, packaging one production-backed
parameterized macro edge with its own parameter list, body, successful hole
match, selected rule membership, dispatch-safety premise, and copier fuel
bound. `HeterogeneousParameterizedExpansionChain` composes such edges even
when adjacent invocations use different parameterized rules and bodies;
`expands_heterogeneous_parameterized_chain` derives the actual production
`Expands` relation. This generalizes composition beyond a single fixed
parameter/body while keeping joins explicit. The regression composes two
independent edge witnesses under one rule environment. Local Lean module build
and direct regression elaboration passed. Focused local CTest passed 2/2
(`lean_build` 0.37s, transport regression 6.37s; total 6.76s). Debian PRoot
Lean 4.8.0 on Termux
also built the target and elaborated the regression (exit code 0); the two
transferred files had matching SHA-256 hashes. The new theorem composes
parameterized macro edges only; it does not yet cover arbitrary macro
dispatch, generated binders, type preservation, or inferred interface
compatibility. The new chain theorem's axiom audit is
`[propext, Quot.sound, Classical.choice]`, inherited from the production
checker-to-`Expands` soundness path. After remote verification, Termux showed
5.4 GiB RAM, 1.7 GiB available, and 1.6/6.0 GiB swap used.

## r17 witnessed C-entry resolution (2026-12-08)

`resolveTypedOccurrenceFromEntriesWithWitness` now returns evidence tied to the
exact `CNameResolution.Entry` selected by the typed AST de Bruijn index. The
result records the selected-index equation, name and origin agreement, role
validity, and that role realization equals the selected concrete identity.
Callers must provide a classifier that returns the role validity and
realization proof, so an arbitrary unverified role cannot be attached to the
entry. Origin remains an explicit caller policy because the C entry contains
no origin field. A concrete identity-4/external-slot-0 regression elaborates;
local focused CTest passed 2/2 (126.57s). All four source/test/record hashes
matched after r17 transfer. Debian PRoot Lean 4.8.0 built all 13 targets and
directly elaborated Abstraction successfully; the resolver-list length audit
includes `[propext, Classical.choice, Quot.sound]`. Termux reported 5.4 GiB
RAM, 1.6 GiB available, and 1.6/6.0 GiB swap in use. This closes the
individual-entry witness gap only; it does not establish completeness of
role/origin metadata or transport of full `Expands` derivations. Remote CTest
and C/Python integration remain unrun.

## r18 finite interface role classification (2026-12-08)

Added `interfaceBindingCandidates`, which enumerates external, rigid, and
generated roles named by a `BindingInterface`, and
`classifyInterfaceBindingIdentity`, which searches those candidates plus the
builtin role and returns validity and exact-realization evidence. The
`resolveTypedOccurrenceFromInterface` path binds this search to the exact C
name entry selected by the typed occurrence, avoiding an arbitrary role
classifier callback in this path. A regression resolves concrete identity 103
to external slot 33. Local module build and direct Abstraction elaboration
passed; focused CTest passed 2/2 (`lean_build` 114.70s, Abstraction 11.36s;
total 126.08s). Classification is complete only relative to roles present in the
interface; role inference from expansion derivations, origin extraction, and
full `Expands` transport remain open. The classifier and resolver axiom audit
is `[propext, Quot.sound]`. r18 was transferred as one source/test/records
batch with all four SHA-256 values matching. Debian PRoot Lean 4.8.0 built all
13 targets and elaborated Abstraction successfully. `free -h` reported 5.4 GiB
RAM, 1.7 GiB available, and 1.6/6.0 GiB swap used. Remote CTest and C/Python
integration remain unrun. A records-only archive with the final CTest result
was prepared, but subsequent SSH/SCP reconnects were refused; the remote copy
of the report does not yet include that final local CTest result.

## r20 finite-search soundness and uniqueness (2026-12-08)

Added `findValidBindingRoleRealizing_sound` and
`classifyInterfaceBindingIdentity_sound`: every returned classification is
among the searched roles and carries validity plus exact realization evidence.
Combined that with the previously proved injectivity of realization on valid
roles to prove `classifyInterfaceBindingIdentity_unique`. The concrete
Abstraction regression now fixes the classifier output to external slot 33
and proves uniqueness through the theorem. Local module build and direct Lean
elaboration passed; focused CTest passed 2/2 (`lean_build` 116.70s, Abstraction
11.48s; total 128.24s). The soundness and uniqueness audits include
`[propext, Quot.sound, Classical.choice]`; the source of the choice dependency
should be reduced or justified in the final axiom audit. Focused CTest passed
2/2 (`lean_build` 116.70s, Abstraction 11.48s; total 128.24s). r20 source,
test, and records transferred in one archive with all four SHA-256 values
matching. Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated
Abstraction successfully; remote memory after the build was 5.4 GiB RAM with
1.7 GiB available and 1.6/6.0 GiB swap used. Final record synchronization is
pending.

## r21 remove classical choice from finite-search proofs (2026-12-08)

Changed the classifier's returned value from a dependent sigma to the named
`ValidBindingRoleResolution` structure. The first axiom audit still contained
`Classical.choice`; inspection showed it came from theorem-side `by_cases`
over `BindingInstantiation.Valid` without a local decidability instance.
Supplying the instance by cases on `AbstractBinding` removed
`Classical.choice` from finite-search completeness/soundness and classifier
soundness/uniqueness. Their remaining audit is `[propext, Quot.sound]`.
Direct Abstraction elaboration passes; focused CTest passed 2/2 (`lean_build`
121.50s, Abstraction 12.10s; total 133.63s). r21 source/test/records
transferred with all four SHA-256 values matching. Debian PRoot Lean 4.8.0
built all 13 targets and directly elaborated Abstraction successfully; remote
memory after the build was 5.4 GiB RAM, 1.7 GiB available, and 1.6/6.0 GiB
swap used. A records-only synchronization with the remote result is pending.

## r22 interface-derived origin metadata (2026-12-08)

Removed the caller-provided `originOf` function from
`resolveTypedOccurrenceFromInterface`. `interfaceOriginOfBinding` looks up
external and rigid origin fields by their abstract role; builtin and generated
roles map to `none`. `interfaceOriginOfEntry` uses the same valid identity
classification as role resolution, so origin cannot be selected independently
of the witnessed role. The regression confirms concrete identity 103 resolves
to external slot 33 and interface origin `some 2`. Local module build and
direct Abstraction elaboration passed; focused CTest passed 2/2 (`lean_build`
121.32s, Abstraction 11.93s; total 133.26s). This derives origin from an
existing interface; complete construction of that interface from production
expansion evidence remains open. r22 source/test/records transferred in one
archive with all four SHA-256 values matching. Debian PRoot Lean 4.8.0 built
all 13 targets and elaborated Abstraction successfully; remote memory was 5.4
GiB RAM, 1.7 GiB available, and 1.6/6.0 GiB swap used. A records-only
synchronization with the remote verification result remains pending.

## r23 origin adapter correctness (2026-12-08)

Added `interfaceOriginOfEntry_eq_of_valid_binding`. Given a candidate abstract
role that is valid and realizes the selected C entry identity, classifier
completeness ensures the finite search succeeds, classifier uniqueness fixes
the returned role, and the origin adapter returns that role's interface
origin. The Abstraction regression checks identity 103 / external slot 33 /
origin `some 2`. The theorem audits as `[propext, Quot.sound]`; local module
build and direct Abstraction elaboration pass. Focused CTest passed 2/2
(`lean_build` 120.97s, Abstraction 12.22s; total 133.23s). Its assumptions require a
correct candidate in the supplied interface; complete production metadata
extraction remains open. r23 source/test/records transferred with all four
SHA-256 values matching. Debian PRoot Lean 4.8.0 built all 13 targets and
elaborated Abstraction successfully; remote memory was 5.4 GiB RAM, 1.6 GiB
available, and 1.6/6.0 GiB swap used. A final records-only synchronization
with this result is pending.

## r24 compose reader output with witnessed interface resolution (2026-12-08)

Added `readTypedAtom_buildsInterfaceOccurrence`. For a nonliteral atom whose
name resolves through `CNameResolution.findName`, it composes the existing
reader/index theorem with the interface role and origin guarantees, yielding
the actual typed variable, exact C-entry selection, and a
`WitnessedTypedOccurrenceResolution` at source path `[]`. The regression
instantiates identity 103 / external slot 33 / origin `some 2`. Direct
Abstraction elaboration passed. The new theorem audits as
`[propext, Quot.sound, Classical.choice]`. Follow-up `#print axioms` probes
localize `Classical.choice` to the complete `readTyped` dispatcher (and
`readTypedLet`), not to the lexical literal readers: `readFloatLiteral` audits
as `[propext, Quot.sound]`, while `readCharacterLiteral` has no axioms. Focused
CTest passed 2/2 (`lean_build` 123.29s,
Abstraction 12.76s; total 136.07s). r24 source/test/records transferred with
all four SHA-256 values matching. Debian PRoot Lean 4.8.0 built all 13 targets
and elaborated Abstraction successfully; remote memory was 5.4 GiB RAM,
1.6 GiB available, and 1.6/6.0 GiB swap used. A final records-only archive
was uploaded, but extraction/hash confirmation of this last record update
remains pending.

## r19 finite-search completeness (2026-12-08)

Added `findValidBindingRoleRealizing_complete` and
`classifyInterfaceBindingIdentity_complete`. A role that occurs in the finite
candidate list, is valid for the instantiation, and realizes the selected
concrete identity is sufficient to guarantee that the executable search
succeeds. The regression now proves classification success from external
slot 33's candidate membership and then checks the resulting identity 103
annotation. Local module build and direct Abstraction elaboration passed; the
focused CTest selection passed 2/2 (`lean_build` 114.74s, Abstraction 11.31s;
total 126.12s). The completeness theorem audits as `[propext, Quot.sound]`.
The r19 source/test/records archive was transferred and all four SHA-256
values matched. Debian PRoot Lean 4.8.0 built all 13 targets and directly
elaborated Abstraction successfully; remote memory after the build was 5.4 GiB
RAM with 1.7 GiB available and 1.6/6.0 GiB swap in use. A records-only update
including this remote result remains to be synchronized.

## Research question and intended claim

The project studies when a checked derivation for typed hygienic macro
expansion can be reused under another binding environment. A reusable object
must preserve macro-rule selection, captured external references, rigid
definition-site identities, generated-binder freshness, type boundaries, and
the expansion semantics checked by NLisp. A certificate format should share
derivation structure without asking the trusted checker to reconstruct the
expanded tree.

The intended results are: a sufficient binding interface for transporting
derivations; necessity witnesses for information that cannot be omitted; a
sound interface-aware compressed certificate checker; and bounds for encoded
size and checking cost. The current results establish foundations and several
restricted witnesses, but do not yet prove those general claims.

## Formalization map

The Lean development is under `NLisp/ProofSharing/` and is imported by
`NLisp.lean`.

| Concern | Main modules | Current verified result | Scope boundary |
|---|---|---|---|
| Abstract binding identities | `AbstractSyntax`, `Instantiation` | Rigid, external, and generated roles; realization laws; fresh-offset schedules and collision separation; for valid same-instantiation bindings, abstract reference equality iff realized token equality | A `BindingCode` is supplied. It is not yet inferred and checked as a complete environment interface; lexical declaration/use correspondence and cross-environment reference preservation remain open. |
| Interface records | `BindingInterface`, `InterfaceExtraction`, `TemplateFootprint` | Candidate rule, hole, external, rigid, generated, and type fields; structural checks; ordered rule-dependency extraction | No complete semantic compatibility checker for all fields. |
| Derivation templates | `DerivationTemplate` | Exact abstraction/instantiation round trip; direct template checking agrees with the existing tree checker; `checkTemplateDirect_macroFree` accepts macro-free well-formed templates under every binding code | General macro-step transport is not established by the macro-free theorem. |
| Rule and copier transport | `RuleTransport`, `AbstractCopierTransport` | Rule-match branch selection is invariant under identity realizations; literal and captured-hole examples; exact copier output for branching ordinary-dispatch trees with external holes and no renames; one- and two-binder cases map same-named uses at any finite nested-list depth to generated offsets `.generated 0` and `.generated 1` | No arbitrary nested macro dispatch, general generated-binder transport, lexical shadowing/scope proof, or whole derivation theorem. |
| Necessity witnesses | `InterfaceNecessity` | Production-checker examples show that output origins and final fresh counters cannot be omitted under the stated observation models | These witnesses do not prove global minimality or exclude deriving the data from other evidence. |
| Shared certificate | `CompressedCertificate`, `SharedDAG` | Direct exact-environment DAG checking, reference rejection, soundness, and correspondence between accepted DAG entries and legacy tree certificates | No versioned interface-aware certificate or cross-environment reuse checker. |
| Size and cost | `CertificateSize`, `SharedDAGCost`, `SharingFamilies`, `TerminatingFamily`, `GeneratedBinderFamily` | Bit accounting for the exact DAG baseline; repeated-reference and terminating branching families; partial operation-cost bounds | Not a complete polynomial bit-cost theorem for a generalized checker. Some concrete-endpoint families retain expanded trees in entries. |

## Proof and axiom audit

The focused Lean source tests use `#print axioms`. Audited proof-sharing
theorems report only Lean's standard `propext`, `Quot.sound`, and
`Classical.choice`; no project-defined axiom or admitted proof was observed in
those audits. Specific theorem dependency sets vary. For example,
`checkTemplateDirect_macroFree` reports `[propext, Quot.sound]` through the
existing tree equality decision procedure. The general project axiom audit is
not complete, so the focused result must not be read as an audit of every
legacy semantic theorem.

An additional identity-preservation lemma proves that, for valid abstract
bindings in one `BindingInstantiation`, their realized token IDs are equal
exactly when the abstract binding references are equal. With explicit
per-token witnesses, the same equivalence relates abstracted atom references
to the original concrete token IDs. Both new lemmas report only `propext`.
This closes neither lexical binder/use resolution nor visibility or
cross-instantiation reference transport.

## Size and checker-cost evidence

For the current `SharedDAGCertificate`, the encoded-size function charges
entry tags, endpoint trees, lists, macro counters, reference indices, entry
count, and a list terminator. The repeated-reference family has a linear
number of DAG entries and an exponentially large explicit tree unfolding;
for the fixed seed, the shared representation is strictly smaller from depth
16 onward. A terminating macro family also has exactly `2^depth` inert leaves.

These results do not yet establish the target end-to-end compression theorem.
The exact-environment DAG stores concrete endpoints, and some terminating
family tables therefore cost at least as much as the expanded leaves. The
generated-binder exponential family has not yet been connected to a compact
interface-aware certificate. The cost model also omits internal copier work,
bit-level string comparison, and future interface/freshness checks.

## Executable integration and verification

The C/Python bridge now offers `tree` and `shared` expansion formats. Its
history-to-DAG generator emits a `shared-dag-v1` process certificate that
Lean checks directly through `CheckedAutoSharedExpansion` and
`checkSharedDAGWithExtractedRuleFootprintFresh`; rule dependencies are derived
from checked macro rows rather than supplied as a sidecar. Independent replay
rebuilds the proof from the bundle and passes with an intentionally invalid C
executable path, confirming that replay does not invoke the expander. Focused
CLI generation/replay and format-selector tests have passed. Negative checks
cover malformed certificates, extra axioms/`sorryAx`, and incompatible mode
selection. This is exact-environment DAG validation: cross-environment reuse
through the full binding interface is still not implemented.

The latest recorded broad local CTest run covered 51 tests:

- 50 tests passed; `poly_bridge` was the sole failing test group.
- The three `poly_bridge.py` examples exceeded 180s timeouts. An unbounded
  `polymorphism` attempt was killed with status 137 while checking generated
  module Part44, so the result is a resource failure, not a proof rejection.
- The dedicated shared-DAG CLI generation and independent replay cases passed
  separately (2/2, 65.72s on the then-current source).

The Lean build fixture completed all 76 targets in the broad run. Later focused
Lean tests and the current `+`, `-`, `<` occurrence-path regression also pass;
see the dated entries below. The current full project suite has not been
rerun after the latest changes. CRLF-aware `git diff --check` passed on the
latest recorded check.

## Termux verification environment

The auxiliary host is a Termux SSH service on port 8022 with a Debian Trixie
aarch64 PRoot environment and Lean 4.8.0. Earlier snapshots passed the full
Lean library build and focused proof-sharing sources. The latest r12 transfer
matched hashes for the module, regression, and research records; the Debian
PRoot build completed all 13 targets and the updated Abstraction test
elaborated successfully. `free -h` before and after reported 5.4 GiB RAM total,
1.6 GiB available, and 1.6/6.0 GiB swap used. Termux does not currently
provide a usable Debian Python/CMake integration path: Android's shared Python
cannot link inside Debian, so remote C/Python replay remains unverified.

An earlier remote `polymorphism` attempt reached about 2.10 GiB RSS and
exhausted available memory before SSH disconnected. That interrupted run is
not counted as a pass. SSH is currently reachable and was used for r12; this
does not change the resource limit observed on the large example.

## Open obligations before publication

1. State and prove a general semantic compatibility condition sufficient to
   transport macro rule choice, definition-site resolution, hole typing,
   nested copying, generated binders, and whole `Expands` derivations.
2. Prove item-by-item necessity and sufficiency for the complete interface,
   including types, visibility, references, freshness profiles, and source
   boundaries.
3. Extend the existing versioned exact-environment DAG and total direct
   checker with binding-interface-aware compatibility and cross-environment
   reuse; the current format validates DAG references and rule footprints but
   has no complete interface-aware transport layer.
4. Prove generalized checker soundness and a complete bit-level polynomial
   cost bound, including copying, string comparison, interface matching,
   freshness, summary construction, and reference resolution.
5. Complete integration and independent replay coverage for the current
   exact-DAG C/Python path, then extend it to interface-aware reuse while
   preserving rejection versus resource-limit `Unknown` behavior.
6. Add negative mutations for every interface and DAG invariant, and run
   reproducible comparisons of tree, exact DAG, alpha-normalized DAG,
   rule-lemma reuse, and interface-based sharing.
7. Resolve the `poly_bridge` timeouts through algorithmic decomposition or a
   justified resource-policy change, then rerun the full test suite.
8. Repeat the Termux build and tests after each source change, record memory
   and toolchain data, and clearly separate host capability from the limits of
   the local and remote environments.

The task checklist in `PROOF_SHARING_TASKS.md` contains the finer-grained
proof, implementation, and verification history.

Latest focused verification after the identity-preservation lemmas: the
Abstraction Lean source test passed, and its CTest selection passed both the
Lean build fixture and `lean_proof_sharing_abstraction` (2/2; 95.47s total).
That source change has not been transferred to Termux: a fresh SSH check to
the configured host was refused on port 8022. Remote verification for this
incremental change remains pending host availability.

The follow-up singleton binder/reference bridge builds in
`NLisp.ProofSharing.RuleTransport`, and its direct Lean source test passes.
Its axiom audit includes standard `propext`, `Quot.sound`, and
`Classical.choice` through inherited production copier evidence. The result
is restricted to one generated binder and same-spelled body references; it
does not resolve nested scope paths or shadowing. Termux verification remains
pending because the SSH endpoint is unavailable.
The RuleTransport CTest selection also passed its Lean build fixture and the
dedicated source test (2/2; 42.33s total). A reconnect attempt after this
change was refused on port 8022.
After extending the same result to a flat list of body uses, the direct Lean
test passed and RuleTransport CTest again passed 2/2 (42.84s total). The
updated theorem inherits `[propext, Quot.sound, Classical.choice]`; a fresh
SSH check was refused on port 8022, so this newest source is not yet
Termux-verified.
The result was then extended across all finite nesting depths of the
reference-only body grammar. Its direct Lean test passed, and CTest passed the
Lean build fixture plus RuleTransport source test (2/2; 42.96s total). The
axiom dependencies remain the inherited standard trio; Termux is still
unavailable at port 8022.

A two-binder extension now distinguishes generated offsets 0 and 1 under a
distinct-name premise and carries the copier result through every finite
nested-list depth. Its direct Lean source test and CTest selection passed
(lean build fixture plus RuleTransport test, 2/2; 43.30s total); its axiom
audit reports inherited standard `propext`, `Quot.sound`, and
`Classical.choice`. This is still not a lexical shadowing proof. The latest
SSH check was refused on port 8022, so the two-binder extension is not
Termux-verified.

The Python shared-DAG prototype exposed a mutable-list alias: later edits to
the working endpoint also changed an earlier `refl` table entry. The generator
now stores a shallow snapshot of the initial list endpoint. The focused
generator/checker/endpoint test passed, and the complete `lean_bridge` CTest
selection passed (Lean build fixture plus bridge suite, 2/2; 616.88s total).
`python3 -m py_compile tools/verify_lean.py tests/lean_bridge.py` passed. The
legacy `git diff --check` command reports CRLF whitespace across pre-existing
modified files; use `git -c core.whitespace=cr-at-eol diff --check` for this
worktree. The shared-DAG proof remains a prototype helper tested from Python;
it is not yet selectable as a production CLI certificate mode. Current Termux
SSH attempts still receive `Connection refused`, so this source revision has
not been copied or verified on the ARM64 host.

After recording the DAG generator fix, all proof-sharing Lean CTest sources
were rerun locally: `ctest --test-dir build -R '^lean_proof_sharing_'` passed
17/17 tests in 31.78s, including negative certificates, SharedDAG soundness,
size/cost modules, and the two-binder transport tests. This does not close the
open general cross-environment interface claims or the full suite's
polymorphism resource issue.

After the Termux SSH endpoint became reachable again, the current local source
snapshot was archived and copied to a fresh Debian PRoot checkout at
`/root/NLisp-verify`; the Python bridge files' SHA-256 values matched the local
copies. Debian reported Lean 4.8.0 aarch64, Termux RAM 5.4 GiB total with 1.6
GiB available and 1.0/6.0 GiB swap used at connection time. `lake build`
completed all 76 targets, CMake configured and the C CLI built, and the
ProofSharing CTest selection passed 17/17 in 93.90s. The Python shared-DAG
generator/checker/endpoint test also passed in 18.15s using a small Lake
wrapper, because resolving Termux's `/usr/bin/lake` symlink directly changes
the executable name to `elan` and breaks `lake env`. These results verify the
transferred snapshot only; no full Termux CTest run has been made. Later local
edits must be retransferred before they can be included in remote evidence.

### Termux polymorphism retry (2026-12-05)

- Retried `examples/polymorphism.nlisp --mode poly` in the transferred Debian
  PRoot tree using Lean 4.8.0 and a persistent background job. The verifier
  advanced to `Part49` (from 51 generated modules), beyond the prior local
  status-137 point at `Part48`.
- At the last successful SSH sample, the `Part49` Lean process was still
  running at about 2.05 GiB RSS. Termux reported 5.4 GiB RAM total, 63 MiB
  free, 289 MiB available, and 3.2/6.0 GiB swap used. Immediately afterward,
  SSH port 8022 began refusing connections. The exit-status file and final
  certificate could not be collected, so this run is interrupted and is not
  counted as a pass. Check the persistent remote log/status and whether sshd
  recovered before retrying; do not launch a duplicate while state is unknown.

The local negative suite now also exercises rejection of duplicate rule
dependency keys, hole-contract slots, external slots, rigid identities, and
generated-binder offsets, plus offsets outside the declared fresh interval.
`lake env lean tests/ProofSharing/Negative.lean` passed, and its focused CTest
selection passed 2/2 (Lean build fixture and negative suite). These checks
cover only the structural interface validator; semantic freshness, type and
source mismatch checks remain open. This latest test change has not been
transferred to Termux because SSH is still unavailable.

### Poly certificate normalization follow-up (2026-12-05)

The poly generator now emits one lowering correspondence theorem per
function and an explicit runtime-definition equality per function. The final
`lowered_source_matches` proof connects the lists without one whole-program
`rfl`. This successfully generated and checked
`examples/polymorphic_recursion.nlisp`; independent replay also passed with
`--nlisp NO_SUCH_EXECUTABLE`, confirming that replay did not invoke C.

Further decomposition exposed the remaining limit: the four-function
`examples/polymorphism.nlisp` run reaches isolated `sourceBodyLowered1` (the
`map` body) and is killed with status 137; the `examples/math_macros.nlisp`
run reaches isolated `sourceBodyLowered0` and is also killed with status 137.
The local run sampled 71 MiB available and 2.5/3.0 GiB swap. Thus splitting
modules and functions is insufficient: the kernel reduction of an individual
Named-to-PolyIR equality remains too large. A structural correspondence proof
or an executable lowering plus a checked correctness theorem is the next
needed implementation. After these changes, Python bytecode compilation and
the focused negative-interface CTest passed; no full poly bridge or full CTest
pass is claimed. The Termux SSH endpoint remains unavailable, so these
changes are local-only and not part of the last remote verification snapshot.

### Local binder-index bridge (2026-12-05)

`NameLowering.lean` now defines `DistinctIds` and proves that an identity found
at a concrete lexical index maps back to exactly that index under `position`.
`NamedDecoder.checked_local_atom_lowering` applies this to the local-variable
case of the existing C source checker, and `tests/NameLowering.lean` contains
an instantiated one-binder example. The module and test elaborate under Lean
4.8.0. The axiom audit is `[propext, Quot.sound, Classical.choice]`, inherited
from the existing lowering/equality infrastructure; this small lemma is not a
whole-expression source-decoder correspondence theorem. Establishing that
structural theorem, and using it to replace large `rfl` normalizations, remains
open. A fresh SSH attempt still returned connection refused on port 8022, so
this change has not been copied to Termux.

An attempted shortcut with `native_decide` was ruled out on a minimal closed
variable equality: Lean cannot synthesize `Decidable` for an equality involving
the current noncomputable `Named.lower`. Therefore the high-memory generated
proof cannot be fixed by only changing its tactic; the lowering needs a
code-generating executable definition with a separately proved correctness
bridge, or the structural correspondence theorem itself.

### Fuel-bounded executable lowering prototype (2026-12-05)

`NLisp/ExecutableLowering.lean` adds a syntax-pattern, fuel-recursive lowering
that returns `Option`; insufficient fuel returns `none`. This compiles to Lean
code and evaluates the tested application to
`some (app (var 0) [var 0])`. `checked_local_atom_lowering_fuel` proves the
local-variable checker case aligns with the existing `Named.lower`/PolyIR
index result, and tests reject zero fuel and an under-budget application.
`#print axioms` reports `[propext]` for `lowerFuel`, with no
`Classical.choice` dependency. This is not yet a general successful-result
soundness theorem for every expression constructor and is not yet used by
`tools/verify_lean.py`; the generated poly proof still has its `rfl` resource
problem. `NLisp.lean` imports the new module, `lake build NLisp` and the direct
`NameLowering` Lean test pass after integration. The registered CTest selection
also passed 2/2 after the fuel-safe update (`lean_build` 0.34s;
`lean_NameLowering` 7.63s). The new source remains newer than the Termux
snapshot, and SSH still needs to be restored.

Further theorem work now proves `lowerFuel_variable_spec` for every positive
fuel value and arbitrary binding environment. The local-variable test prints
its axiom set as `[propext]`. Attempting to lift this to all constructors with
a single `simp_all` over the fuel induction exceeded Lean's recursion/heartbeat
limits; the general Option-success soundness theorem remains open and will
need constructor-by-constructor result extraction and application of the
fuel-induction hypotheses.

A retry with `maxRecDepth 4096` and `maxHeartbeats 2,000,000` still failed at
the same `simp_all` step after roughly 4 minutes: simp reached its maximum step
count and heartbeat limit. The unsuccessful theorem was removed from source;
the module was rebuilt successfully afterward. Further automation-limit
increases are not considered a proof strategy; the next attempt must extract
each recursive Option result explicitly or move to a proof-carrying result
representation. The registered CTest selection passed again after cleanup
(2/2: build fixture 0.34s, test 7.76s).

After adding `lowerFuel_variable_spec` and its axiom audit, the registered
CTest selection passed again: 2/2 (`lean_build` 0.91s and `lean_NameLowering`
7.34s). `git -c core.whitespace=cr-at-eol diff --check` remains clean. The
latest SSH attempt again returned `Connection refused` on port 8022.

The registered CTest path also passed:
`ctest --test-dir build -R '^lean_NameLowering$' --output-on-failure` completed
2/2 (the `lean_build` fixture in 203.76 seconds and `lean_NameLowering` in
7.50 seconds). `git -c core.whitespace=cr-at-eol diff --check` passed.

The next proof step is now captured by
`ExecutableLowering.lowerManyFuel_cons_success`: for a successful lowering of
a nonempty expression list, Lean extracts successful lowering of the head and
tail separately. This constructive decomposition compiled with local Lean
4.8.0 via `lake build NLisp.ExecutableLowering`. It avoids global normalization
of the generated expression, but all-constructor soundness and generator
integration remain open. Termux SSH is still unavailable (`Connection
refused`), so this newer source has not been checked in the remote PRoot.

The list-level statement `lowerManyFuel_success_spec` now proves that, given
the per-expression success correspondence at every positive budget, a
successful list conversion equals `Named.lowerMany`. The proof handles empty
lists and the zero-budget failure boundary explicitly, and uses the head/tail
success decomposition for nonempty lists. Local Lean 4.8.0 builds the module.
The required per-expression correspondence for every constructor is still the
open premise; this does not yet establish full executable-lowering soundness.
The focused registered CTest selection passed again after this addition:
2/2 (`lean_build` 0.97s, `lean_NameLowering` 7.85s). A fresh SSH attempt still
returned `Connection refused` on port 8022.
After adding axiom audits for the two list lemmas, CTest passed again (2/2;
`lean_build` 0.30s, `lean_NameLowering` 7.85s), and direct Lean elaboration
reported `[propext, Quot.sound]` for both lemmas. The pre-existing variable
lowering and its specification report `[propext]`. These results are audit
data only; the per-expression correspondence premise is not yet established.

The negative suite now also sends a macro-step with a correct generated output
but an incorrect final fresh counter through `checkSharedDAG`; the direct
production checker reduces it to `false`. `lake env lean
tests/ProofSharing/Negative.lean` passed, and the focused CTest selection passed
2/2 (`lean_build` 0.30s, negative test 0.96s). This closes one freshness
mutation at the direct DAG boundary; semantic type and source mutations are
still not covered by this suite. The attempted all-constructor fuel theorem
using generic simplification was removed after Lean stayed CPU-bound at about
550 MiB RSS for 30 seconds; the module rebuild then passed. A bounded,
constructor-explicit success decomposition remains the next proof strategy.

The local C/Python bridge benchmark exposed and fixed a modular axiom-audit
gap: top-level theorems in a generated file preamble were compiled in the
first module but omitted from its audit-name list. The first module now audits
those declarations, and the final exact-once comparison is order-independent.
A regression test with both a preamble theorem and a namespaced theorem passed;
`verify_lean.py` then generated and checked the factorial certificate, and the
four-mode benchmark completed. The harness now records Lean/Lake/Python and
platform versions, an environment digest, repeat count, source/normalized AST
nodes, tree-certificate nodes, proof bits, conversion and macro-trace counts,
and RSS sampling settings. Shared interface bits are marked unavailable for
this legacy-tree certificate; checker steps remain uninstrumented.

One Linux smoke run for `factorial` is saved in
`benchmarks/legacy-tree-linux-smoke-2026-12-05.csv`. The input was 141 bytes
with 33 source and normalized AST nodes; the final run's certificate
generation took 29.00 s and sampled 777,834,496 bytes peak RSS. The bundled certificate measured
89,473 bytes (715,784 bits), with one tree-certificate node and zero macro
trace steps. Re-execution verification took 28.93 s and independent
verification took 28.74 s. Environment: Lean 4.8.0 x86_64, Lake 5.0.0,
Python 3.14.10, Linux x86_64, two visible logical CPUs. This is one smoke
observation, not a comparative/statistical result and not a measurement of the
new interface-sharing format.

A proposed simplification that made the fuel checker return `Named.lower`
after a depth check was not retained. Lean 4.8.0 reports that code generation
does not support the nested `Expr.rec` used by `Named.lower`, so the wrapper
would no longer be executable. The original fuel-recursive constructor walk
was restored and `lake build NLisp.ExecutableLowering` passed. This keeps the
executable path available; its all-constructor correspondence proof remains
open. The registered `lean_NameLowering` CTest selection passed 2/2 after the
restore (`lean_build` 1.06s, test 7.62s).

Extended the direct `SharedDAG` negative suite with two output mutations: a
copied generated binder token changed by one, and the same generated `let`
output with its type annotation changed from `Integer` to `Boolean`. The
production `checkStep` path rejects both. Direct Lean elaboration passed and
the focused CTest selection passed 2/2 (`lean_build` 0.35s, negative test
1.42s). These test exact copier-output integrity for those fields; they do not
establish general source type preservation. Broader type, source, and scope
mutations remain to be covered.

After the modular theorem-audit fix, `examples/polymorphic_recursion.nlisp`
also generated and passed a Lean poly certificate, then passed
`--verify-certificate --independent` without invoking the C expander. This
confirms the preamble theorem audit correction applies to a polymorphic proof
path. It does not resolve the resource failures previously seen on the larger
`polymorphism` and `math_macros` examples or complete shared-certificate
integration.

The direct `SharedDAG` negative suite now also mutates the copied literal value
while retaining the generated binder and declared type, and checks that the
unchanged macro-step output is accepted as a positive control. Direct Lean
elaboration passed, and `ctest --test-dir build -R
'^lean_proof_sharing_negative$' --output-on-failure` passed 2/2 including its
`lean_build` fixture (0.36 s and 1.91 s). Together with the binder-token and
type-annotation mutations, this exercises exact production `checkStep` output
comparison for three independent fields. It remains a finite negative suite,
not a theorem of arbitrary type or scope preservation. A fresh SSH probe in
this turn still returned `Connection refused` on port 8022, so no remote memory
or Lean run was available.

A direct repeat of the successful `polymorphic_recursion` poly verification
with the current four-declaration module grouping completed successfully in
68.95 s (59.96 s user, 7.66 s system), writing
`/tmp/nlisp-poly-recursion-baseline.lean`. This provides a repeatable runtime
baseline for a passing poly example. Peak RSS was not measured for this run;
the earlier 1.77 GiB observation belongs to the separate full-suite run.

An unrestricted direct run of the `polymorphism` poly verifier did not complete:
it ended after 217.61 s (166.81 s user, 33.08 s system) with status 137 while
compiling modular part 44. At that point the observed Lean RSS was about
2.27 GiB, available host memory was 132 MiB, and swap use was about 2.3 GiB;
memory recovered after the process exited. The generated proof is 80,980 bytes
and splits into 57 chained modules. A non-compiling replay of the generator's
exact split logic identifies part 44 as the 195-byte `sourceBodyLowered1`
`rfl` theorem. The failure therefore coincides with loading the accumulated
module environment, rather than a large local theorem body. Status 137 plus
the memory pressure is consistent with resource killing; no kernel OOM log was
available to prove the precise cause. The next optimization target is the
modular import/audit strategy and its retained environment, not raising the
180 s test timeout alone.

After that negative-suite extension, the complete registered proof-sharing
CTest selection passed 17/17 in 34.84 s (including the `lean_build` fixture);
the CRLF-aware Git diff check also passed. This validates the touched negative
test alongside all currently registered proof-sharing suites, but it does not
cover the full repository CTest suite or close the open semantic transport,
production bridge, benchmark comparison, and Termux verification items.

The full repository run `ctest --test-dir build --output-on-failure` completed
on 2026-12-06 in 1400.14 s: 48/49 tests passed. `lean_bridge` passed in
565.12 s; `macro_termination` (44.79 s), both macro-reference bridge tests,
`source_reader`, all individual Lean checks, all 16 proof-sharing Lean tests,
and the runtime/example tests passed. The sole failed CTest was
`poly_bridge` (620.16 s): its three-example unittest passed
`polymorphic_recursion`, while the `polymorphism` and `math_macros` poly
verification commands each hit the test's 180 s subprocess timeout. These
resource failures remain a concrete integration limit; the full suite is not
green. During the run a Lean process reached about 1.77 GiB RSS, and host
available memory fell to about 697 MiB with 1.1 GiB swap in use, before
recovering. No remote Termux memory result is available because SSH to port
8022 continued to refuse the connection.

The modular checker now adds the generated module name, byte size, and up to
eight declaration names when Lean terminates abnormally during module
compilation. The new mocked resource-failure regression and the existing
preamble-theorem audit regression both passed (`2` focused unittests, 9.28 s).
This improves failure localization; it does not reduce the imported-environment
memory or establish that `polymorphism` will verify.

Integrated the shared-DAG proof format into the process-certificate path.
`NLisp.ProcessSharedDAGCertificate` now accepts the DAG directly, checks its
source/result endpoints and conservative freshness condition, and proves the
source expansion/scoping correspondence without constructing a legacy tree
certificate. The CLI option `--shared-expansion-certificate` records the
`shared-dag-v1` format in the bundle; replay validates the format and rebuilds
the same proof, including `--independent` replay with a nonexistent C
executable. The focused end-to-end test passed (`1` test, 48.50 s), and
`.tools/lean-4.8.0/bin/lake build NLisp` completed successfully (78 targets;
existing linter warnings remain). The CRLF-aware diff check passed after these
changes. This establishes the production bridge for the existing endpoint
checker; it does not prove general typed macro preservation, complete
interface-based derivation reuse, or size/cost bounds. A prior failed run
exposed a stale tree-certificate field reference and then a missing replay
format binding; both were corrected before the passing run.

The benchmark harness now runs `tree-v1` and `shared-dag-v1` through matching
generation, reexecution replay, and independent replay paths. It records the
format, serialized byte/bit sizes, tree nodes or DAG entry count and payload
bits, sampled peak RSS, and toolchain/environment identifiers. A one-repetition
Linux x86_64 smoke run on Lean 4.8.0 compared `factorial` and `macros`; raw
measurements are in
`benchmarks/shared-dag-linux-smoke-2026-12-06.csv`. For `factorial`, the shared
bundle was 93,606 bytes versus 89,661 bytes (+4.4%); generation and replay
times were effectively tied (about 27 seconds). For `macros`, the bundles were
233,589 versus 233,395 bytes (+0.08%), while shared-DAG generation was 51.69 s
versus 71.04 s and independent replay was 51.20 s versus 70.73 s. Sampled
peak RSS was similar at roughly 0.78 GiB for `factorial` and 0.84 GiB for
`macros`. These single-run numbers are exploratory, not a stable performance
claim. They show that the current DAG encoding has not yet reduced total
certificate size on these examples, despite faster checking for `macros`.
Interface payload size and checker-step instrumentation remain unavailable;
the size comparison includes the entire proof bundle, which is the relevant
serialized artifact.

To reduce repeated syntax payloads, the shared-DAG generator now interns
repeated list subtrees as named Lean `Tree` definitions while retaining the
same direct `SharedDAGCertificate` checker. The `macros` comparison was rerun
three times per format with this encoding. The raw 24-row measurement file is
`benchmarks/shared-dag-macros-linux-repeat3-2026-12-06.csv`. The tree bundle
was 233,395 bytes and the shared-DAG bundle 227,233 bytes (-2.64%). Median
generation time was 70.14 s versus 59.37 s (-15.4%); median verification with
source reexecution was 70.59 s versus 59.39 s (-15.9%); median independent
verification was 71.51 s versus 59.25 s (-17.1%). Sampled RSS stayed in a
similar range (about 0.83–0.84 GiB). The shared form contains 39 derivation
entries and 39 named syntax definitions. These results support a measured
benefit for this example and environment, not a general asymptotic guarantee;
the factorial smoke result above still showed a size increase for shared-DAG.

The user reopened the Termux SSH server, and remote validation succeeded.
Termux reported 5.4 GiB RAM and 6.0 GiB swap; available RAM varied from about
1.2 to 2.6 GiB during the clean build, swap use peaked around 1.9 GiB, and the
largest observed Lean process was about 640 MiB RSS. In the Debian PRoot, Lean
4.8.0/Lake 5.0.0 on aarch64 completed `lake build NLisp` successfully (77/78
progress output ended with `Built NLisp` and `Build completed successfully`).
CMake configuration and `cmake --build build --target nlisp -j2` also passed.
The ProofSharing CTest selection passed 17/17 in 96.11 s, and the C runtime
`run` tests passed 7/7 in 27.30 s. CMake selected Termux Python 3.13.13 through
the shared path while running inside PRoot; all selected tests passed with
that arrangement. A complete remote repository CTest run was not performed.

On task resumption, the synchronized source was verified again in a fresh
`build-resume` directory because the previous CMake cache pointed at a
different source path. Lean 4.8.0 rebuilt `NLisp`; CMake configured the
current snapshot and the C target rebuilt. The ProofSharing CTest selection
passed 17/17 in 96.76 s, and the C runtime `run` selection passed 7/7 in
26.56 s. The stale-cache configure attempt failed with a source-path mismatch;
the fresh build directory resolved it. This confirms the current snapshot on
the aarch64 PRoot environment, not a full repository CTest run.

The copier transport slice was then strengthened with
`copyOutputWithHoles_commutes_instantiation` in
`NLisp/ProofSharing/AbstractCopierTransport.lean`. For arbitrary abstract
branching bodies and named captured holes, it proves that ordinary production
copying is exactly the instantiation of one abstract copying operation; hole
payload identities are preserved and literal origins are updated. Its axiom
audit is `[propext]`. Direct Lean elaboration, the module build, and the
`AbstractCopierTransport.lean` Lean regression file passed. The theorem keeps
the ordinary-dispatch boundary and does not establish general binder,
special-form, or whole-derivation transport. It is now composed with the
production `copyWithMacros` execution as
`copyWithMacros_abstract_external_holes_instantiates`, preserving the fresh
counter and returning that instantiated abstract result. Its axiom audit is
inherited from the production checker/copier relation (`propext`,
`Classical.choice`, `Quot.sound`). The local module build, Lean regression
file, and matching CTest passed. After transferring this final theorem to the
separate Termux verification copy, Debian PRoot rebuilt the module and the
matching CTest passed 2/2 (including the `lean_build` dependency). The full
abstract copier regression file reports `[propext]` for the commutation lemma
and `[propext, Classical.choice, Quot.sound]` for the production copier bridge.
The same output correspondence is now proved for sibling sequences through
`copyManyWithMacros_abstract_external_holes_instantiates`, which composes the
per-tree theorem with the production list-copy schedule and preserves the
fresh counter. Its regression example and axiom audit are included in the
abstract copier test. Locally, the module build, regression Lean file, and
matching CTest passed; the sibling bridge has inherited axiom set
`[propext, Classical.choice, Quot.sound]`. After another source transfer, the
Termux Debian PRoot module build also passed and the matching CTest passed 2/2
(including `lean_build`). The full local `lake build NLisp` then completed
successfully across 78 targets, and CRLF-aware `git diff --check` passed.

Rule transport now also includes `copyWithMacros_renamed_atom_binding_witness`.
Given a successful concrete rename lookup whose stored name and token match a
reference with an explicit `BindingWitness`, it proves the production copier
returns the `realizeAtom` of that same abstract binding. The direct regression
file and focused RuleTransport CTest passed; the CTest run included the Lean
build dependency (2/2). The axiom audit is `[propext, Quot.sound]`. The theorem
does not prove these premises for arbitrary lexical scopes or source-template
references, so general generated-binder/reference transport remains open.

The reference lemma was then generalized so the source occurrence's original
token can differ from the copied binder token. It records the resolved
abstract atom with the binder's internal output name and generated binding,
while retaining the source occurrence's origin. The singleton pattern
composition `copyPatternWithMacros_singleton_body_reference_realizes_generated`
now proves that every same-spelled body reference copies to the realization
of `.generated 0` under a fresh-base-matched `BindingInstantiation`. The direct
RuleTransport regression file and focused CTest passed; the two new axiom
audits are `[propext, Quot.sound]` for the general rename lemma and
`[propext, Classical.choice, Quot.sound]` for the singleton composition.
General binder-list and nested lexical-scope transport remain open.
The final updated RuleTransport snapshot was transferred to Termux's separate
verification copy; Debian PRoot rebuilt `NLisp.ProofSharing.RuleTransport`
and the focused CTest passed 2/2, including its `lean_build` dependency.
After that update, the full local `lake build NLisp` again passed all 78
targets, and CRLF-aware `git diff --check` passed.

The binder/reference correspondence now covers any finite atom-only pattern
with distinct source names. `patternBinderCopyLookup_token_offset` derives the
selected binder's relative allocation index from the production token profile;
`copyPatternWithMacros_atom_environment_generated_lookup` connects it to the
actual final rename environment; and
`copyPatternWithMacros_atom_environment_reference_realizes_generated` proves
that an arbitrary same-spelled body atom, even with a different source token,
copies to the realization of that binder's `.generated offset`. The direct
RuleTransport regression file and focused CTest passed. The three theorem
audits inherit `[propext, Quot.sound, Classical.choice]` through current list,
certificate, and profile machinery. Compound patterns, shadowing, nested
scope composition, and full `let`/`match` transport remain open.
The newest atom-only-pattern extension was also transferred to the separate
Termux verification copy; Debian PRoot rebuilt RuleTransport and its focused
CTest passed 2/2 (including `lean_build`).
The full local `lake build NLisp` then passed all 78 targets, and
`git -c core.whitespace=cr-at-eol diff --check` passed.

Latest let-body increment: `CopierLetCopyEvidence.atom_body_reference_realizes_binding`
specializes copier transport to a `let` whose entire body is one atom. Given
the actual extended-environment lookup and an abstract realization equality,
it proves the copied body is the corresponding abstract atom. The axiom audit
is `[propext]`. This establishes the body-reference half of the connection;
the general proof mapping arbitrary binding names to offsets in the interface
is still open. Local Lean module build, regression-source elaboration, and
focused CTest passed. The source was synchronized to the dedicated Termux
verification copy; Debian PRoot rebuilt the module, elaborated the regression
source, and passed the focused CTest 2/2 with the same `[propext]` audit.
CRLF-aware `git diff --check` passed.

The latest binder-name increment adds
`CMacroCopy.binder_atom_success_records_lookup`: a successful atom binder
returns a rename environment whose head maps the source spelling to the exact
generated atom it emitted. The theorem depends only on `[propext]` and has a
closed counter-30/token-95 regression. Local full `lake build NLisp` (through
CTest's `lean_build` fixture) and focused RuleTransport CTest passed 2/2; the
fixture took 446.20 s. The same snapshot was rebuilt in the dedicated Termux
Debian PRoot copy, where full build and focused CTest passed 2/2 in 263.00 s.
This connects one binder to the operational rename map; arbitrary let lists,
cross-scope shadowing, and interface-name/offset completeness remain open.

The sequential-let regression now also checks the concrete lexical connection:
after an initializer lambda consumes a fresh counter, the final rename map
resolves `x` to generated token 95 and `z` to token 101, matching interface
offsets 0 and 2. This uses a concrete successful copier tuple and is evidence
for the exercised case; it is not a universal theorem for arbitrary let
binding lists. Local direct elaboration and focused CTest passed 2/2, and the
updated snapshot passed the same checks in Termux Debian PRoot with Lean 4.8.0.

The subsequent T1 increment generalizes that witness. For arbitrary finite
`AtomBindingRows`, `copyBindingsWithMacros_atom_environment` proves the actual
final rename-map shape. Given a distinct-name source list and a checked
`CheckedBindingSchedule`, `copyBindingsWithMacros_atom_environment_generated_lookup`
then proves that every source name resolves in that final map to the emitted
binder whose token realizes its schedule offset; initializer allocations may
make offsets non-contiguous. Axiom audits are `[propext, Quot.sound]` and
`[propext, Quot.sound, Classical.choice]`, respectively. The sequential-let
regression applies the universal result to `x → offset 0/token 95` and
`z → offset 2/token 101`. Local focused tests passed 3/3 including the build
fixture; the latest Termux snapshot passed both focused CTests 2/2. This closes
the atom-name-to-offset environment bridge under checked schedule and
distinct-name assumptions. Whole expansion-derivation transport, typing,
cross-scope shadowing, and composition across rule/macro dispatch remain open.

The T1 chain now reaches an actual let-body reference as well. The new
`CopierLetCopyEvidence.atom_body_reference_realizes_generated` theorem connects
the production rename lookup and checked generated offset to the copied body
tree's `BindingInstantiation` realization. The regression checks the second
binding after an initializer consumes a fresh counter (`z`, token 101, offset
2). Its axiom audit is `[propext, Quot.sound, Classical.choice]`. Local and
Termux Lean 4.8.0 checks both passed focused CTest 3/3 including the build
fixture; Termux post-run memory showed 2.6 GiB available RAM and 1.5 GiB swap
used. T1 is still partial: this local let-reference result does not establish
whole expansion-derivation transport, type preservation, or scope/shadowing
composition.

One more T1 slice now connects arbitrary branching symbolic literal bodies to
the actual one-step certificate checker. `checkStep_literal_tree_instantiation`
proves that the production matcher selects a zero-argument rule and that
`checkStep` accepts the instantiated abstract copier result, provided every
list in the body follows ordinary dispatch and the explicit fuel bound holds.
Its axiom dependencies are `[propext, Quot.sound, Classical.choice]`. Direct
Lean elaboration and focused local CTest passed (2/2 including the build
fixture). This still excludes substitutions, generated binders, recursive
macro/special-form dispatch, and composition into arbitrary finite derivations.

The checker-level result now also covers one real macro parameter. In
`checkStep_hole_tree_instantiation`, the production matcher constructs the
parameter-to-argument hole table, and the accepted output matches the
instantiation of the abstract body-copy operation with that capture. The body
may be an arbitrary branching tree under the ordinary-dispatch/fuel premises;
captured trees are inserted without recursive expansion at this step. Axiom
dependencies remain `[propext, Quot.sound, Classical.choice]`. Local direct
Lean elaboration and focused CTest passed (2/2 including the build fixture).
This is still a single step and does not cover generated binders or derivation
composition. The latest snapshot was also checked in Termux Debian PRoot with
Lean 4.8.0: target build, direct elaboration, and focused CTest passed (2/2).
Post-run memory was 2.2 GiB available RAM and 1.5 GiB swap in use.

The captured-argument checker proof now handles arbitrary fixed arity through
`checkStep_parameters_tree_instantiation`. Given a successful abstract
parameter/argument walk, it proves that the production matcher creates the
corresponding concrete hole environment and that the checker accepts the
instantiated abstract-copy output. The axiom audit remains
`[propext, Quot.sound, Classical.choice]`. Local and Termux Lean 4.8.0 target
builds, direct elaboration, and focused CTests passed (2/2 in each environment).
Termux ended with 2.3 GiB available RAM and 1.5 GiB swap in use. This is still
one binder-free, ordinary-dispatch macro step with explicit fuel premises.

A closed two-parameter regression now exercises the generic theorem: one
argument is an atom, the other is a nested list, and both are substituted at
different positions in a branching body. The expected hole table is proved
from the actual abstract matcher walk. Local and Termux Lean 4.8.0 checks passed
target build, direct elaboration, and focused CTest (2/2 each). Termux had
2.3 GiB available RAM after the run, with 1.5 GiB of swap in use.

Negative coverage now directly exercises the shared-DAG interval gate:
overlapping half-open generated-counter intervals are rejected, and adjacent
intervals are accepted. This tests `checkSharedDAGFresh` itself; destination
scope identity collision remains a separate, unimplemented certificate check.
Local Negative.lean elaboration and the focused negative/transport CTests
passed 3/3 including the build fixture. The latest snapshot also passed both
direct Lean checks and focused CTest 3/3 in Termux Debian PRoot with Lean 4.8.0;
post-run available memory was 1.7 GiB RAM and swap use was 1.2 GiB.

The arbitrary-arity one-step result now returns an explicit `CExpansion.Expands`
witness via `expands_parameters_tree_instantiation`. The proof extracts the
actual rule membership, matcher hole table, and copier result from
`checkStep_sound`. The closed two-parameter regression proves both checker
acceptance and the semantic step for arbitrary `BindingCode`. Local direct
Lean elaboration and focused CTest passed 2/2; Termux verification of this
latest semantic-witness increment also passed with Lean 4.8.0. Transport and
negative tests elaborated directly, and focused CTest passed 3/3. Termux had
1.6 GiB available RAM after the run, with 1.2 GiB swap in use.

`expands_parameters_two_steps_instantiation` composes two uses of the same
abstract parameterized rule when the first abstract copy output equals the
second macro-call input. Its concrete regression passes an inner macro call
through the first invocation as a captured argument and expands it in the
second, producing a two-step `CExpansion.Expands` witness. The local direct
Lean test and focused CTest passed 2/2. This is a genuine composed semantic
derivation, though still restricted to a repeated binder-free rule with
ordinary-dispatch-safe bodies. Termux Debian PRoot with Lean 4.8.0 also passed
the module build, direct elaboration, and focused CTest 2/2. Post-run memory
was 1.7 GiB available RAM and 1.2 GiB swap in use.

The Python verifier now exposes `--expansion-format tree|shared`, keeps tree
as the default, and preserves the prior mode behavior. The old
`--shared-expansion-certificate` remains a hidden compatibility alias. Targeted
CLI tests passed for shared generation, the invalid termination-mode
combination, and the legacy-flag independent replay with no C executable
available (3 tests total). The full `lean_bridge` suite was interrupted after
several minutes without output, so only those targeted cases are claimed.
Sharing strategy selection and unified statistics remain unimplemented; the
latest Python/CLI snapshot was subsequently verified in the dedicated Termux
copy under Debian PRoot. Python bytecode compilation and all three targeted CLI
tests passed in 535.758s using `NLISP_TEST_TIMEOUT=300`; Lean was 4.8.0 aarch64
with Lake 5.0.0. The independent replay test passed with
`--nlisp NO_SUCH_EXECUTABLE`. Post-run memory was 2.1 GiB available of 5.4 GiB
RAM, with 1.7 GiB of 6.0 GiB swap in use. This does not establish that the
broad `lean_bridge` suite passes. Sharing strategy selection and unified
statistics remain unimplemented.

The T1 composition result was then generalized from two steps to an arbitrary
finite chain for one fixed binder-free parameterized rule. The inductive
`ParameterizedExpansionChain` requires explicit successful hole matches,
ordinary-dispatch safety, sufficient fuel, and abstract endpoint equalities;
`expands_parameters_finite_chain` composes each checked step into
`CExpansion.Expands`. Local target build, direct test elaboration, and focused
CTest passed 2/2 (4.23s). Its axiom set is `[propext, Quot.sound,
Classical.choice]`, inherited from checker soundness. The latest snapshot was
transferred to the dedicated Termux copy and verified under Debian PRoot Lean
4.8.0: module build and direct elaboration passed; focused CTest passed 2/2
(11.89s). Termux had 2.1 GiB available RAM of 5.4 GiB and 1.7 GiB swap used
of 6.0 GiB after the run. The result does not yet transport arbitrary rules,
generated binders, typing, or inferred interfaces.

The cross-realization step now also has code-level support: tree constructor
count, the production dispatch-safety guard, and the reference fuel bound are
proved invariant across `BindingCode`s for a fixed abstract tree.
`ParameterizedExpansionChain.recode` transports the chain evidence, and
`expands_parameters_finite_chain_cross_instantiations` derives actual
`CExpansion.Expands` evidence in two token-realization environments from the
same abstract chain. A concrete external-atom case passed local direct
elaboration and focused CTest 2/2 (3.87s); its axiom set is still
`[propext, Quot.sound, Classical.choice]`. The newest snapshot was transferred
and verified under Termux Debian PRoot Lean 4.8.0: module build and direct
elaboration passed; focused CTest passed 2/2 (10.43s). Termux had 2.1 GiB
available RAM of 5.4 GiB and 1.7 GiB swap used of 6.0 GiB after the run. The
fixed rule is binder-free, and this does not yet derive compatibility from the
binding interface or preserve generated-binder typing across general
derivations.

Generated-offset interface realization now has one explicit safety theorem:
if the interface offset gate accepts a `GeneratedOffsetProfile`, then its
generated binder identities are pairwise distinct within the checked fresh
interval and cannot collide with source-class token IDs (`% 3 = 1`). The
concrete abstraction test applies this to a profiled atomic let schedule. The
axiom audit is `[propext, Quot.sound, Classical.choice]`, inherited from
profile classification and list equality. Local module build, direct test
elaboration, and focused CTest passed 2/2 (99.36s). The latest snapshot was
transferred to Termux Debian PRoot and verified with Lean 4.8.0: module build
and direct elaboration passed; focused CTest passed 2/2 (74.52s). Post-run
memory was 2.1 GiB available RAM of 5.4 GiB and 1.6 GiB swap used of 6.0 GiB.
The result covers generated identity freshness only; names, types, scope
paths, rule dependencies, and external-slot compatibility remain open.

Typed-let metadata is now connected to the actual copier output. After
successful source metadata extraction, profile materialization, and C
`copyBindingsWithMacros`, `materializedCheckedLet_binders_match_copied_bindings`
proves that interface binder names, types, and scope paths match the extracted
rows in order and that each interface offset realizes to the emitted C token.
A concrete `x : Integer` example has empty scope path, offset 0, and token 17
at fresh base 4. Local module build, direct elaboration, and focused CTest
passed 2/2 (98.69s). The axiom set is `[propext, Classical.choice,
Quot.sound]`, inherited through the checked copier profile. The latest
snapshot was transferred to Termux Debian PRoot and verified with Lean 4.8.0:
module build and direct elaboration passed; focused CTest passed 2/2 (70.42s).
Post-run memory was 2.1 GiB available RAM of 5.4 GiB and 1.6 GiB swap used of
6.0 GiB. Scope paths are still caller supplied; arbitrary binder forms and
whole derivation type preservation are not established.

The supported typed-match path now has the same metadata connection. For
`Cons x xs` under a `List Integer` scrutinee, the interface retains
`(x, Integer, [0])` and `(xs, List Integer, [0])` from the checked recursive
copier sources. The combined theorem
`materializedCheckedMatch_binders_match_copied_metadata` also aligns offsets
0 and 1 with the actual emitted C tokens 17 and 20 at fresh base 4. Local
module build, direct elaboration, and focused CTest passed 2/2 (99.94s); its
axioms are `[propext, Quot.sound, Classical.choice]`. The latest snapshot was
revalidated in Termux Debian PRoot with Lean 4.8.0: the module build, direct
elaboration, and focused CTest passed 2/2 (6.37s). Post-run memory was 2.1
GiB available RAM (5.4 GiB total) and 1.7 GiB swap used (6.0 GiB total).
This remains restricted to supported constructor typing and a
caller-supplied outer scope path; arbitrary match typing is open.

The T1 checker bridge now also admits an arbitrary concrete rule list for one
parameterized step. The selected rule must occur at origin 0, and the copier
body must be safe under the full `macroNames rules` set. A concrete test with
an unrelated additional rule passes. The checker and semantic-step theorems
depend on `[propext, Quot.sound, Classical.choice]`. Local build, direct test
elaboration, and focused CTest passed 2/2 (4.66s); Termux Debian PRoot Lean
4.8.0 revalidation passed the same checks 2/2 (14.67s), with 2.0 GiB
available RAM and 1.6 GiB swap used afterward. This extends one-step rule
environment compatibility, not finite-chain composition across changing
environments or whole-derivation typed transport.

Finite composition is now also represented for a fixed arbitrary production
rule environment. `ParameterizedExpansionChainInEnvironment` stores the
per-step rule membership and full-environment dispatch/fuel premises, and
`expands_parameters_finite_chain_in_environment` composes those steps through
the real `Expands` relation. The concrete unrelated-rule case now exercises
this chain theorem. Its axiom set remains `[propext, Quot.sound,
Classical.choice]`. Local checks passed (CTest 2/2, 5.07s); Termux Debian
PRoot Lean 4.8.0 checks passed (CTest 2/2, 11.67s), with 2.0 GiB available
RAM and 1.6 GiB swap used after the remote run. Composition across changing
rule environments and general binder/type preserving derivations remain
unproved.

An abstract finite chain can now also be realized in two different rule and
identity environments using `PairedParameterizedExpansionChain`. The chain
shares the abstract match and endpoint equations but requires separate
destination evidence for rule membership, full-environment dispatch safety,
and fuel. The test changes both token encoding and the unrelated macro rule
between destinations. Local CTest passed 2/2 (4.86s); Termux Debian PRoot Lean
4.8.0 passed build, direct elaboration, and CTest 2/2 (14.88s), with 2.0 GiB
available RAM and 1.6 GiB swap used afterward. The axiom set is `[propext,
Quot.sound, Classical.choice]`. This is a conditional reuse theorem; deriving
the compatibility evidence from a checked typed binding interface and
transporting generated binders/types remain open.

The rule-selection premise used by T1 can now be recovered from the
`BindingInterface` rule dependency list after `checkRuleDependencyFootprint`
accepts: `BindingInterface.ruleDependency_mem_of_checked_footprint` derives
concrete `(origin, rule)` membership. A populated-interface example passes
locally and in Termux Debian PRoot Lean 4.8.0 (focused CTest 2/2; 1.70s and
11.65s). Its axioms are `[propext, Quot.sound]`. This closes only the
selected-rule membership input; dispatch safety, hole/counter compatibility,
visibility, and type preservation still require separate evidence.

The paired-chain test now exercises its append case: the first invocation
returns a nested macro call and the second expands it, across two different
`BindingCode`s and distinct rule lists. Both local and Termux targeted CTests
passed 2/2 (5.13s and 4.55s respectively); the Termux run completed with 2.0
GiB available RAM and 1.6 GiB swap in use. This demonstrates finite composition
with explicitly paired destination evidence, without claiming that a
`BindingInterface` currently derives that evidence.

Typed hole contracts now have an internal schema check: slots must be
contiguous from zero and their declared types must equal the interface input
types in the same order. `checkInterfaceStructure` incorporates this check;
positive and negative tests cover correct, mistyped, and skipped slots. The
soundness theorem audits to `[propext]`. The full 17-test ProofSharing CTest
set passed locally (146.27s) and in Termux Debian PRoot Lean 4.8.0 (163.20s).
After the Termux run, 2.1 GiB RAM was available and 1.7 GiB swap was used.
This closes only schema consistency; concrete argument typing and typed
substitution preservation remain open.

The rule transport layer now proves that a successful abstract pattern match
preserves parameter names and argument trees in order in its name-indexed hole
table (`abstractHoleEntries_preserves_order`). This connects the positional
hole-slot schema check to actual matcher substitutions. A two-parameter
example includes a nested list argument. The theorem audits to `[propext]`;
focused local and Termux Debian PRoot Lean 4.8.0 CTests passed 2/2 (47.14s
and 39.50s, including build fixtures). Termux finished with 2.0 GiB available
RAM and 1.7 GiB swap used. The result does not establish that concrete
captured terms satisfy their declared types.

`BindingInterface` now has a checked boundary to `TypedExpansion.MacroContract`:
the hole schema, ordered input types, and output type must match the contract's
indices. From acceptance, `BindingInterface.macroContractInstantiation_hasType`
uses the typed substitution theorem to show that any contract instantiation
has the interface's declared result type. A one-hole integer identity example
and wrong-output-type rejection pass. The bridge theorems audit to
`[propext]`. Local and Termux Debian PRoot Lean 4.8.0 focused CTests passed
2/2 (108.26s and 76.73s, including build fixtures); Termux ended with 2.0 GiB
available RAM and 1.7 GiB swap used. Connecting arbitrary production C copier
outputs to these typed contract instantiations remains open.

The interface-to-contract and matcher-order results are now combined in
`BindingInterface.abstractMatch_aligns_typed_contract_slots`. It proves the
slot range and type list agree with contract arguments, while the matcher hole
keys and values agree with parameter names and argument trees in order. The
two-slot test uses `[Integer, List Integer]`, `[x, y]`, and `[left, [right]]`.
Its axiom set is `[propext]`. Local and Termux Debian PRoot Lean 4.8.0 CTests
passed 2/2 (47.69s and 37.55s); Termux ended with 2.0 GiB available RAM and
1.7 GiB swap used. The theorem does not establish the semantic correspondence
between each captured C tree and the typed substitution expression.

The capture-to-substitution bridge now reaches a typed de Bruijn variable.
`typedSubstitutionSlots_get_var` identifies the slot at a variable's index
with its erased substitution image; `lookup_typed_capture_slot_index` also
returns the slot at the name lookup position. Their composition,
`TypedCaptureReads.lookup_matches_substitution_var`, proves that a named
capture reads as that exact typed substitution image, provided the lookup
position equals the variable index. A concrete boolean argument test passes.
The slot-index theorem reports `[propext]`; the composition inherits
`[propext, Quot.sound, Classical.choice]` from production lookup and typed
reads. Local module build and direct test elaboration passed. After SCP
transfer, Termux Debian PRoot Lean 4.8.0 passed module build, direct test
elaboration, and focused CTest 2/2 (5.65s); post-run memory was 1.8 GiB
available RAM with 1.7 GiB swap used. Deriving the position-equals-variable
index premise from a selected concrete rule's parameter names, and then
transporting a complete typed expansion derivation, remain open. The matching
local focused CTest selection passed 2/2 in 48.04s.

For the production matcher, `cParameterNames` and
`holeEntries_preserves_parameter_names` now prove that successful
`CExpansion.holeEntries` construction preserves the rule parameter-name list.
A two-parameter production example passes; the theorem reports `[propext]`.
The latest local and Termux Debian PRoot Lean 4.8.0 build/direct elaboration/
focused CTest runs passed 2/2 (47.91s and 6.43s). Termux had 1.8 GiB
available RAM and 1.7 GiB swap used afterward. The proof gives name ordering
only. It does not yet show that first-match lookup returns a particular typed
variable's index, especially with repeated parameter names, or derive a typed
variable/name assignment.

A negative production edge case now confirms that `holeEntries` accepts the
parameter sequence `[x, x]` and that `CMacroCopy.lookup "x"` returns the first
captured argument. Therefore a slot-to-variable proof needs a uniqueness
condition for parameter names or an explicit first-match name-to-slot map;
preserving list order alone does not establish the required index equality.
Local direct elaboration passed, and the transferred Termux Debian PRoot
Lean 4.8.0 direct test plus focused CTest passed 2/2 in 6.65s (1.8 GiB
available RAM, 1.7 GiB swap used afterward).

`firstParameterIndex` now defines the exact first-occurrence slot for a name,
and `lookupTypedCaptureSlotIndex_firstParameterIndex` proves the aligned
capture lookup returns that slot even with duplicate names. The combined
`lookup_matches_substitution_var_by_parameters` theorem uses the production
parameter walk and an explicit typed name-to-variable assignment to recover
the typed substitution read. A one-argument end-to-end example exercises the
composition; the duplicate-name regression confirms first index 0. The
first-index theorem's audit reports `[propext, Quot.sound, Classical.choice]`;
the parameter composition audits to the same set. Local build/direct
elaboration/focused CTest passed 2/2 (latest CTest 7.20s); Termux Debian PRoot
Lean 4.8.0 passed the same checks 2/2 (6.50s), with 1.8 GiB RAM available and
1.6 GiB swap used afterward. The name-to-variable assignment remains an
explicit proof input because the current interface does not encode it.
Extracting it from a selected rule and transporting complete derivations
remain open.

## Checked integer rule-body extraction (2026-12-06)

`TypedRuleContractInfo` retains the template body from a successfully decoded
typed rule AST. The new `IntegerTemplateSyntax.parameterNames` traversal keeps
leaf names in source order, including repeats. `checkedIntegerTemplate?`
combines the existing fuel-bounded `+`/`-`/`*` parser with guards requiring an
Integer output contract and requiring each leaf to name a declared Integer
input. This prevents a Boolean input from being reinterpreted as an integer
hole.
`checkedIntegerTemplate?_sound` proves that a successful result is exactly the
parse of the retained body and that the output and leaf input types are
Integer. Its axiom audit is `[propext]`.

The regression accepts the concrete checked nested rule body `(+ (* x y) x)`
and rejects both an undeclared leaf and a Boolean input used as an integer
leaf. The earlier declaration-name-only version passed local focused CTest
2/2 and Termux Debian PRoot Lean 4.8.0 build/direct elaboration. The stronger
type-guard refinement passes local module build and direct test elaboration,
focused CTest 2/2 (51.42s), and after SCP synchronization Termux Debian PRoot
Lean 4.8.0 module build/direct elaboration. Post-run memory showed 1.8 GiB
available RAM and 1.6 GiB swap use. Successful
extraction is now type-aligned for this supported subset. Typed occurrence
evidence can now be constructed for a selected leaf by the following bridge;
collecting all leaves into one occurrence table, binder and scope transport,
and whole-derivation T1 remain open.

`integerParameterOccurrence_of_checked_leaf` now composes the template guard
and `leaf_has_typed_integer_variable` result with the existing invocation
capture bridge. Given one used integer leaf, production hole matching, and
typed capture reads, it constructs that leaf's complete
`TypedIntegerParameterOccurrence` without asking the caller to provide its
`NamedParameterVar`. The regression uses the checked nested rule
`(+ (* x y) x)` and its production captures to construct the `x` occurrence.
The wrapper audits to `[propext, Quot.sound, Classical.choice]`. Local module
build and direct test elaboration passed; focused CTest passed 2/2 (52.78s).
After SCP synchronization, Termux Debian PRoot Lean 4.8.0 module build and
direct elaboration passed, with 1.8 GiB RAM available and 1.6 GiB swap used.
This constructs one selected leaf from checked rule and invocation evidence.
The recursive walk that gathers all distinct leaves into a reusable table,
binder scopes, and whole-derivation T1 remain open.

The next bridge removes the integer leaf's caller-supplied name-to-variable
assignment. `NamedParameterVar.of_typed_row_mem` constructs the de Bruijn
variable corresponding to a member of unique ordered typed rows.
`IntegerTemplateSyntax.leaf_has_typed_integer_variable` obtains the required
Integer row from the successful template guard, then uses the retained input
row uniqueness and alignment. Regressions exercise both the head parameter
`x` and the second-slot parameter `y`. Each theorem audits to
`[propext, Quot.sound]`. Local module build and direct test elaboration passed;
focused CTest passed 2/2 (51.85s). Following SCP, Termux Debian PRoot Lean
4.8.0 module build and direct elaboration passed, with 1.8 GiB RAM available
and 1.6 GiB swap used after the run. This supplies typed variable identity
from the checked interface for any integer template leaf. Invocation capture
lookup, typed capture reads, substitution-image evidence, and assembling the
full occurrence table remain separate obligations.

The occurrence constructor no longer needs a separately supplied name index.
`NamedParameterVar.index_eq_firstParameterIndex` derives first-match lookup
from the checked typed-row assignment; `integerParameterOccurrence_of_rule_capture`
composes that with the checked rule's row alignment and matcher name alignment.
The revised constructor and one-parameter regression passed focused local
CTest 2/2 and Termux Lean 4.8.0 build/direct elaboration. Total resolver
extraction across a template and whole-derivation T1 remain open.

An additional T1 bridge now constructs one `TypedIntegerParameterOccurrence`
from checked integer rule rows and invocation evidence. Given one legal source
atom, its first-match index, the successful production positional match, and
aligned typed capture reads, `integerParameterOccurrence_of_rule_capture`
derives the captured expression, its typed read, its lookup witness, and the
erased substitution image. The integer leaf regression passed direct Lean
elaboration and focused CTest 2/2; the synchronized source also passed
Termux Debian PRoot Lean 4.8.0 build and direct elaboration (1.7 GiB available
RAM, 1.6 GiB swap used). Its axiom dependencies are
`[propext, Quot.sound, Classical.choice]`. This constructs an occurrence
individually; building the complete syntax resolver from rule/template data
and proving whole-derivation T1 remain open.

The arbitrary-depth integer theorem now accepts evidence through a finite
occurrence table. `integerSyntaxEntriesMatch` tracks only names used by the
tree. `entries_match_implies_nonempty` derives a fallback occurrence from the
table itself, and `entries_imply_table_resolver_matches` proves it is never
selected for a covered leaf. The repeated-name
`(+ (* x y) x)` regression now uses the `x`/`y` table and reaches the
copy/substitution theorem. Local focused CTest passed 2/2; Termux Debian PRoot
Lean 4.8.0 build and direct regression also passed (1.8 GiB available RAM,
1.6 GiB swap used). The bridge audits to
`[propext, Quot.sound, Classical.choice]`. Deriving the table from the entire
checked template AST and whole-derivation T1 remain open.

`parseIntegerTemplate?` now reads the supported fragment from concrete NLisp
trees: parameter atoms and binary `+`, `-`, `*` nodes. It rejects malformed
arity and unsupported forms, and takes explicit fuel because `Tree` has no
`SizeOf` instance. The nested repeated-name parse example and negative
parse cases pass; the parser audit reports no axioms. Focused local CTest
passed 2/2 and the synchronized Termux Lean 4.8.0 build/direct regression
passed (1.8 GiB available RAM, 1.6 GiB swap used). Integrating this parser with
checked-rule extraction and constructing typed occurrence entries for all
parsed leaves remain open.

The regression now also threads the parser's `some term` result into
`IntegerTemplateSyntax.copy_substitutes` and establishes production
`supportedCopy` success for that parsed template. Local focused CTest passed
2/2 (11.36s), and the SCP-updated regression elaborated in Termux Debian PRoot
Lean 4.8.0 with 1.8 GiB available RAM and 1.6 GiB swap used. This composes the
concrete nested Tree with the copy theorem for that fixed shape; it is not yet
a general parser-correctness theorem or checked-rule occurrence-table
extraction.

The parser now has a general soundness theorem. `parseIntegerTemplateFuel_sound`
states that any successful parse result relates to the input through
`integerSyntaxRepresentsTree`, preserving the binary operator atom and each
parameter leaf name. A generic regression applies it to any successful parse.
The parser definition has no axioms; the soundness theorem depends on
`[propext, Quot.sound]`. Local focused CTest passed 2/2 (50.75s); the updated
module and regression also passed in Termux Debian PRoot Lean 4.8.0 (1.8 GiB
available RAM, 1.6 GiB swap used). This proves the parser's result contract,
while accepting all well-typed integer rule ASTs and extracting invocation
typed occurrence evidence remain open.

The current call-site capture contract is stated at the erasure level:
`TypedCaptureReads` relates a captured typed expression to the substitution
image by equality of erased terms. Accordingly, the arbitrary-depth integer
transport theorem now guarantees exact typed reading of the copied target and
erased equality to source substitution. This avoids assuming that erasure is
injective. The local focused CTest passed 2/2 and the revised module and direct
regression passed under Termux Debian PRoot Lean 4.8.0; available RAM was
1.8 GiB with 1.6 GiB swap in use. Its dependencies remain
`[propext, Quot.sound, Classical.choice]`. Constructing the resolver directly
from checked rule/interface evidence and whole-derivation T1 transport remain
open.

`NLisp.ProofSharing.ReuseCertificateSize` composes the shared-DAG, full
binding-interface, and finite instantiation-witness bit measures. It proves
that the combined reusable certificate is smaller than a tree certificate
exactly when the interface plus instantiation overhead fits within the base
DAG's savings, and that overhead at least equal to the savings erases the
compression. The Lean 4.8.0 target and direct test pass; focused CTest passes
2/2 including `lean_build`. Its axiom audit is
`[propext, Quot.sound, Classical.choice]`. This is still a mathematical bit
model rather than a proof about emitted bytes: `verify_lean.py` currently emits
Lean source for the shared DAG and does not emit the new reuse-data fields.
Serialization, decoding, and correspondence remain open.

The source parser supplies a useful well-formedness condition: its
`syntax-rules/typed` parser rejects duplicate macro parameter names. A new
negative CLI regression checks that error. The Lean rule metadata checker now
requires atom parameters with distinct names, extracts their ordered name
list, and proves that any dependency accepted by a checked interface footprint
has such a duplicate-free list. This rules out the duplicate-name AST accepted
by the lower-level C matcher from reuse interfaces. The metadata theorem audits
to `[propext, Classical.choice, Quot.sound]`; the checked-footprint result has
the same dependencies. Local syntax, Lean build, RuleTransport, and
InterfaceExtraction CTests passed 4/4 (9.65s). Termux Debian PRoot Lean 4.8.0
passed build, direct Lean elaboration, and the same CTests 4/4 (23.75s), ending
with 1.8 GiB available RAM and 1.6 GiB swap used. This establishes the unique
parameter-name side of slot alignment; deriving the typed contract variable's
corresponding parameter name from the source typing derivation remains open.

The typed rule AST now also has an input-contract decoder. It reads the ordered
`(parameter (Syntax Type))` rows and output `Syntax` type, and accepts them only
when contract names match parameter order. `BindingInterface.checkMacroContractAgainstRule`
checks those extracted input/output types against both the selected dependency
and the typed `MacroContract`; its soundness theorem recovers exact boundary
type equalities. Tests cover an accepted integer identity rule and rejection
of mismatched parameter names and boolean types. The theorem audit is
`[propext, Classical.choice, Quot.sound]`. Local CTest passed 3/3 in 3.74s;
Termux Debian PRoot Lean 4.8.0 passed build, direct elaboration, and focused
CTest 2/2 in 8.74s, with 1.8 GiB available RAM and 1.7 GiB swap used after the
run. This connects named rule arguments to ordered declared types. Relating a
specific named template occurrence to a typed `Var` still requires source
typing/elaboration evidence, and complete expansion derivation transport is
open.

The next T1 increment composes that AST boundary with the production
`CExpansion.holeEntries` matcher. `BindingInterface.checkedRuleMatch_preserves_typed_captures`
now recovers the extracted rule input/output types and transfers typed reads
from positional invocation arguments into the actual name-indexed capture
table. A concrete Boolean identity rule exercises the complete composition.
The theorem audit is `[propext, Classical.choice, Quot.sound]`. Local
`RuleTransport` CTest passed 2/2; Termux Debian PRoot Lean 4.8.0 module build
and direct test elaboration passed, with 1.8 GiB available RAM and 1.7 GiB swap
used. Remote CTest was not counted because that configured build tree reported
no tests for the narrow test selection. This closes only the AST-to-capture
segment: tying a template occurrence to its typed variable and transporting
the whole derivation remain open.

The name-to-variable gap is now closed for one atomic template parameter
occurrence. `NamedParameterVar.of_firstParameterIndex` constructs the typed
de Bruijn variable at the production first-match position. The checked rule
AST retains `(name, type)` input rows with proofs that their name and type
projections are exactly the parameter sequence and contract context.
`readTyped_typedRuleParameter_atIndex` shows that the template reader maps a
non-literal parameter atom at that position to the constructed variable.
Finally, `TypedCaptureReads.typedRuleTemplateAtom_matches_invocation` combines
that result with `CExpansion.holeEntries` and typed invocation reads to prove
the captured tree is the exact substitution image for the same variable.
The composed theorem audit is `[propext, Quot.sound, Classical.choice]`.
Local focused CTest passed 2/2 (50.09s); Termux Debian PRoot module build and
direct test elaboration passed. Remote CTest still reports no registered
tests; available RAM after verification was 1.8 GiB and swap use was 1.6 GiB.
This result is limited to atomic parameter occurrences with explicit
non-literal guards. General compound templates, binder scopes, and complete
derivation transport remain open.

The typed AST boundary now retains the ordered `(name, type)` input rows
directly, with proofs that their projections agree with both the rule
parameter sequence and the typed contract context. From
`firstParameterIndex`, `NamedParameterVar.of_firstParameterIndex` constructs
the matching de Bruijn variable, and `readTyped_typedRuleParameter_atIndex`
derives that a parameter atom reads as this variable in the AST-derived
environment. Regression coverage exercises a second argument and a checked
typed rule. Local RuleTransport CTest passed 2/2 (8.60s); Termux Debian PRoot
Lean 4.8.0 build and direct test elaboration passed with 1.8 GiB available RAM
and 1.6 GiB swap used. The index-to-variable theorem audit is `[propext]`;
reader and end-to-end capture composition inherit `[propext, Quot.sound,
Classical.choice]`. General compound-template reconstruction, binder-scope
transport, and complete T1 sufficiency remain open.

The source-side reader proof now composes two named parameter occurrences
through the integer-add branch. `readTyped_parameter_add` proves that `(+ x
y)` reads in a two-integer parameter environment as addition over the first
and second de Bruijn variables. This validates a compound source template
expression while preserving the ordered contract slots. Its axiom audit is
`[propext, Quot.sound, Classical.choice]`. Local focused CTest passed 2/2
(51.48s); Termux Debian PRoot Lean 4.8.0 module build and direct test
elaboration passed with 1.8 GiB available RAM and 1.6 GiB swap used. This does
not yet prove that copying the compound template under invocation holes
produces the substituted contract expression; that transport, binder-bearing
templates, and full derivation sufficiency remain open.

The two-hole integer-add slice now crosses that copy/substitution boundary.
`twoHoleIntegerAdd_copy_matches_substitution` derives the source parameter
reads from named typed assignments, uses the production `supportedCopy` and
typed capture reads, and concludes that the copied tree reads as the contract
addition after substitution. Its concrete regression passed local focused
CTest 2/2 (50.65s on the initial run; 9.50s incrementally) and Termux Debian
PRoot Lean 4.8.0 module build plus direct Lean elaboration. Termux reported
1.8 GiB available RAM and 1.6 GiB swap in use. The theorem audit is
`[propext, Quot.sound, Classical.choice]`. This is a targeted two-hole integer
addition theorem under explicit typing and image premises; general compound
forms, binders, and whole derivation sufficiency remain open. The remote CTest
tree still has no registered tests, so only remote Lean build/elaboration is
claimed.

The binary integer result is now generic across addition, subtraction, and
multiplication. `IntegerBinaryOperator` supplies each reader symbol and typed
expression constructor; `readTyped_parameter_integerBinary` composes the two
source parameter reads, and `twoHoleIntegerBinary_copy_matches_substitution`
constructs the matching typed template evidence before applying the production
copy/read lemma. The regression is polymorphic in the operator and elaborates
for all three constructors. Local focused CTest passed 2/2 (49.39s), and the
final code passed Termux Debian PRoot Lean 4.8.0 build and direct test
elaboration. Remote memory after the run was 1.8 GiB available RAM and 1.6 GiB
swap used. Axiom dependencies remain `[propext, Quot.sound,
Classical.choice]`. This is still a single binary node with two typed parameter
holes; nested operators, other expression types, binder transport, and full
derivation sufficiency remain outstanding.

A first nested-template theorem now composes two arithmetic levels:
`nestedAddMulThreeHole_copy_matches_substitution` transports `(+ (* x y) z)`
through source reading, typed hole evidence, production copying, and
substitution. The concrete regression uses `(+ (* x y) x)` to check repeated
first-match parameter use. Local focused CTest passed 2/2 (49.95s); Termux
Debian PRoot Lean 4.8.0 module build and direct regression elaboration passed,
with 1.8 GiB available RAM and 1.6 GiB swap used. Its axiom audit is
`[propext, Quot.sound, Classical.choice]`. This covers the stated nested
add/multiply shape and repeated-name case at that stage; the next result
generalizes this integer subset to arbitrary depth. Binder-bearing templates
remain outside the theorem.

The integer arithmetic slice now has an arbitrary-depth result. The
non-indexed `IntegerTemplateSyntax` grammar represents parameter leaves and
`+`, `-`, `*` nodes. Each leaf resolves to a typed occurrence; a structural
`integerSyntaxResolverMatches` premise ensures its key agrees with the
resolved parameter name. `IntegerTemplateSyntax.source_typed_template_substitution`
proves the generated source tree reads as its typed source expression, builds
the recursive typed template evidence, and proves that the resolved target
expression is the source expression after substitution. The companion
`IntegerTemplateSyntax.copy_substitutes` composes this with the production
`supportedCopy_readTyped` theorem. A regression routes the nested repeated
name expression `(+ (* x y) x)` through the generic theorem. Local focused
CTest passed 2/2 (49.95s); Termux Debian PRoot Lean 4.8.0 build and direct test
passed, with 1.8 GiB available RAM and 1.6 GiB swap in use. Both generic
theorems audit to `[propext, Quot.sound, Classical.choice]`. The theorem is
arbitrary-depth only for this integer arithmetic grammar and still assumes an
explicit typed resolver. Other expression types, binder scopes, deriving the
resolver from a checked rule/interface, and complete T1 derivation transport
remain open.

The latest T1 increment removes more caller-supplied evidence for an individual
typed integer leaf. `checkedIntegerTemplate?` now requires each leaf to be a
legal lexical identifier as well as a declared Integer input. The new
`integerParameterOccurrence_of_checked_leaf_from_matcher` derives the named
capture from the production matcher's ordered parameter names, confirms the
key appears in the actual capture table, obtains the copied tree through
`CMacroCopy.lookup`, and composes the existing typed-read/substitution proof.
The regression uses the `x` leaf in `(+ (* x y) x)`. Its audit is
`[propext, Quot.sound, Classical.choice]`. Local `lake build
NLisp.ProofSharing.RuleTransport`, direct regression elaboration, and focused
CTest passed (2/2, 54.26 seconds including the dependent `lean_build` test).
The updated Lean source and test were copied to the Termux Debian PRoot; Lean
4.8.0 module build and direct regression elaboration passed. `free -h` reported
1.8 GiB available RAM and 1.6 GiB swap in use after the run. The construction
is still for a selected leaf: recursive all-leaf occurrence-table extraction,
binder-scope handling, and full derivation T1 transport remain unproved.

That table gap is now closed for the checked integer grammar. The
proof-relevant `integerOccurrenceEntriesOfNames` constructor retains traversal
order and repeated names, and its lookup theorem establishes that every name
in the source list resolves to an occurrence bearing that same name. The new
`checkedIntegerTemplate_occurrence_table` obtains each row from the checked
leaf/matcher theorem and proves `integerSyntaxEntriesMatch` structurally for
the complete template. The regression exercises all leaves of
`(+ (* x y) x)`, including the repeated `x`; its axiom audit is
`[propext, Quot.sound, Classical.choice]`. Local module build and direct test
elaboration passed, as did focused CTest (2/2, 54.62 seconds including
`lean_build`). After transfer, Termux Debian PRoot Lean 4.8.0 module build and
direct test passed; `free -h` showed 1.8 GiB available RAM and 1.6 GiB swap in
use afterward. This supplies the complete occurrence table for the supported
`+`/`-`/`*` integer subset under explicit invocation typed-read evidence. It
does not handle binders, other template types, or full derivation T1 transport.

The occurrence table now feeds `IntegerTemplateSyntax.copy_substitutes`
automatically as `checkedIntegerTemplate_copy_substitutes`. Its result
includes a table-derived resolver, the typed source read, an actual production
`supportedCopy` output, the typed output read, and the equality to typed
substitution. The regression requests the copy for `(+ (* x y) x)` without
providing the resolver or table. The theorem audit is
`[propext, Quot.sound, Classical.choice]`. Local direct elaboration and the
focused CTest passed (2/2, 54.19 seconds including `lean_build`); after SCP,
Termux Debian PRoot Lean 4.8.0 module build and direct test passed, with 1.8
GiB available RAM and 1.6 GiB swap use. This closes the full-leaf resolver
construction for the supported integer arithmetic subset and composes it with
the production copier. It still assumes invocation typed-capture reads and
does not prove binder transport, other type constructors, or complete
multi-step derivation transport.

The checked-copy theorem is now rooted in actual rule-body extraction as
`checkedIntegerRule_copy_substitutes`. A successful `checkedIntegerTemplate?`
result supplies the parser and contract guard internally, then the theorem
reuses matcher-derived all-leaf occurrences and proves the production copy and
typed substitution result. The regression starts from the retained checked
rule with body `(+ (* x y) x)`. The audit is
`[propext, Quot.sound, Classical.choice]`. Local module build, direct
elaboration, and focused CTest passed (2/2, 54.08 seconds including
`lean_build`); after SCP synchronization, Termux Debian PRoot Lean 4.8.0 build
and direct test passed, with 1.8 GiB RAM available and 1.6 GiB swap in use.
This now connects checked AST extraction to supported production copying for
the integer arithmetic slice. The theorem still takes successful invocation
matching and typed capture reads as premises; it does not yet transport binder
scopes, other type constructors, or complete expansion derivations.

The typed-copy entry point now consumes positional invocation reads directly.
`TypedArgumentReads.toCaptures` derives reads for the matched hole list from
the production `holeEntries` payload-order theorem, and
`checkedIntegerRule_copy_substitutes_of_typed_arguments` uses that derivation
to construct the checked integer copy result. The caller no longer supplies a
separate `TypedCaptureReads` proof or slot-alignment equality. The regression
uses two typed integer argument reads. Both new theorem audits include
`[propext, Quot.sound, Classical.choice]`. Local module build, direct
elaboration, and focused CTest passed (2/2, 55.05 seconds); after SCP sync,
Termux Debian PRoot Lean 4.8.0 build and direct test passed. Post-run memory
was 1.7 GiB available RAM and 1.6 GiB swap in use. Typed reads remain explicit
per invocation; rule-selection composition and complete expansion-derivation
transport remain unproved.

The C classifier boundary now has a generic binary-node composition lemma,
`classifyIntegerBinary`. Given safe arithmetic-head conditions and successful
classification of both child trees, it proves that the production recursive
classifier returns the matching supported list template. A direct `(+ left
right)` regression exercises the lemma. The audit is
`[propext, Classical.choice, Quot.sound]`. Local module build and regression
elaboration passed, and the updated files passed the same module build and
direct regression under Termux Debian PRoot Lean 4.8.0. `free -h` afterward
reported 1.5 GiB available RAM and 1.4 GiB swap in use. This closes only the
binary classifier composition step: classifier induction over the checked
integer syntax, the semantic `copyWithMacros` connection, rule-selection
integration, and whole-derivation T1 remain open.

That classifier step now composes structurally across the full supported
integer syntax grammar. `integerSyntaxSourceTree_classifier_agrees` proves
that the source tree rebuilt from a typed occurrence resolver classifies to
the corresponding supported template, provided resolver names agree and
arithmetic heads are absent from both the macro-name list and hole table. The
nested `(+ (* x y) x)` regression derives resolver-name agreement from the
matcher-built occurrence table. Its axiom audit is
`[propext, Quot.sound, Classical.choice]`. Local module build and direct test
elaboration passed; the latest source and regression also passed in Termux
Debian PRoot Lean 4.8.0, with 1.5 GiB available RAM and 1.4 GiB swap use after
the run. Existing classifier-generated recursive-copy correspondence can now
consume this premise. At that milestone the root copy had not yet been
composed with typed substitution; the later root-composition result below
closes that one-step connection. Complete derivation T1 transport remains
open.

`integerSyntaxRepresentsTree_classifier_agrees` generalizes classification to
the parser's shape/operator/leaf-name relation. It does not require parameter
leaf token identities to match the canonical tokens on typed occurrences, but
does retain exact arithmetic operator atoms. The nested original source tree
`(+ (* x y) x)` now has a regression that derives all leaf captures from the
typed resolver. The audit is `[propext, Classical.choice, Quot.sound]`.
`integerSyntaxResolverMatches_name_of_mem` derives a used leaf's resolver name
from the structural resolver premise; its audit is
`[propext, Quot.sound, Classical.choice]`. Local module build and direct tests
passed, as did the latest Termux Debian PRoot Lean 4.8.0 build and tests. Post-
run memory was 1.5 GiB available RAM and 1.4 GiB swap use.

`parseIntegerTemplate?_sound` exposes the parser's shape/name preservation
directly for every successful wrapper call. The nested classifier regression
now obtains `integerSyntaxRepresentsTree` from the actual parser result,
instead of supplying a hand-built relation proof. The audit is
`[propext, Quot.sound]`. Local module build and direct regression passed, and
the latest source/test passed in Termux Debian PRoot Lean 4.8.0; post-run
memory was 1.5 GiB available RAM and 1.4 GiB swap used. This makes the root
template-shape premise derivable from successful integer parsing. Binding that
parser result to a selected checked root rule and deriving typed capture
coverage remain open.

Strengthened the same module with non-conditional inversion theorems for both
unary forms. `readTyped_not_success_inv` and
`readTyped_toFloat_success_inv` now recover the operator name as well as the
argument's exact typed reader result from output success alone; the result
type disambiguates the two reader branches. The test file includes generic
applications of both theorems and the concrete `not true` decode regression.
The rebuilt root module, direct test elaboration, and focused CTest selection
pass (2/2 including `lean_build`). All four theorem variants are audited and
report `[propext, Quot.sound, Classical.choice]`. These results do not yet
relate typed occurrence paths to the copied C tree or the abstract template
footprint.

Added a family-specific `GeneratedFamilyCode` certificate for the terminating
generated-binder family. Its payload stores depth and fresh base only; the
macro rule environment remains an explicit checker input, is checked against
the generated family rules, and its `rulesBits` cost is added equally to the
compressed and expanded request sizes. The checker validates one production
macro step at each level. Its soundness theorem yields an accepted ordinary
tree certificate with the requested endpoints. For zero fresh base and every
depth at least two, the code is strictly smaller: payload bits are at most
`2*depth+5`, while the expansion tree certificate has at least
`6*2^depth-5` bits by its node count. The module/root build, direct regression,
and CTest selection `lean_proof_sharing_generated_family_code` pass (2/2 with
`lean_build`). The checker, soundness, and compression audits report
`[propext, Quot.sound, Classical.choice]`. This is a specialized certificate
for the parametric family and does not prove the same compression for generic
shared-DAG certificates or provide cross-environment typed transport.

Composed the unary reader inversions with the typed-AST unary occurrence path
lemma. For successful `not` and `to-float` reads, each typed operand
occurrence is now shown to lie below source C child `[1]`, preserving the
relative suffix, and the argument reader result is recovered at the same
time. Generic regressions and axiom audits were added. `lake build NLisp`,
direct test elaboration, and focused CTest pass (2/2 with `lean_build`). The
wrapper audits inherit `[propext, Quot.sound, Classical.choice]`. This maps
one unary constructor level; recursively matching variable paths inside the
argument, tying those leaves to production CTypedStep output, and deriving
whole-template binding coverage remain open.

The conditional root composition is now proved as
`RootExpansionEvidence.integerSyntax_copy_substitutes`. Given a root
certificate whose holes agree with the typed occurrence environment and whose
raw body successfully parses to the integer syntax, the theorem derives the
shape/name representation relation and recursive classifier result, invokes
the production root copy correspondence, and
identifies that output with the typed supported-copy output. It returns the
root output's typed integer read, exact fresh-counter preservation, and the
source-to-target typed substitution equality. The audit is
`[propext, Quot.sound, Classical.choice]`. Local `lake build
NLisp.ProofSharing.RuleTransport` and direct test elaboration passed; latest
source and test passed again under Termux Debian PRoot Lean 4.8.0, with 1.5
GiB available RAM and 1.4 GiB swap used. The theorem takes a root
certificate, resolver evidence indexed directly by `root.holes`, a successful
parse of its raw template, resolver agreement, and safe operator conditions
as premises. It is one root step;
extracting those premises from
the whole checked-rule/interface setup and extending the result to arbitrary
derivations and binders remain open.

The final C-root composition is also available independently of the integer
syntax parser as `rootExpansion_typedIntegerCopy_substitutes`. Given any
`TypedIntegerTemplateEvidence`, a matching root hole environment, and the C
recursive classifier result, it proves the root output has the evidence's
integer type and preserves the fresh counter. Its audit is
`[propext, Quot.sound, Classical.choice]`. Local module build and direct test
elaboration passed, and the latest source/test passed again in Termux Debian
PRoot Lean 4.8.0; `free -h` reported 1.5 GiB available RAM and 1.4 GiB swap
used. This broadens the root boundary from parser-generated integer templates
to any already-typed supported integer template. Deriving those premises from
general checked rules and carrying the theorem through a complete derivation
remain unresolved.


The complete current source, tests, benchmarks, tools, and project configuration
were archived locally, copied to the Termux host with SCP, and overlaid on the
verification copy. Debian PRoot Lean 4.8.0 completed the full `lake build NLisp`
and direct `RuleTransport.lean` test elaboration with exit status 0. The direct test emitted
the expected axiom audit; the root composition depends on
`[propext, Quot.sound, Classical.choice]`. At the time of verification,
`free -h` reported 5.4 GiB total RAM, 570 MiB free and 1.5 GiB available, with
1.4 GiB of 6.0 GiB swap in use. This target environment confirms the focused
Lean artifact only; it does not establish a full project build or the open
whole-derivation T1 result.


The local registered proof-sharing CTest run initially found a stale
`TypedRuleContractInfo` constructor in the interface extraction regression
after the record gained its retained `templateBody` field. The test now includes
the source rule's body. The focused regression passes, and the subsequent
`ctest --test-dir build -R 'lean_proof_sharing_' --output-on-failure` run passed
all 17 tests. These include project Lean build, rule transport, certificate
size/cost, binder-family, and negative-test targets.


After the stale interface extraction test was fixed and the local 17-test
proof-sharing CTest suite passed, the complete current archive was transferred
again by SCP. On Termux Debian PRoot with Lean 4.8.0, `lake build NLisp` and
direct elaboration of both `InterfaceExtraction.lean` and `RuleTransport.lean`
exited successfully. Post-build memory was 1.6 GiB available RAM, 389 MiB free,
and 1.4 GiB swap used. This is a focused remote verification; CTest was not run
on Termux.


A new root matcher inversion lemma,
`RootExpansionEvidence.matched_rule_parts`, exposes three facts latent in the
root certificate: the selected pattern head equals the invocation head, the
root holes are exactly the positional `holeEntries` result, and the selected
template equals the rule body's fourth field. The lemma assumes the usual
four-field rule and atom-headed invocation shapes. Direct elaboration of the
updated transport module passed. It is an integration building block; it does
not yet extract typed rule metadata or prove whole-derivation T1.


The T1 root bridge now also has a checked-template entry point:
`RootExpansionEvidence.checkedIntegerRule_copy_substitutes`. It composes the
production matcher inversion, checked integer template parser, automatic
capture occurrence extraction, and recursive C-copy classifier. The caller no
longer supplies an occurrence resolver or a separate parse-success proof for
the root body. The conclusion proves typed integer output, fresh-counter
preservation, and erased equality to typed substitution. Audit:
`[propext, Quot.sound, Classical.choice]`. It still assumes a certified
`TypedRuleContractInfo`, parameter-name alignment, typed reads for this
invocation's positional arguments, and dispatch-safety conditions for the
arithmetic heads. It is a one-root-step result; derivation transport, binders,
and fully automatic metadata extraction remain open. Local module build and
the 17 registered proof-sharing CTests passed.


The final batched T1 update was synchronized to Termux. Debian PRoot Lean 4.8.0
passed the focused `RuleTransport` module build and its direct regression
elaboration, which prints the new root theorem's axiom dependencies. Memory
after the run: 5.4 GiB total RAM, 574 MiB free, 1.5 GiB available, 1.4 GiB swap
in use.


Typed metadata extraction now has an explicit field-retention theorem:
`typedRuleContractInfo?_retains_rule_fields` shows that successful decoding
retains the source macro name, parameter-name list, and exact body.
`cParameterNames_eq_source` connects the metadata parser's positional walk to
the matcher-side walk. `RootExpansionEvidence.checkedRuleAST_copy_substitutes`
uses these results to start from decoder success and a structural rule view,
then proves selected-head/decoded-name agreement and composes typed substitution
through one root expansion. Its audit is
`[propext, Classical.choice, Quot.sound]`. Typed invocation reads and
arithmetic-head dispatch safety remain premises, and no binder or multi-step
derivation theorem follows yet. The module build, direct regression, and all
17 registered proof-sharing CTests passed locally.


The final batched Termux sync also included the AST-decoder integration. The
full `lake build NLisp` and direct RuleTransport regression passed under Debian
PRoot Lean 4.8.0. Post-run memory was 5.4 GiB total RAM, 796 MiB free, 1.5
GiB available, and 1.4 GiB swap used.


A current rerun of the registered C/Python and macro integration selection
confirmed the outstanding poly-verifier limit. Ten of eleven tests passed in
1453.82 seconds: `lean_bridge` (676.34s), `macro_termination` (49.18s), both
macro-reference tests, and `source_reader` passed. `poly_bridge` failed in
627.83 seconds: `polymorphic_recursion` passed, while generation for
`polymorphism` and `math_macros` exceeded their 180-second subprocess limits.
This is consistent with the earlier modular `rfl`/accumulated-environment
resource diagnosis; the integration suite remains non-green. The proof-sharing
CTest selection remains 17/17, but that does not cover these poly certificate
paths.


For the current source revision, I re-extracted the `polymorphism` poly proof
without running Lean verification. The generator emits 80,980 bytes and 105
theorem declarations. Each of the four `sourceBodyLoweredN` equalities is still
proved with `rfl`, matching the earlier accumulated-environment bottleneck.
This is direct evidence for where a future executable/structural lowering
correspondence can replace expensive normalization; no change to the poly proof
generator has been made yet.


The latest local worktree snapshot was batched to Termux as a 1.4 MiB archive,
excluding `.git`, Lean toolchains, and build outputs. SHA-256 matched on the
local and Debian PRoot copies for `tools/verify_lean.py`,
`NLisp/ExecutableLowering.lean`, `NLisp/ProofSharing/RuleTransport.lean`, and
both proof-sharing records. Debian PRoot reported Lean 4.8.0. Against that
snapshot, `lake build NLisp.ProofSharing.RuleTransport` completed successfully,
then the full `lake build NLisp` reached “Build completed successfully” for all
78 targets. All 16 `tests/ProofSharing/*.lean` files were elaborated in a
sequential loop with no reported Lean errors. The full build was initially
attempted with Lake parallelism and memory fell to about 208 MiB available with
2.7 GiB swap in use; after stopping that run and resuming, the build completed.
An end-of-run `free -h` reported 5.4 GiB RAM, 3.1 GiB available, and 1.1 GiB
swap in use. This supports full Lean formalization builds on the current PRoot
setup; C/Python integration and the poly timeout limits remain as recorded
above.


A general structural specification was added to
`NLisp/ExecutableLowering.lean`: `lowerFuel_success_spec` proves that any
successful bounded executable lowering agrees with `Named.lower` when the
expression size is below the fuel. Its mutually recursive proof covers nested
expression lists and binders, avoiding whole-expression reduction in the
specification proof. `tests/NameLowering.lean` now exercises the result on an
application with a local variable. The theorem audit is
`[propext, Quot.sound, Classical.choice]`; the focused Lean test elaborated
successfully.

I tested using this lemma to replace generated `sourceBodyLoweredN := by rfl`
with a successful `lowerFuel` computation plus transport. `native_decide` could
not synthesize decidable equality for `PolyIR.Term` (which includes `Float`),
and proving the bounded result by `rfl` still ended with Lean status 137 at the
large `map` body, even with a fixed fuel of 4096. Rewriting the original
lowering equality with `simp [Named.lower_eq, Named.lowerMany_eq]` hit the
4096 recursion-depth limit at `sourceBodyLowered0`. The generator was restored
to its prior form; no poly performance claim is made. The new structural
specification remains available for a checker that can compare generated IR
without requiring a full kernel normalization of the body.

This structural specification and its regression example were then batched to
Termux. SHA-256 matched for the Lean module, test file, and both research
records. Debian PRoot Lean 4.8.0 completed `lake build
NLisp.ExecutableLowering` and direct elaboration of `tests/NameLowering.lean`.
Afterward `free -h` reported 5.4 GiB total RAM, 2.3 GiB available, and 934 MiB
swap in use.

On 2026-12-07, after reconnecting, I recopied the current report and task
ledger together. Remote SHA-256 matched the local values for both documents,
`NLisp/ExecutableLowering.lean`, and `tests/NameLowering.lean`. Debian PRoot
completed `lake build NLisp` (78 targets) and reran the NameLowering regression
with axiom output. Post-build memory was 2.3 GiB available with 939 MiB swap
used. This confirms the current full Lean library build remotely; the full
CTest suite and the resource-heavy poly bridge remain unverified on Termux.

The current local T1 increment adds
`RootExpansionEvidence.checkedRuleAST_copy_substitutes_interface`. It connects
the selected root rule to a declared `RuleDependency`, checks its typed
contract against the interface, and returns the interface's integer output
type alongside the one-step copied-output and erased-substitution results.
Dependency membership and equality with the selected root's origin/rule are
explicit premises and are returned with the result; invocation typed reads
and the arithmetic-head dispatch side conditions remain explicit. The theorem
axiom audit is `[propext, Classical.choice, Quot.sound]`. The focused module
build and direct `RuleTransport.lean` regression elaboration passed locally;
it was then transferred as a path-preserving archive. Local and remote
SHA-256 matched for the source, regression file, and both records. Debian PRoot
Lean 4.8.0 passed `lake build NLisp.ProofSharing.RuleTransport` and direct
elaboration of `tests/ProofSharing/RuleTransport.lean`, including the theorem
axiom print. Post-run memory was 2.0 GiB available and 885 MiB swap used. This
is a focused remote check, not a full CTest or poly-bridge result.
The complete registered local ProofSharing CTest selection then passed 17/17
in 55.60 seconds, including its `lean_build` fixture and the negative tests.

An additional derivation-composition layer now defines
`ReusableParameterizedDerivation` in `AbstractCopierTransport.lean`. Its
constructors compose reflexive trees, arbitrary one-hole list contexts,
transitivity, and paired parameterized macro chains. Each macro chain still
requires successful rule membership, abstract matching, dispatch-safety, and
fuel evidence in both environments. `reusableParameterizedDerivation_sound`
proves realization as `CExpansion.Expands` in both environments; its axiom
audit is `[propext, Quot.sound, Classical.choice]`. A regression composes
reflexive edges under a list context. The module build and direct test passed,
and registered CTest `lean_proof_sharing_abstract_copier_transport` passed
2/2 including its build fixture. This extends composition for the existing
parameterized copier subset; it does not prove extraction of these premises
from a general `BindingInterface` or transport of arbitrary `DerivationTemplate`
macro nodes.

The new derivation-composition layer was batched to Termux with its regression
and status records. SHA-256 matched for all four files. Debian PRoot Lean 4.8.0
passed `lake build NLisp.ProofSharing.AbstractCopierTransport` and direct
elaboration of its regression file, including the new theorem's axiom audit.
Post-run memory was 2.0 GiB available with 885 MiB swap used.

The reuse condition has now been reduced for chains whose rule lists are
realizations of the same abstract rule list. `abstractTree_instantiateTree`
and `instantiateTree_injective` establish that realizing an abstract rule
does not lose its abstract identity. `ParameterizedExpansionChainInEnvironment.recode`
uses that injectivity to transport each selected rule-membership fact, then
derives destination dispatch safety and fuel from the source chain. Its only
global dispatch premise is equality of the two `macroNames` lists.
`expands_parameters_environment_chain_cross_instantiations` consequently
proves expansion in both rule environments from a chain checked in just the
first. The axiom audit is `[propext, Quot.sound, Classical.choice]`. A new
regression builds such a chain over a shared abstract rule list. Local
`lake build NLisp.ProofSharing.AbstractCopierTransport`, direct regression
elaboration, and registered CTest `lean_proof_sharing_abstract_copier_transport`
(2/2 including `lean_build`) passed. This still covers binder-free parameterized
copies and does not yet tie arbitrary interfaces or general template macro
steps to the shared abstract rule list.

The abstract-rule recoding increment was transferred with a path-preserving
archive. Local and remote SHA-256 matched for `AbstractSyntax.lean`,
`AbstractCopierTransport.lean`, its regression, and both research records.
Debian PRoot Lean 4.8.0 completed `lake build NLisp` (78 targets) and direct
elaboration of `tests/ProofSharing/AbstractCopierTransport.lean`, including
the new theorem's axiom output. Post-run memory was 1.9 GiB available and
892 MiB swap used. The full remote CTest and poly bridge remain unverified.

The remote CTest configuration had `BUILD_TESTING=OFF`, so the first query
reported zero tests. I reconfigured the existing Termux Debian PRoot build
with `BUILD_TESTING=ON` and ran the complete registered ProofSharing selection
(`ctest --test-dir build -R lean_proof_sharing --output-on-failure`). All
17/17 tests passed, including the full Lean build fixture and the negative
tests; the run took 99.86 seconds. The configuration exposes 49 total CTest
tests, but the non-ProofSharing application/bridge tests were not run in this
batch. Afterward `free -h` reported 1.8 GiB available RAM and 905 MiB swap in
use. No source files changed during this remote-only verification.

On 2026-12-07, I proved `macroNames_instantiateRuleEnvironment_eq`: two
realizations of the same abstract rule list have identical macro dispatch
names because `instantiateTree` preserves list shape and atom spelling. The
source-chain recoding theorem and its cross-instantiation corollary now derive
that equality internally; callers no longer provide `macroNamesAgree`. The
recode theorem's axiom audit remains `[propext, Quot.sound, Classical.choice]`.
Local `lake build NLisp.ProofSharing.AbstractCopierTransport`, direct
elaboration of its regression (including axiom output), and focused CTest
passed; CTest reported 2/2 including the `lean_build` fixture. The changed
source, regression, and both records were transferred in one archive; all four
remote hashes matched. Debian PRoot Lean 4.8.0 passed the focused module build,
direct test elaboration with axiom output, and focused CTest 2/2. Afterward
`free -h` reported 1.8 GiB available RAM and 927 MiB swap in use.
After the remote run, I reran the complete local ProofSharing CTest selection;
all 17/17 tests passed in 56.50 seconds, including `lean_build` and the
negative-test target.

The subsequent complete local CTest run executed all 49 registered tests in
1488.36 seconds. 48/49 passed, including the full ProofSharing selection,
`lean_bridge`, C macro tests, and compiler examples. `poly_bridge` failed for
the `polymorphism` and `math_macros` examples because each generated poly-mode
Lean proof command exceeded its 180-second subprocess timeout; the third
subtest passed. This confirms the remaining poly-bridge problem is isolated
to generated proof elaboration time, rather than the rest of C/Python or Lean
integration.

To localize the bottleneck, I replayed the `polymorphism` certificate through
the same modular Lean checker with per-module timings. Proof rendering itself
took 0.03 seconds and produced an 80,980-byte proof with 105 audited theorems.
Most modules completed in 1–4 seconds; the checker reached the isolated
359-byte module containing `VerifiedPolyProgram.sourceBodyLowered1`, where
Lean exited with status 137. This reproduces the resource failure in the
individual lowering correspondence proof and explains why the outer 180-second
bridge timeout is not the only limit. A compositional body correspondence or
a verified structural comparator is still needed; no timeout increase is
being counted as a solution.


I tested whether separating decoding from lowering into a concrete named
expression would make the map-body proof tractable. The initial attempt had
an ill-formed `matchList` term because it lacked the two binder IDs. With the
correct IDs, the isolated `Part44` still exited with status 137 after roughly
80 seconds and produced no Lean diagnostic. This is not a successful proof
and does not change the poly-bridge status. I also compiled its preceding
`Part2` independently; `globalIRChecked_ok` passed in 19.6 seconds with the
expected `[propext, Quot.sound, Classical.choice]` axioms. The remaining
approach needs a compositional decoder/lowering theorem that reasons over
subexpressions instead of normalizing the complete decoded body.

- Tested making the map header body concrete before decoding. Lean 4.8 does
  not support `deriving instance DecidableEq` for this imported nested `Node`
  type, so that route was abandoned; a temporary edit to the declaration was
  reverted after the focused build rejected it. A direct `rfl` body-projection
  lemma also failed to finish: the user-service cgroup's `oom_kill` counter
  increased from 35 to 36 during the isolated Part44 run. This confirms an
  actual memory kill for whole-header reduction. `NLisp/CBindingWalk.lean` is
  restored; the experiment left no source-code change.


## Termux verification follow-up

I transferred the current worktree and checked matching hashes for the proof
generator, binding-tree model, and poly bridge test. On Termux Debian PRoot,
Lean 4.8.0 passed the CMake target build and the CTest `lean_build` fixture
(660.21 seconds). `poly_bridge` first exposed two environment issues: the
configured `lake` resolved to `elan`, and `/root` differed textually from the
shared-home canonical path. After using `/root/lake-wrapper` and canonical
`/data/data/...` paths, the registered Python test still timed out on all
three examples at its 180-second per-command limit (770.085 seconds total).

A no-timeout direct run of `polymorphic_recursion` passed the complete Lean
check and emitted a 70 KiB certificate; independent certificate-only replay
with an intentionally nonexistent C executable passed too. The 180-second
limit is therefore insufficient for that case on Termux. For the larger
`polymorphism` source, Lean reached Part44 (`sourceBodyLowered1`) at roughly
2.0 GiB RSS, with 74 MiB RAM available and 5.3 GiB swap in use. The remote
host then closed SSH, and port 8022 refused reconnects. Its proof result is
unknown.

To stop timeouts from leaving Lean descendants behind, `tests/poly_bridge.py`
now starts verifier invocations in isolated process groups and kills the
whole group when the timeout expires. Python syntax compilation and an
isolated descendant-cleanup probe passed. The test's 180-second setting has
not yet been changed; the Termux connection is unavailable for a safe rerun.

- Added a permanent `poly_bridge` regression test that launches a parent and
  delayed-writing child, forces a 0.2s timeout, and verifies the child cannot
  create its marker afterward. The focused test passed (1/1 in 0.917s), in
  addition to the earlier `py_compile` and standalone process-tree probe.
  Termux is still unreachable, so this latest test-source change is pending
  the next batched transfer.

## 2026-12-07 follow-up

The Termux endpoint still refused TCP port 8022 (`Connection refused`), so no
remote memory reading or transfer was possible in this session. On the local
authoritative worktree, `PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" lake build
NLisp.ProofSharing.SharedDAGCost` completed successfully with Lean 4.8.0.
Existing linter warnings were emitted in dependencies. This confirms the
current per-entry cost lemmas and the checker-result-preservation theorem
compile, but the module still has no derived aggregate asymptotic bound for a
whole DAG and its cost model explicitly omits internal `copyWithMacros`
work. No source proof was changed during this verification.

The complete proof-sharing CTest selection (`ctest --test-dir build -R
'^lean_proof_sharing_' --output-on-failure`) passed all 17 tests in 57.00
seconds, including abstraction, necessity, template transport,
compressed-certificate soundness, shared-DAG cost, generated families, and
negative cases. This is local evidence; it does not cover the full CTest
suite or the Termux target.

## 2026-12-07 aggregate cost theorem

`NLisp/ProofSharing/SharedDAGCost.lean` now defines a budget alongside the
verified-prefix traversal and proves that the charged checker cost is at most
that accumulated budget, including for a rejected row (which is charged
before checking stops). A visited row contributes at most twice its encoded
entry size, the rule-table length, twice the verified-prefix length, and—for
`trans`—the encoded sizes of the compared endpoint trees when both references
resolve. These are summed over the exact prefix path produced by verification.
The focused CTest passed after this change, and `lake env lean
tests/ProofSharing/SharedDAGCost.lean` reports the new bound's dependencies as
`[propext, Quot.sound, Classical.choice]`, inherited from existing tree and
certificate equality/checker machinery. The bound remains a partial
operational model: `copyWithMacros` internals are uncharged, and a simpler
closed-form polynomial bound solely in transmitted certificate bits has not
been proved.

The end-to-end Python integration was re-run against the current worktree with
`LeanBridge.test_shared_dag_cli_certificate_and_independent_replay`; it
passed in 50.377 seconds. This exercises C-backed source export, shared-DAG
bundle generation, manifest format validation, and independent replay with
`NO_SUCH_EXECUTABLE`, confirming the replay does not invoke the C executable.
The same-session Termux check still returned `Connection refused` on port
8022, so this result is local only.

The public `--expansion-format shared` selector was also re-run via
`LeanBridge.test_expansion_format_selector_shared`; it passed in 25.512
seconds and emitted a bundle whose manifest records `shared-dag-v1`. This
separately validates the preferred format selector, in addition to the legacy
flag plus independent-replay test above.

## Rule-footprint reuse correction

The checked rule footprint now compares use membership in both directions
instead of requiring the interface's dependency list to equal the derivation's
macro-step trace list. This matters because the trace can repeat a rule while
the interface's structural well-formedness requires dependency keys to be
unique. A regression certificate composes the same one-step macro derivation
twice; its trace has two copies of the rule, and a one-entry interface
footprint is now accepted. A separate test confirms duplicate interface
dependency rows remain structurally rejected. The module build, direct Lean
test, and `lean_proof_sharing_interface_extraction` CTest passed; the CTest
selection took 115.79 seconds including the `lean_build` fixture. The updated
soundness/completeness theorem audits report `[propext, Quot.sound]`.
After the rebuild completed, the focused CTest was repeated on the final test
source and passed 2/2 in 2.25 seconds.
The full proof-sharing CTest selection was then repeated against the final
rule-footprint change and passed 17/17 in 169.71 seconds; its `lean_build`
fixture took 116.27 seconds, and all 16 downstream proof-sharing tests passed.

This resolves repeated-use handling for the rule-only footprint. It does not
extract hole, binding, visibility, freshness, or type fields, and it does not
prove cross-environment derivation transport.

## Shared-DAG rule-interface checker

Added `NLisp/ProofSharing/SharedInterfaceExtraction.lean`. It extracts every
`.macroStep` rule key directly from a `SharedDAGCertificate`, checks
bidirectional set membership against the interface's rule records, validates
the cached rule name/arity and membership in the declared rule environment,
and combines those checks with direct DAG acceptance and structural interface
well-formedness. A two-row shared DAG that uses the same typed macro rule twice
is accepted with a single interface dependency; its soundness theorem reports
`[propext, Quot.sound]`.

## Abstract macro-aware admissibility and unconditional recoding (2026-12-12)

Replaced the destination-safety premise with
`AbstractMacroAwareCopyTreeSafe`, whose dispatch condition depends only on
abstract spellings, registered macro names, and abstract hole keys. Its
`instantiate` theorem derives the production `MacroAwareCopyTreeSafe` evidence
for any `BindingCode`; list-dispatch invariance and lookup preservation prove
the ordinary-list and protected macro-call cases. The finite-chain relation
now stores this abstract evidence, and
`MacroAwareParameterizedExpansionChainInEnvironment.recode` transports the
chain between realizations of one abstract rule environment without a
destination-specific safety premise. Special-form dispatch and generated
binder scope/freshness remain outside the predicate. Lean 4.8.0 module build
and direct regression elaboration passed. Axiom audits report `[propext]` for
`AbstractMacroAwareCopyTreeSafe.instantiate` and `[propext, Quot.sound]` for
chain recoding. `expands_macroAware_parameters_cross_instantiations` packages
the production `Expands` result in both binding realizations; its axiom audit
is `[propext, Quot.sound, Classical.choice]`.

## Generated binding scope rejection fixture (2026-12-12)

Extended `tests/ProofSharing/Negative.lean` with a concrete
`BindingInstantiation` at fresh base 4, where generated offset 0 realizes to
token 17. The actual `checkTypedBindingUseAtScopedVar` accepts a typed
occurrence whose scope resolves to that identity and rejects a same-typed
scope resolving to identity 20. The positive and negative cases are now also
checked through the list-level `checkTypedScopedBindingUses` interface gate.
This exercises the checker over real `ScopedSyntax` variables and a positive
control, rather than only the restricted token/scope observation witness.
Direct Lean elaboration passed;
the registered `lean_proof_sharing_negative` CTest passed 2/2 including
`lean_build`. Complete destination-scope freshness inside compressed DAG
semantics remains open.

The module is imported by `NLisp.lean` and has a registered CTest. The focused
test passed 2/2 including `lean_build` (1.68s), and the full proof-sharing
selection passed 18/18 in 54.68s. This is the rule-dependency portion only:
the Python bundle generator does not yet emit or consume a complete
`BindingInterface`, and the checker still does not establish external-binding,
freshness, or type compatibility across different environments.

## C/Python generator connection for shared rule footprints

`shared_expansion_correspondence_proof` now derives unique `RuleDependency`
records from its generated DAG rows, keyed by `(origin, exact rule AST)`, and
emits `ruleFootprint_checked`. Lean directly checks that the declarations
cover all macro rows, contain no unused dependency, match each rule AST's
macro name/arity, and refer to rules in the generated rule environment. A
malformed macro-rule shape fails closed in the Python generator. The direct
generator regression passed in 12.846 seconds; the CLI shared-certificate
generation plus independent replay also passed in 52.333 seconds. `py_compile`
passed for the touched Python files. This joins Python-produced shared DAGs to
the Lean rule-footprint checker while leaving the other interface fields open.

The generated proof now also emits
`certificate_rule_footprint_fresh_checked`, which invokes the combined direct
DAG, fresh-interval, and rule-footprint gate. The corresponding Lean
soundness theorem establishes direct DAG acceptance, pairwise non-overlapping
fresh intervals, exact set coverage of macro-rule uses, and valid declared
rule records; its axiom audit remains `[propext, Quot.sound]`. The Lean
module/test and Python syntax compilation passed, and both the generated
direct-checker regression and the CLI bundle plus independent-replay test
passed together (2 tests in 67.892 seconds). This adds certificate-local
freshness evidence; it does not establish destination-scope non-capture or
cross-environment freshness transport. The registered focused CTest was also
rerun after the theorem change and passed 2/2 in 1.26 seconds.

The generator integration test now removes the emitted `ruleFootprint` list
from an otherwise unchanged generated Lean proof. Lean rejects the altered
proof because the macro rows are then uncovered. The positive generator test
and this omission mutation both passed (1 unittest, 27.361 seconds), and
`python3 -m py_compile tests/lean_bridge.py` passed. This tests rule-footprint
omission at the generated-proof boundary; it does not replace the separate
structural DAG mutation suite.

## Typed-rule validation in shared footprints

The shared-DAG rule-footprint gate now also requires every dependency AST to
decode with `typedRuleContractInfo?`, with its decoded macro name and ordered
parameter arity equal to the dependency record. An untyped rule that has the
same four-field matcher shape is rejected. The focused Lean test covers that
negative and a typed macro used twice; the registered CTest passed 2/2 in
1.97s. Axiom audits for the shared-footprint soundness results now include
`Classical.choice` in addition to `[propext, Quot.sound]`, inherited from the
noncomputable typed-rule decoder. The Python generator/direct-checker test and
CLI bundle generation plus independent replay passed (2 tests in 81.518s)
with the typed validation enabled. This checks that typed contract metadata
decodes and matches cached name/arity; it does not prove the macro body has the
declared type or validate its external binding interface.

The benchmark CSV now records the number of unique shared rule dependencies
and the UTF-8 source-text bits used by the generated Lean `ruleFootprint`
expression. A one-repeat `macros` shared-DAG benchmark completed all four
modes, including independent verification; it reported 4 dependency rows and
13,240 source-text bits. The measured CSV is preserved as
`benchmarks/shared-dag-macros-linux-repeat1-2026-12-07.csv`. The full
`BindingInterface` encoding remains
`not_measured`, and these source-text bits are not a wire-format size or a
formal certificate-size bound. Checker steps remain uninstrumented.

A Python regression test now builds a synthetic process-certificate bundle and
checks that the benchmark parser reports the dependency count and exact UTF-8
source-text bit length. It is registered as `benchmark_certificate_metrics`
in CTest; direct execution and the focused CTest passed. The latest Termux SSH
probe again returned `Connection refused`, so remote free-memory sampling and
transfer remain unavailable.

After the benchmark-test registration, `lake build
NLisp.ProofSharing.SharedDAGCost` passed and the combined focused selection
`ctest --test-dir build -R '^(lean_proof_sharing_|benchmark_certificate_metrics$)'`
passed 19/19 in 55.93 seconds (the benchmark regression, Lean build fixture,
and all 17 proof-sharing Lean tests). This confirms the previously recorded
cost-budget theorem and negative suite still pass; it does not constitute a
full-repository CTest run.

The subsequent full CTest run executed all 51 tests: 50 passed and
`poly_bridge` failed after 546.99 seconds. Its `polymorphism` and `math_macros`
generation cases each hit the test's 180-second subprocess timeout;
`polymorphic_recursion` and the other three bridge checks passed. All 17
ProofSharing Lean cases, the negative suite, the new benchmark metric test,
and `lean_bridge` passed. The generated poly proof's `sourceBodyLowered*`
equalities still use large `by rfl` reductions; optimizing this correspondence
remains open, and relaxing the timeout alone would not establish the desired
performance guarantee.

## Rule-footprint evidence in the shared process certificate

`CheckedSharedExpansion` now stores the unique `RuleDependency` list and
requires `checkSharedDAGRuleFootprint` against the normalized source rule
environment. Its `shared_rule_footprint` theorem exposes exact coverage of
every macro row, absence of unused dependency rows, typed-rule decoding with
matching macro name/arity, and membership in the normalized rule environment.
The Python-generated `VerifiedNLispSource` now exports this theorem as
`source_shared_rule_footprint`, so the evidence crosses the generated process
certificate boundary. `lake build NLisp.ProcessSharedDAGCertificate` passed;
the shared-DAG CLI generation plus independent replay test passed in 54.091s,
and the direct-checker positive/missing-footprint negative test passed in
27.197s. This closes the process-certificate connection for the rule-footprint
slice; it still does not validate the full binding interface, macro-body
typing, or cross-environment transport.

The registered negative Lean suite now also exercises this gate with a
concrete one-step typed literal macro. The positive control passes; changing
only the DAG row origin, only the dependency origin, or only the cached macro
name is rejected. A second typed rule with the same origin, macro name, and
arity but a different body is also rejected as an unused/mismatched dependency
even when both ASTs occur in the declared environment. Direct elaboration of
`tests/ProofSharing/Negative.lean` passed, and
`ctest --test-dir build -R '^lean_proof_sharing_negative$'` passed 2/2
including its Lean build fixture. These checks validate the shared certificate
dependency key at the compressed checker boundary, alongside the existing
production `checkStep` origin necessity witness.

The umbrella `lake build NLisp` also passed all 79 targets after this
integration change. Python syntax checks and CRLF-aware `git diff --check`
passed. The post-change Termux probe again received `Connection refused` on
port 8022; the changed worktree could not be transferred for remote checking.
The connection was retried after the exact-rule-AST negative was added and
again returned `Connection refused`.
The process-level footprint theorem's axiom audit is `[propext,
Classical.choice, Quot.sound]`, inherited from existing typed rule decoding
and tree equality machinery; no new axiom or `sorry` was added.

## Current tree versus shared-DAG measurement

After the process-certificate rule-footprint change, both formats were
regenerated from the same `macros` example and passed generation, replay with
re-execution, and independent verification under Lean 4.8.0. The complete
one-repeat CSV is `benchmarks/tree-vs-shared-dag-macros-linux-repeat1-2026-12-07.csv`.
The tree certificate was 233,555 bytes (1,868,440 proof-source bits); the
shared-DAG certificate was 229,699 bytes (1,837,592 bits), a 1.65% reduction
in both totals. Its reported `proof_body_bits` fell from 493,080 to 462,136
(6.28%). Generation took 74.81s for tree and 65.03s for shared-DAG;
verification with re-execution took 74.37s and 64.47s; independent
verification took 73.02s and 64.17s. Peak sampled RSS was approximately
847 MB for both. These are single samples, so they are indicative only and
do not establish a statistical performance guarantee. The sample reports 4
unique rule dependencies / 13,240 source-text bits. Full interface wire size
and checker steps remain unmeasured; there is still no formal general
certificate-size bound or checker-cost bound.

## Resource-limited nested-match measurement

The benchmark harness now writes partial rows as commands complete and records
failed subprocess status, elapsed time, and sampled peak RSS. This prevents a
resource-limited format from erasing the successful measurements already
collected for its paired format. The regression for preserving both success
and failure rows passes.

On `match_nested_macro_calls`, tree-v1 generated and passed both replay modes:
105,145 bytes, 65.61s generation, 57.09s replay, and 56.61s independent
verification. Shared-DAG generation did not finish: after 219.22s the Lean
process was terminated with status 137 while compiling `Part23`; sampled peak
RSS was 2,198,441,984 bytes. The CLI correctly returned `Unknown: no
certificate issued`. The partial result is preserved in
`benchmarks/match-nested-macro-calls-resource-limit-linux-2026-12-07.csv`.
This is evidence of a resource boundary, not a valid tree/shared performance
comparison; the benchmark should classify such cases as resource-limited.
The post-change Termux retry again received `Connection refused` on port 8022,
so this harness update and its regression have only been verified locally.

## Chain transport now emits checked certificates

`parameterized_chain_has_checked_certificate` composes each checker-accepted
fixed-rule parameterized macro invocation into a legacy tree certificate,
preserving realized endpoints and proving `ExpansionCertificate.check = true`.
`parameterized_chain_checked_certificates_cross_instantiations` recodes a
chain over one abstract rule environment and returns accepted certificates
for both `BindingCode` realizations. The regression uses two steps: the first
macro captures an inner macro call as an argument, and the next step consumes
that call's literal argument. Direct Lean elaboration and the registered
`lean_proof_sharing_abstract_copier_transport` CTest passed (2/2 including
`lean_build`). The theorem's axiom audit is `[propext, Quot.sound,
Classical.choice]`, inherited from production checker soundness and existing
tree equality. This connects the binder-free parameterized-chain slice to the
actual certificate checker; the arbitrary `DerivationTemplate` grammar,
generated-binder transport, and complete T1 sufficiency remain open.
The latest SSH retry after this Lean change again received `Connection
refused` on port 8022, so the theorem and regression have not been transferred
to the Termux Debian PRoot environment.

The paired-chain result has now been lifted through the full
`ReusableParameterizedDerivation` composition relation. A new theorem returns
independently accepted certificates for both rule environments and handles
all four constructors: reflexivity, list context, paired parameterized macro
chains, and transitivity. Its regression embeds a real captured-argument macro
step inside a list context and composes a reflexive edge. The module build,
direct test elaboration, and registered CTest passed; CTest passed 2/2
including the Lean build fixture. Its axiom audit is `[propext, Quot.sound,
Classical.choice]`, inherited from the production checker and existing tree
equality. This completes checker-level composition for this relation only;
generated binders, arbitrary `DerivationTemplate` nodes, and full interface
sufficiency remain open.

The parametric generated-binder family is now imported by `NLisp.lean` and has
a dedicated CTest source. `generatedBaseStep_reuses_abstract_output` proves,
for arbitrary fresh counters, that the production `checkStep` accepts both
generated lambda steps and that their binder/reference outputs have the same
canonical abstract shape. `lake build
NLisp.ProofSharing.ParametricGeneratedBinderFamily`, direct Lean elaboration,
and focused CTest passed (2/2 including `lean_build`). The theorem audit is
`[propext, Quot.sound, Classical.choice]`. This is shape reuse for the single
base lambda pattern; it does not yet transport an arbitrary derivation through
generated-name instantiations or establish a compressed-DAG size bound. The
latest SSH retry still received `Connection refused` on port 8022; this update
has not been checked on Termux.

The recursive generated-binder expansion now also has an all-leaf invariant:
at depth `d`, its `2^d` leaf outputs abstract to repetitions of one canonical
lambda shape, while the concrete binder-token sequence is the left-to-right
range map and the offset-to-token function is injective. This provides a
formal separation between reusable leaf shape and per-leaf generated identity
for this binary family. It does not yet show that the compact checker can
verify the whole compressed derivation once or that arbitrary typed macro
families satisfy the same property. The module build passes; the added theorem
is included in the dedicated direct and CTest regressions.

The base lambda is also connected to the interface schema: its singleton
`FreshProfile` is structurally well formed with a typed integer binder at
offset zero, and the token read from the actual copier output equals
`instantiateGeneratedToken fresh 0`. This checks descriptor structure and
the generated-token schedule for this fixture. Full scope-path extraction and
rule-environment compatibility remain open.

`generatedBaseStep_crossInstantiation_certificates` now packages the paired
fixture result as two complete production certificates with exact source and
target endpoints. It proves both certificates are accepted, each concrete
binder token realizes offset zero under its own fresh base, the common
singleton profile is structurally valid, and abstract outputs agree. This is
checker-level cross-instantiation for the base rule; it does not yet transport
a multi-step derivation containing nested or sibling generated binders.

The recursive family now has an explicit tree certificate builder. For every
`level ≤ depth` and fresh base, the certificate has the actual expansion
tree's source and target and is accepted by `ExpansionCertificate.check`; the
right subtree begins at the counter after the left subtree's `2^level` fresh
binders. This verifies production certificate composition across sibling
generated scopes for the binary family. The certificate is still expanded in
the number of leaves; compressed-DAG transport and size bounds remain open.
Its constructor count is exactly `6 * 2^level - 5`, providing an exponential
tree-certificate baseline for benchmark comparison.

The family-specific `GeneratedFamilyDAGCertificate` stores depth, fresh base,
and one copy of each rule row. Its checker validates the exact rule
environment and checks one production step per distinct level; recursive
counter-profile evidence transports these rows to every sibling occurrence.
The soundness theorem unfolds an accepted compact certificate to an accepted
full tree certificate. There are exactly `depth + 1` rule rows versus
`6 * 2^depth - 5` nodes in the unfolded tree certificate, and the checker
rejects a missing rule table. This specialized schema is not yet integrated
into generic `checkSharedDAG`; its rule payload byte size and runtime cost
still need bounds and benchmarks.

The generated family now extracts binder names as well as token IDs from the
actual expansion tree. `generatedExpansionTreeBinderNames_eq_range_map`
proves the exact printed name at every leaf is determined by its relative
counter offset, just like `generatedExpansionTreeBinderTokens_eq_range_map`
proves for token identity. `checkGeneratedFamilyDAG_sound_with_binding_schedule`
combines both schedules with production-checker soundness. This closes the
name/token transport gap for this fixed generated-name algorithm; it does not
yet generalize generated-name realization to arbitrary macro systems.

`abstractAtomUsingGeneratedName` and
`realizeAtomUsingGeneratedName_abstractAtomUsingGeneratedName` provide the
generic atom-level bridge: distinct concrete generated names and token IDs
map to the same generated-offset abstract atom, and each instantiation
realizes it back to its own concrete value. Tree abstraction checks generated
spellings against the supplied name schedule. This is not yet a theorem
transporting arbitrary production derivations or generic shared-DAG
certificates.

`realizeAbstractTreeUsingGeneratedNames_abstractTreeUsingGeneratedNames`
now closes the tree-level abstraction round trip: whenever checked abstraction
of a concrete tree succeeds, realization with the same name schedule and
binding instantiation recovers that tree. The proof handles nested lists by
structural induction and delegates generated leaves to the atom-level
round-trip lemma. This is a semantic abstraction result; it still does not
transport a macro production derivation or establish generic DAG-checker
soundness. `#print axioms` reports `[propext, Classical.choice, Quot.sound]`.
The direct test and focused CTest passed, but the updated source could not be
transferred to Termux because the configured SSH port was refusing connections.

`checkedGeneratedTreeSharing_sound` packages the two-instance consequence:
if both checked abstractions produce the same abstract tree, realizing that
tree under each instantiation recovers the corresponding concrete tree. This
establishes a precise sufficient condition for syntax-level tree reuse. It
does not yet transport `Expands` or a macro production certificate; that
requires proving that rule selection and copier execution commute with the
binding instantiation. A regression instantiates a nested list with repeated
generated atoms at fresh bases 0 and 5; both checked abstractions produce the
same abstract tree, and the theorem reconstructs each concrete tree.

The generated atom realization now has an exact necessity characterization:
for one fixed generated offset and the same token instantiation, concrete
atoms are equal iff the two name schedules agree at that offset. The fresh-0
versus fresh-5 regression demonstrates rejection of the wrong spelling
schedule. This supports a restricted information-necessity claim for
generated-name realization, not a claim of complete interface minimality.

This characterization now lifts to `AbstractTree`:
`realizeAbstractTreeUsingGeneratedNames_eq_iff_agreeOnTree` proves that two
realizations with the same token instantiation yield equal concrete trees iff
the name schedules agree at every generated offset occurring in the tree.
A nested repeated-offset example changes the spelling at offset 0 and proves
that the resulting trees cannot be equal. The theorem audit reports only
`[propext]`; the direct Lean test and focused abstraction CTest passed, including
the full `lake build` fixture (2/2, 121.39s). This is still a syntax-level
necessity result for names under a fixed token schedule; it does not prove
general environment-interface minimality or `Expands`/certificate transport.

The necessity result now also compares different binding environments.
`realizeAbstractTreeUsingGeneratedNames_eq_iff_bindingsAgreeOnTree` equates
tree-realization equality with per-node equality of the realized token plus
equality of the generated spelling when the binding is generated. Its
`bindingRealizationsAgreeOnTree` predicate makes external-slot identity maps
and generated fresh bases explicit. Nested counterexamples reject equality
when either the generated base or an external mapping changes. The audit is
`[propext]`; direct Lean elaboration and focused abstraction CTest passed (2/2,
including the full `lake build` fixture, 120.85s). The predicate is also
decomposed by role in `realizationRequirementsAgreeOnTree`: builtin and rigid
tokens are fixed, used external slots require equal identity mappings, and
used generated offsets require equal fresh bases and printed names. The
equivalence from token-level compatibility to these role-specific conditions
also audits as `[propext]`. Thus the result is a necessary-and-sufficient
criterion for realization reuse of a given abstract syntax tree in this
model. It does not prove that the proposed interface extractor finds all and
only those dependencies in arbitrary derivations, nor transport `Expands` or
production certificates.
The post-change SSH probe to the configured Termux host again returned
`Connection refused` on port 8022; this version remains locally verified only.
A retry after the role-specific condition and final focused CTest also returned
`Connection refused` on port 8022; no latest-source remote build or memory
sample is available.

`BindingInterface.realizationRequirements_of_tree_coverage` now connects the
role-specific conditions to the actual interface schema. Its explicit
`interfaceCoversAbstractTreeBindings` premise requires every used external
slot and generated offset to be declared; the environment must honor those
slot mappings and generated names, and share a fresh base only when the tree
uses a generated binding. It derives the concrete realization requirements,
and `BindingInterface.realizations_equal_of_tree_coverage` then proves the two
realized trees equal. A regression uses a structurally accepted interface
containing one external slot and one generated binder. The predicate-to-
requirement theorem audits as `[propext, Quot.sound]`; the combined concrete
equality theorem inherits the same dependencies. The direct test and focused
CTest passed 2/2 (120.93s including the build fixture). Coverage, types, and
lexical visibility are still explicit assumptions/obligations; this does not
yet derive coverage or typing from the production macro semantics.

The tree-coverage premise is now executable. `checkInterfaceTreeBindingCoverage`
checks the used external slots and generated offsets, and
`checkInterfaceForAbstractTree` combines it with the existing structural
schema check. `checkInterfaceTreeBindingCoverage_sound` and
`checkInterfaceForAbstractTree_sound` justify passing successful results to
the checked realization-sufficiency theorem. A positive fixture is accepted;
a negative fixture omits a used external slot and is still accepted by the
structural check alone, but rejected by the combined checker. The checker
soundness and checked sufficiency audits include `[propext, Quot.sound,
Classical.choice]`. The direct Lean regression and focused CTest passed 2/2
(121.04s including `lean_build`). This checker covers role declarations only;
it does not validate types or lexical visibility against expansion semantics.
The post-change SSH retry returned `Connection refused` on port 8022, so this
version is local-only and has no updated PRoot memory sample.

The generated-token schedule also determines its fresh base: at a fixed
relative offset, `instantiateGeneratedToken leftBase offset` equals
`instantiateGeneratedToken rightBase offset` exactly when the bases agree.
This gives a second restricted necessity result for realization metadata,
with an explicit fresh-0/fresh-5 counterexample. The theorem audit reports
`[propext]`; it does not establish full interface minimality.

The poly certificate audit now has a regression requiring explicit rejection
of a generated theorem that depends on `sorryAx`. This protects the trust
boundary exposed by the failed `native_decide` performance experiment; it does
not resolve the outstanding source-body lowering proof cost.

## Typed binding-use visibility check

`TypedBindingUse` makes the per-occurrence facts needed for a typed interface
decision explicit: abstract identity role, spelling, type, origin, and lexical
scope path. `checkTypedBindingUse` checks those fields against the corresponding
interface entry. External and generated entries must also have a declaration
path that prefixes the use path. The prefix Boolean is reflected into
`ScopePathPrefix`; the soundness theorem for accepted uses and its prefix
reflection audit report `[propext]`.

Lean 4.8.0 built `NLisp.ProofSharing.BindingInterface`, and the direct
`Abstraction.lean` regression elaborated successfully. Tests accept a visible
nested use and reject a sibling-scope use, a type mismatch, and a definition
origin mismatch. This is a verified checker for supplied typed-use records.
The production typed-expansion semantics do not yet generate or validate these
records, so completeness of extraction and correspondence to all semantic
identifier occurrences remain open; this result does not close the main
semantic-interface gap.

The focused CTest run passed 2/2: `lean_build` took 128.46s and
`lean_proof_sharing_abstraction` took 7.69s (136.18s total). The latest SSH
probe failed before authentication with `Connection refused` on port 8022, so
this source revision has no Termux transfer, remote build, or fresh remote
memory measurement.

The checker was then tightened to compute the proposition-level admission
predicate itself. `checkTypedBindingUse_eq_true_iff` establishes both
soundness and completeness for the supplied record; both directional audits
are `[propext]`, and the direct Abstraction test still elaborates. This exact
reflection ensures the executable checker and its stated criterion cannot
drift apart. It does not establish that the production semantics generate a
complete and faithful set of `TypedBindingUse` records.

The scope relation itself now has proved reflexivity and transitivity, which
are needed to compose visibility through nested lexical regions. Regression
examples cover both laws. A clean focused CTest rerun on this final state passed
2/2 (`lean_build` 39.42s; Abstraction 7.80s; total 47.24s). An immediately
preceding run overlapped source edits and failed on missing newly added theorem
names; it was rerun after the build had incorporated the final source.
The scope reflexivity and transitivity proofs have no axiom dependencies. A
new SSH probe again returned `Connection refused` on port 8022, so the current
source could not be transferred or verified on Termux and no remote memory
sample is available.

## Concrete identity realization check

The typed-use admission record now connects to the existing
`BindingInstantiation` model. `checkTypedBindingUseRealization` checks the
role-validity premise and that `BindingInstantiation.realize` produces the
concrete token identity observed at the occurrence. Its acceptance theorem is
exact in both directions. The combined `checkTypedBindingUseAtIdentity`
requires both interface admission (name, type, origin, and scope visibility)
and this identity realization. Soundness returns an interface-admission proof
and a role witness realizing the observed identity; the converse holds given
such a witness for the occurrence's role. The relevant audits are
`[propext, Quot.sound]`.

Direct tests accept a correctly realized external slot and reject a wrong
token and an out-of-scope use; the module build and Abstraction elaboration
pass. The checker still receives the occurrence and identity as input. It is
not yet extracted from `ScopedSyntax.Expr`, nor does `ScopedSyntax` retain
printed names or macro origins, so production correspondence is unproved.
The focused CTest suite passed 2/2 after this integration (`lean_build`
113.83s; Abstraction 8.07s; total 121.94s).

The scoped checker now accepts a `ScopedSyntax.Var` whose type index is the
use's declared type, and obtains the concrete identity from
`ScopedSyntax.bindingId`. A ProofSharing-local `resolveScopedVariable` computes
the corresponding binding record; proved lemmas show its stored type is the
variable's type and its stored identity equals `bindingId`. The combined
soundness theorem therefore relates successful interface admission to an
actual typed scoped variable and a concrete identity realization. Tests cover
both de Bruijn positions in a two-binding scope and a successful external-slot
use. This code leaves the baseline `ScopedSyntax` semantics file unchanged.
The current direct elaboration and focused CTest pass 2/2 (`lean_build`
111.69s; Abstraction 7.96s; total 119.67s). Printed name, macro origin,
abstract role classification, and syntax traversal path are not carried by
`ScopedSyntax.Expr`; extracting and relating them from production expansion
evidence is still open.

An executable list checker now checks an explicitly supplied list of
`TypedScopedBindingUse` records. Its soundness theorem covers every member of
the list and supplies interface admission, a valid realization witness for
that scoped variable's identity, and its typed binding record. A completeness
theorem derives list acceptance from per-occurrence acceptance. Both audits
are `[propext, Quot.sound]`. Regression tests accept repeated visible uses and
reject a sibling-scope use. Focused CTest passed 2/2 (`lean_build` 110.80s;
Abstraction 8.16s; total 118.98s). The list itself is not yet generated from
the production expansion derivation, so the global coverage premise remains
unproved.
The scoped resolver's two projection theorems (`resolveScopedVariable_type`
and `resolveScopedVariable_identity`) have no axiom dependencies; a direct
Lean 4.8.0 elaboration after adding their `#print axioms` checks passed.

The typed expression grammar now has an exhaustive variable-occurrence
collector. Each record keeps the context, type, de Bruijn variable, and path
from the expression root; recursive traversal includes lambda and match
bodies. `collectCTypedStepOutputOccurrences` applies this to the typed output
inside a certified C step. A conversion helper creates the checker input when
the selected scoped environment has the occurrence's type context. Thus type
and syntax path are obtained from the typed AST itself. Names, macro origins,
role classification, and per-path concrete environments still need additional
evidence. Focused CTest on the collector passed 2/2 (`lean_build` 111.81s,
Abstraction 8.17s; total 119.99s); the CTypedStep wrapper was added afterward
and its module build passed. The remaining crucial bridge from all collected
typed occurrences to every concrete output-tree atom under `output_corresponds`
has not been proved.

The follow-up CTest on the latest source, including `collectCTypedStepOutputOccurrences`, passed 2/2 (`lean_build` 45.73s, Abstraction 8.98s; total 54.72s). SSH to the configured Termux host again returned `Connection refused` on port 8022, preventing transfer and remote memory/build verification. Repository-wide `git diff --check` reports widespread trailing whitespace across changed files, so no broad line-ending rewrite was made.

A structural count theorem now proves that `collectTypedVariableOccurrences` returns exactly one record for every variable node in the typed AST, including binder bodies. The targeted module build passed, followed by focused CTest 2/2 (`lean_build` 115.16s; Abstraction 8.50s; total 123.68s). This does not yet show correspondence to every concrete C output atom.

A new necessity theorem demonstrates that occurrence paths are required for the binding interface: a use below the declared visibility path is admitted, while an otherwise identical use in a sibling path is rejected. An observation that erases only the use path cannot decide admission soundly and completely. The InterfaceNecessity module build and direct Necessity test elaboration passed; the theorem depends on `[propext]`.

For the current exact-environment shared DAG, acceptance now implies the cost semantics charges at least one unit per certificate entry. This follows from a positive per-entry charge and the successful-prefix recursion, so a valid table cannot skip checks. The SharedDAGCost module build, direct test elaboration, and focused CTest passed (2/2; total 3.00s). Its axiom audit is `[propext, Quot.sound, Classical.choice]` through existing checker infrastructure. This is a traversal lower bound, not the missing polynomial bit-cost upper bound; copier internals and string/big-integer costs remain outside the model.

CTest registration for the path-necessity result passed 2/2 (1.82s total). The latest Termux SSH attempt to port 8022 was refused, so no remote transfer or memory/build verification was possible in this turn.

The accepted-table cost lower bound is recorded: successful checking charges at least one unit per entry. The SharedDAGCost build, direct test elaboration, and focused CTest passed 2/2 (3.00s total); axiom dependencies are `[propext, Quot.sound, Classical.choice]` through existing checker infrastructure.

The per-entry cost theorem now uses one explicit endpoint cap: the largest encoded endpoint in the verified prefix. Every DAG row is bounded by `2 * entryBits + ruleCount + 2 * prefixLength + 2 * prefixEndpointMaxBits`, including transitivity comparisons. The module build and focused CTest passed 2/2 (3.00s total). A whole-table polynomial upper bound still requires bounding the prefix endpoint maxima cumulatively; copier internals and string/big-integer operation costs remain outside the current model.

CTest after the prefix-maximum endpoint bound passed 2/2 (2.57s total).

A cumulative endpoint-growth theorem now bounds the largest tree-node count among all final verified-summary endpoints by the encoded bits of the shared DAG. Each row can only reuse a previous endpoint or add syntax nodes explicitly carried by its payload; row payload nodes are bounded by row bits. Focused build and CTest passed 2/2 (9.93s total). Axiom dependencies are `[propext, Quot.sound, Classical.choice]` through existing verification witnesses. This gives the needed global cap for endpoint structure; the remaining step is to feed it through the full cost recurrence for a closed-form whole-checker upper bound.

The cost traversal now also proves that successful verification appends exactly one summary per row, so prefix length grows by precisely the number of checked entries. Together with the endpoint-growth bound, this supplies two invariants for a whole-table cost theorem. Focused CTest passed 2/2 (3.28s total); the theorem inherits `[propext, Quot.sound, Classical.choice]` from the verified-summary checker.

For successful DAG verification, each row's modeled cost is now bounded using the final verified-prefix length and endpoint-node maximum. Prefix extension and endpoint monotonicity make these static caps valid for every earlier row. The resulting entry fold is bounded by `2B + B*(ruleCount + 4B)`, where `B` is the certificate bit size; the proof uses the existing row-count and endpoint-payload bounds. Lean 4.8.0 module build succeeded and focused CTest passed 2/2 (lean_build 1.04s, targeted test 2.80s; total 3.86s). This is a bound for the defined checker cost model, not machine bit complexity: copying internals, string comparisons, and big-integer operation costs are still omitted. Termux SSH remains unavailable (prior attempts refused port 8022); no source transfer or remote memory/build result is claimed.

The polynomial envelope is now connected to the public `checkSharedDAGWithCost` result: if the checker accepts, its modeled cost is at most `2B + B*(ruleCount + 4B)`. The proof extracts the successful final prefix, applies exact prefix-length growth and endpoint-node caps, then bounds the static envelope. The targeted test includes a regression example and `#print axioms`; direct elaboration and focused CTest passed (2/2, 4.08s). Axiom audit for the new theorem is `[propext, Quot.sound, Classical.choice]`, inherited through existing verified-summary/checker infrastructure. This closes the polynomial upper bound only for the explicit cost semantics.

After the public-checker theorem was added, the complete registered ProofSharing CTest selection passed 19/19 in 61.51s, including rule transport, compressed and shared DAG checks, negative cases, family examples, and all focused cost tests. This is a Lean-side suite result; it does not establish the still-open general typed derivation-transport theorem or remote Termux verification.

The `macros` example was benchmarked once on the local Linux x86_64 host with Lean 4.8.0. Tree certificates were 233,555 bytes; shared-DAG certificates were 229,699 bytes (3,856 bytes / 1.65% smaller). Generation times were 75.24s and 66.08s respectively. Independent verification succeeded for both (75.32s tree, 64.93s shared DAG); sampled peak RSS was approximately 853 MB for both. This is a single-run preliminary observation, not a statistical performance claim, and shared-DAG syntax-tree reuse count was 39. The complete raw CSV is `benchmarks/tree-vs-shared-dag-macros-linux-repeat1-2026-12-07.csv`.

Rule-footprint extraction now has a shared-DAG success theorem. If the DAG is accepted and every declared rule has extractable matcher metadata, there exists a `RuleDependency` list reconstructed from the table's macro rows; its keys equal the exact ordered use list, including repeated uses. This makes the extractor's precondition explicit: general accepted DAGs can use rule ASTs that do not admit this interface metadata, and the result is not yet a complete binding/type interface. The module and direct example compile; the focused CTest passed 2/2 (2.74s). The theorem inherits `[propext, Quot.sound, Classical.choice]` through the verified summary checker.

After adding this extractor theorem, all 19 registered ProofSharing CTests passed again in 61.15s, including the abstraction, transport, DAG, and negative-case selections.

A fresh SSH probe to `u0_a288@192.168.40.62:8022` again returned `Connection refused`; consequently this turn did not transfer the updated source or obtain Termux memory/Lean-version evidence. Local Lean 4.8.0 remains the verification environment for the new result.

The rule extraction bridge is now typed: `typedRuleContractInfo_metadata_agrees_any` proves that a successful typed-rule decode forces the matcher metadata decoder to return the same macro name and arity for any rule AST. `extractAcceptedTypedSharedDAGRuleDependencies` therefore needs only the premise that each declared rule decodes as a typed contract; it produces an ordered dependency list whose every row is verified against that decoder. A repeated two-row typed macro example passes direct Lean elaboration and focused CTest 2/2 (3.00s). The theorem's axiom dependencies remain `[propext, Quot.sound, Classical.choice]` from DAG summary witnesses.

That reconstructed list is now also proved to satisfy the existing `checkSharedDAGRuleFootprint` gate, including exact use coverage, no unused dependency records, typed name/arity checks, and membership in the rule environment. The concrete repeated typed macro test exercises this path. Direct Lean elaboration and focused CTest passed 2/2 (3.44s); after generalizing the decoder agreement, it passed again 2/2 (3.19s). Axiom dependencies are `[propext, Quot.sound, Classical.choice]`.

The general decoder-agreement proof proceeds by inverting the successful typed rule AST shape and reusing the field-retention theorem. This means extraction no longer assumes a separate metadata-completeness fact: typed decoder success supplies it. It still does not prove that every source rule produced by `CExpansion.sourceRules` is typed, so the process-certificate integration condition remains outstanding.

An additional path removes even that environment-wide premise when an existing checked rule footprint is available. `extractSharedDAGRuleDependencies_of_checkedFootprint` uses the footprint's cover and per-dependency typed checks to reconstruct the exact ordered macro-row list, prove every reconstructed dependency typed, and prove its key belongs to the rule environment. It does not require unused rules to be typed. The repeated-rule test passes; focused CTest passed 2/2 (3.66s), with axiom dependencies `[propext, Quot.sound, Classical.choice]`. This is a post-check reconstruction theorem: a producer must still supply dependencies to run the original footprint gate.

The reconstruction theorem is now connected to `CheckedSharedExpansion`: its checked footprint field yields the extracted ordered rows, typed metadata, and normalized-source rule membership. The wrapper module builds; the new registered ProcessSharedDAGCertificate test passed 2/2 including the Lean build fixture (1.78s total). Its axiom audit is `[propext, Classical.choice, Quot.sound]`. This closes the process-wrapper extraction bridge after footprint validation, but does not yet remove the producer-supplied dependency list from the certificate format.

The complete ProofSharing CTest selection passed 20/20 after registering the process-wrapper test (63.48s total), including the new extraction bridge, cost, transport, DAG, and negative-case tests.

A producer-facing alternative `CheckedAutoSharedExpansion` now omits the `ruleDependencies` field. Its validation gate extracts dependencies directly from DAG macro rows, checks the DAG and freshness, and validates the extracted typed footprint. `reconstructed_auto_shared_rule_dependencies` proves the rows can be recovered from this wrapper with exact order/multiplicity and source-rule membership. The wrapper module and axiom audit pass; the process-wrapper CTest passes 2/2 (1.81s), and all 20 ProofSharing tests pass (63.55s). This removes the manually supplied dependency list from the Lean-side wrapper variant. The serialized C/Python path was subsequently switched to the derived-footprint checker; its local generator and independent-replay tests passed, as recorded in the Termux verification entry.

## Termux verification resumed (2026-12-07)

- Reconnected to the configured Termux host over SSH and read Debian PRoot memory: 5.4 GiB total, 4.0 GiB used, 108 MiB free, 1.3 GiB available. Confirmed Lean 4.8.0 aarch64 and Lake 5.0.0. Transferred a 2.3 MiB source archive (excluding build caches) from the canonical local tree and extracted it under `/root/NLisp-verify`.
- On the latest local tree, focused CTest passed 4/4: benchmark metrics, `lean_build`, shared-interface extraction, and process shared certificate (3.69s; existing build cache made `lean_build` 0.33s). On Debian PRoot, `lake build NLisp.ProcessSharedDAGCertificate` completed successfully, and both `lake env lean` proof-sharing test files elaborated. The checker-dependent axiom audit is `[propext, Quot.sound, Classical.choice]`.
- Direct remote `lean` without Lake failed because package context was absent; the Lake invocation succeeded. Remote Python metric tests remain unverified: the Termux-shared `python3` resolves to an Android binary inside Debian and fails to link (`libc++.so` is only 37 bytes); Debian has no `/usr/bin/python3`. Local `tests/benchmark_certificates.py` passed 2/2 earlier. Remote CMake/CTest and C/Python end-to-end CLI replay were not run.
- Update to the earlier status above: during this same work sequence, the serialized C/Python path was switched to `checkSharedDAGWithExtractedRuleFootprintFresh`; it no longer serializes a dependency sidecar. The generator integration test and CLI certificate plus independent replay test passed locally, and local benchmark metrics passed 2/2. Remote Python replay remains unverified for the Android Python runtime limitation described above.

## Full-suite resource check (2026-12-07)

- Ran the complete CTest selection except `lean_bridge`: 51/52 passed in 807.18s. All 20 registered ProofSharing tests passed, including shared-interface extraction, process integration, compressed-certificate soundness, size/cost bounds, transport, and negative cases. The sole failure was `poly_bridge`: 2 of its 3 generated-program examples exceeded their per-command 180s limit; the other 3 of 5 subtests passed.
- Re-ran `examples/polymorphism.nlisp` directly without the 180s wrapper. Lean ran for 3:29.79 total and was killed with status 137 while checking generated module `NlispCertificate.Part44` (359-byte source; declaration `VerifiedPolyProgram.sourceBodyLowered1`). The failure is therefore a resource termination in the long generated proof-module import chain, in addition to the too-short test timeout. `examples/math_macros.nlisp` was not rerun directly. No claim of successful full CTest is made.
- A full `ctest` invocation including `lean_bridge` was interrupted after its Python bridge remained in long certificate generation without returning results; it is not counted as a pass. The targeted shared-DAG generator and CLI certificate/independent-replay tests had passed earlier. Further `lean_bridge` coverage is still needed, and the polymorphic proof chain needs lower peak memory or a larger-memory verifier host.
- Follow-up `lean_bridge` checks on the current tree: `LeanBridge.test_kernel_axiom_audit` passed (1 test, 10.68s); the shared-DAG direct-checker generator test and CLI certificate plus independent replay both passed (2 tests, 65.72s). The full `lean_bridge` class has not completed as one suite and remains unverified beyond these named checks.
- Current C/Python rejection-path checks passed locally: Lean rejects an altered certificate; generated certificates containing `sorryAx` or an extra axiom are rejected; and shared-DAG format is refused in termination mode (the mode-rejection case was run twice). Four unittest invocations passed in 7.44s.
- Resource-focused exporter update: introduced a shared `CProgramSyntax.forms` AST module and made `CProgramScope.forms` an alias of it. The poly proof blocks now compile immediately after that source syntax, before independent C name/copy and later process/termination proofs; dependency inspection showed those later blocks are not referenced by the poly blocks. This preserves the same source data and later scope correspondence while shortening the generated module import chain. The current shared-DAG generator/CLI replay/format-selector tests passed 3/3 (94.34s), and `polymorphic_recursion.nlisp` produced and Lean-checked a poly certificate in 67.68s. This did not resolve larger cases: direct `polymorphism.nlisp` still ended status 137 at Part14 (2:28.78), and `math_macros.nlisp` at Part10 (2:17.36), both at `sourceBodyLowered` theorem checking. An attempted `native_decide` replacement for `rfl` was reverted: no `Decidable` instance exists for the generated expression equality, and the axiom gate correctly rejected the failed tactic's `sorryAx`.
- After the generated-proof ordering change, retransferred the latest 2.3 MiB source archive to Termux. Remote and local SHA-256 for `tools/verify_lean.py` matched (`dfd199a3eba7d18e5718d4d2de11ee325669414de9993305b034bac7af41d5f9`). Debian PRoot again passed `lake build NLisp.ProcessSharedDAGCertificate` and both `lake env lean` files for shared-interface extraction and process shared certificates. Remote Python remains unavailable as noted above.
- A later type-mode regression exposed an ordering dependency: `CExpansionCorrespondence` for `builtins.nlisp` uses `CCopyCorrespondence.actual0` and `substitution0_sound`. The generator now keeps the required order `source → name → copy → expansion → scope` after the early poly block. `LeanBridge.test_all_builtin_type_certificates` passed after correction (1 test, 124.66s); the shared-DAG generator/CLI replay tests passed in the corrected order (2 tests, 67.46s).
- The final order was retransferred to Termux as a 2.3 MiB archive. Local and remote `tools/verify_lean.py` SHA-256 matched (`b3c3a5be8028b02e68343e71ea46301c9652b2c4d5ea670ad8d800c6600e2873`); remote `lake build NLisp.ProcessSharedDAGCertificate` and both Lean proof-sharing test files passed again.

## Termux reconnection and benchmark rerun (2026-12-07)

- SSH to `u0_a288@192.168.40.62:8022` succeeded with the configured key and strict known-hosts file. Debian PRoot reported Lean 4.8.0 aarch64; memory was 5.4 GiB total, 4.0 GiB used, 97 MiB free, 1.4 GiB available, and 868 MiB swap used.
- Repeated the local `macros` benchmark (one repetition). Tree/shared-DAG certificate sizes were 233,670/227,919 bytes (2.46% smaller for DAG); generation was 71.72/63.39s and independent verification 71.55/63.04s. Sampled peak RSS was about 851/855 MB. Both formats passed. Raw results: `benchmarks/tree-vs-shared-dag-macros-linux-rerun1-2026-12-07.csv`.
- This rerun's within-run environment hash is `c29be10f…bf3e0a`; the earlier run used `f21d1b78…95a3625`. Although the NLisp executable hash matches, the differing environment hashes prevent treating these as controlled repetitions or claiming a stable speedup. Both remain single repetitions.

## Complete typed-occurrence annotation (2026-12-07)

- Added `TypedOccurrenceResolution`, indexed by the exact typed-AST occurrence it annotates. `resolveTypedVariableOccurrences` now fails if any collected variable lacks name-resolution metadata, and on success returns paired occurrence/use rows. `resolveTypedVariableOccurrences_first_projection` proves the output rows contain the original traversal in precisely the same order, ruling out omission or reordering at this adapter boundary. A CTypedStep wrapper applies it to `step.typed.output`.
- Added a regression resolver over the existing three-variable expression; the resolver succeeds and the projection theorem recovers the exact collector list. Lean 4.8.0 built `NLisp.ProofSharing.Instantiation`, and direct elaboration of `tests/ProofSharing/Abstraction.lean` passed. The new projection theorem has no axiom dependencies.
- This makes completeness conditional on total resolver metadata and does not derive that metadata from `CTypedStep.output_corresponds`, concrete C output atoms, or source name resolution. Role, spelling, origin, and concrete scope identity extraction remain open; general derivation transport is unchanged.
- The first version of the projection theorem used a simplifier path whose audit included `propext`. Replacing the option branches with constructor-level equality elimination removed that dependency; both local and Termux Lean 4.8.0 now report no axioms for the theorem. Local registered CTest `lean_proof_sharing_abstraction` passed 2/2 (Lean build fixture 119.84s, Abstraction 8.95s; total 128.87s).
- Retransferred the latest full source archive from the local canonical tree. Remote SHA-256 values match local for `Instantiation.lean` (`2990c671…8302119`) and `Abstraction.lean` (`28dc7c16…254ed03`). Debian PRoot successfully rebuilt `NLisp.ProofSharing.Instantiation` and elaborated the Abstraction regression file, including the zero-axiom audit.
- Added `readTyped_eq_of_same_atom_name`: for the core typed reader, atoms with equal spellings decode to the same typed expression regardless of their distinct concrete token IDs or origins. This proves that name-based typed decoding alone cannot recover identity-sensitive source binding information. The theorem was elaborated in the Abstraction file; its axiom audit is `[propext, Quot.sound, Classical.choice]`, inherited through the reader and lexical decoder. It is a boundary/indistinguishability result, not the missing identity reconstruction theorem.
- After adding that boundary theorem, retransferred the source archive. Local and Termux SHA-256 match for `Instantiation.lean` (`e3f58f9e…74f015d`) and `Abstraction.lean` (`166b1b81…d05f2082`). The latest Debian PRoot Lean 4.8.0 build and direct Abstraction elaboration pass; the axiom audit reports zero axioms for the occurrence projection theorem and the listed inherited dependencies for the reader limitation theorem.

## C name environment to typed identity bridge (2026-12-07)

- Added `typedEnvironmentOfNameEntries`, which mirrors the ordered `CNameResolution.Entry` environment as typed variable bindings (head at de Bruijn index zero, tail variables lifted). `lookupTyped_nameEntries_resolves_to_identity` proves any `Resolves` derivation yields the corresponding typed lookup and the selected entry's concrete identity. `lookupTyped_nameEntries_findName_identity` composes this with C's executable `findName` success theorem.
- Regression uses duplicate spelling `x` with distinct identities 11 and 22. C front-to-back lookup selects identity 11; the constructed typed environment returns a de Bruijn variable whose scoped identity is exactly 11. `lake build NLisp.ProofSharing.Instantiation`, direct Lean elaboration/axiom audit, and registered Abstraction CTest passed. Audit for the new findName bridge: `[propext]` via the existing C name-resolution relation.
- This closes environment lookup once a typed environment has been constructed from the same ordered C entries. The production `readTypedOutput` call sites still accept separately supplied name/type environments, and there is no theorem that those environments match the concrete scope and macro output tree; whole-output occurrence/path alignment and general derivation transport remain open.
- The latest local registered CTest passed 2/2: `lean_build` 122.66s and `lean_proof_sharing_abstraction` 9.68s (132.42s total).
- The latest source archive was retransferred. Local/Termux hashes match for `Instantiation.lean` (`c33769b3…3e5b5eff`) and `Abstraction.lean` (`c6f4aa5a…b80f1f7b4`). Debian PRoot Lean 4.8.0 rebuilt `NLisp.ProofSharing.Instantiation` and elaborated the regression; its audit agrees that the `findName` bridge depends on `[propext]`.

## Typed de Bruijn occurrence to C name-entry bridge (2026-12-07)

- Added `typedNameEntryAtVar`: when a typed variable's context types match the ordered C name-entry scope, its de Bruijn index selects the corresponding entry and interpreted type. `resolveTypedOccurrenceFromEntries` derives the occurrence's name and lexical scope from that entry; role classification and origin remain explicit caller policies.
- The regression turns the annotation into a scoped binding use and confirms the proof-sharing interface accepts it for the selected external identity. Local direct Lean elaboration passed and focused CTest passed 2/2 (9.77s total). Axiom audits: entry selection and resolver totality `[propext]`; occurrence projection has no axioms.
- Reconnected to Termux SSH. Termux and Debian PRoot each report 5.4 GiB RAM, approximately 1.3 GiB available; swap use was 900 MiB. Debian reports Lean 4.8.0 aarch64. The latest archive was transferred; local and remote SHA-256 match for `Instantiation.lean` (`cf6b96c8fb7f9a704800890706a65c18779c7cb285e6416cde6bdce0d7030d30`) and `Abstraction.lean` (`1ec073044f511096e3617b7481a309b645f72ae5acaad10ec2b7bb94ae89c676`). Remote module build and direct Abstraction elaboration passed.
- The bridge assumes the typed variable context and C name-entry list describe the same environment. Production `readTypedOutput`/C output-tree alignment, automatic role/origin derivation, full derivation transport, and remote C/Python replay remain open.

## Typed reader atom identity bridge (2026-12-07)

- Added `readTyped_atom_nameEntry_identity`. Under explicit non-literal classification premises, an atom decoded by `readTyped` using `typedEnvironmentOfNameEntries` resolves to the same typed de Bruijn variable and concrete identity selected by C's `findName`. The premises account for the reader's Boolean/unit, string, character, float, and integer literal branches.
- A regression for atom `v` with token/binding identity 103 exercises the reader and identity conclusion. Local module build and direct Abstraction elaboration passed; focused CTest passed 2/2 (128.75s, including a 118.46s Lean build fixture). The theorem audit is `[propext, Quot.sound, Classical.choice]`, inherited through `readTyped` and its lexical decoder.
- The theorem closes the atom-name decoding step only when the exact same ordered entries construct the typed environment and the C name environment, and when role/origin are supplied separately. Compound-tree occurrence/path alignment, production environment construction, and general typed derivation transport remain open.
- Retransferred this revision to Termux. The module hash (`e58afeda2caa69ccb62dc500047f367ccf9f506b815af8abccdd9ac387f539e8`) and Abstraction test hash (`21df438c9313ae7c5d144a0896b72d8bb26de74185a9f336f54680381c0437de`) match. Debian PRoot Lean 4.8.0 rebuilt the module and elaborated the regression file successfully.

## Reader-to-occurrence resolver composition (2026-12-07)

- Strengthened the lookup bridge to retain the exact ordered entry index: `lookupTyped_nameEntries_findName_index` proves the variable returned by the generated typed environment has an index whose `entries.get?` is the same entry selected by C's `findName`. This preserves first-match behavior even when names are shadowed.
- Added `readTyped_atom_nameEntry_index` to carry that exact entry index through the non-literal atom branch of `readTyped`, and `resolveTypedOccurrenceFromEntries_selected` to turn a selected index into the corresponding occurrence annotation without changing name or scope.
- A duplicate-name regression composes these results: reading atom `v` chooses the first of two `v` entries, and the typed occurrence resolver returns that entry's name, scope, and supplied role/origin. Local module build, direct Abstraction elaboration and focused CTest passed; CTest was 2/2 (127.78s total, Lean build fixture 118.11s). The index lookup theorem depends on `[propext]`; reader/index and resolver selection audits are `[propext, Quot.sound, Classical.choice]` and `[propext]`, respectively.
- Retransferred this latest source revision. Local and remote SHA-256 match for `Instantiation.lean` (`413cf2cf23b950d5a3535c3be1d1a4b5dfb08d439c161a4b1bbeb76dc6988389`) and `Abstraction.lean` (`45fa921aa31875558a3d5eee8c64b4d6e528f4d59348e580e88076a5b193ff2a`). Debian PRoot Lean 4.8.0 rebuilt the module and elaborated the regression file successfully.
- This composition still handles a single reader atom and assumes the ordered entry list is already the production typed environment. It does not align all atoms in a compound output tree with the typed AST traversal/path, infer role/origin from the macro expansion trace, or prove general derivation transport.

## Binary typed reader path alignment (2026-12-07)

- Added `readTyped_add_of_variable_operands`: when both operands decode to integer variables, the typed reader's `(+ left right)` result is the nested builtin application used by the typed calculus. `collectTypedVariableOccurrences_add_two_vars` proves its exact AST occurrence paths: left `[0,1]`, right `[1]`; it is axiom-free.
- A source-tree regression uses two separately resolved names (`v`, `w`) and verifies C tree paths `[1]`, `[2]` select the respective operand atoms while the decoded typed expression has the two occurrence paths above. Thus the source/AST path translation for this concrete reader constructor is made explicit; the paths differ because the reader inserts a builtin application node.
- Local module build and direct Abstraction elaboration passed. Focused CTest passed 2/2 (127.99s total; Lean build fixture 118.20s). The reader-constructor theorem inherits `[propext, Quot.sound, Classical.choice]`; the AST occurrence path theorem has no axiom dependencies.
- The latest archive was retransferred. Local/remote SHA-256 match for `Instantiation.lean` (`1d0ec0d0f960d5193c15e99e98189af7dfb228b96939131c66b36caae4e1e6e5`) and `Abstraction.lean` (`5887a33cfa64172eced92c0d574e616b49bb8a35f81a80d1c20bf35c19e415d0`). Debian PRoot Lean 4.8.0 rebuilt the module and elaborated the regression successfully.
- This is a verified path case for binary addition, not a general tree/AST alignment theorem. The remaining reader constructors, binder-introducing output forms, production C output correspondence, and role/origin derivation still need to be covered.

## Conditional occurrence enumeration and reader reduction limit (2026-12-07)

- Added and tested the axiom-free structural theorem `collectTypedVariableOccurrences_ite_three_vars`, which enumerates condition/yes/no variables at typed AST paths `[0]`, `[1]`, `[2]` in source branch order.
- Attempted to connect this result directly to `readTypedOutput`'s `if` case. Broad simplification of the mutual recursive reader exceeded Lean's simplifier step limit; concrete `rfl` reduction of the reader on a small conditional expression exited with status 137 (resource/OOM). That failed reader theorem and the OOM regression were removed; the module and existing tests were rebuilt and rerun after removal.
- The latest local direct Abstraction elaboration passed, and focused CTest passed 2/2 (127.00s on the source revision; after adding the isolated conditional-occurrence example, the registered CTest passed again 2/2 in 9.94s with cached Lean build). No reader/output alignment claim is made for conditionals. A compositional theorem for the `readTypedOutput` branch, rather than kernel computation through the entire mutual reader, is required.
- Termux Lean verification also passed on the final isolated conditional-occurrence example. Latest local/remote SHA-256 values match: `Instantiation.lean` `11a4344adf433f5abbe8c8a0a04b903777b7d2700b90cdaf6f5b1dc8a98d7f4a`; `Abstraction.lean` `9e3549c80eafc1e4013b315dfc2d03317fb34d177b0fbc4cb622a90064bd76b8`. Debian PRoot Lean 4.8.0 rebuilt the module and directly elaborated the regression file. Remote C/Python integration remains unverified.
- A follow-up tried using the generated `readTypedOutput.eq_1` equation directly with a local heartbeat increase. The mutual-definition equation expansion still exceeded simp/heartbeat limits and did not yield a stable reference in the proof module; the experiment was removed. The restored source hashes are unchanged from the verified Termux archive above. The restored local build passed, and focused CTest passed 2/2 again (10.04s, cached Lean build). This confirms the conditional reader bridge remains open while preserving the last verified source state.

## Typed reader identity necessity (2026-12-07)

- Added an impossibility witness using the actual `readTyped` observation. Two requests have the same atom spelling and differ only in token identity; the reader produces equal observations, while complete atom-preservation validity distinguishes the requests. Therefore a checker receiving only the typed reader output cannot be both sound and complete for that preservation property.
- The local module build and `tests/ProofSharing/Necessity.lean` elaboration passed. Focused CTest passed 2/2 (Lean build fixture plus `lean_proof_sharing_necessity`, 4.17s with cached artifacts). The theorem audit is `[propext, Quot.sound, Classical.choice]`, inherited from the actual typed reader. The witness is scoped to this observation model and does not rule out supplying identity from a separate certificate field.
- Transferred archive `nlisp-proofsharing-20261207-r3.tar.gz` to Termux and verified hashes: `InterfaceNecessity.lean` `5e85d43dbe3085b06de8707c3c8b0394ee474b6316f1ec8bfc244380d65e689a`; `Necessity.lean` `b908add0317d6252332dc5d313f86bdb8df232544b365d7810970fafd188f253`. Debian PRoot Lean 4.8.0 built the dependency graph (14/14) and elaborated the necessity test with exit code 0; the axiom audit matched local. During the large dependency rebuild, Termux reported 5.4 GiB RAM, 1.0–1.2 GiB available, and about 1.0 GiB swap used.
- General reader-output identity transport, conditional reader/tree-path alignment, production role/origin extraction, complete derivation transport, remote C/Python replay, and the broader compression/size/cost guarantees remain open.

## Controlled benchmark evidence audit (2026-12-07)

The preserved 24-row, three-repeat `macros` comparison is a controlled paired
experiment within that run: every row has the same NLisp executable hash
`b7ef8231e1bd0ddebb90f0f0eee64e2b656c4ca6c26890c11d66d55bf7fdaf49` and the
same environment hash
`99afec30d09b3b892b7d6e6f48d7e61d383615f847b8220f992cb51f4e20f32c`. Median
certificate-generation time was 70.139 s (tree) versus 59.368 s (shared DAG),
verification with re-execution 70.586 s versus 59.391 s, and independent
verification 71.506 s versus 59.254 s. Serialized bundles were 233,395 and
227,233 bytes respectively, a 2.64% reduction. Thus the earlier note that a
controlled multi-run comparison remained open referred to combining separate
runs with different environment hashes; it does not invalidate this paired
three-repeat run. The newer one-repeat process-footprint comparison is recorded
separately and also pairs both formats under one environment hash. This evidence
is specific to `macros` on the recorded Linux/Lean setup. Checker-step
instrumentation, other representative workload families, and a theorem linking
these empirical metrics to the formal abstract cost model remain open.

The benchmark harness now records SHA-256 values for the NLisp executable,
`tools/verify_lean.py`, the benchmark harness itself, and the example source in
both successful and failed rows. The test `tests/benchmark_certificates.py`
passed 3/3 after this change. A fresh paired one-repeat run on 2026-12-08
completed all eight measurements successfully; raw data is preserved at
`benchmarks/tree-vs-shared-dag-macros-linux-provenance-2026-12-08.csv`. Tree
versus shared-DAG bundle sizes were 233,670 versus 227,919 bytes (-2.46%), and
proof body source was 494,000 versus 447,896 bits (-9.33%). Generation took
79.526 versus 67.499 s (-15.12%); verification with re-execution took 78.265
versus 67.347 s (-13.95%); independent verification took 77.864 versus 68.038
s (-12.62%). Each pair used the same NLisp binary, verifier, harness, input
source, and environment hashes recorded in the CSV. Sampled peak RSS was
844–854 MB. This one-repeat result complements, but does not replace, the
three-repeat run above; neither supports a general performance claim.

The provenance-harness change was transferred to Termux in
`nlisp-proofsharing-20261208-r4.tar.gz`. Termux SHA-256 matched the local
`tools/benchmark_certificates.py` (`772ab9f2c9f5e20b21b786fd5526a67cedfd4f42f27185beca614bd5185e4226`)
and `tests/benchmark_certificates.py`
(`98c328faca346943dc0abf6066f8c3fec6690cc69b0f41e8fefa64b3d760dc4a`); the
three Python regressions passed there as well. This was a Python-only change,
so no remote Lean rebuild was needed.

A follow-up scratch proof for the conditional reader tried factoring the `if`
branch into a standalone helper, unfolding the reader only at the result
hypothesis, and definitional reduction with symbolic child trees. The helper
and targeted unfold paths again hit Lean's simplifier-step limit; `rfl` could
not discharge the branch-name equality. These scratch files were kept under
`/tmp` and did not alter the verified source tree. A reader refactor or an
explicitly generated branch equation remains necessary before proving general
conditional output alignment.

## Typed AST occurrence path prefix theorem (2026-12-08)

Added `collectTypedVariableOccurrences_paths_extend_base`: for every expression
constructor, each variable occurrence collected beneath a supplied base path
has that base path as a prefix. The proof composes the path extension at each
child edge and does not depend on `readTypedOutput` reduction. The regression
checks both the generic prefix property and the concrete lifting of three
conditional occurrences under base `[4, 7]`.

`lake build NLisp.ProofSharing.Instantiation`, direct elaboration of
`tests/ProofSharing/Abstraction.lean`, and its CTest target passed. CTest was
2/2 including `lean_build` (124.94s; abstraction test 9.71s). The new theorem's
axiom audit is `[propext]`; no project-defined axiom was added. This supplies
the subtree-to-root path prefix fact for occurrence tables, but does not yet
prove distinct paths, exact source-tree alignment for all constructors, or
identity/role/origin extraction for production output trees.

The same r6 snapshot was transferred to Debian PRoot over the resumed Termux
SSH connection. SHA-256 matched locally and remotely for
`NLisp/ProofSharing/Instantiation.lean`
(`12cc51041f34b75446647f3139c4341ad388ade84735fe77cd4d9c49f0d94637`) and
`tests/ProofSharing/Abstraction.lean`
(`abe32049b7b7115b5f785ddcf00095d2187060ecf8ee0ba2d97b3aca58e40837`).
Debian PRoot Lean 4.8.0 built all 13 dependency targets and directly
elaborated the Abstraction test successfully. The new path theorem again
audited as `[propext]`. During the build, sampled Termux memory was 5.4 GiB
total with about 1.2 GiB available and 1.2 GiB swap in use. This validates
this Lean snapshot on the ARM64 PRoot environment; it does not establish that
the full C/Python integration suite or large certificate workloads fit its
available memory.

## Typed occurrence path depth bound (2026-12-08)

Derived `collectTypedVariableOccurrences_path_length_ge_base` from the
path-prefix theorem: every collected occurrence's path is at least as long as
the supplied base path. The theorem adds no new traversal assumptions; its
axiom audit is `[propext]`, inherited from the prefix theorem. The regression
checks the bound for a conditional AST collected beneath `[4, 7]`.

The module build and direct Abstraction elaboration passed. Focused CTest
passed 2/2: `lean_build` 116.07s and `lean_proof_sharing_abstraction` 9.99s
(126.07s total). This gives a structural lower bound for addresses, but does
not prove path uniqueness, equality with source C-tree paths, or extraction of
binding identity and provenance from production outputs.

The updated snapshot was retransferred as archive
`nlisp-proofsharing-20261208-r7.tar.gz`. Local and Debian PRoot SHA-256 values
match for `Instantiation.lean`
(`59cbbf2a5f4a03621d4d82fff4661415408503980f2279f40071f8952b7b68a2`) and
`Abstraction.lean`
(`56c610d575350d7f10b6e324e44de6e8b28da266420f15e94f24cd5bcdd762bb`). The
remote Lean 4.8.0 build passed all 13 targets, and direct Abstraction test
elaboration passed with the new theorem audited as `[propext]`. During remote
compilation `free -h` reported 5.4 GiB RAM, about 1.2 GiB available, and 1.3
GiB of 6.0 GiB swap used. Debian PRoot denied reading `/proc/swaps` directly,
so swap use is based on `free` only. This verifies the Lean artifact on the
remote ARM64 environment; it does not verify remote C/Python integration.

## Typed occurrence path uniqueness (2026-12-08)

Added `PairwiseDistinctBy` and proved
`collectTypedVariableOccurrences_paths_pairwise_distinct` by induction over
the typed expression. For each pair of sibling children, occurrence paths
begin with different child-edge indices; cancelling the common parent prefix
therefore rules out equal paths. The test applies the theorem to a conditional
expression with three variable occurrences. The axiom audit is
`[propext]`, inherited from path-prefix preservation; no project axiom was
introduced.

Local `lake build NLisp.ProofSharing.Instantiation` and direct Abstraction
elaboration passed. Focused CTest passed 2/2: `lean_build` 116.16s and
`lean_proof_sharing_abstraction` 10.00s (126.17s total). Archive r8 was
transferred to Termux; hashes match for `Instantiation.lean`
(`6cb21e82807235c752e6ae9259e25ef288a5d413d2f381d6b878be47318c242f`) and
`Abstraction.lean`
(`610b37c1f3d7eb6f8005d1d6da1059b21117c4251dd9903bcd47c7cd040a84b4`).
Debian PRoot Lean 4.8.0 built all 13 targets and directly elaborated the
regression successfully. Unique typed AST paths are now proved, but their
alignment with every source C-tree constructor and with production output
identity/origin metadata remains open.

The final r9 source snapshot was rebuilt after a small linter-only cleanup.
Final local/Termux hashes match for `Instantiation.lean`
(`abe9924752569e5927b6163e2bb86c7c4b8a7d5bc51e8efa4d6f797728159bd0`) and
`Abstraction.lean`
(`610b37c1f3d7eb6f8005d1d6da1059b21117c4251dd9903bcd47c7cd040a84b4`).
Termux Debian PRoot Lean 4.8.0 again built all 13 targets and elaborated the
test file successfully. Final local CTest passed 2/2 (`lean_build` 114.69s,
Abstraction 10.19s; 124.94s total). The final path uniqueness theorem remains
audited as `[propext]`.

## Compositional C-tree path alignment for typed addition (2026-12-08)

Added `treeAtPath_append` and `treeAtPath_append_eq_of_selected` in
`NLisp.CExpansion`. These state that a path lookup can be decomposed at a
selected child subtree. In `NLisp.ProofSharing.Instantiation`,
`collectTypedAddition_occurrence_paths_align_source` applies that law to the
reader's typed addition shape: every left-operand variable occurrence has
typed path `[0, 1] ++ suffix` and maps to C-tree path `[1] ++ suffix`; every
right-operand occurrence has typed path `[1] ++ suffix` and maps to `[2] ++
suffix`. The existing successful `readTyped` addition regression now checks
this mapping for all collected occurrences.

Local `lake build NLisp.ProofSharing.Instantiation`, direct Abstraction
elaboration, and focused CTest passed; CTest was 2/2 (`lean_build` 180.55s,
Abstraction 9.98s; 190.56s total). Archive r10 was transferred to Termux.
Local and remote hashes match for `CExpansion.lean`
(`57dbeb1696a6ceaed501133c4411f278535c22ac0b7f0086635e5af9a12f6fc1`),
`Instantiation.lean`
(`02484c70ac5dc7fcdb6bf8f279f51ff6d6274940777c1ee866062cfea884f79f`), and
`Abstraction.lean`
(`9dbd18fdd3d2eb937ee51d0de86485ea2b825add853112726d602c88297f553d`). Debian
PRoot Lean 4.8.0 built all 13 targets and elaborated the regression. The new
path-composition and addition-alignment theorems audit as `[propext]`. At
remote build time `free -h` reported 5.4 GiB RAM, 1.4 GiB available, and 1.4
GiB of 6.0 GiB swap in use. This proves address translation for `+` output
structure; it does not yet prove that each addressed source node retains the
same concrete token identity, origin, and binding role, nor cover other
reader constructors.

## Binary subtraction and comparison reader alignment (2026-12-08)

Generalized the typed-application alignment theorem to curried binary
builtins whose function expression has no variable occurrences. Operand paths
are structurally independent of the result type. Added reader lemmas for
`(- left right)` and `(< left right)`, plus regressions which read both
operands from the C name environment, assert the actual `readTyped` result,
enumerate every typed variable path, and translate each path back to the
corresponding source operand subtree. This exercises an integer-valued
operator (`-`) and a boolean-valued operator (`<`).

Local Lean module build and direct Abstraction elaboration passed. Focused
CTest passed 2/2 (`lean_build` 113.22s, Abstraction 10.41s; total 123.64s).
The generalized path-alignment theorem audits as `[propext]`; reader lemmas
inherit the existing typed-reader dependencies. The r11 Termux build and
direct test passed for the preceding source revision; r12 remote evidence for
the new change is recorded below. Coverage remains limited to `+`, `-`, and
`<`. Identity/origin/role extraction from addressed C atoms, other Reader
constructors, complete interface necessity/sufficiency, and whole derivation
transport remain open.

The r12 source, regression, and report snapshot was then transferred together
with the task log. Local/remote hashes matched for all four files. Debian
PRoot Lean 4.8.0 built all 13 targets and directly elaborated the updated
Abstraction regression with exit code 0. `free -h` before and after reported
5.4 GiB RAM total, 1.6 GiB available, and 1.6 GiB of 6.0 GiB swap in use.
This closes remote Lean verification for the `-` and `<` cases; remote CTest
and C/Python replay remain unverified.

The shared-DAG C/Python bridge was also re-run locally on the current tree:
CLI generation plus independent replay, and the `--expansion-format shared`
selector each passed (2/2 tests, 84.47s). Independent replay used
`--nlisp NO_SUCH_EXECUTABLE`, so it did not depend on the C expander. Remote
C/Python execution remains unverified because the Debian PRoot environment
cannot use the Termux Android Python runtime.

## Cross-instantiation binding-footprint sufficiency (2026-12-08)

Added `CrossInstanceTypedScopedBindingUse`, which pairs one abstract typed
binding-use record with its source and target lexical scopes. The theorem
`checkTypedScopedBindingUses_crossInstantiation_sound` proves that an
accepted source footprint remains admitted by the same interface in the
target when each source-valid abstract role remains valid and the target
scope identity equals that role's target realization. The example changes an
external slot's concrete token from 4 to 7 while retaining the same abstract
slot, name, type, origin, and visibility. A negative example leaves the target
scope at token 4 and is rejected.

Direct Abstraction elaboration and focused CTest passed; CTest was 2/2
(`lean_build` 114.97s, Abstraction 10.68s; 125.67s total). The theorem audit
is `[propext, Quot.sound]` through the existing checker/equality machinery.
This establishes a sufficient condition for transporting the checked
binding-use footprint only. It does not show that production expansion
evidence extracts the paired footprints, nor transport macro copying or a
whole `Expands` derivation. The r13 source and records were transferred to
Termux with matching hashes for all four files. Debian PRoot Lean 4.8.0 built
all 13 targets and elaborated Abstraction successfully; the axiom audit
remained `[propext, Quot.sound]`. `free -h` reported 5.4 GiB RAM, about 1.6
GiB available, and 1.6/6.0 GiB swap in use. This verifies the result on
ARM64, but does not establish cross-environment `Expands` transport or remote
CTest/C/Python integration.

The same argument is now bidirectional. The theorem
`checkTypedScopedBindingUses_crossInstantiation_iff` states that the source
and target footprint checkers agree exactly when role validity agrees for
every occurrence and both scoped token identities equal their respective
realizations. The concrete external-slot example checks this equivalence at
identities 4 and 7. The theorem audit is `[propext, Quot.sound]`. Direct
Abstraction elaboration and focused CTest passed (2/2: build 113.89s,
Abstraction 10.67s; 124.57s total). This is an iff for the occurrence checker
only; production extraction of paired footprints and `Expands` derivation
transport remain open. The r14 module, regression, and research records were
transferred together; all four hashes matched. Debian PRoot Lean 4.8.0 built
all 13 targets and elaborated Abstraction with exit code 0. Both transport
theorem audits report `[propext, Quot.sound]`. `free -h` before/after showed
5.4 GiB RAM total, 1.6 GiB available, and 1.6/6.0 GiB swap in use. No remote
CTest or C/Python test was run.

Added `TypedVariableOccurrence.toCrossInstanceTypedScopedBindingUse` to
construct that pair from one typed-AST occurrence and source/target resolver
annotations. It requires both annotations to agree on abstract role, name,
and origin, then carries the same de Bruijn variable into both typed scopes.
The external-slot regression now uses this constructor rather than manually
assembling the paired record; the incorrect target identity remains a
rejection case. Module build, direct Abstraction elaboration, and focused
CTest passed (2/2: build 114.54s, test 11.03s; 125.58s total). This closes
single-occurrence construction from resolver outputs. Pairing entire resolver
traversals and proving their metadata policies sound are still open. This
increment was transferred as r15 with the module, regression, and records;
all four local/remote hashes matched. Debian PRoot Lean 4.8.0 built all 13
targets and directly elaborated the test successfully. The theorem audits
remain `[propext, Quot.sound]`. `free -h` showed 5.4 GiB RAM total, 1.6 GiB
available, and 1.6/6.0 GiB swap used before and after. This verifies the
single-occurrence constructor on ARM64, not remote CTest or C/Python
integration.

After r13, the local registered Lean ProofSharing selection was rerun on the
same source state and passed 20/20 in 67.34s. It includes abstraction,
necessity, derivation-template, rule/copier transport, shared certificate and
cost proofs, generated-binder families, and negative checks. This is not a
full project CTest pass; `poly_bridge` remains the known timeout/resource
failure.

## Complete pairing of typed occurrence resolvers (2026-12-08)

Extended the single-occurrence constructor to a total list traversal,
`resolveCrossInstanceTypedVariableOccurrences`. It runs source and target
resolvers over the same typed occurrence list and rejects missing annotations
or disagreement about abstract binding role, name, or origin. The successful
result-length theorem proves that no input occurrence is omitted. The
singleton regression exercises this pairing and the length result. Module
build and direct Abstraction elaboration passed. The length theorem's audit is
`[propext, Classical.choice, Quot.sound]`, inherited from the current
resolution/equality machinery. Focused CTest passed 2/2 (`lean_build` 0.32s,
Abstraction 11.08s; total 11.44s). The r16 Termux verification is recorded
below. The resolver functions still rely on caller-supplied metadata
policies; proving those policies complete against production expansion
evidence remains a major T1 obligation.

The r16 module, regression, and records were then transferred to Termux;
all four local/remote SHA-256 values matched. Debian PRoot Lean 4.8.0 built
all 13 targets and directly elaborated Abstraction. The length theorem's
audit remains `[propext, Classical.choice, Quot.sound]`. `free -h` before and
after reported 5.4 GiB RAM total, 1.6 GiB available, and 1.6/6.0 GiB swap in
use. This verifies the paired resolver traversal on ARM64; it does not prove
complete T1 or cover remote CTest/C/Python integration.

## Data-carrying heterogeneous traces (2026-12-08)

Added `ParameterizedExpansionEdgeData` to retain the successful matcher,
rule-selection, safety, and fuel evidence alongside each abstract edge. The
inductive `ParameterizedExpansionTrace` can therefore carry arbitrary finite
heterogeneous chains, and `toSharedDAGEntries` lays them out as one macro row
per edge plus one `.trans` row per join. Proved the exact accounting invariant
`entries.length + 1 = 2 * stepCount`; a regression converts a two-edge proof
chain to a trace. The conversion theorem uses `Classical.choice` to recover
existential witnesses. Local target build and direct regression elaboration
passed. `#print axioms` reports `[Classical.choice]` for chain-to-trace and
`[propext, Classical.choice, Quot.sound]` for the length invariant, inherited
from the parameterized abstract machinery. Source and regression were
transferred to Termux `NLisp-verify-r7`; both SHA-256 values matched. Debian
PRoot Lean 4.8.0 built the target and elaborated the updated regression
successfully. Remote `free -h`: 5.4 GiB RAM total, 1.7 GiB available, 1.6/6.0
GiB swap used. The generated arbitrary-length table has not yet been proved
accepted by the shared-DAG checker; compressed-size improvement and end-to-end
C/Python integration remain open.

## Shared-DAG traversal invariants for generated tables (2026-12-08)

Added generic verifier lemmas showing that a successful nonempty table leaves
its root at the last verified-prefix position and that each accepted row adds
exactly one summary to the prefix. These facts justify the indices used by the
arbitrary-length trace layout (`priorEntries.length - 1` for the previous root
and `priorEntries.length` for the new macro row). `SharedDAG` and the dependent
`AbstractCopierTransport` targets build, and the direct regression file
elaborates. Axiom audits: root-last `[propext, Quot.sound]`; prefix length
`[propext, Quot.sound, Classical.choice]`. This closes the index accounting
support lemmas only: the trace-to-checker induction and arbitrary-length
acceptance theorem remain open.

## Verified-row constructors and two-row append lemma (2026-12-08)

Connected each `ParameterizedExpansionEdgeData` value to its checked
`VerifiedSummary`: its retained selection, hole match, safety, and fuel proofs
establish the exact `checkStep` acceptance predicate used by the shared-DAG
verifier. Added a generic `verifySharedDAGAux_append_two` lemma that composes a
previous successful traversal with one accepted step row and one accepted
composition row. `AbstractCopierTransport` builds and its direct regression
file elaborates. Axiom audits: edge verification
`[propext, Quot.sound, Classical.choice]`; two-row append
`[propext, Quot.sound]`. These constructors and operational lemmas do not yet
establish that a trace's generated composition row passes its indexed lookups
and endpoint join; the arbitrary-length checker theorem remains open.

## Arbitrary-length heterogeneous trace checker acceptance (2026-12-08)

Proved `ParameterizedExpansionTrace.sharedDAG_checked`: every generated table
is accepted by `verifySharedDAGAux`, has one verified summary per table row,
and leaves the original concrete source/target at the final root. The proof
uses the root-last and prefix-length invariants, each edge's checked summary,
and an explicit trans lookup/join proof at every append. Added
`HeterogeneousParameterizedExpansionChain.has_sharedDAG`, converting the
existing proof-only finite heterogeneous chain into a `SharedDAGCertificate`
accepted by `checkSharedDAG` with exact endpoints. Regressions cover converted
two-edge and three-edge chains as well as the row-count invariant. Axiom audit
for trace checker acceptance and chain producer:
`[propext, Quot.sound, Classical.choice]`; trace conversion itself uses
`[Classical.choice]`. Refactoring trans summary construction exposed two
existing downstream proof breakages in `SharingFamilies` and `SharedDAGCost`;
both were updated to unfold the factored `transSummary`, and the complete Lean
build dependency set now passes. Focused CTest passed 2/2: `lean_build`
12.54s and abstract-copier regression 7.67s (20.23s total). Transferred all changed Lean modules, regression, and research records to
Termux `NLisp-verify-r7`; all seven local/remote SHA-256 values matched.
Debian PRoot Lean 4.8.0 built the 41-target dependency set and directly
elaborated the regression successfully. Post-run `free -h` reported 5.4 GiB
RAM total, 2.4 GiB available, and 2.0/6.0 GiB swap used. This proves
arbitrary-length checker acceptance for heterogeneous parameterized edges;
it does not yet prove general typed macro derivation transport, certificate
size improvement, or C/Python integration.

## T1 shadowing-aware pattern references (2026-12-08)

Extended the arbitrary-length atom-pattern reference-copy result to duplicate
binder spellings. `patternBinderStackLookup` scans the newest binder first and
returns its position in the source binder list; this matches the prepended
rename-stack behavior of the concrete copier. Proved that this lookup agrees
with `lookup` on `patternBinderRenamePairs`, and that successful positions are
within the binder list. The new
`copyPatternWithMacros_atom_environment_reference_body_shadowing` theorem
handles arbitrary branching reference trees and establishes a concrete
`ReferenceCopyTree` in the actual final rename environment. Regressions pin
down same-name stack precedence and the selected offset. The axiom audit is
`[propext, Quot.sound, Classical.choice]`, inherited from copier/profile
machinery. Local focused CTest passed 2/2 (`lean_build` and
`lean_proof_sharing_reference_tree`). This is reference-copy preservation for
atom-only patterns; it does not yet connect the selected offset to generated
typed binding metadata or establish whole match/derivation transport.
The same five changed source/test/document files were transferred to Termux
`NLisp-verify-r7`; remote hashes matched the copied files. Debian PRoot Lean
4.8.0 built the 17-target `ReferenceTree` dependency set and directly
elaborated the regression file, including the axiom audit. Post-run memory was
5.4 GiB total, 2.3 GiB available, and 1.9/6.0 GiB swap used. This confirms
that the current T1 reference-copy scope is verifiable on the secondary host;
it does not verify the unrelated C/Python integration or full project suite.

## T1 shadowing offset to generated identity (2026-12-08)

Proved `patternBinderStackLookup_token_offset`: when an atom pattern's
emitted-token list follows the concrete contiguous fresh-token profile, the
newest matching binder's stack position equals its generated offset. Added
`copyPatternWithMacros_atom_environment_shadowing_generated_lookup`, which
connects this selected binder to lookup in the actual successful copier
environment without a distinct-name premise. Then
`copyPatternWithMacros_atom_environment_shadowing_reference_realizes_generated`
proves that an atom body reference copies to the selected `.generated offset`
under a `BindingInstantiation` with the same fresh base. Regression checks a
duplicate `x` binder pattern and verifies selection of offset 1. Axiom audits
for both production-copy theorems report
`[propext, Quot.sound, Classical.choice]`, inherited from existing copier and
counter-profile evidence. Focused local CTest passed 2/2 after correcting the
regression's equality orientation. The selected identity is now connected to
abstract generated identity, but type/scope descriptor lookup from the
typed `BindingInterface`, nested pattern scopes, and whole match derivation
transport remain unproved. Termux received the updated module, test, and
research records with matching SHA-256 values; Debian PRoot Lean 4.8.0 built
the 16-target `RuleTransport` dependency set and elaborated
`ReferenceTree.lean` including the new axiom audits. Post-run memory was
5.4 GiB total, 2.2 GiB available, and 1.9/6.0 GiB swap used.

## T1 typed descriptor column alignment (2026-12-08)

Added `materializeGeneratedBindings_get?_correspondence` to show that at any
list index, a successful materialization preserves both the generated offset
and the corresponding extracted `name/type/scopePath` metadata. This is the
key index-based bridge needed when spelling-based lookup is shadowed. A
regression uses two descriptors both named `x` with different types and
scope paths and confirms that index 1 carries offset 2 and the second
descriptor. `Instantiation` builds; focused local CTest passed 2/2
(`lean_build` 119.92s and Abstraction 12.91s; 132.86s total). The complete
typed-match extraction already pairs the copied pattern schedule and metadata
lists in order, but a theorem selecting the matching metadata row from the
shadowing lookup index and a full end-to-end match/body copier transport are
still open. The generic correspondence theorem is axiom-audited in the
Abstraction regression; `#print axioms` reports `[propext]`. Termux received
the updated module, regression, and research records with matching hashes.
Debian PRoot Lean 4.8.0 built the 13-target `Instantiation` dependency set and
elaborated the Abstraction regression. Post-run memory was 5.4 GiB total,
2.2 GiB available, and 1.9/6.0 GiB swap used.

## T1 typed match metadata name order (2026-12-08)

Added `pairGeneratedBindingMetadata_names` and
`extractTypedMatchMetadataFromSources_names`, plus a source-driven binder-name
projection for checked match-case schedules. A successful typed metadata
extraction therefore preserves the binder spelling sequence, including
duplicates, in the same order used by the counter-profile offsets and later
interface materialization. The Abstraction regression checks the existing
`Cons x xs` case yields names `["x", "xs"]` and that these equal the names
projected from its typed descriptors. Axiom audits: `[propext]` for the pair
lemma and `[propext, Quot.sound]` for the source-driven match theorem. Local
focused CTest passed 2/2 (`lean_build` 121.10s and Abstraction 13.00s;
134.13s total). This proves source-order name alignment at the typed match
extractor boundary; mapping a particular match-case-local shadowing lookup
index through prior-case counter shifts to its exact descriptor and proving
whole body/derivation transport remain open. Termux received the updated
module, regression, and research records with matching hashes; Debian PRoot
Lean 4.8.0 built the 13-target `Instantiation` dependency set and elaborated
the Abstraction regression, including axiom audits. Post-run memory was
5.4 GiB total, 2.2 GiB available, and 1.8/6.0 GiB swap used.

## T1 shadowing index to typed generated descriptor (2026-12-08)

Added `sequentialBinderOffsets_get?`, proving each entry of the contiguous
generated-offset schedule equals its pattern index. In `RuleTransport`,
`patternBinderStackLookup_name_at_offset` recovers the source spelling at the
newest shadowing-selected stack position, and
`patternBinderStackLookup_materialized_typed_descriptor` joins that selected
index to a materialized descriptor, preserving offset, name, type, and scope
path. Its hypotheses make the boundary explicit: metadata names must equal
pattern-source names in order and materialization must succeed. The duplicate
`x` regression selects index 1 and obtains the second descriptor (`Boolean`,
scope `[1]`, offset 1). The two new transport theorem audits report
`[propext, Quot.sound, Classical.choice]`, inherited through the existing
copier/profile and equality machinery.

Local focused CTest passed 2/2 (`lean_build` cached; RuleTransport 17.55s;
18.05s total). Updated Lean sources and regression were sent to Termux
`NLisp-verify-r7`; all three local/remote SHA-256 values matched. Debian PRoot
Lean 4.8.0 built the 16-target RuleTransport dependency set and directly
elaborated the regression with the axiom audits. Post-run memory was 5.4 GiB
total, 2.1 GiB available, swap 1.8/6.0 GiB used. This closes the local
single-pattern positional descriptor bridge. It does not yet derive the
case's complete typed metadata and prior-case offset shifts together from an
actual checked match schedule, nor transport a complete match body or
expansion derivation; full T1 remains open.

## T1 case-local shadowing to checked typed descriptor (2026-12-08)

Extended the case-base work with `extractTypedMatchCaseBinderNamesFromSources`
and `extractTypedMatchBinderNamesFromSources_get?_case`; a selected local
spelling is now located at its source-derived flattened binder index.
`extractTypedMatchMetadataFromSources_get?_case_name` transports that lookup
to the same row in successfully extracted typed metadata.

The new `patternBinderStackLookup_checkedMatch_typed_descriptor` theorem
combines those results with the actual `CheckedMatchCaseSchedule`, its case
count/index/offset bases, the successful `copyCasesWithMacros` execution, and
successful interface materialization. It proves that a shadowing-selected
local binder points to the same global descriptor row and counter-relative
offset, preserving name, type, and scope. The two-`Cons` regression selects
`ys` at local index 1 in the second case and identifies the concrete
descriptor at global index 3 / offset 3, type `List Integer`, scope `[1]`;
the checked copier emits generated tokens 23 and 26 for that case. The axiom
audit is `[propext, Quot.sound, Classical.choice]` through the existing
checker/profile and equality evidence.

Local Instantiation and RuleTransport target builds and direct Lean
elaboration of both Abstraction and RuleTransport regressions passed. The
focused CTest integration was interrupted earlier while silent; it has not
been rerun for this increment. These results close the selected binder to
typed descriptor bridge for the supported checked `Cons`/`Some` pattern
grammar. Complete nested match body/derivation transport and broader pattern
typing remain open. Per user steering, this revision remains local and has
not been transferred to Termux.

## T1 case-local positions in flattened match schedules (2026-12-08)

Added `matchCaseBinderCounts`, `matchCaseBinderIndexBases`, and
`matchCaseBinderOffsetBases` for checked recursive match-case sources. The
case-local index theorem `matchCaseBinderOffsets_case_local_index` proves
that, given the respective source-derived case row/count/base evidence, a
local pattern position maps to the correct flattened descriptor-list index
and counter-relative generated offset. Its induction handles bound cases
(adding prior pattern binder count and body advance) and empty-pattern cases
(adding only body advance). Supporting `get?` lemmas expose the bound-pattern
prefix/tail and empty-case schedule shifts. A concrete two-case `Cons` test
has two binders per case: second-case local index 1 maps to global descriptor
index 3 and offset 3. The theorem audit reports
`[propext, Classical.choice, Quot.sound]` through existing recursive profile
and list equality evidence.

Local `lake build NLisp.ProofSharing.Instantiation` and
`lake build NLisp.ProofSharing.RuleTransport` passed. Direct Lean elaboration
of the Abstraction regression (including the two-case example and axiom
audit) and RuleTransport regression passed. A focused CTest attempt was
interrupted after it stopped producing output, so no CTest pass is claimed.
At this point the case-local position is connected to the flattened offset
schedule when its row/count/base premises are supplied; proving those
premises from a selected typed case together with the metadata row, then
transporting the complete copied body/derivation, remains open. Per user
steering, these changes have not been transferred to Termux yet.

## T1 shadowing lookup to copied body atom (2026-12-08)

Added `copyPatternWithMacros_atom_selected_reference_body_shadowing` in
`ReferenceTree.lean`. Starting from a successful atom-pattern copy, its
reported atom list, a shadowing-aware stack selection, and a same-spelled body
reference, the theorem identifies the actual recursive copier output as the
selected binder's name and token with the source reference origin. It covers
duplicate source spellings and arbitrary pattern-list length; body safety is
derived from the selected lookup rather than separately assumed. The proof
composes the existing arbitrary-tree reference copier with the actual rename
stack, and its axiom audit is `[propext, Quot.sound, Classical.choice]`.

`lake build NLisp.ProofSharing.ReferenceTree` and direct elaboration of
`tests/ProofSharing/ReferenceTree.lean` passed. The regression is parametric in
the successful pattern-copy result and confirms the later duplicate binder is
the body reference target. This closes the concrete name/token bridge for an
atom body in the supported reference-only copier subset. It is not yet
composed with the checked match typed-descriptor theorem or a whole expansion
derivation; nested body trees with this selected-descriptor conclusion,
special-form dispatch, and full T1 remain open. No CTest was run for this
increment. Per user steering, no files were transferred to Termux.

## T1 body-reference token shifted to the checked case base (2026-12-08)

Strengthened the selected body-reference result with
`copyPatternWithMacros_atom_selected_reference_body_token`: a successful
atom-pattern copy proves that the shadowing-selected copied atom token is
`instantiateGeneratedToken fresh localIndex`. Added
`copyPatternWithMacros_atom_case_body_reference_shifted_token`, which shifts
that identity over the generated counters consumed by preceding match cases.
For a local offset `i` and case base shift `s`, the copied body reference now
has the concrete token `instantiateGeneratedToken fresh (s + i)`, proved from
the successful pattern copy itself.

The regression copies a two-binder `y`/`ys` pattern at counter 6, selects the
later `ys` binder at local offset 1, and proves the actual copied body atom is
`#%nlisp8` with token 26. With outer fresh base 4 and prior-case shift 2, the
same token is `instantiateGeneratedToken 4 3`, matching the second-case
descriptor offset 3 established by the checked-match regression. The shifted
theorem audit is `[propext, Quot.sound, Classical.choice]` through existing
copy/profile machinery. Local ReferenceTree build and direct test elaboration
passed. Focused CTest `lean_proof_sharing_reference_tree` passed 2/2 including
the `lean_build` fixture (23.02 seconds total). This composes local body
copying with token schedule arithmetic; a
single theorem deriving the case pattern-copy premises and descriptor
metadata from the full `copyCasesWithMacros` output, plus complete derivation
transport, remain open. No files were transferred to Termux for this
increment.

## T1 extract local pattern/body copies from the full case scan (2026-12-08)

Added `copyCasesWithMacros_profile_extract_bound_pattern`. It recurses over
`RecursiveMacroCopyProfileCaseSources` and inverts the successful production
`copyCasesWithMacros` scan at each row. For any indexed nonempty-pattern case,
it returns the exact source case, its successful `copyPatternWithMacros`
result, the local rename environment, and the successful body-copy result.
Crucially, the returned pattern copy starts at `fresh + offsetBase`, where the
offset base comes from the same checked recursive schedule. The proof accounts
for earlier pattern binders and body counter advances, including empty cases.

The ReferenceTree regression uses an actual successful two-`Cons` scan from
counter 4 through counter 8 and extracts the second case's pattern/body
subcopies at its source-derived offset base 2. The module build and direct test
elaboration passed; the theorem axiom audit is
`[propext, Classical.choice, Quot.sound]`, inherited from existing recursive
profile/copy checker results. This removes the detached per-case copier
success premise for the supported checked profile. Connecting extracted
pattern atoms and body references directly to the typed descriptor theorem in
one result, broader match dispatch, and full derivation transport remain open.
Focused CTest `lean_proof_sharing_reference_tree` passed 2/2, including the
`lean_build` fixture (22.85 seconds total); direct `ReferenceTree.lean`
elaboration also passed. No files were transferred to Termux.

### Atom body copier fuel alignment

Added `copyWithMacros_atom_fuel_irrelevant`: for any atom and any two positive
fuel values, the production copier returns the same result. This closes a
small but necessary interface gap between a body-copy call extracted from the
case scanner (which uses its recursive profile fuel) and the reference-tree
body theorem (which uses `referenceTreeFuel`). The regression compares the
same generated `ys` reference at fuel 1 and 12. `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]`, inherited from Lean's standard
environment. ReferenceTree built, direct test elaboration passed, and focused
CTest `lean_proof_sharing_reference_tree` passed 2/2 (22.34 seconds total).
The atom-fuel bridge is now used in the concrete checked two-case regression
below. A single generalized theorem doing the entire composition for arbitrary
checked schedules remains open. Transfer to Termux remains paused.

### Recovering atom binders from checked pattern names

Added `patternNames_success_atom_list`. A successful production
`patternNames` result now yields an atom list whose `Tree.atom` image is the
original pattern parameter list, and whose ordered names reproduce the
reported binder spellings. This gives the extraction path a proved conversion
to the atom lists consumed by shadowing lookup and typed descriptor transport;
the regression uses the actual two-binder `y`/`ys` case. The theorem audit is
`[propext]`. ReferenceTree build and direct test elaboration passed; focused
CTest passed 2/2 (22.64 seconds total). The conversion is now used by the
atom-level extractor and the concrete composition regression below.

### Atom-level output from whole-case extraction

Extended `copyCasesWithMacros_profile_extract_bound_pattern` so its result
also contains the selected case's successful `patternNames` evidence. Added
`copyCasesWithMacros_profile_extract_bound_pattern_atoms`, which composes
that evidence with `patternNames_success_atom_list` and the production
`copyPatternWithMacros_atom_environment` theorem. It now returns both the
source binder atoms and copied binder atoms, their exact Tree-list shapes,
the actual rename environment, and the profile-derived counter, all from the
full `copyCasesWithMacros` success. Its audit is
`[propext, Classical.choice, Quot.sound]` through the existing scan/profile
checker. ReferenceTree built and directly elaborated; focused RuleTransport
and ReferenceTree CTests passed 3/3 (33.32 seconds including `lean_build`).
The extractor now also returns `afterPattern = fresh + offsetBase +
patternAtoms.length`, from the production pattern-copy result.

### Joint two-case copier, token, and descriptor regression

The RuleTransport regression now consumes the source and copied Atom lists
recovered by `copyCasesWithMacros_profile_extract_bound_pattern_atoms` from
the successful whole two-case scan. It proves their identities using the
source/copied case rows and `treeAtomList_injective`, applies the shifted body
reference theorem, and uses atom-fuel irrelevance to show the body copy
extracted from the scan emits `#%nlisp8` at token 26. The same recovered binder
lists determine the shadowing-selected `ys` lookup passed to
`patternBinderStackLookup_checkedMatch_typed_descriptor`, which yields the
descriptor at flattened index 3, generated offset 3, type `List Integer`, and
scope `[1]`. Direct RuleTransport elaboration passed; focused RuleTransport
and ReferenceTree CTests passed 3/3 (43.26 seconds including `lean_build`).
This closes the concrete two-case T1 chain. Generalizing the combined result
over arbitrary checked schedules and transporting complete derivation traces
remain open. No files were transferred to Termux.

### Scanner-fuel version of the shifted body-token theorem

Added `copyPatternWithMacros_atom_case_body_reference_shifted_token_at_fuel`.
It composes the structural shifted-token result with atom-copy fuel
independence, so callers may provide the positive fuel used by the enclosing
case scan and its actual extracted body-copy success directly. The concrete
two-case regression now invokes this combined theorem on the extracted body
copy and derives the same `#%nlisp8` token 26 result. Its axiom audit is
`[propext, Quot.sound, Classical.choice]`, inherited from the profile/copy
proofs it composes. Direct RuleTransport and ReferenceTree test elaboration
passed; focused CTest passed 3/3 (`lean_build`, RuleTransport, ReferenceTree;
42.91 seconds total). The regression now exercises the generalized theorem
alongside its prior fuel-equality proof. A single theorem composing arbitrary checked schedules,
shadowing selection, typed descriptor recovery, and body copying remains open;
complete derivation transport is also unfinished. Termux transfer is paused.

### Arbitrary profiled case extraction to selected body token

Added `copyCasesWithMacros_profile_selected_body_atom_token`. For any
nonempty case selected by a recursive macro-copy case profile, it starts from
the successful whole `copyCasesWithMacros` run, recovers the source and copied
pattern atoms and the actual body copy, then proves that a supplied
shadowing-aware binder selection gives the body reference its generated token
at `fresh + caseOffset + localIndex`. It also proves the body copy leaves the
counter at the pattern counter. This handles arbitrary case indices and
profile values in the supported `RecursiveMacroCopyProfileCaseSources`
grammar. Its axiom audit is `[propext, Classical.choice, Quot.sound]`.
`lake build NLisp.ProofSharing.ReferenceTree`, direct ReferenceTree test
elaboration, and focused CTest passed (2/2: `lean_build`, ReferenceTree;
22.88 seconds). The theorem does not yet recover the matching typed
descriptor itself or transport a complete expansion derivation. Termux
transfer remains paused.
## Match-option checked-role bridge (2026-12-08)

Added `checkedMatchOptionOccurrence_hasAbstractRole`. For each of the three
typed match-option subterms (scrutinee, `None` branch, and `Some` branch), the
theorem composes the typed occurrence-path alignment, selected source subtree,
source atom/token witness, typed-interface admission, and agreement between
the code and instantiation realizations. It returns the corresponding abstract
tree leaf and proves its binding role equals the checked typed use. The
Instantiation module builds successfully; direct elaboration of
`tests/ProofSharing/Abstraction.lean` exits 0; the theorem audit is
`[propext, Quot.sound]`. The source token/site witness and realization
agreement remain explicit assumptions, so this does not yet derive a complete
footprint from production reader/copier output. Termux transfer remains
paused by request.

## Recovering source paths from binding-walk provenance (2026-12-08)

`CBindingWalk.nodeAtPath` now follows child indices in the annotated input
tree. `containsAtomSelection_has_path` turns the walker's structural
`ContainsAtomSelection` witness into an explicit path to the source atom,
retaining raw token 501 separately from selected identity 103 in the
regression. `siteOriginatesFromNode_has_path` lifts the result to any
`SiteOriginatesFromNode` proof, so successful provenance can expose an actual
atom path instead of only existential structural containment. The
CBindingWalk and downstream Instantiation module builds, direct
`ExpansionLowering.lean` and Abstraction elaborations passed; the annotated
and erased-path theorem audits are `[propext]`. `eraseChildren_eq_map` makes
the nested-list recursor's mapping behavior explicit, and
`cBindingWalk_nodeAtPath_erases` proves path selection commutes with erasure.
`cBindingWalk_siteOriginates_erased_path` now extracts a concrete C-tree atom
leaf from any source-provenance witness. Alignment of this source path with
typed-reader occurrence paths, and deriving the source/token witness
automatically from the production copier and reader, remain open. No Termux
transfer was made.

A concrete regression that asked Lean to normalize the full mutual
`readTypedOutput` match-option parser at once was also attempted. The Lean
process exited with status 137 before producing diagnostics, so that
whole-reader example is not part of the current test file and is not counted
as passing. The next reader integration step should expose and compose the
scrutinee/case read results through smaller equations instead of normalizing
the entire parser in one proof.

The two-case `Cons` regression now also instantiates this general theorem on
the second case from the actual whole-scan result. It recovers that case's
`y`/`ys` source binders, copied `#%nlisp7`/`#%nlisp8` binders, and `ys` body
token `#%nlisp8`/26 from the generalized path; these are the same concrete
binders and token used by the checked typed-descriptor result (descriptor
index 3, offset 3, `List Integer`, scope `[1]`). Direct RuleTransport
elaboration and focused CTest passed 3/3 (`lean_build`, RuleTransport,
ReferenceTree; 34.55 seconds). The descriptor composition is still a
regression-level composition rather than one theorem returning both results.

### Copier-derived case-name alignment for typed metadata

Added `patternNames_eq_matchPatternBinderNames` and
`extractTypedMatchCaseBinderNames_case_row` in `Instantiation.lean`. They
prove that the checked case-name decoder and syntax `patternNames` agree on
the selected profile row. Added
`copyCasesWithMacros_profile_extract_case_names_match` in the downstream
`T1Composition.lean` module, which composes that fact with whole-case copier
extraction and returns atom lists whose ordered names match the case metadata.
The two-case regression uses this theorem to supply `caseNamesMatch` to the
typed-descriptor theorem; its second-case `ys` lookup also copies to token 26.
Axiom audits: row alignment `[propext, Quot.sound]`; copier/type-name
composition `[propext, Classical.choice, Quot.sound]`. The T1Composition
module build, direct RuleTransport elaboration, and focused CTest passed 3/3
(`lean_build`, RuleTransport, ReferenceTree; 50.00 seconds). One arbitrary-
case theorem returning both the selected body token and typed descriptor
remains open, as does complete derivation transport. Termux transfer remains
paused.

### Joint profiled token and typed-descriptor theorem

Added `copyCasesWithMacros_profile_selected_body_token_typed_descriptor` to
`T1Composition.lean`. From one checked match schedule, successful full
`copyCasesWithMacros` run, typed metadata/interface materialization, and a
nonempty selected case, it recovers the source/copy atom lists through both
the token and case-name paths and proves those lists identical from their
shared input/output case rows. For every successful shadowing-aware lookup
whose descriptor is present in the materialized interface, one result gives
the descriptor's offset/name/type/scope and proves the actual atom body copy
uses the corresponding generated token. This replaces the previous
regression-only conjunction with a reusable theorem over arbitrary profiled
case indices. The two-case `Cons` regression invokes this theorem and extracts
the second-case `ys` descriptor (`List Integer`, scope `[1]`, offset 3) and
body token 26. Axiom audit: `[propext, Quot.sound, Classical.choice]`.
T1Composition built, direct RuleTransport elaboration passed, and focused
CTest passed 3/3 (`lean_build`, RuleTransport, ReferenceTree; 37.52 seconds).
Complete derivation-trace transport, broader case grammar, and the remaining
proof-sharing obligations are still open. Termux transfer remains paused.

## T1 checked-step match regression (2026-12-08)

Added a concrete accepted `ExpansionCertificate.checkStep` regression that
invokes `checkStep_success_match_selected_token_typed_descriptor`. It connects
the production boolean checker for a two-case `Some`/default match to the
profiled case scan, typed metadata/interface materialization, the
shadowing-aware selected pattern binder, and the generated token in the copied
case body. The fixture confirms descriptor `x : Integer` at scope `[0]`,
offset 0, and copied token `#%nlisp41` (token 125). The checker theorem audit
is `[propext, Quot.sound, Classical.choice]`. Direct Lean 4.8.0 elaboration
passed; focused CTest passed 3/3 (`lean_build`, RuleTransport, ReferenceTree;
38.60 seconds). This is an end-to-end one-step regression for the supported
match grammar. General `ExpansionCertificate.Expands` derivation transport,
other syntax/binder forms, necessity/minimality, compressed-certificate cost
guarantees, C/Python integration, and full benchmark coverage remain open.
Termux transfer remains paused.

## Actual reader result selects its name-table entry (2026-12-08)

`Instantiation.lean` now proves `readTyped_atom_variable_result_selects_entry`:
when the actual atom-reader result is a typed variable and the corresponding
`findName` lookup is supplied, the returned variable's index selects that
same `NameEntry` in the reader environment. This connects the reader-produced
de Bruijn index to the concrete name-table entry, rather than a separately
chosen variable witness. The regression uses duplicate source names with
different identities and confirms that the reader selects identity 103 at
index 0. Its axiom audit is `[propext, Quot.sound, Classical.choice]`.
Focused CTest passed 2/2 (`lean_build` 47.32s, Abstraction 14.96s; 62.28s
total). This closes the atom-reader index step only: relating the selected
entry identity to the copied atom token and extending the structural bridge
to all reader forms remain open. Termux transfer remains paused.

## Actual reader result carries entry and selected identity (2026-12-08)

`readTyped_atom_variable_result_selects_entry_and_identity` combines the
reader-result index theorem with the existing identity theorem. For the
variable actually returned by `readTyped`, its scoped binding ID equals the
selected `NameEntry.identity`, and its index selects that entry. The
The initially added token corollary was withdrawn after inspecting the
annotated source model: `CBindingWalk.Node` stores a per-occurrence
`atom.token` separately from the resolved `selected` binding identity, and
existing inputs deliberately distinguish them. The stronger applicable result
is `readTyped_atom_result_matches_accepted_site`: if a site is accepted and
its name matches the atom spelling, the actual typed reader result has scope
identity equal to `site.selected`. Its audit is
`[propext, Quot.sound, Classical.choice]`. A regression uses atom token 501
with selected identity 103, preserving that distinction. Module build and
direct Abstraction/ExpansionLowering elaboration passed. The new source is not
yet confirmed by CTest: the last registered-test log is from the earlier
revision, and the latest CTest session did not return a result. Termux transfer
remains paused.

## Atom walk output retains its source and environment fields (2026-12-08)

`CBindingWalk.walk_atom_nonliteral_site_shape` proves the direct nonliteral
atom case: any successful atom walk emits a singleton site with the atom's
spelling, its separate annotated `selected` identity, the environment chosen
by `atom.origin`, and the original caller environment. The regression uses a
raw atom token different from `selected`, and its theorem audit is
`[propext, Quot.sound]`. `lake build NLisp.CBindingWalk`, direct
`ExpansionLowering.lean`, and direct `Abstraction.lean` elaboration passed.
CTest did not produce a current-revision result, so these are direct Lean
checks only. This closes leaf provenance; recursive list/binder/match walk
composition and alignment of its sites with typed-expression occurrence
paths remain open. Termux transfer remains paused.

The leaf result is now composed with typed reading in
`readTyped_identity_of_walked_atom_site`. A successful walk must emit the
specific site, the checker must accept it, and the same atom must successfully
read as a typed variable in that site's environment. The theorem proves the
returned variable's binding ID equals the walk's `selected` identity. Its
axiom audit is `[propext, Quot.sound, Classical.choice]`; the concrete
Abstraction regression passes with raw token 501 and selected identity 103.
Instantiation module build and direct Abstraction elaboration passed. The
structural site-to-occurrence mapping beyond an atom leaf remains open, and
CTest is still unverified for this current revision.

The child provenance premise has since been discharged for atom lists and
their ordinary application-shaped root. `walk_atom_sites_originate_from_node`
handles both outcomes (literal atoms produce no sites; nonliterals retain
their spelling/selected identity), `walkMany_atomList_sites_originate` proves
the list case, and `walk_ordinaryAtomList_sites_originate` lifts the result to
the enclosing Node. A concrete atom-list regression and theorem audits were
added; the provenance theorems audit as `[propext, Quot.sound, Classical.choice]`.
Direct ExpansionLowering elaboration and the Instantiation build/Abstraction
elaboration passed. Binder, match, and other special-form branches still need
provenance composition. CTest remains unverified on this revision.

## List-walk composition preserves site provenance (2026-12-08)

`ContainsAtomSelection`, `SiteOriginatesFromNode`, and
`SiteOriginatesFromNodes` encode that a site name and selected identity come
from one annotated atom somewhere in a syntax node/list. The new
`walkMany_sites_originate_from_nodes` theorem proves recursive list
composition: if each successful child walk whose node occurs in the input
list preserves that relation, every concatenated site originates in an input
node. A singleton nonliteral atom-list regression supplies the leaf theorem
and confirms the raw-token versus selected-identity distinction. A general
theorem deriving child provenance for all `walk` constructors, including
binder and match recursion, remains open. The axiom audit is `[propext,
Quot.sound, Classical.choice]`. `lake build NLisp.CBindingWalk`, `lake build
NLisp.ProofSharing.Instantiation`, direct `ExpansionLowering.lean`, and direct
`Abstraction.lean` elaboration passed. The corresponding CTest has not been
confirmed on this revision. Termux transfer remains paused.

## Checked call-site identity agrees with its selected name entry (2026-12-08)

`CBindingWalk.accepts_atom_selected_entry` derives from an accepted site that
name lookup returns an entry whose identity equals `site.selected` and which
is present in the caller environment; only atom spelling equality is needed.
Its audit is `[propext]`. This is the entry identity consumed by
`readTyped_atom_result_matches_accepted_site`; it does not claim equality with
the atom's independent token. `lake build NLisp.CBindingWalk` and direct
`ExpansionLowering.lean` elaboration passed. The latest direct elaborations
pass, while the CTest session has no completed current-revision record. The
remaining bridge is preserving the accepted site-to-occurrence correspondence
through structural traversal and copier/reader composition. Termux transfer
remains paused.

## Derivation-template realization agreement (2026-12-08)

Added `DerivationRealizationAgreement` in `DerivationTemplate.lean`. It records
for every certificate constructor that both binding codes realize the same
payload trees (and the same context lists), recursively through `congList` and
`trans`; rule environments must also realize identically. From this explicit
condition, `instantiateDerivation_agrees` proves equality of the concrete
certificates, and `checkTemplate_agrees` proves that direct checker results
are equal. `checkTemplate_transport` then turns acceptance under the first
code into acceptance and an `Expands` witness under the second. This is a
sufficiency theorem for agreement on all observed syntax; it does not yet
derive the agreement from `BindingInterface` or typed hygienic binding
correspondence, nor prove that the condition is necessary/minimal. The target
Lean module and direct `DerivationTemplate.lean` elaboration passed. The full
`lake build NLisp` completed successfully (80/81 build targets; one cached
target was reused), and focused CTest passed 2/2 (`lean_build` and
`lean_proof_sharing_derivation_template`; 1.22 seconds). The complete
registered ProofSharing Lean CTest set also passed 20/20 (83.27 seconds,
including negative tests). Axiom audits:
instantiation agreement `[propext]`; checker agreement and semantic transport
`[propext, Quot.sound]`. Termux transfer remains paused.

## C/Python shared-certificate integration check (2026-12-08)

Rebuilt the C executable (`cmake --build build --target nlisp -j2`), then
verified two targeted end-to-end cases in `tests/lean_bridge.py`: hygienic
lambda/let/match binding correspondence passed, and the shared-DAG CLI emitted
a certificate that passed independent replay with an intentionally nonexistent
NLisp executable. These checks completed in 35.55s and 56.21s respectively.
The benchmark metric unit test passed. CTest also passed 3/3 for
`macro_reference_bridge`, `macro_reference_bridge_diagnostics`, and
`source_reader` (95.25s). A broad 36-case `lean_bridge.py` invocation was
interrupted before completion, so it is not counted as a passing suite.

The existing provenance CSV `tree-vs-shared-dag-macros-linux-provenance-2026-12-08.csv`
was checked against the current C binary and benchmark-harness SHA-256 values;
both match. Its single macros run reports tree/shared-DAG certificate sizes of
233,670/227,919 bytes (2.46% smaller), generation times 79.53/67.50s, and
independent-verification times 77.86/68.04s. The one-run timing deltas are
observations, not statistically reliable performance conclusions. The harness
still records checker steps and interface bits as unmeasured, so those
experimental comparisons and any formal asymptotic bounds remain open.

## Checker-record counts in certificate benchmarks (2026-12-08)

The benchmark harness now emits `checker_steps` as an exact structural visit
count for accepted certificates: `Certificate` node definitions for tree-v1
and `SharedDAGCertificate` entries for shared-dag-v1. `no_certificate_run` is
marked not applicable. The metric deliberately does not count per-row list
scans, matcher work, endpoint comparisons, or copier internals; those costs are
modeled separately in `SharedDAGCost.lean`. Tests cover both encodings. The
Python metric suite passed 4/4 and `benchmark_certificate_metrics` CTest passed
1/1.

A fresh one-repeat run is preserved at
`benchmarks/tree-vs-shared-dag-macros-metrics-2026-12-08/benchmark-results.csv`
with both generated Lean certificates beside it. All 8 measured rows passed.
For the `macros` example, tree-v1 used 233,822 bytes and 27 checker-record
visits; shared-dag-v1 used 228,067 bytes and 39 visits. Generation was
76.51s/66.61s, verification with re-execution 76.22s/66.14s, and independent
verification 76.49s/66.34s (tree/DAG). The ~2.46% size reduction and lower
single-run wall times are descriptive only; they do not imply a lower
worst-case checker cost. The measured C binary, verifier, harness, and example
source hashes are recorded in the CSV. This one example and one repetition do
not complete the benchmark study.

## Composition-boundary binding identity necessity (2026-12-08)

Added `CompositionBoundaryRequest` and
`trans_boundary_binding_identity_necessary` in `InterfaceNecessity.lean`.
The positive request composes two individually accepted reflexive certificates
whose endpoint atom is `x` with token 71. The negative request changes only
the second child's source token to 72. Both local children still pass `check`,
and the observation retaining boundary trees modulo numeric tokens plus both
local check results is equal; the full production `Certificate.trans` checker
accepts the positive request and rejects the negative one. The theorem audit
is `[propext, Quot.sound]`. `lake build NLisp.ProofSharing.InterfaceNecessity`,
direct Necessity elaboration, and focused CTest passed (1/1, 1.65 seconds).
This establishes one restricted necessity witness for exact composition
boundary identity. Full interface sufficiency, reconstruction from typed
metadata, and inclusion-minimality remain open.

## T1 typed match result with semantic step (2026-12-08)

Extended `checkStep_success_match_selected_token_typed_descriptor` in
`NLisp/ProofSharing/T1Composition.lean` to return the actual one-step
`CExpansion.Expands` derivation from the accepted production checker result,
alongside the existing selected generated token and typed descriptor facts.
The concrete two-case `Some`/default regression now includes that `Expands`
fact for its exact input and output. The focused T1 module build and direct
`ReferenceTree.lean` elaboration passed. The theorem's audit remains
`[propext, Quot.sound, Classical.choice]`. This is one accepted concrete
match step; transporting the derivation across distinct binding realizations
and composing arbitrary derivation traces remain open. Termux transfer remains
paused.

## One checked abstract template across two token realizations (2026-12-08)

Added `ParameterizedExpansionChain.exists_shared_checked_template` in
`AbstractCopierTransport.lean`. For a finite chain of invocations of one
parameterized, binder-free macro, it constructs one existentially specified
`DerivationTemplate` whose abstract rule/input/output syntax is shared. The
production template checker accepts that same template under both supplied
`BindingCode` realizations, and both realized source/target pairs agree with
the chain endpoints. The existing `checkTemplate_sound` theorem then recovers
an `Expands` derivation in each concrete rule environment.

The regression uses two chained invocations with a captured argument. Direct
Lean elaboration and focused CTest passed; CTest ran `lean_build` and
`lean_proof_sharing_abstract_copier_transport` (2/2, 7.83s). The endpoint
existence lemma has no axioms; checker/template transport reports
`[propext, Quot.sound, Classical.choice]`. This is genuine shared-template
sufficiency for the restricted parameterized copier chain. Generated lexical
binders, general macro dispatch, typed interface derivation, and arbitrary
heterogeneous derivation templates remain outside this theorem. Termux
transfer remains paused.

## Shared template with paired rule environments (2026-12-08)

Generalized the result to
`PairedParameterizedExpansionChain.exists_shared_checked_template`. The two
concrete rule environments may differ, provided each equals the realization
of the same abstract rule list. At every edge the paired evidence supplies
rule selection, full-environment dispatch safety, and sufficient fuel for
both sides. A `FuelAlignedPairedParameterizedExpansionChain` records equal
per-edge fuel, required because one shared `macroStep` stores one fuel value.
Under these conditions, one abstract template is accepted by both production
checkers with the corresponding endpoints.

A two-edge captured-argument regression constructs synchronized paired
evidence against both realized rule lists. Direct elaboration and focused
CTest passed 2/2 (`lean_build` plus abstract copier transport, 8.83s). The
theorem axiom audit is `[propext, Quot.sound, Classical.choice]`. Deriving the
paired evidence from typed binding interfaces, generated lexical binders, and
general derivation templates remain open. Termux transfer remains paused.

Added `PairedParameterizedExpansionChain.exists_shared_checked_template_sound`
to carry this result through `checkTemplate_sound`: it returns both accepted
checker results and `Expands` proofs under the two concrete rule lists. The
rule-list equalities and endpoint equations are used explicitly to transport
the semantic endpoints. The direct regression now invokes this stronger
theorem, and its existential result now explicitly contains both concrete
`Expands` derivations. Direct elaboration and focused CTest passed again (2/2,
8.55s). Its axiom audit is `[propext, Quot.sound, Classical.choice]`.

## Typed interface coverage for template binding footprints (2026-12-08)

`TemplateFootprint.lean` now defines `CheckedTypedTemplateFootprint`. It
combines successful complete-footprint extraction, an explicit mapping from
every footprint role to a `TypedScopedBindingUse`, and acceptance by the
existing typed-interface checker. The theorem
`BindingOccursTemplate.covered_by_checked_typed_occurrence` proves that any
binding role occurring anywhere in the template has a corresponding admitted
typed occurrence; the checker also supplies valid role realization at the
actual scoped variable identity and exact type agreement.

A concrete generated-offset-0 regression uses a matching `GeneratedBinding`
descriptor and `BindingInstantiation` token, then recovers the checked typed
occurrence for the template's generated reference. Direct Lean elaboration and
focused CTest passed 2/2 (`lean_build`, template footprint; 1.19s). The theorem
audit is `[propext, Quot.sound]`. The coverage mapping is still explicit input:
extracting all typed occurrences and proving that coverage from the typed
expansion derivation remain open. This conditional bridge alone does not
derive paired rule-environment compatibility. Termux transfer remains paused.

## Complete checked occurrence resolution for certified typed C-step outputs (2026-12-08)

`Instantiation.lean` now has `resolveCTypedStepOutputOccurrences_covers_checked`.
Given a successful total occurrence resolver and a successful typed-interface
check of its returned scoped uses, it proves that every variable occurrence
collected from an actual `CTypedStep` output has an aligned resolved use, that
the abstract binding role realizes to that scoped variable's concrete
identity, and that the scoped type matches the use's declared type. The
theorem depends on `[propext, Quot.sound]`; the direct Abstraction test's
`#print axioms` output confirms this. Module build and direct test passed;
focused CTest passed 2/2 (`lean_build` 134.85s, Abstraction 15.04s; 149.92s
total), and `git diff --check` passed for the changed files.
This closes completeness for typed-AST output occurrence resolution; it does
not establish that these paths cover the abstract binding footprint of a
`DerivationTemplate`, so `CheckedTypedTemplateFootprint.covers` remains an
explicit premise. Termux transfer remains paused.

The follow-up now packages this composition as
`ResolvedCTypedTemplateFootprint` and
`checkedTypedTemplateFootprintOfResolvedCTypedStep`. The package retains the
successful resolver result and proves every row in it originates from the
certified typed output's complete occurrence traversal. Its coverage premise
still maps each template role to one such row, and its interface acceptance
is checked on the derived `resolved.map Prod.snd`. Module build, direct
TemplateFootprint elaboration, and focused CTest passed 2/2 (`lean_build`
1.12s, TemplateFootprint 0.85s; 1.98s total); the constructor audit is
`[propext, Quot.sound]`. This strengthens provenance and avoids accepting a
separately supplied use list, but does not yet derive role coverage from the
typed derivation/template copier correspondence.

## Typed occurrence paths agree with erased terms (2026-12-08)

`Instantiation.lean` now defines `termAtPath` over the typed calculus' erased
`Term` and proves `collectTypedVariableOccurrences_erasure_selects_variable`.
For every occurrence in the complete recursive typed-AST traversal, the
occurrence path has a suffix relative to the requested base path, and
following that suffix in `Expr.erase` selects `.var occurrence.value.index`.
A nested `matchOption` regression confirms that the binder reference at path
`[2]` erases to `.var 0`. The theorem audit is `[propext]`; the module build,
direct Abstraction elaboration, and focused CTest passed (2/2: `lean_build`
131.82s, Abstraction 14.79s; 146.66s total). This closes typed-AST-to-erased-
term path fidelity across all expression constructors. It does not provide
C-tree-to-term path fidelity: `CTypedStep.output_corresponds` accepts an
arbitrary relation, and deriving a structural relation for C's source reader
and macro copier remains necessary before template-role coverage can be
automatic. Termux transfer remains paused.

## Typed binary-operand paths lifted to abstract template trees (2026-12-08)

`AbstractSyntax.lean` now defines `abstractTreeAtPath` and proves
`treeAtPath_abstractTree` plus
`abstractTreeAtPath_append_eq_of_selected`: selecting a concrete subtree and
then a relative suffix is preserved when the C tree is abstracted. In
`Instantiation.lean`,
`collectTypedBinaryApplication_occurrence_paths_align_abstract` lifts the
existing variable-occurrence path result for a typed binary application into
the corresponding abstract trees for its left and right source operands.
Thus, for this supported binary-reader shape and its explicit subtree
selection evidence, the typed occurrence path identifies the same abstract
subtree path where its binding role is stored. All three theorem audits report
`[propext]`. `AbstractSyntax` and `Instantiation` module builds passed;
focused Abstraction CTest passed 2/2 (`lean_build` 162.17s, Abstraction
14.77s; 176.98s total). A first CTest attempt exposed the helper name clash
with `DerivationTemplate.abstractTreeList`; renaming the helper resolved it,
and the subsequent complete root build passed. This result is limited to
typed binary-application operands. It does not derive C-tree/typed-expression
path evidence for the full `readTyped` grammar or connect name-resolution
metadata to `BindingCode.classify` at those paths. Termux transfer remains
paused.

## Checker-validated role equals the abstract C-atom role (2026-12-08)

`AbstractSyntax.lean` now proves `abstractAtom_binding_eq_of_realizes`
without additional axioms: when `BindingCode.realize role` is an atom's token,
classification returns that same abstract role. `Instantiation.lean` adds
`checkedTypedUse_matchesAbstractAtom`, which combines successful scoped typed
interface checking with explicit agreement between the `BindingCode` and
`BindingInstantiation` realizations and equality between the resolved scoped
identity and atom token. It returns interface admission, role equality, and
type agreement. The combined theorem
`checkedBinaryOperandOccurrence_hasAbstractRole` composes that fact with the
typed binary-application path theorem: under explicit evidence that the
operand path selects a C atom, its token is the checked scoped variable's
identity, and the realizations agree for that role, it proves the exact
abstract template path contains that atom and carries the checked role.
Both checker-based theorem audits report `[propext, Quot.sound]`. The
Instantiation build, direct Abstraction elaboration, and focused CTest passed
(2/2: `lean_build` 137.79s, Abstraction 14.99s; 152.82s total). The premises
are the still-open source-reader/name-resolution bridge and the per-role
realization agreement; this is a conditional sufficient step, not yet an
automatic footprint extractor. Termux transfer remains paused.
## Lambda and sequence-walk provenance (2026-12-08)

`CBindingWalk.lean` now has `walk_lambda_sites_originate_from_body`, lifting
the body walk's name-plus-selected-identity provenance through a lambda node,
and `walk_if_sites_originate_from_branches`, composing the same property over
the `walkMany` children used by `if`/`begin`. `ExpansionLowering.lean` includes
concrete lambda and `if` regressions with atom token 501 and selected identity
103, and audits both theorem axiom sets as `[propext, Quot.sound]`. The
`NLisp.CBindingWalk` module build and direct `ExpansionLowering.lean`
elaboration passed. This remains a conditional source-provenance result:
branch/body child provenance is supplied to the constructor theorem, and
coverage across every special form (including let/match) and a bridge from
reader output to checked template roles remain open. No CTest or Termux
verification was run for this increment; transfer remains paused by request.
## Let-walk provenance composition (2026-12-08)

`walk_let_sites_originate_from_bindings_and_body` now decomposes the accepted
`let` walk into binding-walk and body-walk results, respects the final
environment returned by binding processing, and lifts either component's
source witness to the complete `let` node. A direct regression covers a `let`
with no bindings and another with a nonempty binding whose value is an atom
(token 501, selected identity 103). The recursive helper
`walkBindings_sites_originate_from_source` follows successful binding walks,
composing value-expression witnesses with the remaining binding list. It
requires child provenance only for members of `bindingValueNodes bindings`;
the let-composition theorem now supplies this helper result automatically.
The audits are `[propext, Quot.sound, Classical.choice]` for the let theorem
and `[propext, Quot.sound, Classical.choice]` for the recursive helper. The
CBindingWalk and downstream Instantiation module builds and direct
ExpansionLowering/Abstraction elaborations passed; the reader/site theorem
audit in Abstraction reports `[propext, Quot.sound, Classical.choice]`.
Binding-value provenance still depends on a caller-provided child-walk
provenance theorem. At the time of this let-only increment, match-case
provenance also remained open; connecting source sites to checked typed-
template roles remains open. The focused CTest invocations printed `Start 6: lean_build` but yielded
no completion record; no CTest pass is claimed. Direct Lean module builds and
direct test elaborations are the available local evidence. Termux transfer
remains paused.
## Match-case walk provenance (2026-12-08)

`matchCaseBodyNodes` identifies the bodies traversed by `walkCases`.
`walkCases_sites_originate_from_source` recursively composes provenance from
each pattern-bound case body and the remaining case list;
`walk_match_sites_originate_from_scrutinee_and_cases` then composes that
result with the match scrutinee through the ordinary `walk` dispatcher. The
regression covers a `Some` case whose body emits an atom with raw token 501 and
selected identity 103. The helper and match theorem audits are
`[propext, Quot.sound, Classical.choice]`. `NLisp.CBindingWalk` built and
`ExpansionLowering.lean` elaborated directly; downstream Instantiation built
and `Abstraction.lean` elaborated directly as well. The body-walk provenance
premise is still explicit. CTest has no completion record and Termux
verification remains pending; transfer remains paused.
## Unary reader occurrence-path alignment (2026-12-08)

Added `collectTypedUnaryApplication_occurrence_paths_align_source` and its
abstract-tree lift. Typed variable occurrences below a unary application now
retain their relative suffix at the C source argument path `[1]`, given the
selected argument subtree and a variable-free function position. Added
`readTyped_not_of_variable_operand` and
`readTyped_toFloat_of_variable_operand`, with end-to-end Abstraction
regressions for actual name-table variable reads, occurrence lists, and source
paths. Added `checkedUnaryOperandOccurrence_hasAbstractRole` to combine the
abstract path with typed-interface admission and per-use realization
agreement. The generic path theorem audit is `[propext]`; reader theorem
audits are `[propext, Quot.sound, Classical.choice]`; the checked-role
theorem audit is `[propext, Quot.sound]`. The Instantiation build and direct
Abstraction elaboration passed. Scope is the two supported unary reader
forms; binder-sensitive wrappers and deriving source token/site metadata
from the typed occurrence remain open. CTest and Termux checks were not run;
transfer remains paused.

## Typed option-match output assembly refactor (2026-12-09)

`MacroContractPreservation.lean` now factors the final typed AST assembly for a
`None`/`Some` match into `assembleTypedOptionMatch`. The mutual reader still
recursively reads the scrutinee and each branch in its proper environment;
the helper enforces equal branch result types before constructing
`.matchOption`. `Instantiation.lean` proves the helper's component equation
with `assembleTypedOptionMatch_components`. Lean 4.8.0 direct module builds
for both changed modules passed, followed by direct elaboration of
`tests/ProofSharing/Abstraction.lean` (exit 0), including positive and negative
examples that check successful assembly for equal branch types and rejection
for mismatched result types. The exact `#print axioms assembleTypedOptionMatch_components` audit reports
`[propext]`. The surrounding test file's audit also lists older declarations
that depend on `Classical.choice` and `Quot.sound`; those are not dependencies
of this helper. Only existing
unused-variable/linter warnings were reported. `git diff --check` passed for
the two edited Lean files. A repository-wide diff check still reports
pre-existing trailing-whitespace changes in other modified files.

The local Lean 4.8.0 binary was used because the Termux SSH identity
`/tmp/nlisp_termax_id` and host-key file `/tmp/nlisp_termax_hostkeys` are
absent. SSH was retried with strict host-key checking and failed: the identity
was unavailable and no ED25519 host key was known. Termux verification and
remote memory measurement therefore remain outstanding; the user has
reauthorized resuming Termux, but fresh credentials/host-key material are
needed to proceed securely. This check does not prove an equation for the
whole recursive `readTypedOutput` function; it isolates and verifies only the
post-read branch-type comparison and AST assembly.

## Termux verification resumed (2026-12-10)

The Termux SSH endpoint at `192.168.40.62:8022` answered. Its ED25519 host
fingerprint (`SHA256:IaRSgfRw+aS1vqP1VBYzH8rRDgluGjIHaXLfAzXcbxM`) was checked
against the value reported from Termux before login. A new local key was
created at `~/.ssh/nlisp_termax_id`; its public key was installed in
Termux `~/.ssh/authorized_keys` with directory/file modes `700`/`600`. The
first installation used the user-supplied temporary password; a subsequent
`BatchMode=yes` connection succeeded using the public key only. `sshd -T`
reports port 8022, public-key authentication enabled, and password
authentication enabled; no sshd configuration was changed in this task.

A source-only archive (1.7 MiB compressed, SHA-256
`67290b19f315af32b563b0156dd169554bf8c795b04c20cba3520a3f6971f578`) was
staged at `~/NLisp-verify-current-20261210`. It excludes `.git`, local
Lean/toolchain distributions, build outputs, and local agent/cloud config.
The existing remote checkouts were left untouched; their `.lake/build/lib`
was copied as an incremental cache. SHA-256 values for
`NLisp/MacroContractPreservation.lean`,
`NLisp/ProofSharing/Instantiation.lean`,
`tests/ProofSharing/Abstraction.lean`, and this report match between the
local canonical tree and the staged remote source.

In Debian PRoot, `lake build NLisp.ProofSharing.Instantiation` succeeded
(14/14 targets), including recompilation of the changed
`MacroContractPreservation` module. Direct
`lake env lean tests/ProofSharing/Abstraction.lean` elaboration exited 0. A
separate `#print axioms` for `assembleTypedOptionMatch_components` reports
`[propext]`; the test file's other printed audits include existing
`[Classical.choice]` and `[Quot.sound]` dependencies. The new option-match helper
and its positive/mismatched-type examples compiled. The checks used Lean
4.8.0/Lake 5.0.0 on aarch64. Termux reported 5.4 GiB RAM and 6 GiB swap; at
one live compile observation Lean used about 716 MiB RSS, available RAM was
about 577 MiB, and swap had 4.1 GiB free. After verification, available RAM
was about 1.4 GiB, swap free about 3.8 GiB, and home storage had about 48 GiB
free. The Termux user environment initially showed about 1.1 GiB RAM
available and 4.5 GiB swap free. This confirms that the remote can compile
the current target under its present load, with swap use increasing during
the build.

No full CTest suite, C/Python integration run, or benchmark run was performed
on Termux. The attempted end-to-end `readTypedOutput` equation remains
unproved; an earlier direct recursive reduction was killed with status 137.
The verified helper isolates only the branch-type comparison and typed AST
assembly after the three recursive reads.

## Transport under an extracted template-binding footprint (2026-12-10)

`TemplateFootprint.lean` now proves that equality of two `BindingCode.realize`
functions on every abstract binding occurring in a derivation template implies
`DerivationRealizationAgreement` for every tree/list payload in that template.
The new `derivationRealizationAgreement_of_extractedFootprint` obtains those
occurrences from a successful `bindingsInTemplateFuel` extraction, then
`checkTemplate_transport_of_extractedFootprint` composes the result with the
existing direct-checker transport theorem. It returns both target checker
acceptance and an `Expands` witness for the second realization. The proof
requires equality of the realized rule environments as a separate premise;
the template footprint does not prove rule-selection compatibility. This is
a finite-footprint sufficient condition for exact concrete payload agreement,
not the full interface transport theorem across different generated/external
identities.

A generic regression was added to `tests/ProofSharing/TemplateFootprint.lean`.
The changed module and test file passed both direct Lean 4.8.0 elaboration
and the main-copy Lake build (`lake build NLisp.ProofSharing.TemplateFootprint`,
16/16 targets); `lake env lean tests/ProofSharing/TemplateFootprint.lean`
exited 0. The new `derivationRealizationAgreement_of_extractedFootprint` and
`checkTemplate_transport_of_extractedFootprint` audits report
`[propext, Quot.sound]`, inherited from the existing footprint soundness and
checker infrastructure. The files were transferred to the staged Termux tree;
`lake build NLisp.ProofSharing.TemplateFootprint` reported 16/16 targets and
the direct test command exited 0. A subsequent stdin axiom query on Termux
returned `unknown constant` for both new theorem names, so the remote module
state/audit is not yet verified for this increment. SSH follow-up is deferred
by the user; local verification remains authoritative for these declarations.

## Local worktree placement (2026-12-10)

A full 1.5 GiB copy of the SD-card NLisp tree was placed at
`/home/nagatoyuki/NLisp`; `~/NLisp` now resolves to this local directory, so
normal source and build operations use the main filesystem. The previous
`~/NLisp` SD link was preserved as `~/NLisp-sd-link`, pointing to
`/mnt/sd-archive/nagatoyuki/NLisp`. A recursive content comparison excluding
`.git` completed with no differences at copy time. The copied Git index was
refreshed by Git in the new location, but `git status --short` shows the
existing source changes and untracked proof-sharing files. Subsequent
TemplateFootprint implementation work was done in the main copy; the SD tree
is retained as an earlier snapshot and is now behind that copy. Main-filesystem
free space after the copy was about 733 MiB after the local Lake build.

## Rule-environment footprint extension (2026-12-10)

`TemplateFootprint.lean` now also extracts abstract bindings from rule
environments via `bindingsInRuleEnvironmentFuel`. Soundness and completeness
show that a successful rule extraction returns exactly the identities
occurring in the rule trees. Agreement on the extracted rule and template
footprints is sufficient to transport `checkTemplate` acceptance and produce
an `Expands` witness. The module build completed
16/16 targets and direct Lean test elaboration exited 0. Axiom audits for the
new extraction and combined transport declarations report
`[propext, Quot.sound]`. Focused CTest passed 2/2: the full Lean build fixture
completed in 497.53 seconds and the target test in 1.20 seconds. The converse
necessity result and exactness of the fuel-bounded extractor were proved in
later increments below. SSH/Termux verification is deferred at the user's
request, so current work is validated locally.

## Exactness of fuel-bounded template-footprint extraction (2026-12-10)

Added completeness lemmas for the abstract-tree and abstract-tree-list
extractors, then extended completeness to `bindingsInTemplateFuel`. For any
successful extraction, `bindingsInTemplateFuel_mem_iff_occurs` proves that a
binding is in the returned list exactly when it occurs syntactically in the
derivation template. `derivationRealizationAgreement_iff_extractedFootprint`
restates the necessary-and-sufficient realization condition directly over
the executable extractor's result. Fuel exhaustion remains represented by
`none`, so the equivalence only applies after a successful extraction.

The module build succeeded (16/16 targets), the direct test elaboration
exited 0, and focused CTest passed 2/2 (`lean_build` 0.87s; target test
1.14s). The tree/list and template completeness plus exact-membership audits
report `[propext, Quot.sound]`; the extracted-footprint realization iff also
reports `[propext, Quot.sound]`. CRLF-aware `git diff --check` passed for the
changed module, regression, and research records. This makes the finite
syntactic footprint exact; it still does not derive typed-use coverage from
the production reader/copier or prove global minimality of the type interface.

The separate rule-environment extractor now has the same soundness and
completeness result: `bindingsInRuleEnvironmentFuel_mem_iff_occurs` equates
successful extracted-list membership with `BindingOccursRuleEnvironment`.
Its completeness and iff audits report `[propext, Quot.sound]`. The updated
module build and direct test elaboration passed; the focused CTest selection
passed 2/2 (`lean_build` 1.05s; target test 1.62s; 2.69s total). The rule
environment converse is now proved as well: exact equality of realized rule
lists forces realization agreement at every occurring identity.
`instantiateRuleEnvironment_eq_iff_extractedFootprintAgreement` combines this
with exact extraction to characterize equality iff agreement on the returned
footprint. The converse theorem audit is `[propext]`; the iff theorem audit is
`[propext, Quot.sound]`. The updated module build, direct test elaboration,
and focused CTest passed 2/2 (`lean_build` 1.03s; target test 1.42s; 2.47s
total).

## Necessary footprint identities for exact derivation reuse (2026-12-10)

Completed the converse result in `TemplateFootprint.lean`. The mutual
`BindingOccursTree.rec` principle proves that equality of realized tree
payloads forces equality of `BindingCode.realize` at every occurring abstract
binding; the template induction lifts this to
`BindingOccursTemplate.realization_eq_of_derivationAgreement`. Together with
the existing sufficiency theorem,
`derivationRealizationAgreement_iff_footprintAgreement` characterizes exact
derivation-realization agreement iff the two codes agree on every identity
occurring in the template. A generic negative regression proves that if a
relevant identity realizes differently, exact derivation agreement is
impossible. The tree/list converse and template necessity theorem audits
report `[propext]`; the iff theorem reports `[propext, Quot.sound]` because it
uses the existing derivation-agreement sufficiency infrastructure.

The module build succeeded (16/16 targets), direct Lean test elaboration
exited 0, and focused CTest passed 2/2 (`lean_build` 1.02s; target test
1.08s). This establishes necessity for the exact realization-agreement
criterion; it is not yet the full semantic minimality theorem for a typed
binding interface or evidence that the current interface representation is
globally minimal. Termux verification remains deferred.

## Abstract path selection implies template binding occurrence (2026-12-10)

Added `BindingOccursTree.of_abstractTreeAtPath_atom`: if an abstract syntax
path selects an atom, that atom's binding is a syntactic occurrence in the
enclosing tree. The proof carries list-index membership back through each
selected child, so nested paths are covered. A regression selects the
`.generated 0` atom at path `[1, 0]` in a nested abstract tree. This gives a
direct consumer for the path/leaf evidence returned by the existing checked
typed-operand and match-option role lemmas: once their selected abstract leaf
is identified inside a template payload, its role can be promoted to the
tree/template occurrence relation and then to extracted-footprint membership.

The new theorem audit is `[propext]`. `lake build
NLisp.ProofSharing.TemplateFootprint` completed 16/16 targets, direct test
elaboration exited 0, and focused CTest passed 2/2 (`lean_build` 1.31s,
target test 2.83s; 4.16s total). This closes the abstract-path-to-occurrence
step only. Deriving the required source token, reader/copy path correspondence,
and role coverage for every `CTypedStep` output occurrence remains open; the
`coversResolved` premise in `ResolvedCTypedTemplateFootprint` is still not
automatically discharged. SSH/Termux remains deferred.

The path result now lifts directly through `BindingOccursTemplate` for both
macro input and macro output payloads. A generic regression proves that when
`bindingsInTemplateFuel` succeeds for a `.macroStep`, every atom selected
inside its input payload belongs to the extracted binding footprint. The
wrappers and tree-path theorem audit as `[propext]`; direct test elaboration
passed, the module build completed 16/16 targets, and focused CTest passed 2/2
(2.32s total). This still starts from an abstract-tree path: automatic
correspondence from all checked reader/copier `CTypedStep` outputs to payload
paths, including source token/site evidence, remains open. The
`ResolvedCTypedTemplateFootprint.coversResolved` premise is still explicit.
SSH/Termux remains deferred.

## Full local verification and resource limit (2026-12-10)

`lake build NLisp` completed successfully (81/81 targets). The focused
proof-sharing CTest selection passed 20/20. A full `ctest --test-dir build
--output-on-failure` run completed in 1338.64s with 52/53 tests passing. All
proof-sharing tests passed, along with `lean_bridge`, `macro_termination`,
macro-reference checks, source-reader checks, and the existing Lean module
tests. The only failing test was `poly_bridge`: its polymorphism and
`math_macros` subcases received status 137 while Lean compiled generated
`NlispCertificate.Part14` (`sourceBodyLowered1`) and `Part10`
(`sourceBodyLowered0`), respectively. The other three `poly_bridge` cases
passed. This is a resource failure, not a reported proof error; the generated
per-body lowering equality is still checked as a single `rfl` theorem and is
the next place to reduce elaboration/kernel-check memory. Current host memory
was low during the run (259 MiB free, 292 MiB swap free). No Termux/SSH
verification was performed, by request. Existing benchmark CSVs are
pre-current-revision measurements and should not be presented as a fresh
performance result for this exact tree.

After that full run, the generated per-body proof was changed from a bare
`rfl` to rewriting with `NLisp.Named.lower_eq` before `rfl`, to avoid reducing
the recursor-based lowering implementation directly. A fresh factorial poly
certificate passed, but the formerly failing `polymorphism` case still hit
status 137 in `sourceBodyLowered1` at Part14. Thus the rewrite is not a fix for
the large-body peak; the next attempt must split the source/body correspondence
recursively or derive it from checked `ExpansionLowering.checkExpr` evidence.
The previous full CTest result is from before this generator edit.

Added `Named.decodeExpr_local_variable_lowering` as the local-variable leaf
case: if `decodeExpr` returns a named local variable and the same annotated C
atom passes `ExpansionLowering.checkExpr` as typed variable index `i`, mapping
the successful decoder result through `Named.lower locals` returns exactly
`PolyIR.erase (.var i)`. The proof reuses `checked_local_atom_lowering` and
audits as `[propext, Quot.sound, Classical.choice]`. The module build and
direct `tests/NameLowering.lean` elaboration passed. This makes the decoder,
source checker, and erasure correspondence explicit for one local leaf; it
does not yet compose through compound syntax or close the large generated
body proof. Focused CTest passed 2/2 including the full build fixture
(207.49s build, 9.16s target test).

Added `decodeExprLoweringAgreement` and its list counterpart, plus the
constructor lemma `decodeExpr_application_lowering`. Given a successful
decoder result of the form `.app`, and already-proved lowering agreements for
the function and arguments, the parent agreement follows by the recursive
equations for `Named.lower`, `lowerMany`, and `PolyIR.erase`. The lemma audits
as `[propext, Quot.sound, Classical.choice]`; `lake build
NLisp.NamedDecoder` and direct `tests/NameLowering.lean` elaboration passed.
An initial attempt to prove the generic application decoder equation by
unfolding the fuel-recursive decoder in `simp` exceeded simp steps, so that
example was removed. The constructor lemma still requires its parent decoder
equation and child agreements as explicit premises; automatic derivation for
ordinary applications and other syntax constructors remains open.

The list composition is now explicit as well: `decodeExprs_cons_success`
combines successful decoding of a head and tail, while
`decodeExprs_cons_lowering` combines their lowering equalities. The
`decodeExprsLoweringAgreement.cons` constructor packages both steps. A
fresh direct `tests/NameLowering.lean` elaboration exited 0 and printed the
expected audits: list success `[propext, Quot.sound]`, and list lowering /
cons `[propext, Quot.sound, Classical.choice]`. The module build had passed
before this direct test; CRLF-aware `git diff --check` also passes. This is
still compositional infrastructure: it does not prove child agreements from
the actual syntax decoder, so it does not yet replace generated whole-body
`rfl` proofs or address the Part14 OOM.

Added the inverse list step `decodeExprs_cons_inv`: a successful nonempty
`decodeExprs` result yields successful head and tail decoder equations. The
proof explicitly eliminates `Option.bind_eq_some`, leaving the recursive
decoders opaque. The two-literal regression in `tests/NameLowering.lean`
passed, as did `lake build NLisp.NamedDecoder` and direct test elaboration.
The axiom audit is `[propext, Quot.sound]`; CRLF-aware `git diff --check`
passes. This makes list decoder evidence usable in a structural parent
proof, but the parent application decoder branch and typed child agreement
are still not connected automatically, so the generated body OOM remains.
SSH/Termux remains deferred.

A fresh factorial poly-certificate recheck was started after restoring the
generator, but the command session produced no output and its subprocesses
disappeared from the process table. I stopped that stalled session (exit 130);
it provides no pass/fail evidence. The generated bridge must be rerun later
under an observable process/session before claiming the restored generator
passes on the current tree.

Added `decodeExprsLoweringAgreement.cons_inv`. It recovers head and tail
lowering agreements from a nonempty list agreement, using the successful
decoder-length theorem to exclude an empty result and splitting the list
erasure equality at its constructor. The literal-list regression elaborates
successfully; `lake build NLisp.NamedDecoder` and direct
`tests/NameLowering.lean` elaboration pass. Its audit is
`[propext, Quot.sound, Classical.choice]`. This is the first inverse step
from a whole-list lowering certificate to recursive child certificates; it
still needs the parent decoder branches and checker evidence to be composed
for the complete generated body theorem. CRLF-aware `git diff --check` passes.
The focused CTest selection passed 2/2 (`lean_build` 211.82s and
`lean_NameLowering` 9.20s; 221.07s total). This is local verification only;
the large polymorphism bridge was not part of this focused run.

Added `ExpansionLowering.checkExprs_cons_inv`, which splits successful
nonempty typed-source list checking into head and tail checks. It avoids
unfolding the recursive tail and audits as `[propext, Quot.sound,
Classical.choice]` through the existing checker dependencies. Added
`decodeExprsLoweringAgreement.cons_inv_checked` to split decoder/lowering
agreement and checker evidence together into recursive head and tail
premises. The two-literal test exercises both returned child packages;
`lake build NLisp.ExpansionLowering`, `lake build NLisp.NamedDecoder`, and
direct `ExpansionLowering.lean` / `NameLowering.lean` elaboration pass. The
combined theorem audits as `[propext, Quot.sound, Classical.choice]`.
CRLF-aware `git diff --check` passes. This closes list-level proof transport
between the decoder relation and checker evidence; obtaining those premises
from an ordinary expression node's parent decode remains the next gap.
After these additions, `lake build NLisp` completed successfully (80/81
reported targets; the build command exited 0 and reported `Build completed
successfully`). Direct `ExpansionLowering.lean` and `NameLowering.lean`
elaborations also exited 0. This validates the umbrella dependency graph,
but is not a full CTest/poly-bridge result.

Tried replacing the large `rfl` check with `native_decide` for the closed
lowering equality. Directly applying it to `Named.lower` failed because Lean
could not synthesize `Decidable` for the proposition. Rewriting first with
`Named.lower_eq` did not help: the resulting `PolyIR.erase` equality still
had no synthesized `Decidable` instance. The focused polymorphism bridge
therefore failed in all three generic examples at this theorem (ordinary
elaboration errors, not OOM). Restored the prior `rw [Named.lower_eq]; rfl`
generator, which is the last known working form for smaller examples. The
large-body OOM remains open; a useful next approach must structurally split
the equality instead of deciding it as one closed proposition. SSH/Termux
remains deferred.

## Checker-backed leaf for lowering agreement

Added `decodeExprLoweringAgreement.localVariable`, which converts the existing
local-variable decoder/checker lowering theorem into the existential
`decodeExprLoweringAgreement` consumed by forward recursive constructors. A
concrete regression and axiom audit live in `tests/NameLowering.lean`.

Verification: `lake build NLisp.NamedDecoder` passed (15 targets, 25.78s), and
direct `lake env lean tests/NameLowering.lean` passed (17.22s). The theorem
depends on `[propext, Quot.sound, Classical.choice]`, inherited through the
local identity/lowering result. This is one checker-backed base case; full
recursive derivation and integration into generated `sourceBodyLowered`
proofs remain open. A new `poly_bridge` attempt ended without a result or
certificate after the Lean/verifier processes disappeared; host swap was
nearly full, but no OOM record was available, so the cause remains
unconfirmed. SSH/Termux remains deferred.

Further decoder-equation probes did not resolve the structural split. In a
scratch file, both `unfold decodeExpr` and `simp only [decodeExpr]` exceeded
Lean 4.8's simp-step limit; raising the local `maxSteps` setting did not
change the outcome. The displayed generated equation `decodeExpr.eq_3` only
covers a fixed four-element list and could not be applied from a proof term,
with equation generation itself reporting the simp-step error. No project
source was changed by these probes. A generic parent-application equation
still needs a decoder refactor or an explicit case split over reserved heads.

The parent-application equation is now exposed without unfolding recursive
children. The decoder classifies list heads with `ExprListHead` and delegates
to a nonrecursive callback-based `decodeExprListStep`. Its application
branch theorem composes with a one-step wrapper equality to prove
`decodeExpr_list_application`; an inverse theorem turns a successful parent
`.app` result into the exact child function and argument decoder equations.
The parent theorem audits as `[propext, Quot.sound]`. `lake build
NLisp.NamedDecoder` and direct `tests/NameLowering.lean` elaboration pass,
including a generic application regression. This closes only the decoder
application equation; the production checker split and recursive lowering
agreement across constructors remain open. SSH/Termux remains deferred.

After adding the inverse application theorem and its test audit, the full
`lake build NLisp` completed successfully (80/81 targets built, with the
umbrella target reporting success), and `tests/NameLowering.lean` elaborated
again. Both application decoder theorems audit as `[propext, Quot.sound]`.
CRLF-aware `git diff --check` passes on the touched Lean/test/research files.
This does not rerun the full CTest suite or the failing large polymorphism
bridge; checker and lowering decomposition beyond this application node
remain outstanding.

The application equation is now connected across the production decoder,
typed checker, and lower/erase relation. The shared `ExprListHead`
classifier moved to `ExpansionLowering`, and both decoder and checker use it
for list-form dispatch. The checker has a nonrecursive `checkExprListStep`
with callbacks for recursive children; application acceptance splits into a
function check with inference enabled and an argument-list check. Combined
with decoder inversion and constructor injection on the erased application,
`Named.decodeExpr_application_lowering_inv` produces child lowering
agreements together with both checker premises. Its axiom audit is
`[propext, Quot.sound, Classical.choice]`; the checker split has the same
audit. Direct `tests/ExpansionLowering.lean` and `tests/NameLowering.lean`
elaboration passed, as did `lake build NLisp` (umbrella target success).
CRLF-aware diff check passes. The theorem assumes the named decoder result
has the `.app` constructor; converting a general existential agreement to
that shape and extending the recursion to remaining syntax constructors are
still open. The earlier large `poly_bridge` OOM and full CTest rerun also
remain outstanding. SSH/Termux is deferred.

The general agreement case now derives the named constructor from the
lowering equality. `lower_app_shape` performs a single outer-constructor
rewrite and injects the erased application equality to recover both child
lowerings. `decodeExprLoweringAgreement_application_inv` composes this with
decoder and checker inversion, without requiring the caller to expose the
existential decoder result or assume its `.app` shape separately. A generic
regression and the `NameLowering` direct elaboration pass; the theorem audit is
`[propext, Quot.sound, Classical.choice]`. Current full CTest/poly_bridge and
the corresponding decomposition for other syntax constructors remain open.
SSH/Termux remains deferred by the user.

For the unary `.some` form, the decoder and checker now expose matching child
steps. `decodeExpr_list_some_inv` extracts the decoded value expression while
leaving type validation to the checker; `checkExpr_list_some_inv` returns the
type-read equality and checked value child. The `(Some Integer 4)` regression
elaborates. Axiom audits are `[propext, Quot.sound]` for decoder inversion and
`[propext, Quot.sound, Classical.choice]` for checker inversion. This is not
the only result: `lower_some_shape` also recovers the named child and its
lowering, and `decodeExprLoweringAgreement_some_inv` combines it with both
inversions. From a general parent agreement it returns the source type-read
equality and the value child's lowering agreement/check. Its audit is
`[propext, Quot.sound, Classical.choice]`; a concrete `(Some Integer 4)`
regression and direct `NameLowering.lean` elaboration pass. Other syntax forms
remain open. Focused module builds pass. SSH/Termux remains deferred.

The `.cons` constructor now has the same end-to-end child split. Decoder
inversion yields the head and tail decodes; checker inversion yields the
annotation read plus both child checks; `lower_cons_shape` yields both
lower/erase equalities. `decodeExprLoweringAgreement_cons_inv` composes those
facts from a general parent agreement and checker acceptance. The
`(Cons Integer 1 (Nil Integer))` regression elaborates, and the composed
theorem audits as `[propext, Quot.sound, Classical.choice]`. Focused
`ExpansionLowering` and `NamedDecoder` builds pass, as does direct
`NameLowering.lean` elaboration. Other syntax forms and full integration
verification remain open. SSH/Termux remains deferred.

For conditionals, `decodeExpr_list_ifThenElse_inv` and
`checkExpr_list_ifThenElse_inv` expose all three recursive children.
`lower_ite_shape` splits the erasure equality, and
`decodeExprLoweringAgreement_ifThenElse_inv` composes the three child
agreements/checks from a general parent agreement. The `(if true 1 2)`
regression passes; audit `[propext, Quot.sound, Classical.choice]`. Focused
module builds and direct test elaboration pass. Other constructors and full
integration/Termux checks remain open; SSH/Termux is deferred.

The `begin` form is now composed in the same way, with a single-expression
child and a list-valued remainder. Decoder/checker inversions expose those
matching subproblems, and `lower_begin_shape` splits the first and remainder
lowerings. `decodeExprLoweringAgreement_begin_inv` recovers both child
agreements and checks from general parent premises. The `(begin 1 2 3)`
regression and focused module builds pass; the audit is
`[propext, Quot.sound, Classical.choice]`. Other constructors and full
integration/Termux verification remain open; SSH stays deferred.

The nullary-child `Nil` form now has a parent agreement theorem. Its decoder
result is determined by the special head, its erasure equality forces the
named nil shape, and checker acceptance supplies the source type-read
equality. `(Nil Integer)` regression passes; the composed theorem audit is
`[propext, Quot.sound, Classical.choice]`. Focused builds and direct test
elaboration pass. Other constructors and full integration/Termux verification
remain open; SSH remains deferred.

`None` now has the matching nullary proof. Decoder success fixes the named
result constructor, the lower/erase equality forces `.none`, and checker
acceptance supplies the type-read equality. The `(None Integer)` regression
and direct elaboration pass; the composed theorem audits as
`[propext, Quot.sound, Classical.choice]`. Focused module builds pass. Other
constructors and full integration/Termux verification remain open; SSH is
deferred.

## Typed addition reader paths

`readTyped_add_success_inv` recovers the exact typed results for both operands
from a successful `+` read when the operator head is known. Its composition
`readTyped_add_occurrence_paths_align_source` combines this reader inversion
with the structural addition path theorem: each variable use in the typed
output lies below the corresponding left or right argument in the C source
tree, and the relative suffix selects the same subtree. Regression theorem
applications and axiom audits are in
`tests/ProofSharing/TypedReaderPaths.lean`.

Verification: `.tools/lean-4.8.0/bin/lake build
NLisp.ProofSharing.TypedReaderPaths` and direct elaboration of the focused test
file pass. Axiom audits report `[propext, Quot.sound, Classical.choice]`.
This covers the `+` reader branch conditional on its head spelling. It does
not yet compose recursively across arbitrary reader syntax, derive the
conditional head from the successful result, or map the concrete paths to
CTypedStep slots/template roles. SSH/Termux remains deferred.

The addition path decomposition now accepts a typed constructor prefix, which
allows it to compose under `to-float`. The theorem
`readTyped_toFloat_add_occurrence_paths_align_source` proves the correspondence
for a nested `(to-float (+ left right))` read: typed occurrence prefixes
`[1,0,1]` and `[1,1]` map to source paths `[1,1]` and `[1,2]`. It preserves the
exact typed read of both operands and the relative suffix selecting the same
subtree in the nested C tree. Its generic regression application elaborates;
the path helper audits to `[propext]` and the composed theorem to
`[propext, Quot.sound, Classical.choice]`. This is a two-level composition
case, not a general recursive theorem for every reader constructor.

For a direct variable at the left operand of `+`,
`readTyped_add_left_variable_selects_nameEntry` additionally connects the
successful typed read to the exact row selected by C's ordered name lookup.
It returns the argument path `[1]`, the de Bruijn index's corresponding
environment row, and that row's concrete binding identity. This theorem
currently specializes the typed environment to integer entries and requires
the selected row plus the atom's lexical non-literal conditions as premises.
The generic regression application elaborates; its axiom audit is
`[propext, Quot.sound, Classical.choice]`. The right operand, arbitrary type
tags, nested identity propagation, and CTypedStep/template-role connection
remain open.

## Typed C input reads to matched holes (2026-12-10)

Added `CTypedStep.matched_input_arguments_preserve_typed_reads` to
`RuleTransport.lean`. Given the ordinary four-field macro rule shape, the
matched call shape, two independent middle rule fields, and typed reads for
its positional argument trees, it rewrites the step's `matched` field through
the production `matchRule`,
recovers `holeEntries parameters argumentTrees = some step.holes`, and
transfers the argument reads to the name-indexed hole table. Payload order is
preserved by the existing matcher-order theorem. A concrete one-argument
boolean CTypedStep fixture exercises the full lemma.

Verification: `lake build NLisp.ProofSharing.RuleTransport` succeeded,
`tests/ProofSharing/RuleTransport.lean` elaborated with the axiom print, and
`ctest --test-dir build -R '^lean_proof_sharing_rule_transport$'
--output-on-failure` passed 2/2 including `lean_build`. The new theorem's
axiom set is `[propext, Quot.sound, Classical.choice]` through existing
matcher/read equality infrastructure. Its premises still supply typed reads
for each concrete argument and the rule/input AST decompositions. We have not
yet derived those reads from a whole scoped input, associated each occurrence
path with an abstract template input role, or installed an automatic
input-correspondence field on `CTypedStep`.

Parallel `let` now has an end-to-end parent decomposition. `letParts_of_readBindings`
aligns the typed reader's binder and initializer sequences with the operational
parser. Decoder and checker inversions expose initializer checks in the outer
context and the body check under the binder IDs; `lower_letMany_shape` aligns
the child lowerings. `decodeExprLoweringAgreement_letMany_inv` composes these
results. The generic `tests/NameLowering.lean` regression elaborates. Sequential
`ExpansionLowering` and `NamedDecoder` module builds and direct test elaboration
pass. Decoder and alignment audits are `[propext, Quot.sound]`; checker,
lower-shape, and composed audits are
`[propext, Quot.sound, Classical.choice]`. Other constructor proofs, broader
integration tests, and Termux verification remain open; SSH is deferred.

Added lower-shape inversions for list and option matches. They recover target
and empty-case lowerings in the outer identity context and the full-case
lowering under the one or two named binder identities. Both generic shape
regressions elaborate, and `lake build NLisp.NamedDecoder` plus direct
`tests/NameLowering.lean` elaboration pass. Audits are
`[propext, Classical.choice, Quot.sound]`. Decoder/checker inversion and
parent-to-children match composition remain open; SSH is deferred.

Lambda now has matching decoder and checker inversions plus a composed
parent-to-body theorem. The proof establishes that successful typed parameter
parsing returns exactly the binder identity sequence used by the named
decoder, and derives the body lowering agreement and check under those
identities prepended to the outer locals. A generic regression elaborates.
`lake build NLisp.NamedDecoder` and direct `tests/NameLowering.lean`
elaboration pass. Audits: decoder and identity agreement
`[propext, Quot.sound]`; checker and composition
`[propext, Quot.sound, Classical.choice]`. Remaining constructor proofs,
full integration tests, and Termux verification are still open; SSH is
deferred.

List matching now has a complete parent-to-children decomposition. Under the
shared `Nil`/`Cons` case parse, decoder inversion exposes the target, empty,
and full recursive decodes plus the two binder IDs. Checker inversion exposes
checks under the corresponding outer and extended identity contexts. The
composed theorem aligns both views and derives child decoder/lowering agreement
and checker acceptance from the general parent premises. A generic regression
was added. `lake build NLisp.NamedDecoder` passes; direct elaboration of
`tests/NameLowering.lean` and the axiom audit pass. The decoder inversion uses
`[propext, Quot.sound]`; checker and composition use
`[propext, Quot.sound, Classical.choice]`.

Option matching is not yet complete: lower-shape inversion and checker
inversion exist, but decoder inversion and the composed child theorem remain
open. SSH/Termux verification remains deferred at the user's request.

For option matching, the typed checker inversion is now covered by a generic
regression and an explicit axiom audit. It recovers the case nodes and value
binder ID, along with target/None checks in the outer context and the Some-body
check under that ID. The focused `NLisp.NamedDecoder` build and direct
`NameLowering.lean` elaboration pass. The decoder inversion is still open: its
implementation tries the `Nil`/`Cons` case parser before `None`/`Some`, so a
proof must exclude an earlier list parse when the decoded named constructor is
`matchOption`. No composed option parent theorem is claimed yet. SSH/Termux
verification remains deferred.

A parser-level inversion lemma now recovers the case node shape and its head
atom tag from successful `caseParts` output (`caseParts_success_inv`). This is
the first step toward proving the list and option case parsers disjoint, which
the option decoder inversion needs because the decoder tries list matching
first. A generic regression and axiom audit were added; the focused
`ExpansionLowering` build passes. The disjointness and option decoder
composition are still open.

The case parser now also proves `caseParts_tag_unique`: if one node parses
successfully under two tags, those tags are equal. This follows from the
recovered node shape and head atom tag, and has a generic regression plus axiom
audit. The focused `ExpansionLowering` build passes. The remaining parser step
is to expose which of the two input case nodes each `casesParts` result used,
including its fallback ordering; parser disjointness and the composed option
proof remain open.

Option matching now has the same end-to-end child decomposition as list
matching. `casesParts_success_inv` exposes the standard or swapped case order;
`casesParts_list_option_disjoint` excludes the decoder's earlier list-match
branch using `caseParts_tag_unique`. Decoder inversion then exposes target,
None, binder, and Some-body results. The composed theorem aligns the parsed
binder across decoder, checker, and named lowering, and derives each child
agreement/check under the correct context. A generic regression and axiom
audits were added. Focused module builds pass; direct elaboration of the full
regression file and diff check are being completed. SSH/Termux remains deferred.

The tree-reference coverage checker now has both soundness and completeness,
packaged as `checkInterfaceTreeBindingCoverage_eq_true_iff`: it accepts exactly
when each external slot and generated offset used in the abstract tree is
listed in the interface. Builtin and rigid roles are intentionally outside
this reference-coverage predicate. A generic iff regression and axiom audits
were added. `lake build NLisp.ProofSharing.Instantiation` and direct
`tests/ProofSharing/Abstraction.lean` elaboration pass. This closes executable
coverage equivalence only; type/visibility validation and a complete
cross-environment semantic compatibility checker remain open.

The combined interface/tree checker now also has an exact acceptance theorem:
`checkInterfaceForAbstractTree_eq_true_iff` states that acceptance is equivalent
to structural validity plus tree-reference coverage. Its generic regression
and axiom audit pass after rebuilding `NLisp.ProofSharing.Instantiation`, and
the direct Abstraction test elaborates. Typing, visibility, and full semantic
transport remain outside this checker.

Typed boundary checking now has exact acceptance characterizations. The hole
schema checker accepts exactly contiguous slots in input order with declared
types equal to the interface input type list. The macro contract checker
accepts exactly when that schema is valid and the interface input/output types
match the typed contract. Generic regressions and axiom audits pass after
rebuilding `NLisp.ProofSharing.Instantiation` and directly elaborating
`tests/ProofSharing/Abstraction.lean`. This is schema consistency; it does not
prove that concrete captured arguments have those types or close general
macro-derivation transport.

After the recent interface coverage and typed-contract checker additions, the
registered local CTest selection `ctest --test-dir build -R
'^lean_NameLowering$' --output-on-failure` passed 2/2: `lean_build` completed
in 440.44 s and `lean_NameLowering` in 16.34 s (456.87 s total). This confirms
the current full Lean library build and focused NameLowering CTest only; the
full CTest suite and Termux build/replay remain outstanding.

Added `ProofSharing.CheckedInterface`, combining structural schema validity,
macro input/output contract agreement, scope-indexed typed binding-use
admission, and external/generated reference coverage for one abstract tree.
The executable list-of-uses check and combined checker each have an exact
acceptance iff theorem. A generic regression and concrete accepted/hidden
visibility examples elaborate. `lake build NLisp.ProofSharing.CheckedInterface
NLisp` and direct elaboration of `tests/ProofSharing/Abstraction.lean` pass.
The checker consumes an explicit typed-use list; completeness of production
use extraction and full derivation transport remain open. No Termux transfer
was performed.

The combined checker now has a stronger entry point,
`checkInterfaceForResolvedTypedTree`, using `TypedScopedBindingUse` rather than
unresolved typed-use records. Each supplied use is checked against interface
scope/type/name/origin metadata and its concrete `ScopedSyntax.bindingId` must
be the realization of the declared abstract role in the given
`BindingInstantiation`. The exact acceptance iff is proved; regressions accept
a visible external slot realized as token 4 and reject the same role attached
to token 101. Rebuilt `NLisp.ProofSharing.CheckedInterface` and `NLisp`, then
directly elaborated the Abstraction tests and axiom audits. Complete extraction
of every template occurrence and full derivation transport remain open.

Added `ResolvedCTypedTemplateFootprint.accepts_interface_boundary` to connect
a resolver-backed production `CTypedStep` footprint to the combined resolved
interface checker. It consumes the footprint's checked scoped uses and leaves
structural validity, contract acceptance, and abstract-tree reference coverage
as explicit premises. The focused TemplateFootprint module build and direct
test elaboration/axiom audit pass. The critical remaining bridge is deriving
complete abstract-template-binding coverage from resolved typed output
occurrences; that premise is still explicit in the footprint constructor.

Made that coverage condition executable with
`checkTemplateBindingCoverage`, which checks that every extracted abstract
binding role occurs in the resolved typed-use list. Proved its exact
acceptance iff and changed `CheckedTypedTemplateFootprint` to store successful
checker evidence. The generated-reference fixture exercises the accepted
case. Focused module build, direct test elaboration and axiom audit, and
CRLF-aware diff check pass. This validates a supplied coverage witness but
does not derive `coversResolved` from CTypedStep output; automatic occurrence
completeness remains an open proof obligation. Termux verification remains
deferred pending SSH authentication.

Added `ProofSharing.InterfaceSize`, a self-delimiting encoded-bit measure for
all fields of the current `BindingInterface` schema. It includes UTF-8 names,
natural-number identities/indices, recursive type tags, retained rule trees,
list framing, external visibility paths, generated binder offsets and paths,
and typed input/output boundaries. A positivity theorem and nested type size
regression pass. The module and umbrella build, direct test elaboration, and
CTest selection `lean_proof_sharing_interface_size` pass (2/2 including the
`lean_build` fixture). The audit for positivity reports
`[propext, Quot.sound, Classical.choice]`, inherited from the existing rule
tree-size definition. This adds interface payload accounting; it does not yet
define the complete generalized shared-certificate encoding or prove a total
checker bit-complexity bound.

Added `ProofSharing.TypedReaderPaths` with conditional inversion lemmas for
the unary `not` and `to-float` branches of `readTyped`. Each lemma recovers
the exact successful typed read of the argument, assuming the source head has
already been established as that operator. The concrete `not true` reader
case and typed theorem applications elaborate; `lake build NLisp`, direct
test elaboration, and CTest selection `lean_proof_sharing_typed_reader_paths`
pass (2/2 including `lean_build`). Axiom audits report
`[propext, Quot.sound, Classical.choice]`. This is a conditional decoder
inversion only: inferring the head tag from the dependent result, connecting
the reader path to the production C output path, and deriving template-role
coverage remain open.

Added `ProofSharing.GeneratedFamilyCodeCost`, pairing the generated-family
certificate checker with a partial cost model. Its Boolean result is proved
equal to `checkGeneratedFamilyCode`; its budget charges the encoded rule-table
comparison plus the sum of `checkStepWithMatchCost` bounds for all
representative rows and one unit per row combiner. Lean 4.8.0 `lake build
NLisp` and direct test elaboration succeeded; focused CTest passed 3/3
including the build fixture and the generated-family code and cost tests.
The axiom audit reports `[propext, Quot.sound, Classical.choice]`. Internal
`copyWithMacros` work remains outside the inherited step-cost model, so this
does not establish full checker bit-complexity. Generic shared-certificate
cost guarantees remain open; Termux transfer remains deferred.

Added a negative `TemplateFootprint` regression that isolates a limitation in
the current coverage boundary. `bindingsInTemplateFuel` records abstract
roles in a macro rule, input, and output. A rule/input role may be required by
the derivation even when the typed output is a literal and its variable-use
collector returns no occurrences; the existing coverage checker correctly
rejects that empty use list. The focused TemplateFootprint and NameLowering
CTest selection passed 3/3 including `lean_build`, and the direct
TemplateFootprint and NameLowering elaborations passed. This proves output
occurrences alone cannot establish coverage for every template dependency.
The next required artifact is an extractor that connects typed input
arguments and each checked derivation step to the corresponding template
roles; that general semantic bridge is still open.

Added the typed-input side's first extraction layer in `Instantiation.lean`.
`collectTypedSubstitutionInputOccurrences` enumerates variable uses in every
typed contract substitution image, tags each path by its formal argument
index, and has a completeness theorem for every contract argument variable.
`collectCTypedStepInputOccurrences` exposes the collection for a certified
`CTypedStep` and inherits the completeness result. Identity-substitution path
and generic completeness regressions were added to the Abstraction test;
both completeness audits report `[propext, Classical.choice, Quot.sound]`.
The Instantiation build, direct Abstraction elaboration, and focused CTest
passed; the CTest selection passed 2/2 including `lean_build`. This extracts
typed substitution inputs only. `CTypedStep` still lacks a general semantic
relation between those typed argument terms, the matched C input/hole map,
and abstract template input roles, so the end-to-end coverage proof remains
open.

## T1 nested reference paths (2026-12-10)

Extended the concrete pattern-copy bridge from a body-root atom to an
arbitrary reference path in a safe body tree. The mutually inductive
`ReferenceCopyTree` / `ReferenceCopyTrees` relation now has child-selection
and `treeAtPath` correspondence lemmas. These compose with the existing
shadowing-aware pattern environment and generated-token schedule in
`copyPatternWithMacros_atom_selected_reference_path_token`: a selected
pattern binder reference found at any path is copied at that path with the
selected generated token.

Verification: direct Lean elaboration of `ReferenceTree.lean` passed, and
`lake build NLisp.ProofSharing.ReferenceTree NLisp.ProofSharing.T1Composition`
completed successfully under Lean 4.8.0. The top-level checker/typed-descriptor
composition still specializes to a body that is exactly the selected root
atom. Lifting arbitrary path safety and the structural body-copy result
through the complete case scanner remains open, as do general typed input
roles, full derivation transport, C/Python integration, and the overall
certificate cost and benchmark obligations. No Termux SSH or transfer was
attempted.

## T1 path through the case scanner (2026-12-10)

Closed the case-scanner portion for pattern-reference-safe bodies.
`ReferenceCopyTree.sourceSafe` recovers rename resolvability from the
reference-copy relation; the copier relation is converted to
`ReferenceCopyTree` when the source is reference-safe and therefore cannot
take hole, literal, or macro-call branches. The new
`copyCasesWithMacros_profile_selected_body_path_token` consumes an accepted
whole case scan, extracts its real body result, and proves that a selected
pattern reference at any ordinary-list path is copied at that path with the
expected generated token. It also proves that the body leaves the case
counter at the pattern's ending counter. Its audit is
`[propext, Classical.choice, Quot.sound]`.

Verification: `lake build NLisp.ProofSharing.T1Composition` passed and directly
elaborating `tests/ProofSharing/ReferenceTree.lean` passed, including the new
axiom audit. The top-level `checkStep_success_match_selected_token_typed_descriptor`
has not yet been generalized to return this nested-path result alongside the
typed descriptor, and no nested-path accepted-checker regression has been
added. General typed input/template coverage, full derivation transport,
C/Python integration, and complete cost and benchmark obligations remain
open. SSH and transfer remain deferred.

## T1 nested path with typed descriptor at an accepted checker step (2026-12-10)

Added `copyCasesWithMacros_profile_selected_path_typed_descriptor` and
`checkStep_success_match_selected_path_typed_descriptor`. The latter starts
from a successful `ExpansionCertificate.checkStep`, recovers rule membership
and the concrete `Expands` macro step, and returns the selected case's typed
generated descriptor together with the copied atom at an arbitrary supplied
body path. The proof uses the same shadowing-aware binder selection for the
typed descriptor and copied token. It retains an explicit
`PatternReferenceTreeSafe` premise on the selected case body, so dispatch
through macro calls, holes, or special forms is not included in this theorem.

Added an accepted-checker regression whose match body nests the bound
reference under two ordinary lists and selects path `[0,0]`. The checker
produces the expected generated identity/token and preserves the reference's
origin; the example calls the theorem's typed result and path guarantee.
Verification: `lake build NLisp` passed and the focused CTest selection
`lean_proof_sharing_reference_tree` passed 2/2 including `lean_build`. Axiom
audits for both new composition theorems report
`[propext, Quot.sound, Classical.choice]`. This proves a typed one-step
checker case for nested match references. Full multi-step derivation
transport, generalized typed input/template roles, cost completeness,
benchmarks, and C/Python integration are still open. Termux SSH remains
deferred.

## Nested reader paths to C name identity

Composed the left and right addition operand identity theorems through the
successful `to-float` reader. The nested left-variable theorem returns its
selected environment entry, binding identity, and concrete C path `[1,1]`;
the right-variable theorem returns the same evidence at `[1,2]`. Both use the
atom-level C name lookup bridge and the typed-reader inversion for each
constructor.

Verification: `lake build NLisp.ProofSharing.TypedReaderPaths` and direct
elaboration of `tests/ProofSharing/TypedReaderPaths.lean` pass. Generic
regressions exercise both nested theorems. Axiom audits report
`[propext, Quot.sound, Classical.choice]`. The results assume integer-only
name-entry types and explicit selected-entry/lexical facts; they do not yet
populate a `CTypedStep` input slot or establish cross-environment interface
transport. SSH/Termux remains deferred.

## Reader result to a matched typed capture

Added `CTypedStep.matched_single_input_read_preserves_typed_reads`. For a
one-argument step, it accepts a successful `readTyped` result and an explicit
equality showing that the reader expression is the step's typed substitution
image. It builds the positional `TypedArgumentReads` proof and composes it
with the existing `matchRule`/`holeEntries` payload-order theorem to return
`TypedCaptureReads` for the step's actual holes. A regression applies it to
the existing concrete boolean `CTypedStep` fixture.

Verification: the `RuleTransport` module builds and its direct test file
elaborates. The new theorem's axiom set is
`[propext, Quot.sound, Classical.choice]`. The reader-to-substitution equality
is still explicit; multi-argument automation and deriving that equality from
full input/template occurrence correspondence remain open. SSH/Termux is
deferred.

## Multi-argument reader results to matched captures

Added recursive `readTypedArguments` to read a list of invocation argument
trees into the corresponding typed substitution slots. The theorem
`TypedArgumentReads.of_readTypedArguments` converts a successful whole-list
reader result into per-position reader evidence. The wrapper
`CTypedStep.matched_input_reader_results_preserve_typed_reads` composes this
with the production matcher and payload-order result to obtain typed reads for
each matched capture. A two-boolean regression checks traversal across two
positions, and a generic CTypedStep example checks the wrapper.

Verification: direct elaboration of `tests/ProofSharing/RuleTransport.lean`
passes. New theorem audits report `[propext, Quot.sound, Classical.choice]`.
The wrapper still assumes the whole reader-result list equals the step's
typed substitution slots. Deriving that equation from full template input-role
correspondence and recording the evidence directly on `CTypedStep` remain
open. SSH/Termux remains deferred.

## Successful readers composed with a checked interface

Added `BindingInterface.matchedCaptures_preserve_reader_results`. Given a
successful `readTypedArguments` result, the theorem derives positional
`TypedArgumentReads` evidence, verifies the slot-type list against the typed
macro contract, and carries each read to the payload-preserving capture table.
The existing Boolean interface fixture now exercises the theorem directly,
without manually constructing the inductive reader evidence.

Verification: `lake build NLisp.ProofSharing.RuleTransport` and direct
elaboration of `tests/ProofSharing/RuleTransport.lean` pass. The theorem's
axiom set is `[propext, Quot.sound, Classical.choice]`. The CTypedStep-specific
theorem still needs agreement between the reader's erased term list and the
step's substitution slots. Establishing that agreement from template input
roles remains open. SSH/Termux remains deferred.

The focused CTest path was also rerun after this addition:
`ctest --test-dir build -R '^lean_proof_sharing_rule_transport$' --output-on-failure`
passed 2/2 (`lean_build` 55.20s, `lean_proof_sharing_rule_transport` 23.73s;
78.97s total).

## Negative result: type slots do not determine invocation terms

Added a deliberately mismatched `CTypedStep` regression. It reuses the same C
input tree, successful matcher result, copied output, and hole table, and its
Boolean macro contract passes the same checked interface. Its typed
substitution maps the Boolean slot to `false`, while the actual captured tree
`true` reads as `true`. Lean proves that the resulting capture cannot satisfy
`TypedCaptureReads`. This shows concretely that interface type agreement and
C matcher/copy evidence alone cannot establish term-level substitution
agreement; a separate invocation-to-substitution witness is necessary for the
positive transport theorem.

Verification: direct elaboration of `tests/ProofSharing/RuleTransport.lean`
passes. The negative reader theorem's axiom set is
`[propext, Quot.sound, Classical.choice]`. This is a concrete necessity
counterexample for this boundary, not a general minimality theorem for every
possible interface encoding. SSH/Termux remains deferred.

Focused CTest after adding the negative regression passed 2/2:
`lean_build` 0.29s and `lean_proof_sharing_rule_transport` 24.44s (24.73s
total).

## Full CTest audit (current worktree)

The full CTest run completed with 56/57 tests passing in 1408.47 seconds.
`lean_bridge`, macro termination/reference bridges, diagnostics, source reader,
all ProofSharing Lean tests (including `lean_proof_sharing_negative`), and the
runtime tests passed. `poly_bridge` was the only failing test: two of its five
examples exited with resource status 137 while compiling generated
`VerifiedPolyProgram.sourceBodyLowered1` for `polymorphism` and
`sourceBodyLowered0` for `math_macros`; its other three subcases passed. The
failure is in one-shot reduction of the Named-to-PolyIR body-lowering equality.
A trial replacing `rw [Named.lower_eq]; rfl` with `native_decide` was rejected
because the expression equality has no `Decidable` instance, and that trial
was reverted. The remaining repair is compositional decoder/checker-to-lowering
transport so the large body does not need one-shot kernel reduction. This
failure remains open; the focused proof-sharing tests are green. SSH/Termux
remains deferred.

## Forward decoder-to-lowering composition for common constructors

Added four parent-building theorems: `decodeExprLoweringAgreement.application`,
`.some`, `.ifThenElse`, and `.cons`. Each takes successful child decoder/lowering
agreements, composes them with the corresponding production decoder branch,
and proves the parent's `Named.lower` result equals `PolyIR.erase` of its
source expression. These complement the existing inversion theorems, which
start with a parent agreement and recover child agreements. Generic theorem
application examples and axiom audits are included in `tests/NameLowering.lean`.

Verification: `lake build NLisp.NamedDecoder` and direct
`tests/NameLowering.lean` elaboration pass. Focused CTest
`ctest --test-dir build -R '^lean_NameLowering$' --output-on-failure` passed
2/2 (`lean_build` 210.51s, `lean_NameLowering` 16.70s). Each new theorem audits
to `[propext, Quot.sound, Classical.choice]`. The remaining bridge is deriving
child agreements from the source checker for a whole body and using them to
replace the generated `sourceBodyLowered` one-shot reduction; the two
`poly_bridge` status-137 failures remain open. SSH/Termux remains deferred.

## Narrowed generated lowering simplification

The generated `sourceBodyLowered` proof now uses only the equations for named
lowering, lowering lists, named variable positions, and PolyIR erasure. This
avoids consulting the full global simp set for each generated body. A small
nested application/addition equation elaborates with this exact rule set;
`tools/verify_lean.py` passes `py_compile`, and the CRLF-aware diff check passes.
The generated theorem itself has not yet been verified: a tiny end-to-end poly
run also lost its verifier/Lean processes before producing a certificate. The
reported low available memory and nearly full swap indicate resource pressure,
but no definitive OOM event was collected. The optimized generation path and
the large `poly_bridge` cases remain unverified.

## Additional forward constructors

Added `decodeExprLoweringAgreement.begin`, which composes a first-child
agreement and a rest-list agreement, plus direct agreement constructors for
typed `Nil` and `None` forms whose annotations disappear during erasure.
Regression examples and axiom audits are in `tests/NameLowering.lean`.

Verification: `lake build NLisp.NamedDecoder` passed (15 targets, 24.25s), and
direct `lake env lean tests/NameLowering.lean` passed (17.35s). All three
theorems report `[propext, Quot.sound, Classical.choice]`. There are now
forward constructors for seven forms (`application`, `some`, `ifThenElse`,
`cons`, `begin`, `nil`, and `none`). These remain compositional building
blocks; a whole-body theorem deriving their child agreements from accepted
checker evidence and generated `sourceBodyLowered` integration are still
missing. SSH/Termux remains deferred.

## Lambda forward composition

Added `decodeExprLoweringAgreement.lambda`. Given a successful typed parameter
read, matching parameter type annotations, and a body agreement under the
parameter identities, it constructs the named lambda decode and proves the
erasure equality. The existing `parameterIds_of_readParameters` theorem
supplies the identity alignment; matching type-list lengths supplies the
runtime lambda arity. A zero-parameter lambda regression and axiom audit are
in `tests/NameLowering.lean`.

Verification: `lake build NLisp.NamedDecoder` passed (15 targets, 24.23s), and
direct `lake env lean tests/NameLowering.lean` passed (17.53s). Its axiom audit
is `[propext, Quot.sound, Classical.choice]`. Forward constructors now cover
eight forms. The lambda body agreement is still an input premise; deriving it
recursively from the source checker and using the theorem in generated
`sourceBodyLowered` proofs remain open. SSH/Termux is deferred.

## Parallel let forward composition

Added `decodeExprLoweringAgreement.letMany`. It consumes typed `readBindings`
evidence, uses `letParts_of_readBindings` to align the operational binder IDs
and initializer nodes, and combines initializer-list agreement in the outer
environment with body agreement under the new binder IDs. A one-binding
regression checks both scope contexts.

Verification: `lake build NLisp.NamedDecoder` passed (15 targets, 24.35s), and
direct `lake env lean tests/NameLowering.lean` passed (17.94s). The theorem
audit is `[propext, Quot.sound, Classical.choice]`. Forward constructors now
cover nine forms. The child agreements remain premises; deriving them
recursively from the whole-body checker proof and integrating with generated
`sourceBodyLowered` remain open. SSH/Termux remains deferred.

## Option match forward composition

Exposed the production option-match decoder branch as
`decodeExpr_list_matchOption`, conditional on the shared case parser selecting
`None`/`Some` and rejecting the list `Nil`/`Cons` interpretation. Added
`decodeExprLoweringAgreement.matchOption`, which composes agreements for the
scrutinee, empty case, and present case and carries the same Some-binder
identity into the full-case lowering environment. A concrete None/Some
regression and axiom audit are in `tests/NameLowering.lean`.

Verification: `lake build NLisp.NamedDecoder` passed (15 targets, 24.34s), and
direct `lake env lean tests/NameLowering.lean` passed (19.19s). The agreement
audit is `[propext, Quot.sound, Classical.choice]`. Forward constructors now
cover ten forms. This still assumes child agreements and does not derive them
from the global source checker proof; generated `sourceBodyLowered`
integration and full `poly_bridge` verification remain open. SSH/Termux is
deferred.

## List match forward composition

Added `decodeExpr_list_matchList`, which exposes the production Nil/Cons case
decode through the private tuple-producing `decodeMatchListStep`. Added
`decodeExprLoweringAgreement.matchList` to combine agreements for the target,
empty case, and nonempty case. The theorem carries both binder IDs into the
full-case context and uses the decoder's case parser result. A regression
references the tail binder to check its de Bruijn position, with an axiom
audit in `tests/NameLowering.lean`.

Verification: `lake build NLisp.NamedDecoder` passed (15 targets, 25.05s), and
direct `lake env lean tests/NameLowering.lean` passed (19.63s). Its axiom audit
is `[propext, Quot.sound, Classical.choice]`. Forward composition now covers
eleven forms. The branch agreements remain premises, so recursive derivation
from a whole-body checker result and generated `sourceBodyLowered` integration
are still open. SSH/Termux remains deferred.

## Whole-program checker evidence projection

Added `checkFunctions_head_body_checked` and
`checkFunctions_head_signature_checked`. They project the first function's
body-check and signature-check results from an accepted `checkFunctions`
derivation, so a compositional source-lowering proof can reuse the checker
evidence rather than re-deciding those checks. `lake build
NLisp.ExpansionLowering` passes. The lemmas currently cover only the head
function of an already aligned header/signature/body list; extracting evidence
for every index and aligning `checkProgram`'s `readHeader` list with the
generated source headers remain open. SSH/Termux remains deferred.

The projection is now generalized across the aligned function tables as `FunctionBodiesChecked` and `checkFunctions_bodies_checked`: whole-program function-list acceptance supplies a recursively reusable body-check proof at every row, preserving header/signature/body shape. The rebuilt `NLisp.ExpansionLowering` target passes. Integration still needs a theorem aligning the header list produced inside `checkProgram` with the generated source-header list, then recursive decoder/lowering composition for each body.

Added `checkProgram_bodies_checked`. From `checkProgram ... = true` it returns the exact list produced by `forms.mapM (readHeader fuel)` and `FunctionBodiesChecked` over that list. `lake build NLisp.ExpansionLowering` passes. This provides a reusable checker result at the parser boundary; the remaining bridge is relating those parsed headers to `readProgramHeaders`/`sourceHeader` and consuming each body fact in recursive decoder/lowering composition.

`checkProgram_bodies_checked` is now built into the theorem chain: acceptance returns the precise `forms.mapM readHeader` output and `FunctionBodiesChecked` for every aligned body. The focused `NLisp.ExpansionLowering` build passed after this addition. It removes the need to rerun `checkExpr` for each body once parsed-header alignment is established. The outstanding hard step is a structural theorem deriving `decodeExprLoweringAgreement` recursively from each body-check fact, including leaf and special-form cases.

## Checker-driven Boolean leaf

Added `decodeExprLoweringAgreement.checkedBool`. A successful typed check for an annotated `true`/`false` atom determines the selected identity and exact atom spelling, allowing the production decoder result and `PolyIR.erase` lowering result to be constructed directly. Added a regression and axiom audit to `tests/NameLowering.lean`. `lake build NLisp.NamedDecoder` and direct `lake env lean tests/NameLowering.lean` passed. The audit is `[propext, Quot.sound, Classical.choice]`, inherited through the current `lower` equality machinery. Other literal/local/global/primitive leaves and recursive parent synthesis remain open.

## Checker-driven unit leaf

Added `decodeExprLoweringAgreement.checkedUnit`, another checker-driven literal
leaf. It uses the checked atom spelling and selected identity, and explicitly
rules out the preceding `true`/`false` decoder cases. A regression and axiom
audit were added. `lake build NLisp.NamedDecoder` and direct
`lake env lean tests/NameLowering.lean` passed; the audit is again
`[propext, Quot.sound, Classical.choice]`. Other leaves, recursive synthesis,
and generated-source integration remain open.

## Checker-driven annotation-only forms

Added `decodeExprLoweringAgreement.checkedNil` and `.checkedNone`. Each returns
both the typed annotation read extracted from the checker and the corresponding
named-decoder/lowering agreement. Added regressions for both forms.
`lake build NLisp.NamedDecoder` and direct `lake env lean
tests/NameLowering.lean` passed. These close the checker-driven leaves for
boolean/unit literals and Nil/None forms; recursive child-bearing forms and
other atom classes remain open.

## Checker-coupled recursive constructors

Added `decodeExprLoweringAgreement.checkedSome` and `.checkedCons`. They
combine typed-checker inversions with the corresponding forward agreement
constructors: callers provide child agreements, and receive the annotation
read, child checker results, and parent agreement together. Regressions cover
an integer-valued `Some` and an integer `Cons`. `lake build NLisp.NamedDecoder`
and direct `lake env lean tests/NameLowering.lean` passed. This makes the
recursive proof interface explicit, though child agreements are still inputs
and are not yet synthesized for every constructor.

## Checker-coupled application, conditional, and begin

Added `.checkedApplication`, `.checkedIfThenElse`, and `.checkedBegin`. Each
combines its typed checker inversion with the existing forward agreement
constructor, returning child checker results and the parent agreement from
provided child agreements. `#print axioms` audits were added; direct
`lake env lean tests/NameLowering.lean` passed, as did the dependency build.
Their audit dependencies remain `[propext, Quot.sound, Classical.choice]`.
The theorem interfaces now couple checker and decoder for these constructors,
but recursive child agreements remain premises.

## Checker-coupled lambda and parallel let

Added `.checkedLambda` and `.checkedLetMany`. The lambda theorem aligns the
checker-returned typed parameter list with `readParameters`, then returns the
result-type read, scoped body check, and parent agreement. The let theorem
aligns `readBindings` output and returns its type-list equality, initializer
list check, scoped body check, and parent agreement. Empty-parameter lambda and
empty-binding let regressions exercise both wrappers; axiom audits were added.
`lake build NLisp.NamedDecoder` and direct `lake env lean
tests/NameLowering.lean` passed. These wrappers still take child agreements as
premises.

## Checker-coupled pattern matches

Added `.checkedMatchList` and `.checkedMatchOption`. They consume the case
parser and binder IDs extracted by the typed checker, return all scoped child
checks, and construct parent agreement using those same IDs. Child-agreement
inputs are functions from successful child checks, so the wrappers can be used
by a future recursive checker-to-agreement theorem without assuming agreement
for unchecked branches. Axiom audits were added. `lake build NLisp.NamedDecoder`
and direct `lake env lean tests/NameLowering.lean` passed; dependencies remain
`[propext, Quot.sound, Classical.choice]`.

## Recursive checked expression-list builder

Added `decodeExprsLoweringAgreement.checkedCons`. It inverts a successful
`checkExprs` step, then invokes a head agreement builder and tail-list builder
with their respective checker proofs before applying the forward list
constructor. This is a reusable recursion combinator for application
arguments, `begin` tails, and parallel-let initializers. Axiom audit added;
`lake build NLisp.NamedDecoder` and direct `lake env lean
tests/NameLowering.lean` passed. Leaf and recursive child builders for all
expression forms are still needed to obtain the full whole-body theorem.

## Fuel-recursive checked expression lists

Added `decodeExprsLoweringAgreement.ofChecked`. It inducts on checker fuel,
uses a supplied expression-level builder for each checked element, and
constructs the tail agreement recursively; empty lists are handled directly.
This packages the list recursion needed by application arguments, `begin`
tails, and let initializers without assuming any unchecked child agreement.
`lake build NLisp.NamedDecoder` and direct `lake env lean
tests/NameLowering.lean` passed, and `#print axioms` coverage was added. The
theorem inherits `[propext, Quot.sound, Classical.choice]` through the
agreement/list-lowering constructors. A complete expression-level builder for
all typed checker branches, and use of the resulting theorem to replace the
generated `sourceBodyLowered` reductions, remain open.

## Checker evidence as recursive agreement builders

Updated the checker-coupled agreement constructors for `.some`, `.cons`,
`.application`, `.ifThenElse`, `.begin`, `.lambda`, and `.letMany` so each
recursive child input is a function from that child's checker-success proof to
its lowering agreement. The wrapper first inverts the parent check, then
passes the extracted evidence to those functions. The ordinary forward
combinators still accept already established child agreements. Regression
examples now use checker evidence at the child boundary. `.tools/lean-4.8.0/bin/lake
build NLisp.NamedDecoder`, direct `lake env lean tests/NameLowering.lean`, and
CRLF-aware `git diff --check` passed. Axiom audits remain
`[propext, Quot.sound, Classical.choice]` for agreement theorems through the
existing decoder/lowering equality infrastructure. This makes the wrappers
composable in a recursive synthesis proof; it does not yet prove that synthesis
for arbitrary expressions or connect it to the source-body lowering theorem.

## Integer atom checker inversion

Added `ExpansionLowering.checkExpr_atom_int_inv`. From a successful typed
integer-atom check it returns the selected identity `0`, successful
`Lexical.integerLiteral` classification, and the exact `String.toInt?` result.
This exposes the branch facts needed to prove that the ordered operational
decoder selects the same integer case. The regression projection and
`#print axioms` audit in `tests/ExpansionLowering.lean` pass with the focused
`ExpansionLowering` build; dependencies are `[propext, Quot.sound,
Classical.choice]` through the existing checker support. It does not yet prove
the lexical non-overlap facts needed to show the decoder reaches that branch,
or the resulting decoder/lowering agreement.

Added `Lexical.integerLiteral_not_floatLiteral`, proved from the lexical
grammars by showing every accepted integer's unsigned token is consumed wholly
as digits before a float's required decimal point. The focused Lexical build
and direct `tests/ExpansionLowering.lean` elaboration pass; the axiom audit is
`[propext, Classical.choice, Quot.sound]` through the existing character and
equality infrastructure. This discharges only the float-priority overlap;
quoted-string and character-prefix exclusion, keyword exclusion, and exact
decoder/lowering construction remain to be connected.

Added `decodeExprLoweringAgreement.checkedInt`, which composes
`checkExpr_atom_int_inv` with the integer/float non-overlap result and proves
the named decoder/lowering agreement. Its preconditions explicitly rule out
the earlier `true`, `false`, `unit`, string, and character decoder branches.
A concrete `42` regression passes in `tests/NameLowering.lean`; the module
build and direct elaboration pass. Its axiom audit is
`[propext, Quot.sound, Classical.choice]` through the existing checker and
lowering machinery. Deriving the branch-exclusion premises from the source
lexer/tree invariants, and synthesizing agreements for all atom classes, remain
open.

Follow-up: added `Lexical.integerLiteral_not_keywords` and updated `checkedInt`
to derive the `true`/`false`/`unit` exclusions from the checker-provided integer
grammar. `lake build NLisp.Lexical`, `lake build NLisp.NamedDecoder`, direct
`tests/NameLowering.lean` elaboration, and CRLF-aware diff checking passed.
String and character prefix exclusions remain explicit premises; the axiom
audit of `checkedInt` remains `[propext, Quot.sound, Classical.choice]`.

## Checker-driven string and character leaves

Added `decodeExprLoweringAgreement.checkedString` and
`decodeExprLoweringAgreement.checkedCharacter`, with concrete quoted-string
and character-literal regressions in `tests/NameLowering.lean`. Each theorem
extracts the exact parser result and selected identity from the typed checker.
Exact parser success discharges the decoder's earlier boolean and unit keyword
branches internally. The string theorem still requires its quote-prefix fact;
the character theorem requires its character-prefix and quote-exclusion facts.
Those conditions are not yet derived from parser success because Lean 4.8
implements `String.startsWith` through substring byte positions while the
literal parsers inspect `String.toList`. `lake build NLisp.NamedDecoder`,
direct `lake env lean tests/NameLowering.lean` elaboration, and
CRLF-aware diff checking passed. Both new theorem audits are
`[propext, Quot.sound, Classical.choice]`. Full recursive checker-to-agreement
synthesis and connection to generated `sourceBodyLowered` remain open.

## Local benchmark attempt (2026-12-10)

Attempted `tools/benchmark_certificates.py` on the `macros` example, first
with both certificate formats and then with only `shared-dag-v1`. Both runs
ended without a result row or CSV; process inspection showed no benchmark,
Lean, or verifier process remaining, and the command sessions had to be
closed without a captured exit result. At inspection time the local host
reported 3.7 GiB RAM total, 884 MiB available, and 2.8/3.0 GiB swap in use.
This is not a benchmark result and provides no performance comparison. The
existing CSV measurements and formal size bounds remain distinct evidence;
fresh local measurement needs an execution that completes under a recorded
memory budget. Termux has not been used for this attempt.

## Review of the recorded macros comparison

The existing `benchmarks/tree-vs-shared-dag-macros-linux-provenance-2026-12-08.csv`
contains eight rows, all with `status=ok`: one run per certificate format for
no-certificate execution, generation, verification with re-execution, and
independent verification. In that single recorded run, tree-v1 generation
took 79.526 s and produced 233,670 bytes; shared-dag-v1 took 67.499 s and
produced 227,919 bytes (2.46% fewer bytes). Independent verification was
77.864 s versus 68.038 s. Sampled peak RSS for generation was approximately
844 MiB for both formats; independent verification peaked at approximately
846 MiB and 852 MiB, respectively. This is only one run per format and does
not establish a stable timing or memory advantage. The current `build/nlisp`
SHA matches the recorded executable SHA, but the current `tools/verify_lean.py`
and `tools/benchmark_certificates.py` hashes differ from the CSV, so the
recorded result is not a reproduction of the current harness/verifier. The
CSV reports `checker_steps=not_instrumented`; the Lean cost theorem supplies
the separate formal cost evidence. The raw CSV remains the authority for these
numbers, and the incomplete 2026-12-10 attempts are not included as results.

## Three-run legacy macros comparison

The older `benchmarks/shared-dag-macros-linux-repeat3-2026-12-06.csv` has 24
rows: three repetitions for each format and each of the four benchmark modes.
All six certificate-generation rows contain a complete certificate size.
Tree-v1 produced 233,395 bytes in all three repetitions; shared-dag-v1
produced 227,233 bytes (2.64% smaller). Median generation time was 70.139 s
for tree-v1 and 59.368 s for shared-dag-v1 (15.36% lower). Median independent
verification was 71.506 s and 59.254 s (17.13% lower). Median sampled peak
RSS for generation was 835,665,920 bytes and 837,136,384 bytes, respectively,
so this sample does not show a memory reduction. The executable hash matches
the current `build/nlisp`; the CSV predates provenance hashes for the
verifier/harness and has no per-row exit-code/status columns. Treat this as a
three-run historical comparison with weaker provenance, not a reproduction
of the current benchmark harness. It complements the separately recorded
2026-12-08 provenance run; neither replaces a fresh current-harness result.

## Benchmark checkpoint reliability

Updated `tools/benchmark_certificates.py` to atomically checkpoint the CSV
after every completed measurement row. It writes a temporary file beside the
result, flushes and fsyncs it, then replaces the prior checkpoint. This keeps
already completed measurements available if a later Lean process is killed
or the benchmark is externally stopped. A failed replacement leaves the old
CSV intact and cleans up the temporary file. The regression suite now covers
multiple checkpoints and simulated replacement failure; all six tests pass,
as do Python bytecode compilation and `git diff --check`. A fresh end-to-end
benchmark has not yet been run with this checkpointing version.

The checkpointing harness was then run for one `macros` shared-DAG sample.
It persisted the successful `no_certificate_run` row (13.266 ms and sampled
RSS 2,543,616 bytes, with the current harness SHA in the row), but no
certificate-generation row was produced and no benchmark process remained at
inspection. This confirms that an earlier completed row survives a later
incomplete measurement. It does not provide a certificate comparison or a
complete current-harness benchmark. The registered CTest
`benchmark_certificate_metrics` passed 1/1 in 0.51 s; the Python unit suite
passed 6/6.

## Timeout-guarded current-harness attempt (2026-12-10)

Added process-group cleanup and a per-command timeout to `measure`; this also
handles a parent process that exits while a descendant keeps captured output
pipes open. A shared-dag-v1 run on `macros` was allowed to continue with a
300-second command limit. The checkpoint CSV contains the successful
`no_certificate_run` row and a `certificate_generation` failure row with exit
code 124 after 300.013 s; sampled peak RSS for that command was 697,749,504
bytes. The error identifies the exact `verify_lean.py` generation command. No
certificate artifact or verification measurements were produced, so this is
an explicit timeout result, not a completed comparison. The Python regression
suite includes an orphaned-descendant pipe test; 7/7 unit tests, the registered
`benchmark_certificate_metrics` CTest, Python compilation, and diff checking
passed.

## Current-harness tree/shared-DAG comparison after full build (2026-12-10)

The previously timed-out build was allowed to finish. Lean 4.8.0/Lake 5.0.0
completed `lake build` successfully (all 87 targets; command exit 0), including
the expensive `NLisp.MacroContractPreservation` target. Certificate generation
was then measured with the up-to-date build.

Fresh one-run `macros` measurements with the current executable, verifier, and
benchmark harness completed all four modes for both formats. Tree-v1 produced
a 234,746-byte certificate; shared-dag-v1 produced 228,991 bytes, a 2.45%
reduction. Generation took 74.066 s for tree-v1 and 65.165 s for shared-dag-v1
(12.02% lower). Verification with source reexecution took 74.372 s versus
64.079 s (13.84% lower); independent verification took 73.564 s versus
64.485 s (12.34% lower). Sampled peak RSS was similar: generation 865.2 MB
versus 859.5 MB, reexecution verification 862.7 MB versus 865.7 MB, and
independent verification 864.5 MB versus 862.5 MB. Recorded structural counts
are 27 tree nodes and 39 shared-DAG entries (including four rule dependencies);
these count different checker records and do not by themselves establish lower
per-record work. Each result is one run, so the comparison is preliminary and
does not replace repeated samples. Raw CSV rows and provenance hashes are in
`benchmarks/tree-macros-current-harness-2026-12-10.csv` and
`benchmarks/shared-dag-macros-current-harness-2026-12-10.csv`.

This resolves the earlier 300-second failure for the current build state: after
the full build, shared-DAG generation and both verification modes completed in
about 64–65 seconds. The earlier timeout is consistent with the expensive
initial compilation, but this does not prove that rebuild time was its only
cause. Repeated current-harness measurements are still needed for stable
claims.

## poly_bridge after the completed full build (2026-12-10)

Re-ran the registered `poly_bridge` CTest with its `lean_build` fixture after
the successful full library build. `lean_build` passed in 0.32 s; the bridge
suite completed in 349.23 s with its 5-test unittest reporting 3 failures, one
for each of `polymorphism`, `polymorphic_recursion`, and `math_macros`. In all
three, generated `VerifiedPolyProgram.sourceBodyLowered0` failed inside the
generated `simp only` proof because Lean reached the configured
`maxRecDepth 4096`. The verifier correctly returned status 7 and issued no
certificate. Lean's diagnostic print included `sorryAx` for the failed
declaration, which is rejected by the axiom gate; this is not an accepted
certificate or a soundness claim.

This distinguishes the current failure from earlier status-137 terminations:
raising the build cache does not finish the `sourceBodyLowered` proof. The
large generated normalization must be replaced by a structural theorem
composing the existing checker-driven decoder/lowering agreement builders
with checked function-body evidence. The agreement builders exist for the
source constructors, but a complete recursive synthesis theorem, including
leaf parser premises and binder identity invariants, is still absent.

As a first leaf-level step, `decodeExprLoweringAgreement.checkedInt_of_decoded`
now derives the integer decoder's preceding keyword/string/character exclusions
from exact decoder output and successful integer checking. This removes the
quote-prefix assumptions from the checked-integer leaf case when it is used
compositionally. `lake build NLisp.NamedDecoder` and direct elaboration of
`tests/NameLowering.lean` passed; its axiom audit is
`[propext, Quot.sound, Classical.choice]`. Focused CTest passed 2/2:
`lean_build` 211.55 s and `lean_NameLowering` 23.08 s. This leaf lemma does not
by itself solve `sourceBodyLowered`.

## Current-harness two-run comparison (2026-12-10)

Ran two repetitions of each certificate format on `macros` after the full Lean
build, using the current executable, verifier, and harness. All 16 rows
succeeded. Certificate size was stable across repetitions: 234,746 bytes for
tree-v1 and 228,991 bytes for shared-dag-v1, a 2.45% reduction.

| Mode | Tree-v1 mean ± sample SD | Shared-DAG mean ± sample SD | Mean reduction |
|---|---:|---:|---:|
| Generation | 75.181 ± 0.092 s | 64.919 ± 0.286 s | 13.65% |
| Verification with reexecution | 74.077 ± 0.186 s | 64.541 ± 0.059 s | 12.88% |
| Independent verification | 74.432 ± 0.120 s | 64.825 ± 0.010 s | 12.91% |

Sampled peak RSS remained similar. The observed tree-v1/shared-DAG ranges were
858.6–859.4/860.7–867.1 MB for generation,
859.1–861.4/861.0–866.0 MB for reexecution verification, and
863.1–865.4/859.5–864.2 MB for independent verification. Record counts were
27 tree nodes versus 39 shared-DAG entries; because they count different
checker structures, they are not a direct measure of per-record work. The
complete raw rows and provenance hashes are in
`benchmarks/tree-vs-shared-dag-macros-current-harness-repeat2-2026-12-10.csv`.
This two-run result strengthens the one-run comparison but remains a small
sample from one host and one example.

## Primitive float exclusion lemma (2026-12-10)

Added `Named.readPrimitive_ne_float`: every primitive identity maps only to a
primitive function expression, so the primitive fallback cannot account for
an exact decoded float literal. The theorem has axiom dependency `[propext]`.
`lake build NLisp.NamedDecoder` and direct elaboration of
`tests/NameLowering.lean` passed, including a new theorem use and axiom audit.
This resolves one branch needed when inverting exact float decoder output;
the remaining ordered literal and identifier cases, checker-driven float
agreement, recursive expression synthesis, and generated `sourceBodyLowered`
integration remain open.

A follow-up helper, `Named.readPrimitive_result_ne_float`, accepts the shape
of the result separately from the primitive lookup equation. This matches the
shape exposed by the identifier fallback during decoder inversion. Its axiom
dependency is `[propext]`; `NLisp.NamedDecoder` builds and the direct
`NameLowering.lean` elaboration passes with a negative example and axiom audit.
The complete decoder inversion still needs to show that this branch's result
shape is `.float` and eliminate the sibling variable branch.

## Float decoder inversion and checked leaf composition (2026-12-10)

Added decodeExpr_atom_float_result_inv. Exact .float output now yields the
exact readFloatLiteral result, rules out the earlier string and character
branches and the true/false/unit keywords, and eliminates the integer,
variable, and primitive fallback cases. The primitive case uses
readPrimitive_ne_float. Then added
decodeExprLoweringAgreement.checkedFloat_of_decoded, composing that inverse
with successful typed float checking, so callers no longer need to supply an
independent parser equality or prefix exclusions. The example 2.5 checks
the decoder inverse; a generic checked example exercises the composition.
lake build NLisp.NamedDecoder and direct elaboration of
tests/NameLowering.lean passed. Both new theorem audits report
[propext, Quot.sound, Classical.choice]. This closes the float leaf for
compositional synthesis; recursive expression synthesis and generated
sourceBodyLowered integration remain open.

## Character-literal decoder inversion (2026-12-10)

The atom-leaf T1 chain now has a character-literal counterpart to the string
and float exact-output inversions. `decodeExpr_atom_character_result_inv`
recovers the parsed character, selected identity, and the ordered-branch facts
that the string case did not consume the token and the character prefix did.
`readPrimitive_ne_character` rules out the primitive fallback. The
checker-coupled `checkedCharacter_of_decoded` composes this information into
the existing decoder/lowering agreement, so callers do not supply independent
prefix assumptions. Concrete inverse and composition regressions pass in
`tests/NameLowering.lean`; their axiom audits report
`[propext, Quot.sound, Classical.choice]`. The Lean 4.8.0
`NLisp.NamedDecoder` target build and direct elaboration of
`tests/NameLowering.lean` both pass. This closes one more atom leaf only:
variable/global resolution, complete recursive synthesis from the body check,
and generated `sourceBodyLowered` integration remain open. SSH/Termux remains
deferred.

## Checked local-variable leaf boundary (2026-12-10)

Added `decodeExprLoweringAgreement.checkedLocalVariable`, which constructs a
variable agreement from a successful local-slot check when the atom is a
lexical identifier and its selected identity is absent from both the global
header table and primitive table. These hypotheses are required by the
ordered operational decoder. A regression records the counterexample to
using `checkExpr` alone on arbitrary annotated nodes: with local identity 0,
the checker accepts the spelling `true` as a variable while the decoder
returns boolean true. The theorem and the counterexample compile under Lean
4.8.0; the theorem's axiom audit is `[propext, Quot.sound, Classical.choice]`.
The generator/lexer path still needs to supply the three identity/spelling
facts before this leaf can participate in whole-body T1 synthesis.

The source-boundary work also now includes
`ExpansionLowering.binder_success_identity_lexical`: a successful parameter
binder parse produces its atom's token identity and proves its spelling is a
lexical identifier. This is a directly checked fact for the binder side of
the local context. `lake build NLisp.ExpansionLowering` and direct elaboration
of `tests/ExpansionLowering.lean` pass; the audit reports
`[propext, Classical.choice, Quot.sound]`. It does not yet connect a reference
site's spelling/selected ID to that parameter identity or establish global
and primitive ID disjointness.

Additionally, `binder_success_entry_agreement` proves that the CBindingWalk
entry constructed from a successful typed binder has the same source spelling
and token identity. This is the pointwise bridge between the two binder
representations; list-level correspondence for complete parameter contexts
and reference-site lookup is still required.

Added `bindParameters_identities_of_readParameters`, which links the complete
typed `readParameters` result to the CBindingWalk parameter environment. It
proves that successful typed parameters produce exactly the same identity
sequence, in reverse insertion order, followed by the preexisting environment
identities. A concrete one-parameter regression checks both readers and the
environment result. `lake build NLisp.NamedDecoder` and direct elaboration of
`tests/NameLowering.lean` pass; the audit is
`[propext, Quot.sound, Classical.choice]`. This closes identity-list alignment
for parameter declarations; the reference site's accepted name lookup still
needs to be transported to this environment and to the checker's selected ID.

The parameter bridge is now stronger: `parameterEntries_of_readParameters`
recovers the complete source-order CBindingWalk entry list, proves its identity
list equals the typed reader's IDs, and retains lexical identifier evidence
for every entry. `bindParameters_of_parameterEntries` separately proves that
the executable walk context is exactly that entry list reversed and appended
to the prior environment. Their composition,
`bindParameters_checked_context`, returns all these facts together. The
one-parameter regression and axiom audit pass; `lake build NLisp.NamedDecoder`
and direct `tests/NameLowering.lean` elaboration pass. The combined theorem's
axiom set is `[propext, Quot.sound, Classical.choice]`. This aligns the entire
parameter-side local context; accepted reference-site lookup and its
global/primitive disjointness facts remain to be connected.

The reference-side lexical bridge now has two additional pieces. In
`CNameResolution`, `findName_entry_name` and `findName_entry_mem` expose the
spelling and membership facts for a successful lookup. In `CBindingWalk`,
`accepts_atom_lexical_of_environment` uses those facts to show that an
accepted atom is lexical whenever every entry in the observed environment is
lexical. In `NamedDecoder`, `bindParameters_checked_context_lexical` proves
that this property is preserved by typed parameter parsing and CBindingWalk's
reverse-inserted local environment, assuming the prior environment is
lexical. Lean 4.8.0 builds of `NLisp.CBindingWalk` and `NLisp.NamedDecoder`
passed. `accepted_parameter_reference_lexical` has a concrete one-parameter
regression in `tests/NameLowering.lean`; the full file elaborates, and its
axiom set is `[propext, Quot.sound, Classical.choice]`. The new
`walked_parameter_reference_lexical` theorem removes the explicit site
environment and spelling equalities for an actually walked nonliteral atom
whose origin is `none`: the walk-shape theorem determines that its resolved
environment and caller are the parameter-extended context. Its regression
uses parameter token 17 and a distinct reference occurrence token 500, and
checks the accepted site. Its axiom set is also
`[propext, Quot.sound, Classical.choice]`. The result still assumes that the
outer environment is lexical. Captured-origin sites, deriving that outer
invariant from whole-program evidence, global/primitive identity disjointness,
and complete recursive source-body agreement remain open. Termux transfer is
deferred.

The whole-program environment invariant is now formalized separately.
`entry_lexical` extracts lexicality from a successful CBindingWalk entry parse;
`globals_lexical` preserves it while collecting function headers;
`builtinEnvironment_lexical` checks the fixed primitive table. From these,
`references_global_environment_lexical` proves the global environment lexical
for any successful reference walk, and `definitionScopes_lexical` proves each
captured definition environment lexical. `references_environments_lexical`
packages both results. A further wrapper,
`walked_global_parameter_reference_lexical`, combines `globals_lexical` with
the origin-none atom walk and parameter walk, so it derives the source
variable's lexical status directly from its parsed global context. The
one-parameter regression uses a nonmatching occurrence token and builtins;
`NameLowering.lean` elaborates successfully. The new audits report
`[propext]` for the fixed builtin table and
`[propext, Classical.choice, Quot.sound]` for the environment and composed
leaf theorems. The full `walkProgram` recursion still needs to carry these
invariants to each emitted reference site, and captured-origin site extraction
is not yet connected to `references_environments_lexical`. Global/primitive ID
disjointness and the complete recursive decoder/lowering agreement remain
open.

For captured-origin atom leaves, `walk_atom_site_environment_lexical` now
transports lexicality from the environment selected by the atom's origin
index. `accepted_walked_atom_lexical` combines this with the walk's singleton
site shape and accepted name lookup, deriving lexicality of the atom spelling
without a separate same-name premise. A regression walks builtin `+` with
`origin = some 0` and checks the resulting accepted site. `lake build
NLisp.CBindingWalk` and direct elaboration of `tests/NameLowering.lean` pass;
the audits are `[propext, Quot.sound]`. It assumes lexical caller and
definition environments. The walk-level recursive invariant connecting the
`references_environments_lexical` result to each recursive site remains open.

Two additional negative cases isolate the remaining leaf premises. With the
same selected identity in both `locals` and a global header, the local checker
accepts `.var 0` while `decodeExpr` chooses `.global 0 []`. With selected ID
3, it accepts the same local variable while `decodeExpr` chooses the `+`
primitive. Both examples elaborate by computation in `NameLowering.lean`.
They show that global absence and primitive absence carry information the
local checker does not inspect. These strengthen the T2 boundary-necessity
examples but do not prove a general minimal interface theorem.

For the next step in recursive site analysis, `bindParameters_lexical` now
shows that successful `CBindingWalk.bindParameters` preserves lexicality of
the incoming environment and adds only lexical binder names. Its one-parameter
regression in `NameLowering.lean` elaborates; the axiom audit is
`[propext, Quot.sound, Classical.choice]`. This supplies the environment
invariant for lambda recursion, while let and match environment extension and
the full mutually recursive walk theorem remain to be proved.

The match-pattern counterpart, `bindPatterns_lexical`, is also proved. It
shows that a successful `bindPatterns` fold preserves lexicality of the old
environment and adds only entries accepted by `entry`. A two-binder example
passes in `NameLowering.lean`; its audit is
`[propext, Quot.sound, Classical.choice]`. Binder extension is now covered
for both lambda parameters and match patterns, but the actual mutually
recursive site-environment invariant for `walk`, `walkMany`, `walkBindings`,
and `walkCases` is still open.

## List-walker lexical composition (2026-12-10)

Added `CBindingWalk.walkMany_sites_lexical_of_rows`. Given the lexicality
invariant for each successful child `walk`, it proves that the concatenated
sites returned by `walkMany` all retain lexical environments. The proof
handles arbitrary list length by induction over the walk fuel and list shape.
`lake build NLisp.CBindingWalk` and direct elaboration of
`tests/NameLowering.lean` pass. The axiom audit reports
`[propext, Quot.sound, Classical.choice]`, inherited from the existing walk
and list equality infrastructure. This composes child evidence but does not yet
establish the required child invariant for `walk`, `walkBindings`, or
`walkCases`; it is not yet the full mutually recursive site theorem or
whole-body T1 synthesis.

After that change, `.tools/lean-4.8.0/bin/lake build NLisp` completed
successfully (86/87 targets; existing linter warnings only), and
`ctest --test-dir build -R '^lean_proof_sharing_' --output-on-failure` passed
all 25 tests, including the build fixture, abstraction, necessity,
compressed-certificate, generated-family cost, and negative suites. Direct
`lake env lean tests/NameLowering.lean` also exits successfully. These checks
establish integration for the current Lean proof-sharing suite; the remaining
whole-program T1 bridge, general T2 minimality result, C/Python shared format,
fresh benchmark evidence, and Termux verification remain open.

## Full CTest integration audit (2026-12-10)

The full `ctest --test-dir build --output-on-failure` run completed with 57/58
tests passing in 1341.98 seconds. `lean_bridge` passed after 648.99 seconds,
along with the macro termination/reference bridges, source reader, all Lean
module tests, all 25 proof-sharing tests, and the runtime examples. The sole
failure was `poly_bridge`: three generated polymorphic programs could not
compile `VerifiedPolyProgram.sourceBodyLowered0`; `simp only` exceeded Lean's
maximum recursion depth while unfolding the generated decoder/lowering term.
Increasing `maxRecDepth` changed the failure to Lean's deep-stack recursion
guard, and adding a larger Lean stack did not resolve it. Replacing the proof
with `native_decide` is also invalid because Lean cannot synthesize a
computable `Decidable` instance for the noncomputable lowering expression.
Those unsuccessful workarounds were reverted. The verifier source is back to
the original generated `simp only` proof; a structural checker-to-decoder
lowering agreement theorem is still required to close this integration gap.
Raising the poly proof's `maxRecDepth` to 16384 and running with a process-local
64 MiB OS stack still hit the recursion-depth limit in that same `simp` call.
The generated theorem needs a compositional proof that consumes checker
inversion evidence, not a larger recursion budget.

## Necessity suite re-audit (2026-12-10)

Rebuilt `NLisp.ProofSharing.InterfaceNecessity` and directly elaborated
`tests/ProofSharing/Necessity.lean` under the pinned Lean 4.8.0 toolchain. Both
completed successfully. The output re-audits individual axiom dependencies:
the generic indistinguishability theorem, type-contract omission, macro-origin
omission, direct atom binding-identity omission, and rule-origin omission do
not depend on axioms. Other concrete witnesses inherit listed axioms from the
underlying production checker/certificate equality infrastructure (including
`propext`, `Quot.sound`, and `Classical.choice`, depending on the witness).
This verifies T2's collection of concrete omitted-field counterexamples, but
does not establish a globally minimal sufficient interface: there is no
general theorem ruling out recovery of one field from other retained evidence.
The earlier full CTest audit remains authoritative for integration; its sole
known failure is the generated polymorphic lowering proof in `poly_bridge`.

## Duplicate global identity boundary (2026-12-10)

Added two concrete theorems beside the production `decodeExpr` and
`checkExpr`. For two function headers with identity `5`, the ordered decoder
resolves an atom to global slot `0`, while `checkExpr` accepts an explicitly
supplied `.global 1 []` because the second header carries the same identity.
`lake build NLisp.NamedDecoder` and direct elaboration of
`tests/NameLowering.lean` pass. The axiom audit reports
`[propext, Quot.sound]` for the decoder witness and
`[propext, Quot.sound, Classical.choice]` for the checker witness, inherited
from the existing implementation. This establishes that a checker-to-decoder
global leaf needs a unique-identity invariant or explicit selected-declaration
evidence. The generated-source T1 theorem still lacks that invariant from its
program premises, and complete T1 synthesis remains open.

## Unique-header slot lemma (2026-12-10)

Generalized the duplicate-identity counterexample into
`Named.globalIndex_eq_of_header_at`: for any header list with distinct
identities, a header found at slot `i` forces the decoder's identity lookup
to return exactly `i`. The proof is structural induction over the header
list and uses the existing `DistinctIds` invariant. Rebuilt
`NLisp.NamedDecoder` and directly elaborated `tests/NameLowering.lean`; both
passed. The axiom audit reports `[propext, Quot.sound]` for the slot theorem.
Added `globalIndex_eq_of_checkGlobal` as well, composing successful
`checkGlobal` evidence with header lookup and the distinct-identity lemma;
the direct `NameLowering.lean` audit also elaborates it. Its axiom dependencies
are inherited from the header-list equality infrastructure. The full
`checkExpr` global-atom leaf still needs ordered literal/identifier dispatch,
and whole-expression T1 remains open.

## Checked global atom leaf (2026-12-10)

Added `decodeExprLoweringAgreement.checkedGlobal`. It composes successful
`checkExpr` global checking, `globalIndex_eq_of_checkGlobal`, distinct header
identities, and `Lexical.identifier` evidence to establish the exact decoder
result and PolyIR erasure for a global atom. This closes the global-reference
atom leaf under those explicit premises; the duplicate-identity counterexample
shows why the uniqueness premise cannot simply be dropped. `lake build
NLisp.NamedDecoder` and direct elaboration of `tests/NameLowering.lean` pass,
and the test's axiom audit now includes this theorem. The recursive
checker-driven whole-expression builder still requires global uniqueness and
lexical/reference invariants from program evidence, and other atom branches
plus complete T1 remain open.

## Binding-walk source for the global atom premise (2026-12-10)

Added `decodeExprLoweringAgreement.checkedGlobal_of_walkedParameterReference`.
It composes the global atom leaf with the production `CBindingWalk`: an
origin-free atom whose singleton walk site is accepted, under a successfully
read parameter list and lexical global environment, supplies the lexical
identifier premise needed by the decoder. The global uniqueness premise and
typed `checkExpr` result remain explicit. `lake build NLisp.NamedDecoder` and
direct elaboration of `tests/NameLowering.lean` passed; the axiom audit includes
the composed theorem. This connects one real resolver path into T1 while
leaving captured-origin paths, compound recursive propagation, and full
program synthesis open.

Added `decodeExprLoweringAgreement.checkedGlobal_of_acceptedWalk` for both
origin-free and captured-origin singleton walk cases. It takes lexical caller
and definition-scope invariants and derives the atom identifier from the
production walk's accepted site using `CBindingWalk.accepted_walked_atom_lexical`.
`lake build NLisp.NamedDecoder`, direct `NameLowering.lean` elaboration with
the axiom audit, and `git diff --check` pass. This establishes the captured
atom-to-global-leaf composition under explicit environment invariants; the
full program recursion that provides those invariants and complete T1 remain
unproved.

The global leaf now accepts an explicit `allowInference` flag, so the same
proof applies at application-function positions where the production checker
permits type inference. `NLisp.NamedDecoder` rebuilt, and the direct
`NameLowering.lean` elaboration including the axiom audit passed after this
generalization.

## Program environment lexicality (2026-12-10)

Added `walkDeclaration_final_environment_lexical` and
`walkProgram_final_environment_lexical` to `CBindingWalk`. A successful
declaration walk either retains its incoming environment or adds a parsed
identifier; induction over a successful program walk therefore proves that
its final accumulated environment is lexical, assuming the initial
environment is lexical. `lake build NLisp.CBindingWalk` passed, direct
`lake env lean tests/NameLowering.lean` exited successfully with the new
`#print axioms` audits included, and `git diff --check` passed. The result
establishes lexicality of the final declaration environment only. It does not
yet prove lexicality of every site emitted by `walk`, `walkBindings`, or
`walkCases`; the mutually recursive site-environment invariant and whole-body
T1 theorem remain open.

## Declaration and program site composition (2026-12-11)

Introduced the reusable predicate `SiteEnvironmentsLexical`. The new
`walkDeclaration_sites_lexical_of_walk` derives lexicality for sites emitted
by a function declaration or value declaration from the recursive walk's
pointwise site invariant; function parameters are handled with
`bindParameters_lexical`. `walkProgram_sites_lexical_of_declarations` then
composes declaration site sets across the complete top-level list, using the
final-environment theorem to provide the lexicality premise for each tail.
Lean 4.8.0 `lake build NLisp.CBindingWalk` and direct elaboration of
`tests/NameLowering.lean` passed. `#print axioms` reports
`[propext, Quot.sound, Classical.choice]` for both new results. These are
composition lemmas: the pointwise expression-walk invariant needed to apply
them to arbitrary programs is still unproved, so the full recursive site
invariant and T1 synthesis remain open.

## Let-binding environment lexicality (2026-12-11)

Added `walkBindings_final_environment_lexical`. Induction over the successful
fuel-bounded binding walk shows that the resulting inner environment remains
lexical: each newly parsed binding name is lexical by `entry_lexical`, and
the recursive result preserves lexicality for the extended environment.
`lake build NLisp.CBindingWalk` and direct `lake env lean
tests/NameLowering.lean` both passed; the test file audits the theorem's
axioms as `[propext, Quot.sound, Classical.choice]`. This supplies the
environment fact needed for let-body recursion. Lexicality of sites emitted
by initializer walks and the full mutually recursive `walk`/`walkBindings`/
`walkCases` invariant remain open.

## Match-case site lexical composition (2026-12-11)

Added `walkCases_sites_lexical_of_walk`. For each accepted case, it applies
`bindPatterns_lexical` to the case's pattern variables, uses the supplied
pointwise invariant for that case body, and composes those sites with the
remaining cases by induction. Lean 4.8.0 `lake build NLisp.CBindingWalk`
passed; direct elaboration of `tests/NameLowering.lean` passed and reports
`[propext, Quot.sound, Classical.choice]` for the theorem. The result is
conditional on the recursive expression-walk invariant. It does not yet prove
that invariant for `walk`, so match cases are not yet connected to a complete
program-wide T1 derivation.

## Let initializer site lexical composition (2026-12-11)

Added `walkBindings_sites_lexical_of_walk`. For a successful let-binding walk,
the lemma combines the sites from each initializer with the recursively
processed remaining bindings. Both calls use the same outer lexical
environment; the separately proved `walkBindings_final_environment_lexical`
tracks the extended binding environment used for the let body. Lean 4.8.0
`lake build NLisp.CBindingWalk` passed, and direct elaboration of
`tests/NameLowering.lean` passed with an axiom audit of
`[propext, Quot.sound, Classical.choice]`. As with the match-case result,
this composition assumes the lower-level expression walk is site-lexical;
the proof of that invariant across all expression constructors remains open.

## Match scrutinee and case site composition (2026-12-11)

Added `walkMatch_sites_lexical_of_walk`. For a successful match-walk, it
decomposes the produced sites into the scrutinee walk and the pattern-bound
case walk, obtains lexicality for the former from the supplied expression
invariant and for the latter from `walkCases_sites_lexical_of_walk`, and
reassembles the two append segments. `lake build NLisp.CBindingWalk` passed;
direct elaboration of `tests/NameLowering.lean` passed and its axiom audit
reports `[propext, Quot.sound, Classical.choice]`. This remains conditional
on expression-walk lexicality and does not close the full recursive invariant.

## Lambda and let site lexical composition (2026-12-11)

Added `walk_lambda_sites_lexical_of_body` and
`walk_let_sites_lexical_of_bindings_and_body`. The lambda lemma reduces an
accepted lambda walk to its parameter-extended body and supplies that
environment's lexicality through `bindParameters_lexical`. The let lemma
decomposes the successful binding and body walks, derives lexicality of both
site segments with the binding-site and final-environment lemmas, then
reassembles their append. `lake build NLisp.CBindingWalk` and direct
`tests/NameLowering.lean` elaboration passed; both theorem audits report
`[propext, Quot.sound, Classical.choice]`. These discharge the lambda and let
branches under lower-fuel walk lexicality, but the full dispatcher theorem
and its remaining expression constructors are still open.

## Sequence, ordinary application, and type-app site lexical composition (2026-12-11)

Added `walk_if_sites_lexical_of_branches`,
`walk_ordinary_sites_lexical_of_nodes`, and
`walk_typeApp_sites_lexical_of_function`. The first two reduce their
dispatcher branch to the corresponding `walkMany` call and reuse list-site
lexicality. The ordinary-head case obtains all ten reserved-head exclusions
from `walkOrdinaryHead`; the type-app case reduces to its walked function
subtree. Lean 4.8.0 `lake build NLisp.CBindingWalk` and direct
`tests/NameLowering.lean` elaboration passed, with each theorem's axiom audit
reporting `[propext, Quot.sound, Classical.choice]`. The main `walk` dispatcher
still needs a theorem combining these branch lemmas with the atom, lambda,
let, and match cases.

## Atom site environment lexicality (2026-12-11)

Added `walk_atom_sites_environments_lexical`. For every successful atom walk,
the complete emitted-site list has lexical environments when the caller and
all captured definition environments are lexical. Literal atoms reduce to an
empty site list; the nonliteral singleton case reuses
`walk_atom_site_environment_lexical`. Lean 4.8.0 `lake build
NLisp.CBindingWalk` and direct elaboration of `tests/NameLowering.lean` both
passed, and the `#print axioms` audit reports
`[propext, Quot.sound, Classical.choice]`. `git -c
core.whitespace=cr-at-eol diff --check` passed. This closes the atom branch
under the environment invariant; the main recursive `walk` dispatcher theorem
and whole-program T1 derivation remain open.

## Program-wide site lexicality and global-leaf connection (2026-12-11)

Closed the recursive site-environment invariant for `walk`: the dispatcher
step theorem covers atoms, lambda, let, match, type-app, Nil/None, Some/Cons,
if/begin, and ordinary application; an upper-fuel induction then proves
`walk_sites_environments_lexical` at arbitrary fuel. Composed this through
declarations, program traversal, global construction, and definition scopes
as `references_sites_environments_lexical`. Lean 4.8.0
`lake build NLisp.CBindingWalk` passed.

Added `decodeExprLoweringAgreement.checkedGlobal_of_programSite` in
`NamedDecoder.lean`. Given an accepted whole-program reference result and the
membership of a locally walked atom site in that result, the theorem derives
the atom identifier's lexicality from the program-wide site invariant and
discharges the global leaf's former local caller-environment lexicality
premise. `lake build NLisp.NamedDecoder`, direct elaboration of
`tests/NameLowering.lean`, and `git -c core.whitespace=cr-at-eol diff --check`
passed. Filtered `#print axioms` output confirms the new recursive,
program-wide, and global-leaf theorems depend only on
`[propext, Quot.sound, Classical.choice]`; no project axiom or `sorryAx`
appears in these audited results.
This closes site lexicality and a conditional global-leaf bridge; proving
that every generated-source subwalk site belongs to the whole-program result,
the full recursive `sourceBodyLowered` synthesis, and the remaining T1
transport are still open.

## Head function-body site inclusion (2026-12-11)

Added `walkProgram_head_declaration_sites_mem` and
`walkDeclaration_function_body_sites`, then composed them as
`references_head_function_body_sites_mem`. This proves that every site in the
parameter-extended body walk of the first top-level function declaration is
present in the accepted whole-program `references` result, provided the
global and definition-scope constructions match that result. Lean 4.8.0
`lake build NLisp.CBindingWalk` passed. Axiom audits report `[propext]` for
the first two helper lemmas and `[propext, Quot.sound]` for the composition.

Added `decodeExprLoweringAgreement.checkedGlobal_of_headFunctionAtomBody` in
`NamedDecoder.lean`, which supplies the required site membership automatically
when that whole function body is the atom being checked. `lake build
NLisp.NamedDecoder`, direct `tests/NameLowering.lean` elaboration, and
`git -c core.whitespace=cr-at-eol diff --check` passed. Its axiom audit is
`[propext, Quot.sound, Classical.choice]`. Nested child-site inclusion,
non-head declarations, and complete recursive T1 synthesis remain open.

## Arbitrary function declaration body global-leaf bridge (2026-12-11)

Extended the whole-program site bridge beyond the first declaration. The
position-indexed `ProgramDeclarationOccurrence` carries the declaration's
actual incoming environment, including traversal past value and function
declarations. `references_occurrence_function_body_sites_mem` places every
site from that function's parameter-extended body walk into the accepted
whole-program reference result. Composed this with
`checkedGlobal_of_programSite` as
`decodeExprLoweringAgreement.checkedGlobal_of_functionAtomBody`, which
automatically supplies site membership when the function body is one atom.
Lean 4.8.0 `lake build NLisp.CBindingWalk NLisp.NamedDecoder` passed after
aligning the occurrence walker fuel with the checker walker fuel. Direct
`tests/NameLowering.lean` elaboration passed, and the new theorem's axiom audit
is `[propext, Quot.sound, Classical.choice]`. This covers non-head
whole-function atom bodies, not arbitrary nested child
sites or complete recursive `sourceBodyLowered` synthesis; those remain open.

## `walkMany` subwalk site membership (2026-12-11)

Added `WalkManyOccurrence`, which records the fuel assigned to a particular
list member as the recursive list traversal consumes fuel. Proved
`walkMany_occurrence_sites_mem`: the selected node's successful walk sites are
members of the accepted concatenated `walkMany` result. Also proved
`walkMany_occurrence_of_mem`, which extracts the assigned fuel and successful
subwalk from list membership plus accepted `walkMany`. Lean 4.8.0
`lake build NLisp.CBindingWalk` and direct `tests/NameLowering.lean`
elaboration pass; both new axiom audits report `[propext, Quot.sound]`.
`git -c core.whitespace=cr-at-eol diff --check` passes. These lemmas give
direct membership for children passed through a `walkMany` boundary; lifting
recursively nested syntax across lambda/let/match and completing T1 remain
open.

Extended this to `walk_if_branch_occurrence_sites_mem`: every branch member of
an accepted `if` or `begin` walk has a successful walk at the fuel assigned by
the list traversal, and all of its sites occur in the enclosing result.
Also added `walk_ordinary_child_occurrence_sites_mem` for any head or argument
node of an accepted ordinary application. `lake build NLisp.CBindingWalk`
passed; direct `tests/NameLowering.lean` elaboration and
`git -c core.whitespace=cr-at-eol diff --check` passed. All four new
`#print axioms` results are `[propext, Quot.sound]`.

Added direct child-site membership lemmas for the non-list recursive cases:
`walk_typeApp_function_sites_mem` transfers sites from the walked function,
and `walk_lambda_body_sites_mem` transfers them through the parameter-bound
environment. `lake build NLisp.CBindingWalk`, direct
`tests/NameLowering.lean` elaboration, and `git -c
core.whitespace=cr-at-eol diff --check` passed; both axiom audits report
`[propext, Quot.sound]`.

Added `walk_let_body_sites_mem`, which decomposes an accepted let into its
binding walk, final environment, and body walk, then proves body-site
membership in the outer concatenation. `lake build NLisp.CBindingWalk`, direct
`tests/NameLowering.lean` elaboration, and whitespace checking pass; its axiom
audit reports `[propext, Quot.sound]`.

Added `walk_match_scrutinee_sites_mem`, decomposing a successful match into
scrutinee and case site segments and proving membership for every scrutinee
site. `lake build NLisp.CBindingWalk`, direct `tests/NameLowering.lean`
elaboration, and whitespace checking pass; its axiom audit is
`[propext, Quot.sound]`.

Added `walk_match_case_sites_mem` to expose the aggregate case-walker segment
with the same membership guarantee. The let split theorem now also returns
membership for both initializer-walker and body-walker segments, rather than
only the body segment. Lean build and test elaboration for these latest
extensions pass; direct `tests/NameLowering.lean` elaboration and whitespace
checking pass. The match-case and let split audits report
`[propext, Quot.sound]`.

Added `WalkCasesOccurrence`, indexing an individual pattern-bound case body by
its post-pattern environment and traversal fuel. `walkCases_occurrence_sites_mem`
proves that such a body's sites occur in the case-list result, and
`walk_match_case_body_sites_mem` lifts them into the enclosing match. Lean
4.8.0 `lake build NLisp.CBindingWalk`, direct `tests/NameLowering.lean`
elaboration, and `git -c core.whitespace=cr-at-eol diff --check` pass; both
new axiom audits report `[propext, Quot.sound]`. At that point, a relation
witness was still needed to connect concrete case-body membership to this
indexed occurrence; the next entry records that extraction bridge.

## T1 extract accepted match-case body occurrences (2026-12-11)

Added `walkCases_occurrence_of_body_mem`, which turns membership in
`matchCaseBodyNodes` plus an accepted `walkCases` result into the exact
pattern-bound environment, fuel, and successful local walk for that body.
Its fuel index matches the `walkCases` call actually emitted by `walkMatch`,
including the empty-fuel case. Added
`walk_match_case_body_member_sites_mem` to compose that extraction with the
parent match walk, so callers no longer need to supply a
`WalkCasesOccurrence` witness manually. Lean 4.8.0 `lake build
NLisp.CBindingWalk` and direct elaboration of `tests/NameLowering.lean` pass;
`git -c core.whitespace=cr-at-eol diff --check` passes. Both new theorem
audits report `[propext, Quot.sound]`. This closes the direct case-body
membership-to-parent-site bridge; recursively lifting grandchildren inside
the case body and complete T1 synthesis remain open. No Termux transfer was
performed.

## T1 compose a direct application child under a match case (2026-12-11)

Added `walk_ordinary_child_occurrence_sites_mem_at_fuel`, adapting the
ordinary-application child result to any successful input fuel, and
`walk_match_case_ordinary_child_sites_mem`, which composes that result with
case-body occurrence extraction and the parent match's site inclusion. For
an ordinary application that is itself a listed match-case body, sites from
any selected direct head/argument child now transfer to the enclosing match.
Lean 4.8.0 `lake build NLisp.CBindingWalk`, direct elaboration of
`tests/NameLowering.lean`, and `git -c core.whitespace=cr-at-eol
diff --check` pass. Both theorem audits report `[propext, Quot.sound]`.
At that point, the result handled one ordinary-application edge; the following
entry records recursive path composition and its extension to `type-app`.
Other body constructors and full T1 synthesis remain open. No Termux transfer
was performed.

## T1 compose environment-preserving child paths in match cases (2026-12-11)

Added `WalkChildPath` and `walk_child_path_sites_mem`. By induction on a
finite path, the theorem carries successful assigned-fuel walks and site
inclusion through any number of nested ordinary-application child edges.
Extended the relation with the function edge of `type-app`, backed by
`walk_typeApp_function_occurrence_sites_mem_at_fuel`, and branch edges for
`if`/`begin`, backed by `walk_sequence_branch_occurrence_sites_mem_at_fuel`.
Both helpers extract the assigned-fuel child walk from an accepted parent
walk. Composed all three edge kinds with automatic case-body extraction as
`walk_match_case_child_path_sites_mem`, preserving the post-pattern
environment and lifting endpoint sites into the parent match result. Lean
4.8.0 `lake build NLisp.CBindingWalk`, direct elaboration of
`tests/NameLowering.lean`, and `git -c core.whitespace=cr-at-eol
diff --check` pass. The three new theorem audits report
`[propext, Quot.sound]`. The environment-preserving path relation still
excludes lambda, let, constructor-data payload edges, and nested-match edges;
lambda body has a separate direct case-body composition described below.
Complete T1 synthesis remains open. No Termux transfer was performed.

## T1 lift a lambda case-body body through its bound environment (2026-12-11)

Added `walk_lambda_body_occurrence_sites_mem_at_fuel`, extracting the
parameter-bound environment and body walk from any accepted lambda walk.
Composed it with automatic case-body extraction as
`walk_match_case_lambda_body_member_sites_mem`. The result retains the
pattern-bound case environment, lambda-parameter environment, body fuel, and
the inclusion of body sites in the enclosing accepted match. Lean 4.8.0
`lake build NLisp.CBindingWalk`, direct elaboration of
`tests/NameLowering.lean`, and `git -c core.whitespace=cr-at-eol
diff --check` pass; both new axiom audits report `[propext, Quot.sound]`.
This adds one environment-changing lambda edge; arbitrary paths that combine
lambda with ordinary or special-form edges and let-body environment changes
remain open. Nested match and full T1 synthesis also remain open. No Termux
transfer was performed.

## T1 arbitrary-node checked floating-point leaf (2026-12-11)

Added `ExpansionLowering.checkExpr_float_shape`, recovering an annotated atom
from any node accepted for a typed float literal. Added
`decodeExprLoweringAgreement.checkedFloatNode_of_checkedDecode`, which
combines that checker inversion with the exact `decodeExprChecked` result and
the existing decoder-aware Float agreement. This preserves the Lean 4.8
limitation that Float BEq cannot establish Float equality: the checker result
alone is never used to infer the decoded value. Both module builds and direct
elaboration of the ExpansionLowering and NameLowering tests passed. The new
theorems' audits report `[propext, Quot.sound, Classical.choice]`. The API
regression is value-generic; a concrete floating-point certificate fixture,
other atom wrappers, full T1, and `sourceBodyLowered` remain open. No Termux
transfer was performed.

## T1 lift a let body in a match case through its final environment (2026-12-11)

Added `walk_let_body_occurrence_sites_mem_at_fuel`, which adapts the existing
let decomposition to arbitrary accepted parent fuel and returns both the
initializer traversal and the final parallel-let environment with its body
walk. Composed this with case-body extraction as
`walk_match_case_let_body_member_sites_mem`, carrying the final environment,
body fuel, and parent-match site inclusion. Lean 4.8.0 `lake build
NLisp.CBindingWalk`, direct elaboration of `tests/NameLowering.lean`, and
`git -c core.whitespace=cr-at-eol diff --check` pass. Both new theorem audits
report `[propext, Quot.sound]`. This covers a let body directly inside a
listed case body; recursively composing let with other child paths and
extracting individual initializer occurrences were still open at that point.
The next entry records the initializer extraction bridge. No Termux transfer
was performed.

## T1 extract let initializer occurrences in match cases (2026-12-11)

Added `WalkBindingsOccurrence` and generalized
`walkBindings_occurrence_of_value_mem` to any accepted binding-walk fuel. For
each node listed by `bindingValueNodes`, it returns the walk fuel, successful
initializer walk in the original parallel-let environment, and site inclusion
in the binding traversal result. Added
`walk_match_case_let_initializer_member_sites_mem` to compose this with the
let and case-body decompositions, lifting a selected initializer's sites into
the enclosing accepted match. Added
`walk_match_case_let_initializer_child_path_sites_mem` to lift an endpoint
inside the initializer along the environment-preserving ordinary-app,
`type-app`, and `if`/`begin` path relation. Lean 4.8.0 `lake build
NLisp.CBindingWalk`,
direct `tests/NameLowering.lean` elaboration, and `git -c
 core.whitespace=cr-at-eol diff --check` pass. All three new theorem audits report
`[propext, Quot.sound]`. This closes initializer occurrence extraction for a
let directly used as a listed case body; arbitrary surrounding syntax paths,
nested match, and full T1 synthesis remain open. Added a concrete one-binding
parallel-let regression in `tests/NameLowering.lean`; direct elaboration
passes. No Termux transfer was performed.

## T1 compose a match-case path with global decoder agreement (2026-12-11)

Added `decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCasePathAtom`
in `NLisp/NamedDecoder.lean`. When a function declaration body is itself a
match, this theorem takes a case-body membership and a `WalkChildPath` ending
at a nonliteral global atom. It derives the endpoint site from the atom walk,
transports membership through the match and whole-program references, and
constructs the existing global decoder/lowering agreement. Lean 4.8.0 `lake
build NLisp.NamedDecoder`, direct `tests/NameLowering.lean` elaboration, and
`git -c core.whitespace=cr-at-eol diff --check` pass. The axiom audit is
`[propext, Quot.sound, Classical.choice]`, inherited through the existing
program/reference and decoder infrastructure. The theorem requires the
function body itself to be the match; surrounding function-body syntax,
environment-changing paths, broader recursive synthesis, and full T1 remain
open. No Termux transfer was performed.

## T1 lift a lambda case-body global atom into decoder agreement (2026-12-11)

Added `decodeExprLoweringAgreement.checkedGlobal_of_functionBodySite` as a
reusable bridge from any walked global atom site in a checked function body to
the whole-program reference result. Composed it in
`checkedGlobal_of_functionMatchCaseLambdaAtom`: when a match case body is a
lambda whose body is the global atom, the theorem carries the pattern-bound
environment and lambda-parameter environment, obtains the atom site, and
derives global decoder/lowering agreement. Lean 4.8.0 `lake build
NLisp.NamedDecoder`, direct `tests/NameLowering.lean` elaboration, and
`git -c core.whitespace=cr-at-eol diff --check` pass. Both new theorem audits
report `[propext, Quot.sound, Classical.choice]`, inherited from the existing
program/reference and decoder infrastructure. Arbitrary deeper paths through
lambda bodies, a match case whose lambda body contains further syntax, and
full T1 synthesis remain open. No Termux transfer was performed.

## T1 lift a let-initializer path global atom into decoder agreement (2026-12-11)

Added `decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetInitializerPathAtom`.
For a function whose complete body is a match, it composes the let-initializer
path/site inclusion theorem with accepted whole-program reference sites and
the checked global-atom decoder agreement. The initializer remains in the
match-case environment, matching parallel-let semantics. Lean 4.8.0
`lake build NLisp.NamedDecoder`, direct elaboration of
`tests/NameLowering.lean`, and `git -c core.whitespace=cr-at-eol diff --check`
pass. The axiom audit reports `[propext, Quot.sound, Classical.choice]`,
inherited from existing reference-walk and decoder infrastructure. The result
still requires the function body itself to be the match and only composes an
environment-preserving path inside the initializer; arbitrary function-body
contexts, let-body environment changes, nested matches, and complete T1
synthesis remain open. No Termux transfer was performed.

## T1 function-body child paths with independent checker/reference fuel (2026-12-11)

Generalized `checkedGlobal_of_functionBodySite` so its type-checker fuel and
whole-program reference fuel are independent. Added
`decodeExprLoweringAgreement.checkedGlobal_of_functionBodyChildPathAtom`,
which composes any `WalkChildPath` from a function body's root to a
nonliteral global atom with the accepted function occurrence and whole-program
reference sites. This broadens the reusable path bridge beyond function bodies
whose root is itself a match. Lean 4.8.0 `lake build NLisp.NamedDecoder` passes;
direct `tests/NameLowering.lean` elaboration and
`git -c core.whitespace=cr-at-eol diff --check` pass. The theorem's axiom
audit reports `[propext, Quot.sound, Classical.choice]`, inherited from the
reference walk and decoder agreement infrastructure. The proof reuses the
existing program-site and reference lexicality results; full binder-changing
paths, recursive synthesis for all syntax forms, and complete T1 remain open.
No Termux transfer was performed.

## Shared-certificate verification suite and benchmark smoke run (2026-12-11)

The full Lean library rebuilt successfully across 87 targets. The registered
`lean_proof_sharing_` CTest selection then passed 25/25, covering interface
necessity, compressed certificates, shared DAGs, certificate size and cost,
generated binder families, abstract copier transport, and negative cases.
`benchmark_certificate_metrics` passed 1/1. These results validate the
proof-sharing test suite and benchmark metric parser, not end-to-end poly
generation. A live `macros` benchmark smoke run recorded tree-certificate
generation at 86.645890 s, sampled peak RSS 830,808,064 bytes, 234,746
certificate bytes, and 27 checker steps. The run did not reach the remaining
verification/format rows and was interrupted after the benchmark runner became
unobservable in the command session; the CSV therefore is partial and must not
be reported as a completed comparative benchmark. The separate `poly_bridge.py`
attempt failed with a status-137 generated module and a 180-second timeout on
`math_macros`, as recorded above. Termux verification remains deferred.

Follow-up with `factorial` produced three complete tree-v1 measurements before
the independent-verification process became unobservable: no-certificate run
0.013774 s; certificate generation 31.025642 s (sampled RSS 792,543,232 bytes,
91,016 bytes, one certificate node); verification with re-execution 30.117457
s (sampled RSS 792,481,792 bytes). The command session had no visible process
while the CSV stopped before independent verification, and it was stopped.
This remains partial timing data. Results are retained in the ignored build
directory for diagnosis.

## Factorial tree-vs-shared certificate size comparison (2026-12-11)

Generated and checked the shared-DAG certificate for the same factorial
source/environment used by the completed tree-v1 generation. The harness
metric reader reports 91,016 bytes and one checker step for tree-v1 versus
95,084 bytes and three DAG entries/checker steps for shared-dag-v1. This small
no-macro input is a control case: the shared format is 4,068 bytes (about
4.47%) larger because its table/metadata overhead outweighs reuse. Both
generated certificates passed their normal verifier path. The C/Python
`independent_certificate` control-flow test also passed 1/1; it checks that
independent replay does not invoke the C exporter and rejects source/body
mismatches before the kernel check. This gives a verified format-size
comparison, but no independent-verifier timing; the earlier measurement runs
remain partial.

## Macro example tree-vs-shared certificate comparison (2026-12-11)

Generated and normally checked a shared-DAG certificate for
`examples/macros.nlisp` in the same environment as the retained tree-v1
certificate. The source has five macro trace steps. Tree-v1 measured 234,746
certificate bytes and 27 tree checker nodes. Shared-dag-v1 measured 228,991
bytes (5,755 bytes / 2.45% smaller) and 39 DAG entries/checker steps, including
four shared-rule dependency records. The proof body shrank from 494,000 to
447,896 bits. This is an actual macro-containing size comparison, but its
checker-step count is higher; the cost model's per-entry work and independent
verifier timing were not measured in this run. Both formats passed their
normal verifier path.

## Reject whole-body executable-lowering reduction for the poly bridge (2026-12-11)

Tried replacing generated `sourceBodyLowered` simplification with a reflexive
success proof for `ExecutableLowering.lowerFuel` followed by
`lowerFuel_success_spec`. This is not viable for current generated bodies:
`polymorphism.nlisp` ended with status 137 while checking
`sourceBodyFuelSuccess1`, and `option.nlisp` hit Lean's deep-recursion/stack
limit at `sourceBodyLowered0`. Raising generated `maxRecDepth` from 4096 to
8192 changed the failure into a stack-space failure, so the setting was
restored. The generator source was restored to its prior proof strategy. The
`poly_bridge.py` suite also reported a status-137 failure in an earlier
generated module and a 180-second timeout on `math_macros`; the suite is not
passing. These results rule out normalizing the full decoded body as one
reduction and reinforce the need for recursive checker-to-decoder/lowering
composition or chunked proof generation.

## Full Lean library rebuild and local-variable leaf boundary (2026-12-11)

The full `.tools/lean-4.8.0/bin/lake build NLisp` completed successfully
across all 87 targets after the checked leaf APIs and parser-row work. This
confirms the current formal library, including proof-sharing, shared-DAG cost,
generated-family, and `NamedDecoder` modules, compiles together. It does not
verify direct regression/axiom-audit files, CTest integration, Python bridges,
benchmark execution, or Termux execution. An attempted arbitrary-node
local-variable wrapper was not retained: checker inversion identifies the
selected local identity, but decoder inversion must additionally exclude the
primitive fallback before that identity can be equated with the decoded local
identity. The existing checked local-variable wrapper remains restricted to
the exact decoder result for an atom. Complete recursive checker-to-decoder
agreement and generated `sourceBodyLowered` remain open.

## T1 checker-driven `.some` node composition (2026-12-11)

Added `decodeExprLoweringAgreement.checkedSomeNode`. From successful checking
of an arbitrary outer `.some` expression node and a recursive agreement
builder for any accepted value child, it recovers the exact head, type node,
and value node, obtains the typed annotation and child-check evidence, and
builds the parent decoder/lowering agreement. `lake build NLisp.NamedDecoder`
and direct elaboration of `tests/NameLowering.lean` passed. The test file audits
the theorem at `[propext, Quot.sound, Classical.choice]`, inherited from the
existing agreement/checker infrastructure. This is one checker-driven
recursive constructor bridge; it does not yet provide recursive child builders
for all expression forms or resolve the `sourceBodyLowered` poly-certificate
failure. No Termux transfer was performed.

## T1 checker-driven conditional node composition (2026-12-11)

Added `ExpansionLowering.checkExpr_ifThenElse_shape` to recover the exact
condition/then/else source nodes and their successful child checks from an
arbitrary outer node accepted as a typed conditional. `NamedDecoder` now
composes this inversion with `checkedIfThenElse`, yielding
`decodeExprLoweringAgreement.checkedIfThenElseNode` from recursive agreement
builders for the three accepted children. The concrete typed-if shape
regression and the general composition regression elaborate; `lake build
NLisp.NamedDecoder`, direct elaboration of `tests/NameLowering.lean`, and direct
elaboration of `tests/ExpansionLowering.lean` passed. The composition theorem's
axioms are `[propext, Quot.sound, Classical.choice]`, inherited from current
checker/agreement infrastructure. Other recursive constructors still need
their own arbitrary-node inversions and proof-builder composition; this does
not resolve `sourceBodyLowered` or complete T1. No Termux transfer was
performed.

## T1 checker-driven application node composition (2026-12-11)

Added `ExpansionLowering.checkExpr_application_shape`, which recovers the
application head, arbitrary-length argument node list, generic-dispatch tag,
and both checker premises from any accepted outer node. Added
`decodeExprLoweringAgreement.checkedApplicationNode` to feed that result to
the existing application agreement constructor and recursive function/list
builders. The regression exercises a concrete zero-argument application and
the arbitrary-node composition interface. `lake build NLisp.ExpansionLowering`,
`lake build NLisp.NamedDecoder`, and direct elaboration of both
`tests/ExpansionLowering.lean` and `tests/NameLowering.lean` passed. The new
shape and composition theorem audits report `[propext, Quot.sound,
Classical.choice]`, inherited from current equality/checker infrastructure.
This covers application nodes but still relies on recursive child builders;
it does not provide the complete expression dispatcher or close the generated
poly bridge. No Termux transfer was performed.

## T1 checker-driven typed `Cons` node composition (2026-12-11)

Added `ExpansionLowering.checkExpr_cons_shape`, recovering an arbitrary
accepted `Cons` node's tag, type annotation, head/tail nodes, type-reader
result, and both recursive checks. Added
`decodeExprLoweringAgreement.checkedConsNode`, which composes those facts with
the existing constructor proof and child agreement builders. A concrete
`Cons Integer 1 (Nil Integer)` fixture checks annotation and both children;
the NameLowering regression also verifies parent composition from recursive
child builders. `lake build NLisp.ExpansionLowering`, `lake build
NLisp.NamedDecoder`, and direct elaboration of `tests/ExpansionLowering.lean`
and `tests/NameLowering.lean` passed. Both theorem audits report
`[propext, Quot.sound, Classical.choice]`, inherited from existing checker and
lowering infrastructure. This adds a third arbitrary-node recursive form but
does not synthesize the per-expression recursive dispatcher or close
`sourceBodyLowered`. No Termux transfer was performed.

## T1 checker-driven `begin` node composition (2026-12-11)

Added `ExpansionLowering.checkExpr_begin_shape`, which recovers the first
expression node and arbitrary remaining node list from an accepted `begin`
check, along with both recursive checker results. Added
`decodeExprLoweringAgreement.checkedBeginNode`, composing the existing first
child and expression-list agreement builders. A concrete `(begin true false)`
fixture checks the child-list fuel and ordering; the NamedDecoder regression
supplies recursive child/list builders and verifies the parent agreement.
`lake build NLisp.ExpansionLowering`, `lake build NLisp.NamedDecoder`, and
direct elaboration of both lowering test files passed. The new theorem audits
report `[propext, Quot.sound, Classical.choice]` via existing checker and
lowering infrastructure. This still requires externally supplied recursive
builders and does not close full T1 or the generated poly bridge. No Termux
transfer was performed.

## T1 checker-driven `Nil` and `None` leaf composition (2026-12-11)

Added arbitrary-node checker inversions `checkExpr_nil_shape` and
`checkExpr_none_shape`, recovering the exact two-node list, classifier tag,
and successful type annotation read. `checkedNilNode` and `checkedNoneNode`
compose those facts with the existing decoder/lowering leaf agreements and
require no recursive child builder. Concrete typed fixtures cover both forms.
`lake build NLisp.ExpansionLowering`, `lake build NLisp.NamedDecoder`, and
direct elaboration of `tests/ExpansionLowering.lean` and
`tests/NameLowering.lean` passed. Axiom audits for all four theorems report
`[propext, Quot.sound, Classical.choice]` inherited from checker/type-reader
infrastructure. These provide leaf cases for a future dispatcher but do not
yet synthesize arbitrary atom agreements or complete whole-expression T1.
No Termux transfer was performed.

## T1 checker-driven lambda composition with binder extraction (2026-12-11)

Added `checkExpr_lambda_shape`, which inverts a successful lambda check on an
arbitrary node into either the primitive-atom case or the ordinary lambda
syntax case. The ordinary case returns the parsed parameter IDs/types, result
type, type-vector agreement, and body check under the exact parsed binder
environment. `decodeExprLoweringAgreement.checkedLambdaNode` composes the
ordinary case with the existing lambda lowering theorem and a body agreement
builder under those IDs; it delegates the primitive atom case to a separate
primitive agreement builder, preserving the checker's real dual representation.
The concrete lambda shape regression, the binder-aware parent composition
regression, both module builds, and direct `NameLowering` and
`ExpansionLowering` elaboration passed. Axiom audits report
`[propext, Quot.sound, Classical.choice]` for both new theorems. This does not
yet synthesize arbitrary primitive or body builders, nor complete T1 or the
generated poly bridge. No Termux transfer was performed.

## T1 arbitrary-node checked integer leaf (2026-12-11)

Added `ExpansionLowering.checkExpr_int_shape`, proving that a successful
integer check for an arbitrary node recovers an annotated atom; list dispatch
has no integer constructor. Added
`decodeExprLoweringAgreement.checkedIntNode_of_checkedDecode`, which combines
that inversion, the exact `decodeExprChecked` output, and the existing checked
integer agreement. This removes the need for callers to pass the source atom
shape or unfold the atom decoder. A concrete `"12"` regression passes, both
focused module builds and both direct test elaborations passed, and the new
theorem audits report `[propext, Quot.sound, Classical.choice]`. The checked
decoder result remains necessary because checker acceptance alone cannot
resolve the ordered decoder's keyword/string/character/float/primitive
precedence for arbitrary atom spellings. Float and other literal node wrappers
remain to be added; full T1 and `sourceBodyLowered` are still open. No Termux
transfer was performed.

## T1 arbitrary-node checked string and character leaves (2026-12-11)

Added `checkExpr_string_shape` and `checkExpr_character_shape` to recover
annotated atoms from any successful checker result for a string or character.
Added arbitrary-node decoder wrappers
`checkedStringNode_of_checkedDecode` and
`checkedCharacterNode_of_checkedDecode`, which preserve exact checked-decoder
results while reusing the established atom-level lowering proofs. Both module
builds and direct elaboration of both lowering test files passed. Axiom audits
report `[propext, Quot.sound, Classical.choice]` for the new shape and
composition theorems. The regressions verify the generic checked-decoder API;
concrete string/character certificates, full T1, and `sourceBodyLowered` remain
open. Bool/unit arbitrary-node wrappers are recorded immediately below. No
Termux transfer was performed.

## T1 arbitrary-node bool and unit leaves (2026-12-11)

Added `checkExpr_bool_shape` and `checkExpr_unit_shape`, recovering the exact
annotated atom for successful bool/unit checks on arbitrary nodes. Their
`checkedBoolNode` and `checkedUnitNode` compositions reuse the existing
keyword-specific agreements, so they need no separate checked-decoder
premise. Concrete `true` and `unit` regressions pass; both module builds and
direct elaboration of both lowering test files passed. The shape and agreement
theorems audit to `[propext, Quot.sound, Classical.choice]`. Bool/unit now join
the checker-driven leaf API; string/character still have generic decoder
wrappers without concrete spelling fixtures. Full T1 and `sourceBodyLowered`
remain open. No Termux transfer was performed.

## Locate the remaining recursive lowering proof boundary (2026-12-11)

Audited the current `decodeExprLoweringAgreement` API after the generated
certificate failure. Forward constructors already cover application,
`some`, `if`, `cons`, `begin`, `nil`, `none`, lambda, parallel let, and both
match forms; `decodeExprsLoweringAgreement.ofChecked` already supplies the
fuel-recursive list case once a per-expression builder exists. This rules out
the need to redo those individual lowering proofs. The missing bridge is an
automatic expression-level dispatcher that consumes recursive checker
success and a leaf builder, then applies these existing constructors. Atom
leaves still need careful handling: decoder precedence distinguishes
keywords, literals, globals, primitives, and locals, while float equality
cannot be inferred from `BEq` alone. The isolated identity-body tactic
prototype is not such a general dispatcher. The next implementation target
is therefore the decoder-aware atom leaf API plus a fuel-recursive
expression-level dispatcher, followed by generator integration. No Termux
transfer was performed.

## T1 checked-decoder wrappers for local and numeric atom leaves (2026-12-11)

Added `decodeExprLoweringAgreement.checkedLocalVariable_of_checkedDecode`,
which projects the unchecked decoder result from `decodeExprChecked_spec`
before invoking the local-variable agreement proof. Added corresponding
`checkedInt_of_checkedDecode` and `checkedFloat_of_checkedDecode` wrappers;
the float version takes the exact checked-decoder result and does not infer
Float equality from the checker’s Boolean comparison. `lake build
NLisp.NamedDecoder` and direct Lean 4.8.0 elaboration of
`tests/NameLowering.lean` pass, including a checked integer-literal regression
checked string-literal regression, and axiom audits for the local, integer,
string, character, and float wrappers. The audits contain only the existing
standard dependencies `[propext, Quot.sound, Classical.choice]`. This extends
five atom leaf entry points but does not yet classify every atom case or
derive a recursive agreement for complete source bodies; `poly_bridge`
remains open. No Termux transfer was performed.

## T1 expose checker head classification for recursive composition (2026-12-11)

Made the internal `checkExprListStep` dispatcher available to supporting
proofs and added checker-success inversions for the head tags of application,
`if`, `some`, `cons`, `begin`, lambda, parallel let, both match forms, `nil`,
and `none`. Added `checkExpr_some_shape`, which starts from an arbitrary
checked node and recovers its exact three-node `.some` form, tag, annotation
read, and checked value child. The direct `ExpansionLowering.lean` regression
confirms this on a concrete `.some Integer 0` form and audits all the new tag
inversions plus the shape theorem; their axiom sets are the inherited standard
`[propext, Quot.sound, Classical.choice]`. `lake build
NLisp.ExpansionLowering`, `lake build NLisp.NamedDecoder`, and direct
elaboration of `tests/ExpansionLowering.lean` pass. This supplies one generic
node-shape inversion and dispatcher tags, but the whole-expression recursive
agreement dispatcher and `poly_bridge` are still open. No Termux transfer was
performed.

## T1 compose a let-body environment with a child path (2026-12-11)

Added `walk_match_case_let_body_child_path_sites_mem`. It composes the
match-case inclusion with the environment produced by the parallel-let
bindings, then follows an environment-preserving `WalkChildPath` inside the
let body. Composed it in
`decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetBodyPathAtom`
to carry a nonliteral global atom to whole-program reference membership and
decoder/lowering agreement. Lean 4.8.0 builds of `NLisp.CBindingWalk` and
`NLisp.NamedDecoder`, direct `tests/NameLowering.lean` elaboration, and
`git -c core.whitespace=cr-at-eol diff --check` pass. The theorem axiom audit
reports `[propext, Quot.sound, Classical.choice]`, inherited from reference
walk and decoder infrastructure. This covers one parallel-let environment
extension followed by child paths; nested environment changes and complete T1
synthesis remain open. No Termux transfer was performed.

## T1 compose a lambda binder edge with a body child path (2026-12-11)

Added `walk_match_case_lambda_child_path_sites_mem` to combine the match-case
site inclusion with the lambda parameter-extended environment and an
environment-preserving `WalkChildPath` inside the lambda body. Composed it in
`decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLambdaPathAtom`,
which carries a nonliteral global atom site through the lambda body and into
whole-program references. Lean 4.8.0 builds of `NLisp.CBindingWalk` and
`NLisp.NamedDecoder`, direct `tests/NameLowering.lean` elaboration, and
`git -c core.whitespace=cr-at-eol diff --check` pass. The theorem audit is
`[propext, Quot.sound, Classical.choice]`, inherited from the program reference
and decoder infrastructure. This covers one binder extension followed by
environment-preserving paths; nested binder changes, general recursive path
composition, and complete T1 remain open. No Termux transfer was performed.

## T1 compose a lambda binder inside a let initializer (2026-12-11)

Added `walk_match_case_let_initializer_lambda_child_path_sites_mem`, which
selects an initializer of a parallel let in a match case, enters its lambda
body under the parameter-extended environment, and composes an
environment-preserving child path into the enclosing match's sites. Added
`decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetLambdaInitializerPathAtom`
to carry a nonliteral global atom reached this way to accepted program
references and decoder/lowering agreement. Lean 4.8.0 builds of
`NLisp.CBindingWalk` and `NLisp.NamedDecoder`, direct
`tests/NameLowering.lean` elaboration, and
`git -c core.whitespace=cr-at-eol diff --check` pass. Its axiom audit reports
`[propext, Quot.sound, Classical.choice]`, inherited from reference-walk and
decoder infrastructure. This composes one lambda binder inside a let
initializer; nested let/lambda changes, arbitrary recursive composition, and
complete T1 remain open. No Termux transfer was performed.

## T2 characterize observation-only checker sufficiency (2026-12-11)

Added `ObservationConsistent` and
`observation_checker_exists_iff_consistent` in
`NLisp/ProofSharing/InterfaceNecessity.lean`. For any request type, observation
function, and validity judgment, an observation-only sound-and-complete
Boolean checker exists exactly when validity is constant on every observation
fiber. The reverse direction uses classical choice to select one request per
fiber, so this is an extensional existence result rather than an executable
checker. Added `indistinguishable_valid_invalid_implies_not_consistent`, an
axiom-free corollary used to interpret each existing field-omission pair as a
local failure of this criterion. `.tools/lean-4.8.0/bin/lake build
NLisp.ProofSharing.InterfaceNecessity` and direct elaboration of
`tests/ProofSharing/Necessity.lean` pass. The exact characterization audits to
`[Classical.choice, propext, Quot.sound]`; the pair-implies-inconsistency
corollary is axiom-free. This gives a general criterion for fixed observation
models, but it does not identify a complete template/environment observation
or prove the proposed BindingInterface is sufficient or inclusion-minimal.

## T1 compose lambda and parallel-let environment changes (2026-12-11)

Added `walk_match_case_let_initializer_lambda_let_body_child_path_sites_mem`.
It carries a selected let initializer into its lambda body under the
parameter-extended environment, decomposes an inner parallel let, and follows
a child path in that inner let's final environment while preserving inclusion
in the enclosing match's sites. Composed it in
`decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetLambdaInnerLetBodyPathAtom`
to derive the checked global decoder/lowering agreement from whole-program
references. Lean 4.8.0 builds of `NLisp.CBindingWalk` and
`NLisp.NamedDecoder`, direct `tests/NameLowering.lean` elaboration, and
`git -c core.whitespace=cr-at-eol diff --check` pass. The theorem audit reports
`[propext, Quot.sound, Classical.choice]`, inherited from reference and
decoder infrastructure. This composes a lambda and an inner parallel-let
environment change; unbounded recursive binder-path composition and complete
T1 remain open. No Termux transfer was performed.

## T2 connect composition-boundary necessity to the observation criterion (2026-12-11)

Added `trans_boundary_not_observation_consistent` and
`trans_boundary_checker_criterion_false` to
`NLisp/ProofSharing/InterfaceNecessity.lean`. The existing production
certificate witness has two individually accepted reflexive children; its
trans composition fails when the boundary atom token differs. Erasing token
identity makes the valid and invalid requests observationally equal. The new
results explicitly derive failure of observation consistency and then use the
general iff theorem to rule out any sound-and-complete checker over that fixed
observation. `lake build NLisp.ProofSharing.InterfaceNecessity` and direct
`tests/ProofSharing/Necessity.lean` elaboration pass. The consistency
counterexample is axiom-free; the checker-existence corollary audits to
`[propext, Quot.sound, Classical.choice]` through the existing tree equality
and general characterization. This classifies one concrete composition
boundary omission, not the complete interface model or its minimality.
Termux transfer remains deferred.

## T1 captured-hole transport through registered macro-call copying (2026-12-11)

Added the mutual structural theorem
`copierCopyTree_empty_renames_holes_macroAware_output` and the actual copier
bridge `copyWithMacros_abstract_external_holes_macroaware_instantiates_of_success`
in `NLisp/ProofSharing/AbstractCopierTransport.lean`. Under
`MacroAwareCopyTreeSafe`, ordinary lists and registered, non-substituted macro
calls share one structural copy relation; a successful C copier run with no
rename environment therefore agrees with the abstract captured-hole copy
after instantiation. The Abstraction regression uses an actual registered
`m` call with `x` captured as an external slot, verifies successful production
copy at fuel 3, and checks the abstract result. The focused module build and
direct test-file elaboration pass; the new theorem audits to
`[propext, Quot.sound]`, inherited from the existing copier/tree equality
infrastructure, and `git -c core.whitespace=cr-at-eol diff --check` passes.
This assumes an already successful copy and does not prove macro expansion
inside the call, generated-binder transport, special-form copying, or general
derivation composition. Termux transfer remains deferred.

The checker boundary is now composed as well. Added
`checkStep_success_macroaware_abstract_output`: given a successful production
`ExpansionCertificate.checkStep`, its exact matcher result, and the
macro-aware recursive safety witness, the theorem returns selected rule
membership, the exact instantiated abstract copy output, and unchanged fresh
counter. `.tools/lean-4.8.0/bin/lake build
NLisp.ProofSharing.AbstractCopierTransport` passes. The direct Abstraction
test includes an axiom audit for this checker bridge; its dependency list
inherits `[propext, Quot.sound]`. This remains conditional on the accepted
concrete step and only covers the specified macro-aware copier grammar. It is
not yet an acceptance-preservation theorem across arbitrary compatible
binding/rule environments, nor a whole-derivation result.

Finally, `expands_checkStep_success_macroaware_abstract_output` applies the
existing `ExpansionCertificate.checkStep_sound` result and returns an actual
`CExpansion.Expands` step ending at the abstract output realization. The
focused Abstraction source test now audits this theorem as well. This closes
the checker-to-semantic endpoint for one already accepted, binder-free
macro-aware copy step; no claim is made about complete multi-step transport,
generated binder freshness, or typing preservation.

## T1 lift generated let references through nested body paths (2026-12-11)

Added `CopierLetCopyEvidence.body_path_reference_realizes_generated` to
`NLisp/ProofSharing/ReferenceTree.lean`. Given successful let-copy evidence,
a checked binding schedule, source binding rows, and a reference-safe body,
the theorem follows any `treeAtPath` occurrence and proves that the copied
path points to the exact generated identity allocated for its selected
binder, including that its relative offset is below the checked schedule's
total advance. This generalizes the earlier atom-only body result to arbitrarily
nested ordinary lists. Added its axiom audit to the focused test. The existing
nested match-pattern regression follows path `[0, 0]` and now asserts the
copied-body path result instead of leaving that derived fact unused.
`.tools/lean-4.8.0/bin/lake build NLisp.ProofSharing.ReferenceTree`, direct
Lean 4.8.0 elaboration of `tests/ProofSharing/ReferenceTree.lean`, and
CRLF-aware diff checking pass. The theorem audit is
`[propext, Quot.sound, Classical.choice]`, inherited from existing
copier/token-equality infrastructure. Recursive extraction from the full
typed source interface and whole-derivation T1 transport remain open.

## T1 compose a unary typed reader with variable-role resolution (2026-12-11)

Added `readTyped_not_variable_has_abstract_role` in
`NLisp/ProofSharing/TypedReaderPaths.lean`. For an accepted `not` read over a
boolean variable atom, it proves that the AST collector emits the variable
occurrence at path `[1]`, the inner atom reader returns the selected variable,
the scope's `bindingId` is the C name entry's concrete identity, the C tree
selects the same atom at `[1]`, and `abstractAtom` assigns the supplied
abstract binding role under explicit identity-realization agreement. The
focused source test now prints its axiom dependencies.
`lake build NLisp.ProofSharing.TypedReaderPaths`, direct Lean 4.8.0
elaboration of `tests/ProofSharing/TypedReaderPaths.lean`, and CRLF-aware diff
checking pass. The audit is `[propext, Quot.sound, Classical.choice]` via the
existing reader and name-resolution bridge. This composes the unary `not`
constructor with a variable leaf only; broad recursive source alignment,
generated binders, automatic `coversResolved`, and complete T1 transport
remain open.

## T1 connect the addition left operand to its abstract role (2026-12-11)

Added `readTyped_add_left_variable_has_abstract_role` and
`readTyped_add_right_variable_has_abstract_role` to
`NLisp/ProofSharing/TypedReaderPaths.lean`. From an accepted typed addition
with a variable at either operand, they combine addition-reader inversion,
the corresponding concrete C argument paths `[1]` and `[2]`, name-entry
identity selection, and abstract-role realization. They prove typed
occurrence paths `[0, 1]` and `[1]`, respectively. `lake build
NLisp.ProofSharing.TypedReaderPaths`, direct
elaboration of `tests/ProofSharing/TypedReaderPaths.lean`, the theorem's axiom
audit, and CRLF-aware diff checking pass. The audit is
`[propext, Quot.sound, Classical.choice]`, inherited from reader and
name-resolution evidence. Recursive alignment of arbitrary typed-expression
descendants to source subtrees remains open.

## T1 compose the nested to-float/addition variable paths (2026-12-11)

Added left and right versions of
`readTyped_toFloat_add_*_variable_has_abstract_role`. They compose both
reader inversions through a nested source form: the left variable occurrence
at typed path `[1,0,1]` maps to C path `[1,1]`, and the right occurrence at
typed path `[1,1]` maps to C path `[1,2]`. Both conclusions include the
selected C name-entry identity and abstract role under the existing
realization agreement. The module build, direct test-file elaboration,
axiom audits, and CRLF-aware diff check pass; the audit for each new theorem
is `[propext, Quot.sound, Classical.choice]` inherited from current reader
and name-resolution infrastructure. Arbitrary recursive path generation,
other reader forms, and full T1 extraction remain open.

## T1 decompose typed conditional occurrences into source branches (2026-12-11)

Added `collectTypedConditional_occurrence_paths_align_source`. For any
occurrence in a typed `.ite`, it determines whether the occurrence is in the
condition, then branch, or else branch; returns the typed child prefix and
remaining suffix; and proves that the corresponding concrete C child path
selects the same subtree. Added a source-tree regression for a variable in
the then branch under a nonempty incoming AST prefix `[4]`. The theorem now
returns paths as `basePath ++ childIndex ++ suffix`, so it composes with an
enclosing typed reader. Lean 4.8.0 module build, direct test-file elaboration,
axiom audit, and CRLF-aware diff checking pass; this structural theorem has
axioms `[propext]`. It does not yet invert successful `readTypedOutput` for
`if` or connect all branch occurrences to resolved abstract roles.

## T1 lift conditional occurrence paths to a containing C tree (2026-12-11)

Added `collectTypedConditional_occurrence_paths_align_source_at`, which
composes the conditional-local result with a selected path from an arbitrary
C root. The regression places the conditional at root path `[1]` and retains
typed AST prefix `[4]`; its then-variable maps to root C path `[1,2]` (plus
any descendant suffix). The `TypedReaderPaths` module build, direct source
test, axiom audit, and CRLF-aware diff check pass. The new lifting theorem
inherits `[propext, Classical.choice, Quot.sound]` from the tree-path
composition library. `readTypedOutput` success inversion and binding-role
resolution for all three conditional branches remain open.

## T1 invert successful typed conditional reads (2026-12-11)

Added `readTypedOutput_if_dispatch` and `readTypedOutput_if_success_inv` in
`NLisp/ProofSharing/TypedReaderPaths.lean`. The dispatch equation is exposed
for the concrete `if` head, and the success inversion derives the exact
condition, then-branch, and else-branch reader results from a successful
`.ite` result. This avoids unfolding the mutual reader's full equation during
the proof. `.tools/lean-4.8.0/bin/lake build
NLisp.ProofSharing.TypedReaderPaths` passes. The theorem's axiom audit in the
Lean build reports `[Quot.sound, propext, Classical.choice]`, inherited from
the current typed-reader infrastructure. A focused test-file axiom audit was
added, but direct elaboration of the large existing test file was killed with
status 137 under current memory pressure; the test-level audit and regression
are therefore not claimed as passing. Connecting all three conditional
branches to resolved abstract roles, general recursive path synthesis, and
whole-derivation T1 remain open. Termux transfer remains deferred.

## T1 prefix equivariance for typed occurrence collection (2026-12-11)

Added `collectTypedVariableOccurrences_prefix` in
`NLisp/ProofSharing/TypedReaderPaths.lean`. For every typed expression and
every pair of path prefixes, collecting below the combined prefix equals
mapping the shorter-prefix occurrences while prepending the additional path
prefix to each occurrence. Scope, type, and variable value are preserved. The
module build and direct test-file elaboration passed; the audit reports only
`[propext]`. The focused CTest selection passed 2/2 including `lean_build`
(7.75s). This is a general AST collector law to support recursive interface
composition; it does not establish the matching C-tree path or discharge T1.

## T1 compose conditional reader inversion with occurrence paths (2026-12-11)

Added `readTypedOutput_if_occurrence_paths_align_source` to
`NLisp/ProofSharing/TypedReaderPaths.lean`. It composes successful `if`
reader inversion with `collectTypedConditional_occurrence_paths_align_source`:
the result contains the exact condition/then/else reader outputs and, for an
arbitrary typed variable occurrence, identifies its branch-local collector
membership, path prefix, and matching C child path. Lean 4.8.0 successfully
built `NLisp.ProofSharing.TypedReaderPaths`; direct elaboration of
`tests/ProofSharing/TypedReaderPaths.lean` also passes and reports the new
theorem's dependencies as `[Quot.sound, propext, Classical.choice]`. The
registered CTest selection passed 2/2, including its `lean_build` fixture
(406.15s total; the fixture took 400.68s and the focused test 5.29s). This
closes the one-node conditional reader/path composition. Recursive composition
through outer syntax, branch binding-role resolution, and whole-derivation T1
remain open. Termux transfer remains deferred.

## T1 lift conditional reader/path correspondence to the root C tree (2026-12-11)

Added `readTypedOutput_if_occurrence_paths_align_source_at`. It composes the
conditional reader/path theorem with a selected conditional subtree at an
arbitrary root path. The exact reads of all three branches are preserved, and
the occurrence result includes the matching typed child prefix and C path
under the enclosing prefix. `lake build NLisp.ProofSharing.TypedReaderPaths`,
direct elaboration of `tests/ProofSharing/TypedReaderPaths.lean`, and the
registered focused CTest selection passed; CTest reported 2/2 including the
`lean_build` fixture in 12.88s. The axiom audit is `[Quot.sound, propext,
Classical.choice]`. This composes one conditional through a selected outer
path; arbitrary recursive nesting, binding-role resolution for its branches,
and whole-derivation T1 remain open. Termux transfer remains deferred.

## T1 compose nested conditionals through the outer then branch (2026-12-11)

Added `readTypedOutput_nestedIf_occurrence_paths_align_source`. Given an
accepted outer conditional whose then expression is itself a conditional,
the theorem inverts the outer read and composes the inner conditional's
reader/path correspondence through its actual root-tree selection at `[2]`.
Occurrences in the inner condition, then branch, and else branch map to root
paths beginning `[2,1]`, `[2,2]`, and `[2,3]`, respectively. The Lean module
build and direct typed-reader test elaboration pass. The focused CTest
selection passed 2/2 (7.26s), and the new theorem audit is
`[Quot.sound, propext, Classical.choice]`. This is a two-level composition;
arbitrary recursive reader traversal, branch binding-role resolution, and
whole-derivation T1 remain open. Termux transfer remains deferred.

## T1 arbitrary-depth if-then frame composition (2026-12-11)

Added `IfThenReadFrame` plus list-fold theorems for nested conditional then
branches. `readTypedOutput_wrapIfThenFrames` composes the production typed
output reader through any finite frame list. The typed collector theorem adds
one AST edge `[1]` per frame; `treeAtPath_wrapIfThenFrames` adds the matching C
edge `[2]` per frame. `readTypedOutput_wrapIfThenFrames_transports_occurrence`
combines those facts with a body-level typed-occurrence-to-C-atom path
premise, preserving reader acceptance, occurrence membership, and the selected
atom at the root path. Lean module build, direct test-file elaboration, and
the focused CTest selection passed (2/2 in 8.68s). Each of the four new
theorem audits reports `[Quot.sound, propext, Classical.choice]`, inherited
from existing read/tree equality infrastructure. This proves arbitrary depth
for a linear chain that always enters the then branch; condition and else
branch occurrences, other syntax constructors, full interface extraction,
and whole-derivation T1 remain open.

## T1 arbitrary-depth then/else frame composition (2026-12-11)

Generalized the prior then-only frame to `IfBranchReadFrame`, whose `selectThen`
field chooses either conditional branch. The read-preservation theorem now
composes the production typed output reader across any finite list of such
frames. The collector theorem prefixes each selected typed occurrence by the
corresponding AST branch edge (`[1]` for then and `[2]` for else), while the
tree-path theorem prefixes the C path by its matching child edge (`[2]` for
then and `[3]` for else). The combined occurrence theorem preserves successful
read evidence, collected membership, and selection of the corresponding
concrete C atom along the selected chain. Direct elaboration of
`tests/ProofSharing/TypedReaderPaths.lean` and focused CTest passed; CTest ran
`lean_build` and `lean_proof_sharing_typed_reader_paths` (2/2, 20.38s). The four
new theorem audits report `[Quot.sound, propext, Classical.choice]`, inherited
from existing typed-reader and tree-path infrastructure. Occurrences in the
condition or unselected sibling at a frame, other AST constructors, binding
role extraction, and whole-derivation T1 remain open. No Termux transfer was
performed.

## Poly bridge: split whole-program body checking (2026-12-11)

A current `poly_bridge` run took 342.87s and exposed three generic-mode
failures: `polymorphism` was killed with status 137 while elaborating the
combined `all_bodies_check`; `polymorphic_recursion` hit the recursion-depth
limit in `sourceBodyLowered0`; and `math_macros` exceeded its 180s per-command
timeout. The combined surface checker was independently rerun as a Lean
fixture after the change below.

Added `Surface.DefinitionsChecked`, `elaborateDefinitions_isSome_of_checked`,
and `elaborateProgram_isSome_of_checked`. `PolyExporter` now proves each
closed `elaborateDefinition` check separately with `native_decide`, then
assembles the proofs into `all_bodies_check`. A standalone four-function
fixture for `examples/polymorphism.nlisp` elaborates successfully in Lean
4.8.0. A bounded full certificate run then advanced past the previous
`all_bodies_check` OOM and failed at the existing `sourceBodyLowered0` proof,
where its whole-body `simp only` reaches maximum recursion depth. An attempted
`lowerFuel` plus `native_decide` replacement was invalid because the decoded
`sourceBody` is noncomputable and has no synthesized `Decidable`; that
replacement was reverted. The generator retains the verified per-body check
split and the previous lowering proof. `lake build NLisp.SurfaceChecker` and
`python3 -m py_compile tools/verify_lean.py` pass. This fixes the isolated
whole-program checker memory failure for the tested example, but does not
close `poly_bridge`; recursive composition of existing checker-driven lowering
agreement lemmas remains necessary. No Termux transfer was performed.


## T1 checked local leaf API bridge (2026-12-11)

Added `decodeExprLoweringAgreement.checkedLocalVariable_of_decoded` as an entry point for proofs that already hold the exact operational decoder result for a local variable. It feeds that result and successful checker evidence to the existing local-variable lowering agreement, avoiding separate lexical-name, global-absence, and primitive-absence arguments at this stage. A regression and axiom audit were added. Lean 4.8.0 `lake build NLisp.NamedDecoder` passed; direct elaboration of `tests/NameLowering.lean` passed. The audit remains `[propext, Quot.sound, Classical.choice]`, inherited from the existing local lowering theorem. This is a leaf-level API bridge only: recursive checker-to-decoder agreement synthesis, generated `sourceBodyLowered` integration, and full T1 remain open. Termux transfer remains deferred.

## T1 arbitrary-node local-variable leaf bridge (2026-12-11)

Added `readPrimitive_ne_var`, establishing that the ordered primitive table
cannot produce a `.var` result, and added
`decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecode`.
The latter inverts successful checking of an arbitrary node to an atom,
projects the exact checked decoder result, rules out the primitive fallback,
and connects its selected identity to distinct-local lowering. A concrete
identity-7 local regression and axiom audit pass in direct Lean 4.8.0
elaboration of `tests/NameLowering.lean`; `lake build NLisp.NamedDecoder`
passes. The audit reports only `[propext, Quot.sound, Classical.choice]`,
inherited from the local-variable lowering infrastructure. This closes the
arbitrary-node bridge for local-variable leaves only; recursive expression
dispatch and generated `sourceBodyLowered` remain open. After adding this
bridge, the full `.tools/lean-4.8.0/bin/lake build NLisp` also passed all 87
targets. Axiom audit: `readPrimitive_ne_var` reports `[propext]`; the bridge
reports `[propext, Quot.sound, Classical.choice]`.

## T1 checked global atom decoder bridge (2026-12-11)

Added `decodeExpr_atom_global_result_inv` to recover identifier evidence
from an exact successful global result of the ordered atom decoder, then
added `decodeExprLoweringAgreement.checkedGlobalAtom_of_checkedDecode` to
feed that evidence into the existing distinct-header/global-slot agreement.
A concrete one-header identity-7 fixture passes in direct Lean 4.8.0
elaboration of `tests/NameLowering.lean`, including the axiom audits. The
decoder inversion reports `[propext, Quot.sound, Classical.choice]`; the
agreement bridge inherits those dependencies and the existing global
lowering infrastructure. Global references in list form `type-app` require
separate composition because their checker branch validates type arguments
while the decoder simply delegates to the function atom. Complete recursive
dispatch and `sourceBodyLowered` remain open.

## T1 explicit type-application agreement composition (2026-12-11)

Added `decodeExpr_list_typeApp`, making the decoder's delegation to the
function child explicit, and `decodeExprLoweringAgreement.checkedTypeApp`,
which lifts a function-child agreement through an accepted explicit type
application. This captures the current boundary precisely: the typed checker
checks explicit type arguments and arity; the operational decoder retains the
function's named global; lowering erases the explicit type arguments. A
polymorphic global applied to `Integer` is covered by a concrete regression.
Then added `ExpansionLowering.checkExpr_list_typeApp_inv` to expose the checked
function atom, header lookup, and type-argument/arity condition, plus
`decodeExprLoweringAgreement.checkedTypeApp_of_checkedDecode` to combine that
inversion with an exact checked-decoder result and construct the function
child agreement. The polymorphic `Integer` regression now exercises this
direct checker-plus-decoder bridge rather than supplying the child agreement
by hand. Lean 4.8.0 `lake build NLisp.NamedDecoder` and
`lake build NLisp.ExpansionLowering` pass; the full `lake build NLisp` fixture
also passed. Direct elaboration of `tests/NameLowering.lean` and CTest
`lean_NameLowering` pass (2/2, including the build fixture), and the
CRLF-aware `git diff --check` is clean. The decoder equation audit reports
`[propext, Quot.sound]`; the checker inversion and checked type-app agreement
report `[propext, Quot.sound, Classical.choice]`, inherited from existing
checker and decoder infrastructure. This closes the checked-decoder bridge
for the type-app dispatcher when an exact decoder result is available;
recursively synthesizing that result across all expression forms and
integrating it into generated `sourceBodyLowered` remain open.

## Executable lowering proof route investigation (2026-12-11)

Investigated routing `sourceBodyLowered` through `ExecutableLowering.lowerFuel_success_spec`. Direct `build/nlisp export-core` completed, and importing the exporter to call `render_proof` generated a probe file. The full `tools/verify_lean.py` CLI exceeded a 60-second timeout in its preflight path before producing a certificate. A standalone Lean fixture with an explicit identity-function header did compile: after simplifying the ordered decoder using lexical and keyword facts, the exact checked decode result is `some (.var id)`, from which the source body and its PolyIR lowering are proved. A direct `native_decide` attempt on equality of whole `Named.Expr` values is unavailable because `Expr` contains `Float` and Lean cannot synthesize `Decidable` equality. The fixture does not solve extracting `body` from the source header parser or recursive expression agreement, so `sourceBodyLowered` and `poly_bridge` remain unresolved. No source code was changed by this experiment; Termux transfer remains deferred.

## Recover function body nodes from parsed headers (2026-12-11)

Added `readHeader_poly_body` and `readHeader_plain_body` to project the exact source body node out of a successful function-header parse, covering both polymorphic and monomorphic header forms. Added `readProgramHeaders_cons_function_inv` to expose the order-adjusted first function row and parsed tail from a successful mixed-program parse. `lake build NLisp.ExpansionLowering` and direct Lean 4.8.0 elaboration of `tests/ExpansionLowering.lean` pass. Axiom audits: the two body projections depend on `[propext, Classical.choice, Quot.sound]` via parser support; the list inversion depends on `[propext, Quot.sound]`. This establishes reusable parser boundary facts, but they have not yet been connected to generated `sourceBodyLowered` or recursive checker-to-decoder synthesis.

## Align all-function parser rows (2026-12-11)

Added `functionProgramHeaders` and `readProgramHeaders_of_readHeaders`. For any finite list of forms with successful `readHeader` results, the mixed-program parser produces the same order-adjusted function rows, with no globals. The theorem is proved by induction over `forms` and composes with `readProgramHeaders_cons_function`. `lake build NLisp.ExpansionLowering` and direct elaboration of `tests/ExpansionLowering.lean` pass. The axiom audit is `[propext, Quot.sound]`. This supports deriving the exact source body row for each generated function; selecting those rows in the generated certificate and proving recursive lowering agreement remain open.

## Verify generated parser-row alignment in the poly certificate (2026-12-11)

Generated a fresh `polymorphism` proof directly from `render_proof` and ran
the modular Lean checker on it. The generated parser-row declarations,
`sourceRawHeaders_exact`, `sourceProgramHeaders_rows`,
`sourceHeaders_concrete`, and the per-header body-node projections all
compiled. Compilation then stopped specifically at generated
`sourceBodyLowered0`: the existing whole-body `simp only` reached Lean's
maximum recursion depth. This confirms the new parser-row alignment is
accepted in the real generated certificate, while the poly bridge remains
unverified. A focused identity-body experiment also showed that first
extracting the decoder result with `decodeExprChecked_spec`, reducing the
atom decoder branches, and only then proving `Named.lower` against
`PolyIR.erase` succeeds; its axiom audit is the inherited standard set
`[propext, Lean.ofReduceBool, Quot.sound, Classical.choice]`. That experiment
is not yet a generic recursive-body proof and was kept under `build/` only.
No Termux transfer was performed.

## T1 checked `.some` bridge from an exact parent decode (2026-12-11)

Added `decodeExprLoweringAgreement.checkedSomeNode_of_checkedDecode`. Given
successful checking and an exact `decodeExprChecked` result for a `.some`
expression, it inverts the checker to recover the type and value nodes,
projects the aligned-layout invariant to the value child, and passes that
exact checked child decode to the recursive agreement builder. A concrete
`(Some Boolean true)` regression now builds the recursive agreement using
`checkedBoolNode`, without supplying the child's named decode result by hand.
Lean 4.8.0 `lake build NLisp.NamedDecoder` passed; direct elaboration of
`tests/NameLowering.lean` and CTest `lean_NameLowering` passed (2/2, including
the build fixture). The theorem's axiom audit is
`[propext, Quot.sound, Classical.choice]`, inherited from the existing
checker/decode/layout agreement infrastructure. This closes one more
constructor-specific checker-plus-decoder bridge; generic recursive decode
synthesis, the other constructors' exact-decode bridges, generated
`sourceBodyLowered`, and complete T1 remain open. Termux transfer remains
deferred.

## T1 checked `Cons` bridge from an exact parent decode (2026-12-11)

Added `decodeExprLoweringAgreement.checkedConsNode_of_checkedDecode`. For a
checked `Cons`, it inverts the checker to recover the type annotation and
both child nodes, then uses decoder inversion and the `Cons` layout
projection to construct exact checked-decoder evidence for each child before
calling their recursive agreement builders. A `(Cons Boolean true false)`
regression composes both recursive child agreements from the parent checked
decode. Lean 4.8.0 `lake build NLisp.NamedDecoder` and CTest
`lean_NameLowering` passed (2/2, including the library build fixture). The
proof uses the same standard checker/decode/layout axiom dependencies as the
`.some` bridge. This closes the direct child-decode bridge for both `Cons`
children; whole-expression recursive synthesis, generated `sourceBodyLowered`,
and complete T1 remain open. Termux transfer remains deferred.

## T1 checked conditional bridge from an exact parent decode (2026-12-11)

Added `decodeExprLoweringAgreement.checkedIfThenElseNode_of_checkedDecode`.
For an accepted conditional and exact checked parent decode, it recovers the
condition/then/else nodes from checker inversion, extracts each raw decoder
result, projects aligned-layout evidence to all three named children, and
builds the full conditional agreement from recursive child builders. The
`(if true false true)` regression builds all three bool agreements directly
from their checker evidence. Lean 4.8.0 `lake build NLisp.NamedDecoder`, direct
elaboration of `tests/NameLowering.lean`, and CTest `lean_NameLowering` pass;
the CTest completed 2/2 including the full build fixture. The theorem's axiom
audit remains `[propext, Quot.sound, Classical.choice]`, inherited from the
existing checker/decode/layout agreements. These constructor bridges still
do not synthesize arbitrary recursive decodes or discharge generated
`sourceBodyLowered` and complete T1. Termux transfer remains deferred.

## T1 checked application bridge from an exact parent decode (2026-12-11)

Added `decodeExprsChecked_of_decodeExprs_aligned`, which reconstructs the
checked list decoder result from the ordinary list decoder result and the
per-element layout invariant. Added
`decodeExprsLoweringAgreement.ofCheckedDecode`, a recursive list composer that
uses the typed checker and exact checked decoder results to build each child
agreement. These support
`decodeExprLoweringAgreement.checkedApplicationNode_of_checkedDecode`: from a
checked application and its exact parent decode, it recovers the function and
argument nodes, derives exact checked child/list decodes, and composes the
application agreement. A regression covers a two-argument application and
constructs the bool agreements through the recursive list builder. Lean 4.8.0
`lake build NLisp.NamedDecoder`, direct elaboration of
`tests/NameLowering.lean`, and CTest `lean_NameLowering` pass (2/2, including
the full build fixture). The new application theorem's axiom audit is
`[propext, Quot.sound, Classical.choice]`, inherited from checker, decoder,
and layout infrastructure. This closes the exact-parent-decode bridge for
ordinary application nodes; synthesizing exact decodes recursively for all
expression constructors and discharging generated `sourceBodyLowered` remain
open. Termux transfer remains deferred.

## T1 checked `begin` bridge from an exact parent decode (2026-12-11)

Added `decodeExprLoweringAgreement.checkedBeginNode_of_checkedDecode`. It
combines checker inversion for the first expression and remaining expression
list, exact parent decoder inversion, and the `begin` layout projection to
derive both exact child decode results. The list alignment theorem then
reconstructs a checked decoder result for the tail before the existing
recursive agreement builders are applied. A `(begin true false)` regression
covers the first-child path and a nonempty remaining list, composing its child
agreement through the checked list builder. Lean 4.8.0
`lake build NLisp.NamedDecoder` and direct elaboration of
`tests/NameLowering.lean` pass. The theorem audit is
`[propext, Quot.sound, Classical.choice]`, inherited from the checker,
decoder, and layout infrastructure. The current nonempty-tail revision passed
direct elaboration and CTest `lean_NameLowering` 2/2 (47.76s, including the
incremental build fixture); CRLF-aware `git diff --check` is clean. This adds
one more exact-parent bridge, but
recursive generation of all child decodes and generated `sourceBodyLowered`
remain open; Termux transfer remains deferred.

## T1 checked lambda bridge from an exact parent decode (2026-12-11)

Added `decodeExprLoweringAgreement.checkedLambdaNode_of_checkedDecode`.
For a checked lambda with an exact parent decoder result, it splits the
checker into primitive and list forms. In the list form it inverts the lambda
decoder, equates its parameter identities with `readParameters`, projects the
body layout invariant, and reconstructs the body's exact checked decode
before calling the existing lambda agreement composer. A concrete
`(lambda () Boolean true)` list-form regression elaborates; the primitive
branch remains an explicit agreement-builder premise. Lean 4.8.0
`lake build NLisp.NamedDecoder` and direct elaboration of
`tests/NameLowering.lean` pass. The theorem audit reports the standard
`[propext, Quot.sound, Classical.choice]` dependencies from the checker,
decoder, and layout infrastructure. CTest `lean_NameLowering` passed 2/2,
including the full `lean_build` fixture (275.60s total); CRLF-aware
`git diff --check` is clean. This does not yet construct agreements recursively for every
body or handle `letMany`/`match` parents; generated `sourceBodyLowered` and
complete T1 remain open. Termux transfer remains deferred.

## T1 checked parallel-let bridge from an exact parent decode (2026-12-11)

Added `decodeExprLoweringAgreement.checkedLetManyNode_of_checkedDecode`.
For a fixed checked `letMany` list node and exact parent decoder result, it
compares `readBindings` output with the decoder's `letParts`, projects the
aligned initializer-list and body layouts, and upgrades both raw recursive
decoder results to checked results. It then composes the existing parallel-let
agreement with the initializer children in the outer local environment and
the body in the binder-extended environment. The `(let () 42)` regression
constructs the empty initializer-list agreement and checked integer body
agreement. Lean 4.8.0 `lake build NLisp.NamedDecoder` and direct elaboration of
`tests/NameLowering.lean` pass; the theorem audit reports
`[propext, Quot.sound, Classical.choice]`. CTest `lean_NameLowering` passed
2/2, including the full `lean_build` fixture (278.62s total); CRLF-aware
`git diff --check` is clean. Nonempty binding schedules, `match` exact-parent
composition, general recursive synthesis, and generated `sourceBodyLowered`
remain open. Termux transfer remains deferred.

Follow-up: specialized the exact-parent `letMany` child-builder interface so
each builder receives the parent decoder's fixed initializer-list/body result,
instead of an unconstrained decoded expression metavariable. Added
`decodeExprsLoweringAgreement.checkedSingletonInt_of_checkedDecode`, which
builds the agreement for a one-element checked integer list without requiring
a generic expression-family builder. The nonempty one-binding regression now
uses the exact-parent bridge and checks integer initialization in the outer
scope plus the bound variable in the extended body scope; the empty-binding
regression remains on the same bridge. Lean 4.8.0 `lake build NLisp.NamedDecoder`
and direct elaboration of `tests/NameLowering.lean` passed. The new helper's
axiom audit is `[propext, Quot.sound, Classical.choice]`; CRLF-aware
`git diff --check` passed. This covers a singleton integer initializer only;
general child agreement synthesis, arbitrary nonempty schedules, match
exact-parent composition, and generated `sourceBodyLowered` remain open.

## T1 checked option-match bridge from an exact parent decode (2026-12-11)

Added `decodeExprLoweringAgreement.checkedMatchOptionNode_of_checkedDecode`.
It inverts the typed checker and operational decoder for one option match,
aligns their `Some` binder identity, projects the three immediate child layout
facts from the checked parent, and supplies checked child decodes to the
agreement builders at the outer and binder-extended scopes. The regression
uses a `None` target, integer `None` branch, and local variable in the `Some`
branch. Lean 4.8.0 `lake build NLisp.NamedDecoder` and direct elaboration of
`tests/NameLowering.lean` pass. The theorem audit is
`[propext, Quot.sound, Classical.choice]`. CTest `lean_NameLowering` passed
2/2 (`lean_build` 237.72s, focused test 57.35s; 295.25s total), and
CRLF-aware `git diff --check` passes. List matches, arbitrary recursive child construction, and generated
`sourceBodyLowered` remain open. Termux transfer remains deferred.

## T1 checked list-match bridge from an exact parent decode (2026-12-11)

Added `decodeExprLoweringAgreement.checkedMatchListNode_of_checkedDecode`.
It aligns both `Cons` binder IDs between the typed checker and named decoder,
projects the target/empty/full layout facts from the exact parent result, and
provides checked child decodes with the full branch under both aligned IDs.
The list-match regression now uses this bridge and checks a `Nil` target, an
integer empty branch, and a body reference to the head binder. Lean 4.8.0
`lake build NLisp.NamedDecoder` and direct elaboration of
`tests/NameLowering.lean` passed. The theorem audit is
`[propext, Quot.sound, Classical.choice]`. CTest `lean_NameLowering` passed
2/2 (`lean_build` 237.72s, focused test 57.35s; 295.25s total), and the
CRLF-aware diff check passed. General recursive child construction and
generated `sourceBodyLowered` remain open. Termux transfer remains deferred.

## T2 exact abstract payload footprint (2026-12-11)

The finite role extractor now gives an exact characterization for the
abstract payload reuse model. For a rule environment and derivation template
whose fuel-bounded extractions succeed,
`realizedRuleAndTemplate_eq_iff_combinedExtractedFootprintAgreement` proves
that exact equality of the realized rule environment and every realized
template payload holds iff the two `BindingCode` realizations agree on the
union of the extracted role lists. This includes roles that occur only in a
rule or only at a transitivity/congruence boundary.

`checkTemplate_transport_of_combinedExtractedFootprint` uses that union to
transport accepted `checkTemplate` evidence and its `CExpansion.Expands`
result. The regression and axiom audit are in
`tests/ProofSharing/TemplateFootprint.lean`; the theorem audit is
`[propext, Quot.sound]`. This closes exact necessity/sufficiency for the
stated abstract payload model. It does not provide complete typed
`BindingInterface` extraction from arbitrary C syntax, generated-binder
scope/freshness transport, or the whole-T1 result.

## Tree/shared-DAG benchmark expansion (2026-12-12)

Ran `tools/benchmark_certificates.py` with one repetition for `factorial` and
`macros`, both `tree-v1` and `shared-dag-v1`. All 16 measured modes succeeded:
no-certificate execution, certificate generation, verification with
reexecution, and independent verification for each example/format. The full
raw CSV, including Lean/Lake/Python versions, platform, source and tool
digests, elapsed times, sampled peak RSS, encoded certificate bits, node or
entry counts, and checker steps, is
`benchmarks/tree-vs-shared-dag-factorial-macros-2026-12-12.csv`.

For this one-run sample, `factorial` generated a 91,019-byte tree certificate
in 24.78s and a 95,087-byte shared-DAG certificate in 25.33s (3 DAG entries).
`macros` generated a 234,749-byte tree certificate in 49.19s and a 228,994-byte
shared-DAG certificate in 47.22s (39 DAG entries). Thus sharing loses on the
small no-macro sample and slightly reduces encoded bytes on `macros`; these
single measurements are descriptive only. `interface_bits` remains
`not_measured`, RSS is sampled, and repeated-run statistics plus the
alpha-normalized, rule-lemma, and interface-sharing comparisons remain open.

Repeated the same two-example matrix twice. All 32 rows succeeded, including
independent checking in both repetitions. Raw results are in
`benchmarks/tree-vs-shared-dag-factorial-macros-repeats2-2026-12-12.csv`.
Certificate-generation means (sample standard deviation) were: factorial
tree 21.728s (0.797s), factorial shared 23.579s (0.214s), macros tree
47.105s (0.381s), and macros shared 47.039s (3.216s). Certificate byte counts
were stable across repetitions at 91,019 / 95,087 for factorial tree/shared
and 234,749 / 228,994 for macros tree/shared. Sampled mean peak RSS was
810.5 / 808.0 MB for factorial and 878.2 / 876.2 MB for macros, respectively.
The two repetitions reduce dependence on one timed run but remain a small
sample; `interface_bits` is still unavailable.

## Macro-aware forward copier and one-step transport (2026-12-12)

`ReferenceTree.copyWithMacros_macroAware_tree_structure` now proves forward
success for the production copier from `MacroAwareCopyTreeSafe` plus the
structural fuel bound. In particular, its registered-macro-call branch copies
the arguments recursively, preserves the protected macro head, and retains
the counter. `AbstractCopierTransport.copyWithMacros_abstract_external_environments_macroaware_instantiates`
then proves abstract/concrete output commutation for captured holes and
external rename targets, assuming registered macro names are not renamed.

This is connected to
`checkStep_parameters_macroAware_instantiation_in_environment` and
`expands_parameters_macroAware_instantiation_in_environment`, which accept a
selected parameterized rule in an arbitrary concrete rule environment and
derive its `CExpansion.Expands` one-step result for recursively nested macro
calls in the template. Lean 4.8.0 builds of `ReferenceTree` and
`AbstractCopierTransport`, plus direct regression elaboration, passed. The
semantic theorem audit is `[propext, Quot.sound, Classical.choice]`. This
still excludes dedicated let/lambda/match copying and generated-binder
scope/freshness; it does not yet give finite-chain recoding.

Added `MacroAwareParameterizedExpansionChainInEnvironment` on top of that
one-step result. `expands_macroAware_parameters_finite_chain_in_environment`
inductively translates its edges and composes each adjacent pair with
`CExpansion.Expands.trans`. Lean 4.8.0 module build and direct regression
elaboration passed; the chain theorem's axiom audit is
`[propext, Quot.sound, Classical.choice]`. The chain stays in one concrete
rule/binding environment, so cross-environment recoding and binder transport
remain outside this theorem.

## Conditional recoding of macro-aware chains (2026-12-12)

Added `MacroAwareParameterizedExpansionChainInEnvironment.recode_when_safe`.
Given two binding realizations of one abstract rule environment, the theorem
reconstructs the finite chain in the destination realization. It transports
selected-rule membership and fuel bounds; the caller supplies destination
`MacroAwareCopyTreeSafe` evidence for every abstract hole environment produced
by a successful match of the fixed parameter list. The theorem therefore
covers nested registered macro calls across realizations subject to destination
copier admissibility. It does not
yet prove that admissibility from a code-independent interface, nor cover
special-form dispatch or generated-binder scope/freshness. Lean 4.8.0 module
build and direct regression elaboration passed. `#print axioms` reports
`[propext, Quot.sound]`.

## Combined-input bound for the SharedDAG operation model (2026-12-12)

Added `sharedDAGCheckInputBits`, the sum of `rulesBits` and
`sharedDAGBits`, and proved `checkSharedDAGWithCost_cost_le_quadratic_totalBits`:
successful current-checker traversals cost at most `2N + 4N²` in the existing
explicit operation model for combined encoded input size `N`. The model
charges entry traversal, bounded prefix lookup, macro match/membership,
summary payload construction, and endpoint equality as documented. It still
does not charge `copyWithMacros` internals or atom/string comparison bit
costs, so this is a quadratic guarantee for the instrumented model, not yet a
complete runtime checker bound. Lean 4.8.0 module build and direct regression
elaboration passed; the focused registered CTest passed 2/2 including
`lean_build`. Axiom audit: `[propext, Quot.sound, Classical.choice]`.

## Rejection-inclusive SharedDAG cost bound (2026-12-12)

Generalized the combined-input result to every checker input, including
rejected certificates. `verifySharedDAGAuxWithCost_le_globalEnvelope` bounds
the work up to the first failing row using the original table's total endpoint
payload as a cap on intermediate verified summaries. This yields
`checkSharedDAGWithCost_cost_le_quadratic_totalBits_unconditionally`: the
current explicit operation model costs at most `2N + 4N²` for combined input
size `N`, whether the checker accepts or rejects. The focused Lean regression
and CTest passed (2/2 including `lean_build`). Its axiom audit is
`[propext, Quot.sound, Classical.choice]`. The previously documented runtime
model limitation remains: copier internals and atom/string comparison bit
costs are not yet charged.

## Generated typed scope binding bridge (2026-12-12)

Added `checkTypedGeneratedBindingAtHead_complete` in `Instantiation.lean`.
When an interface declares a generated offset with matching name and type,
the declaration is visible at the occurrence path, and that occurrence names
the same generated offset, the typed scoped-use checker accepts a head binding
whose identity is the token scheduled by the instantiation's fresh base. This
joins interface visibility, a real de Bruijn variable, and the generated
token formula in one checker result. The `Instantiation` target builds; an
isolated concrete Lean 4.8.0 regression with fresh base 4, offset 0, and scope
identity 17 passes, as does direct elaboration of
`tests/ProofSharing/Negative.lean`. The axiom audit is
`[propext, Quot.sound]`. This is a
single head-scope bridge; it does not yet extract scope paths or typed uses
from arbitrary generated `let`, `lambda`, or `match` copier derivations.

Follow-up: composed the production atom-pattern and renamed body-reference
result with this scoped-use checker in
`copyPatternWithMacros_atom_environment_typed_scope_reference`. The theorem
requires `typedProfile` to connect the emitted binder/offset pair to an
interface descriptor with matching name, type, and visible scope path; that is
the remaining interface-extraction boundary. A concrete one-binder fixture
checks the actual `copyPatternWithMacros` result at fresh base 4 (token 17),
copies a body reference through the emitted rename table, and checks the
corresponding typed scope. Lean 4.8.0 builds the new module and direct test;
CTest passes 2/2 including `lean_build`. Axiom audit:
`[propext, Quot.sound, Classical.choice]`, inherited from production copier
and tree equality infrastructure. Compound/nested binders, shadowing, and
derivation-wide typed scope extraction remain open.

Follow-up: added `copyPatternWithMacros_materialized_typed_scope_reference`.
It obtains the binder/offset-to-interface-descriptor correspondence from
`materializeGeneratedBindings` and its metadata name alignment, so callers no
longer need to supply a `typedProfile` mapping for each produced token. The
remaining typing premise is local and explicit: metadata at the
shadowing-selected source position must have the occurrence type and a scope
path visible at the use. The one-binder regression also exercises this
materialized route. Lean 4.8.0 direct elaboration and focused CTest pass; the
axiom audit remains `[propext, Quot.sound, Classical.choice]`. This does not
derive the local typing/visibility premise from arbitrary source derivations,
nor handle compound patterns or whole-derivation scope transport.
The focused axiom audit identifies `Classical.choice` in
`patternBinderStackLookup_token_offset`; the head-scope checker itself uses
only `[propext, Quot.sound]`. A full `lake build` completed successfully
across 88 targets. A full CTest run was started but its result was not
recovered, so only the focused 2/2 CTest result is claimed here.

Follow-up: extended the checked two-case `Cons` regression in
`tests/ProofSharing/RuleTransport.lean`. For the second case's shadowing-aware
`ys` selection, the test now combines the actual copied body token (26), the
materialized descriptor at offset 3, its type `.list .integer`, and scope path
`[1]` with `checkTypedGeneratedBindingAtHead_complete`. The corresponding
typed scoped use is accepted. Direct Lean elaboration passes and the focused
`lean_proof_sharing_rule_transport` CTest passes 2/2 including `lean_build`.
This validates the match-metadata-to-checker path at the concrete fixture; it
does not yet derive typed occurrences throughout arbitrary expansion
derivations.

Formalized this match bridge in `T1Composition.lean` as
`copyCasesWithMacros_profile_selected_descriptor_typed_use`. Given the
shadowing-selected descriptor correspondence, it proves the typed scoped-use
check at the declared match path and uses `freshBase = fresh` to align the
checker identity with the token formula from the copier. The two-case
regression now obtains the accepted-use result through this theorem instead
of calling the head checker directly. `lake build
NLisp.ProofSharing.T1Composition`, direct `RuleTransport.lean` elaboration,
focused CTest (2/2 including `lean_build`), and `git diff --check` pass. Its
scope is selected checked-match descriptors; arbitrary derivation-wide typed
occurrence extraction remains open.

Negative visibility control: `tests/ProofSharing/Negative.lean` now rejects an
otherwise correct generated token and type when the interface declares the
binder only at scope path `[1]` while the use is at the outer path `[]`.
Direct Lean elaboration passes, and focused `lean_proof_sharing_negative`
CTest passes 2/2 including `lean_build`. This checks visibility enforcement
at the typed-use boundary; it does not yet validate destination-scope
freshness for complete DAG expansion records.

Shared-format resource classification: added `lean_bridge.py` tests for
shared-certificate generation that exceeds the C expansion-step limit or
Python `max_conversion_steps`, and for
independent replay classification. A malformed shared proof body is rejected
with exit 1 under the default policy; the same bundle with a conversion budget
over the verifier policy returns `Unknown` (exit 7) before mutation. Shared
generation over either limit returns `Unknown` without publishing a
certificate. An invalid expansion-format manifest is rejected with exit 1
even when its conversion budget exceeds policy, because manifest validation
precedes the policy check. Both targeted unittest cases pass. Other malformed
shared manifests/DAGs in combination with resource policies still need
complete path coverage.

Added `sharedDAGBitsWithInterface` to make the interface-cost boundary
explicit. `sharedDAGBitsWithInterface_lt_tree_iff` proves that an interface
encoding preserves compression exactly when its encoded size is below
`treeCertificateBits - sharedDAGBits`; the companion theorem proves that
overhead at or above this savings eliminates the size win. A one-entry
reflexivity regression shows the current DAG list header/terminator make the
shared encoding larger than the legacy tree encoding when there is no repeated
structure, even with zero interface bits. Generalized this to
`sharedDAG_reflexivity_bits_gt_tree` for arbitrary trees, and proved that any
nonnegative interface bit count preserves the strict loss. Lean 4.8.0 module
build, direct test, focused CTest (2/2 including `lean_build`), axiom audit,
and diff check pass.
This is a parametric accounting result: the current exact-environment format
does not serialize an interface, so actual interface bits and full-family
tree/DAG comparisons remain open.

Applied the break-even accounting to the depth-16 doubling family in
`doublingFamily_seed_depth16_with_interface_compresses`: for any supplied
interface encoding of at most 130307 bits, the interface-bearing DAG remains
strictly smaller than its unfolded tree certificate. The proof uses the
verified bounds of at most 763 DAG bits and at least 131071 tree-certificate
bits. `lake build NLisp.ProofSharing.SharingFamilies`, direct test elaboration,
focused `lean_proof_sharing_families` CTest (2/2 including `lean_build`), and
`git diff --check` pass. This is a conservative sufficient budget for this
family, not a measurement of an interface encoding.

## Instantiation and combined reuse-data size extensions (2026-12-12)

`NLisp.ProofSharing.InstantiationSize` measures the finite realization data
needed by a particular `BindingInterface`: fresh counter base, concrete
external identities at the interface's declared slots, and the rigid identity
list. It proves positivity and a lower bound of one encoded bit per external
slot. The unrestricted `externalIdentity : Nat → Nat` function cannot itself
have a finite general encoding, so only its finite interface observations are
counted. The Lean target, direct test, and focused CTest pass (2/2 including
`lean_build`); theorem axioms are `[propext, Quot.sound, Classical.choice]`.

`NLisp.ProofSharing.ReuseCertificateSize` composes the shared-DAG,
binding-interface, and finite instantiation-witness measures. It proves that
the combined reusable certificate is smaller than a tree certificate exactly
when interface and instantiation overhead fit within the base DAG's savings,
and that overhead at least equal to the savings erases compression. The Lean
target and direct test pass; focused CTest passes 2/2 including `lean_build`.
Its break-even theorem audit is `[propext, Quot.sound, Classical.choice]`.
This is a mathematical bit model rather than a proof about emitted bytes:
`verify_lean.py` currently emits Lean source for the shared DAG and does not
emit these reuse-data fields. Serialization, decoding, and correspondence
remain open.

## Generated-reference scope-tail transport extension (2026-12-12)

The typed generated-pattern reference theorems in
`NLisp.ProofSharing.GeneratedScopeTransport` now quantify over an arbitrary
outer `ScopedSyntax.Scope` tail. Their checked reference context puts the
copied generated binder at the head and retains the outer bindings below it;
the regression uses a nonempty tail containing a Boolean binding while the
generated reference has integer type. This confirms the theorem works in a
nonempty lexical context and continues to select the generated head binding.
Direct Lean 4.8.0 module compilation and test elaboration pass. The theorem
audits remain `[propext, Quot.sound, Classical.choice]` from existing
copier/profile machinery. A separate
`ScopedSyntax.valid_cons_of_identity_not_mem` lemma
proves that adding a fresh head identity to a valid tail preserves scope
validity, and `generatedHeadScope_valid` connects this condition to a
generated token. `instantiateGeneratedToken_gt_baseFresh` proves that every
generated token is above the base fresh token; `generatedHeadScope_valid_of_bounded_tail`
therefore derives the per-offset collision proof when all identities in the
outer scope are bounded by that base token. The regression checks token 17
against outer identity 42 and checks this bounded-tail route at fresh base 4.
`generatedHeadScope_valid_of_encoded_counter_bound` accepts the existing
`MacroContractPreservation.ScopeIdentitiesBelowEncodedCounter` invariant,
which is the scope-bound component of
`MacroStepSimulation.ScopeCounterStateRelation`.
`generatedHeadScope_valid_of_scopeCounterStateRelation` now consumes the full
state relation and its counter equality, deriving the bound internally.
`copyPatternWithMacros_typed_scope_reference_state_valid` then composes that
scope result with successful production pattern copying and typed scoped-use
checking. Its conclusion retains the actual copied binder and offset, reference
copy result, typed-use acceptance, and `Valid` for the concrete generated-head
scope. It audits to `[propext, Quot.sound, Classical.choice]`, inherited from
the established copier/profile bridge. A concrete regression constructs
`ScopeCounterStateRelation` with fresh counter 4, outer-scope identity 12, and
a typed integer machine state; the composed theorem returns the copied token
17, accepts the typed reference, and proves the resulting concrete scope valid.
The follow-up theorem
`copyPatternWithMacros_typed_scope_reference_abstracted` takes a `BindingCode`
compatible with the invocation's generated-token realization and proves the
same copied atom abstracts to `.generated offset`. A generic regression applies
it under that explicit compatibility premise. Its axiom audit is also
`[propext, Quot.sound, Classical.choice]`.
`valid_cons_of_identity_not_mem` and `generatedHeadScope_valid` audit to
`[propext, Quot.sound]`; the token-bound and bounded-scope theorems audit to
`[propext, Quot.sound, Classical.choice]`. The reference theorem itself does not require
the tail to be valid or collision-free; callers must establish those premises
separately. The first full-build attempt was interrupted during the lengthy
transitive rebuild. A resumed focused CTest then rebuilt the complete NLisp
target successfully in 553.98 seconds and passed
`lean_proof_sharing_generated_scope_transport` in 2.00 seconds (2/2 total).
The target module build and direct test elaboration also pass. A repeat CTest
run after the abstract-role composition passed the cached fixture in 1.00
second and the focused test in 2.94 seconds (2/2). Nested
syntax-path scope extraction and whole-derivation T1 transport remain open.

## Instantiation encoding extension (2026-12-12)

`NLisp.ProofSharing.InstantiationSize` now measures the finite realization
data needed by a particular `BindingInterface`: fresh counter base, concrete
external identities at the interface's declared slots, and the rigid identity
list. It proves positivity and a lower bound of one encoded bit per external
slot. Lean 4.8.0 module build, direct test elaboration, and focused CTest pass
(2/2 with `lean_build`). Axiom dependencies are
`[propext, Quot.sound, Classical.choice]`, inherited from existing definitions.
Because `BindingInstantiation.externalIdentity` is an unrestricted function,
the theorem measures only the finite values observed at interface slots; it
does not claim a finite encoding of the function over all natural inputs.
Connecting this model to the runtime serialized certificate format is still
open.

## Interface component-count lower bound (2026-12-12)

Added `bindingInterfaceBits_ge_component_count` to `InterfaceSize.lean`. Under
the existing prefix-code accounting, the encoded interface is at least as
large as the combined number of rule dependencies, hole contracts, external
bindings, rigid bindings, generated-binder descriptors, and input types. This
is an aggregate structural lower bound, not a complete bit-size or runtime
serialization claim. The target module build, direct `InterfaceSize.lean`
elaboration, and focused CTest passed (2/2 including the `lean_build` fixture).
The theorem's axiom audit is `[propext, Quot.sound, Classical.choice]`,
inherited from the current size definitions.

The same verification pass narrowed the generated-role realization premise in
`copyPatternWithMacros_typed_scope_reference_abstracted` to offsets below
`sources.length`, which is the range established and consumed by the copier
theorem. The focused `GeneratedScopeTransport` target build, direct test,
CTest, and CRLF-aware whitespace check passed. General derivation transport
remains open.

## Typed let-binding reference bridge (2026-12-12)

Added `copyBindingsWithMacros_typed_scope_reference_state_valid`. It composes
the successful production let-binding copier, `CheckedBindingSchedule`, and
the source-name lookup theorem to recover the generated binder and its
relative offset. A typed interface descriptor then validates the body
reference at the copied token, while `ScopeCounterStateRelation` proves the
generated identity does not collide with the outer scope. The schedule may
include fresh allocations from initializers, so offsets are taken from the
checked profile rather than assumed to match binder position. Module build,
direct test elaboration, focused CTest (2/2 including `lean_build`), and
CRLF-aware diff check passed. Its axiom audit is
`[propext, Quot.sound, Classical.choice]`. The theorem retains a typed
descriptor/profile premise; automatic scope-path extraction and general
let/match derivation transport remain open.

The focused regression now exercises an actual one-binding `copyBindingsWithMacros`
run at fresh base 4. Its copied rename entry resolves `x` to generated token
17, and the composed theorem accepts that reference against an integer
descriptor while retaining the outer scope identity 12. Direct elaboration
and the dedicated CTest pass with this concrete case.

The follow-up `copyBindingsWithMacros_typed_scope_reference_abstracted`
composes the same production-backed result with `BindingCode` abstraction.
Its compatibility premise is limited to generated offsets below the checked
binding schedule's total fresh advance. The regression is now polymorphic in
the binding code and proves that the copied let reference abstracts to
`.generated offset` under that bounded premise. The target module build,
direct elaboration, focused CTest, and diff check passed. The theorem has no
custom axioms; its audit is `[propext, Quot.sound, Classical.choice]` from
existing copier/scope infrastructure.

## Repository-wide Lean verification (2026-12-12)

After the let-binding abstraction bridge was added, `.tools/lean-4.8.0/bin/lake
build` completed successfully for all 90 targets. The focused proof-sharing CTest
selection passed 28/28 tests, including the `lean_build` fixture; total elapsed
time was 178.71 seconds. This covers the registered Lean proof-sharing module
tests, not the C/Python integration suite. The full 61-test CTest run was then
started; at the time of this entry it is still executing `lean_bridge`, which
generates and checks multiple certificates, and no full-suite result is yet
claimed.

Full-suite follow-up: the `lean_bridge` test initially failed three assertions
because the tests still mocked `subprocess.run`, while the verifier now uses
`run_lean_command`/`Popen`. The wrong-version test also supplied a top-level
theorem without the generated certificate's required `import NLisp` namespace
structure, so it failed before reaching the version guard. Updated these tests
to mock the current verifier boundary and use a valid namespaced certificate.
The three targeted regression tests now pass. The original full CTest run
continued afterward; its `lean_bridge` failure reflects the pre-edit test
process, so a fresh full run is needed for a definitive suite result.

### Updated integration and resource status (2026-12-12)

The original repository-wide run finished with 59/61 tests passing. Its
`lean_bridge` failure is stale because the three failing tests were corrected
after that process started. The original `poly_bridge` failure had three
causes: its `polymorphism` command exceeded the test's 180-second subprocess
limit, its source assertion expected `private theorem program_body_at` while
the verifier emits `theorem program_body_at`, and Lean exited 137 while
checking `math_macros` at `VerifiedPolyProgram.program_body_at`. The assertion
now matches the emitted theorem, and generation/recheck have a 600-second
limit. Python syntax and diff checks pass, but this revised bridge test still
needs a full run; the prior successful direct polymorphism certificate does
not verify the complete three-example suite.

The local machine reported 3.7 GiB RAM, 712 MiB available, and 3.0 GiB swap
used out of 3.0 GiB. Its session cgroup's OOM-kill counter is 40, but this
counter is historical and not attributable to the current Lean process. A
read-only Termux memory probe was attempted with the documented connection
settings; the identity file `/tmp/nlisp_termax_id` was absent and SSH returned
`No route to host` for 192.168.40.62:8022. Therefore no Termux memory reading,
transfer, or remote Lean 4.8.0 result is claimed. The fresh `lean_bridge`
CTest target has now passed 2/2 (including its `lean_build` fixture) in
922.89 seconds. Rerun the entire CTest suite after the updated `poly_bridge`
test is exercised. The earlier `math_macros` status-137 failure has been
cleared in direct and independent verification.

### Poly verifier proof-size and resource follow-up (2026-12-12)

The generated `program_body_at` helper previously asked Lean to establish a
generic body-preservation statement directly from the whole elaborated table.
The verifier now generates a preservation theorem for each concrete function
body, then derives the generic theorem by finite index cases. The modular
compiler also places source-body decode/alignment/lowering theorems in
individual Lean modules. Finally, named lowering for `if` now applies the
existing lowering equation and the three child proofs directly, instead of
asking `simp` to reduce the complete conditional term.

These changes move the `math_macros` example past the earlier Part8 status 137
and a subsequent 600-second timeout in a 16-declaration Part25 module. The
structural and individually modular run completed `examples/math_macros.nlisp
--mode poly`, audited its generated theorem axioms, and published a 266 KiB
certificate. The new finite-body proof shape also completed the
`polymorphic_recursion` example. Independent certificate replay for
`math_macros` passed with `--independent --nlisp NO_SUCH_EXECUTABLE`, confirming
that no C expander is needed for replay. The revised three-example
`poly_bridge` CTest initially reached its third example but CTest terminated
the 25-minute run at its default timeout. CMake now grants this test a
60-minute limit. The focused target passed 2/2, including `lean_build`, in
2342.39 seconds; all three examples completed generation and independent
replay. The repository-wide 61-test CTest run is now in progress.

The resulting repository-wide run passed **61/61 tests** in 3382.50 seconds.
`lean_build` passed; `lean_bridge` passed in 613.60 seconds; and `poly_bridge`
passed in 2347.90 seconds. All registered Lean model and ProofSharing tests
passed, including negative-certificate checks, the interface and certificate
size/cost theorems, generated-scope transport, and typed copier transport. The
C runtime examples and rejection checks also passed. This is local Lean 4.8.0
evidence. Termux verification is still absent: the private-key path was not
present and SSH to the documented address returned `No route to host`.

## T1 let binder source-position transport (2026-12-12)

The generated-scope work now exposes the exact source-list index selected by
the production positional binder lookup. `patternBinderCopyLookup_profiled_token_offset_index`
joins a selected copied atom and its sparse allocation offset at that index;
`copyBindingsWithMacros_atom_environment_generated_lookup_index` carries the
same evidence through successful checked-schedule copying and final rename
resolution. A regression with offsets `[0, 3]` confirms that the second name
selects index 1 and offset 3. Lean 4.8.0 module build and direct regression
elaboration pass. This provides the positional half of the metadata join; the
typed let-scope theorem still requires a caller profile, and extracting its
type and lexical visibility from the checked typed derivation remains open.

Materialized typed-let metadata is now exposed in the same positional form.
`materializedCheckedLet_columns_match` proves that descriptor offsets match
the checked schedule offsets and descriptor name/type/scope fields match the
extracted metadata, column by column. Its pointwise theorem
`materializedCheckedLet_descriptor_at_index` provides the row selected by the
new indexed copier-lookup bridge. Lean 4.8.0 built `GeneratedScopeTransport`,
and its direct let regression elaborated successfully. This still does not
prove metadata type and path from the whole typed derivation; it prepares the
interface-to-copy join for that remaining proof.

The let typed-reference theorem now consumes that join. The new
`copyBindingsWithMacros_materialized_typed_profile` derives descriptor
membership, offset, name, type, and scope path from the selected copy index,
the checked let schedule, and materialized metadata columns. Its remaining
occurrence premise concerns only the selected extracted metadata's type and
visibility. `copyBindingsWithMacros_materialized_typed_scope_reference_state_valid`
then packages the copied reference, successful typed scoped-use check, and
generated-scope validity. The one-binding regression proves this end to end
for `x : Integer`; `#print axioms` reports `[propext, Classical.choice,
Quot.sound]` for the new profile and wrapper. Lean 4.8.0 module build and
direct elaboration passed, and focused CTest passed 2/2 including `lean_build`
in 75.29 seconds. Whole-derivation extraction of type/path evidence and T1
composition across arbitrary typed derivations remain open.
The focused generated-scope CTest was rerun after adding the wrapper regression
and passed 2/2 (including cached `lean_build`, 5.23 seconds total). The wrapper
continues to depend only on `[propext, Classical.choice, Quot.sound]` in its
axiom audit.

The typed occurrence path now has a small type-propagation lemma:
`typedNameEntryMetadataAtVar` uses the de Bruijn index and a context-aligned
ordered name environment to establish that the same-position metadata row has
the occurrence's type. It assumes the row's type agrees with its C entry and
that its lexical path is visible; those facts are not encoded in the typed
calculus. The one-entry test passes and the axiom audit is `[propext]`. The
focused generated-scope CTest passed 2/2 after the change, including the
rebuilt Lean fixture (77.48 seconds). This isolates the remaining source-path
and environment-to-metadata alignment obligations without claiming general
T1 completion.

`WitnessedTypedOccurrenceResolution.entry_type` now carries this context result
through an identity/origin-witnessed C entry. Its additional explicit premise
states that the resolution annotation scope is exactly the interpreted ordered
C name-entry scope; from that equation and the occurrence's de Bruijn index,
the selected entry's interpreted type equals the typed occurrence's type. A
one-entry witnessed regression elaborates and the axiom audit reports
`[propext]`. Focused CTest passed 2/2, including `lean_build`, in 149.89
seconds. The typed derivation still has no source-level lexical path, so path
visibility and metadata-to-entry correspondence remain explicit alignment
premises. This is a type bridge only, not whole-derivation T1.

The requested Termux-side memory/toolchain check was retried after the local
CTest run. SSH could not be established: the configured identity file
`/tmp/nlisp_termax_id` is absent in this environment, and the device address
`192.168.40.62:8022` reports `No route to host`, both in and outside the
sandbox. No source transfer or remote build occurred. Local verification is
therefore not evidence for the Termux PRoot environment; remote memory and
Lean 4.8.0 status remain open pending an available route/key.

The parallel-let decoder now has `letParts_get?_source_row`: at any list
index, the decoded binder identity and initializer are shown to originate in
the same source binding row, and the source binder node parses to that exact
identity. The two-row regression selects row 1, exercising positional order
rather than relying on names. `lake build NLisp.NamedDecoder` and direct
elaboration of `tests/NameLowering.lean` pass under Lean 4.8.0. The new theorem
depends on `[propext, Quot.sound]`. It provides the raw source-row side of the
let metadata join; matching its parsed type and source lexical path to each
typed occurrence, followed by arbitrary derivation composition, remains open.

The typed reader's result now composes with that positional result through
`Named.readBindings_get?_source_row`. A selected `(identity, type)` parameter
and initializer at index `i` produce the exact source binder/type row at `i`,
along with the binder identity. The two-row regression confirms the second
`Integer` entry at index 1. Lean 4.8.0 rebuilt `NLisp.NamedDecoder`, direct
`NameLowering.lean` elaboration passed, and the axiom audit reports
`[propext, Quot.sound]`. The theorem still needs a source-type-node equality
result and occurrence-path visibility derivation before it can discharge the
typed metadata premises used by generated-scope transport.

`ExpansionLowering.readBindings_row_inv` now exposes the missing per-row type
fact: successful parsing of a source let row returns its binder node, type
node, parsed binder identity, the exact `readType` result, and the recursive
tail parse with ordered parameter and initializer columns. A regression applies
the lemma to the second row's residual parse in a two-binding `Integer` let.
Lean 4.8.0 built `NLisp.ExpansionLowering`; direct `NameLowering.lean`
elaboration passed, and the axiom audit is `[propext, Quot.sound]`. This gives
the induction step needed to prove typed-type/source-row alignment at arbitrary
indices. That arbitrary-index composition and source lexical path visibility
remain open.

The recursive step is now closed by
`ExpansionLowering.readBindings_get?_typed_row`. With a successful
`readBindings` parse at fuel `fuel + index + 1`, selected identity/type and
initializer columns at that index yield the exact source binder/type row,
matching binder ID, and `readType fuel` result for the raw type node. Thus the
fuel decrease for every preceding parallel-let row is explicit in the
statement. A two-row regression selects index 1 and confirms the source type
node reads as `Integer`. Lean 4.8.0 build of `NLisp.ExpansionLowering` and
direct `NameLowering.lean` elaboration pass; `#print axioms` reports
`[propext, Quot.sound]`. The type reader used by generated interface metadata
and lexical path visibility still need to be joined to this typed-reader
result.

Inspection confirmed that this remaining type join crosses two different
domains. `ExpansionLowering.readType` produces `Surface.Ty`, which supports
indexed type variables and n-ary function signatures; generated let metadata
uses `MacroContractPreservation.readType`, which produces `TypedExpansion.Ty`,
with binary function arrows and no type-variable constructor. Direct rewriting
cannot connect these outputs. A sound bridge needs an explicit partial
translation for closed runtime types and a reader-agreement theorem on erased
source rows; polymorphic type variables cannot be silently identified with
runtime types.

## Partial type-reader bridge for binding metadata (2026-12-12)

Added `ProofSharing.surfaceTyToTyped?`, a partial translation from
`Surface.Ty` to `TypedExpansion.Ty`. It preserves the closed runtime type
constructors, curries n-ary source function types, and explicitly rejects
source type variables. `sourceTypeAtom_macroTypeReader_agree` proves the
source checker and generated-metadata reader agree on erased atomic built-in
type names. Copilot then refactored the proof into fuel-recursive, syntax-case
lemmas `sourceType_macroTypeReader_agree` and
`sourceTypes_macroTypeReader_agree`. They cover successful closed source
readers recursively, including List, Option, n-ary Function argument lists,
and arbitrary type lists after erasure. The partial translator still rejects
source type variables. Regression examples exercise List, Option, Function,
and a heterogeneous type list; axiom audits for the recursive theorems report
`[propext, Classical.choice, Quot.sound]` with no `sorryAx`. A regression and
axiom audit were added in
`tests/ProofSharing/TypeReaderAgreement.lean`; direct Lean 4.8.0 elaboration
passes, and the audit is `[propext, Classical.choice, Quot.sound]` with no
`sorryAx`. The module is imported by `NLisp.lean` and registered as a focused
proof-sharing CTest.

The reader bridge now handles recursive type syntax, but connecting it to
arbitrary indexed let rows and extracting metadata path visibility remain
open, as does complete T1 composition. A whole `lake build NLisp` attempt
after registering the module was externally terminated with exit 143 after
reaching 70/91 targets, so that attempt does not verify the aggregate build;
the focused module and regression do elaborate successfully.

Follow-up verification: `lake build NLisp.ProofSharing.TypeReaderAgreement`
completed successfully; CMake reconfiguration succeeded; and the registered
test `lean_proof_sharing_type_reader_agreement` passed 1/1 with the already
built library fixture excluded after the recursive proof and composite
regressions were added. `git diff --check` with CRLF-aware whitespace handling
passed. This focused result does not supersede the incomplete aggregate build
result above.

## Recursive source and metadata type-reader agreement (2026-12-13)

The type bridge now has fuel-recursive agreement theorems for `readType` and
`readTypes` when the source type-variable environment is empty. The proof
follows the actual syntax cases for List, Option, and Function, and the
Function case respects the parser's decreasing fuel across both arguments and
result. The partial translation curries the source's n-ary function type;
type variables remain rejected. `readBindings_get?_typeReaders_agree` then
combines `ExpansionLowering.readBindings_get?_typed_row` with the reader
agreement, so any selected successful binding row yields its source type node,
the source type read, and the matching erased metadata read.

The fixture covers atomic, List, Option, n-ary Function, a type list, explicit
type-variable rejection, and a successful `x : Integer` binding row. Axiom
audits for the three reader theorems and row join report
`[propext, Classical.choice, Quot.sound]`; the source and test files contain no
`sorry` or `admit`. Lean 4.8.0 `lake build
NLisp.ProofSharing.TypeReaderAgreement`, direct test elaboration, and focused
CTest (1/1, with the already-built library fixture excluded) pass. CRLF-aware
`git diff --check` passes.

`TypedLetMetadataAgreement.extractLetBindingMetadata_single_row_type_agree`
extends this to the existing generated-let metadata extractor for a single
source row. It proves the extractor reads the same erased type node and returns
the typed form related by the partial translation. An `x : Integer` regression
passes with axiom audit `[propext, Classical.choice, Quot.sound]`; the
`TypedLetMetadataAgreement` module builds. The arbitrary-index extractor to
materialized-interface connection and lexical path visibility remain open,
followed by general T1 derivation transport.
