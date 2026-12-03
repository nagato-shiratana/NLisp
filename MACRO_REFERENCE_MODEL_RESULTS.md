# Macro reference model: implementation status

## Proof completion boundary

この文書は、Lean参照モデルと実C実装の完全な同値性を証明したものではない。
現在の形式証明目標には実Cの展開処理全体との対応も含まれるため、経験的bridgeや
条件付きtrace adapterをその証明の代わりとして扱わない。特に、Cの`copy_template_inner` /
`check_macro_call`からLeanの`Operations` / `CStep`へのsimulation、C側の生成node・copy depth・
expansion limitを含む状態対応、および各実C edgeから型付きedgeを構成する証拠は未完成である。
加えて、既存の参照実行器`run`は残りの展開fuelを`stepAtStructural`へ渡し、その値を
template copyの再帰fuelにも使う。一方Cではmacro expansion数と`copy_depth`が独立しており、
既定値もそれぞれ10000と128である。`MacroReferenceModel`にはこの二つを分ける
`runAtCopyFuel` / `CTraceAtCopyFuel`を追加した。完了した独立fuel実行から有限traceを構成し、
各edgeを`Expands`へ写し、実行結果全体について`Expands`を導く定理もある。旧`run`から独立fuel版
への移行は一般には成立しない（Cの固定copy-depth上限と、各stepで減る再帰fuelは異なる）。
型付き側では、adapterがedgeごとの証拠を供給する条件のもと、任意の有限`CTrace`からroot location・
typed root step・C遷移・Lean遷移を保持する`CTypedLocatedMachineTrace`と`Expands`を構成できる。
実C edgeからadapterの証拠を構成するsimulationは未完成である。

Cの`macro_trace`配列は逐次書換えedgeの記録ではなく、`check_macro_call`の完了イベント列である。
`call_id`は引数検査の前に割り当てられるが、イベントは引数およびコピー後の構文の再帰検査が
成功した後に末尾へ追加される。そのため、入れ子macroでは`sequence`順が親子の書換え順と逆になる。
またイベントの`substitution`は`expanded=false`でコピー直後の木を出力し、`result`はその木の
子nodeに設定された`expanded`をたどって再帰展開後の木を出力する。従って、配列をそのまま
`CTrace`に読み替えることはできず、親子イベントと途中木を復元する証明が必要である。C exporterは
`parent_call_id`、親の`argument`検査中か`expanded_output`検査中かを表す`parent_phase`、および
macro引数のindexと親context root内の`parent_path`も出力する。Python bridgeはイベント列から親子forest
を復元し、親が子より後に完了すること、contextタグの整合性、pathが示すnodeと子eventの入力一致を検査
する。`CExpansion.Contextualizes.lift_expands`は、このpath位置にある部分木の`Expands`をroot全体へ
持ち上げる。これらは証明に必要な情報と補題を用意した段階であり、C event forestから全edgeの証拠を
自動構成するLean定理はまだない。

`NLisp.MacroReferenceModel` は、decode・型付け済みの `CMacroCopy.Tree` を入力として、
関数本体相当の構文木を左端・深さ優先で走査する小さな参照実行器である。

## 実装済み

- `tryRoot` / `stepAt` / `run`: ルール照合、hygienic copy、生成された呼び出しの反復展開。
- `RunResult.completed`: redexがなくなった結果。
- `RunResult.fuelExhausted`: redexが残ったまま展開fuelを使い切った結果。
- `RunResult.failed`: ルール照合後のcopyが失敗した結果。
- `normalize`: atomの`origin`と`token`を比較から除外する正規化。
- `compare`: C結果とLean結果の正規化済み構文を比較する型。
- `rankStatus`: `MacroTermination.checkRanks` が通った場合だけ `proven`、それ以外は `unproved`。
- `rankTraceStatus` / `GoodRankTrace`: ひとつの線形call chainのrule index列について、静的辺と
  順位減少を各隣接stepで確認する。`rankTraceStatus_proven` はこの条件から `proven` を導く。
- `rankEventEdgesStatus`: C traceの完了イベント列を隣接比較せず、call IDから復元した実際の
  `(child rule, parent rule)` 辺をLeanで静的graphへの所属と順位減少について検査する。
  兄弟呼び出しを含む呼び出し木にも使える。`checkRanks_subset` は、検査済み静的graphの
  辺部分集合に対して順位減少が保たれることを示す。
- `no_infinite_wellFounded_chain`: rankをNat値に限定せず、任意のwell-founded関係で
  減少する無限状態列が存在しないことを示す。fuel rankはこの一般形の特殊ケースである。
- `tools/macro_reference_bridge.py`: C `export-core` のJSON `macro_trace`を読み、Leanソースを
  自動生成して各traceの`input`を参照モデルへ入力し、Cの`result`と正規化キーを比較する。
  観測した各macro eventについては、実際のCルールから`matchRule`成功、Cのfresh範囲での
  `copyWithMacros`出力、および`Expands.macroStep`を証明するLean宣言も生成する。子eventでは
  `parent_path`による入力tree選択と`expands_at_treeAtPath`による親treeへの持ち上げも証明する。
  `expanded_output`の直接の子については、outer macro stepと子のcontextual expansionを
  `expands_macroStep_with_nested_output`で合成する証拠も生成する。
  共通prefixを持つ任意個数の`expanded_output`子eventについては、`ListExpansionUpdates`で
  順に置換し、そのlist展開を共通親pathへ持ち上げる証拠も生成する。これは任意のC traceや
  argument-phaseの複製hole展開を合成する一般trace変換ではない。
  追加で、子を持たないargument eventのみからなる親macroについては、argument式中の観測pathを
  `PathExpansionUpdates`で更新して`matchRule`と`copyWithMacros`を再証明する。その結果、argument
  subtreeがtemplate holeで複数回コピーされる場合もcopy計算から出力を導く。event自身に子を持つ
  nested callやoutput childとの混在は未対応である。
  これは与えられた実行traceのevent証明であり、全templateの網羅証明やevent列の一般合成ではない。
  同時に既存のtermination planからedges/ranksを取得し、逆順C traceをLeanの
  `GoodRankTrace`として検査する。

型保存・束縛保存の追加定理は、Lean上の`TypedMacroStep`と
`ScopedSyntax.Embedding`／`Embedding.weaken`に対する保存性を示す。
対象サブセットについては、`SupportedTemplate.shapeCorresponds` がCの穴tokenを
名前ベースのtyped holeへ対応付け、`copyWithMacros_hole_occurrence_corresponds` が
token=1/2等の各出現を同じ捕獲構文へ接続する。`output_corresponds_of_template_copy` と
`CTypedStep.ofRoot_withTemplateCertificate` は、template copy certificateとtyped output
treeからC出力対応を構成する。`CTypedTrace.moreCertified` は構成済みstepを有限traceへ積む。
これは明示的な対象サブセットの接続であり、C展開器全体の型保存・束縛保存証明ではない。

`MacroContractPreservation.CTypedStep` は、C stepのrule membership、`matchRule`成功、
`copyWithMacros`成功を記録し、これらから実際の`Expands.macroStep`を構成する。
追加条件として、テンプレート内で2回以上使うtyped hole、そのhole値と型付き置換の対応、
scopeのdistinctnessを持つfresh binderを要求する。`c_step_simulates_typed_step`は
このrecordから展開関係、型付き出力の型、C出力と型付き出力の対応を導き、
fresh binder追加後も既存参照先のbinding IDが保存される。
`CTypedTrace`と`c_typed_trace_simulates_expands`は、こうしたstep列を`Expands`へ合成する。
`TypedTraceAdapterFor`はedge関係を抽象化し、独立fuel版の有限traceから型付きtrace、Lean側の
遷移trace、終端状態対応、および`Expands`を構成できる。ただしこれはedgeごとのtyped境界証拠を
adapterに要求する定理であり、C実装からその証拠を作る定理ではない。
構造的な`CStep`向けには`CTypedLocatedMachineTrace`と
`CTypedLocatedTransitionAdapter.produce_typed_located_cTrace`を追加した。これによりadapterがある
場合、各edgeのroot locationとtyped root証拠をtrace内に保持し、同じC端点間の`Expands`を得られる。
実Cの各edgeにtyped root証拠が存在すること自体は、まだ証明していない。

`tryRoot_progressed_decomposition` と `RootExpansionEvidence` は、参照実行器のroot成功から
rule membership、`matchRule`、穴環境、template、`copyWithMacros`成功を構造化して取り出す。
`CTypedStep.ofRoot` はこのC側証拠を再解析せずtyped境界へ渡す。整数＋複製サブセットでは、
hole/literalのcopy対応、型付き複製条件constructor、fresh binder証拠を実際のstep構成経路へ
接続している。

match copyについては、既存の`RecursiveMacroCopySource`をadvance 0の
`RecursiveMacroCopyProfileSource`へ写し、旧`RecursiveMacroCopyCaseSources`から
`deriveRecursiveMacroCopyProfileCaseSources`の受理を導く接続を追加した。
`CTypedMatchCasesCopyEvidence.finalCounterAndBinderTokens_ofRecursiveSources`は、成功済みmatch
copyの分解証拠とscrutinee/caseの構造sourceから、scrutinee advance、case bodyとpattern binderを
含むcase advance、最終fresh counter等式、実際にコピーされたcase出力のbinder-token証拠をまとめて返す。
root-indexed版は`CTypedMatchCasesCopyEvidenceAt`の穴環境・scrutinee・初期fresh counterの等式を
使って、同じ証拠をroot evidence由来のcopy packageへ移送する。
この接続が扱う既存case sourceのbodyはcounter-neutral treeおよびliteral macro callの再帰文法であり、
case pattern binderの割当数は正確に数える。scrutineeとcase source自体は依然として引数であり、
任意の成功`RootExpansionEvidence`だけからそれらの構造sourceを導く定理ではない。
また、lambda/let/matchを含む任意のallocating case bodyをこの旧case sourceから構成するものでもない。
その一般化には、成功した各body copyからdeep profile classifierの受理を導く完全性定理が残る。

この完全性に向けた補題として、symbolic fuel・origin・renames・freshを保ったatom copy成功から、
advance 0のdeep profileと`final = fresh`を同時に得る
`copyWithMacros_atom_hasDeepProfile`を追加した。また、macro名と同じ名前のholeがある場合、
special formでないmacro名と同じ名前のholeがあるリストcopyは、arityにかかわらずliteral
macro-call dispatchではなく通常の`copyMany`へ進むため、deep classifierにこの経路を反映した。
`copyWithMacros_short_macroHole_success_hasDeepProfile`と
`copyWithMacros_long_macroHole_success_hasDeepProfile`で、symbolic origin/freshを含む1・2引数の
実copy成功とprofile受理をビルド検証した。
加えて、通常のliteral macro-call dispatchについても、`copyWithMacros_literalMacroCall_atom_success_hasDeepProfile`
がfuel 3・symbolic origin/freshでatomic argument copyとdeep classifier受理を確認し、
`copyWithMacros_literalMacroCall_atom_success_implies_deepProfile`はsymbolic fuel/origin/fresh/final/copiedの
任意の成功copyから、caller-supplied profileなしで同じshapeのclassifier受理を導く。
これはcopy成功から任意のscrutinee/case body profileを導く定理ではなく、lambda・let・matchを
含む任意の再帰的copy成功への一般化は未完了である。
加えて、`copyManyWithMacros_atomList_deepProfiles_ofSuccess`は任意のsymbolic fuel/origin/renames/freshで
atom列の`copyMany`成功からdeep tree-list classifierの受理を導く。これは実copy成功を前提にした
source-free profile生成の最初のlist再帰例である。
case列については、`copyCasesWithMacros_deepProfiles_ofBodyCopyProfiles`が copier 自身の
`CaseRows` と逐次 copy 結果を使い、各bodyのcopy成功からprofile受理が得られるときに全case列の
classifier受理を導く。これでpattern binderとtail counterの合成部分は切り出せたが、任意bodyの
copy成功からdeep profile受理を導く initializer 完全性定理が依然として必要である。
let initializerについても、`copyBindingsWithMacros_deepProfiles_ofValueCopyProfiles`が
`BindingRows`、binder copy、value copy、tail copyを合成する。caseとbindingの両補題はsymbolic fuelと
rename/fresh環境を保つ形で`NLisp.MacroContractPreservation`のbuildに通っている。

deep classifier の fallback 層については、単純な `unfold` や広い `simp` 展開は失敗したが、
生成済みの `_mutual.eq_1`、`WellFounded.fix_eq`、`PSum.casesOn` を順に適用することで、
任意の `RecursiveMacroCopyProfileSource` から deep classifier の受理を導く
`deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource`
を追加した。既存の `RecursiveMacroCopySource.toProfileSource` と組み合わせれば、旧
counter-neutral tree／literal macro-call sourceもdeep classifierで受理される。この接続は
profile sourceを与えた場合のtransport問題を解消するが、sourceの自動生成までは示さない。
atom引数が任意個のliteral macro callも構造sourceから受理される。
また、lambdaのbodyがatomまたはflatなatom listの場合は、成功copyからparameter名の構文妥当性と
distinctnessを回収し、deep classifier受理と`final = fresh + parameters.length`を同時に得る
`copyWithMacros_lambda_atomicBody_success_deepProfile_and_counter`と
`copyWithMacros_lambda_atomListBody_success_deepProfile_and_counter`を追加した。symbolic fuel、
origin、renames、freshはcopy premise内に保たれ、parameter evidenceをcallerに要求しない。
flat listのsequential copy counterもatomごとのprofile sourceから合成する。nested treeやmacro-callを
含む任意の再帰bodyのsource-free profile生成、およびbinder-token freshness証明全体の自動化は未完了。
公開 initializer だけを旧 classifier→deep fallback の wrapper にする refactor も試したが、
相互再帰する tree/case/binding fold が fallback 側の initializer 結果を参照するため、
既存の各 composition theorem と型が揃わず失敗した。この変更は戻した。入口の wrapper で済ませず、
相互再帰する fold 全体を同じ dispatcher に揃える必要がある。
その後、wrapperを追加せず、同じ相互再帰 initializer の option chain で旧 profile classifier を
deep-only fallback より先に確認する形へ変更し、`NLisp.MacroContractPreservation` の build に
成功した。これで旧 `RecursiveMacroCopyProfileSource` 文法が持つ受理経路を deep tree/case/binding
foldでも共有する。今回追加したsource→deep transport補題を含め、同moduleのbuildは成功した。
ただし成功copyから当該source evidenceを自動生成する完全性定理は未証明で、let/match deep-only
dispatchも引き続きsource-freeのinitializer導出を要する。

ただし、一般templateについての対応証拠を全種類の`matchRule`結果から自動生成する規則網羅と、
実C実行からadapterを構成するCコード全体の定理はまだない。したがって完成した
のは**明示的なtyped-hole／複製／fresh-binderサブセットの構造的シミュレーション境界**であり、
対象外のC stepまで条件を満たすとは主張しない。

この `proven` は、与えられた静的グラフと順位列が全辺で減少することだけを意味する。
任意の実展開列がそのグラフに対応することや、C実装全体の正しさは主張しない。

## 再現コマンド

```sh
PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" .tools/lean-4.8.0/bin/lake build NLisp.MacroReferenceModel
PATH="$PWD/.tools/lean-4.8.0/bin:$PATH" .tools/lean-4.8.0/bin/lake env lean tests/MacroReferenceModel.lean
python3 tools/macro_reference_bridge.py ./build/nlisp examples/recursive_expansion.nlisp \
  --lake .tools/lean-4.8.0/bin/lake --fuel 64
```

専用テストは、整数式の穴1個をテンプレートで2回使い、lambda binderを1個freshenする固定ケースを含む。

## 実装上の境界

1. Cの成功、資源上限による`Unknown`、型／形状失敗の分類、同一fuelでのLean実行、
   意図的な不一致検出、rank未証明診断は実装済みで、CTestに登録済みである。
2. C側がdecode・型付け以前で失敗してmacro redexを復元できない場合も、Lean側で
   外部入力失敗を`RunResult.failed`として評価し、C側の`failed`と比較する。
   この場合は構文展開結果の比較ではなく、開始前失敗の分類比較になる。
3. `goodRankTrace_noInfiniteChain` により、`GoodRankTrace`が静的Calls辺列である限り
   無限chainがないことはLeanで証明される。一方、任意のC実装traceが常にこのtrace列へ
   対応するというCコード全体のシミュレーション証明は未完成であり、goalの完了条件に残る。

## 2026-12-03: real C match fixture

`examples/match_macro_rows.nlisp` exercises the C match checker/copier on `Nil` and
`Cons head tail` cases, with a nested literal macro call in each body. The command
`./build/nlisp check examples/match_macro_rows.nlisp` reports `ok`. Running
`python3 tools/macro_reference_bridge.py ./build/nlisp examples/match_macro_rows.nlisp --lake .tools/lean-4.8.0/bin/lake --fuel 64`
compares all three C macro events successfully (`all_equal: true`, three edge certificates,
two nested-output compositions; static graph and rank-list checks pass). Independent Lean
replays start with each C event's `fresh_start`; previously they started at zero, causing fresh
pattern names to disagree in the aggregate result despite valid event certificates. Rank
validation now uses the C events' actual `(child rule, parent rule)` call-tree edges instead of
assuming adjacent completion events form a call chain. The Lean checker verifies that every
event edge belongs to the static graph and decreases the supplied rank; the fixture reports
`rank_status: proven`. This is a reproducible C/reference-model comparison, not a typed proof
for arbitrary `Nil`/`Cons` executions. The new root-derived theorem
`RootExpansionEvidence.atomScrutinee_twoPatternLiteralMacroAtomArgsProfiles` covers the same
source shape: an atomic scrutinee, a constructor-only first pattern, a second constructor pattern
with atom binders, and literal macro calls over atom arguments in both bodies. It derives the
scrutinee and both sequential case profiles from successful `RootExpansionEvidence`; the
case-scan theorem recovers pattern parsing/distinctness and threads the fresh counter. Both
list-scrutinee and atom-scrutinee typed dispatcher wrappers now compile. The atom wrapper
packages the successful scrutinee/case copies, derives binder-token evidence and the final
counter equation, and constructs a `CTypedStep`, given typed-output correspondence, duplicate-hole
evidence, and a scope boundary. Automatic derivation of those typed-output and scope premises,
and connection of the real C event rows to this typed wrapper, remain open.

The supported body family now also includes a literal macro call with one nested
counter-neutral atom-list argument. `deriveDeepProfile_literalMacroCall_atomListArgument` builds
the ordinary-list and macro-call sources from the syntax, and
`copyCasesWithMacros_twoPatternLiteralMacroAtomListArgs_success_profiles` derives two pattern-row
profiles from the successful case scan. The root-derived atom-scrutinee theorem and its typed
`CTypedStep` wrapper compile for this shape. The C fixture `examples/match_macro_nested_args.nlisp`
passes `./build/nlisp check`; its bridge run compares all three events (`all_equal: true`), proves
the static graph and rank checks, and composes the two nested-output edges. This extends the
enumerated example family by one list nesting level; it does not prove arbitrary nested bodies or
automatically derive the typed-output and scope premises.

`deriveDeepProfile_literalMacroCall_atomListArguments` generates source/profile evidence for any
finite sequence of counter-neutral atom-list arguments. This family is connected through
`copyCasesWithMacros_twoPatternLiteralMacroAtomListArgsRows_success_profiles`,
`RootExpansionEvidence.atomScrutinee_twoPatternLiteralMacroAtomListArgsRowsProfiles`, and the
typed `CTypedStep` dispatcher. The multi-argument fixture
`examples/match_macro_multi_nested_args.nlisp` passes C checking; its bridge compares all three
events (`all_equal: true`), proves graph/rank checks, and composes two nested-output edges. This
still limits each macro argument to a one-level atom list and the match to exactly two constructor
rows; arbitrary deeper bodies and automatic typed-output/scope premises remain open.

## 2026-12-03: lambda bodies in two-row match templates

The supported root-derived family now includes two constructor rows whose bodies each have the
shape `lambda parameters result (literal-macro atom-list-argument...)`. The theorem
`RootExpansionEvidence.atomListScrutinee_twoPatternLambdaLiteralMacroAtomListsProfiles` starts
from successful root-copy evidence, decomposes the match copy, and derives acceptance for the
scrutinee and both case bodies. Its case proof reuses
`copyCasesWithMacros_twoPatternLambdaLiteralMacroAtomLists_success_profiles`, which follows the
copier's sequential case scan to obtain pattern-name validity, freshened renames, body copy
success, symbolic fuel, and the final counter. No copy output or profile acceptance flag is an
input to either theorem. The typed dispatcher
`CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_twoPatternLambdaLiteralMacroAtomLists`
uses those derived flags to construct the existing copy package, binder-token and counter
evidence, and a `CTypedStep`. The helper theorem
`CTypedProfileMatchDispatchResult.singleStepExpands` packages that step as a finite
`CTypedTrace` and applies `c_typed_trace_simulates_expands` to produce `Expands`.
Typed output correspondence, duplicate-hole evidence, and the scope boundary are still explicit
semantic premises; the wrapper does not derive them from C execution.

The fixture `examples/match_lambda_macro_body.nlisp` exercises this body shape with a `Nil`/`Cons`
match, lambda binders, and `identity-int` calls. On 2026-12-03, the C checker reported `ok` for
this fixture and for `match_macro_rows.nlisp`, `match_macro_nested_args.nlisp`, and
`match_macro_multi_nested_args.nlisp`. The bridge command with `--fuel 64` exited successfully
for all four fixtures; each reported successful C/reference-model comparison, rank check, and
graph check. `lake build NLisp.MacroContractPreservation` and the root `lake build NLisp` also
completed successfully after adding the root-derived theorem and typed dispatcher.

This remains an enumerated shape, not arbitrary recursive lambda bodies: the lambda parameter
syntax is a flat atom list, the macro's arguments are safe one-level atom lists, and the match has
exactly two constructor rows. Nested trees or macro calls inside the lambda's macro arguments,
let/match inside lambda bodies, and arbitrary-length case lists are outside this new theorem.
The real C fixture is compared through the executable bridge; it is not yet converted
automatically into the typed-output and scope premises required by the typed dispatcher.

The lambda body profile generator was extended one level further with
`CounterNeutralMacroTree`/`CounterNeutralMacroTrees`: these describe recursively nested
counter-neutral lists and literal macro calls as a syntax grammar, then convert into the existing
zero-advance profile sources. `deriveDeepProfile_literalMacroCall_recursiveNeutralArguments`
and `copyWithMacros_lambda_literalMacroRecursiveNeutralArgs_success_deepProfile_and_counter`
now derive a lambda's profile acceptance and binder-only final-counter equation when its literal
macro arguments satisfy that grammar. The target module and root `lake build NLisp` both pass.
The first version of this recursive-argument lemma was not yet threaded through the two-row
case-scan, root-derived dispatcher, or typed wrapper. The following additions close those links
for the same restricted recursive grammar and add a matching C fixture.

The same syntax-to-profile conversion now also yields a symbolic-fuel counter
lemma for a literal macro call with recursively neutral arguments:
`copyWithMacros_literalMacroCall_recursiveNeutralArgs_counter` derives
`final = fresh` directly from the generated profile source and successful copy.
`copyWithMacros_literalMacroCall_recursiveNeutralArgs_success_profile_and_counter`
packages that equation with deep-classifier acceptance, so it can serve as a
case-body copy/profile callback. Both carry arbitrary `fuel`, `origin`, rename
environment, and fresh counter; the recursive-neutral argument grammar and
macro dispatch facts remain explicit premises. This is a bounded callback,
not the missing copy-success completeness theorem for arbitrary nested trees
or allocating nested `match`/`let` forms.

That callback is now composed across two constructor rows by
`copyCasesWithMacros_twoPatternRecursiveNeutralMacroCallProfiles`. Both case
bodies may be literal macro calls with arbitrary recursively neutral argument
trees. The proof reads the sequential body-copy and binder-distinctness facts
from the successful `copyCasesWithMacros` decomposition, then derives the
combined deep case profile without a caller-supplied profile flag. It remains
bounded to this two-row shape and the explicit recursive-neutral grammar.

The recursive grammar is now connected through the full two-row lambda path. `copyCasesWithMacros_twoPatternLambdaRecursiveNeutralArgs_success_profiles`
uses each successful row body copy and the copier's sequential pattern/fresh-counter decomposition;
`RootExpansionEvidence.atomListScrutinee_twoPatternLambdaRecursiveNeutralArgsProfiles` derives both
profile flags from the successful root copy; and
`CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_twoPatternLambdaRecursiveNeutralArgs`
constructs the corresponding typed dispatch result. Its `CTypedStep` can use
`CTypedProfileMatchDispatchResult.singleStepExpands` to obtain the one-edge finite trace result.
As before, typed output correspondence, duplicate-hole evidence, and scope boundary are explicit
semantic premises.

The fixture `examples/match_lambda_recursive_args.nlisp` places another `identity-int` call inside
each lambda body's arithmetic argument. `./build/nlisp check` reports `ok`; the bridge with fuel 64
reports five events, `all_equal: true`, two nested-output compositions, two argument compositions,
and a proven graph check. Its rank status is `unproved` (the rank check itself completes), so this
fixture is evidence for C/reference-model replay, not a termination-rank result. The Lean target
module and root `lake build NLisp` both pass with the generic recursive-argument case/root/typed
theorems. The grammar still excludes allocating lambda/let/match forms inside macro arguments,
arbitrary case counts, and automatic construction of the typed output/scope premises from C events.

The fixture `examples/match_let_macro_body.nlisp` exercises both match rows with a `let` binder,
a literal macro call in the initializer, and another literal macro call in the body. `./build/nlisp
check` reports `ok`; the C↔Lean bridge reports five events, `all_equal: true`, four edge compositions,
and proven graph and rank checks. This is runtime comparison evidence only: the existing
root-derived typed match theorem does not yet derive recursive profiles for these let case bodies,
nor infer typed-output and scope premises from C events.

## 2026-12-03: bounded let case-body profile dispatch

`NLisp/MacroLetProfileBridge.lean` now proves the let-body classifier acceptance
from syntax for a one-binding `let` whose initializer and body are literal
`identity` calls, and combines it with a successful symbolic-fuel copy to
recover the fresh-counter equation. The root-derived theorem
`RootExpansionEvidence.atomScrutinee_defaultOneBindingIdentityLetProfiles`
then discharges both deep profile flags for an atomic scrutinee and one default
case containing exactly that let shape. Its typed dispatcher constructs the
case-copy package, binder-token evidence and counter equation from the root
copy, builds a `CTypedStep`, and its `singleStepExpands` theorem yields the
one-edge finite-trace `Expands` result. The isolated target and root
`lake build NLisp` both pass. Replaying
`examples/match_let_macro_body.nlisp` at fuel 64 reports five traces,
`all_equal: true`, four edge compositions, and proven graph/rank checks.

This is an enumerated default-case theorem, not yet a proof for the fixture's
two constructor rows. The typed output read/correspondence, duplicate-hole
condition and scope boundary remain premises, while the fixture is runtime
C↔Lean evidence only. Arbitrary successful nested lambda/let/match bodies,
general case-list profile completeness, and deriving those typed/scope premises
from C events remain open.

The two-row gap for this let shape is now closed. The helper
`deriveDeepCaseProfiles_twoPatterns_ofBodyProfiles` combines generated body
profiles for a constructor-only first row and a constructor-plus-atom-binders
second row. The root theorem
`RootExpansionEvidence.atomScrutinee_twoPatternOneBindingIdentityLetProfiles`
discharges profile acceptance for the atomic scrutinee and both let bodies;
`CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomScrutinee_twoPatternOneBindingIdentityLet`
then decomposes the successful symbolic-fuel root copy into the scrutinee and
sequential two-row copy, derives fresh-counter and binder-token evidence, and
constructs the `CTypedStep`. The dispatch result's `singleStepExpands` theorem
supplies the finite-trace `Expands` result. The C fixture's `Nil` and `Cons`
rows have this same surface form. The target and root builds pass, and bridge
replay again reports five traces, `all_equal: true`, four edge compositions,
and proven graph/rank checks. Typed output, duplicate-hole and scope premises
are still not derived from C events; arbitrary nested body completeness and
general case-list length remain open.

The restricted row-count limit has now been removed for this let family.
`OneBindingIdentityLetCaseRow.deepProfiles` generates case-profile acceptance
for any finite list of rows, each consisting of a nonempty constructor pattern,
zero or more atom binders, and the generated one-binding let body.
`RootExpansionEvidence.atomScrutinee_oneBindingIdentityLetRowsProfiles`
derives the profile flags for that list from the root template shape, and
`CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomScrutinee_oneBindingIdentityLetRows`
handles any list of at least two such rows. Its proof uses the existing
match-tree copy decomposition for the first two rows plus the tail, preserving
symbolic fuel and the sequential fresh counter, then constructs the binder
token evidence and typed step. The existing `singleStepExpands` theorem gives
the finite-trace `Expands` result. This removes the arbitrary case-count gap
only for this specific let body and atom-scrutinee grammar; arbitrary nested
bodies and C-derived typed/scope premises remain open.

The scrutinee family is also extended to a literal macro call with a single
atomic argument. The wrapper
`CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_literalMacroCall_atomArg_oneBindingIdentityLetRows`
constructs its neutral argument evidence internally, derives the scrutinee
profile and arbitrary-length let-row profiles, then delegates to the existing
root-derived list-scrutinee dispatcher. The result includes sequential copy,
counter and binder-token evidence and obtains `Expands` from
`CTypedProfileMatchDispatchResult.singleStepExpands`. The new C fixture
`examples/match_macro_scrutinee_let_rows.nlisp` exercises an
`identity-list` macro call as the scrutinee plus two let-body rows; C checking
reports `ok`, and fuel-64 bridge replay reports six traces, `all_equal: true`,
five edge compositions, and proven graph/rank checks. This C replay validates
the runtime/reference-model path. It does not turn that concrete trace into
the typed premises, which remain explicit inputs to the Lean dispatcher.

Case bodies can now also be drawn from a small generated grammar that mixes
the one-binding let above with a lambda whose body is a literal macro call.
The lambda source is built from its integer-typed atom parameters, the
distinct-name fact, and recursively counter-neutral macro arguments; the row
list theorem combines these body profiles for any finite case list. The
generated-row typed wrapper feeds those profile results to the existing
root-derived list-scrutinee dispatcher. The fixture
`examples/match_macro_scrutinee_lambda_rows.nlisp` combines an
`identity-list` scrutinee with two lambda rows and nested `identity-int`
calls. C checking reports `ok`; fuel-64 bridge replay reports four traces,
`all_equal: true`, three edge compositions, and proven graph/rank checks. The
lambda variant is now part of the Lean profile grammar, but its grammar
membership evidence is still explicit in the row descriptor; this is not yet
an automatic classifier for arbitrary successful nested copies.

Bridge regression coverage now also includes the existing nested examples
`match_lambda_macro_body.nlisp`, `match_lambda_recursive_args.nlisp`,
`match_macro_nested_args.nlisp`, and `match_macro_multi_nested_args.nlisp`.
They check C/reference equality, per-edge rank checks, and finite graph
certificates. The recursive-argument lambda fixture has
`rank_status: unproved` for the aggregate call graph even though its individual
`rank_check` and `graph_status` are proven; the test records that distinction
instead of treating aggregate rank status as a finite-trace failure. These
runtime checks do not establish the broader typed match-body theorem, which
still supports only the generated row grammar described above.

The Lean bridge now also has `nestedLambdaMacroCaseBody_deepProfile`, an
explicit generated-profile proof for the recursive argument shape from
`match_lambda_recursive_args.nlisp`: the lambda body calls `identity-int`,
whose argument contains another `identity-int` call under a neutral `+` list.
It builds the recursively neutral syntax evidence and derives acceptance from
the structural source. This proves that nested macro-call arguments fit the
current lambda body grammar; the bridge regression remains a runtime
C/reference replay and does not instantiate the typed dispatch theorem for the
full fixture trace.

`nestedLambdaAndLetRows_deepProfiles` composes that nested lambda/macro body
with a one-binding let body in a two-row constructor case list. The generic
row theorem derives each deep body profile and the case-source classifier
accepts the full list. This extends the proven generated row grammar and
case-list composition; it still depends on positive syntactic dispatch facts
inside each row descriptor and does not recover them from arbitrary C traces.

The generated body grammar now also has a direct literal-macro-call case.
`nestedLambdaLetMacroRows_deepProfiles` verifies a three-row list combining a
direct recursive macro call, a lambda-wrapped recursive macro call, and a let
body. All three row bodies are converted to profile sources and the deep
case-source classifier accepts the complete list. This remains a grammar
indexed theorem: macro-dispatch and recursively neutral argument evidence are
part of the syntax descriptor, while copied output and root copy evidence are
not supplied to profile generation.

`representativeNestedMatchBody_deepProfile` checks a fixed two-constructor
nested match whose scrutinee is a literal macro call and whose case bodies
include literal macro calls, including a nested call argument. The executable
deep classifier accepts this recursive shape. This remains a concrete
classifier check: it is not a theorem deriving the profile from successful
copy evidence, and it does not connect this nested match body to a typed root
dispatch trace. The C fixture `examples/match_nested_macro_calls.nlisp`
replays the corresponding nested match and macro-call behavior against the C
bridge; that runtime comparison is separate from the Lean typed theorem.

The C fixture `examples/match_macro_scrutinee_mixed_rows.nlisp` combines a
literal macro-call scrutinee with a nested macro-call body and a let body in
its two match clauses. C checking reports `ok`; fuel-64 bridge replay reports
six traces, `all_equal: true`, four edge compositions, `rank_check: proven`,
and `graph_status: proven`. The aggregate `rank_status` is `unproved` for this
fixture. The C parser currently requires exactly two match clauses; the
arbitrary-length row theorem above describes the Lean profile grammar and is
not an executable C surface syntax claim for more than two clauses.

The Lean bridge now defines `mixedCFixtureRows` over the actual rule-set macro
names and root hole environment, including the freshly renamed `head` atom in
the let body. `CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_mixedCFixtureRows`
connects that descriptor to a successful `RootExpansionEvidence`: the copy
output, symbolic fuel, sequential counter advance, and binder-token evidence
come from the root decomposition and derived row profiles, and the result
inherits the finite `Expands` theorem. Typed output reading/correspondence,
typed-hole duplication, scope boundary, and literal dispatch facts remain
explicit premises; the C bridge replay itself is runtime evidence and does
not instantiate those typed premises automatically.

The recursive-neutral two-row macro-call case theorem is now reachable from
the generic typed match dispatcher through
`CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_neutralListScrutinee_generatedRows`.
For a neutral list scrutinee and any nonempty generated row list, the wrapper
derives scrutinee and row profile acceptance from syntax descriptors, then
uses the successful root copy to construct sequential case-copy evidence,
fresh-counter and binder-token evidence, a `CTypedStep`, and the one-edge
finite `Expands` result. This covers generated literal macro-call rows with
recursively neutral arguments, and the mixed C fixture wrapper now routes its
literal macro-call scrutinee through an explicit `CounterNeutralMacroTree`
source before reaching this typed dispatcher. `GeneratedMacroCaseBody` also
has a `counterNeutralTree` constructor, so any recursively neutral nested list
or macro-call tree can be used directly as a case body profile. The
`lambdaCounterNeutralTreeBody` constructor composes the same grammar under a
lambda and derives parameter names, distinctness, and the binder-count
advance from its descriptor, allowing arbitrary neutral nested trees in the
lambda body. The new `oneBindingNeutralLet` constructor likewise permits
recursively neutral trees in both the initializer and body; its profile proof
composes the initializer advance, one fresh token for the binding, and the
body advance using the existing let counter theorem. Thus nested literal macro
calls and neutral lists can occur on either side of the let binder. These
constructors still exclude nested allocating forms such as `match` from the
neutral children. Template-shape equality, macro/special-form facts, typed output
correspondence, duplicate-hole evidence, and scope boundary remain explicit;
allocating nested `match` is outside this neutral-tree constructor and nested
`match` is not yet a generated case-body constructor.

To reuse the existing match-aware counter theorem together with arbitrary
recursive literal macro-call profiles, `deriveGeneratedMatchMacroProfile`
composes the two classifier layers. Its match and case-row branches recurse
through the combined classifier, so an allocating match can occur inside a
match case body while each row contains nested literal macro calls. The
`representativeNestedMatchInsideRow_generatedMatchMacroProfile` theorem checks
a concrete two-level match and constructs the classifier result from syntax.
`GeneratedRecursiveMatchBody` and `GeneratedRecursiveMatchRows` now encode
that nested case-body shape recursively, and
`representativeNestedMatchDescriptor_generatedMatchMacroProfile` checks the
descriptor form against the combined classifier. More directly,
`GeneratedRecursiveMatchBody.counterEvidence` and
`GeneratedRecursiveMatchRows.caseSources` build initializer counter evidence
and case binder profiles by recursion over the descriptor, reusing the
existing successful-copy counter theorems. The concrete two-level example
`representativeNestedMatchInsideRowDescriptor_hasCounterEvidence` checks that
recursion. `CTypedStep.withAutoMatchTemplateOfGeneratedRecursiveRows` then
consumes these sources with a successful root copy to produce the typed match
dispatch result, including binder-token evidence, fresh-counter equation, and
the finite `Expands` witness. Its scrutinee is now another recursive body
descriptor; the generated counter proof covers the supported lambda, let,
literal macro-call, neutral-tree, and nested-match forms, including fresh
tokens allocated while copying the scrutinee. The descriptor must establish
that its tree equals the list-valued scrutinee expected by this match-copy
package. `representativeNestedMatchAllocatingScrutineeDescriptor_hasCounterEvidence`
checks the recursive profile construction when that scrutinee is a
one-parameter lambda and therefore allocates a fresh token. The match requires
at least two constructor/default rows, and nested match heads must be dedicated
nonmacro, nonhole heads. For the same-scope case, the dispatcher now takes
`source = target` and scope validity, then constructs the identity embedding
and `.noFreshBinder` boundary internally; the caller no longer supplies a
`CTypedScopeBoundary`. Typed output reading/correspondence, same-scope/validity
facts, and an optional typed-hole duplication witness remain inputs. This
entry point has not yet been instantiated by a closed Lean theorem for every C
fixture. The target module and root `lake build` both pass after this
extension. The C↔Lean bridge suite passes,
including replay of the nested-match and lambda/let fixtures; this runtime
replay remains distinct from a closed Lean theorem for the exact C fixture.

`CTypedStep.tryAutoMatchTemplateOfRoot` now parses the match form directly from
the successful root template. It runs the recursive counter-profile classifier
on the scrutinee and all case rows, constructs the match-copy decomposition
from `RootExpansionEvidence`, and derives counter and binder-token evidence
without caller-supplied recursive source descriptors or profile acceptance
flags. It also reads the copied output and checks its erased term against the
supplied typed contract. Its current typed boundary is same-scope and requires
target-scope validity; the output reader must accept the copied tree, and the
match head must be the dedicated nonmacro, nonhole `match` form. The API
returns `none` for unsupported root-template shapes or failed profile
classification. Closed theorems now apply this fully automatic entry point to
the exact typed nested-row fixture and its two-row let-body companion; these
do not cover the entire grammar accepted by the classifier.

The C fixture `examples/match_typed_nested_rows.nlisp` adds a typed-output
case where both rows contain literal `identity-int` calls and the full row
contains a freshly renamed binder. Its three-edge C↔Lean replay reports
`all_equal: true`, `rank_check: proven`, and `graph_status: proven`; it passes
`tests/macro_reference_bridge.py` as part of the bridge suite. The companion
Lean module `NLisp/MatchTypedNestedRowsProof.lean` constructs the fixture's
`RootExpansionEvidence` and exact copied tree by closed reduction (`rfl`), and
proves that the output reader returns an integer expression whose erasure is
the expected typed match. The reader extraction uses a generic option-mapping
lemma to avoid unfolding the large recursive reader. `native_decide` confirms
that the recursive profile classifiers accept this fixture's scrutinee and
complete case-row list. The same module checks a lambda body containing a
literal `identity-int` call over a neutral `+` expression and a let body with
literal macro calls in both initializer and body; their mixed constructor
rows are accepted by the recursive case-profile classifier. These are
classifier-acceptance facts, not additional root-dispatch trace theorems for
those particular lambda or mixed-row fixtures.

The reader/typed-contract correspondence also constructs a typed C-step from
the root, and `typedRowsTypedCStep_expands` connects that general root-step
constructor to a one-edge finite trace and `Expands`. The lower-level
`CTypedStep.tryAutoMatchTemplateOfRootWithRead` is now also proved successful
for this fixture: the proof extracts concrete profile witnesses from the two
`isSome` theorems, rewrites the dependent option branches, and reduces the
symbolic fuel branch. `typedRowsWithReadDispatch_expands` then uses the
dispatch result's `singleStepExpands` theorem to connect the generated match
copy evidence to a finite `Expands` trace. This lower-level entry point still
receives the typed output expression and its reader/correspondence proofs. A
generic `FromReadResult` lemma equates its success condition with the outer
reader wrapper without unfolding the recursive reader. Using that lemma and
the fixture's reader theorem, `typedRowsAutoDispatch_succeeds` proves the
outer `CTypedStep.tryAutoMatchTemplateOfRoot` succeeds while reading and
validating the typed output internally. `typedRowsAutoDispatch_expands`
connects that actual automatic dispatch result to a finite trace and
`Expands`. A direct `#eval` of the dispatcher's `isSome` remains unavailable
because the result contains proof data and has no executable code; the fixture
claim is established by the Lean kernel theorem instead.

The companion module `NLisp/MatchTypedNestedLetRowsProof.lean` adds a second
self-reading dispatch theorem for a two-row list match whose case bodies each
contain a one-binding let and literal macro calls in both initializer and
body. It proves the concrete sequential fresh-token result (four binders,
counter 5 through 9), reader-based typed-output recognition, successful
automatic dispatch, and `Expands`. The C fixture is
`examples/match_typed_nested_let_rows.nlisp`. This is one enumerated shape; it
does not establish completeness for arbitrary let nesting or extraction of
all typed/scope premises from arbitrary C traces.

`NLisp/MatchTypedLambdaRowsProof.lean` now proves the same self-reading
dispatch chain for `examples/match_typed_lambda_rows.nlisp`. Its first row's
lambda calls `identity-int` on the lambda parameter; its second row calls it
on the freshly bound pattern variable. The concrete root copy allocates the
first lambda binder, two pattern binders, then the second lambda binder,
ending at fresh counter 9. The proof checks that the reader returns the
expected function-typed output, proves automatic dispatch succeeds, and gets
a finite `Expands` trace from the resulting typed step. C checking and bridge
replay pass with three equal traces and proven rank/graph checks. This remains
an enumerated lambda shape, not completeness for every nested lambda/copy.

`NLisp/MatchTypedNestedMatchRowsProof.lean` adds a nested-match case body to
the same root-derived path. The inner match has a copied list scrutinee and a
constructor row with two fresh binders; those are allocated before the outer
second row's binders. The proof checks the exact copied tree and final fresh
counter, verifies the integer reader output, proves the self-reading
dispatcher succeeds, and derives an `Expands` trace. Its C fixture
`examples/match_typed_nested_match_rows.nlisp` passes checking and bridge
replay with four equal traces and proven rank/graph checks. The additional
example covers one nested match shape, not arbitrary recursively nested
matches.
