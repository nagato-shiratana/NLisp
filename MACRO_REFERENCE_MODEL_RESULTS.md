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
- `rankTraceStatus` / `GoodRankTrace`: C traceのrule index列について、静的辺と順位減少を
  各隣接stepで確認する。`rankTraceStatus_proven` はこの条件から `proven` を導く。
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
