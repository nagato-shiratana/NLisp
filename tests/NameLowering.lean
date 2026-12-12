import NLisp.NamedDecoder
import NLisp.ExecutableLowering
import NLisp.EvaluatorCompleteness

open NLisp

example : Named.decodeExprChecked 1 [] (.atom ⟨"true", none, 0⟩ 0) = some (.bool true) := by
  apply Named.decodeExprChecked_of_decodeExpr_aligned
  · rfl
  · rfl

#print axioms NLisp.Named.decodeExprChecked_of_decodeExpr_aligned

example : Named.decodeExprChecked_int_shape
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"12", none, 0⟩) (selected := 0) (value := 12) (named := .int 12)
    (checked := by decide) (notString := by decide) (notCharacter := by decide)
    (decoded := by rfl) = rfl := by
  rfl

example : Named.lower [7] (.var 7) = .var 0 := by
  exact Named.checked_local_atom_lowering
    (fuel := 0) (headers := []) (variables := []) (locals := [7])
    (allowInference := false) (atom := ⟨"x", none, 7⟩) (selected := 7) (index := 0)
    (.cons (by simp) .nil) (by decide)

example : (Named.decodeExpr 1 [] (.atom ⟨"x", none, 7⟩ 7)).map (Named.lower [7]) =
    some (PolyIR.erase (.var 0)) := by
  exact Named.decodeExpr_local_variable_lowering
    (fuel := 0) (headers := []) (variables := []) (locals := [7])
    (allowInference := false) (atom := ⟨"x", none, 7⟩) (selected := 7) (index := 0)
    (.cons (by simp) .nil) rfl (by decide)

example : Named.decodeExprLoweringAgreement 1 [] [7]
    (.atom ⟨"x", none, 7⟩ 7) (.var 0) := by
  exact Named.decodeExprLoweringAgreement.localVariable
    (fuel := 0) (headers := []) (variables := []) (locals := [7])
    (allowInference := false) (atom := ⟨"x", none, 7⟩) (selected := 7) (index := 0)
    (.cons (by simp) .nil) rfl (by decide)

#print axioms Named.decodeExprLoweringAgreement.localVariable

example : Named.decodeExprLoweringAgreement 1 [] [7]
    (.atom ⟨"x", none, 7⟩ 7) (.var 0) := by
  exact Named.decodeExprLoweringAgreement.checkedLocalVariable
    (fuel := 0) (headers := []) (variables := []) (locals := [7])
    (atom := ⟨"x", none, 7⟩) (selected := 7) (index := 0)
    (.cons (by simp) .nil) (by decide) (by decide) (by simp [Named.readPrimitive])
    (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedLocalVariable

example : Named.decodeExprLoweringAgreement 1 [] [7]
    (.atom ⟨"x", none, 7⟩ 7) (.var 0) := by
  exact Named.decodeExprLoweringAgreement.checkedLocalVariable_of_decoded
    (fuel := 0) (headers := []) (variables := []) (locals := [7])
    (atom := ⟨"x", none, 7⟩) (selected := 7) (index := 0)
    (.cons (by simp) .nil) rfl (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedLocalVariable_of_decoded

example : Named.decodeExprLoweringAgreement 1 [] [7]
    (.atom ⟨"x", none, 7⟩ 7) (.var 0) := by
  exact Named.decodeExprLoweringAgreement.checkedLocalVariable_of_checkedDecode
    (fuel := 0) (headers := []) (variables := []) (locals := [7])
    (atom := ⟨"x", none, 7⟩) (selected := 7) (index := 0)
    (.cons (by simp) .nil) rfl (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedLocalVariable_of_checkedDecode

example : Named.decodeExprLoweringAgreement 1 [] [7]
    (.atom ⟨"x", none, 7⟩ 7) (.var 0) := by
  exact Named.decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecode
    (fuel := 0) (headers := []) (variables := []) (locals := [7])
    (node := .atom ⟨"x", none, 7⟩ 7) (index := 0) (selected := 7)
    (.cons (by simp) .nil) rfl (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecode
#print axioms Named.readPrimitive_ne_var

example : Named.decodeExprLoweringAgreement 1 [] []
    (.atom ⟨"12", none, 0⟩ 0) (.int 12) := by
  exact Named.decodeExprLoweringAgreement.checkedInt_of_checkedDecode
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"12", none, 0⟩) (selected := 0) (value := 12)
    rfl (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedInt_of_checkedDecode

example : Named.decodeExprLoweringAgreement 1 [] []
    (.atom ⟨"12", none, 0⟩ 0) (.int 12) := by
  exact Named.decodeExprLoweringAgreement.checkedIntNode_of_checkedDecode
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (node := .atom ⟨"12", none, 0⟩ 0) (value := 12)
    (by rfl) (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedIntNode_of_checkedDecode

example : Named.decodeExprLoweringAgreement 1 [] []
    (.atom ⟨"\"x\"", none, 0⟩ 0) (.string "x") := by
  exact Named.decodeExprLoweringAgreement.checkedString_of_checkedDecode
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"\"x\"", none, 0⟩) (selected := 0) (value := "x")
    rfl (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedString_of_checkedDecode

/-- An arbitrary successful typed `Some` node exposes its tag, annotation,
and checked value child, then composes the child's lowering agreement. -/
example {fuel : Nat} {headers : List ExpansionLowering.Header} {variables : List String}
    {locals : List Nat} {node : CBindingWalk.Node}
    {ty : Surface.Ty} {value : Surface.Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.some ty value) = true)
    (childAgreement : ∀ {valueNode},
      ExpansionLowering.checkExpr fuel headers variables locals false valueNode value = true →
      Named.decodeExprLoweringAgreement fuel headers locals valueNode value) :
    ∃ head typeNode valueNode,
      node = .list (head :: [typeNode, valueNode]) ∧
      ExpansionLowering.readType fuel variables typeNode = some ty ∧
      ExpansionLowering.checkExpr fuel headers variables locals false valueNode value = true ∧
      Named.decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [typeNode, valueNode])) (.some ty value) := by
  exact Named.decodeExprLoweringAgreement.checkedSomeNode checked childAgreement

#print axioms Named.decodeExprLoweringAgreement.checkedSomeNode

private def checkedIteNode : CBindingWalk.Node := .list [
  .atom ⟨"if", none, 0⟩ 0,
  .atom ⟨"true", none, 0⟩ 0,
  .atom ⟨"false", none, 0⟩ 0,
  .atom ⟨"true", none, 0⟩ 0]

example
    (conditionAgreement : ∀ {child},
      ExpansionLowering.checkExpr 1 [] [] [] false child (.bool true) = true →
      Named.decodeExprLoweringAgreement 1 [] [] child (.bool true))
    (yesAgreement : ∀ {child},
      ExpansionLowering.checkExpr 1 [] [] [] false child (.bool false) = true →
      Named.decodeExprLoweringAgreement 1 [] [] child (.bool false))
    (noAgreement : ∀ {child},
      ExpansionLowering.checkExpr 1 [] [] [] false child (.bool true) = true →
      Named.decodeExprLoweringAgreement 1 [] [] child (.bool true)) :
    ∃ head conditionNode yesNode noNode,
    checkedIteNode = .list (head :: [conditionNode, yesNode, noNode]) ∧
    ExpansionLowering.checkExpr 1 [] [] [] false conditionNode (.bool true) = true ∧
    ExpansionLowering.checkExpr 1 [] [] [] false yesNode (.bool false) = true ∧
    ExpansionLowering.checkExpr 1 [] [] [] false noNode (.bool true) = true ∧
    Named.decodeExprLoweringAgreement 2 [] []
      (.list (head :: [conditionNode, yesNode, noNode]))
      (.ite (.bool true) (.bool false) (.bool true)) := by
  exact Named.decodeExprLoweringAgreement.checkedIfThenElseNode
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (node := checkedIteNode) (condition := .bool true) (yes := .bool false) (no := .bool true)
    (by decide) conditionAgreement yesAgreement noAgreement

#print axioms Named.decodeExprLoweringAgreement.checkedIfThenElseNode

example
    (functionAgreement : ∀ {functionNode},
      ExpansionLowering.checkExpr 1 [] [] [] true functionNode (.bool true) = true →
      Named.decodeExprLoweringAgreement 1 [] [] functionNode (.bool true)) :
    ∃ head argumentNodes,
      CBindingWalk.Node.list [.atom ⟨"true", none, 0⟩ 0] = .list (head :: argumentNodes) ∧
      ExpansionLowering.checkExpr 1 [] [] [] true head (.bool true) = true ∧
      ExpansionLowering.checkExprs 1 [] [] [] argumentNodes [] = true ∧
      Named.decodeExprLoweringAgreement 2 [] []
        (.list (head :: argumentNodes)) (.app (.bool true) []) := by
  exact Named.decodeExprLoweringAgreement.checkedApplicationNode
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (node := .list [.atom ⟨"true", none, 0⟩ 0])
    (function := .bool true) (arguments := []) (by decide)
    functionAgreement
    (fun {argumentNodes} accepted => by
      cases argumentNodes with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons node tail => simp [ExpansionLowering.checkExprs] at accepted)

#print axioms Named.decodeExprLoweringAgreement.checkedApplicationNode

example
    (headAgreement : ∀ {child},
      ExpansionLowering.checkExpr 2 [] [] [] false child (.int 1) = true →
      Named.decodeExprLoweringAgreement 2 [] [] child (.int 1))
    (tailAgreement : ∀ {child},
      ExpansionLowering.checkExpr 2 [] [] [] false child (.nil .integer) = true →
      Named.decodeExprLoweringAgreement 2 [] [] child (.nil .integer)) :
    ∃ head typeNode headNode tailNode,
      CBindingWalk.Node.list [.atom ⟨"Cons", none, 0⟩ 0,
        .atom ⟨"Integer", none, 0⟩ 0, .atom ⟨"1", none, 0⟩ 0,
        .list [.atom ⟨"Nil", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0]] =
        .list (head :: [typeNode, headNode, tailNode]) ∧
      ExpansionLowering.readType 2 [] typeNode = some .integer ∧
      ExpansionLowering.checkExpr 2 [] [] [] false headNode (.int 1) = true ∧
      ExpansionLowering.checkExpr 2 [] [] [] false tailNode (.nil .integer) = true ∧
      Named.decodeExprLoweringAgreement 3 [] []
        (.list (head :: [typeNode, headNode, tailNode]))
        (.cons .integer (.int 1) (.nil .integer)) := by
  exact Named.decodeExprLoweringAgreement.checkedConsNode
    (fuel := 2) (headers := []) (variables := []) (locals := [])
    (node := .list [.atom ⟨"Cons", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0,
      .atom ⟨"1", none, 0⟩ 0,
      .list [.atom ⟨"Nil", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0]])
    (ty := .integer) (headValue := .int 1) (tailValue := .nil .integer)
    (by decide) headAgreement tailAgreement

#print axioms Named.decodeExprLoweringAgreement.checkedConsNode

example
    (firstAgreement : ∀ {child},
      ExpansionLowering.checkExpr 2 [] [] [] false child (.bool true) = true →
      Named.decodeExprLoweringAgreement 2 [] [] child (.bool true))
    (restAgreement : ∀ {children},
      ExpansionLowering.checkExprs 2 [] [] [] children [.bool false] = true →
      Named.decodeExprsLoweringAgreement 2 [] [] children [.bool false]) :
    ∃ head firstNode restNodes,
      CBindingWalk.Node.list [.atom ⟨"begin", none, 0⟩ 0,
        .atom ⟨"true", none, 0⟩ 0, .atom ⟨"false", none, 0⟩ 0] =
        .list (head :: firstNode :: restNodes) ∧
      ExpansionLowering.checkExpr 2 [] [] [] false firstNode (.bool true) = true ∧
      ExpansionLowering.checkExprs 2 [] [] [] restNodes [.bool false] = true ∧
      Named.decodeExprLoweringAgreement 3 [] []
        (.list (head :: firstNode :: restNodes))
        (.begin (.bool true) [.bool false]) := by
  exact Named.decodeExprLoweringAgreement.checkedBeginNode
    (fuel := 2) (headers := []) (variables := []) (locals := [])
    (node := .list [.atom ⟨"begin", none, 0⟩ 0,
      .atom ⟨"true", none, 0⟩ 0, .atom ⟨"false", none, 0⟩ 0])
    (first := .bool true) (rest := [.bool false]) (by decide)
    firstAgreement restAgreement

#print axioms Named.decodeExprLoweringAgreement.checkedBeginNode

example : ∃ head typeNode,
    CBindingWalk.Node.list [.atom ⟨"Nil", none, 0⟩ 0,
      .atom ⟨"Integer", none, 0⟩ 0] = .list [head, typeNode] ∧
    ExpansionLowering.readType 1 [] typeNode = some .integer ∧
    Named.decodeExprLoweringAgreement 2 [] [] (.list [head, typeNode]) (.nil .integer) := by
  exact Named.decodeExprLoweringAgreement.checkedNilNode
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (node := .list [.atom ⟨"Nil", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0])
    (ty := .integer) (by decide)

example : Named.decodeExprLoweringAgreement 2 [] []
    (.list [.atom ⟨"Nil", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0])
    (.nil .integer) := by
  have checked : ExpansionLowering.checkExpr 2 [] [] [] false
      (.list [.atom ⟨"Nil", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0])
      (.nil .integer) = true := by decide
  have decoded : Named.decodeExprChecked 2 []
      (.list [.atom ⟨"Nil", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0]) =
        some Named.Expr.nil := by
    unfold Named.decodeExprChecked
    rw [Named.decodeExpr_list_nil (by rfl)]
    rfl
  exact Named.decodeExprLoweringAgreement.checkedNilNode_of_checkedDecode
    decoded checked

example : Named.decodeExprLoweringAgreement 2 [] []
    (.list [.atom ⟨"None", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0])
    (.none .integer) := by
  have checked : ExpansionLowering.checkExpr 2 [] [] [] false
      (.list [.atom ⟨"None", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0])
      (.none .integer) = true := by decide
  have decoded : Named.decodeExprChecked 2 []
      (.list [.atom ⟨"None", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0]) =
        some Named.Expr.none := by
    unfold Named.decodeExprChecked
    rw [Named.decodeExpr_list_none (by rfl)]
    rfl
  exact Named.decodeExprLoweringAgreement.checkedNoneNode_of_checkedDecode
    decoded checked

example : ∃ head typeNode,
    CBindingWalk.Node.list [.atom ⟨"None", none, 0⟩ 0,
      .atom ⟨"Integer", none, 0⟩ 0] = .list [head, typeNode] ∧
    ExpansionLowering.readType 1 [] typeNode = some .integer ∧
    Named.decodeExprLoweringAgreement 2 [] [] (.list [head, typeNode]) (.none .integer) := by
  exact Named.decodeExprLoweringAgreement.checkedNoneNode
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (node := .list [.atom ⟨"None", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0])
    (ty := .integer) (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedNilNode
#print axioms Named.decodeExprLoweringAgreement.checkedNoneNode
#print axioms Named.decodeExprLoweringAgreement.checkedNilNode_of_checkedDecode
#print axioms Named.decodeExprLoweringAgreement.checkedNoneNode_of_checkedDecode

#print axioms Named.decodeExprLoweringAgreement.checkedCharacter_of_checkedDecode
#print axioms Named.decodeExprLoweringAgreement.checkedFloat_of_checkedDecode

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat} {node : CBindingWalk.Node}
    {value : Float}
    (decoded : Named.decodeExprChecked (fuel + 1) headers node = some (.float value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.float value) = true) :
    Named.decodeExprLoweringAgreement (fuel + 1) headers locals node (.float value) :=
  Named.decodeExprLoweringAgreement.checkedFloatNode_of_checkedDecode decoded checked

#print axioms Named.decodeExprLoweringAgreement.checkedFloatNode_of_checkedDecode

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat} {node : CBindingWalk.Node}
    {value : String}
    (decoded : Named.decodeExprChecked (fuel + 1) headers node = some (.string value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.string value) = true) :
    Named.decodeExprLoweringAgreement (fuel + 1) headers locals node (.string value) :=
  Named.decodeExprLoweringAgreement.checkedStringNode_of_checkedDecode decoded checked

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat} {node : CBindingWalk.Node}
    {value : Char}
    (decoded : Named.decodeExprChecked (fuel + 1) headers node = some (.character value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.character value) = true) :
    Named.decodeExprLoweringAgreement (fuel + 1) headers locals node (.character value) :=
  Named.decodeExprLoweringAgreement.checkedCharacterNode_of_checkedDecode decoded checked

#print axioms Named.decodeExprLoweringAgreement.checkedStringNode_of_checkedDecode
#print axioms Named.decodeExprLoweringAgreement.checkedCharacterNode_of_checkedDecode

example : Named.decodeExprLoweringAgreement 1 [] []
    (.atom ⟨"true", none, 0⟩ 0) (.bool true) := by
  exact Named.decodeExprLoweringAgreement.checkedBoolNode
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (node := .atom ⟨"true", none, 0⟩ 0) (value := true) (by decide)

example : Named.decodeExprLoweringAgreement 1 [] []
    (.atom ⟨"unit", none, 0⟩ 0) .unit := by
  exact Named.decodeExprLoweringAgreement.checkedUnitNode
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (node := .atom ⟨"unit", none, 0⟩ 0) (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedBoolNode
#print axioms Named.decodeExprLoweringAgreement.checkedUnitNode

/-- A variable check alone cannot imply decoder agreement for arbitrary
annotated nodes: a reserved literal spelling can carry a local identity. The
generated-source proof must also establish the walk's lexical identity facts. -/
example :
    ExpansionLowering.checkExpr 1 [] [] [0] false
      (.atom ⟨"true", none, 0⟩ 0) (.var 0) = true ∧
    Named.decodeExpr 1 [] (.atom ⟨"true", none, 0⟩ 0) = some (.bool true) := by
  constructor <;> rfl

example : Named.decodeExprLoweringAgreement 1 [] []
    (.atom ⟨"true", none, 0⟩ 0) (.bool true) := by
  exact Named.decodeExprLoweringAgreement.checkedBool
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"true", none, 0⟩) (selected := 0) (value := true) (by decide)

/-- The local checker ignores global-table collisions, so the global-missing
condition in `checkedLocalVariable` carries real decoder information. -/
example :
    ExpansionLowering.checkExpr 1
      [⟨17, [], [], Surface.Ty.integer, .atom ⟨"0", none, 0⟩ 0, 0, "global-x"⟩] [] [17] false
      (.atom ⟨"x", none, 500⟩ 17) (.var 0) = true ∧
    Named.decodeExpr 1
      [⟨17, [], [], Surface.Ty.integer, .atom ⟨"0", none, 0⟩ 0, 0, "global-x"⟩]
      (.atom ⟨"x", none, 500⟩ 17) = some (.global 0) := by
  constructor <;> rfl

/-- Likewise, local checking alone cannot distinguish a primitive identity
from a local variable with the same selected number. -/
example :
    ExpansionLowering.checkExpr 1 [] [] [3] false
      (.atom ⟨"+", none, 500⟩ 3) (.var 0) = true ∧
    Named.decodeExpr 1 [] (.atom ⟨"+", none, 500⟩ 3) =
      some (.lam [0, 1] (.add (.var 0) (.var 1))) := by
  constructor <;> rfl

#print axioms Named.decodeExprLoweringAgreement.checkedBool

example : Named.decodeExprLoweringAgreement 1 [] []
    (.atom ⟨"unit", none, 0⟩ 0) .unit := by
  exact Named.decodeExprLoweringAgreement.checkedUnit
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"unit", none, 0⟩) (selected := 0) (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedUnit

example : Named.decodeExprLoweringAgreement 1 [] []
    (.atom ⟨"\"hello\"", none, 0⟩ 0) (.string "hello") := by
  exact Named.decodeExprLoweringAgreement.checkedString
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"\"hello\"", none, 0⟩) (selected := 0) (value := "hello")
    (by decide) (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedString

example : Lexical.readStringLiteral "\"hello\"" = some "hello" ∧
    0 = 0 ∧ ("\"hello\"" : String).startsWith "\"" = true ∧
    "\"hello\"" ≠ "true" ∧ "\"hello\"" ≠ "false" ∧
    "\"hello\"" ≠ "unit" := by
  simpa using (Named.decodeExpr_atom_string_result_inv
    (fuel := 1) (headers := []) (atom := ⟨"\"hello\"", none, 0⟩)
    (selected := 0) (value := "hello") rfl)

example {checked : ExpansionLowering.checkExpr 2 [] [] [] false
    (.atom ⟨"\"hello\"", none, 0⟩ 0) (.string "hello") = true} :
    Named.decodeExprLoweringAgreement 2 [] []
      (.atom ⟨"\"hello\"", none, 0⟩ 0) (.string "hello") :=
  Named.decodeExprLoweringAgreement.checkedString_of_decoded (by rfl) checked

#print axioms Named.decodeExpr_atom_string_result_inv
#print axioms Named.decodeExprLoweringAgreement.checkedString_of_decoded

example : Named.decodeExprLoweringAgreement 1 [] []
    (.atom ⟨"#\\a", none, 0⟩ 0) (.character 'a') := by
  exact Named.decodeExprLoweringAgreement.checkedCharacter
    (fuel := 0) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"#\\a", none, 0⟩) (selected := 0) (value := 'a')
    (by decide) (by decide) (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedCharacter

example : Lexical.readCharacterLiteral "#\\a" = some 'a' ∧ 0 = 0 ∧
    ("#\\a" : String).startsWith "\"" = false ∧
    ("#\\a" : String).startsWith "#\\" = true := by
  simpa using (Named.decodeExpr_atom_character_result_inv
    (fuel := 1) (headers := []) (atom := ⟨"#\\a", none, 0⟩)
    (selected := 0) (value := 'a') rfl)

example : Named.decodeExprLoweringAgreement 2 [] []
    (.atom ⟨"#\\a", none, 0⟩ 0) (.character 'a') := by
  exact Named.decodeExprLoweringAgreement.checkedCharacter_of_decoded
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"#\\a", none, 0⟩) (selected := 0) (value := 'a')
    (by rfl) (by decide)

#print axioms Named.decodeExpr_atom_character_result_inv
#print axioms Named.decodeExprLoweringAgreement.checkedCharacter_of_decoded

example : Named.decodeExprLoweringAgreement 2 [] []
    (.atom ⟨"42", none, 0⟩ 0) (.int 42) := by
  exact Named.decodeExprLoweringAgreement.checkedInt
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"42", none, 0⟩) (selected := 0) (value := 42) (by decide)
    (by decide) (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedInt

example : Named.decodeExprLoweringAgreement 2 [] []
    (.atom ⟨"42", none, 0⟩ 0) (.int 42) := by
  exact Named.decodeExprLoweringAgreement.checkedInt_of_decoded
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (atom := ⟨"42", none, 0⟩) (selected := 0) (value := 42)
    rfl (by decide)

#print axioms Named.decodeExprLoweringAgreement.checkedInt_of_decoded

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat}
    {sourceAtom : CMacroCopy.Atom}
    {selected : Nat} {value : Float}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom sourceAtom selected) (.float value) = true)
    (parsed : Lexical.readFloatLiteral sourceAtom.name = some value)
    (notString : sourceAtom.name.startsWith "\"" = false)
    (notCharacter : sourceAtom.name.startsWith "#\\" = false) :
    Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom sourceAtom selected) (.float value) :=
  Named.decodeExprLoweringAgreement.checkedFloat checked parsed notString notCharacter

#print axioms Named.decodeExprLoweringAgreement.checkedFloat

example : Lexical.readFloatLiteral "2.5" = some 2.5 ∧
    ("2.5" : String).startsWith "\"" = false ∧
    ("2.5" : String).startsWith "#\\" = false ∧
    "2.5" ≠ "true" ∧ "2.5" ≠ "false" ∧ "2.5" ≠ "unit" :=
  Named.decodeExpr_atom_float_result_inv
    (fuel := 1) (headers := []) (atom := ⟨"2.5", none, 0⟩)
    (selected := 0) (value := 2.5) rfl

example {checked : ExpansionLowering.checkExpr 2 [] [] [] false
    (.atom ⟨"2.5", none, 0⟩ 0) (.float 2.5) = true} :
    Named.decodeExprLoweringAgreement 2 [] []
      (.atom ⟨"2.5", none, 0⟩ 0) (.float 2.5) :=
  Named.decodeExprLoweringAgreement.checkedFloat_of_decoded (by rfl) checked

#print axioms Named.decodeExpr_atom_float_result_inv
#print axioms Named.decodeExprLoweringAgreement.checkedFloat_of_decoded

example {index : Nat} {value : Float}
    (decoded : Named.readPrimitive index = some (.float value)) : False :=
  Named.readPrimitive_ne_float decoded

#print axioms Named.readPrimitive_ne_float

example {index : Nat} {expression : Named.Expr} {value : Float}
    (decoded : Named.readPrimitive index = some expression)
    (shape : expression = .float value) : False :=
  Named.readPrimitive_result_ne_float decoded shape

#print axioms Named.readPrimitive_result_ne_float

example : Named.decodeExpr 2 [] (.atom ⟨"1", none, 0⟩ 0) = some (.int 1) ∧
    Named.decodeExprs 2 [] [.atom ⟨"2", none, 0⟩ 0] = some [.int 2] := by
  exact Named.decodeExprs_cons_inv (fuel := 2) (headers := [])
    (node := .atom ⟨"1", none, 0⟩ 0) (nodes := [.atom ⟨"2", none, 0⟩ 0])
    (named := .int 1) (namedTail := [.int 2]) (by rfl)

example : Named.decodeExprLoweringAgreement 2 [] []
      (.atom ⟨"1", none, 0⟩ 0) (.int 1) ∧
    Named.decodeExprsLoweringAgreement 2 [] []
      [.atom ⟨"2", none, 0⟩ 0] [.int 2] := by
  apply Named.decodeExprsLoweringAgreement.cons_inv
  refine ⟨[.int 1, .int 2], by rfl, ?_⟩
  simp [Named.lowerMany_eq, Named.lower_eq, PolyIR.eraseList, PolyIR.erase]

example :
    (Named.decodeExprLoweringAgreement 2 [] []
        (.atom ⟨"1", none, 0⟩ 0) (.int 1) ∧
      ExpansionLowering.checkExpr 2 [] [] [] false
        (.atom ⟨"1", none, 0⟩ 0) (.int 1) = true) ∧
    (Named.decodeExprsLoweringAgreement 2 [] []
        [.atom ⟨"2", none, 0⟩ 0] [.int 2] ∧
      ExpansionLowering.checkExprs 2 [] [] []
        [.atom ⟨"2", none, 0⟩ 0] [.int 2] = true) := by
  apply Named.decodeExprsLoweringAgreement.cons_inv_checked
  · refine ⟨[.int 1, .int 2], by rfl, ?_⟩
    simp [Named.lowerMany_eq, Named.lower_eq, PolyIR.eraseList, PolyIR.erase]
  · decide

example : Named.ExecutableLowering.lowerFuel 3 [7] (.app (.var 7) [.var 7]) =
    some (.app (.var 0) [.var 0]) := rfl

example : Named.lower [7] (.app (.var 7) [.var 7]) =
    .app (.var 0) [.var 0] := by
  have fuelSuccess : Named.ExecutableLowering.lowerFuel 32 [7]
      (.app (.var 7) [.var 7]) = some (.app (.var 0) [.var 0]) := by rfl
  exact (Named.ExecutableLowering.lowerFuel_success_spec
    (.app (.var 7) [.var 7]) 32 [7] (.app (.var 0) [.var 0])
    (by decide) fuelSuccess).symm

example : Named.ExecutableLowering.lowerFuel 1 [7] (.var 7) = some (.var 0) := by
  exact Named.ExecutableLowering.checked_local_atom_lowering_fuel
    (fuel := 0) (headers := []) (variables := []) (locals := [7])
    (allowInference := false) (atom := ⟨"x", none, 7⟩) (selected := 7) (index := 0)
    (.cons (by simp) .nil) (by decide)

example : Named.ExecutableLowering.lowerFuel 0 [7] (.var 7) = none := rfl
example : Named.ExecutableLowering.lowerFuel 1 [] (.app (.global 0) []) = none := rfl

#print axioms Named.ExecutableLowering.lowerFuel
#print axioms Named.ExecutableLowering.lowerFuel_variable_spec
#print axioms Named.ExecutableLowering.lowerManyFuel_cons_success
#print axioms Named.ExecutableLowering.lowerManyFuel_success_spec
#print axioms Named.ExecutableLowering.lowerFuel_success_spec
#eval Named.ExecutableLowering.lowerFuel 3 [7] (.app (.var 7) [.var 7])

private theorem closureSource : Named.Evaluates [] []
    (.app (.lam [13, 16] (.var 16)) [.int 1, .int 42]) (.int 42) :=
  .appClosure .lam (.cons .int (.cons .int .nil)) rfl (.var rfl)

example : PolyIR.Evaluates [] []
    (Named.lower [] (.app (.lam [13, 16] (.var 16)) [.int 1, .int 42])) (.int 42) :=
  Named.evaluation_preserved closureSource

private theorem parallelSource : Named.Evaluates [] [(13, .int 10)]
    (.letMany [16, 19] [.int 1, .var 13] (.var 19)) (.int 10) :=
  .letMany (.cons .int (.cons (.var rfl) .nil)) rfl (.var rfl)

example : PolyIR.Evaluates [] [.int 10]
    (Named.lower [13] (.letMany [16, 19] [.int 1, .var 13] (.var 19))) (.int 10) :=
  Named.evaluation_preserved parallelSource

example : Named.Evaluates [] []
    (.matchList (.cons (.int 42) .nil) (.int 0) 13 16 (.var 13)) (.int 42) :=
  .matchCons (.cons .int .nil) (.var rfl)

-- A source semantic derivation also yields eventual success of the real IR evaluator.
example : ∃ fuel, PolyIR.evaluate [] fuel []
    (Named.lower [] (.app (.lam [13, 16] (.var 16)) [.int 1, .int 42])) = .ok (.int 42) :=
  PolyIR.evaluate_complete (Named.evaluation_preserved closureSource)

private def a (n : String) (token : Nat := 4) (selected : Nat := 0) : CBindingWalk.Node :=
  .atom ⟨n, none, token⟩ selected

example : Named.decodeExprLoweringAgreement 3 [] []
    (.list [a "begin", a "1", a "2"]) (.begin (.int 1) [.int 2]) := by
  apply Named.decodeExprLoweringAgreement.begin
    (head := a "begin") (firstNode := a "1") (restNodes := [a "2"])
    (first := .int 1) (rest := [.int 2])
    (classified := by change Named.classifyExprListHead (a "begin") = .begin; rfl)
  · exact ⟨.int 1, rfl, by simp [Named.lower_eq, PolyIR.erase]⟩
  · exact ⟨[.int 2], by rfl,
      by simp [Named.lowerMany_eq, Named.lower_eq, PolyIR.eraseList, PolyIR.erase]⟩

example : Named.decodeExprLoweringAgreement 2 [] []
    (.list [a "Nil", a "Integer"]) (.nil .integer) :=
  Named.decodeExprLoweringAgreement.nil
    (head := a "Nil") (typeNode := a "Integer")
    (classified := by change Named.classifyExprListHead (a "Nil") = .nil; rfl)

example : Named.decodeExprLoweringAgreement 2 [] []
    (.list [a "None", a "Integer"]) (.none (.option .integer)) :=
  Named.decodeExprLoweringAgreement.none
    (head := a "None") (typeNode := a "Integer")
    (classified := by change Named.classifyExprListHead (a "None") = .none; rfl)

example : ExpansionLowering.readType 1 [] (a "Integer") = some .integer ∧
    Named.decodeExprLoweringAgreement 2 [] []
      (.list [a "Nil", a "Integer"]) (.nil .integer) := by
  exact Named.decodeExprLoweringAgreement.checkedNil
    (classified := by change Named.classifyExprListHead (a "Nil") = .nil; rfl)
    (by decide)

example : ExpansionLowering.readType 1 [] (a "Integer") = some .integer ∧
    Named.decodeExprLoweringAgreement 2 [] []
      (.list [a "None", a "Integer"]) (.none (.option .integer)) := by
  exact Named.decodeExprLoweringAgreement.checkedNone
    (classified := by change Named.classifyExprListHead (a "None") = .none; rfl)
    (by decide)

example : ExpansionLowering.readType 1 [] (a "Integer") = some .integer ∧
    ExpansionLowering.checkExpr 1 [] [] [] false (a "1") (.int 1) = true ∧
    Named.decodeExprLoweringAgreement 2 [] []
      (.list [a "Some", a "Integer", a "1"]) (.some .integer (.int 1)) := by
  exact Named.decodeExprLoweringAgreement.checkedSome
    (classified := by change Named.classifyExprListHead (a "Some") = .some; rfl)
    (by decide)
    (fun _ => ⟨.int 1, rfl, by simp [Named.lower_eq, PolyIR.erase]⟩)

example : Named.decodeExprLoweringAgreement 2 [] []
    (.list [a "Some", a "Boolean", a "true"]) (.some .boolean (.bool true)) := by
  have checked : ExpansionLowering.checkExpr 2 [] [] [] false
      (.list [a "Some", a "Boolean", a "true"]) (.some .boolean (.bool true)) = true := by
    decide
  have decoded : Named.decodeExprChecked 2 []
      (.list [a "Some", a "Boolean", a "true"]) =
        Option.some (Named.Expr.some (.bool true)) := by
    rfl
  obtain ⟨_, _, _, _, _, _, agreement⟩ :=
    Named.decodeExprLoweringAgreement.checkedSomeNode_of_checkedDecode
      (fuel := 1) (headers := []) (variables := []) (locals := [])
      checked decoded (fun childChecked childDecoded =>
        Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
          childDecoded childChecked)
  exact agreement

#print axioms Named.decodeExprLoweringAgreement.checkedSomeNode_of_checkedDecode

example : Named.decodeExprLoweringAgreement 3 [] []
    (.list [a "Cons", a "Boolean", a "true", a "false"])
    (.cons .boolean (.bool true) (.bool false)) := by
  have checked : ExpansionLowering.checkExpr 3 [] [] [] false
      (.list [a "Cons", a "Boolean", a "true", a "false"])
      (.cons .boolean (.bool true) (.bool false)) = true := by
    decide
  have decoded : Named.decodeExprChecked 3 []
      (.list [a "Cons", a "Boolean", a "true", a "false"]) =
        Option.some (Named.Expr.cons (.bool true) (.bool false)) := by
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, agreement⟩ :=
    Named.decodeExprLoweringAgreement.checkedConsNode_of_checkedDecode
      (fuel := 2) (headers := []) (variables := []) (locals := [])
      checked decoded
      (fun childChecked childDecoded =>
        Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
          childDecoded childChecked)
      (fun childChecked childDecoded =>
        Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
          childDecoded childChecked)
  exact agreement

#print axioms Named.decodeExprLoweringAgreement.checkedConsNode_of_checkedDecode

example : Named.decodeExprLoweringAgreement 3 [] []
    (.list [a "if", a "true", a "false", a "true"])
    (.ite (.bool true) (.bool false) (.bool true)) := by
  have checked : ExpansionLowering.checkExpr 3 [] [] [] false
      (.list [a "if", a "true", a "false", a "true"])
      (.ite (.bool true) (.bool false) (.bool true)) = true := by
    decide
  have decoded : Named.decodeExprChecked 3 []
      (.list [a "if", a "true", a "false", a "true"]) =
        Option.some (Named.Expr.ite (.bool true) (.bool false) (.bool true)) := by
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, agreement⟩ :=
    Named.decodeExprLoweringAgreement.checkedIfThenElseNode_of_checkedDecode
      (fuel := 2) (headers := []) (variables := []) (locals := [])
      checked decoded
      (fun childChecked childDecoded =>
        Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
          childDecoded childChecked)
      (fun childChecked childDecoded =>
        Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
          childDecoded childChecked)
      (fun childChecked childDecoded =>
        Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
          childDecoded childChecked)
  exact agreement

#print axioms Named.decodeExprLoweringAgreement.checkedIfThenElseNode_of_checkedDecode

example : Named.decodeExprsLoweringAgreement 3 [] []
    [a "true", a "false"] [.bool true, .bool false] := by
  have checked : ExpansionLowering.checkExprs 3 [] [] []
      [a "true", a "false"]
      [.bool true, .bool false] = true := by
    decide
  have decoded : Named.decodeExprsChecked 3 []
      [a "true", a "false"] =
        Option.some [.bool true, .bool false] := by
    rfl
  exact Named.decodeExprsLoweringAgreement.ofCheckedMap
    (source := fun value : Bool => Surface.Expr.bool value)
    (values := [true, false])
    (leafBuilder := fun checked decoded =>
      Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
        decoded checked)
    checked decoded

#print axioms Named.decodeExprsLoweringAgreement.ofCheckedMap

example : Named.decodeExprLoweringAgreement 4 [] []
    (.list [a "true", a "true", a "false"])
    (.app (.bool true) [.bool true, .bool false]) := by
  have checked : ExpansionLowering.checkExpr 4 [] [] [] false
      (.list [a "true", a "true", a "false"])
      (.app (.bool true) [.bool true, .bool false]) = true := by
    decide
  have decoded : Named.decodeExprChecked 4 []
      (.list [a "true", a "true", a "false"]) =
        Option.some (Named.Expr.app (.bool true) [.bool true, .bool false]) := by
    rfl
  obtain ⟨_, _, _, _, _, agreement⟩ :=
    Named.decodeExprLoweringAgreement.checkedApplicationNode_of_checkedDecode
      (fuel := 3) (headers := []) (variables := []) (locals := []) checked decoded
      (fun functionChecked functionDecoded =>
        Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
          functionDecoded functionChecked)
      (fun {argumentNodes : List CBindingWalk.Node} {named : List Named.Expr}
          argumentsChecked argumentsDecoded =>
        Named.decodeExprsLoweringAgreement.ofCheckedMap
          (source := fun value : Bool => Surface.Expr.bool value)
          (values := [true, false])
          (leafBuilder := fun childChecked childDecoded =>
            Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
              childDecoded childChecked)
          argumentsChecked argumentsDecoded)
  exact agreement

#print axioms Named.decodeExprLoweringAgreement.checkedApplicationNode_of_checkedDecode

example : Named.decodeExprLoweringAgreement 4 [] []
    (.list [a "begin", a "true", a "false"])
    (.begin (.bool true) [.bool false]) := by
  have checked : ExpansionLowering.checkExpr 4 [] [] [] false
      (.list [a "begin", a "true", a "false"])
      (.begin (.bool true) [.bool false]) = true := by
    decide
  have decoded : Named.decodeExprChecked 4 []
      (.list [a "begin", a "true", a "false"]) =
        Option.some (Named.Expr.begin (.bool true) [.bool false]) := by
    rfl
  obtain ⟨_, _, _, _, _, _, agreement⟩ :=
    Named.decodeExprLoweringAgreement.checkedBeginNode_of_checkedDecode
      (fuel := 3) (headers := []) (variables := []) (locals := []) checked decoded
      (fun firstChecked firstDecoded =>
        Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
          firstDecoded firstChecked)
      (fun {children : List CBindingWalk.Node} {named : List Named.Expr}
          restChecked restDecoded =>
        Named.decodeExprsLoweringAgreement.ofCheckedMap
          (source := fun value : Bool => Surface.Expr.bool value)
          (values := [false])
          (leafBuilder := fun childChecked childDecoded =>
            Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
              childDecoded childChecked)
          restChecked restDecoded)
  simpa using agreement

#print axioms Named.decodeExprLoweringAgreement.checkedBeginNode_of_checkedDecode

example : ExpansionLowering.readType 1 [] (a "Integer") = some .integer ∧
    (ExpansionLowering.checkExpr 1 [] [] [] false (a "1") (.int 1) = true ∧
      ExpansionLowering.checkExpr 1 [] [] [] false (a "2") (.int 2) = true) ∧
    Named.decodeExprLoweringAgreement 2 [] []
      (.list [a "Cons", a "Integer", a "1", a "2"])
      (.cons .integer (.int 1) (.int 2)) := by
  exact Named.decodeExprLoweringAgreement.checkedCons
    (classified := by change Named.classifyExprListHead (a "Cons") = .cons; rfl)
    (by decide)
    (fun _ => ⟨.int 1, rfl, by simp [Named.lower_eq, PolyIR.erase]⟩)
    (fun _ => ⟨.int 2, rfl, by simp [Named.lower_eq, PolyIR.erase]⟩)

example : Named.decodeExprLoweringAgreement 3 [] []
    (.list [a "lambda", .list [], a "Integer", a "42"])
    (.lam [] .integer (.int 42)) := by
  apply Named.decodeExprLoweringAgreement.lambda
    (variables := []) (head := a "lambda") (params := []) (resultNode := a "Integer")
    (bodyNode := a "42") (parameters := []) (types := [])
    (result := .integer) (body := .int 42)
  · change Named.classifyExprListHead (a "lambda") = .lambda
    rfl
  · rfl
  · rfl
  · exact ⟨.int 42, rfl, by simp [Named.lower_eq, PolyIR.erase]⟩

example : ExpansionLowering.readType 2 [] (a "Integer") = some .integer ∧
    ExpansionLowering.checkExpr 2 [] [] [] false (a "42") (.int 42) = true ∧
    Named.decodeExprLoweringAgreement 3 [] []
      (.list [a "lambda", .list [], a "Integer", a "42"])
      (.lam [] .integer (.int 42)) := by
  exact Named.decodeExprLoweringAgreement.checkedLambda
    (fuel := 2) (headers := []) (variables := []) (locals := [])
    (head := a "lambda") (params := []) (resultNode := a "Integer")
    (bodyNode := a "42") (parameters := []) (types := [])
    (result := .integer) (body := .int 42)
    (classified := by change Named.classifyExprListHead (a "lambda") = .lambda; rfl)
    (checked := by decide)
    (parametersParsed := by rfl)
    (bodyAgreement := fun _ => ⟨.int 42, rfl, by simp [Named.lower_eq, PolyIR.erase]⟩)

example :
    Named.decodeExprLoweringAgreement 3 [] []
      (.list [a "lambda", .list [], a "Boolean", a "true"])
      (.lam [] .boolean (.bool true)) := by
  have checked : ExpansionLowering.checkExpr 3 [] [] [] false
      (.list [a "lambda", .list [], a "Boolean", a "true"])
      (.lam [] .boolean (.bool true)) = true := by
    decide
  have decoded : Named.decodeExprChecked 3 []
      (.list [a "lambda", .list [], a "Boolean", a "true"]) =
        Option.some (Named.Expr.lam [] (.bool true)) := by
    rfl
  exact Named.decodeExprLoweringAgreement.checkedLambdaNode_of_checkedDecode
    (fuel := 2) (headers := []) (variables := []) (locals := []) checked decoded
    (fun _parsed bodyChecked bodyDecoded =>
      Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
        bodyDecoded bodyChecked)

example : Named.decodeExprLoweringAgreement 2 [] []
    (.atom ⟨"true", none, 0⟩ 0) (.bool true) := by
  have checked : ExpansionLowering.checkExpr 2 [] [] [] false
      (.atom ⟨"true", none, 0⟩ 0) (.bool true) = true := by
    decide
  have decoded : Named.decodeExprChecked 2 [] (.atom ⟨"true", none, 0⟩ 0) =
      some (.bool true) := by
    rfl
  exact Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecode
    decoded checked

example : Named.decodeExprLoweringAgreement 2 [] []
    (.atom ⟨"unit", none, 0⟩ 0) .unit := by
  have checked : ExpansionLowering.checkExpr 2 [] [] [] false
      (.atom ⟨"unit", none, 0⟩ 0) .unit = true := by
    decide
  have decoded : Named.decodeExprChecked 2 [] (.atom ⟨"unit", none, 0⟩ 0) =
      some .unit := by
    rfl
  exact Named.decodeExprLoweringAgreement.checkedUnitNode_of_checkedDecode
    decoded checked

example : Named.decodeExprLoweringAgreement 3 [] []
    (.atom ⟨"add", none, 3⟩ 3)
    (.lam [.integer, .integer] .integer (.add (.var 0) (.var 1))) := by
  have checked : ExpansionLowering.checkPrimitive 3
      (.lam [.integer, .integer] .integer (.add (.var 0) (.var 1))) = true := by
    decide
  have decoded : Named.decodeExprChecked 3 [] (.atom ⟨"add", none, 3⟩ 3) =
      some (.lam [0, 1] (.add (.var 0) (.var 1))) := by
    rfl
  exact Named.decodeExprLoweringAgreement.checkedPrimitiveLambda_of_checkedDecode
    checked decoded

#print axioms Named.decodeExprLoweringAgreement.checkedLambdaNode_of_checkedDecode
#print axioms Named.decodeExpr_atom_lambda_readPrimitive
#print axioms Named.readPrimitive_lowering_eq_of_checkPrimitive
#print axioms Named.decodeExprLoweringAgreement.checkedPrimitiveLambda_of_checkedDecode
#print axioms Named.decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecode
#print axioms Named.decodeExprLoweringAgreement.checkedUnitNode_of_checkedDecode

example : Named.decodeExprLoweringAgreement 3 [] []
    (.list [a "let", .list [], a "42"])
    (.letMany [] [] (.int 42)) := by
  have checked : ExpansionLowering.checkExpr 3 [] [] [] false
      (.list [a "let", .list [], a "42"])
      (.letMany [] [] (.int 42)) = true := by
    decide
  have decoded : Named.decodeExprChecked 3 []
      (.list [a "let", .list [], a "42"]) =
        Option.some (Named.Expr.letMany [] [] (.int 42)) := by
    rfl
  exact Named.decodeExprLoweringAgreement.checkedLetManyNode_of_checkedDecode
    (classified := by change Named.classifyExprListHead (a "let") = .letMany; rfl)
    checked decoded
    (fun {inputs} initializersChecked initializersDecoded => by
      cases inputs with
      | nil =>
          exact ⟨[], by simp [Named.decodeExprs],
            by simp [Named.lowerMany_eq, PolyIR.eraseList]⟩
      | cons input inputs =>
          simp [ExpansionLowering.checkExprs] at initializersChecked)
    (fun {_parameters : List (Nat × Surface.Ty)} {_inputs : List CBindingWalk.Node}
        _bindingsParsed bodyChecked bodyDecoded => by
      exact Named.decodeExprLoweringAgreement.checkedIntNode_of_checkedDecode
        (fuel := 1) bodyDecoded bodyChecked)

#print axioms Named.decodeExprLoweringAgreement.checkedLetManyNode_of_checkedDecode
#print axioms Named.decodeExprsLoweringAgreement.checkedSingletonInt_of_checkedDecode

example
    (primitiveAgreement : ∀ {atom : CMacroCopy.Atom} {selected : Nat},
      ExpansionLowering.checkPrimitive selected
        (.lam [] .integer (.int 42)) = true →
      Named.decodeExprLoweringAgreement 3 [] [] (.atom atom selected)
        (.lam [] .integer (.int 42)))
    (bodyAgreement : ∀ {head : CBindingWalk.Node} {params : List CBindingWalk.Node}
        {resultNode bodyNode : CBindingWalk.Node}
        {parameters : List (Nat × Surface.Ty)},
      ExpansionLowering.readParameters 2 [] params = Option.some parameters →
      ExpansionLowering.checkExpr 2 [] [] (parameters.map Prod.fst) false
        bodyNode (.int 42) = true →
      Named.decodeExprLoweringAgreement 2 [] (parameters.map Prod.fst ++ [])
        bodyNode (.int 42)) :
    Named.decodeExprLoweringAgreement 3 [] []
      (.list [a "lambda", .list [], a "Integer", a "42"])
      (.lam [] .integer (.int 42)) := by
  exact Named.decodeExprLoweringAgreement.checkedLambdaNode
    (fuel := 2) (headers := []) (variables := []) (locals := [])
    (node := .list [a "lambda", .list [], a "Integer", a "42"])
    (types := []) (result := .integer) (body := .int 42)
    (by decide) primitiveAgreement
    (fun {head} {params} {resultNode} {bodyNode} {parameters} parsed bodyChecked =>
      bodyAgreement (head := head) (params := params) (resultNode := resultNode)
        (bodyNode := bodyNode) (parameters := parameters) parsed (by simpa using bodyChecked))

example : ExpansionLowering.readBindings 2 [] [] = some ([], []) ∧
    ([] : List Surface.Ty) = [] ∧
    ExpansionLowering.checkExprs 2 [] [] [] [] [] = true ∧
    ExpansionLowering.checkExpr 2 [] [] [] false (a "1") (.int 1) = true ∧
    Named.decodeExprLoweringAgreement 3 [] []
      (.list [a "let", .list [], a "1"])
      (.letMany [] [] (.int 1)) := by
  exact Named.decodeExprLoweringAgreement.checkedLetMany
    (fuel := 2) (headers := []) (variables := []) (locals := [])
    (head := a "let") (bodyNode := a "1") (bindings := [])
    (parameters := []) (inputs := []) (types := []) (values := [])
    (body := .int 1)
    (classified := by change Named.classifyExprListHead (a "let") = .letMany; rfl)
    (checked := by decide)
    (bindingsParsed := by rfl)
    (initializersAgreement := fun _ => ⟨[], by rfl,
      by simp [Named.lowerMany_eq, PolyIR.eraseList]⟩)
    (bodyAgreement := fun _ => ⟨.int 1, rfl, by simp [Named.lower_eq, PolyIR.erase]⟩)

example : Named.decodeExprLoweringAgreement 4 [] []
    (.list [a "let", .list [.list [.list [a "x", a "Integer"], a "5"]], a "x" 4 4])
    (.letMany [.integer] [.int 5] (.var 0)) := by
  have checked : ExpansionLowering.checkExpr 4 [] [] [] false
      (.list [a "let", .list [.list [.list [a "x", a "Integer"], a "5"]],
        a "x" 4 4]) (.letMany [.integer] [.int 5] (.var 0)) = true := by
    decide
  have decoded : Named.decodeExprChecked 4 []
      (.list [a "let", .list [.list [.list [a "x", a "Integer"], a "5"]],
        a "x" 4 4]) = some (.letMany [4] [.int 5] (.var 4)) := by
    rfl
  exact Named.decodeExprLoweringAgreement.checkedLetManyNode_of_checkedDecode
    (namedParameters := [4]) (namedInitializers := [.int 5])
    (namedBody := .var 4)
    (classified := by change Named.classifyExprListHead (a "let") = .letMany; rfl)
    checked decoded
    (fun {inputs} initializersChecked initializersDecoded =>
      Named.decodeExprsLoweringAgreement.checkedSingletonInt_of_checkedDecode
        initializersChecked initializersDecoded)
    (fun {parameters} {inputs} bindingsParsed bodyChecked bodyDecoded => by
      have parametersEq : parameters = [(4, .integer)] := by
        have parsed := bindingsParsed
        simp [ExpansionLowering.readBindings] at parsed
        rcases parsed with ⟨binderIdentity, binderAnd⟩
        rcases binderAnd with ⟨binderParsed, typeExistence⟩
        rcases typeExistence with ⟨binderTy, typeAnd⟩
        rcases typeAnd with ⟨typeParsed, equalities⟩
        rcases equalities with ⟨parameterEq, _⟩
        have binderIdentityEq : binderIdentity = 4 := by
          have binderExpected : ExpansionLowering.binder (a "x") = some 4 := rfl
          exact Option.some.inj (binderParsed.symm.trans binderExpected)
        have binderTyEq : binderTy = .integer := by
          have typeExpected : ExpansionLowering.readType 2 [] (a "Integer") =
              some Surface.Ty.integer := rfl
          exact Option.some.inj (typeParsed.symm.trans typeExpected)
        subst binderIdentity
        subst binderTy
        exact parameterEq.symm
      subst parameters
      exact Named.decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecode
        (distinctLocals := .cons (by simp) .nil) bodyDecoded bodyChecked)

example : Named.decodeExprLoweringAgreement 4 [] []
    (.list [a "match", .list [a "None", a "Integer"],
      .list [.list [a "None"], a "0"],
      .list [.list [a "Some", a "x" 100 100], a "x" 100 100]])
    (.matchOption (.none .integer) (.int 0) (.var 0)) := by
  have checked : ExpansionLowering.checkExpr 4 [] [] [] false
      (.list [a "match", .list [a "None", a "Integer"],
        .list [.list [a "None"], a "0"],
        .list [.list [a "Some", a "x" 100 100], a "x" 100 100]])
      (.matchOption (.none .integer) (.int 0) (.var 0)) = true := by
    decide
  have decoded : Named.decodeExprChecked 4 []
      (.list [a "match", .list [a "None", a "Integer"],
        .list [.list [a "None"], a "0"],
        .list [.list [a "Some", a "x" 100 100], a "x" 100 100]]) =
      some (.matchOption .none (.int 0) 100 (.var 100)) := by
    rfl
  exact Named.decodeExprLoweringAgreement.checkedMatchOptionNode_of_checkedDecode
    (fuel := 3) (headers := []) (variables := []) (locals := [])
    (head := a "match") (targetNode := .list [a "None", a "Integer"])
    (cases := [.list [.list [a "None"], a "0"],
      .list [.list [a "Some", a "x" 100 100], a "x" 100 100]])
    (target := .none .integer) (empty := .int 0) (full := .var 0)
    (namedValueId := 100)
    (classified := by change Named.classifyExprListHead (a "match") = .matchExpr; rfl)
    checked decoded
    (fun {child} childChecked childDecoded =>
      Named.decodeExprLoweringAgreement.checkedNoneNode_of_checkedDecodeAtFuel
        childDecoded childChecked)
    (fun childChecked childDecoded => by
      exact Named.decodeExprLoweringAgreement.checkedIntNode_of_checkedDecode
        (fuel := 2) (value := 0) childDecoded childChecked)
    (fun {child} childChecked childDecoded => by
      exact Named.decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecode
        (fuel := 2) (index := 0) (selected := 100)
        (distinctLocals := .cons (by simp) .nil) childDecoded childChecked)

#print axioms Named.decodeExprLoweringAgreement.checkedMatchOptionNode_of_checkedDecode

example : Named.decodeExprLoweringAgreement 3 [] []
    (.list [a "match", .list [a "Nil", a "Integer"],
      .list [.list [a "Nil"], a "0"],
      .list [.list [a "Cons", a "x" 7 7, a "xs" 8 8], a "x" 7 7]])
    (.matchList (.nil .integer) (.int 0) (.var 0)) := by
  have checked : ExpansionLowering.checkExpr 3 [] [] [] false
      (.list [a "match", .list [a "Nil", a "Integer"],
        .list [.list [a "Nil"], a "0"],
        .list [.list [a "Cons", a "x" 7 7, a "xs" 8 8], a "x" 7 7]])
      (.matchList (.nil .integer) (.int 0) (.var 0)) = true := by
    decide
  have decoded : Named.decodeExprChecked 3 []
      (.list [a "match", .list [a "Nil", a "Integer"],
        .list [.list [a "Nil"], a "0"],
        .list [.list [a "Cons", a "x" 7 7, a "xs" 8 8], a "x" 7 7]]) =
      some (.matchList .nil (.int 0) 7 8 (.var 7)) := by
    rfl
  exact Named.decodeExprLoweringAgreement.checkedMatchListNode_of_checkedDecode
    (fuel := 2) (headers := []) (variables := []) (locals := [])
    (head := a "match") (targetNode := .list [a "Nil", a "Integer"])
    (cases := [.list [.list [a "Nil"], a "0"],
      .list [.list [a "Cons", a "x" 7 7, a "xs" 8 8], a "x" 7 7]])
    (target := .nil .integer) (empty := .int 0) (full := .var 0)
    (namedHeadId := 7) (namedTailId := 8)
    (classified := by change Named.classifyExprListHead (a "match") = .matchExpr; rfl)
    checked decoded
    (fun {child} childChecked childDecoded =>
      Named.decodeExprLoweringAgreement.checkedNilNode_of_checkedDecodeAtFuel
        childDecoded childChecked)
    (fun childChecked childDecoded =>
      Named.decodeExprLoweringAgreement.checkedIntNode_of_checkedDecode
        (fuel := 1) (value := 0) childDecoded childChecked)
    (fun {child} childChecked childDecoded =>
      Named.decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecode
        (fuel := 1) (index := 0) (selected := 7)
        (distinctLocals := .cons (by simp) (.cons (by simp) .nil))
        childDecoded childChecked)

#print axioms Named.decodeExprLoweringAgreement.checkedMatchListNode_of_checkedDecode

#print axioms Named.decodeExprLoweringAgreement.begin
#print axioms Named.decodeExprLoweringAgreement.nil
#print axioms Named.decodeExprLoweringAgreement.none
#print axioms Named.decodeExprLoweringAgreement.lambda
#print axioms Named.decodeExprLoweringAgreement.checkedLambda
#print axioms Named.decodeExprLoweringAgreement.checkedLambdaNode
#print axioms Named.decodeExprLoweringAgreement.letMany
#print axioms Named.decodeExprLoweringAgreement.checkedLetMany
#print axioms Named.decodeExprLoweringAgreement.matchOption
#print axioms Named.decodeExprLoweringAgreement.matchList
#print axioms Named.decodeExprLoweringAgreement.checkedMatchOption
#print axioms Named.decodeExprLoweringAgreement.checkedMatchList

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {head : CBindingWalk.Node} {tail : List CBindingWalk.Node}
    {function : Named.Expr} {arguments : List Named.Expr}
    (classified : Named.classifyExprListHead head = .application)
    (functionDecoded : Named.decodeExpr fuel headers head = some function)
    (argumentsDecoded : Named.decodeExprs fuel headers tail = some arguments) :
    Named.decodeExpr (fuel + 1) headers (.list (head :: tail)) =
      some (.app function arguments) := by
  have appEquation := Named.decodeExpr_list_application
    (fuel := fuel) (headers := headers) (head := head) (tail := tail) classified
  rw [appEquation]
  simp [functionDecoded, argumentsDecoded]

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat}
    {head : CBindingWalk.Node} {tail : List CBindingWalk.Node}
    {namedFunction : Named.Expr} {namedArguments : List Named.Expr}
    {function : Surface.Expr} {arguments : List Surface.Expr}
    (classified : Named.classifyExprListHead head = .application)
    (decoded : Named.decodeExpr (fuel + 1) headers (.list (head :: tail)) =
      some (.app namedFunction namedArguments))
    (lowered : Named.lower locals (.app namedFunction namedArguments) =
      PolyIR.erase (.app function arguments))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: tail)) (.app function arguments) = true) :
    (Named.decodeExprLoweringAgreement fuel headers locals head function ∧
      ExpansionLowering.checkExpr fuel headers variables locals true head function = true) ∧
    (Named.decodeExprsLoweringAgreement fuel headers locals tail arguments ∧
      ExpansionLowering.checkExprs fuel headers variables locals tail arguments = true) :=
  Named.decodeExpr_application_lowering_inv classified decoded lowered checked

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat}
    {head : CBindingWalk.Node} {tail : List CBindingWalk.Node}
    {function : Surface.Expr} {arguments : List Surface.Expr}
    (classified : Named.classifyExprListHead head = .application)
    (agreement : Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: tail)) (.app function arguments))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: tail)) (.app function arguments) = true) :
    (Named.decodeExprLoweringAgreement fuel headers locals head function ∧
      ExpansionLowering.checkExpr fuel headers variables locals true head function = true) ∧
    (Named.decodeExprsLoweringAgreement fuel headers locals tail arguments ∧
      ExpansionLowering.checkExprs fuel headers variables locals tail arguments = true) :=
  Named.decodeExprLoweringAgreement_application_inv classified agreement checked

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {locals : List Nat} {head : CBindingWalk.Node} {tail : List CBindingWalk.Node}
    {function : Surface.Expr} {arguments : List Surface.Expr}
    (classified : Named.classifyExprListHead head = .application)
    (functionAgreement : Named.decodeExprLoweringAgreement fuel headers locals
      head function)
    (argumentsAgreement : Named.decodeExprsLoweringAgreement fuel headers locals
      tail arguments) :
    Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: tail)) (.app function arguments) :=
  Named.decodeExprLoweringAgreement.application classified functionAgreement
    argumentsAgreement

#print axioms Named.decodeExprLoweringAgreement.application
#print axioms Named.decodeExprLoweringAgreement.checkedApplication
#print axioms Named.decodeExprLoweringAgreement.checkedIfThenElse
#print axioms Named.decodeExprLoweringAgreement.checkedBegin

example {fuel : Nat} {headers : List ExpansionLowering.Header} {locals : List Nat}
    {head typeNode valueNode : CBindingWalk.Node} {type : Surface.Ty}
    {value : Surface.Expr}
    (classified : Named.classifyExprListHead head = ExpansionLowering.ExprListHead.some)
    (valueAgreement : Named.decodeExprLoweringAgreement fuel headers locals
      valueNode value) :
    Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [typeNode, valueNode])) (.some type value) :=
  Named.decodeExprLoweringAgreement.some classified valueAgreement

#print axioms Named.decodeExprLoweringAgreement.some

example {fuel : Nat} {headers : List ExpansionLowering.Header} {locals : List Nat}
    {head conditionNode yesNode noNode : CBindingWalk.Node}
    {condition yes no : Surface.Expr}
    (classified : Named.classifyExprListHead head = ExpansionLowering.ExprListHead.ifThenElse)
    (conditionAgreement : Named.decodeExprLoweringAgreement fuel headers locals
      conditionNode condition)
    (yesAgreement : Named.decodeExprLoweringAgreement fuel headers locals yesNode yes)
    (noAgreement : Named.decodeExprLoweringAgreement fuel headers locals noNode no) :
    Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [conditionNode, yesNode, noNode]))
      (.ite condition yes no) :=
  Named.decodeExprLoweringAgreement.ifThenElse classified conditionAgreement
    yesAgreement noAgreement

#print axioms Named.decodeExprLoweringAgreement.ifThenElse

example {fuel : Nat} {headers : List ExpansionLowering.Header} {locals : List Nat}
    {head typeNode headNode tailNode : CBindingWalk.Node} {type : Surface.Ty}
    {headValue tailValue : Surface.Expr}
    (classified : Named.classifyExprListHead head = ExpansionLowering.ExprListHead.cons)
    (headAgreement : Named.decodeExprLoweringAgreement fuel headers locals
      headNode headValue)
    (tailAgreement : Named.decodeExprLoweringAgreement fuel headers locals
      tailNode tailValue) :
    Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [typeNode, headNode, tailNode]))
      (.cons type headValue tailValue) :=
  Named.decodeExprLoweringAgreement.cons classified headAgreement tailAgreement

#print axioms Named.decodeExprLoweringAgreement.cons

example {fuel : Nat} {headers : List ExpansionLowering.Header} {value : Named.Expr}
    (decoded : Named.decodeExpr (fuel + 1) headers
      (.list [a "Some", a "Integer", a "4"]) = some (.some value)) :
    Named.decodeExpr fuel headers (a "4") = some value := by
  have classified : Named.classifyExprListHead (a "Some") = .some := rfl
  exact Named.decodeExpr_list_some_inv classified decoded

example : ExpansionLowering.checkExpr 2 [] [] [] false
    (.list [a "Some", a "Integer", a "4"])
    (.some .integer (.int 4)) = true := by
  rfl

example : ExpansionLowering.checkExpr 2 [] [] [] false
    (.list [a "Some", a "Integer", a "4"])
    (.some .integer (.int 4)) = true →
    ExpansionLowering.checkExpr 1 [] [] [] false (a "4") (.int 4) = true := by
  intro accepted
  have classified : ExpansionLowering.classifyExprListHead (a "Some") = .some := rfl
  exact (ExpansionLowering.checkExpr_list_some_inv classified accepted).2

example : Named.decodeExprLoweringAgreement 2 [] []
    (.list [a "Some", a "Integer", a "4"])
    (.some .integer (.int 4)) ∧
    ExpansionLowering.checkExpr 2 [] [] [] false
      (.list [a "Some", a "Integer", a "4"])
      (.some .integer (.int 4)) = true := by
  constructor
  · exact ⟨.some (.int 4), by rfl, by rfl⟩
  · rfl

example : ExpansionLowering.readType 1 [] (a "Integer") = some .integer ∧
    (Named.decodeExprLoweringAgreement 1 [] [] (a "4") (.int 4) ∧
      ExpansionLowering.checkExpr 1 [] [] [] false (a "4") (.int 4) = true) := by
  have classified : Named.classifyExprListHead (a "Some") = .some := rfl
  have agreement : Named.decodeExprLoweringAgreement 2 [] []
      (.list [a "Some", a "Integer", a "4"])
      (.some .integer (.int 4)) := ⟨.some (.int 4), by rfl, by rfl⟩
  exact Named.decodeExprLoweringAgreement_some_inv (variables := [])
    classified agreement (by rfl)

private def consForm : CBindingWalk.Node :=
  .list [a "Cons", a "Integer", a "1", .list [a "Nil", a "Integer"]]

example : Named.decodeExprLoweringAgreement 3 [] [] consForm
    (.cons .integer (.int 1) (.nil .integer)) ∧
    ExpansionLowering.checkExpr 3 [] [] [] false consForm
      (.cons .integer (.int 1) (.nil .integer)) = true := by
  constructor
  · exact ⟨.cons (.int 1) .nil, by rfl, by rfl⟩
  · rfl

example : ExpansionLowering.readType 2 [] (a "Integer") = some .integer ∧
    (Named.decodeExprLoweringAgreement 2 [] [] (a "1") (.int 1) ∧
      ExpansionLowering.checkExpr 2 [] [] [] false (a "1") (.int 1) = true) ∧
    (Named.decodeExprLoweringAgreement 2 [] [] (.list [a "Nil", a "Integer"])
        (.nil .integer) ∧
      ExpansionLowering.checkExpr 2 [] [] [] false
        (.list [a "Nil", a "Integer"]) (.nil .integer) = true) := by
  have classified : Named.classifyExprListHead (a "Cons") = .cons := rfl
  have agreement : Named.decodeExprLoweringAgreement 3 [] [] consForm
      (.cons .integer (.int 1) (.nil .integer)) :=
    ⟨.cons (.int 1) .nil, by rfl, by rfl⟩
  exact Named.decodeExprLoweringAgreement_cons_inv
    (variables := []) classified agreement (by rfl)

private def ifForm : CBindingWalk.Node := .list [a "if", a "true", a "1", a "2"]

example : Named.decodeExprLoweringAgreement 2 [] [] ifForm
    (.ite (.bool true) (.int 1) (.int 2)) ∧
    ExpansionLowering.checkExpr 2 [] [] [] false ifForm
      (.ite (.bool true) (.int 1) (.int 2)) = true := by
  constructor
  · exact ⟨.ite (.bool true) (.int 1) (.int 2), by rfl, by rfl⟩
  · rfl

example :
    (Named.decodeExprLoweringAgreement 1 [] [] (a "true") (.bool true) ∧
      ExpansionLowering.checkExpr 1 [] [] [] false (a "true") (.bool true) = true) ∧
    (Named.decodeExprLoweringAgreement 1 [] [] (a "1") (.int 1) ∧
      ExpansionLowering.checkExpr 1 [] [] [] false (a "1") (.int 1) = true) ∧
    (Named.decodeExprLoweringAgreement 1 [] [] (a "2") (.int 2) ∧
      ExpansionLowering.checkExpr 1 [] [] [] false (a "2") (.int 2) = true) := by
  have classified : Named.classifyExprListHead (a "if") = .ifThenElse := rfl
  have agreement : Named.decodeExprLoweringAgreement 2 [] [] ifForm
      (.ite (.bool true) (.int 1) (.int 2)) :=
    ⟨.ite (.bool true) (.int 1) (.int 2), by rfl, by rfl⟩
  exact Named.decodeExprLoweringAgreement_ifThenElse_inv
    classified agreement (by rfl)

private def beginForm : CBindingWalk.Node :=
  .list [a "begin", a "1", a "2", a "3"]

example : Named.decodeExprLoweringAgreement 4 [] [] beginForm
    (.begin (.int 1) [.int 2, .int 3]) ∧
    ExpansionLowering.checkExpr 4 [] [] [] false beginForm
      (.begin (.int 1) [.int 2, .int 3]) = true := by
  constructor
  · exact ⟨.begin (.int 1) [.int 2, .int 3], by rfl, by rfl⟩
  · rfl

example :
    (Named.decodeExprLoweringAgreement 3 [] [] (a "1") (.int 1) ∧
      ExpansionLowering.checkExpr 3 [] [] [] false (a "1") (.int 1) = true) ∧
    (Named.decodeExprsLoweringAgreement 3 [] [] [a "2", a "3"] [.int 2, .int 3] ∧
      ExpansionLowering.checkExprs 3 [] [] [] [a "2", a "3"] [.int 2, .int 3] = true) := by
  have classified : Named.classifyExprListHead (a "begin") = .begin := rfl
  have agreement : Named.decodeExprLoweringAgreement 4 [] [] beginForm
      (.begin (.int 1) [.int 2, .int 3]) :=
    ⟨.begin (.int 1) [.int 2, .int 3], by rfl, by rfl⟩
  exact Named.decodeExprLoweringAgreement_begin_inv classified agreement (by rfl)

private def nilForm : CBindingWalk.Node := .list [a "Nil", a "Integer"]

example : Named.decodeExprLoweringAgreement 2 [] [] nilForm (.nil .integer) ∧
    ExpansionLowering.checkExpr 2 [] [] [] false nilForm (.nil .integer) = true := by
  constructor
  · exact ⟨.nil, by rfl, by rfl⟩
  · rfl

example : ExpansionLowering.readType 1 [] (a "Integer") = some .integer := by
  have classified : Named.classifyExprListHead (a "Nil") = .nil := rfl
  have agreement : Named.decodeExprLoweringAgreement 2 [] [] nilForm (.nil .integer) :=
    ⟨.nil, by rfl, by rfl⟩
  exact Named.decodeExprLoweringAgreement_nil_inv
    (variables := []) classified agreement (by rfl)

private def noneForm : CBindingWalk.Node := .list [a "None", a "Integer"]

example : Named.decodeExprLoweringAgreement 2 [] [] noneForm (.none .integer) ∧
    ExpansionLowering.checkExpr 2 [] [] [] false noneForm (.none .integer) = true := by
  constructor
  · exact ⟨.none, by rfl, by rfl⟩
  · rfl

example : ExpansionLowering.readType 1 [] (a "Integer") = some .integer := by
  have classified : Named.classifyExprListHead (a "None") = .none := rfl
  have agreement : Named.decodeExprLoweringAgreement 2 [] [] noneForm (.none .integer) :=
    ⟨.none, by rfl, by rfl⟩
  exact Named.decodeExprLoweringAgreement_none_inv
    (variables := []) classified agreement (by rfl)

#print axioms Named.decodeExpr_list_application
#print axioms Named.decodeExpr_list_application_inv
#print axioms Named.decodeExpr_application_lowering_inv
#print axioms Named.decodeExprLoweringAgreement_application_inv
#print axioms Named.decodeExpr_list_some_inv
#print axioms ExpansionLowering.checkExpr_list_some_inv
#print axioms Named.decodeExprLoweringAgreement_some_inv
#print axioms Named.decodeExpr_list_cons_inv
#print axioms ExpansionLowering.checkExpr_list_cons_inv
#print axioms Named.decodeExprLoweringAgreement_cons_inv
#print axioms Named.decodeExpr_list_ifThenElse_inv
#print axioms ExpansionLowering.checkExpr_list_ifThenElse_inv
#print axioms Named.decodeExprLoweringAgreement_ifThenElse_inv
#print axioms Named.decodeExpr_list_begin_inv
#print axioms ExpansionLowering.checkExpr_list_begin_inv
#print axioms Named.decodeExprLoweringAgreement_begin_inv
#print axioms Named.decodeExpr_list_nil
#print axioms ExpansionLowering.checkExpr_list_nil_inv
#print axioms Named.decodeExprLoweringAgreement_nil_inv
#print axioms Named.decodeExpr_list_none
#print axioms ExpansionLowering.checkExpr_list_none_inv
#print axioms Named.decodeExprLoweringAgreement_none_inv
#print axioms Named.parameterIds_of_readParameters

example :
    (CBindingWalk.bindParameters
      [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]] []) =
      some [⟨"x", 17, 17⟩] := by decide

example :
    (some [(17, Surface.Ty.integer)] : Option (List (Nat × Surface.Ty))) =
      ExpansionLowering.readParameters 1 []
        [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]] := by decide

example :
    ([⟨"x", 17, 17⟩] : CBindingWalk.Environment).map CNameResolution.Entry.identity =
      (([(17, Surface.Ty.integer)] : List (Nat × Surface.Ty)).map Prod.fst).reverse := by
  exact Named.bindParameters_identities_of_readParameters
    (fuel := 1) (variables := [])
    (nodes := [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]])
    (parameters := [(17, Surface.Ty.integer)]) (environment := [])
    (result := [⟨"x", 17, 17⟩]) (by decide) (by decide)

#print axioms Named.bindParameters_identities_of_readParameters

example : ∃ entries,
    Named.parameterEntries
      [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]] = some entries ∧
    entries.map CNameResolution.Entry.identity = [17] ∧
    ∀ entry, entry ∈ entries → Lexical.identifier entry.name = true := by
  exact Named.parameterEntries_of_readParameters
    (fuel := 1) (variables := [])
    (nodes := [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]])
    (parameters := [(17, Surface.Ty.integer)]) (by decide)

#print axioms Named.parameterEntries_of_readParameters

example : ∃ entries,
    Named.parameterEntries
      [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]] = some entries ∧
    ([⟨"x", 17, 17⟩] : CBindingWalk.Environment) =
      entries.reverse ++ ([] : CBindingWalk.Environment) ∧
    entries.map CNameResolution.Entry.identity = [17] ∧
    ∀ entry, entry ∈ entries → Lexical.identifier entry.name = true := by
  exact Named.bindParameters_checked_context
    (fuel := 1) (variables := [])
    (nodes := [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]])
    (parameters := [(17, Surface.Ty.integer)]) (environment := [])
    (result := [⟨"x", 17, 17⟩]) (by decide) (by decide)

#print axioms Named.bindParameters_checked_context

example : Lexical.identifier "x" = true := by
  exact Named.accepted_parameter_reference_lexical
    (fuel := 1) (variables := [])
    (nodes := [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]])
    (parameters := [(17, Surface.Ty.integer)]) (environment := [])
    (result := [⟨"x", 17, 17⟩]) (by decide) (by decide)
    (by intro entry member; cases member)
    (site := ⟨"x", 17, [⟨"x", 17, 17⟩], [⟨"x", 17, 17⟩]⟩)
    (atom := ⟨"x", none, 500⟩) rfl rfl (by decide)

#print axioms Named.accepted_parameter_reference_lexical

example : Lexical.identifier "x" = true := by
  exact Named.walked_parameter_reference_lexical
    (parameterFuel := 1) (walkFuel := 0) (variables := [])
    (nodes := [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]])
    (parameters := [(17, Surface.Ty.integer)]) (outerEnvironment := [])
    (localEnvironment := [⟨"x", 17, 17⟩]) (by decide) (by decide)
    (by intro entry member; cases member) (definitions := [])
    (atom := ⟨"x", none, 500⟩) (selected := 17)
    (site := ⟨"x", 17, [⟨"x", 17, 17⟩], [⟨"x", 17, 17⟩]⟩)
    rfl (by native_decide)
    (by have h : CBindingWalk.literal "x" = false := by native_decide
        simp [CBindingWalk.walk, CBindingWalk.walkOperations, h])
    (by decide)

#print axioms Named.walked_parameter_reference_lexical

example : ∀ entry, entry ∈ CBindingWalk.builtinEnvironment →
    Lexical.identifier entry.name = true := by
  exact CBindingWalk.builtinEnvironment_lexical

#print axioms CBindingWalk.builtinEnvironment_lexical

example : ∀ entry, entry ∈ (⟨"x", 17, 17⟩ :: CBindingWalk.builtinEnvironment) →
    Lexical.identifier entry.name = true := by
  exact CBindingWalk.bindParameters_lexical
    [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]]
    CBindingWalk.builtinEnvironment (⟨"x", 17, 17⟩ :: CBindingWalk.builtinEnvironment)
    CBindingWalk.builtinEnvironment_lexical
    (by decide)

#print axioms CBindingWalk.bindParameters_lexical

example : ∀ entry, entry ∈ ([⟨"x", 17, 17⟩, ⟨"y", 23, 23⟩] : CBindingWalk.Environment) →
    Lexical.identifier entry.name = true := by
  exact CBindingWalk.bindPatterns_lexical
    [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"y", none, 23⟩ 0] []
    [⟨"x", 17, 17⟩, ⟨"y", 23, 23⟩]
    (by intro entry member; cases member) (by decide)

#print axioms CBindingWalk.bindPatterns_lexical

example : ∃ environment,
    CBindingWalk.globals [] CBindingWalk.builtinEnvironment = some environment ∧
    ∀ entry, entry ∈ environment → Lexical.identifier entry.name = true := by
  exact CBindingWalk.references_global_environment_lexical
    CBindingWalk.builtinEnvironment_lexical (fuel := 0) (forms := []) (sites := [])
    (by simp [CBindingWalk.references, CBindingWalk.globals,
      CBindingWalk.definitionScopes, CBindingWalk.walkProgram])

#print axioms CBindingWalk.references_global_environment_lexical

example : ∀ scope, scope ∈ [CBindingWalk.builtinEnvironment] →
    ∀ entry, entry ∈ scope → Lexical.identifier entry.name = true := by
  exact CBindingWalk.definitionScopes_lexical [] CBindingWalk.builtinEnvironment
    [CBindingWalk.builtinEnvironment] CBindingWalk.builtinEnvironment_lexical (by rfl)

#print axioms CBindingWalk.definitionScopes_lexical

example : ∃ globalEnvironment definitions,
    CBindingWalk.globals [] CBindingWalk.builtinEnvironment = some globalEnvironment ∧
    CBindingWalk.definitionScopes [] globalEnvironment = some definitions ∧
    (∀ entry, entry ∈ globalEnvironment → Lexical.identifier entry.name = true) ∧
    (∀ scope, scope ∈ definitions → ∀ entry, entry ∈ scope →
      Lexical.identifier entry.name = true) := by
  exact CBindingWalk.references_environments_lexical
    CBindingWalk.builtinEnvironment_lexical (fuel := 0) (forms := []) (sites := [])
    (by simp [CBindingWalk.references, CBindingWalk.globals,
      CBindingWalk.definitionScopes, CBindingWalk.walkProgram])

#print axioms CBindingWalk.references_environments_lexical
#print axioms CBindingWalk.walkDeclaration_final_environment_lexical
#print axioms CBindingWalk.walkProgram_final_environment_lexical
#print axioms CBindingWalk.walkDeclaration_sites_lexical_of_walk
#print axioms CBindingWalk.walkProgram_sites_lexical_of_declarations
#print axioms CBindingWalk.walkBindings_final_environment_lexical
#print axioms CBindingWalk.walkCases_sites_lexical_of_walk
#print axioms CBindingWalk.walkBindings_sites_lexical_of_walk
#print axioms CBindingWalk.walkMatch_sites_lexical_of_walk
#print axioms CBindingWalk.walk_lambda_sites_lexical_of_body
#print axioms CBindingWalk.walk_let_sites_lexical_of_bindings_and_body
#print axioms CBindingWalk.walk_if_sites_lexical_of_branches
#print axioms CBindingWalk.walk_ordinary_sites_lexical_of_nodes
#print axioms CBindingWalk.walk_typeApp_sites_lexical_of_function
#print axioms CBindingWalk.walk_atom_sites_environments_lexical
#print axioms CBindingWalk.walk_sites_lexical_of_lower_walk
#print axioms CBindingWalk.walk_sites_environments_lexical
#print axioms CBindingWalk.references_sites_environments_lexical
#print axioms CBindingWalk.walkProgram_head_declaration_sites_mem
#print axioms CBindingWalk.walkDeclaration_function_body_sites
#print axioms CBindingWalk.references_head_function_body_sites_mem
#print axioms CBindingWalk.walkProgram_occurrence_sites_mem
#print axioms CBindingWalk.walkProgram_occurrence_of_form_mem
#print axioms CBindingWalk.walkProgram_form_sites_mem
#print axioms CBindingWalk.walkProgram_occurrence_declaration_accepted
#print axioms CBindingWalk.walkProgram_occurrence_function_body_sites_mem
#print axioms CBindingWalk.references_occurrence_function_body_sites_mem

example : ∀ entry, entry ∈ CBindingWalk.builtinEnvironment →
    Lexical.identifier entry.name = true := by
  exact CBindingWalk.walk_atom_site_environment_lexical
    (fuel := 0) (definitions := [CBindingWalk.builtinEnvironment])
    (env := []) (atom := ⟨"x", some 0, 500⟩) (selected := 17)
    (site := ⟨"x", 17, CBindingWalk.builtinEnvironment, []⟩)
    (by native_decide)
    (by have h : CBindingWalk.literal "x" = false := by native_decide
        simp [CBindingWalk.walk, CBindingWalk.walkOperations, h,
          List.get?_cons_zero] <;> rfl)
    (by intro entry member; cases member)
    (by
      intro scope scopeMember entry entryMember
      simp at scopeMember
      subst scope
      exact CBindingWalk.builtinEnvironment_lexical entry entryMember)

#print axioms CBindingWalk.walk_atom_site_environment_lexical

example : Lexical.identifier "+" = true := by
  exact CBindingWalk.accepted_walked_atom_lexical
    (fuel := 0) (definitions := [CBindingWalk.builtinEnvironment])
    (env := CBindingWalk.builtinEnvironment) (atom := ⟨"+", some 0, 500⟩)
    (selected := 3) (site := ⟨"+", 3, CBindingWalk.builtinEnvironment,
      CBindingWalk.builtinEnvironment⟩)
    (by native_decide)
    (by have h : CBindingWalk.literal "+" = false := by native_decide
        simp [CBindingWalk.walk, CBindingWalk.walkOperations, h,
          List.get?_cons_zero] <;> rfl)
    (by decide) CBindingWalk.builtinEnvironment_lexical
    (by
      intro scope scopeMember entry entryMember
      simp at scopeMember
      subst scope
      exact CBindingWalk.builtinEnvironment_lexical entry entryMember)

#print axioms CBindingWalk.accepted_walked_atom_lexical

example : Lexical.identifier "x" = true := by
  exact Named.walked_global_parameter_reference_lexical
    (parameterFuel := 1) (walkFuel := 0) (forms := [])
    (builtins := CBindingWalk.builtinEnvironment)
    (globalEnvironment := CBindingWalk.builtinEnvironment)
    (outerEnvironment := CBindingWalk.builtinEnvironment)
    (localEnvironment := ⟨"x", 17, 17⟩ :: CBindingWalk.builtinEnvironment)
    (variables := [])
    (nodes := [.list [.atom ⟨"x", none, 17⟩ 0, .atom ⟨"Integer", none, 18⟩ 0]])
    (parameters := [(17, Surface.Ty.integer)]) CBindingWalk.builtinEnvironment_lexical
    (by simp [CBindingWalk.globals]) rfl (by decide) (by decide) (definitions := [])
    (atom := ⟨"x", none, 500⟩) (selected := 17)
    (site := ⟨"x", 17, ⟨"x", 17, 17⟩ :: CBindingWalk.builtinEnvironment,
      ⟨"x", 17, 17⟩ :: CBindingWalk.builtinEnvironment⟩) rfl (by native_decide)
    (by have h : CBindingWalk.literal "x" = false := by native_decide
        simp [CBindingWalk.walk, CBindingWalk.walkOperations, h])
    (by decide)

#print axioms Named.walked_global_parameter_reference_lexical
#print axioms Named.decodeExpr_list_lambda_inv
#print axioms ExpansionLowering.checkExpr_list_lambda_inv
#print axioms Named.decodeExprLoweringAgreement_lambda_inv
#print axioms Named.letParts_of_readBindings
#print axioms Named.decodeLetMany_inv
#print axioms Named.decodeExpr_list_letMany_inv
#print axioms ExpansionLowering.checkExpr_list_letMany_inv
#print axioms Named.lower_letMany_shape
#print axioms Named.decodeExprLoweringAgreement_letMany_inv
#print axioms Named.lower_matchList_shape
#print axioms Named.lower_matchOption_shape
#print axioms ExpansionLowering.checkExpr_list_matchList_inv
#print axioms ExpansionLowering.checkExpr_list_matchOption_inv
#print axioms ExpansionLowering.caseParts_success_inv
#print axioms ExpansionLowering.caseParts_tag_unique
#print axioms ExpansionLowering.casesParts_success_inv
#print axioms ExpansionLowering.casesParts_list_option_disjoint
#print axioms Named.decodeExpr_list_matchList_inv
#print axioms Named.decodeExpr_list_matchOption_inv
#print axioms Named.decodeExprLoweringAgreement_matchList_inv
#print axioms Named.decodeExprLoweringAgreement_matchOption_inv

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat}
    {head : CBindingWalk.Node} {params : List CBindingWalk.Node}
    {resultNode bodyNode : CBindingWalk.Node}
    {types : List Surface.Ty} {result : Surface.Ty} {body : Surface.Expr}
    (classified : Named.classifyExprListHead head = .lambda)
    (agreement : Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [.list params, resultNode, bodyNode])) (.lam types result body))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [.list params, resultNode, bodyNode])) (.lam types result body) = true) :
    ∃ parameters, ExpansionLowering.readParameters fuel variables params = some parameters ∧
      ExpansionLowering.readType fuel variables resultNode = some result ∧
      parameters.map Prod.snd = types ∧
      (Named.decodeExprLoweringAgreement fuel headers (parameters.map Prod.fst ++ locals)
          bodyNode body ∧
        ExpansionLowering.checkExpr fuel headers variables (parameters.map Prod.fst ++ locals)
          false bodyNode body = true) :=
  Named.decodeExprLoweringAgreement_lambda_inv classified agreement checked

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat}
    {head bodyNode : CBindingWalk.Node} {bindings : List CBindingWalk.Node}
    {types : List Surface.Ty} {values : List Surface.Expr} {body : Surface.Expr}
    (classified : Named.classifyExprListHead head = .letMany)
    (agreement : Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body) = true) :
    ∃ parameters inputs,
      ExpansionLowering.readBindings fuel variables bindings = some (parameters, inputs) ∧
      parameters.map Prod.snd = types ∧
      (Named.decodeExprsLoweringAgreement fuel headers locals inputs values ∧
        ExpansionLowering.checkExprs fuel headers variables locals inputs values = true) ∧
      (Named.decodeExprLoweringAgreement fuel headers (parameters.map Prod.fst ++ locals)
          bodyNode body ∧
        ExpansionLowering.checkExpr fuel headers variables
          (parameters.map Prod.fst ++ locals) false bodyNode body = true) :=
  Named.decodeExprLoweringAgreement_letMany_inv classified agreement checked

example {locals : List Nat} {named : Named.Expr}
    {target empty full : Surface.Expr}
    (lowered : Named.lower locals named = PolyIR.erase (.matchList target empty full)) :
    ∃ namedTarget namedEmpty head tail namedFull,
      named = .matchList namedTarget namedEmpty head tail namedFull ∧
      Named.lower locals namedTarget = PolyIR.erase target ∧
      Named.lower locals namedEmpty = PolyIR.erase empty ∧
      Named.lower (head :: tail :: locals) namedFull = PolyIR.erase full :=
  Named.lower_matchList_shape lowered

example {locals : List Nat} {named : Named.Expr}
    {target empty full : Surface.Expr}
    (lowered : Named.lower locals named = PolyIR.erase (.matchOption target empty full)) :
    ∃ namedTarget namedEmpty binder namedFull,
      named = .matchOption namedTarget namedEmpty binder namedFull ∧
      Named.lower locals namedTarget = PolyIR.erase target ∧
      Named.lower locals namedEmpty = PolyIR.erase empty ∧
      Named.lower (binder :: locals) namedFull = PolyIR.erase full :=
  Named.lower_matchOption_shape lowered

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat}
    {head targetNode : CBindingWalk.Node} {cases : List CBindingWalk.Node}
    {target empty full : Surface.Expr}
    (classified : Named.classifyExprListHead head = .matchExpr)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: targetNode :: cases)) (.matchOption target empty full) = true) :
    ∃ emptyNode valueNode fullNode valueId,
      ExpansionLowering.casesParts "None" "Some" cases =
        some (emptyNode, [valueNode], fullNode) ∧
      ExpansionLowering.binder valueNode = some valueId ∧
      ExpansionLowering.checkExpr fuel headers variables locals false targetNode target = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false emptyNode empty = true ∧
      ExpansionLowering.checkExpr fuel headers variables (valueId :: locals) false
        fullNode full = true :=
  ExpansionLowering.checkExpr_list_matchOption_inv classified checked

example {tag : String} {node : CBindingWalk.Node} {bindings : List CBindingWalk.Node}
    {body : CBindingWalk.Node}
    (parsed : ExpansionLowering.caseParts tag node = some (bindings, body)) :
    ∃ head, node = .list [.list (head :: bindings), body] ∧
      ExpansionLowering.name head = some tag :=
  ExpansionLowering.caseParts_success_inv parsed

example {tag₁ tag₂ : String} {node : CBindingWalk.Node}
    {bindings₁ bindings₂ : List CBindingWalk.Node} {body₁ body₂ : CBindingWalk.Node}
    (parsed₁ : ExpansionLowering.caseParts tag₁ node = some (bindings₁, body₁))
    (parsed₂ : ExpansionLowering.caseParts tag₂ node = some (bindings₂, body₂)) :
    tag₁ = tag₂ :=
  ExpansionLowering.caseParts_tag_unique parsed₁ parsed₂

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat}
    {head targetNode : CBindingWalk.Node} {cases : List CBindingWalk.Node}
    {target empty full : Surface.Expr}
    (classified : Named.classifyExprListHead head = .matchExpr)
    (agreement : Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: targetNode :: cases)) (.matchList target empty full))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: targetNode :: cases)) (.matchList target empty full) = true) :
    ∃ emptyNode headNode tailNode fullNode headId tailId,
      ExpansionLowering.casesParts "Nil" "Cons" cases =
        some (emptyNode, [headNode, tailNode], fullNode) ∧
      ExpansionLowering.binder headNode = some headId ∧
      ExpansionLowering.binder tailNode = some tailId ∧
      (Named.decodeExprLoweringAgreement fuel headers locals targetNode target ∧
        ExpansionLowering.checkExpr fuel headers variables locals false
          targetNode target = true) ∧
      (Named.decodeExprLoweringAgreement fuel headers locals emptyNode empty ∧
        ExpansionLowering.checkExpr fuel headers variables locals false
          emptyNode empty = true) ∧
      (Named.decodeExprLoweringAgreement fuel headers (headId :: tailId :: locals)
          fullNode full ∧
        ExpansionLowering.checkExpr fuel headers variables (headId :: tailId :: locals)
          false fullNode full = true) :=
  Named.decodeExprLoweringAgreement_matchList_inv classified agreement checked

example {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat}
    {head targetNode : CBindingWalk.Node} {cases : List CBindingWalk.Node}
    {target empty full : Surface.Expr}
    (classified : Named.classifyExprListHead head = .matchExpr)
    (agreement : Named.decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: targetNode :: cases)) (.matchOption target empty full))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: targetNode :: cases)) (.matchOption target empty full) = true) :
    ∃ emptyNode valueNode fullNode valueId,
      ExpansionLowering.casesParts "None" "Some" cases =
        some (emptyNode, [valueNode], fullNode) ∧
      ExpansionLowering.binder valueNode = some valueId ∧
      (Named.decodeExprLoweringAgreement fuel headers locals targetNode target ∧
        ExpansionLowering.checkExpr fuel headers variables locals false
          targetNode target = true) ∧
      (Named.decodeExprLoweringAgreement fuel headers locals emptyNode empty ∧
        ExpansionLowering.checkExpr fuel headers variables locals false
          emptyNode empty = true) ∧
      (Named.decodeExprLoweringAgreement fuel headers (valueId :: locals) fullNode full ∧
        ExpansionLowering.checkExpr fuel headers variables (valueId :: locals)
          false fullNode full = true) :=
  Named.decodeExprLoweringAgreement_matchOption_inv classified agreement checked

private def sourceForm : CBindingWalk.Node := .list [a "defun", a "main" 10,
  .list [], a "Integer", .list [a "+" 22 3, a "40", a "2"]]

example : Named.decodeExprs 10 [] [a "1", a "2"] =
    some [.int 1, .int 2] := by rfl

example {expressions : List Named.Expr}
    (decoded : Named.decodeExprs 10 [] [a "1", a "2"] = some expressions) :
    expressions.length = 2 :=
  Named.decodeExprs_length decoded

example {bindings : List CBindingWalk.Node} {ids : List Nat} {values : List CBindingWalk.Node}
    (decoded : Named.letParts bindings = some (ids, values)) :
    ids.length = values.length :=
  Named.letParts_lengths decoded

example : ∃ binderNode typeNode,
    ([.list [.list [a "x" 16 16, a "Integer"], a "1"],
      .list [.list [a "y" 19 19, a "Integer"], a "2"]] : List CBindingWalk.Node).get? 1 =
        some (.list [.list [binderNode, typeNode], a "2"]) ∧
      ExpansionLowering.binder binderNode = some 19 := by
  apply Named.letParts_get?_source_row
    (bindings := [.list [.list [a "x" 16 16, a "Integer"], a "1"],
      .list [.list [a "y" 19 19, a "Integer"], a "2"]])
    (ids := [16, 19]) (values := [a "1", a "2"])
  · rfl
  · rfl
  · rfl

example : ∃ binderNode typeNode,
    ([.list [.list [a "x" 16 16, a "Integer"], a "1"],
      .list [.list [a "y" 19 19, a "Integer"], a "2"]] : List CBindingWalk.Node).get? 1 =
        some (.list [.list [binderNode, typeNode], a "2"]) ∧
      ExpansionLowering.binder binderNode = some 19 ∧
      ([((16, Surface.Ty.integer)), ((19, Surface.Ty.integer))] :
        List (Nat × Surface.Ty)).get? 1 = some (19, .integer) := by
  apply Named.readBindings_get?_source_row
    (fuel := 3) (variables := [])
    (bindings := [.list [.list [a "x" 16 16, a "Integer"], a "1"],
      .list [.list [a "y" 19 19, a "Integer"], a "2"]])
    (parameters := [(16, Surface.Ty.integer), (19, Surface.Ty.integer)])
    (values := [a "1", a "2"])
    (parsed := by rfl)
    (index := 1) (identity := 19) (type := .integer) (value := a "2")
  · rfl
  · rfl

example : ∃ identity type restParameters restValues,
    ExpansionLowering.binder (a "y" 19 19) = some identity ∧
    ExpansionLowering.readType 1 [] (a "Integer") = some type ∧
    ExpansionLowering.readBindings 1 [] [] = some (restParameters, restValues) ∧
    [(19, Surface.Ty.integer)] = (identity, type) :: restParameters ∧
    [a "2"] = a "2" :: restValues := by
  exact ExpansionLowering.readBindings_row_inv (fuel := 1) (parsed := by rfl)

example : ∃ binderNode typeNode,
    ([.list [.list [a "x" 16 16, a "Integer"], a "1"],
      .list [.list [a "y" 19 19, a "Integer"], a "2"]] : List CBindingWalk.Node).get? 1 =
        some (.list [.list [binderNode, typeNode], a "2"]) ∧
      ExpansionLowering.binder binderNode = some 19 ∧
      ExpansionLowering.readType 1 [] typeNode = some Surface.Ty.integer := by
  apply ExpansionLowering.readBindings_get?_typed_row
    (fuel := 1) (index := 1) (variables := [])
    (bindings := [.list [.list [a "x" 16 16, a "Integer"], a "1"],
      .list [.list [a "y" 19 19, a "Integer"], a "2"]])
    (parameters := [(16, Surface.Ty.integer), (19, Surface.Ty.integer)])
    (values := [a "1", a "2"]) (identity := 19) (type := .integer)
    (value := a "2") (parsed := by rfl)
  · rfl
  · rfl

#print axioms Named.readBindings_get?_source_row
#print axioms ExpansionLowering.readBindings_row_inv
#print axioms ExpansionLowering.readBindings_get?_typed_row

example : (Named.decodeProgram 40 [sourceForm]).isSome = true := by decide
example : ExpansionLowering.checkMain 40 [sourceForm] 0 = true := by decide
example : ExpansionLowering.checkMain 40 [sourceForm] 1 = false := by decide

-- Decoding preserves identities; conversion to positional locals is a separate function.
example : Named.decodeExpr 40 [] (a "x" 28 13) = some (.var 13) := by rfl
example : Named.lower [16, 13] (.var 13) = .var 1 := by rfl

example : Named.lowerEnv (Named.bind [13, 16] [.int 2, .bool true] ++ [(21, .unit)]) =
    [PolyIR.Value.int 2, .bool true, .unit] := by
  exact Named.lowerEnv_bind_append [13, 16] [.int 2, .bool true] [(21, .unit)] rfl

example : Named.identities (Named.bind [13, 16] [.int 2, .bool true] ++ [(21, .unit)]) =
    [13, 16, 21] := by
  exact Named.identities_bind_append [13, 16] [.int 2, .bool true] [(21, .unit)] rfl

example : Named.lower (Named.identities (Named.bind [13, 16] [.int 2, .bool true] ++
      [(21, .unit)])) (.var 13) = .var 0 := by
  exact Named.lower_call_body [13, 16] [.int 2, .bool true] [(21, .unit)] (.var 13) rfl

example : ∃ value,
    Named.Evaluates [] [] (.letMany [13] [.int 42] (.var 13)) value ∧
      Named.lowerValue value = PolyIR.Value.int 42 := by
  have argumentsReflected : ∀ {irValues},
      PolyIR.ArgumentsEvaluate [] [] [(.int 42)] irValues →
      ∃ sourceValues, Named.ArgumentsEvaluate [] [] [(.int 42)] sourceValues ∧
        Named.lowerValues sourceValues = irValues := by
    intro irValues evaluated
    cases evaluated with
    | cons headEval tailEval =>
        cases tailEval with
        | nil =>
            obtain ⟨sourceHead, sourceHeadEval, headLowered⟩ :=
              Named.integer_evaluation_reflected [] [] 42 _ headEval
            exact ⟨[sourceHead], .cons sourceHeadEval .nil, by
              simp [Named.lowerValues, headLowered]⟩
  have bodyReflected : ∀ (sourceValues : List Named.Value)
      (irValues : List PolyIR.Value), sourceValues.length = 1 →
      Named.lowerValues sourceValues = irValues → ∀ {result},
        PolyIR.Evaluates [] (irValues ++ []) (.var 0) result →
        ∃ sourceValue,
          Named.Evaluates [] (Named.bind [13] sourceValues ++ []) (.var 13) sourceValue ∧
            Named.lowerValue sourceValue = result := by
    intro sourceValues irValues arity lowered result evaluated
    cases sourceValues with
    | nil => simp at arity
    | cons sourceHead rest =>
        cases rest with
        | nil =>
            have irValuesEq : irValues = [Named.lowerValue sourceHead] := by
              simpa [Named.lowerValues] using lowered.symm
            subst irValues
            have sourceEval : PolyIR.Evaluates [] [Named.lowerValue sourceHead]
                (.var (Named.position 13 [13])) result := by
              simpa [Named.position] using evaluated
            exact Named.variable_evaluation_reflected [] [(13, sourceHead)] 13 result (by
              simpa [Named.lowerDefinitions, Named.lowerEnv, Named.identities, Named.position]
                using sourceEval)
        | cons _ _ => simp at arity
  have irEval : PolyIR.Evaluates [] []
      (.letMany [.int 42] (.var 0)) (.int 42) :=
    .letMany (.cons .int .nil) (.var (by rfl))
  exact Named.letMany_evaluation_reflected [] [] [13] [.int 42] (.var 13) rfl
    argumentsReflected bodyReflected (.int 42)
    (by simpa [Named.lower_eq, Named.lowerMany_eq] using irEval)

-- Reverse reflection requires well-scoped source letMany binders: lowering erases their IDs.
example : Named.lower [] (.letMany [] [.int 42] (.var 0)) =
    .letMany [.int 42] (.var 0) := rfl

example : PolyIR.Evaluates [] [] (.letMany [.int 42] (.var 0)) (.int 42) :=
  .letMany (.cons .int .nil) (.var (by rfl))

example : ¬ ∃ value,
    Named.Evaluates [] [] (.letMany [] [.int 42] (.var 0)) value := by
  intro evaluated
  obtain ⟨value, evaluated⟩ := evaluated
  cases evaluated with
  | letMany arguments arity _ =>
      cases arguments with
      | cons _ tail =>
          cases tail
          simp at arity

example : ∃ value,
    Named.Evaluates [] []
      (.matchList (.cons (.int 2) .nil) (.int 0) 13 16 (.var 13)) value ∧
      Named.lowerValue value = PolyIR.Value.int 2 := by
  have intTwo : ∀ {value}, PolyIR.Evaluates [] [] (.int 2) value →
      ∃ sourceValue, Named.Evaluates [] [] (.int 2) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.integer_evaluation_reflected [] [] 2 value evaluated
  have nilReflected : ∀ {value}, PolyIR.Evaluates [] [] .nil value →
      ∃ sourceValue, Named.Evaluates [] [] .nil sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.nil_evaluation_reflected [] [] value evaluated
  have targetReflected : ∀ {value},
      PolyIR.Evaluates [] [] (.cons (.int 2) .nil) value →
      ∃ sourceValue, Named.Evaluates [] [] (.cons (.int 2) .nil) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.cons_evaluation_reflected [] [] (.int 2) .nil intTwo nilReflected value evaluated
  have emptyReflected : ∀ {value}, PolyIR.Evaluates [] [] (.int 0) value →
      ∃ sourceValue, Named.Evaluates [] [] (.int 0) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.integer_evaluation_reflected [] [] 0 value evaluated
  have consBodyReflected : ∀ (sourceHead sourceTail : Named.Value)
      (irHead irTail : PolyIR.Value), Named.lowerValue sourceHead = irHead →
      Named.lowerValue sourceTail = irTail → ∀ {value},
      PolyIR.Evaluates [] (irHead :: irTail :: []) (.var 0) value →
      ∃ sourceValue,
        Named.Evaluates [] [(13, sourceHead), (16, sourceTail)] (.var 13) sourceValue ∧
          Named.lowerValue sourceValue = value := by
    intro sourceHead sourceTail irHead irTail headLowered tailLowered value evaluated
    exact Named.variable_evaluation_reflected [] [(13, sourceHead), (16, sourceTail)] 13 value
      (by simpa [Named.lowerDefinitions, Named.lowerEnv, Named.identities,
        Named.position, headLowered, tailLowered]
        using evaluated)
  have irEval : PolyIR.Evaluates [] []
      (.matchList (.cons (.int 2) .nil) (.int 0) (.var 0)) (.int 2) :=
    .matchCons (.cons .int .nil) (.var (by rfl))
  exact Named.matchList_evaluation_reflected [] [] (.cons (.int 2) .nil) (.int 0) 13 16
    (.var 13) targetReflected emptyReflected consBodyReflected (.int 2)
    (by simpa [Named.lower_eq, Named.lowerMany_eq] using irEval)

example : ∃ value,
    Named.Evaluates [] [] (.matchOption (.some (.int 3)) (.int 0) 13 (.var 13)) value ∧
      Named.lowerValue value = PolyIR.Value.int 3 := by
  have intThree : ∀ {value}, PolyIR.Evaluates [] [] (.int 3) value →
      ∃ sourceValue, Named.Evaluates [] [] (.int 3) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.integer_evaluation_reflected [] [] 3 value evaluated
  have targetReflected : ∀ {value}, PolyIR.Evaluates [] [] (.some (.int 3)) value →
      ∃ sourceValue, Named.Evaluates [] [] (.some (.int 3)) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.some_evaluation_reflected [] [] (.int 3) intThree value evaluated
  have emptyReflected : ∀ {value}, PolyIR.Evaluates [] [] (.int 0) value →
      ∃ sourceValue, Named.Evaluates [] [] (.int 0) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.integer_evaluation_reflected [] [] 0 value evaluated
  have someBodyReflected : ∀ (sourceItem : Named.Value) (irItem : PolyIR.Value),
      Named.lowerValue sourceItem = irItem → ∀ {value},
      PolyIR.Evaluates [] (irItem :: []) (.var 0) value →
      ∃ sourceValue,
        Named.Evaluates [] [(13, sourceItem)] (.var 13) sourceValue ∧
          Named.lowerValue sourceValue = value := by
    intro sourceItem irItem itemLowered value evaluated
    exact Named.variable_evaluation_reflected [] [(13, sourceItem)] 13 value (by
      simpa [Named.lowerDefinitions, Named.lowerEnv, Named.identities,
        Named.position, itemLowered] using evaluated)
  have irEval : PolyIR.Evaluates [] []
      (.matchOption (.some (.int 3)) (.int 0) (.var 0)) (.int 3) :=
    .matchSome (.some .int) (.var (by rfl))
  exact Named.matchOption_evaluation_reflected [] [] (.some (.int 3)) (.int 0) 13 (.var 13)
    targetReflected emptyReflected someBodyReflected (.int 3)
    (by simpa [Named.lower_eq, Named.lowerMany_eq] using irEval)

example : ∃ value,
    Named.lookup 13 [(7, .bool true), (13, .int 42)] = some value ∧
      Named.lowerValue value = .int 42 := by
  apply Named.lookup_lowered_reflects [(7, .bool true), (13, .int 42)] 13 (.int 42)
  rfl

example : ∃ value,
    Named.lookup 13 [(13, .int 42), (13, .int 0)] = some value ∧
      Named.lowerValue value = .int 42 := by
  apply Named.lookup_lowered_reflects [(13, .int 42), (13, .int 0)] 13 (.int 42)
  rfl

example : ∃ value, Named.Evaluates [] [(13, .int 42)] (.var 13) value ∧
    Named.lowerValue value = .int 42 := by
  apply Named.variable_evaluation_reflected [] [(13, .int 42)] 13 (.int 42)
  exact PolyIR.Evaluates.var (by rfl)

example : Named.Evaluates [([], .int 42)] [] (.global 0) (.global 0) := by
  have irEval : PolyIR.Evaluates (Named.lowerDefinitions [([], .int 42)]) []
      (.global 0) (.global 0) := .global (by rfl)
  exact Named.global_evaluation_reflected [([], .int 42)] [] 0 irEval

example : ∃ value, Named.Evaluates [] [] (.bool true) value ∧
    Named.lowerValue value = PolyIR.Value.bool true := by
  exact Named.boolean_evaluation_reflected [] [] true (.bool true) PolyIR.Evaluates.bool

example : ∃ value, Named.Evaluates [] [] .nil value ∧
    Named.lowerValue value = PolyIR.Value.nil := by
  exact Named.nil_evaluation_reflected [] [] PolyIR.Value.nil PolyIR.Evaluates.nil

example : ∃ value, Named.Evaluates [] [] (.lam [13] (.var 13)) value ∧
    Named.lowerValue value = PolyIR.Value.closure 1 (.var 0) [] := by
  have irEval : PolyIR.Evaluates [] [] (.lam 1 (.var 0)) (.closure 1 (.var 0) []) :=
    PolyIR.Evaluates.lam
  exact Named.lambda_evaluation_reflected [] [] [13] (.var 13) (.closure 1 (.var 0) [])
    (by simpa [Named.lower, Named.lower_eq, Named.lowerEnv, Named.identities, Named.position]
      using irEval)

example : ∃ value, Named.Evaluates [] [] (.add (.int 3) (.int 5)) value ∧
    Named.lowerValue value = PolyIR.Value.int 8 := by
  have literalReflected : ∀ {value},
      PolyIR.Evaluates [] [] (.int 3) value →
      ∃ sourceValue, Named.Evaluates [] [] (.int 3) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.integer_evaluation_reflected [] [] 3 value evaluated
  have irEval : PolyIR.Evaluates [] [] (.add (.int 3) (.int 5)) (.int 8) :=
    .add .int .int
  exact Named.add_evaluation_reflected [] [] (.int 3) (.int 5)
    literalReflected (by
      intro value evaluated
      exact Named.integer_evaluation_reflected [] [] 5 value evaluated)
    (.int 8) irEval

private theorem reflectIntegerLiteral (n : Int) {value : PolyIR.Value}
    (evaluated : PolyIR.Evaluates [] [] (.int n) value) :
    ∃ sourceValue, Named.Evaluates [] [] (.int n) sourceValue ∧
      Named.lowerValue sourceValue = value :=
  Named.integer_evaluation_reflected [] [] n value evaluated

example : ∃ value, Named.Evaluates [] [] (.sub (.int 9) (.int 4)) value ∧
    Named.lowerValue value = .int 5 := by
  exact Named.sub_evaluation_reflected [] [] (.int 9) (.int 4)
    (reflectIntegerLiteral 9) (reflectIntegerLiteral 4) (.int 5) (.sub .int .int)

example : ∃ value, Named.Evaluates [] [] (.mul (.int 3) (.int 4)) value ∧
    Named.lowerValue value = .int 12 := by
  exact Named.mul_evaluation_reflected [] [] (.int 3) (.int 4)
    (reflectIntegerLiteral 3) (reflectIntegerLiteral 4) (.int 12) (.mul .int .int)

example : ∃ value, Named.Evaluates [] [] (.le (.int 2) (.int 3)) value ∧
    Named.lowerValue value = .bool true := by
  exact Named.le_evaluation_reflected [] [] (.int 2) (.int 3)
    (reflectIntegerLiteral 2) (reflectIntegerLiteral 3) (.bool true) (.le .int .int)

example : ∃ value, Named.Evaluates [] [] (.intEq (.int 5) (.int 5)) value ∧
    Named.lowerValue value = .bool true := by
  exact Named.intEq_evaluation_reflected [] [] (.int 5) (.int 5)
    (reflectIntegerLiteral 5) (reflectIntegerLiteral 5) (.bool true) (.intEq .int .int)

example : ∃ value, Named.Evaluates [] [] (.ite (.bool true) (.int 6) (.int 7)) value ∧
    Named.lowerValue value = .int 6 := by
  have boolReflected : ∀ {value},
      PolyIR.Evaluates [] [] (.bool true) value →
      ∃ sourceValue, Named.Evaluates [] [] (.bool true) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.boolean_evaluation_reflected [] [] true value evaluated
  exact Named.ite_evaluation_reflected [] [] (.bool true) (.int 6) (.int 7)
    boolReflected (reflectIntegerLiteral 6) (reflectIntegerLiteral 7)
    (.int 6) (.ifTrue .bool .int)

example : ∃ value, Named.Evaluates [] [] (.some (.int 9)) value ∧
    Named.lowerValue value = PolyIR.Value.some (.int 9) := by
  have innerReflected : ∀ {value},
      PolyIR.Evaluates [] [] (.int 9) value →
      ∃ sourceValue, Named.Evaluates [] [] (.int 9) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.integer_evaluation_reflected [] [] 9 value evaluated
  exact Named.some_evaluation_reflected [] [] (.int 9) innerReflected
    (.some (.int 9)) (.some .int)

example : ∃ value, Named.Evaluates [] [] (.cons (.int 4) .nil) value ∧
    Named.lowerValue value = PolyIR.Value.cons (.int 4) .nil := by
  have headReflected : ∀ {value},
      PolyIR.Evaluates [] [] (.int 4) value →
      ∃ sourceValue, Named.Evaluates [] [] (.int 4) sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.integer_evaluation_reflected [] [] 4 value evaluated
  have tailReflected : ∀ {value},
      PolyIR.Evaluates [] [] .nil value →
      ∃ sourceValue, Named.Evaluates [] [] .nil sourceValue ∧
        Named.lowerValue sourceValue = value := by
    intro value evaluated
    exact Named.nil_evaluation_reflected [] [] value evaluated
  exact Named.cons_evaluation_reflected [] [] (.int 4) .nil headReflected tailReflected
    (.cons (.int 4) .nil) (.cons .int .nil)

#print axioms Named.evaluation_preserved
#print axioms Named.checked_local_atom_lowering
#print axioms Named.decodeExpr_local_variable_lowering
#print axioms Named.decodeExprs_cons_success
#print axioms Named.decodeExprs_cons_inv
#print axioms Named.decodeExprsLoweringAgreement.cons_inv
#print axioms Named.decodeExprsLoweringAgreement.cons_inv_checked
#print axioms Named.decodeExprs_cons_lowering
#print axioms Named.decodeExprsLoweringAgreement.cons
#print axioms Named.decodeExprsLoweringAgreement.checkedCons
#print axioms Named.decodeExprsLoweringAgreement.ofChecked
#print axioms Named.globalIndex_eq_of_header_at
#print axioms Named.globalIndex_eq_of_checkGlobal
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal

def globalHeaderExample : ExpansionLowering.Header :=
  ⟨7, [], [], .integer, .atom ⟨"0", none, 0⟩ 0, 0, "f"⟩

example : Named.decodeExpr 1 [globalHeaderExample] (.atom ⟨"f", none, 7⟩ 7) =
    some (.global 0) := by
  exact Named.decodeExpr_atom_global_of_facts
    (fuel := 0) (headers := [globalHeaderExample]) (atom := ⟨"f", none, 7⟩)
    (selected := 7) (index := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by simp [Named.globalIndex, globalHeaderExample])

#print axioms Named.decodeExpr_atom_global_of_facts

example : Named.decodeExprLoweringAgreement 1 [globalHeaderExample] []
    (.atom ⟨"f", none, 7⟩ 7) (.global 0 []) := by
  exact Named.decodeExprLoweringAgreement.checkedGlobalNode_of_checkedDecodeAtFuel
    (fuel := 1) (headers := [globalHeaderExample]) (variables := []) (locals := [])
    (by
      change Named.DistinctIds [7]
      exact Named.DistinctIds.cons (by simp) Named.DistinctIds.nil)
    (by decide) (by rfl)

#print axioms Named.decodeExprLoweringAgreement.checkedGlobalAtom_of_checkedDecode
#print axioms Named.decodeExpr_atom_global_result_inv

def polymorphicGlobalHeaderExample : ExpansionLowering.Header :=
  ⟨7, ["a"], [], .var 0, .atom ⟨"0", none, 0⟩ 0, 0, "id"⟩

def checkedTypeApplicationExample : CBindingWalk.Node := .list [
  .atom ⟨"type-app", none, 0⟩ 0,
  .atom ⟨"id", none, 7⟩ 7,
  .atom ⟨"Integer", none, 0⟩ 0]

example : Named.decodeExprLoweringAgreement 3 [polymorphicGlobalHeaderExample] []
    checkedTypeApplicationExample (.global 0 [.integer]) := by
  have functionDecoded : Named.decodeExpr 2 [polymorphicGlobalHeaderExample]
      (.atom ⟨"id", none, 7⟩ 7) = some (.global 0) := by
    have identifier : Lexical.identifier "id" = true := by decide
    have noFloat : Lexical.floatLiteral "id".toList = false := by decide
    have noInteger : Lexical.integerLiteral "id".toList = false := by decide
    have noQuote : ("id" : String).startsWith "\"" = false := by decide
    have noCharacter : ("id" : String).startsWith "#\\" = false := by decide
    have notTrue : ("id" : String) ≠ "true" := by decide
    have notFalse : ("id" : String) ≠ "false" := by decide
    have notUnit : ("id" : String) ≠ "unit" := by decide
    simp [Named.decodeExpr, Named.globalIndex, polymorphicGlobalHeaderExample,
      identifier, noFloat, noInteger, noQuote, noCharacter,
      notTrue, notFalse, notUnit]
  have decodedRaw : Named.decodeExpr 3 [polymorphicGlobalHeaderExample]
      checkedTypeApplicationExample = some (.global 0) := by
    unfold checkedTypeApplicationExample
    rw [Named.decodeExpr_list_typeApp (by rfl)]
    exact functionDecoded
  have decoded : Named.decodeExprChecked 3 [polymorphicGlobalHeaderExample]
      checkedTypeApplicationExample = some (.global 0) := by
    unfold Named.decodeExprChecked
    rw [decodedRaw]
    rfl
  exact Named.decodeExprLoweringAgreement.checkedGlobalNode_of_checkedDecodeAtFuel
    (fuel := 3) (variables := []) (locals := [])
    (by
      change Named.DistinctIds [7]
      exact Named.DistinctIds.cons (by simp) Named.DistinctIds.nil)
    (by decide) decoded

#print axioms Named.decodeExpr_list_typeApp
#print axioms ExpansionLowering.checkExpr_list_typeApp_inv
#print axioms Named.decodeExprLoweringAgreement.checkedTypeApp
#print axioms Named.decodeExprLoweringAgreement.checkedTypeApp_of_checkedDecode
#print axioms Named.decodeExprLoweringAgreement.checkedGlobalNode_of_checkedDecode
#print axioms Named.decodeExprLoweringAgreement.checkedGlobalNode_of_checkedDecodeAtFuel
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_walkedParameterReference
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_acceptedWalk
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_programReferences
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_programSite
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionBodySite
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionBodyChildPathAtom
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_headFunctionAtomBody
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionAtomBody
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCasePathAtom
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLambdaAtom
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLambdaPathAtom
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetInitializerPathAtom
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetBodyPathAtom
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetLambdaInitializerPathAtom
#print axioms Named.decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetLambdaInnerLetBodyPathAtom
#print axioms Named.duplicate_global_identity_decoding_uses_first_slot
#print axioms Named.duplicate_global_identity_checker_accepts_later_slot
#print axioms Named.decodeExpr_application_lowering
#print axioms Named.letParts_lengths
#print axioms Named.decodeExprs_length
#print axioms Named.lookup_lowered
#print axioms Named.lookup_lowered_reflects
#print axioms Named.variable_evaluation_reflected
#print axioms Named.definitions_lookup_reflects
#print axioms Named.global_evaluation_reflected
#print axioms Named.boolean_evaluation_reflected
#print axioms Named.nil_evaluation_reflected
#print axioms Named.lambda_evaluation_reflected
#print axioms Named.add_evaluation_reflected
#print axioms Named.sub_evaluation_reflected
#print axioms Named.mul_evaluation_reflected
#print axioms Named.le_evaluation_reflected
#print axioms Named.intEq_evaluation_reflected
#print axioms Named.ite_evaluation_reflected
#print axioms Named.matchList_evaluation_reflected
#print axioms Named.matchOption_evaluation_reflected
#print axioms Named.appClosure_evaluation_reflected
#print axioms Named.appGlobal_evaluation_reflected
#print axioms Named.app_evaluation_reflected
#print axioms Named.some_evaluation_reflected
#print axioms Named.cons_evaluation_reflected
#print axioms Named.definitions_lookup
#print axioms CBindingWalk.walkMany_sites_lexical_of_rows
#print axioms CBindingWalk.walkMany_occurrence_sites_mem
#print axioms CBindingWalk.walkBindings_occurrence_of_value_mem
#print axioms CBindingWalk.walk_match_case_let_initializer_member_sites_mem
#print axioms CBindingWalk.walk_match_case_let_initializer_child_path_sites_mem

private def bindingOccurrenceName : CBindingWalk.Node :=
  .atom ⟨"x", none, 1⟩ 0

private def bindingOccurrenceAnnotation : CBindingWalk.Node :=
  .atom ⟨"Int", none, 0⟩ 0

private def bindingOccurrenceValue : CBindingWalk.Node :=
  .atom ⟨"true", none, 0⟩ 0

private def bindingOccurrenceBindings : List CBindingWalk.Node :=
  [.list [.list [bindingOccurrenceName, bindingOccurrenceAnnotation],
    bindingOccurrenceValue]]

private def bindingOccurrenceEntry : CNameResolution.Entry := ⟨"x", 1, 1⟩

example : ∃ subfuel localSites,
    CBindingWalk.WalkBindingsOccurrence 3 [] [] [] bindingOccurrenceBindings
      bindingOccurrenceValue subfuel ∧
    CBindingWalk.walk subfuel [] [] bindingOccurrenceValue = some localSites ∧
    ∀ site, site ∈ localSites → site ∈ [] := by
  apply CBindingWalk.walkBindings_occurrence_of_value_mem 3 [] [] []
    bindingOccurrenceBindings [] [bindingOccurrenceEntry] bindingOccurrenceValue
  · simp [CBindingWalk.bindingValueNodes, bindingOccurrenceBindings]
  · rfl
#print axioms CBindingWalk.walkMany_occurrence_of_mem
#print axioms CBindingWalk.walk_if_branch_occurrence_sites_mem
#print axioms CBindingWalk.walk_ordinary_child_occurrence_sites_mem
#print axioms CBindingWalk.walk_ordinary_child_occurrence_sites_mem_at_fuel
#print axioms CBindingWalk.walk_typeApp_function_occurrence_sites_mem_at_fuel
#print axioms CBindingWalk.walk_sequence_branch_occurrence_sites_mem_at_fuel
#print axioms CBindingWalk.walk_lambda_body_occurrence_sites_mem_at_fuel
#print axioms CBindingWalk.walk_let_body_occurrence_sites_mem_at_fuel
#print axioms CBindingWalk.walk_child_path_sites_mem
#print axioms CBindingWalk.walk_typeApp_function_sites_mem
#print axioms CBindingWalk.walk_lambda_body_sites_mem
#print axioms CBindingWalk.walk_let_body_sites_mem
#print axioms CBindingWalk.walk_match_scrutinee_sites_mem
#print axioms CBindingWalk.walk_match_case_sites_mem
#print axioms CBindingWalk.walkCases_occurrence_sites_mem
#print axioms CBindingWalk.walkCases_occurrence_of_body_mem
#print axioms CBindingWalk.walk_match_case_body_sites_mem
#print axioms CBindingWalk.walk_match_case_body_member_sites_mem
#print axioms CBindingWalk.walk_match_case_ordinary_child_sites_mem
#print axioms CBindingWalk.walk_match_case_child_path_sites_mem
#print axioms CBindingWalk.walk_match_case_lambda_body_member_sites_mem
#print axioms CBindingWalk.walk_match_case_let_body_member_sites_mem
#print axioms NLisp.Named.decodeExprLoweringAgreement.checkedUnitNode_of_checkedDecodeAtFuel
#print axioms NLisp.Named.decodeExprLoweringAgreement.checkedIntNode_of_checkedDecodeAtFuel
#print axioms NLisp.Named.decodeExprLoweringAgreement.checkedFloatNode_of_checkedDecodeAtFuel
#print axioms NLisp.Named.decodeExprLoweringAgreement.checkedStringNode_of_checkedDecodeAtFuel
#print axioms NLisp.Named.decodeExprLoweringAgreement.checkedCharacterNode_of_checkedDecodeAtFuel
#print axioms NLisp.Named.decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecodeAtFuel
#print axioms NLisp.Named.decodeExprLoweringAgreement.checkedGlobalAtom_of_checkedDecodeAtFuel
#print axioms NLisp.Named.decodeExprLoweringAgreement.checkedApplicationNode_of_checkedDecodeAtFuel
#print axioms NLisp.Named.decodeExprLoweringAgreement.checkedConsNode_of_checkedDecodeAtFuel
#print axioms NLisp.Named.decodeExprChecked_application_shape
#print axioms NLisp.Named.decodeExprChecked_cons_shape
#print axioms NLisp.Named.decodeExprChecked_ite_shape
#print axioms NLisp.Named.decodeExprChecked_some_shape
#print axioms NLisp.Named.decodeExprChecked_bool_shape
#print axioms NLisp.Named.decodeExprChecked_int_shape
