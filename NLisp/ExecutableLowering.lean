import NLisp.ExpansionLowering
import NLisp.NameLowering

namespace NLisp.Named
namespace ExecutableLowering

def position (identity : Nat) : List Nat → Nat
  | [] => 0
  | head :: tail => if head = identity then 0 else position identity tail + 1

mutual
  def lowerFuel : Nat → List Nat → Expr → Option PolyIR.Term
    | 0, _, _ => none
    | fuel + 1, locals, expression =>
      match expression with
      | .var identity => some (.var (position identity locals))
      | .global index => some (.global index)
      | .bool value => some (.bool value)
      | .int value => some (.int value)
      | .float value => some (.float value)
      | .string value => some (.string value)
      | .character value => some (.character value)
      | .unit => some .unit
      | .lam parameters body => do
          let body ← lowerFuel fuel (parameters ++ locals) body
          pure (.lam parameters.length body)
      | .app function arguments => do
          let function ← lowerFuel fuel locals function
          let arguments ← lowerManyFuel fuel locals arguments
          pure (.app function arguments)
      | .ite condition yes no => do
          let condition ← lowerFuel fuel locals condition
          let yes ← lowerFuel fuel locals yes
          let no ← lowerFuel fuel locals no
          pure (.ite condition yes no)
      | .add left right => do
          let left ← lowerFuel fuel locals left
          let right ← lowerFuel fuel locals right
          pure (.add left right)
      | .sub left right => do
          let left ← lowerFuel fuel locals left
          let right ← lowerFuel fuel locals right
          pure (.sub left right)
      | .mul left right => do
          let left ← lowerFuel fuel locals left
          let right ← lowerFuel fuel locals right
          pure (.mul left right)
      | .le left right => do
          let left ← lowerFuel fuel locals left
          let right ← lowerFuel fuel locals right
          pure (.le left right)
      | .intEq left right => do
          let left ← lowerFuel fuel locals left
          let right ← lowerFuel fuel locals right
          pure (.intEq left right)
      | .floatBin op left right => do
          let left ← lowerFuel fuel locals left
          let right ← lowerFuel fuel locals right
          pure (.floatBin op left right)
      | .letMany parameters values body => do
          let values ← lowerManyFuel fuel locals values
          let body ← lowerFuel fuel (parameters ++ locals) body
          pure (.letMany values body)
      | .begin first rest => do
          let first ← lowerFuel fuel locals first
          let rest ← lowerManyFuel fuel locals rest
          pure (.begin first rest)
      | .nil => some .nil
      | .cons head tail => do
          let head ← lowerFuel fuel locals head
          let tail ← lowerFuel fuel locals tail
          pure (.cons head tail)
      | .none => some .none
      | .some value => do
          let value ← lowerFuel fuel locals value
          pure (.some value)
      | .matchList target empty head tail full => do
          let target ← lowerFuel fuel locals target
          let empty ← lowerFuel fuel locals empty
          let full ← lowerFuel fuel (head :: tail :: locals) full
          pure (.matchList target empty full)
      | .matchOption target empty binder full => do
          let target ← lowerFuel fuel locals target
          let empty ← lowerFuel fuel locals empty
          let full ← lowerFuel fuel (binder :: locals) full
          pure (.matchOption target empty full)

  def lowerManyFuel : Nat → List Nat → List Expr → Option (List PolyIR.Term)
    | 0, _, _ => none
    | fuel + 1, locals, expressions =>
      match expressions with
      | [] => some []
      | expression :: rest => do
          let expression ← lowerFuel fuel locals expression
          let rest ← lowerManyFuel fuel locals rest
          pure (expression :: rest)
end

theorem position_eq (identity : Nat) (locals : List Nat) :
    position identity locals = NLisp.Named.position identity locals := by
  induction locals with
  | nil => rfl
  | cons head tail ih => simp [position, NLisp.Named.position, ih]

theorem lowerFuel_variable_spec (fuel : Nat) (locals : List Nat) (identity : Nat) :
    lowerFuel (fuel + 1) locals (.var identity) =
      some (NLisp.Named.lower locals (.var identity)) := by
  simp [lowerFuel, NLisp.Named.lower_eq, position_eq]

theorem lowerManyFuel_cons_success {fuel : Nat} {locals : List Nat}
    {expression : Expr} {rest : List Expr} {head : PolyIR.Term}
    {tail : List PolyIR.Term}
    (success : lowerManyFuel (fuel + 1) locals (expression :: rest) =
      some (head :: tail)) :
    lowerFuel fuel locals expression = some head ∧
      lowerManyFuel fuel locals rest = some tail := by
  cases headResult : lowerFuel fuel locals expression with
  | none => simp [lowerManyFuel, headResult] at success
  | some loweredHead =>
    cases tailResult : lowerManyFuel fuel locals rest with
    | none => simp [lowerManyFuel, headResult, tailResult] at success
    | some loweredTail =>
      simp [lowerManyFuel, headResult, tailResult] at success
      rcases success with ⟨headEq, tailEq⟩
      exact ⟨congrArg some headEq, congrArg some tailEq⟩

/-- Once every element's successful result agrees with the canonical lowering,
the same holds for a successful bounded list traversal. -/
theorem lowerManyFuel_success_spec (locals : List Nat)
    (each : ∀ (budget : Nat) (expression : Expr) (term : PolyIR.Term),
      lowerFuel (budget + 1) locals expression = some term →
        term = NLisp.Named.lower locals expression)
    (fuel : Nat) (expressions : List Expr) (terms : List PolyIR.Term)
    (success : lowerManyFuel fuel locals expressions = some terms) :
    terms = NLisp.Named.lowerMany locals expressions := by
  induction fuel generalizing expressions terms with
  | zero =>
      cases expressions with
      | nil => cases success
      | cons expression rest => simp [lowerManyFuel] at success
  | succ fuel ih =>
      cases expressions with
      | nil =>
          cases success
          simp [NLisp.Named.lowerMany_eq]
      | cons expression rest =>
          cases fuel with
          | zero => simp [lowerManyFuel] at success
          | succ budget =>
              cases terms with
              | nil => simp [lowerManyFuel] at success
              | cons head tail =>
                  obtain ⟨headSuccess, tailSuccess⟩ :=
                    lowerManyFuel_cons_success success
                  have headSpec := each budget expression head headSuccess
                  have tailSpec := ih rest tail tailSuccess
                  rw [NLisp.Named.lowerMany_eq]
                  simp [headSpec, tailSpec]

/-- A successful executable lowering agrees with the canonical named lowering
when the fuel exceeds the structural size of the expression. The mutual
recursor proves the expression and nested expression-list cases together, so
the proof does not normalize an entire generated source body in one `rfl`. -/
theorem lowerFuel_success_spec (expression : Expr) :
    ∀ (fuel : Nat) (locals : List Nat) (term : PolyIR.Term),
      sizeOf expression < fuel →
      lowerFuel fuel locals expression = some term →
        term = NLisp.Named.lower locals expression := by
  refine Expr.rec
    (motive_1 := fun expression => ∀ (fuel : Nat) (locals : List Nat) (term : PolyIR.Term),
      sizeOf expression < fuel →
      lowerFuel fuel locals expression = some term →
        term = NLisp.Named.lower locals expression)
    (motive_2 := fun expressions => ∀ (fuel : Nat) (locals : List Nat)
        (terms : List PolyIR.Term),
      sizeOf expressions < fuel →
      lowerManyFuel fuel locals expressions = some terms →
        terms = NLisp.Named.lowerMany locals expressions)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    expression
  case refine_1 =>
    intro identity fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp_all [lowerFuel, NLisp.Named.lower_eq, position_eq]
  case refine_2 =>
    intro index fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget => simp_all [lowerFuel, NLisp.Named.lower_eq]
  case refine_3 =>
    intro value fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget => simp_all [lowerFuel, NLisp.Named.lower_eq]
  case refine_4 =>
    intro value fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget => simp_all [lowerFuel, NLisp.Named.lower_eq]
  case refine_5 =>
    intro value fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget => simp_all [lowerFuel, NLisp.Named.lower_eq]
  case refine_6 =>
    intro value fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget => simp_all [lowerFuel, NLisp.Named.lower_eq]
  case refine_7 =>
    intro value fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget => simp_all [lowerFuel, NLisp.Named.lower_eq]
  case refine_8 =>
    intro fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget => simp_all [lowerFuel, NLisp.Named.lower_eq]
  case refine_9 =>
    intro parameters body bodyIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨bodyTerm, bodySuccess, termEq⟩
        have bodyBound : sizeOf body < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          bodyIH budget (parameters ++ locals) bodyTerm bodyBound bodySuccess]
  case refine_10 =>
    intro function arguments functionIH argumentsIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨functionTerm, functionSuccess, argumentTerms,
          argumentsSuccess, termEq⟩
        have functionBound : sizeOf function < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have argumentsBound : sizeOf arguments < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          functionIH budget locals functionTerm functionBound functionSuccess,
          argumentsIH budget locals argumentTerms argumentsBound argumentsSuccess]
  case refine_11 =>
    intro condition yes no conditionIH yesIH noIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨conditionTerm, conditionSuccess, yesTerm, yesSuccess,
          noTerm, noSuccess, termEq⟩
        have conditionBound : sizeOf condition < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have yesBound : sizeOf yes < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have noBound : sizeOf no < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          conditionIH budget locals conditionTerm conditionBound conditionSuccess,
          yesIH budget locals yesTerm yesBound yesSuccess,
          noIH budget locals noTerm noBound noSuccess]
  case refine_12 =>
    intro left right leftIH rightIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨leftTerm, leftSuccess, rightTerm, rightSuccess, termEq⟩
        have leftBound : sizeOf left < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have rightBound : sizeOf right < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          leftIH budget locals leftTerm leftBound leftSuccess,
          rightIH budget locals rightTerm rightBound rightSuccess]
  case refine_13 =>
    intro left right leftIH rightIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨leftTerm, leftSuccess, rightTerm, rightSuccess, termEq⟩
        have leftBound : sizeOf left < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have rightBound : sizeOf right < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          leftIH budget locals leftTerm leftBound leftSuccess,
          rightIH budget locals rightTerm rightBound rightSuccess]
  case refine_14 =>
    intro left right leftIH rightIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨leftTerm, leftSuccess, rightTerm, rightSuccess, termEq⟩
        have leftBound : sizeOf left < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have rightBound : sizeOf right < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          leftIH budget locals leftTerm leftBound leftSuccess,
          rightIH budget locals rightTerm rightBound rightSuccess]
  case refine_15 =>
    intro left right leftIH rightIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨leftTerm, leftSuccess, rightTerm, rightSuccess, termEq⟩
        have leftBound : sizeOf left < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have rightBound : sizeOf right < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          leftIH budget locals leftTerm leftBound leftSuccess,
          rightIH budget locals rightTerm rightBound rightSuccess]
  case refine_16 =>
    intro left right leftIH rightIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨leftTerm, leftSuccess, rightTerm, rightSuccess, termEq⟩
        have leftBound : sizeOf left < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have rightBound : sizeOf right < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          leftIH budget locals leftTerm leftBound leftSuccess,
          rightIH budget locals rightTerm rightBound rightSuccess]
  case refine_17 =>
    intro op left right leftIH rightIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨leftTerm, leftSuccess, rightTerm, rightSuccess, termEq⟩
        have leftBound : sizeOf left < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have rightBound : sizeOf right < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          leftIH budget locals leftTerm leftBound leftSuccess,
          rightIH budget locals rightTerm rightBound rightSuccess]
  case refine_18 =>
    intro parameters values body valuesIH bodyIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨valueTerms, valuesSuccess, bodyTerm, bodySuccess, termEq⟩
        have valuesBound : sizeOf values < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have bodyBound : sizeOf body < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          valuesIH budget locals valueTerms valuesBound valuesSuccess,
          bodyIH budget (parameters ++ locals) bodyTerm bodyBound bodySuccess]
  case refine_19 =>
    intro first rest firstIH restIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨firstTerm, firstSuccess, restTerms, restSuccess, termEq⟩
        have firstBound : sizeOf first < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have restBound : sizeOf rest < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          firstIH budget locals firstTerm firstBound firstSuccess,
          restIH budget locals restTerms restBound restSuccess]
  case refine_20 =>
    intro fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget => simp_all [lowerFuel, NLisp.Named.lower_eq]
  case refine_21 =>
    intro head tail headIH tailIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨headTerm, headSuccess, tailTerm, tailSuccess, termEq⟩
        have headBound : sizeOf head < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have tailBound : sizeOf tail < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          headIH budget locals headTerm headBound headSuccess,
          tailIH budget locals tailTerm tailBound tailSuccess]
  case refine_22 =>
    intro fuel locals term _ success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget => simp_all [lowerFuel, NLisp.Named.lower_eq]
  case refine_23 =>
    intro value valueIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨valueTerm, valueSuccess, termEq⟩
        have valueBound : sizeOf value < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          valueIH budget locals valueTerm valueBound valueSuccess]
  case refine_24 =>
    intro target empty head tail body targetIH emptyIH bodyIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨targetTerm, targetSuccess, emptyTerm, emptySuccess,
          bodyTerm, bodySuccess, termEq⟩
        have targetBound : sizeOf target < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have emptyBound : sizeOf empty < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have bodyBound : sizeOf body < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          targetIH budget locals targetTerm targetBound targetSuccess,
          emptyIH budget locals emptyTerm emptyBound emptySuccess,
          bodyIH budget (head :: tail :: locals) bodyTerm bodyBound bodySuccess]
  case refine_25 =>
    intro target empty binder body targetIH emptyIH bodyIH fuel locals term sizeBound success
    cases fuel with
    | zero => simp [lowerFuel] at success
    | succ budget =>
        simp [lowerFuel, Option.bind_eq_some] at success
        rcases success with ⟨targetTerm, targetSuccess, emptyTerm, emptySuccess,
          bodyTerm, bodySuccess, termEq⟩
        have targetBound : sizeOf target < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have emptyBound : sizeOf empty < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have bodyBound : sizeOf body < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termEq, NLisp.Named.lower_eq,
          targetIH budget locals targetTerm targetBound targetSuccess,
          emptyIH budget locals emptyTerm emptyBound emptySuccess,
          bodyIH budget (binder :: locals) bodyTerm bodyBound bodySuccess]
  case refine_26 =>
    intro fuel locals terms sizeBound success
    cases fuel with
    | zero => simp [lowerManyFuel] at success
    | succ budget => simp_all [lowerManyFuel, NLisp.Named.lowerMany_eq]
  case refine_27 =>
    intro head tail headIH tailIH fuel locals terms sizeBound success
    cases fuel with
    | zero => simp [lowerManyFuel] at success
    | succ budget =>
        simp [lowerManyFuel, Option.bind_eq_some] at success
        rcases success with ⟨headTerm, headSuccess, tailTerms, tailSuccess, termsEq⟩
        have headBound : sizeOf head < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        have tailBound : sizeOf tail < budget := by
          simp [NLisp.Named.Expr._sizeOf_1, List._sizeOf_1] at sizeBound
          omega
        rw [← termsEq, NLisp.Named.lowerMany_eq,
          headIH budget locals headTerm headBound headSuccess,
          tailIH budget locals tailTerms tailBound tailSuccess]

theorem checked_local_atom_lowering_fuel {fuel : Nat}
    {headers : List NLisp.ExpansionLowering.Header}
    {variables : List String} {locals : List Nat} {allowInference : Bool}
    {atom : NLisp.CMacroCopy.Atom} {selected index : Nat}
    (distinctLocals : DistinctIds locals)
    (checked : NLisp.ExpansionLowering.checkExpr (fuel + 1) headers variables locals
      allowInference (.atom atom selected) (.var index) = true) :
    lowerFuel (fuel + 1) locals (.var selected) =
      some (PolyIR.erase (.var index)) := by
  have selectedIndex : locals[index]? = some selected := by
    change decide (locals[index]? = some selected) = true at checked
    exact of_decide_eq_true checked
  have aligned := NLisp.Named.lower_var_eq_of_getElem? distinctLocals selectedIndex
  rw [NLisp.Named.lower_eq] at aligned
  simp only [lowerFuel]
  rw [position_eq]
  exact congrArg some aligned

example : lowerFuel 2 [7] (.var 7) = some (.var 0) := rfl
example : lowerFuel 3 [7] (.app (.var 7) [.var 7]) =
    some (.app (.var 0) [.var 0]) := rfl

end ExecutableLowering
end NLisp.Named
