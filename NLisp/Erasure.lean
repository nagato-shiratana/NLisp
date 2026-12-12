import NLisp.RuntimeSemantics
import NLisp.SurfaceSemantics

namespace NLisp.PolyIR

mutual
def eraseValue (value : Surface.Value) : Value :=
  match value with
  | .bool b => .bool b
  | .int n => .int n
  | .float x => .float x
  | .string value => .string value
  | .character value => .character value
  | .unit => .unit
  | .closure ps _ body env => .closure ps.length (erase body) (eraseValues env)
  | .global i _ => .global i
  | .nil => .nil
  | .cons head tail => .cons (eraseValue head) (eraseValue tail)
  | .none => .none
  | .some v => .some (eraseValue v)
termination_by sizeOf value
decreasing_by all_goals simp_wf; omega

def eraseValues (values : List Surface.Value) : List Value :=
  match values with
  | [] => []
  | v :: vs => eraseValue v :: eraseValues vs
termination_by sizeOf values
decreasing_by all_goals simp_wf; omega
end

def eraseDefinitions (program : Surface.Definitions) : List RuntimeDefinition :=
  program.map (fun d => ⟨d.1.parameters.length, erase d.2⟩)

private theorem range_loop_append (n : Nat) (acc : List Nat) :
    List.range.loop n acc = List.range.loop n [] ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp only [List.range.loop]
    calc
      List.range.loop n (n :: acc) = List.range.loop n [] ++ (n :: acc) := ih _
      _ = (List.range.loop n [] ++ [n]) ++ acc := by simp [List.append_assoc]
      _ = List.range.loop n [n] ++ acc :=
        congrArg (fun xs : List Nat => xs ++ acc) (ih [n]).symm

private theorem range_decomp (n : Nat) : List.range (n + 1) = List.range n ++ [n] := by
  change List.range.loop n [n] = List.range.loop n [] ++ [n]
  exact range_loop_append n [n]

private theorem range_length (n : Nat) : (List.range n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 = n + 1 by rfl, range_decomp n, List.length_append]
    simp [ih]

private theorem get?_append_left {α : Type} (xs ys : List α) (n : Nat)
    (h : n < xs.length) : (xs ++ ys).get? n = xs.get? n := by
  induction xs generalizing n with
  | nil =>
    have impossible : False := Nat.not_lt_zero n h
    exact impossible.elim
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.cons_append, List.get?]
      apply ih
      simp at h
      omega

private theorem range_get? (n len : Nat) (h : n < len) :
    (List.range len).get? n = some n := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [range_decomp len]
    by_cases hn : n < len
    · rw [get?_append_left]
      · exact ih hn
      · simpa [range_length] using hn
    · have equal : n = len := by omega
      subst n
      rw [List.get?_append_right]
      · simp [range_length]
      · simp [range_length]

/-- A single runtime-table lookup unfolds independently of the rest of the
program's erased definition list. -/
theorem Program.erase_lookup (program : Program) (index : Nat)
    (bound : index < program.signatures.length) :
    program.erase.get? index = some
      (RuntimeDefinition.mk (program.signatures[index]).parameters.length
        (NLisp.PolyIR.erase (program.definitions ⟨index, bound⟩).body.expression)) := by
  simp only [Program.erase, List.get?_map]
  rw [range_get? index program.signatures.length bound]
  simp [bound]

private theorem zip_length_of_eq {α β : Type} (xs : List α) (ys : List β)
    (h : xs.length = ys.length) : (xs.zip ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip]
      have tailLengths : xs.length = ys.length := by simpa using h
      simpa using ih ys tailLengths

private theorem zip_get? {α β : Type} (xs : List α) (ys : List β) (n : Nat)
    (hx : n < xs.length) (hy : n < ys.length) :
    (xs.zip ys).get? n = some (xs.get ⟨n, hx⟩, ys.get ⟨n, hy⟩) := by
  induction xs generalizing ys n with
  | nil =>
    have impossible : False := Nat.not_lt_zero n hx
    exact impossible.elim
  | cons x xs ih =>
    cases ys with
    | nil =>
      have impossible : False := Nat.not_lt_zero n hy
      exact impossible.elim
    | cons y ys =>
      cases n with
      | zero => simp [List.zip]
      | succ n =>
        simp only [List.zip, List.get?]
        have hx' : n < xs.length := Nat.lt_of_succ_lt_succ hx
        have hy' : n < ys.length := Nat.lt_of_succ_lt_succ hy
        simpa using ih ys n hx' hy'

/-- Extensional erasure of a polymorphic function table follows from the
source signature/body alignment and pointwise preservation of each body.
This avoids reducing the recursive elaborator and every body expression at
once when generating a concrete poly certificate. -/
theorem Program.erase_eq_eraseDefinitions_of_body_at
    (program : Program) (bodies : List Surface.Expr)
    (bodies_length : bodies.length = program.signatures.length)
    (body_at : ∀ index : Fin program.signatures.length,
      (program.definitions index).body.expression = bodies[index]) :
    program.erase = eraseDefinitions (program.signatures.zip bodies) := by
  apply List.ext_get
  · simp [Program.erase, eraseDefinitions, range_length, zip_length_of_eq, bodies_length]
  · intro index leftBound rightBound
    have signatureBound : index < program.signatures.length := by
      simpa [Program.erase, range_length] using leftBound
    have bodyBound : index < bodies.length := by omega
    let functionIndex : Fin program.signatures.length := ⟨index, signatureBound⟩
    have leftLookup : program.erase.get? index =
        some (program.erase.get ⟨index, leftBound⟩) := List.get?_eq_get leftBound
    have rightLookup : (eraseDefinitions (program.signatures.zip bodies)).get? index =
        some ((eraseDefinitions (program.signatures.zip bodies)).get ⟨index, rightBound⟩) :=
      List.get?_eq_get rightBound
    have programLookup : program.erase.get? index = some
        ⟨(program.signatures.get ⟨index, signatureBound⟩).parameters.length,
          NLisp.PolyIR.erase (bodies.get ⟨index, bodyBound⟩)⟩ := by
      simp only [Program.erase, List.get?_map]
      rw [range_get? index program.signatures.length signatureBound]
      have preserved := body_at functionIndex
      have expressionEqual : (program.definitions functionIndex).body.expression =
          bodies.get ⟨index, bodyBound⟩ := by
        simpa [functionIndex] using preserved
      simp [Option.map, signatureBound, functionIndex]
      constructor
      · rfl
      · exact congrArg NLisp.PolyIR.erase expressionEqual
    have sourceLookup : (eraseDefinitions (program.signatures.zip bodies)).get? index =
        some ⟨(program.signatures.get ⟨index, signatureBound⟩).parameters.length,
          NLisp.PolyIR.erase (bodies.get ⟨index, bodyBound⟩)⟩ := by
      simp only [eraseDefinitions, List.get?_map]
      rw [zip_get? program.signatures bodies index signatureBound bodyBound]
      rfl
    rw [leftLookup] at programLookup
    rw [rightLookup] at sourceLookup
    have leftEqual := Option.some.inj programLookup
    have rightEqual := Option.some.inj sourceLookup
    exact leftEqual.trans rightEqual.symm

@[simp] theorem eraseValues_length (values : List Surface.Value) :
    (eraseValues values).length = values.length := by
  induction values with
  | nil => simp [eraseValues]
  | cons _ _ ih => simp [eraseValues, ih]

@[simp] theorem eraseValues_append (a b : List Surface.Value) :
    eraseValues (a ++ b) = eraseValues a ++ eraseValues b := by
  induction a with
  | nil => simp [eraseValues]
  | cons _ _ ih => simp [eraseValues, ih]

theorem eraseValues_lookup {env : List Surface.Value} {index : Nat} {value : Surface.Value}
    (h : env[index]? = some value) :
    (eraseValues env)[index]? = some (eraseValue value) := by
  induction env generalizing index with
  | nil => simp [getElem?_def, Nat.not_lt_zero] at h
  | cons head tail ih =>
    cases index with
    | zero =>
      have hh : some head = some value := by simpa [getElem?_def] using h
      cases Option.some.inj hh
      simp [eraseValues, getElem?_def]
    | succ i =>
      have hh := ih (index := i) (by simpa [getElem?_def, Nat.succ_lt_succ_iff] using h)
      simpa [eraseValues, getElem?_def, Nat.succ_lt_succ_iff] using hh

theorem eraseDefinitions_lookup {program : Surface.Definitions} {index : Nat}
    {definition : Surface.Signature × Surface.Expr} (h : program[index]? = some definition) :
    (eraseDefinitions program)[index]? = some (RuntimeDefinition.mk definition.1.parameters.length (erase definition.2)) := by
  induction program generalizing index with
  | nil => simp [getElem?_def, Nat.not_lt_zero] at h
  | cons head tail ih =>
    cases index with
    | zero =>
      have hh : some head = some definition := by simpa [getElem?_def] using h
      cases Option.some.inj hh
      simp [eraseDefinitions, getElem?_def]
    | succ i =>
      have hh := ih (index := i) (by simpa [getElem?_def, Nat.succ_lt_succ_iff] using h)
      simpa [eraseDefinitions, getElem?_def, Nat.succ_lt_succ_iff] using hh

theorem erased_arity {values : List Surface.Value} {count : Nat}
    (h : values.length = count) : (eraseValues values).length = count := by
  simpa using h

/- Forward simulation for every finite source evaluation derivation,
including arbitrary finite self/mutual recursion. No source typing or
termination assumption is smuggled into the conclusion. -/
theorem evaluation_preserved {program : Surface.Definitions}
    {env : List Surface.Value} {expression : Surface.Expr} {value : Surface.Value}
    (h : Surface.Evaluates program env expression value) :
    Evaluates (eraseDefinitions program) (eraseValues env) (erase expression) (eraseValue value) := by
  apply Surface.Evaluates.rec
    (motive_1 := fun env expression value _ =>
      Evaluates (eraseDefinitions program) (eraseValues env) (erase expression) (eraseValue value))
    (motive_2 := fun env expressions values _ =>
      ArgumentsEvaluate (eraseDefinitions program) (eraseValues env) (eraseList expressions) (eraseValues values))
    (motive_3 := fun env expressions previous value _ =>
      SequenceEvaluates (eraseDefinitions program) (eraseValues env) (eraseList expressions)
        (eraseValue previous) (eraseValue value))
    (t := h)
  all_goals intros
  all_goals simp only [erase, eraseList, eraseValue, eraseValues, eraseValues_append,
    eraseValues_length] at *
  case appGlobal =>
    rename_i env f index types args values signature body value _hf _ha lookup arity _hb iha ihb ihf
    exact Evaluates.appGlobal ihf iha
      (eraseDefinitions_lookup lookup) (by simpa using arity) ihb
  all_goals solve_by_elim (config := { maxDepth := 8 }) [Evaluates.var, Evaluates.global,
    Evaluates.bool, Evaluates.int, Evaluates.float, Evaluates.unit, Evaluates.lam,
    Evaluates.string, Evaluates.character,
    Evaluates.appClosure, Evaluates.appGlobal, Evaluates.ifTrue, Evaluates.ifFalse,
    Evaluates.add, Evaluates.sub, Evaluates.mul, Evaluates.le, Evaluates.intEq,
    Evaluates.letMany, Evaluates.begin, Evaluates.nil, Evaluates.cons,
    Evaluates.none, Evaluates.some, Evaluates.matchNil, Evaluates.matchCons,
    Evaluates.matchNone, Evaluates.matchSome, Evaluates.floatBin,
    ArgumentsEvaluate.nil, ArgumentsEvaluate.cons,
    SequenceEvaluates.nil, SequenceEvaluates.cons, eraseValues_lookup, eraseDefinitions_lookup, erased_arity]

theorem closed_integer_result {program : Surface.Definitions} {expression : Surface.Expr} {n : Int}
    (h : Surface.Evaluates program [] expression (.int n)) :
    Evaluates (eraseDefinitions program) [] (erase expression) (.int n) := by
  simpa [eraseValues, eraseValue] using evaluation_preserved h

end NLisp.PolyIR
