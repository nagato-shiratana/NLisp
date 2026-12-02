import NLisp.MacroContractPreservation

namespace NLisp.CMacroCopy

/-- The exact output of copying an atom when no hole can substitute for it. -/
def copiedLiteralAtom (origin : Nat) (renames : Renames) (atom : Atom) : Tree :=
  match lookup atom.name renames with
  | some renamed => .atom ⟨renamed.name, atom.origin, renamed.token⟩
  | none => .atom { atom with origin := some origin }

/-- Exact atom-copy result, including hole substitution after rename lookup. -/
def copiedAtomWithHoles (origin : Nat) (holes : Holes) (renames : Renames)
    (atom : Atom) : Tree :=
  match lookup atom.name renames with
  | some renamed => .atom ⟨renamed.name, atom.origin, renamed.token⟩
  | none => match lookup atom.name holes with
    | some captured => captured
    | none => .atom { atom with origin := some origin }

/-- Atom copying needs one successor-fuel layer and preserves the fresh
    counter, while honoring the current rename environment. -/
theorem copyWithMacros_literalAtom_succeeds
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (atom : Atom) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh (.atom atom) =
      some (copiedAtomWithHoles origin holes renames atom, fresh) := by
  cases renamed : lookup atom.name renames with
  | some value => simp [copyWithMacros, operations, copiedAtomWithHoles, renamed]
  | none =>
      cases captured : lookup atom.name holes with
      | some value => simp [copyWithMacros, operations, copiedAtomWithHoles, renamed, captured]
      | none => simp [copyWithMacros, operations, copiedAtomWithHoles, renamed, captured]

/-- Assemble a successor-fuel list copy from its head and tail runs. -/
theorem copyManyWithMacros_cons_succ_of_parts
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (head : Tree) (tail : List Tree)
    (copiedHead : Tree) (copiedTail : List Tree) (middle final : Nat)
    (headCopy : (operations macros fuel).copy origin holes renames fresh head =
      some (copiedHead, middle))
    (tailCopy : copyManyWithMacros macros fuel origin holes renames middle tail =
      some (copiedTail, final)) :
    copyManyWithMacros macros (fuel + 1) origin holes renames fresh (head :: tail) =
      some (copiedHead :: copiedTail, final) := by
  exact copyManyWithMacros_cons_build_succ macros fuel origin holes renames fresh
    head tail copiedHead copiedTail middle final headCopy tailCopy

/-- Flat lists of literal atoms always copy once the structural fuel pays for
    each sibling and the empty-list case. This is a size-based sufficiency
    bound, independent of the template depth limit used by the C runtime. -/
theorem copyManyWithMacros_literalAtoms_succeeds
    (macros : List String) (origin fresh : Nat) (atoms : List Atom) :
    copyManyWithMacros macros (atoms.length + 1) origin [] [] fresh
      (atoms.map Tree.atom) =
        some (atoms.map (fun atom => Tree.atom { atom with origin := some origin }), fresh) := by
  induction atoms generalizing fresh with
  | nil => simp [copyManyWithMacros, operations]
  | cons atom tail ih =>
      change copyManyWithMacros macros (tail.length + 2) origin [] [] fresh
        (.atom atom :: List.map Tree.atom tail) =
        some (Tree.atom { atom with origin := some origin } ::
          List.map (fun atom => Tree.atom { atom with origin := some origin }) tail, fresh)
      apply copyManyWithMacros_cons_succ_of_parts macros (tail.length + 1) origin
        [] [] fresh (.atom atom) (List.map Tree.atom tail)
        (.atom { atom with origin := some origin })
        (List.map (fun atom => Tree.atom { atom with origin := some origin }) tail)
        fresh fresh ?_ (ih fresh)
      simpa [copyWithMacros] using
        (NLisp.MacroContractPreservation.copyWithMacros_literal_fuel
          macros tail.length origin [] fresh atom (by simp [lookup]))

/-- Flat literal-atom lists copy with exact rename behavior and unchanged
    fresh counter once fuel pays for each sibling and the empty-list case. -/
theorem copyManyWithMacros_literalAtoms_avoidingHoles_succeeds
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (atoms : List Atom) :
    (∀ atom ∈ atoms, lookup atom.name holes = none) →
    copyManyWithMacros macros (atoms.length + 1) origin holes renames fresh
      (atoms.map Tree.atom) =
        some (atoms.map (copiedLiteralAtom origin renames), fresh) := by
  induction atoms generalizing fresh with
  | nil =>
      intro _
      simp [copyManyWithMacros, operations]
  | cons atom tail ih =>
      intro holeFree
      have atomNotHole : lookup atom.name holes = none := holeFree atom (by simp)
      have tailHoleFree : ∀ item ∈ tail, lookup item.name holes = none := by
        intro item member
        exact holeFree item (by simp [member])
      change copyManyWithMacros macros (tail.length + 1 + 1) origin holes renames fresh
        (.atom atom :: List.map Tree.atom tail) =
        some (copiedLiteralAtom origin renames atom ::
          List.map (copiedLiteralAtom origin renames) tail, fresh)
      apply copyManyWithMacros_cons_succ_of_parts macros (tail.length + 1) origin
        holes renames fresh (.atom atom) (List.map Tree.atom tail)
        (copiedLiteralAtom origin renames atom)
        (List.map (copiedLiteralAtom origin renames) tail) fresh fresh ?_
        (ih fresh tailHoleFree)
      simpa [copyWithMacros] using
        (show copyWithMacros macros (tail.length + 1) origin holes renames fresh
            (.atom atom) = some (copiedLiteralAtom origin renames atom, fresh) by
          simpa [copiedAtomWithHoles, atomNotHole] using
            (copyWithMacros_literalAtom_succeeds macros tail.length origin fresh holes
              renames atom))

/-- The empty-hole specialization of the hole-avoiding rename theorem. -/
theorem copyManyWithMacros_literalAtoms_renames_succeeds
    (macros : List String) (origin fresh : Nat) (renames : Renames)
    (atoms : List Atom) :
    copyManyWithMacros macros (atoms.length + 1) origin [] renames fresh
      (atoms.map Tree.atom) =
        some (atoms.map (copiedLiteralAtom origin renames), fresh) := by
  apply copyManyWithMacros_literalAtoms_avoidingHoles_succeeds
  intro atom _
  simp [lookup]

/-- Every flat atom list copies at its structural fuel bound, including
    arbitrary hole substitutions and renames; the fresh counter is unchanged. -/
theorem copyManyWithMacros_literalAtoms_withHoles_succeeds
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (atoms : List Atom) :
    copyManyWithMacros macros (atoms.length + 1) origin holes renames fresh
      (atoms.map Tree.atom) =
        some (atoms.map (copiedAtomWithHoles origin holes renames), fresh) := by
  induction atoms generalizing fresh with
  | nil => simp [copyManyWithMacros, operations]
  | cons atom tail ih =>
      change copyManyWithMacros macros (tail.length + 1 + 1) origin holes renames fresh
        (.atom atom :: List.map Tree.atom tail) =
        some (copiedAtomWithHoles origin holes renames atom ::
          List.map (copiedAtomWithHoles origin holes renames) tail, fresh)
      apply copyManyWithMacros_cons_succ_of_parts macros (tail.length + 1) origin
        holes renames fresh (.atom atom) (List.map Tree.atom tail)
        (copiedAtomWithHoles origin holes renames atom)
        (List.map (copiedAtomWithHoles origin holes renames) tail) fresh fresh ?_
        (ih fresh)
      simpa [copyWithMacros] using
        (copyWithMacros_literalAtom_succeeds macros tail.length origin fresh holes
          renames atom)

/-- Flat atom-list copying also succeeds at every fuel greater than the
    structural minimum. This permits recursive callers to pass a shared
    symbolic fuel budget to children of different sizes. -/
theorem copyManyWithMacros_literalAtoms_withHoles_atFuel
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (atoms : List Atom)
    (enoughFuel : atoms.length + 1 ≤ fuel) :
    copyManyWithMacros macros fuel origin holes renames fresh (atoms.map Tree.atom) =
      some (atoms.map (copiedAtomWithHoles origin holes renames), fresh) := by
  induction atoms generalizing fuel fresh with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [copyManyWithMacros, operations]
  | cons atom tail ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have tailEnough : tail.length + 1 ≤ fuel := by
            simp only [List.length_cons] at enoughFuel
            omega
          cases fuel with
          | zero => omega
          | succ fuel =>
              have tailRun := ih (fuel + 1) fresh tailEnough
              apply copyManyWithMacros_cons_succ_of_parts macros (fuel + 1) origin
                holes renames fresh (.atom atom) (List.map Tree.atom tail)
                (copiedAtomWithHoles origin holes renames atom)
                (List.map (copiedAtomWithHoles origin holes renames) tail)
                fresh fresh ?_ tailRun
              simpa [copyWithMacros] using
                (copyWithMacros_literalAtom_succeeds macros fuel origin fresh holes
                  renames atom)

/-- Whether an atom-list head avoids the lambda, let, and match dispatch
    branches. The empty list has no special head. -/
def ordinaryAtomListHead (macros : List String) : List Atom → Prop
  | [] => True
  | atom :: _ => macros.contains atom.name = false ∧ atom.name ≠ "lambda" ∧
      atom.name ≠ "let" ∧ atom.name ≠ "match"

/-- An arbitrary-length flat atom list follows the ordinary list dispatch
    when its head is not a special form, and copies with one extra outer fuel
    layer. -/
theorem copyWithMacros_ordinaryAtomList_atFuel
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes) (renames : Renames)
    (atoms : List Atom) (ordinaryHead : ordinaryAtomListHead macros atoms)
    (enoughFuel : atoms.length + 2 ≤ fuel) :
    copyWithMacros macros fuel origin holes renames fresh
      (.list (atoms.map Tree.atom)) =
        some (.list (atoms.map (copiedAtomWithHoles origin holes renames)), fresh) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
  have children := copyManyWithMacros_literalAtoms_withHoles_atFuel
    macros fuel origin fresh holes renames atoms (by omega)
  have headSafe : counterNeutralListHead macros (atoms.map Tree.atom) = true := by
    cases atoms with
    | nil => simp [counterNeutralListHead]
    | cons atom tail =>
        simp [counterNeutralListHead, ordinaryAtomListHead,
          ordinaryHead.1, ordinaryHead.2.1, ordinaryHead.2.2, ordinaryHead.2.2.1]
  have childCopy : (operations macros fuel).copyMany
      origin holes renames fresh (atoms.map Tree.atom) =
      some (atoms.map (copiedAtomWithHoles origin holes renames), fresh) := by
    simpa only [copyManyWithMacros] using children
  change (operations macros (fuel + 1)).copy origin holes renames fresh
    (.list (atoms.map Tree.atom)) =
    some (.list (atoms.map (copiedAtomWithHoles origin holes renames)), fresh)
  rw [copyNeutralList_uses_copyMany macros fuel origin holes renames
    fresh (atoms.map Tree.atom) headSafe]
  simp [childCopy]

/-- Exact minimum-fuel specialization of the ordinary atom-list result. -/
theorem copyWithMacros_ordinaryAtomList_succeeds
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (atoms : List Atom) (ordinaryHead : ordinaryAtomListHead macros atoms) :
    copyWithMacros macros (atoms.length + 2) origin holes renames fresh
      (.list (atoms.map Tree.atom)) =
        some (.list (atoms.map (copiedAtomWithHoles origin holes renames)), fresh) := by
  exact copyWithMacros_ordinaryAtomList_atFuel macros (atoms.length + 2) origin fresh
    holes renames atoms ordinaryHead (by omega)

/-- A registered macro call with atom arguments copies its argument list and
    preserves the head as a literal macro name, at any sufficient fuel. -/
theorem copyWithMacros_macroCall_atomArguments_atFuel
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (arguments : List Atom)
    (knownMacro : macros.contains head.name = true)
    (headNotHole : lookup head.name holes = none)
    (enoughFuel : arguments.length + 2 ≤ fuel) :
    copyWithMacros macros fuel origin holes renames fresh
      (.list (.atom head :: arguments.map Tree.atom)) =
        some (.list (.atom { head with origin := some origin } ::
          arguments.map (copiedAtomWithHoles origin holes renames)), fresh) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      have argumentRun := copyManyWithMacros_literalAtoms_withHoles_atFuel
        macros fuel origin fresh holes renames arguments (by omega)
      exact copyWithMacros_preserves_root_macro_call macros fuel origin holes renames
        fresh fresh head (arguments.map Tree.atom)
        (arguments.map (copiedAtomWithHoles origin holes renames)) knownMacro
        (by simp [headNotHole]) argumentRun

/-- The lambda dispatcher succeeds for an empty parameter list and atomic
    body. It preserves the rename environment and counter while copying the
    body at the shared successor fuel. -/
theorem copyWithMacros_emptyLambda_atomBody_atFuel
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (lambdaHead : Atom) (resultType : Tree) (body : Atom)
    (lambdaForm : lambdaHead.name = "lambda")
    (notMacro : macros.contains lambdaHead.name = false)
    (notHole : lookup lambdaHead.name holes = none)
    (positiveFuel : 1 ≤ fuel) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom lambdaHead, .list [], resultType, .atom body]) =
        some (.list [.atom lambdaHead, .list [], resultType,
          copiedAtomWithHoles origin holes renames body], fresh) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      have macroFalse : macros.contains "lambda" = false := by
        simpa [lambdaForm] using notMacro
      have holeNone : lookup "lambda" holes = none := by
        simpa [lambdaForm] using notHole
      have parametersCopied : (operations macros (fuel + 1)).copyParameters
          holes renames fresh [] = some ([], renames, fresh) := by
        simp [operations]
      have bodyCopied : (operations macros (fuel + 1)).copy origin holes renames fresh
          (.atom body) = some (copiedAtomWithHoles origin holes renames body, fresh) := by
        simpa [copyWithMacros] using copyWithMacros_literalAtom_succeeds
          macros fuel origin fresh holes renames body
      unfold copyWithMacros
      rw [operations]
      simp [lambdaForm, named, macroFalse, holeNone, parameterNames,
        Lexical.distinctNames, parametersCopied, bodyCopied]

/-- One valid parameter consumes exactly one fresh counter and extends the
    rename environment with the generated binder atom. -/
theorem copyParametersWithMacros_single_succeeds
    (macros : List String) (fuel fresh : Nat) (holes : Holes)
    (renames : Renames) (parameter : Atom) (parameterType : Tree)
    (validName : Lexical.identifier parameter.name = true)
    (notHole : lookup parameter.name holes = none) :
    (operations macros (fuel + 2)).copyParameters holes renames fresh
      [.list [.atom parameter, parameterType]] =
        some ([.list [.atom ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin,
          3 * (fresh + 1) + 2⟩, parameterType]],
          (parameter.name, ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin,
            3 * (fresh + 1) + 2⟩) :: renames, fresh + 1) := by
  simp [operations, binder, validName, notHole]

def parameterInputTree (parameter : Atom × Tree) : Tree :=
  .list [.atom parameter.1, parameter.2]

def freshParameterAtom (fresh : Nat) (parameter : Atom) : Atom :=
  ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin, 3 * (fresh + 1) + 2⟩

def copyParameterInputs (fresh : Nat) : List (Atom × Tree) → List Tree
  | [] => []
  | (parameter, parameterType) :: tail =>
      .list [.atom (freshParameterAtom fresh parameter), parameterType] ::
        copyParameterInputs (fresh + 1) tail

def advanceParameterRenames (fresh : Nat) (renames : Renames) :
    List (Atom × Tree) → Renames
  | [] => renames
  | (parameter, _) :: tail =>
      advanceParameterRenames (fresh + 1)
        ((parameter.name, freshParameterAtom fresh parameter) :: renames) tail

def patternCopyOutputs (fresh : Nat) : List Atom → List Tree
  | [] => []
  | parameter :: tail =>
      .atom (freshParameterAtom fresh parameter) ::
        patternCopyOutputs (fresh + 1) tail

def advancePatternRenames (fresh : Nat) (renames : Renames) : List Atom → Renames
  | [] => renames
  | parameter :: tail =>
      advancePatternRenames (fresh + 1)
        ((parameter.name, freshParameterAtom fresh parameter) :: renames) tail

/-- A list of valid, hole-free pattern binders freshens in order at a symbolic
    successor-fuel bound, preserving the exact output, rename environment, and
    final counter. -/
theorem copyPattern_valid_atFuel
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (parameters : List Atom)
    (validNames : ∀ parameter ∈ parameters, Lexical.identifier parameter.name = true)
    (notHoles : ∀ parameter ∈ parameters, lookup parameter.name holes = none)
    (enoughFuel : parameters.length + 1 ≤ fuel) :
    (operations macros fuel).copyPattern holes renames fresh
      (parameters.map Tree.atom) =
        some (patternCopyOutputs fresh parameters,
          advancePatternRenames fresh renames parameters, fresh + parameters.length) := by
  induction parameters generalizing fuel renames fresh with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [operations, patternCopyOutputs, advancePatternRenames]
  | cons parameter tail ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have tailEnough : tail.length + 1 ≤ fuel := by
            simp only [List.length_cons] at enoughFuel
            omega
          cases fuel with
          | zero => omega
          | succ fuel =>
              have validHead := validNames parameter (by simp)
              have noHoleHead := notHoles parameter (by simp)
              have binderRun : binder holes renames fresh (.atom parameter) =
                  some (.atom (freshParameterAtom fresh parameter),
                    (parameter.name, freshParameterAtom fresh parameter) :: renames,
                    fresh + 1) := by
                simp [binder, freshParameterAtom, validHead, noHoleHead]
              have tailValid : ∀ item ∈ tail, Lexical.identifier item.name = true := by
                intro item member
                exact validNames item (by simp [member])
              have tailNoHole : ∀ item ∈ tail,
                  lookup item.name holes = none := by
                intro item member
                exact notHoles item (by simp [member])
              have tailRun := ih (fuel + 1)
                ((parameter.name, freshParameterAtom fresh parameter) :: renames)
                (fresh + 1) tailValid tailNoHole tailEnough
              change (do
                let (headCopy, names, next) ← binder holes renames fresh (.atom parameter)
                let (tailCopies, finalNames, finalFresh) ←
                  (operations macros (fuel + 1)).copyPattern holes names next
                    (tail.map Tree.atom)
                pure (headCopy :: tailCopies, finalNames, finalFresh)) =
                some (patternCopyOutputs fresh (parameter :: tail),
                  advancePatternRenames fresh renames (parameter :: tail),
                  fresh + (parameter :: tail).length)
              simp [binderRun]
              rw [tailRun]
              simp [patternCopyOutputs, advancePatternRenames, freshParameterAtom,
                List.length_cons, Nat.add_assoc]
              omega

theorem patternNames_atoms (parameters : List Atom) :
    patternNames (parameters.map Tree.atom) = some (parameters.map Atom.name) := by
  induction parameters with
  | nil => rfl
  | cons parameter tail ih => simp [patternNames, ih]

/-- A valid, hole-free parameter list always freshens at its structural fuel
    bound. Outputs, rename extension order, and final counter are explicit. -/
theorem copyParametersWithMacros_valid_atFuel
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (parameters : List (Atom × Tree))
    (validNames : ∀ parameter ∈ parameters, Lexical.identifier parameter.1.name = true)
    (notHoles : ∀ parameter ∈ parameters, lookup parameter.1.name holes = none)
    (enoughFuel : parameters.length + 1 ≤ fuel) :
    (operations macros fuel).copyParameters holes renames fresh
      (parameters.map parameterInputTree) =
        some (copyParameterInputs fresh parameters,
          advanceParameterRenames fresh renames parameters, fresh + parameters.length) := by
  induction parameters generalizing fuel renames fresh with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [operations, copyParameterInputs, advanceParameterRenames]
  | cons parameter tail ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have tailEnough : tail.length + 1 ≤ fuel := by
            simp only [List.length_cons] at enoughFuel
            omega
          cases fuel with
          | zero => omega
          | succ fuel =>
              have validHead := validNames parameter (by simp)
              have noHoleHead := notHoles parameter (by simp)
              have binderRun : binder holes renames fresh (.atom parameter.1) =
                  some (.atom (freshParameterAtom fresh parameter.1),
                    (parameter.1.name, freshParameterAtom fresh parameter.1) :: renames,
                    fresh + 1) := by
                simp [binder, freshParameterAtom, validHead, noHoleHead]
              have tailValid : ∀ item ∈ tail,
                  Lexical.identifier item.1.name = true := by
                intro item member
                exact validNames item (by simp [member])
              have tailNoHole : ∀ item ∈ tail,
                  lookup item.1.name holes = none := by
                intro item member
                exact notHoles item (by simp [member])
              have tailRun := ih (fuel + 1)
                ((parameter.1.name, freshParameterAtom fresh parameter.1) :: renames)
                (fresh + 1) tailValid tailNoHole tailEnough
              change (do
                let (nameCopy, names, next) ←
                  binder holes renames fresh (.atom parameter.1)
                let (tailCopies, finalNames, finalFresh) ←
                  (operations macros (fuel + 1)).copyParameters holes names next
                    (tail.map parameterInputTree)
                pure (.list [nameCopy, parameter.2] :: tailCopies, finalNames, finalFresh)) =
                some (copyParameterInputs fresh (parameter :: tail),
                  advanceParameterRenames fresh renames (parameter :: tail),
                  fresh + (parameter :: tail).length)
              simp [binderRun]
              rw [tailRun]
              simp [copyParameterInputs, advanceParameterRenames, freshParameterAtom,
                List.length_cons, Nat.add_assoc]
              omega

/-- A one-parameter lambda with atomic body exercises both binder freshening
    and body copying under the resulting rename environment. -/
theorem copyWithMacros_singleParameterLambda_atomBody_atFuel
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (lambdaHead parameter body : Atom)
    (parameterType resultType : Tree)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : lookup lambdaHead.name holes = none)
    (parameterValid : Lexical.identifier parameter.name = true)
    (parameterNotHole : lookup parameter.name holes = none) :
    copyWithMacros macros (fuel + 3) origin holes renames fresh
      (.list [.atom lambdaHead, .list [.list [.atom parameter, parameterType]],
        resultType, .atom body]) =
      some (.list [.atom lambdaHead,
        .list [.list [.atom ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin,
          3 * (fresh + 1) + 2⟩, parameterType]], resultType,
        copiedAtomWithHoles origin holes
          ((parameter.name, ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin,
            3 * (fresh + 1) + 2⟩) :: renames) body], fresh + 1) := by
  have macroFalse : macros.contains "lambda" = false := by
    simpa [lambdaForm] using lambdaNotMacro
  have holeNone : lookup "lambda" holes = none := by
    simpa [lambdaForm] using lambdaNotHole
  have parametersCopied :
      (operations macros (fuel + 2)).copyParameters holes renames fresh
        [.list [.atom parameter, parameterType]] =
          some ([.list [.atom ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin,
            3 * (fresh + 1) + 2⟩, parameterType]],
            (parameter.name, ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin,
              3 * (fresh + 1) + 2⟩) :: renames, fresh + 1) := by
    exact copyParametersWithMacros_single_succeeds macros fuel fresh holes renames
      parameter parameterType parameterValid parameterNotHole
  have bodyCopied :
      (operations macros (fuel + 2)).copy origin holes
        ((parameter.name, ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin,
          3 * (fresh + 1) + 2⟩) :: renames) (fresh + 1) (.atom body) =
          some (copiedAtomWithHoles origin holes
            ((parameter.name, ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin,
              3 * (fresh + 1) + 2⟩) :: renames) body, fresh + 1) := by
    simpa [copyWithMacros] using
      (copyWithMacros_literalAtom_succeeds macros (fuel + 1) origin (fresh + 1)
        holes ((parameter.name, ⟨"#%nlisp" ++ toString (fresh + 1), parameter.origin,
          3 * (fresh + 1) + 2⟩) :: renames) body)
  unfold copyWithMacros
  rw [operations]
  simp [lambdaForm, named, macroFalse, holeNone, parameterNames,
    Lexical.distinctNames, parametersCopied, bodyCopied]

/-- A shallow source tree is either an atom or a list containing only atoms.
    This representation carries the ordinary-dispatch condition for inner
    lists, so their copy can be certified without assuming its result. -/
inductive ShallowTree (macros : List String) : Type where
  | atom (value : Atom) : ShallowTree macros
  | atomList (values : List Atom)
      (ordinaryHead : ordinaryAtomListHead macros values) : ShallowTree macros

def ShallowTree.toTree {macros : List String} : ShallowTree macros → Tree
  | .atom value => .atom value
  | .atomList values _ => .list (values.map Tree.atom)

def ShallowTree.copyResult (origin : Nat) (holes : Holes) (renames : Renames)
    {macros : List String} : ShallowTree macros → Tree
  | .atom value => copiedAtomWithHoles origin holes renames value
  | .atomList values _ =>
      .list (values.map (copiedAtomWithHoles origin holes renames))

def ShallowTree.fuelCost {macros : List String} : ShallowTree macros → Nat
  | .atom _ => 3
  | .atomList values _ => values.length + 2

def ShallowTree.fuelCostList {macros : List String} : List (ShallowTree macros) → Nat
  | [] => 0
  | head :: tail => head.fuelCost + fuelCostList tail

structure ShallowBinding (macros : List String) where
  parameter : Atom
  parameterType : Tree
  value : ShallowTree macros

def ShallowBinding.toTree {macros : List String} (binding : ShallowBinding macros) : Tree :=
  .list [.list [.atom binding.parameter, binding.parameterType], binding.value.toTree]

def ShallowBinding.copyResult (origin : Nat) (holes : Holes) (outside : Renames)
    (fresh : Nat) {macros : List String} (binding : ShallowBinding macros) : Tree :=
  .list [.list [.atom (freshParameterAtom fresh binding.parameter), binding.parameterType],
    binding.value.copyResult origin holes outside]

def ShallowBinding.fuelCost {macros : List String} (binding : ShallowBinding macros) : Nat :=
  binding.value.fuelCost + 1

def ShallowBinding.fuelCostList {macros : List String} :
    List (ShallowBinding macros) → Nat
  | [] => 0
  | head :: tail => head.fuelCost + fuelCostList tail

def ShallowBinding.outputList (origin : Nat) (holes : Holes) (outside : Renames)
    (fresh : Nat) {macros : List String} :
    List (ShallowBinding macros) → List Tree
  | [] => []
  | head :: tail => head.copyResult origin holes outside fresh ::
      outputList origin holes outside (fresh + 1) tail

def ShallowBinding.advanceRenames (fresh : Nat) (renames : Renames) {macros : List String} :
    List (ShallowBinding macros) → Renames
  | [] => renames
  | head :: tail =>
      advanceRenames (fresh + 1)
        ((head.parameter.name, freshParameterAtom fresh head.parameter) :: renames) tail

theorem ShallowTree.fuelCost_pos {macros : List String} (tree : ShallowTree macros) :
    1 ≤ tree.fuelCost := by
  cases tree <;> simp [ShallowTree.fuelCost] <;> omega

/-- Every shallow tree copies at any fuel above its grammar-specific bound. -/
theorem copyWithMacros_shallow_atFuel
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (tree : ShallowTree macros)
    (enoughFuel : tree.fuelCost ≤ fuel) :
    copyWithMacros macros fuel origin holes renames fresh tree.toTree =
      some (tree.copyResult origin holes renames, fresh) := by
  cases tree with
  | atom atom =>
      simp [ShallowTree.fuelCost] at enoughFuel
      cases fuel with
      | zero => omega
      | succ fuel =>
          simpa [ShallowTree.toTree, ShallowTree.copyResult] using
            (copyWithMacros_literalAtom_succeeds macros fuel origin fresh holes
              renames atom)
  | atomList atoms ordinaryHead =>
      simpa [ShallowTree.toTree, ShallowTree.copyResult, ShallowTree.fuelCost] using
        (copyWithMacros_ordinaryAtomList_atFuel macros fuel origin fresh holes renames
          atoms ordinaryHead enoughFuel)

/-- Sequential copy of any finite shallow let-binding list. Values use the
    incoming outside environment; only names extend the local rename map. -/
theorem copyBindings_shallow_atFuel
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (outside names : Renames) (fresh : Nat) (bindings : List (ShallowBinding macros))
    (validNames : ∀ binding ∈ bindings,
      Lexical.identifier binding.parameter.name = true)
    (notHoles : ∀ binding ∈ bindings,
      lookup binding.parameter.name holes = none)
    (enoughFuel : ShallowBinding.fuelCostList bindings + 1 ≤ fuel) :
    (operations macros fuel).copyBindings origin holes outside names fresh
      (bindings.map ShallowBinding.toTree) =
      some (ShallowBinding.outputList origin holes outside fresh bindings,
        ShallowBinding.advanceRenames fresh names bindings,
        fresh + bindings.length) := by
  induction bindings generalizing fuel names fresh with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [operations, ShallowBinding.outputList,
          ShallowBinding.advanceRenames]
  | cons binding tail ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have valueEnough : binding.value.fuelCost ≤ fuel := by
            simp only [ShallowBinding.fuelCostList, ShallowBinding.fuelCost,
              List.length_cons] at enoughFuel
            omega
          have tailEnough : ShallowBinding.fuelCostList tail + 1 ≤ fuel := by
            have headPositive := ShallowTree.fuelCost_pos binding.value
            simp only [ShallowBinding.fuelCostList, ShallowBinding.fuelCost] at enoughFuel
            omega
          have validHead := validNames binding (by simp)
          have noHoleHead := notHoles binding (by simp)
          have binderRun : binder holes names fresh (.atom binding.parameter) =
              some (.atom (freshParameterAtom fresh binding.parameter),
                (binding.parameter.name, freshParameterAtom fresh binding.parameter) :: names,
                fresh + 1) := by
            simp [binder, freshParameterAtom, validHead, noHoleHead]
          have valueRun : (operations macros fuel).copy origin holes outside (fresh + 1)
              binding.value.toTree =
              some (binding.value.copyResult origin holes outside, fresh + 1) := by
            simpa only [copyWithMacros] using copyWithMacros_shallow_atFuel macros fuel
              origin (fresh + 1) holes outside binding.value valueEnough
          have tailValid : ∀ item ∈ tail,
              Lexical.identifier item.parameter.name = true := by
            intro item member
            exact validNames item (by simp [member])
          have tailNoHoles : ∀ item ∈ tail,
              lookup item.parameter.name holes = none := by
            intro item member
            exact notHoles item (by simp [member])
          have tailRun := ih fuel
            ((binding.parameter.name, freshParameterAtom fresh binding.parameter) :: names)
            (fresh + 1) tailValid tailNoHoles tailEnough
          change (do
            let (nameCopy, names', next) ← binder holes names fresh (.atom binding.parameter)
            let (valueCopy, afterValue) ←
              (operations macros fuel).copy origin holes outside next binding.value.toTree
            let (tailCopies, finalNames, finalFresh) ←
              (operations macros fuel).copyBindings origin holes outside names'
                afterValue (tail.map ShallowBinding.toTree)
            pure (.list [.list [nameCopy, binding.parameterType], valueCopy] :: tailCopies,
              finalNames, finalFresh)) =
            some (ShallowBinding.outputList origin holes outside fresh (binding :: tail),
              ShallowBinding.advanceRenames fresh names (binding :: tail),
              fresh + (binding :: tail).length)
          simp [binderRun, valueRun, tailRun, ShallowBinding.outputList,
            ShallowBinding.copyResult, ShallowBinding.advanceRenames,
            List.length_cons, Nat.add_assoc] <;> omega

theorem bindingNames_shallowBindings (macros : List String)
    (bindings : List (ShallowBinding macros)) :
    bindingNames (bindings.map ShallowBinding.toTree) =
      some (bindings.map (fun binding => binding.parameter.name)) := by
  induction bindings with
  | nil => rfl
  | cons binding tail ih =>
      simp [bindingNames, ShallowBinding.toTree, ih]

/-- The generic let dispatcher handles any finite shallow binding list. Each
    value is copied in the outer environment, binders freshen sequentially,
    and the body sees all accumulated renames. -/
theorem copyWithMacros_let_shallowBindings_atFuel
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (letHead : Atom) (bindings : List (ShallowBinding macros))
    (body : ShallowTree macros)
    (letForm : letHead.name = "let")
    (notMacro : macros.contains letHead.name = false)
    (notHole : lookup letHead.name holes = none)
    (validNames : ∀ binding ∈ bindings,
      Lexical.identifier binding.parameter.name = true)
    (parameterNotHoles : ∀ binding ∈ bindings,
      lookup binding.parameter.name holes = none)
    (distinct : Lexical.distinctNames
      (bindings.map (fun binding => binding.parameter.name)) = true) :
    copyWithMacros macros
      (max (ShallowBinding.fuelCostList bindings + 1) body.fuelCost + 1)
      origin holes renames fresh
      (.list [.atom letHead, .list (bindings.map ShallowBinding.toTree), body.toTree]) =
      some (.list [.atom letHead,
        .list (ShallowBinding.outputList origin holes renames fresh bindings),
        body.copyResult origin holes (ShallowBinding.advanceRenames fresh renames bindings)],
        fresh + bindings.length) := by
  let childFuel := max (ShallowBinding.fuelCostList bindings + 1) body.fuelCost
  have macroFalse : macros.contains "let" = false := by
    simpa [letForm] using notMacro
  have holeNone : lookup "let" holes = none := by
    simpa [letForm] using notHole
  have namesMatch : bindingNames (bindings.map ShallowBinding.toTree) =
      some (bindings.map (fun binding => binding.parameter.name)) := by
    exact bindingNames_shallowBindings macros bindings
  have bindingsCopied :
      (operations macros childFuel).copyBindings origin holes renames renames fresh
        (bindings.map ShallowBinding.toTree) =
      some (ShallowBinding.outputList origin holes renames fresh bindings,
        ShallowBinding.advanceRenames fresh renames bindings, fresh + bindings.length) := by
    exact copyBindings_shallow_atFuel macros childFuel origin holes renames renames fresh
      bindings validNames parameterNotHoles (by dsimp [childFuel]; omega)
  have bodyCopied : (operations macros childFuel).copy origin holes
      (ShallowBinding.advanceRenames fresh renames bindings) (fresh + bindings.length)
      body.toTree =
      some (body.copyResult origin holes
        (ShallowBinding.advanceRenames fresh renames bindings), fresh + bindings.length) := by
    simpa only [copyWithMacros] using copyWithMacros_shallow_atFuel macros childFuel origin
      (fresh + bindings.length) holes (ShallowBinding.advanceRenames fresh renames bindings)
      body (by dsimp [childFuel]; omega)
  unfold copyWithMacros
  rw [operations]
  simp [letForm, named, macroFalse, holeNone, namesMatch, distinct,
    bindingsCopied, bodyCopied]

theorem parameterNames_parameterInputTree (parameters : List (Atom × Tree)) :
    parameterNames (parameters.map parameterInputTree) =
      some (parameters.map (fun parameter => parameter.1.name)) := by
  induction parameters with
  | nil => rfl
  | cons parameter tail ih =>
      cases parameter with
      | mk name parameterType =>
          simp [parameterInputTree, parameterNames, ih]

/-- General successful lambda copy for any valid, distinct, hole-free
    parameter list and any shallow body. Parameter binders are freshened in
    order, and the body is copied under the resulting rename environment. -/
theorem copyWithMacros_lambda_shallowBody_atFuel
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (lambdaHead : Atom) (parameters : List (Atom × Tree)) (resultType : Tree)
    (body : ShallowTree macros)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : lookup lambdaHead.name holes = none)
    (validNames : ∀ parameter ∈ parameters, Lexical.identifier parameter.1.name = true)
    (notHoles : ∀ parameter ∈ parameters, lookup parameter.1.name holes = none)
    (distinctNames : Lexical.distinctNames (parameters.map (fun parameter => parameter.1.name)) = true) :
    copyWithMacros macros (parameters.length + body.fuelCost + 2)
      origin holes renames fresh
      (.list [.atom lambdaHead, .list (parameters.map parameterInputTree), resultType,
        body.toTree]) =
      some (.list [.atom lambdaHead, .list (copyParameterInputs fresh parameters), resultType,
        body.copyResult origin holes (advanceParameterRenames fresh renames parameters)],
        fresh + parameters.length) := by
  let childFuel := parameters.length + body.fuelCost + 1
  have macroFalse : macros.contains "lambda" = false := by
    simpa [lambdaForm] using lambdaNotMacro
  have holeNone : lookup "lambda" holes = none := by
    simpa [lambdaForm] using lambdaNotHole
  have namesMatch : parameterNames (parameters.map parameterInputTree) =
      some (parameters.map (fun parameter => parameter.1.name)) := by
    exact parameterNames_parameterInputTree parameters
  have parametersCopied :
      (operations macros childFuel).copyParameters holes renames fresh
        (parameters.map parameterInputTree) =
      some (copyParameterInputs fresh parameters,
        advanceParameterRenames fresh renames parameters, fresh + parameters.length) := by
    exact copyParametersWithMacros_valid_atFuel macros childFuel holes renames fresh
      parameters validNames notHoles (by
        have bodyPositive := ShallowTree.fuelCost_pos body
        dsimp [childFuel]
        omega)
  have bodyCopied : (operations macros childFuel).copy origin holes
      (advanceParameterRenames fresh renames parameters) (fresh + parameters.length) body.toTree =
      some (body.copyResult origin holes (advanceParameterRenames fresh renames parameters),
        fresh + parameters.length) := by
    simpa only [copyWithMacros] using copyWithMacros_shallow_atFuel macros childFuel origin
      (fresh + parameters.length) holes (advanceParameterRenames fresh renames parameters)
      body (by dsimp [childFuel]; omega)
  unfold copyWithMacros
  rw [operations]
  simp [lambdaForm, named, macroFalse, holeNone, namesMatch, distinctNames,
    parametersCopied, bodyCopied]

/-- A one-binding `let` copies its value in the outer rename environment, then
    copies its body under the freshly extended environment. -/
theorem copyWithMacros_let_oneBinding_shallow_atFuel
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (letHead parameter : Atom) (parameterType : Tree)
    (value body : ShallowTree macros)
    (letForm : letHead.name = "let")
    (notMacro : macros.contains letHead.name = false)
    (notHole : lookup letHead.name holes = none)
    (parameterValid : Lexical.identifier parameter.name = true)
    (parameterNotHole : lookup parameter.name holes = none) :
    copyWithMacros macros (max value.fuelCost body.fuelCost + 4) origin holes renames fresh
      (.list [.atom letHead,
        .list [.list [.list [.atom parameter, parameterType], value.toTree]], body.toTree]) =
      some (.list [.atom letHead,
        .list [.list [.list [.atom (freshParameterAtom fresh parameter), parameterType],
          value.copyResult origin holes renames]],
        body.copyResult origin holes
          ((parameter.name, freshParameterAtom fresh parameter) :: renames)], fresh + 1) := by
  let bindingFuel := max value.fuelCost body.fuelCost + 2
  let childFuel := bindingFuel + 1
  have macroFalse : macros.contains "let" = false := by
    simpa [letForm] using notMacro
  have holeNone : lookup "let" holes = none := by
    simpa [letForm] using notHole
  have bindingNamesMatch : bindingNames
      [.list [.list [.atom parameter, parameterType], value.toTree]] =
      some [parameter.name] := by
    simp [bindingNames]
  have bindingCopied :
      (operations macros childFuel).copyBindings origin holes renames renames fresh
        [.list [.list [.atom parameter, parameterType], value.toTree]] =
      some ([.list [.list [.atom (freshParameterAtom fresh parameter), parameterType],
        value.copyResult origin holes renames]],
        (parameter.name, freshParameterAtom fresh parameter) :: renames, fresh + 1) := by
    have binderRun : binder holes renames fresh (.atom parameter) =
        some (.atom (freshParameterAtom fresh parameter),
          (parameter.name, freshParameterAtom fresh parameter) :: renames, fresh + 1) := by
      simp [binder, freshParameterAtom, parameterValid, parameterNotHole]
    have valueCopied : (operations macros bindingFuel).copy origin holes renames
        (fresh + 1) value.toTree =
        some (value.copyResult origin holes renames, fresh + 1) := by
      have valueAtFuel := copyWithMacros_shallow_atFuel macros bindingFuel origin
        (fresh + 1) holes renames value (by dsimp [bindingFuel]; omega)
      simpa only [copyWithMacros] using valueAtFuel
    have tailCopied : (operations macros bindingFuel).copyBindings origin holes
        renames ((parameter.name, freshParameterAtom fresh parameter) :: renames)
        (fresh + 1) [] =
        some ([], (parameter.name, freshParameterAtom fresh parameter) :: renames,
          fresh + 1) := by
      cases value <;> rfl
    change (do
      let (nameCopy, names, next) ← binder holes renames fresh (.atom parameter)
      let (valueCopy, afterValue) ←
        (operations macros bindingFuel).copy origin holes renames next value.toTree
      let (tailCopies, finalNames, finalFresh) ←
        (operations macros bindingFuel).copyBindings origin holes renames names
          afterValue []
      pure (.list [.list [nameCopy, parameterType], valueCopy] :: tailCopies,
        finalNames, finalFresh)) =
      some ([.list [.list [.atom (freshParameterAtom fresh parameter), parameterType],
        value.copyResult origin holes renames]],
        (parameter.name, freshParameterAtom fresh parameter) :: renames, fresh + 1)
    simp [binderRun, valueCopied, tailCopied]
  have bodyCopied : (operations macros childFuel).copy origin holes
      ((parameter.name, freshParameterAtom fresh parameter) :: renames) (fresh + 1)
      body.toTree =
      some (body.copyResult origin holes
        ((parameter.name, freshParameterAtom fresh parameter) :: renames), fresh + 1) := by
    simpa only [copyWithMacros] using copyWithMacros_shallow_atFuel macros childFuel origin
      (fresh + 1) holes ((parameter.name, freshParameterAtom fresh parameter) :: renames)
      body (by dsimp [childFuel]; omega)
  unfold copyWithMacros
  rw [operations]
  simp [letForm, named, macroFalse, holeNone, bindingNamesMatch,
    Lexical.distinctNames, bindingCopied, bodyCopied]

/-- A single wildcard match case copies a shallow body and preserves the
    counter, with the case-list's own structural fuel layer. -/
theorem copyCases_singleWildcard_shallow_succeeds
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (body : ShallowTree macros) :
    (operations macros (body.fuelCost + 1)).copyCases origin holes renames fresh
      [.list [.list [], body.toTree]] =
      some ([.list [.list [], body.copyResult origin holes renames]], fresh) := by
  have composeWildcard (fuel : Nat) (bodyTree copiedBody : Tree)
      (bodyCopied : (operations macros fuel).copy origin holes renames fresh bodyTree =
        some (copiedBody, fresh))
      (emptyTail : (operations macros fuel).copyCases origin holes renames fresh [] =
        some ([], fresh)) :
      (operations macros (fuel + 1)).copyCases origin holes renames fresh
        [.list [.list [], bodyTree]] =
        some ([.list [.list [], copiedBody]], fresh) := by
    change (do
      let (body', next) ← (operations macros fuel).copy origin holes renames fresh bodyTree
      let (tail', final) ← (operations macros fuel).copyCases origin holes renames next []
      pure (.list [.list [], body'] :: tail', final)) =
      some ([.list [.list [], copiedBody]], fresh)
    simp [bodyCopied, emptyTail]
  cases body with
  | atom atom =>
      have bodyCopied : (operations macros 3).copy origin holes renames fresh
          (.atom atom) = some (copiedAtomWithHoles origin holes renames atom, fresh) := by
        simpa only [copyWithMacros] using
          copyWithMacros_literalAtom_succeeds macros 2 origin fresh holes renames atom
      have emptyTail : (operations macros 3).copyCases origin holes renames fresh [] =
          some ([], fresh) := by rfl
      simpa [ShallowTree.fuelCost, ShallowTree.toTree, ShallowTree.copyResult] using
        composeWildcard 3 (.atom atom) (copiedAtomWithHoles origin holes renames atom)
          bodyCopied emptyTail
  | atomList atoms ordinaryHead =>
      have bodyCopied : (operations macros (atoms.length + 2)).copy origin holes renames fresh
          (.list (atoms.map Tree.atom)) =
          some (.list (atoms.map (copiedAtomWithHoles origin holes renames)), fresh) := by
        simpa only [copyWithMacros] using
          copyWithMacros_ordinaryAtomList_atFuel macros (atoms.length + 2) origin fresh
            holes renames atoms ordinaryHead (by omega)
      have emptyTail :
          (operations macros (atoms.length + 2)).copyCases origin holes renames fresh [] =
            some ([], fresh) := by rfl
      simpa [ShallowTree.fuelCost, ShallowTree.toTree, ShallowTree.copyResult] using
        composeWildcard (atoms.length + 2) (.list (atoms.map Tree.atom))
          (.list (atoms.map (copiedAtomWithHoles origin holes renames))) bodyCopied emptyTail

/-- Pattern freshening for a single valid, hole-free binder. -/
theorem copyPattern_single_succeeds
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (parameter : Atom)
    (validName : Lexical.identifier parameter.name = true)
    (notHole : lookup parameter.name holes = none) :
    (operations macros (fuel + 2)).copyPattern holes renames fresh [.atom parameter] =
      some ([.atom (freshParameterAtom fresh parameter)],
        (parameter.name, freshParameterAtom fresh parameter) :: renames, fresh + 1) := by
  simp [operations, binder, freshParameterAtom, validName, notHole]

/-- A constructor-pattern case with one binder copies its pattern and then
    its shallow body under the freshly extended local rename environment. -/
theorem copyCases_singleConstructor_oneBinder_shallow_succeeds
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (constructor parameter : Atom) (body : ShallowTree macros)
    (parameterValid : Lexical.identifier parameter.name = true)
    (parameterNotHole : lookup parameter.name holes = none) :
    (operations macros (body.fuelCost + 3)).copyCases origin holes renames fresh
      [.list [.list [.atom constructor, .atom parameter], body.toTree]] =
      some ([.list [.list [.atom constructor,
        .atom (freshParameterAtom fresh parameter)],
        body.copyResult origin holes
          ((parameter.name, freshParameterAtom fresh parameter) :: renames)]], fresh + 1) := by
  have patternCopied :
      (operations macros (body.fuelCost + 2)).copyPattern holes renames fresh
        [.atom parameter] =
      some ([.atom (freshParameterAtom fresh parameter)],
        (parameter.name, freshParameterAtom fresh parameter) :: renames, fresh + 1) := by
    exact copyPattern_single_succeeds macros body.fuelCost holes renames fresh
      parameter parameterValid parameterNotHole
  have bodyCopied :
      (operations macros (body.fuelCost + 2)).copy origin holes
        ((parameter.name, freshParameterAtom fresh parameter) :: renames) (fresh + 1)
        body.toTree =
      some (body.copyResult origin holes
        ((parameter.name, freshParameterAtom fresh parameter) :: renames), fresh + 1) := by
    simpa only [copyWithMacros] using copyWithMacros_shallow_atFuel macros
      (body.fuelCost + 2) origin (fresh + 1) holes
      ((parameter.name, freshParameterAtom fresh parameter) :: renames) body (by omega)
  have tailCopied :
      (operations macros (body.fuelCost + 2)).copyCases origin holes renames
        (fresh + 1) [] = some ([], fresh + 1) := by
    cases body <;> rfl
  change (do
    let originals ← patternNames [.atom parameter]
    if !Lexical.distinctNames originals then none else
    let (patternCopies, localNames, next) ←
      (operations macros (body.fuelCost + 2)).copyPattern holes renames fresh [.atom parameter]
    let (bodyCopy, afterBody) ←
      (operations macros (body.fuelCost + 2)).copy origin holes localNames next body.toTree
    let (tailCopies, final) ←
      (operations macros (body.fuelCost + 2)).copyCases origin holes renames afterBody []
    pure (.list [.list (.atom constructor :: patternCopies), bodyCopy] :: tailCopies, final)) =
    some ([.list [.list [.atom constructor, .atom (freshParameterAtom fresh parameter)],
      body.copyResult origin holes ((parameter.name, freshParameterAtom fresh parameter) :: renames)]],
      fresh + 1)
  simp [patternNames, Lexical.distinctNames, patternCopied, bodyCopied, tailCopied]

/-- One constructor-pattern case with any finite valid, distinct, hole-free
    binder list copies its body under the exact sequential rename environment. -/
theorem copyCases_constructor_shallow_atFuel
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (constructor : Atom) (parameters : List Atom) (body : ShallowTree macros)
    (validNames : ∀ parameter ∈ parameters, Lexical.identifier parameter.name = true)
    (notHoles : ∀ parameter ∈ parameters, lookup parameter.name holes = none)
    (distinct : Lexical.distinctNames (parameters.map Atom.name) = true) :
    (operations macros (body.fuelCost + parameters.length + 2)).copyCases
      origin holes renames fresh
      [.list [.list (.atom constructor :: parameters.map Tree.atom), body.toTree]] =
      some ([.list [.list (.atom constructor :: patternCopyOutputs fresh parameters),
        body.copyResult origin holes (advancePatternRenames fresh renames parameters)]],
        fresh + parameters.length) := by
  let childFuel := body.fuelCost + parameters.length + 1
  have patternCopied : (operations macros childFuel).copyPattern holes renames fresh
      (parameters.map Tree.atom) =
      some (patternCopyOutputs fresh parameters,
        advancePatternRenames fresh renames parameters, fresh + parameters.length) := by
    exact copyPattern_valid_atFuel macros childFuel holes renames fresh parameters
      validNames notHoles (by simp [childFuel]; omega)
  have bodyCopied : (operations macros childFuel).copy origin holes
      (advancePatternRenames fresh renames parameters) (fresh + parameters.length)
      body.toTree =
      some (body.copyResult origin holes (advancePatternRenames fresh renames parameters),
        fresh + parameters.length) := by
    simpa only [copyWithMacros] using copyWithMacros_shallow_atFuel macros childFuel origin
      (fresh + parameters.length) holes (advancePatternRenames fresh renames parameters)
      body (by simp [childFuel]; omega)
  have tailCopied : (operations macros childFuel).copyCases origin holes renames
      (fresh + parameters.length) [] = some ([], fresh + parameters.length) := by
    cases body <;> rfl
  change (do
    let originals ← patternNames (parameters.map Tree.atom)
    if !Lexical.distinctNames originals then none else
    let (patternCopies, localNames, next) ←
      (operations macros childFuel).copyPattern holes renames fresh (parameters.map Tree.atom)
    let (bodyCopy, afterBody) ←
      (operations macros childFuel).copy origin holes localNames next body.toTree
    let (tailCopies, final) ←
      (operations macros childFuel).copyCases origin holes renames afterBody []
    pure (.list [.list (.atom constructor :: patternCopies), bodyCopy] :: tailCopies, final)) =
    some ([.list [.list (.atom constructor :: patternCopyOutputs fresh parameters),
      body.copyResult origin holes (advancePatternRenames fresh renames parameters)]],
      fresh + parameters.length)
  rw [patternNames_atoms]
  simp [Lexical.distinctNames, distinct, patternCopied, bodyCopied, tailCopied]

/-- The generic match dispatcher copies an atomic scrutinee followed by one
    wildcard case whose body is shallow. The scrutinee and case body preserve
    the counter, and the result preserves the match head and case pattern. -/
theorem copyWithMacros_match_atomScrutinee_wildcard_atFuel
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (matchHead scrutinee : Atom) (body : ShallowTree macros)
    (matchForm : matchHead.name = "match")
    (notMacro : macros.contains matchHead.name = false)
    (notHole : lookup matchHead.name holes = none) :
    copyWithMacros macros (body.fuelCost + 2) origin holes renames fresh
      (.list [.atom matchHead, .atom scrutinee,
        .list [.list [], body.toTree]]) =
      some (.list [.atom matchHead,
        copiedAtomWithHoles origin holes renames scrutinee,
        .list [.list [], body.copyResult origin holes renames]], fresh) := by
  let childFuel := body.fuelCost + 1
  have macroFalse : macros.contains "match" = false := by
    simpa [matchForm] using notMacro
  have holeNone : lookup "match" holes = none := by
    simpa [matchForm] using notHole
  have scrutineeCopied : (operations macros childFuel).copy origin holes renames fresh
      (.atom scrutinee) = some (copiedAtomWithHoles origin holes renames scrutinee, fresh) := by
    simpa [childFuel, copyWithMacros] using
      copyWithMacros_literalAtom_succeeds macros body.fuelCost origin fresh holes
        renames scrutinee
  have casesCopied : (operations macros childFuel).copyCases origin holes renames fresh
      [.list [.list [], body.toTree]] =
        some ([.list [.list [], body.copyResult origin holes renames]], fresh) := by
    simpa [childFuel] using
      copyCases_singleWildcard_shallow_succeeds macros origin fresh holes renames body
  unfold copyWithMacros
  rw [operations]
  simp [matchForm, named, macroFalse, holeNone, childFuel,
    scrutineeCopied, casesCopied]

/-- The generic match dispatcher also threads one constructor binder from
    `copyPattern` into the case body, while leaving the scrutinee counter intact. -/
theorem copyWithMacros_match_atomScrutinee_constructor_oneBinder_atFuel
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (matchHead scrutinee constructor parameter : Atom) (body : ShallowTree macros)
    (matchForm : matchHead.name = "match")
    (notMacro : macros.contains matchHead.name = false)
    (notHole : lookup matchHead.name holes = none)
    (parameterValid : Lexical.identifier parameter.name = true)
    (parameterNotHole : lookup parameter.name holes = none) :
    copyWithMacros macros (body.fuelCost + 4) origin holes renames fresh
      (.list [.atom matchHead, .atom scrutinee,
        .list [.list [.atom constructor, .atom parameter], body.toTree]]) =
      some (.list [.atom matchHead,
        copiedAtomWithHoles origin holes renames scrutinee,
        .list [.list [.atom constructor,
          .atom (freshParameterAtom fresh parameter)],
          body.copyResult origin holes
            ((parameter.name, freshParameterAtom fresh parameter) :: renames)]], fresh + 1) := by
  let childFuel := body.fuelCost + 3
  have macroFalse : macros.contains "match" = false := by
    simpa [matchForm] using notMacro
  have holeNone : lookup "match" holes = none := by
    simpa [matchForm] using notHole
  have scrutineeCopied : (operations macros childFuel).copy origin holes renames fresh
      (.atom scrutinee) = some (copiedAtomWithHoles origin holes renames scrutinee, fresh) := by
    simpa [childFuel, copyWithMacros] using
      copyWithMacros_literalAtom_succeeds macros (body.fuelCost + 2) origin fresh holes
        renames scrutinee
  have casesCopied : (operations macros childFuel).copyCases origin holes renames fresh
      [.list [.list [.atom constructor, .atom parameter], body.toTree]] =
        some ([.list [.list [.atom constructor,
          .atom (freshParameterAtom fresh parameter)],
          body.copyResult origin holes
            ((parameter.name, freshParameterAtom fresh parameter) :: renames)]], fresh + 1) := by
    simpa [childFuel] using
      copyCases_singleConstructor_oneBinder_shallow_succeeds macros origin fresh holes
        renames constructor parameter body parameterValid parameterNotHole
  unfold copyWithMacros
  rw [operations]
  simp [matchForm, named, macroFalse, holeNone, childFuel,
    scrutineeCopied, casesCopied]

/-- The generic match dispatcher supports any finite constructor binder list.
    Every pattern binder is freshened sequentially and the body sees the final
    accumulated rename environment. -/
theorem copyWithMacros_match_atomScrutinee_constructor_atFuel
    (macros : List String) (origin fresh : Nat) (holes : Holes) (renames : Renames)
    (matchHead scrutinee constructor : Atom) (parameters : List Atom)
    (body : ShallowTree macros)
    (matchForm : matchHead.name = "match")
    (notMacro : macros.contains matchHead.name = false)
    (notHole : lookup matchHead.name holes = none)
    (validNames : ∀ parameter ∈ parameters, Lexical.identifier parameter.name = true)
    (parameterNotHoles : ∀ parameter ∈ parameters,
      lookup parameter.name holes = none)
    (distinct : Lexical.distinctNames (parameters.map Atom.name) = true) :
    copyWithMacros macros (body.fuelCost + parameters.length + 3) origin holes
      renames fresh
      (.list [.atom matchHead, .atom scrutinee,
        .list [.list (.atom constructor :: parameters.map Tree.atom), body.toTree]]) =
      some (.list [.atom matchHead,
        copiedAtomWithHoles origin holes renames scrutinee,
        .list [.list (.atom constructor :: patternCopyOutputs fresh parameters),
          body.copyResult origin holes (advancePatternRenames fresh renames parameters)]],
        fresh + parameters.length) := by
  let childFuel := body.fuelCost + parameters.length + 2
  have macroFalse : macros.contains "match" = false := by
    simpa [matchForm] using notMacro
  have holeNone : lookup "match" holes = none := by
    simpa [matchForm] using notHole
  have scrutineeCopied : (operations macros childFuel).copy origin holes renames fresh
      (.atom scrutinee) = some (copiedAtomWithHoles origin holes renames scrutinee, fresh) := by
    simpa [childFuel, copyWithMacros] using copyWithMacros_literalAtom_succeeds
      macros (body.fuelCost + parameters.length + 1) origin fresh holes renames scrutinee
  have casesCopied : (operations macros childFuel).copyCases origin holes renames fresh
      [.list [.list (.atom constructor :: parameters.map Tree.atom), body.toTree]] =
      some ([.list [.list (.atom constructor :: patternCopyOutputs fresh parameters),
        body.copyResult origin holes (advancePatternRenames fresh renames parameters)]],
        fresh + parameters.length) := by
    simpa [childFuel] using copyCases_constructor_shallow_atFuel macros origin fresh holes
      renames constructor parameters body validNames parameterNotHoles distinct
  unfold copyWithMacros
  rw [operations]
  simp [matchForm, named, macroFalse, holeNone, childFuel, scrutineeCopied, casesCopied]

/-- A list of shallow trees copies at a structural sum bound. Each sibling
    receives the same symbolic child fuel, which suffices by the per-tree
    arbitrary-extra-fuel theorem above. -/
theorem copyManyWithMacros_shallow_atFuel
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (trees : List (ShallowTree macros))
    (enoughFuel : ShallowTree.fuelCostList trees + 1 ≤ fuel) :
    copyManyWithMacros macros fuel origin holes renames fresh (trees.map ShallowTree.toTree) =
      some (trees.map (fun tree => tree.copyResult origin holes renames), fresh) := by
  induction trees generalizing fuel fresh with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [copyManyWithMacros, operations]
  | cons head tail ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have headEnough : head.fuelCost ≤ fuel := by
            simp only [ShallowTree.fuelCostList] at enoughFuel
            omega
          have tailEnough : ShallowTree.fuelCostList tail + 1 ≤ fuel := by
            have headPositive := ShallowTree.fuelCost_pos head
            simp only [ShallowTree.fuelCostList] at enoughFuel
            omega
          have headRun := copyWithMacros_shallow_atFuel macros fuel origin fresh
            holes renames head headEnough
          have tailRun := ih fuel fresh tailEnough
          apply copyManyWithMacros_cons_succ_of_parts macros fuel origin holes renames
            fresh head.toTree (tail.map ShallowTree.toTree)
            (head.copyResult origin holes renames)
            (tail.map (fun tree => tree.copyResult origin holes renames)) fresh fresh ?_ tailRun
          simpa [copyWithMacros] using headRun

/-- An outer neutral list whose children are shallow trees also copies at an
    explicit structural fuel bound. -/
theorem copyWithMacros_shallowList_atFuel
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (trees : List (ShallowTree macros))
    (headSafe : counterNeutralListHead macros (trees.map ShallowTree.toTree) = true)
    (enoughFuel : ShallowTree.fuelCostList trees + 2 ≤ fuel) :
    copyWithMacros macros fuel origin holes renames fresh
      (.list (trees.map ShallowTree.toTree)) =
        some (.list (trees.map (fun tree => tree.copyResult origin holes renames)), fresh) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      have children := copyManyWithMacros_shallow_atFuel macros fuel origin fresh
        holes renames trees (by omega)
      have childCopy : (operations macros fuel).copyMany origin holes renames fresh
          (trees.map ShallowTree.toTree) =
          some (trees.map (fun tree => tree.copyResult origin holes renames), fresh) := by
        simpa only [copyManyWithMacros] using children
      change (operations macros (fuel + 1)).copy origin holes renames fresh
        (.list (trees.map ShallowTree.toTree)) =
        some (.list (trees.map (fun tree => tree.copyResult origin holes renames)), fresh)
      rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh
        (trees.map ShallowTree.toTree) headSafe]
      simp [childCopy]


end NLisp.CMacroCopy
