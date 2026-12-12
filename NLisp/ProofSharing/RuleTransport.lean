import NLisp.ProofSharing.DerivationTemplate
import NLisp.ProofSharing.Instantiation
import NLisp.ProofSharing.InterfaceExtraction
import NLisp.CExpansion
import NLisp.MacroContractPreservation

/-! # Rule matching commutes with binding instantiation

Rule dispatch depends on syntax shape and printed macro/parameter names. It
does not inspect binding token identities. This module states that fact as a
commuting equation for the actual `CExpansion.matchRule` implementation.
This is a local rule-transport lemma; copying the selected template and
fresh-counter behavior are handled separately.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion

def abstractHoleEntries : List AbstractTree → List AbstractTree →
    Option (List (String × AbstractTree))
  | [], [] => some []
  | .atom parameter :: parameters, argument :: arguments => do
      return (parameter.name, argument) ::
        (← abstractHoleEntries parameters arguments)
  | _, _ => none

/-- Names of the atom parameters accepted by `abstractHoleEntries`, in their
matcher order. -/
def abstractParameterNames : List AbstractTree → Option (List String)
  | [] => some []
  | .atom parameter :: parameters => do
      return parameter.name :: (← abstractParameterNames parameters)
  | _ => none

/-- Names of the atom parameters accepted by the production C matcher, in
their positional order. -/
def cParameterNames : List Tree → Option (List String)
  | [] => some []
  | .atom parameter :: parameters => do
      return parameter.name :: (← cParameterNames parameters)
  | _ => none

/-- The typed rule decoder and the root matcher transport module use the
same positional atom-parameter walk. -/
theorem cParameterNames_eq_source (parameters : List Tree) :
    cParameterNames parameters = cParameterNames? parameters := by
  induction parameters with
  | nil => rfl
  | cons parameter parameters inductionHypothesis =>
      cases parameter <;> simp [cParameterNames, cParameterNames?,
        inductionHypothesis]

/-- A successful abstract match preserves both positional projections: the
hole names follow the pattern parameter order, and the hole payloads follow
the argument order. This is the bridge from positional interface slots to
the name-indexed substitution map used by the production copier. -/
theorem abstractHoleEntries_preserves_order
    (parameters arguments : List AbstractTree)
    (holes : List (String × AbstractTree)) (names : List String)
    (parameterNames : abstractParameterNames parameters = some names)
    (matched : abstractHoleEntries parameters arguments = some holes) :
    holes.map Prod.fst = names ∧ holes.map Prod.snd = arguments := by
  induction parameters generalizing arguments holes names with
  | nil =>
      cases arguments with
      | nil =>
          simp [abstractParameterNames, abstractHoleEntries] at parameterNames matched
          subst names
          subst holes
          simp
      | cons argument rest =>
          simp [abstractHoleEntries] at matched
  | cons parameter parameters ih =>
      cases parameter with
      | list children =>
          simp [abstractParameterNames] at parameterNames
      | atom parameter =>
          cases arguments with
          | nil => simp [abstractHoleEntries] at matched
          | cons argument arguments =>
              simp only [abstractParameterNames, abstractHoleEntries,
                Option.bind_eq_bind, Option.bind_some] at parameterNames matched
              cases namesTail : abstractParameterNames parameters with
              | none => simp [namesTail] at parameterNames
              | some tailNames =>
                  simp only [namesTail, Option.some_bind, Option.pure_def, Option.some.injEq]
                    at parameterNames
                  cases holesTail : abstractHoleEntries parameters arguments with
                  | none => simp [holesTail] at matched
                  | some tailHoles =>
                      simp only [holesTail, Option.some_bind, Option.pure_def,
                        Option.some.injEq] at matched
                      cases parameterNames
                      cases matched
                      obtain ⟨namesOrder, argumentsOrder⟩ :=
                        ih arguments tailHoles tailNames namesTail holesTail
                      simp [namesOrder, argumentsOrder]

/-- The production hole table uses parameter names in exactly the same order
as the rule's parameter list. -/
theorem holeEntries_preserves_parameter_names
    (parameters arguments : List Tree) (holes : List (String × Tree))
    (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some holes) :
    holes.map Prod.fst = names := by
  induction parameters generalizing arguments holes names with
  | nil =>
      cases arguments with
      | nil =>
          simp [cParameterNames, NLisp.CExpansion.holeEntries] at parameterNames matched
          subst names
          subst holes
          simp
      | cons argument arguments =>
          simp [NLisp.CExpansion.holeEntries] at matched
  | cons parameter parameters inductionHypothesis =>
      cases parameter with
      | list children =>
          simp [cParameterNames] at parameterNames
      | atom parameter =>
          cases arguments with
          | nil => simp [NLisp.CExpansion.holeEntries] at matched
          | cons argument arguments =>
              simp only [cParameterNames, NLisp.CExpansion.holeEntries,
                Option.bind_eq_bind, Option.bind_some] at parameterNames matched
              cases namesTail : cParameterNames parameters with
              | none => simp [namesTail] at parameterNames
              | some tailNames =>
                  simp only [namesTail, Option.some_bind, Option.pure_def,
                    Option.some.injEq] at parameterNames
                  cases holesTail : NLisp.CExpansion.holeEntries parameters arguments with
                  | none => simp [holesTail] at matched
                  | some tailHoles =>
                      simp only [holesTail, Option.some_bind, Option.pure_def,
                        Option.some.injEq] at matched
                      cases parameterNames
                      cases matched
                      have tailNamesOrder := inductionHypothesis arguments
                        tailHoles tailNames namesTail holesTail
                      simp [tailNamesOrder]

/-- Combine interface contract checking with abstract matcher order. The
interface's ordered input type slots align with the typed contract argument
positions, while each name-indexed C-copy hole aligns with the corresponding
pattern parameter and argument tree. -/
theorem BindingInterface.abstractMatch_aligns_typed_contract_slots
    (interface : BindingInterface)
    (contract : NLisp.TypedExpansion.MacroContract contractArguments result)
    (parameters argumentTrees : List AbstractTree)
    (holes : List (String × AbstractTree)) (names : List String)
    (interfaceAccepted : interface.checkMacroContract contract = true)
    (parameterNames : abstractParameterNames parameters = some names)
    (matched : abstractHoleEntries parameters argumentTrees = some holes) :
    interface.holeContracts.map HoleContract.slot =
        List.range contractArguments.length ∧
      interface.holeContracts.map HoleContract.type = contractArguments ∧
      holes.map Prod.fst = names ∧ holes.map Prod.snd = argumentTrees := by
  have contractBoundary := interface.checkMacroContract_sound contract interfaceAccepted
  have schema := checkHoleContractsAgainstInputs_sound interface.holeContracts
    interface.inputTypes contractBoundary.1
  have matcherOrder := abstractHoleEntries_preserves_order parameters argumentTrees
    holes names parameterNames matched
  refine ⟨?_, ?_, matcherOrder.1, matcherOrder.2⟩
  · calc
      interface.holeContracts.map HoleContract.slot =
          List.range interface.inputTypes.length := schema.1
      _ = List.range contractArguments.length := by rw [contractBoundary.2.1]
  · calc
      interface.holeContracts.map HoleContract.type = interface.inputTypes := schema.2
      _ = contractArguments := contractBoundary.2.1

/-- Typed reads for a concrete positional argument list. This evidence belongs
to one macro invocation; it cannot be inferred from the interface's type
declarations alone. -/
inductive TypedArgumentReads
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ) :
    List Tree → List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term) → Prop where
  | nil : TypedArgumentReads environment [] []
  | cons {tree : Tree} {type : NLisp.TypedExpansion.Ty}
      {term : NLisp.TypedExpansion.Term} {expr : NLisp.TypedExpansion.Expr Γ type}
      {trees : List Tree} {slots : List (Σ type : NLisp.TypedExpansion.Ty,
        NLisp.TypedExpansion.Term)}
      (read : NLisp.MacroContractPreservation.readTyped environment tree =
        some ⟨type, expr⟩)
      (erase : expr.erase = term)
      (tail : TypedArgumentReads environment trees slots) :
      TypedArgumentReads environment (tree :: trees) (⟨type, term⟩ :: slots)

/-- Run the typed reader over a positional argument list and erase each
successful typed expression into its contract-slot representation. -/
def readTypedArguments
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ) :
    List Tree → Option (List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
  | [] => some []
  | tree :: trees =>
      match NLisp.MacroContractPreservation.readTyped environment tree,
          readTypedArguments environment trees with
      | some ⟨type, expr⟩, some slots => some (⟨type, expr.erase⟩ :: slots)
      | _, _ => none

/-- A successful list-reader run supplies exactly the inductive evidence that
the positional trees read to the resulting typed slots. -/
theorem TypedArgumentReads.of_readTypedArguments
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (trees : List Tree) (slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (read : readTypedArguments environment trees = some slots) :
    TypedArgumentReads environment trees slots := by
  induction trees generalizing slots with
  | nil =>
      simp [readTypedArguments] at read
      cases read
      exact .nil
  | cons tree trees ih =>
      cases headRead : NLisp.MacroContractPreservation.readTyped environment tree with
      | none => simp [readTypedArguments, headRead] at read
      | some headValue =>
          cases tailRead : readTypedArguments environment trees with
          | none => simp [readTypedArguments, headRead, tailRead] at read
          | some tailSlots =>
              cases headValue with
              | mk type expr =>
                  simp only [readTypedArguments, headRead, tailRead] at read
                  have slotsEq : (⟨type, expr.erase⟩ :: tailSlots) = slots :=
                    Option.some.inj read
                  cases slotsEq
                  exact .cons headRead rfl (ih tailSlots tailRead)

/-- Positional typed-read evidence can be recovered at any argument index.
This preserves the exact type and erased term of the corresponding contract
slot and is the list-level bridge needed to translate typed occurrence paths
back to the concrete C argument tree. -/
theorem TypedArgumentReads.get?_read
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (trees : List Tree)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term))
    (reads : TypedArgumentReads environment trees slots)
    (index : Nat) (tree : Tree) (type : NLisp.TypedExpansion.Ty)
    (term : NLisp.TypedExpansion.Term)
    (treeAt : trees.get? index = some tree)
    (slotAt : slots.get? index = some ⟨type, term⟩) :
    ∃ expr : NLisp.TypedExpansion.Expr Γ type,
      NLisp.MacroContractPreservation.readTyped environment tree =
        some ⟨type, expr⟩ ∧ expr.erase = term := by
  induction reads generalizing index tree type term with
  | nil => simp at treeAt
  | @cons head headType headTerm headExpr tailTrees tailSlots headRead
      headErase tailReads ih =>
      cases index with
      | zero =>
          simp only [List.get?_cons_zero] at treeAt slotAt
          cases treeAt
          cases slotAt
          exact ⟨headExpr, headRead, headErase⟩
      | succ index =>
          simp only [List.get?_cons_succ] at treeAt slotAt
          exact ih index tree type term treeAt slotAt

/-- If the selected erased contract slot is a variable, the selected concrete
argument's typed reader result is that same variable index. -/
theorem TypedArgumentReads.get?_variable_read
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (trees : List Tree)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term))
    (reads : TypedArgumentReads environment trees slots)
    (index : Nat) (tree : Tree) (type : NLisp.TypedExpansion.Ty)
    (variableIndex : Nat)
    (treeAt : trees.get? index = some tree)
    (slotAt : slots.get? index = some ⟨type, .var variableIndex⟩) :
    ∃ value : NLisp.TypedExpansion.Var Γ type,
      NLisp.MacroContractPreservation.readTyped environment tree =
        some ⟨type, .var value⟩ ∧ value.index = variableIndex := by
  obtain ⟨expr, read, erased⟩ := TypedArgumentReads.get?_read environment
    trees slots reads index tree type (.var variableIndex) treeAt slotAt
  cases expr with
  | var value =>
      simp only [NLisp.TypedExpansion.Expr.erase] at erased
      injection erased with indexEq
      exact ⟨value, read, indexEq⟩
  | bool value => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | int value => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | unit => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | floatBits value => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | str value => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | char value => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | builtin value => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | lam body => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | app function argument => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | ite condition yesBranch noBranch => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | nil => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | cons head tail => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | matchList scrutinee emptyBranch fullBranch =>
      simp [NLisp.TypedExpansion.Expr.erase] at erased
  | none => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | some value => simp [NLisp.TypedExpansion.Expr.erase] at erased
  | matchOption scrutinee noneBranch someBranch =>
      simp [NLisp.TypedExpansion.Expr.erase] at erased
  | fix body => simp [NLisp.TypedExpansion.Expr.erase] at erased

/-- The same typed read evidence after positional arguments have been placed
in the matcher's name-indexed hole table. -/
inductive TypedCaptureReads
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ) :
    List (String × Tree) → List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term) → Prop where
  | nil : TypedCaptureReads environment [] []
  | cons {name : String} {tree : Tree} {type : NLisp.TypedExpansion.Ty}
      {term : NLisp.TypedExpansion.Term} {expr : NLisp.TypedExpansion.Expr Γ type}
      {captures : List (String × Tree)} {slots : List (Σ type : NLisp.TypedExpansion.Ty,
        NLisp.TypedExpansion.Term)}
      (read : NLisp.MacroContractPreservation.readTyped environment tree =
        some ⟨type, expr⟩)
      (erase : expr.erase = term)
      (tail : TypedCaptureReads environment captures slots) :
      TypedCaptureReads environment ((name, tree) :: captures)
        (⟨type, term⟩ :: slots)

/-- A lookup that keeps the contract slot paired with the captured tree. Its
search order is exactly the production C hole lookup order. -/
def lookupTypedCaptureSlot (name : String) : List (String × Tree) →
    List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term) →
    Option (Tree × (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
  | [], _ => none
  | _, [] => none
  | (key, tree) :: captures, slot :: slots =>
      if name = key then some (tree, slot)
      else lookupTypedCaptureSlot name captures slots

/-- Variant of the aligned lookup that also reports the zero-based slot
position. -/
def lookupTypedCaptureSlotIndex (name : String) : List (String × Tree) →
    List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term) →
    Option (Nat × Tree × (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
  | [], _ => none
  | _, [] => none
  | (key, tree) :: captures, slot :: slots =>
      if name = key then some (0, tree, slot)
      else
        (fun found => (found.1 + 1, found.2.1, found.2.2)) <$>
          lookupTypedCaptureSlotIndex name captures slots

/-- The first zero-based position at which a parameter name occurs. This
mirrors `CMacroCopy.lookup` semantics even when parameter names repeat. -/
def firstParameterIndex (name : String) : List String → Option Nat
  | [] => none
  | key :: names =>
      if name = key then some 0
      else (firstParameterIndex name names).map Nat.succ

/-- A rule parameter's printed name paired with the de Bruijn variable at
the same position in the typed contract context. The tail constructor
requires a distinct head name, matching the unique-parameter restriction of
typed rule contracts and first-match lookup semantics. -/
inductive NamedParameterVar : (rows : List (String × NLisp.TypedExpansion.Ty)) →
    (name : String) → (type : NLisp.TypedExpansion.Ty) →
    NLisp.TypedExpansion.Var (List.map Prod.snd rows) type → Prop where
  | head (name : String) (type : NLisp.TypedExpansion.Ty)
      (tail : List (String × NLisp.TypedExpansion.Ty)) :
      NamedParameterVar ((name, type) :: tail) name type .zero
  | tail {headName name : String} {headType type : NLisp.TypedExpansion.Ty}
      {rows : List (String × NLisp.TypedExpansion.Ty)}
      {v : NLisp.TypedExpansion.Var (List.map Prod.snd rows) type}
      (different : name ≠ headName) (assignment : NamedParameterVar rows name type v) :
      NamedParameterVar ((headName, headType) :: rows) name type (.succ v)

/-- Convert the production first-occurrence index into the corresponding
typed de Bruijn variable. This is the source-name-to-variable bridge: earlier
duplicate names are excluded by the defining first-match equation. -/
theorem NamedParameterVar.of_firstParameterIndex
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (name : String) (index : Nat)
    (found : firstParameterIndex name (rows.map Prod.fst) = some index) :
    ∃ type, ∃ v : NLisp.TypedExpansion.Var (List.map Prod.snd rows) type,
      NamedParameterVar rows name type v ∧ v.index = index := by
  induction rows generalizing index with
  | nil => simp [firstParameterIndex] at found
  | cons row rows inductionHypothesis =>
      rcases row with ⟨headName, headType⟩
      by_cases same : name = headName
      · simp [firstParameterIndex, same] at found
        subst headName
        cases found
        exact ⟨headType, .zero, .head name headType rows, rfl⟩
      · cases tailResult : firstParameterIndex name (rows.map Prod.fst) with
        | none => simp [firstParameterIndex, same, tailResult] at found
        | some indexValue =>
            simp [firstParameterIndex, same, tailResult] at found
            cases found
            obtain ⟨type, v, assignment, indexEq⟩ :=
              inductionHypothesis indexValue tailResult
            refine ⟨type, .succ v, .tail (by simpa [same]) assignment, ?_⟩
            simp [NLisp.TypedExpansion.Var.index, indexEq]

/-- A typed name assignment determines the same first-match index used by
the syntax and capture lookups. This direction lets occurrence construction
derive the index from the checked row assignment instead of asking callers
to repeat it. -/
theorem NamedParameterVar.index_eq_firstParameterIndex
    {rows : List (String × NLisp.TypedExpansion.Ty)}
    {name : String} {type : NLisp.TypedExpansion.Ty}
    {v : NLisp.TypedExpansion.Var (List.map Prod.snd rows) type}
    (assignment : NamedParameterVar rows name type v) :
    firstParameterIndex name (rows.map Prod.fst) = some v.index := by
  induction assignment with
  | head name type tail =>
      change (if name = name then some 0 else _) = some 0
      simp
  | @tail headName name headType type rows v different assignment ih =>
      change (if name = headName then some 0 else
        (firstParameterIndex name (rows.map Prod.fst)).map Nat.succ) =
          some (NLisp.TypedExpansion.Var.index (.succ v))
      rw [if_neg different, ih]
      simp [NLisp.TypedExpansion.Var.index]

/-- A unique typed input row determines the de Bruijn variable for its name.
The row's type is carried by the membership witness, so the result specializes
to integer variables when the row type is integer. -/
theorem NamedParameterVar.of_typed_row_mem
    (rows : List (String × NLisp.TypedExpansion.Ty)) (name : String)
    (type : NLisp.TypedExpansion.Ty)
    (member : (name, type) ∈ rows)
    (rowsUnique : distinctKeys id (rows.map Prod.fst) = true) :
    ∃ v : NLisp.TypedExpansion.Var (List.map Prod.snd rows) type,
      NamedParameterVar rows name type v := by
  induction rows with
  | nil => simp at member
  | cons row rows inductionHypothesis =>
      rcases row with ⟨headName, headType⟩
      simp only [List.mem_cons] at member
      rcases member with headMember | tailMember
      · cases headMember
        exact ⟨.zero, .head name type rows⟩
      · have uniqueParts := rowsUnique
        simp only [distinctKeys, Bool.and_eq_true, List.all_eq_true] at uniqueParts
        have tailNameMember : name ∈ rows.map Prod.fst := by
          exact List.mem_map.mpr ⟨(name, type), tailMember, rfl⟩
        have headDoesNotRepeat := uniqueParts.1 name tailNameMember
        have nameDifferent : name ≠ headName := by
          intro same
          subst name
          simpa using headDoesNotRepeat
        obtain ⟨parameterVar, assignment⟩ :=
          inductionHypothesis tailMember uniqueParts.2
        exact ⟨.succ parameterVar, .tail nameDifferent assignment⟩

/-- Build the typed hole environment that interprets each rule parameter as
the corresponding variable in the ordered contract context. -/
def typedParameterEnvironment :
    (rows : List (String × NLisp.TypedExpansion.Ty)) →
      NLisp.MacroContractPreservation.TypedHoleEnvironment
        (List.map Prod.snd rows)
  | [] => []
  | (name, type) :: rows =>
      (name, ⟨type, .var .zero⟩) ::
        NLisp.MacroContractPreservation.liftTypedEnvironment
          (typedParameterEnvironment rows)

private theorem lookupTyped_liftEnvironment
    {a : NLisp.TypedExpansion.Ty}
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (name : String) :
    NLisp.MacroContractPreservation.lookupTyped name
        (NLisp.MacroContractPreservation.liftTypedEnvironment (a := a) environment) =
      (NLisp.MacroContractPreservation.lookupTyped name environment).map
        (fun value => ⟨value.1,
          value.2.rename (fun {t} (w : NLisp.TypedExpansion.Var Γ t) =>
            NLisp.TypedExpansion.Var.succ (u := a) w)⟩) := by
  induction environment with
  | nil => rfl
  | cons entry environment inductionHypothesis =>
      rcases entry with ⟨key, value⟩
      by_cases same : name = key
      · simp [NLisp.MacroContractPreservation.lookupTyped,
          NLisp.MacroContractPreservation.liftTypedEnvironment, same]
      · simp only [NLisp.MacroContractPreservation.lookupTyped, if_neg same,
          NLisp.MacroContractPreservation.liftTypedEnvironment]
        exact inductionHypothesis

/-- Under the generated typed parameter environment, lookup of a name
certified at a contract slot returns precisely that slot's typed variable. -/
theorem lookupTyped_typedParameterEnvironment
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (name : String) (type : NLisp.TypedExpansion.Ty)
    {v : NLisp.TypedExpansion.Var (List.map Prod.snd rows) type}
    (assignment : NamedParameterVar rows name type v) :
    NLisp.MacroContractPreservation.lookupTyped name
      (typedParameterEnvironment rows) = some ⟨type, .var v⟩ := by
  induction assignment with
  | @head name type rows => simp [typedParameterEnvironment,
      NLisp.MacroContractPreservation.lookupTyped]
  | @tail headName name headType type rows v different assignment ih =>
      simp only [typedParameterEnvironment, NLisp.MacroContractPreservation.lookupTyped,
        if_neg different]
      rw [lookupTyped_liftEnvironment (a := headType)]
      rw [ih]
      simp [NLisp.TypedExpansion.Expr.rename]

/-- A non-literal template atom certified as a rule parameter is read by the
typed template reader as the corresponding contract variable. The lexical
side conditions exclude names that `readTyped` intentionally parses as
booleans, unit, strings, characters, floats, or integers before hole lookup. -/
theorem readTyped_parameter_atom
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (name : String) (type : NLisp.TypedExpansion.Ty)
    {v : NLisp.TypedExpansion.Var (List.map Prod.snd rows) type}
    (assignment : NamedParameterVar rows name type v)
    (atom : NLisp.CMacroCopy.Atom) (atomName : atom.name = name)
    (notTrue : name ≠ "true") (notFalse : name ≠ "false")
    (notUnit : name ≠ "unit")
    (notString : ¬ name.startsWith "\"")
    (notCharacter : ¬ name.startsWith "#\\")
    (notFloat : ¬ NLisp.Lexical.floatLiteral name.toList)
    (notInteger : ¬ NLisp.Lexical.integerLiteral name.toList) :
    NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
      (.atom atom) = some ⟨type, .var v⟩ := by
  unfold NLisp.MacroContractPreservation.readTyped
  simp only [atomName, if_neg notTrue, if_neg notFalse, if_neg notUnit,
    if_neg notString, if_neg notCharacter, if_neg notFloat, if_neg notInteger]
  exact lookupTyped_typedParameterEnvironment rows name type assignment

inductive IntegerBinaryOperator where
  | add
  | sub
  | mul
  deriving DecidableEq

def IntegerBinaryOperator.symbol : IntegerBinaryOperator → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"

def IntegerBinaryOperator.build (operator : IntegerBinaryOperator)
    (left right : NLisp.TypedExpansion.Expr Γ .integer) :
    NLisp.TypedExpansion.Expr Γ .integer :=
  match operator with
  | .add => .app (.app (.builtin .add) left) right
  | .sub => .app (.app (.builtin .sub) left) right
  | .mul => .app (.app (.builtin .mul) left) right

/-- Compose two named parameter reads through any integer binary operator
implemented by the typed template reader. -/
theorem readTyped_parameter_integerBinary
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (operator : IntegerBinaryOperator)
    (head left right : NLisp.CMacroCopy.Atom)
    (headIsOperator : head.name = operator.symbol)
    {leftVar : NLisp.TypedExpansion.Var (List.map Prod.snd rows) .integer}
    {rightVar : NLisp.TypedExpansion.Var (List.map Prod.snd rows) .integer}
    (leftRead : NLisp.MacroContractPreservation.readTyped
      (typedParameterEnvironment rows) (.atom left) =
        some ⟨.integer, .var leftVar⟩)
    (rightRead : NLisp.MacroContractPreservation.readTyped
      (typedParameterEnvironment rows) (.atom right) =
        some ⟨.integer, .var rightVar⟩) :
    NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
      (.list [.atom head, .atom left, .atom right]) =
        some ⟨.integer, operator.build (.var leftVar) (.var rightVar)⟩ := by
  cases operator <;>
    simp [IntegerBinaryOperator.symbol, IntegerBinaryOperator.build,
      NLisp.MacroContractPreservation.readTyped, headIsOperator,
      leftRead, rightRead]

/-- Addition specialization retained for existing callers. -/
theorem readTyped_parameter_add
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (head left right : NLisp.CMacroCopy.Atom)
    (headIsPlus : head.name = "+")
    {leftVar : NLisp.TypedExpansion.Var (List.map Prod.snd rows) .integer}
    {rightVar : NLisp.TypedExpansion.Var (List.map Prod.snd rows) .integer}
    (leftRead : NLisp.MacroContractPreservation.readTyped
      (typedParameterEnvironment rows) (.atom left) =
        some ⟨.integer, .var leftVar⟩)
    (rightRead : NLisp.MacroContractPreservation.readTyped
      (typedParameterEnvironment rows) (.atom right) =
        some ⟨.integer, .var rightVar⟩) :
    NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
      (.list [.atom head, .atom left, .atom right]) =
        some ⟨.integer,
          .app (.app (.builtin .add) (.var leftVar)) (.var rightVar)⟩ := by
  simp [NLisp.MacroContractPreservation.readTyped, headIsPlus, leftRead, rightRead]

/-- Compose source-template reading, the production supported copier, and the
typed integer template evidence for a two-hole addition. If each captured
argument is the typed substitution image of its named parameter, the copied
tree reads as the source contract expression after substitution. -/
theorem twoHoleIntegerBinary_copy_matches_substitution
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (holes : NLisp.CMacroCopy.Holes)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ)
    (origin : Nat) (operator : IntegerBinaryOperator)
    (head leftAtom rightAtom : NLisp.CMacroCopy.Atom)
    (headIsOperator : head.name = operator.symbol)
    (leftName rightName : String)
    {leftVar rightVar : NLisp.TypedExpansion.Var
      (List.map Prod.snd rows) .integer}
    (leftAssignment : NamedParameterVar rows leftName .integer leftVar)
    (rightAssignment : NamedParameterVar rows rightName .integer rightVar)
    (leftAtomName : leftAtom.name = leftName)
    (rightAtomName : rightAtom.name = rightName)
    (leftNotTrue : leftName ≠ "true") (leftNotFalse : leftName ≠ "false")
    (leftNotUnit : leftName ≠ "unit")
    (leftNotString : ¬ leftName.startsWith "\"")
    (leftNotCharacter : ¬ leftName.startsWith "#\\")
    (leftNotFloat : ¬ NLisp.Lexical.floatLiteral leftName.toList)
    (leftNotInteger : ¬ NLisp.Lexical.integerLiteral leftName.toList)
    (rightNotTrue : rightName ≠ "true") (rightNotFalse : rightName ≠ "false")
    (rightNotUnit : rightName ≠ "unit")
    (rightNotString : ¬ rightName.startsWith "\"")
    (rightNotCharacter : ¬ rightName.startsWith "#\\")
    (rightNotFloat : ¬ NLisp.Lexical.floatLiteral rightName.toList)
    (rightNotInteger : ¬ NLisp.Lexical.integerLiteral rightName.toList)
    (leftCaptured rightCaptured : NLisp.CMacroCopy.Tree)
    (leftCapturedByName : NLisp.CMacroCopy.lookup leftName holes = some leftCaptured)
    (rightCapturedByName : NLisp.CMacroCopy.lookup rightName holes = some rightCaptured)
    (leftActual rightActual : NLisp.TypedExpansion.Expr Γ .integer)
    (leftCapturedRead : NLisp.MacroContractPreservation.readTyped environment
      leftCaptured = some ⟨.integer, leftActual⟩)
    (rightCapturedRead : NLisp.MacroContractPreservation.readTyped environment
      rightCaptured = some ⟨.integer, rightActual⟩)
    (leftImage : leftActual = substitution leftVar)
    (rightImage : rightActual = substitution rightVar) :
    NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
        (.list [.atom head, .atom leftAtom, .atom rightAtom]) =
          some ⟨.integer, operator.build (.var leftVar) (.var rightVar)⟩ ∧
      ∃ output,
        NLisp.MacroContractPreservation.supportedCopy holes origin
          (.list [.literal head, .hole leftName, .hole rightName]) = some output ∧
        NLisp.MacroContractPreservation.readTyped environment output =
          some ⟨.integer,
            NLisp.TypedExpansion.Expr.subst substitution
              (operator.build (.var leftVar) (.var rightVar) :
                NLisp.TypedExpansion.Expr (List.map Prod.snd rows) .integer)⟩ := by
  have leftSourceRead := readTyped_parameter_atom rows leftName .integer
    leftAssignment leftAtom leftAtomName leftNotTrue leftNotFalse leftNotUnit
    leftNotString leftNotCharacter leftNotFloat leftNotInteger
  have rightSourceRead := readTyped_parameter_atom rows rightName .integer
    rightAssignment rightAtom rightAtomName rightNotTrue rightNotFalse rightNotUnit
    rightNotString rightNotCharacter rightNotFloat rightNotInteger
  have sourceRead := readTyped_parameter_integerBinary rows operator head
    leftAtom rightAtom headIsOperator leftSourceRead rightSourceRead
  have typedEvidence :
      NLisp.MacroContractPreservation.TypedIntegerTemplateEvidence environment holes
        (.list [.literal head, .hole leftName, .hole rightName])
        (operator.build leftActual rightActual) := by
    cases operator with
    | add =>
        have headPlus : head.name = "+" := by
          simpa [IntegerBinaryOperator.symbol] using headIsOperator
        exact .add head (.hole leftName) (.hole rightName) leftActual rightActual
          headPlus
          (.hole leftName leftCaptured leftActual leftCapturedByName leftCapturedRead)
          (.hole rightName rightCaptured rightActual rightCapturedByName rightCapturedRead)
    | sub =>
        have headMinus : head.name = "-" := by
          simpa [IntegerBinaryOperator.symbol] using headIsOperator
        exact .sub head (.hole leftName) (.hole rightName) leftActual rightActual
          headMinus
          (.hole leftName leftCaptured leftActual leftCapturedByName leftCapturedRead)
          (.hole rightName rightCaptured rightActual rightCapturedByName rightCapturedRead)
    | mul =>
        have headTimes : head.name = "*" := by
          simpa [IntegerBinaryOperator.symbol] using headIsOperator
        exact .mul head (.hole leftName) (.hole rightName) leftActual rightActual
          headTimes
          (.hole leftName leftCaptured leftActual leftCapturedByName leftCapturedRead)
          (.hole rightName rightCaptured rightActual rightCapturedByName rightCapturedRead)
  obtain ⟨output, copy, outputRead⟩ :=
    typedEvidence.supportedCopy_readTyped origin
  have imageEq :
      operator.build leftActual rightActual =
        NLisp.TypedExpansion.Expr.subst substitution
          (operator.build (.var leftVar) (.var rightVar) :
            NLisp.TypedExpansion.Expr (List.map Prod.snd rows) .integer) := by
    cases operator <;>
      simp [IntegerBinaryOperator.build, NLisp.TypedExpansion.Expr.subst,
        leftImage, rightImage]
  exact ⟨sourceRead, output, copy, by rw [outputRead, imageEq]⟩

structure TypedIntegerParameterOccurrence
    (Γ : List NLisp.TypedExpansion.Ty)
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (holes : NLisp.CMacroCopy.Holes)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ) where
  atom : NLisp.CMacroCopy.Atom
  name : String
  varRef : NLisp.TypedExpansion.Var (List.map Prod.snd rows) .integer
  captured : NLisp.CMacroCopy.Tree
  actual : NLisp.TypedExpansion.Expr Γ .integer
  assignment : NamedParameterVar rows name .integer varRef
  atomName : atom.name = name
  notTrue : name ≠ "true"
  notFalse : name ≠ "false"
  notUnit : name ≠ "unit"
  notString : ¬ name.startsWith "\""
  notCharacter : ¬ name.startsWith "#\\"
  notFloat : ¬ NLisp.Lexical.floatLiteral name.toList
  notInteger : ¬ NLisp.Lexical.integerLiteral name.toList
  capturedByName : NLisp.CMacroCopy.lookup name holes = some captured
  capturedRead : NLisp.MacroContractPreservation.readTyped environment captured =
    some ⟨.integer, actual⟩
  image : actual.erase = (substitution varRef).erase

inductive IntegerTemplateSyntax : Type where
  | parameter (name : String)
  | add (head : NLisp.CMacroCopy.Atom) (headIsPlus : head.name = "+")
      (left right : IntegerTemplateSyntax)
  | sub (head : NLisp.CMacroCopy.Atom) (headIsSub : head.name = "-")
      (left right : IntegerTemplateSyntax)
  | mul (head : NLisp.CMacroCopy.Atom) (headIsMul : head.name = "*")
      (left right : IntegerTemplateSyntax)

/-- Parse the currently supported integer rule-body subset from the actual
copy tree. Every atom is a parameter leaf; lists must be binary `+`, `-`, or
`*` applications. Unsupported forms fail instead of being approximated. -/
def parseIntegerTemplateFuel : Nat → NLisp.CMacroCopy.Tree → Option IntegerTemplateSyntax
  | 0, _ => none
  | fuel + 1, .atom atom => some (.parameter atom.name)
  | fuel + 1, .list [.atom head, left, right] =>
      if headIsPlus : head.name = "+" then do
        let leftSyntax ← parseIntegerTemplateFuel fuel left
        let rightSyntax ← parseIntegerTemplateFuel fuel right
        pure (.add head headIsPlus leftSyntax rightSyntax)
      else if headIsSub : head.name = "-" then do
        let leftSyntax ← parseIntegerTemplateFuel fuel left
        let rightSyntax ← parseIntegerTemplateFuel fuel right
        pure (.sub head headIsSub leftSyntax rightSyntax)
      else if headIsMul : head.name = "*" then do
        let leftSyntax ← parseIntegerTemplateFuel fuel left
        let rightSyntax ← parseIntegerTemplateFuel fuel right
        pure (.mul head headIsMul leftSyntax rightSyntax)
      else none
  | fuel + 1, _ => none

def parseIntegerTemplate? (fuel : Nat) (tree : NLisp.CMacroCopy.Tree) :
    Option IntegerTemplateSyntax :=
  parseIntegerTemplateFuel fuel tree

/-- Parameter leaves of the supported integer template, in source order.
Repeated names are preserved because the production copier performs a lookup
at each occurrence. -/
def IntegerTemplateSyntax.parameterNames : IntegerTemplateSyntax → List String
  | .parameter name => [name]
  | .add _ _ left right => left.parameterNames ++ right.parameterNames
  | .sub _ _ left right => left.parameterNames ++ right.parameterNames
  | .mul _ _ left right => left.parameterNames ++ right.parameterNames

/-- Every leaf must name a declared input whose contract type is integer.
This is stricter than name membership alone: the integer syntax parser must
not turn a boolean or other typed parameter into an integer hole. -/
def IntegerTemplateSyntax.parametersAreIntegerInputs
    (info : TypedRuleContractInfo) (term : IntegerTemplateSyntax) : Bool :=
  term.parameterNames.all fun name =>
    info.parameterNames.contains name &&
      info.inputContracts.any (fun row => row.1 == name && row.2 == .integer) &&
        NLisp.Lexical.identifier name

/-- If a parsed integer template uses a leaf, its successful checked-rule
guard supplies an integer typed input row, and uniqueness turns that row into
the exact typed de Bruijn variable. This removes a caller-supplied
`NamedParameterVar` premise from the integer leaf bridge. -/
theorem IntegerTemplateSyntax.leaf_has_typed_integer_variable
    (info : TypedRuleContractInfo) (term : IntegerTemplateSyntax)
    (name : String)
    (guard : IntegerTemplateSyntax.parametersAreIntegerInputs info term = true)
    (occurs : name ∈ term.parameterNames) :
    ∃ parameterVar : NLisp.TypedExpansion.Var
        (List.map Prod.snd info.inputContracts) .integer,
      NamedParameterVar info.inputContracts name .integer parameterVar := by
  have everyLeaf := List.all_eq_true.mp guard name occurs
  simp only [Bool.and_eq_true] at everyLeaf
  obtain ⟨row, rowMember, rowMatches⟩ :=
    List.any_eq_true.mp everyLeaf.1.2
  simp only [Bool.and_eq_true] at rowMatches
  have rowEquals : row = (name, .integer) := by
    rcases row with ⟨rowName, rowType⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at rowMatches
    rcases rowMatches with ⟨nameEq, typeEq⟩
    cases nameEq
    cases typeEq
    rfl
  have typedRowMember : (name, .integer) ∈ info.inputContracts := by
    rw [← rowEquals]
    exact rowMember
  have rowsUnique :
      distinctKeys id (info.inputContracts.map Prod.fst) = true := by
    rw [info.inputContracts_aligned.1]
    exact info.parameterNamesUnique
  exact NamedParameterVar.of_typed_row_mem info.inputContracts name .integer
    typedRowMember rowsUnique

/-- Every leaf admitted by the checked integer-template guard is a source
identifier. This excludes special literals and reserved spellings before the
reader treats the canonical leaf atom as a parameter reference. -/
theorem IntegerTemplateSyntax.leaf_name_is_identifier
    (info : TypedRuleContractInfo) (term : IntegerTemplateSyntax)
    (name : String)
    (guard : IntegerTemplateSyntax.parametersAreIntegerInputs info term = true)
    (occurs : name ∈ term.parameterNames) :
    NLisp.Lexical.identifier name = true := by
  have everyLeaf := List.all_eq_true.mp guard name occurs
  simp only [Bool.and_eq_true] at everyLeaf
  exact everyLeaf.2

/-- Parse a checked typed rule's retained body and accept it only if its
result and every atom leaf have the integer type required by this grammar.
This keeps literals and unrelated identifiers from being silently treated
as holes. -/
def checkedIntegerTemplate? (fuel : Nat) (info : TypedRuleContractInfo) :
    Option IntegerTemplateSyntax :=
  match parseIntegerTemplate? fuel info.templateBody with
  | none => none
  | some parsedTemplate =>
      if info.outputType == .integer &&
          parsedTemplate.parametersAreIntegerInputs info then
        some parsedTemplate
      else none

/-- Successful checked extraction certifies that the parser recognized the
retained body, the output contract is integer, and every parameter leaf has a
declared integer input slot. -/
theorem checkedIntegerTemplate?_sound (fuel : Nat)
    (info : TypedRuleContractInfo) (parsedTemplate : IntegerTemplateSyntax)
    (extracted : checkedIntegerTemplate? fuel info = some parsedTemplate) :
    parseIntegerTemplate? fuel info.templateBody = some parsedTemplate ∧
      info.outputType = .integer ∧
        parsedTemplate.parametersAreIntegerInputs info = true := by
  unfold checkedIntegerTemplate? at extracted
  cases parsed : parseIntegerTemplate? fuel info.templateBody with
  | none => simp [parsed] at extracted
  | some parsedSyntax =>
      by_cases allDeclared :
          (info.outputType == .integer &&
            parsedSyntax.parametersAreIntegerInputs info) = true
      · simp [parsed, allDeclared] at extracted
        cases extracted
        simp only [Bool.and_eq_true] at allDeclared
        have outputIsInteger : info.outputType = .integer := by
          simpa using allDeclared.1
        exact ⟨rfl, outputIsInteger, allDeclared.2⟩
      · simp [parsed, allDeclared] at extracted

/-- Structural relation connecting parser output to the concrete Tree that it
recognizes. Parameter tokens may differ later when the source tree is rebuilt,
but their names and every binary operator node are preserved. -/
def integerSyntaxRepresentsTree : IntegerTemplateSyntax → NLisp.CMacroCopy.Tree → Prop
  | .parameter name, .atom atom => atom.name = name
  | .add head _ left right, .list [.atom actual, leftTree, rightTree] =>
      head = actual ∧ integerSyntaxRepresentsTree left leftTree ∧
        integerSyntaxRepresentsTree right rightTree
  | .sub head _ left right, .list [.atom actual, leftTree, rightTree] =>
      head = actual ∧ integerSyntaxRepresentsTree left leftTree ∧
        integerSyntaxRepresentsTree right rightTree
  | .mul head _ left right, .list [.atom actual, leftTree, rightTree] =>
      head = actual ∧ integerSyntaxRepresentsTree left leftTree ∧
        integerSyntaxRepresentsTree right rightTree
  | _, _ => False

theorem parseIntegerTemplateFuel_sound (fuel : Nat) (tree : NLisp.CMacroCopy.Tree)
    (term : IntegerTemplateSyntax)
    (parsed : parseIntegerTemplateFuel fuel tree = some term) :
    integerSyntaxRepresentsTree term tree := by
  induction fuel generalizing tree term with
  | zero => simp [parseIntegerTemplateFuel] at parsed
  | succ fuel inductionHypothesis =>
      cases tree with
      | atom atom =>
          simp [parseIntegerTemplateFuel] at parsed
          cases parsed
          simp [integerSyntaxRepresentsTree]
      | list children =>
          cases children with
          | nil => simp [parseIntegerTemplateFuel] at parsed
          | cons first rest =>
              cases first with
              | list nested => simp [parseIntegerTemplateFuel] at parsed
              | atom head =>
                  cases rest with
                  | nil => simp [parseIntegerTemplateFuel] at parsed
                  | cons left rest =>
                      cases rest with
                      | nil => simp [parseIntegerTemplateFuel] at parsed
                      | cons right tail =>
                          cases tail with
                          | cons extra tail => simp [parseIntegerTemplateFuel] at parsed
                          | nil =>
                              by_cases isPlus : head.name = "+"
                              · cases leftParsed : parseIntegerTemplateFuel fuel left with
                                | none => simp [parseIntegerTemplateFuel, isPlus, leftParsed] at parsed
                                | some leftTerm =>
                                    cases rightParsed : parseIntegerTemplateFuel fuel right with
                                    | none => simp [parseIntegerTemplateFuel, isPlus,
                                        leftParsed, rightParsed] at parsed
                                    | some rightTerm =>
                                        simp [parseIntegerTemplateFuel, isPlus,
                                          leftParsed, rightParsed] at parsed
                                        cases parsed
                                        exact ⟨rfl,
                                          inductionHypothesis left leftTerm leftParsed,
                                          inductionHypothesis right rightTerm rightParsed⟩
                              · by_cases isSub : head.name = "-"
                                · cases leftParsed : parseIntegerTemplateFuel fuel left with
                                  | none => simp [parseIntegerTemplateFuel, isPlus, isSub,
                                      leftParsed] at parsed
                                  | some leftTerm =>
                                      cases rightParsed : parseIntegerTemplateFuel fuel right with
                                      | none => simp [parseIntegerTemplateFuel, isPlus, isSub,
                                          leftParsed, rightParsed] at parsed
                                      | some rightTerm =>
                                          simp [parseIntegerTemplateFuel, isPlus, isSub,
                                            leftParsed, rightParsed] at parsed
                                          cases parsed
                                          exact ⟨rfl,
                                            inductionHypothesis left leftTerm leftParsed,
                                            inductionHypothesis right rightTerm rightParsed⟩
                                · by_cases isMul : head.name = "*"
                                  · cases leftParsed : parseIntegerTemplateFuel fuel left with
                                    | none => simp [parseIntegerTemplateFuel, isPlus, isSub,
                                        isMul, leftParsed] at parsed
                                    | some leftTerm =>
                                        cases rightParsed : parseIntegerTemplateFuel fuel right with
                                        | none => simp [parseIntegerTemplateFuel, isPlus,
                                            isSub, isMul, leftParsed, rightParsed] at parsed
                                        | some rightTerm =>
                                            simp [parseIntegerTemplateFuel, isPlus,
                                              isSub, isMul, leftParsed, rightParsed] at parsed
                                            cases parsed
                                            exact ⟨rfl,
                                              inductionHypothesis left leftTerm leftParsed,
                                              inductionHypothesis right rightTerm rightParsed⟩
                                  · simp [parseIntegerTemplateFuel, isPlus, isSub,
                                      isMul] at parsed

theorem parseIntegerTemplate?_sound (fuel : Nat) (tree : NLisp.CMacroCopy.Tree)
    (term : IntegerTemplateSyntax)
    (parsed : parseIntegerTemplate? fuel tree = some term) :
    integerSyntaxRepresentsTree term tree := by
  exact parseIntegerTemplateFuel_sound fuel tree term parsed

def integerSyntaxSourceTree
    (Γ : List NLisp.TypedExpansion.Ty)
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (holes : NLisp.CMacroCopy.Holes)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ)
    (resolve : String → TypedIntegerParameterOccurrence Γ rows environment holes substitution) :
    IntegerTemplateSyntax → NLisp.CMacroCopy.Tree
  | .parameter name => .atom (resolve name).atom
  | .add head _ left right => .list
      [.atom head, integerSyntaxSourceTree Γ rows environment holes substitution resolve left,
        integerSyntaxSourceTree Γ rows environment holes substitution resolve right]
  | .sub head _ left right => .list
      [.atom head, integerSyntaxSourceTree Γ rows environment holes substitution resolve left,
        integerSyntaxSourceTree Γ rows environment holes substitution resolve right]
  | .mul head _ left right => .list
      [.atom head, integerSyntaxSourceTree Γ rows environment holes substitution resolve left,
        integerSyntaxSourceTree Γ rows environment holes substitution resolve right]

def integerSyntaxSupportedTemplate : IntegerTemplateSyntax →
    NLisp.MacroContractPreservation.SupportedTemplate
  | .parameter name => .hole name
  | .add head _ left right => .list
      [.literal head, integerSyntaxSupportedTemplate left,
        integerSyntaxSupportedTemplate right]
  | .sub head _ left right => .list
      [.literal head, integerSyntaxSupportedTemplate left,
        integerSyntaxSupportedTemplate right]
  | .mul head _ left right => .list
      [.literal head, integerSyntaxSupportedTemplate left,
        integerSyntaxSupportedTemplate right]

def integerSyntaxSourceExpr
    (Γ : List NLisp.TypedExpansion.Ty)
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (holes : NLisp.CMacroCopy.Holes)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ)
    (resolve : String → TypedIntegerParameterOccurrence Γ rows environment holes substitution) :
    IntegerTemplateSyntax → NLisp.TypedExpansion.Expr (List.map Prod.snd rows) .integer
  | .parameter name => .var (resolve name).varRef
  | .add _ _ left right => .app (.app (.builtin .add)
      (integerSyntaxSourceExpr Γ rows environment holes substitution resolve left))
      (integerSyntaxSourceExpr Γ rows environment holes substitution resolve right)
  | .sub _ _ left right => .app (.app (.builtin .sub)
      (integerSyntaxSourceExpr Γ rows environment holes substitution resolve left))
      (integerSyntaxSourceExpr Γ rows environment holes substitution resolve right)
  | .mul _ _ left right => .app (.app (.builtin .mul)
      (integerSyntaxSourceExpr Γ rows environment holes substitution resolve left))
      (integerSyntaxSourceExpr Γ rows environment holes substitution resolve right)

def integerSyntaxTargetExpr
    (Γ : List NLisp.TypedExpansion.Ty)
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (holes : NLisp.CMacroCopy.Holes)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ)
    (resolve : String → TypedIntegerParameterOccurrence Γ rows environment holes substitution) :
    IntegerTemplateSyntax → NLisp.TypedExpansion.Expr Γ .integer
  | .parameter name => (resolve name).actual
  | .add _ _ left right => .app (.app (.builtin .add)
      (integerSyntaxTargetExpr Γ rows environment holes substitution resolve left))
      (integerSyntaxTargetExpr Γ rows environment holes substitution resolve right)
  | .sub _ _ left right => .app (.app (.builtin .sub)
      (integerSyntaxTargetExpr Γ rows environment holes substitution resolve left))
      (integerSyntaxTargetExpr Γ rows environment holes substitution resolve right)
  | .mul _ _ left right => .app (.app (.builtin .mul)
      (integerSyntaxTargetExpr Γ rows environment holes substitution resolve left))
      (integerSyntaxTargetExpr Γ rows environment holes substitution resolve right)

def integerSyntaxResolverMatches
    (resolve : String → TypedIntegerParameterOccurrence Γ rows environment holes substitution) :
    IntegerTemplateSyntax → Prop
  | .parameter name => (resolve name).name = name
  | .add _ _ left right =>
      integerSyntaxResolverMatches resolve left ∧ integerSyntaxResolverMatches resolve right
  | .sub _ _ left right =>
      integerSyntaxResolverMatches resolve left ∧ integerSyntaxResolverMatches resolve right
  | .mul _ _ left right =>
      integerSyntaxResolverMatches resolve left ∧ integerSyntaxResolverMatches resolve right

private theorem mem_append_cases {α : Type} (left right : List α)
    {item : α} (member : item ∈ left ++ right) : item ∈ left ∨ item ∈ right := by
  induction left with
  | nil => simp at member; exact Or.inr member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons] at member ⊢
      rcases member with headEq | tailMember
      · exact Or.inl (Or.inl headEq)
      · rcases ih tailMember with leftMember | rightMember
        · exact Or.inl (Or.inr leftMember)
        · exact Or.inr rightMember

theorem integerSyntaxResolverMatches_name_of_mem
    (resolve : String → TypedIntegerParameterOccurrence Γ rows environment holes substitution)
    (term : IntegerTemplateSyntax)
    (resolverMatches : integerSyntaxResolverMatches resolve term)
    (name : String) (member : name ∈ term.parameterNames) :
    (resolve name).name = name := by
  induction term generalizing name with
  | parameter parameterName =>
      simp [IntegerTemplateSyntax.parameterNames] at member
      subst name
      exact resolverMatches
  | add head isPlus left right leftIH rightIH =>
      rcases resolverMatches with ⟨leftMatches, rightMatches⟩
      change name ∈ left.parameterNames ++ right.parameterNames at member
      rcases mem_append_cases _ _ member with leftMember | rightMember
      · exact leftIH leftMatches name leftMember
      · exact rightIH rightMatches name rightMember
  | sub head isMinus left right leftIH rightIH =>
      rcases resolverMatches with ⟨leftMatches, rightMatches⟩
      change name ∈ left.parameterNames ++ right.parameterNames at member
      rcases mem_append_cases _ _ member with leftMember | rightMember
      · exact leftIH leftMatches name leftMember
      · exact rightIH rightMatches name rightMember
  | mul head isTimes left right leftIH rightIH =>
      rcases resolverMatches with ⟨leftMatches, rightMatches⟩
      change name ∈ left.parameterNames ++ right.parameterNames at member
      rcases mem_append_cases _ _ member with leftMember | rightMember
      · exact leftIH leftMatches name leftMember
      · exact rightIH rightMatches name rightMember

/-- Lookup in a finite table of already-constructed typed parameter
occurrences. Repeated parameter names intentionally share the first table
entry, matching the production name lookup order. -/
def lookupIntegerParameterOccurrence
    (name : String)
    (entries : List (String × TypedIntegerParameterOccurrence
      Γ rows environment holes substitution)) :
    Option (TypedIntegerParameterOccurrence Γ rows environment holes substitution) :=
  match entries with
  | [] => none
  | (key, occurrence) :: tail =>
      if name = key then some occurrence else lookupIntegerParameterOccurrence name tail

/-- Turn a finite occurrence table into the total resolver expected by the
induction theorem. The fallback is used only for names absent from the table;
coverage evidence below ensures it is never selected at a parameter leaf. -/
def integerOccurrenceTableResolver
    (fallback : TypedIntegerParameterOccurrence Γ rows environment holes substitution)
    (entries : List (String × TypedIntegerParameterOccurrence
      Γ rows environment holes substitution)) :
    String → TypedIntegerParameterOccurrence Γ rows environment holes substitution :=
  fun name => (lookupIntegerParameterOccurrence name entries).getD fallback

/-- Every parameter leaf in a syntax tree has a matching occurrence in the
finite table. This is structural coverage, so unrelated names need no fake
default evidence. -/
def integerSyntaxEntriesMatch
    (entries : List (String × TypedIntegerParameterOccurrence
      Γ rows environment holes substitution)) : IntegerTemplateSyntax → Prop
  | .parameter name => ∃ occurrence,
      lookupIntegerParameterOccurrence name entries = some occurrence ∧
        occurrence.name = name
  | .add _ _ left right =>
      integerSyntaxEntriesMatch entries left ∧ integerSyntaxEntriesMatch entries right
  | .sub _ _ left right =>
      integerSyntaxEntriesMatch entries left ∧ integerSyntaxEntriesMatch entries right
  | .mul _ _ left right =>
      integerSyntaxEntriesMatch entries left ∧ integerSyntaxEntriesMatch entries right

theorem IntegerTemplateSyntax.entries_imply_resolver_matches
    (fallback : TypedIntegerParameterOccurrence Γ rows environment holes substitution)
    (entries : List (String × TypedIntegerParameterOccurrence
      Γ rows environment holes substitution))
    (term : IntegerTemplateSyntax)
    (entriesMatch : integerSyntaxEntriesMatch entries term) :
    integerSyntaxResolverMatches (integerOccurrenceTableResolver fallback entries) term := by
  induction term with
  | parameter name =>
      rcases entriesMatch with ⟨occurrence, found, occurrenceName⟩
      simp [integerSyntaxResolverMatches, integerOccurrenceTableResolver, found,
        occurrenceName]
  | add head headIsPlus left right leftIH rightIH =>
      rcases entriesMatch with ⟨leftMatch, rightMatch⟩
      exact ⟨leftIH leftMatch, rightIH rightMatch⟩
  | sub head headIsSub left right leftIH rightIH =>
      rcases entriesMatch with ⟨leftMatch, rightMatch⟩
      exact ⟨leftIH leftMatch, rightIH rightMatch⟩
  | mul head headIsMul left right leftIH rightIH =>
      rcases entriesMatch with ⟨leftMatch, rightMatch⟩
      exact ⟨leftIH leftMatch, rightIH rightMatch⟩

theorem IntegerTemplateSyntax.entries_match_implies_nonempty
    (entries : List (String × TypedIntegerParameterOccurrence
      Γ rows environment holes substitution))
    (term : IntegerTemplateSyntax)
    (entriesMatch : integerSyntaxEntriesMatch entries term) : entries ≠ [] := by
  induction term with
  | parameter name =>
      rcases entriesMatch with ⟨occurrence, found, _⟩
      cases entries with
      | nil => simp [lookupIntegerParameterOccurrence] at found
      | cons entry tail => simp
  | add head headIsPlus left right leftIH rightIH =>
      exact leftIH entriesMatch.1
  | sub head headIsSub left right leftIH rightIH =>
      exact leftIH entriesMatch.1
  | mul head headIsMul left right leftIH rightIH =>
      exact leftIH entriesMatch.1

/-- Choose the first table entry as a total-resolver fallback. Structural
coverage of any integer syntax tree guarantees that the table is nonempty. -/
def integerOccurrenceTableResolverOfNonempty
    (entries : List (String × TypedIntegerParameterOccurrence
      Γ rows environment holes substitution))
    (nonempty : entries ≠ []) :
    String → TypedIntegerParameterOccurrence Γ rows environment holes substitution :=
  match entries with
  | [] => False.elim (nonempty rfl)
  | (_, fallback) :: _ => integerOccurrenceTableResolver fallback entries

theorem IntegerTemplateSyntax.entries_imply_table_resolver_matches
    (entries : List (String × TypedIntegerParameterOccurrence
      Γ rows environment holes substitution))
    (term : IntegerTemplateSyntax)
    (entriesMatch : integerSyntaxEntriesMatch entries term) :
    integerSyntaxResolverMatches (integerOccurrenceTableResolverOfNonempty entries
      (IntegerTemplateSyntax.entries_match_implies_nonempty entries term entriesMatch)) term := by
  cases entries with
  | nil =>
      exact False.elim (IntegerTemplateSyntax.entries_match_implies_nonempty
        [] term entriesMatch rfl)
  | cons entry tail =>
      rcases entry with ⟨key, fallback⟩
      simpa [integerOccurrenceTableResolverOfNonempty] using
        IntegerTemplateSyntax.entries_imply_resolver_matches fallback
          ((key, fallback) :: tail) term entriesMatch

theorem IntegerTemplateSyntax.source_typed_template_substitution
    (Γ : List NLisp.TypedExpansion.Ty)
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (holes : NLisp.CMacroCopy.Holes)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ)
    (resolve : String → TypedIntegerParameterOccurrence Γ rows environment holes substitution)
    (term : IntegerTemplateSyntax)
    (resolveMatches : integerSyntaxResolverMatches resolve term) :
    NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
        (integerSyntaxSourceTree Γ rows environment holes substitution resolve term) =
          some ⟨.integer,
            integerSyntaxSourceExpr Γ rows environment holes substitution resolve term⟩ ∧
      Nonempty (NLisp.MacroContractPreservation.TypedIntegerTemplateEvidence environment holes
        (integerSyntaxSupportedTemplate term)
        (integerSyntaxTargetExpr Γ rows environment holes substitution resolve term)) ∧
      (integerSyntaxTargetExpr Γ rows environment holes substitution resolve term).erase =
        (NLisp.TypedExpansion.Expr.subst substitution
          (integerSyntaxSourceExpr Γ rows environment holes substitution resolve term)).erase := by
  induction term with
  | parameter name =>
      let occurrence := resolve name
      have occurrenceName : occurrence.name = name := resolveMatches
      have sourceRead := readTyped_parameter_atom rows occurrence.name .integer
        occurrence.assignment occurrence.atom occurrence.atomName occurrence.notTrue
        occurrence.notFalse occurrence.notUnit occurrence.notString occurrence.notCharacter
        occurrence.notFloat occurrence.notInteger
      have capturedByName : NLisp.CMacroCopy.lookup occurrence.name holes =
          some occurrence.captured := occurrence.capturedByName
      have resolvedSourceRead :
          NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
            (.atom occurrence.atom) = some ⟨.integer, .var occurrence.varRef⟩ := sourceRead
      exact ⟨resolvedSourceRead,
        ⟨.hole name occurrence.captured occurrence.actual
          (by rw [← occurrenceName]; exact capturedByName)
          occurrence.capturedRead⟩,
        by
          change occurrence.actual.erase = (substitution occurrence.varRef).erase
          exact occurrence.image⟩
  | add head headIsPlus left right leftIH rightIH =>
      rcases resolveMatches with ⟨leftMatches, rightMatches⟩
      have leftIH := leftIH leftMatches
      have rightIH := rightIH rightMatches
      rcases leftIH with ⟨leftRead, leftEvidence, leftImage⟩
      rcases rightIH with ⟨rightRead, rightEvidence, rightImage⟩
      let leftEvidence := Classical.choice leftEvidence
      let rightEvidence := Classical.choice rightEvidence
      have sourceRead :
          NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
            (integerSyntaxSourceTree Γ rows environment holes substitution resolve
              (.add head headIsPlus left right)) =
          some ⟨.integer, integerSyntaxSourceExpr Γ rows environment holes substitution resolve
            (.add head headIsPlus left right)⟩ := by
        simp [integerSyntaxSourceTree, integerSyntaxSourceExpr,
          NLisp.MacroContractPreservation.readTyped, headIsPlus, leftRead, rightRead]
      have targetEvidence := NLisp.MacroContractPreservation.TypedIntegerTemplateEvidence.add
        head _ _ _ _ headIsPlus leftEvidence rightEvidence
      exact ⟨sourceRead, ⟨targetEvidence⟩,
        by simp [integerSyntaxTargetExpr, integerSyntaxSourceExpr,
          NLisp.TypedExpansion.Expr.subst, NLisp.TypedExpansion.Expr.erase,
          leftImage, rightImage]⟩
  | sub head headIsSub left right leftIH rightIH =>
      rcases resolveMatches with ⟨leftMatches, rightMatches⟩
      have leftIH := leftIH leftMatches
      have rightIH := rightIH rightMatches
      rcases leftIH with ⟨leftRead, leftEvidence, leftImage⟩
      rcases rightIH with ⟨rightRead, rightEvidence, rightImage⟩
      let leftEvidence := Classical.choice leftEvidence
      let rightEvidence := Classical.choice rightEvidence
      have notPlus : head.name ≠ "+" := by rw [headIsSub]; decide
      have sourceRead :
          NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
            (integerSyntaxSourceTree Γ rows environment holes substitution resolve
              (.sub head headIsSub left right)) =
          some ⟨.integer, integerSyntaxSourceExpr Γ rows environment holes substitution resolve
            (.sub head headIsSub left right)⟩ := by
        simp [integerSyntaxSourceTree, integerSyntaxSourceExpr,
          NLisp.MacroContractPreservation.readTyped, notPlus, headIsSub,
          leftRead, rightRead]
      have targetEvidence := NLisp.MacroContractPreservation.TypedIntegerTemplateEvidence.sub
        head _ _ _ _ headIsSub leftEvidence rightEvidence
      exact ⟨sourceRead, ⟨targetEvidence⟩,
        by simp [integerSyntaxTargetExpr, integerSyntaxSourceExpr,
          NLisp.TypedExpansion.Expr.subst, NLisp.TypedExpansion.Expr.erase,
          leftImage, rightImage]⟩
  | mul head headIsMul left right leftIH rightIH =>
      rcases resolveMatches with ⟨leftMatches, rightMatches⟩
      have leftIH := leftIH leftMatches
      have rightIH := rightIH rightMatches
      rcases leftIH with ⟨leftRead, leftEvidence, leftImage⟩
      rcases rightIH with ⟨rightRead, rightEvidence, rightImage⟩
      let leftEvidence := Classical.choice leftEvidence
      let rightEvidence := Classical.choice rightEvidence
      have notPlus : head.name ≠ "+" := by rw [headIsMul]; decide
      have notSub : head.name ≠ "-" := by rw [headIsMul]; decide
      have sourceRead :
          NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
            (integerSyntaxSourceTree Γ rows environment holes substitution resolve
              (.mul head headIsMul left right)) =
          some ⟨.integer, integerSyntaxSourceExpr Γ rows environment holes substitution resolve
            (.mul head headIsMul left right)⟩ := by
        simp [integerSyntaxSourceTree, integerSyntaxSourceExpr,
          NLisp.MacroContractPreservation.readTyped, notPlus, notSub, headIsMul,
          leftRead, rightRead]
      have targetEvidence := NLisp.MacroContractPreservation.TypedIntegerTemplateEvidence.mul
        head _ _ _ _ headIsMul leftEvidence rightEvidence
      exact ⟨sourceRead, ⟨targetEvidence⟩,
        by simp [integerSyntaxTargetExpr, integerSyntaxSourceExpr,
          NLisp.TypedExpansion.Expr.subst, NLisp.TypedExpansion.Expr.erase,
          leftImage, rightImage]⟩

theorem IntegerTemplateSyntax.copy_substitutes
    (Γ : List NLisp.TypedExpansion.Ty)
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (holes : NLisp.CMacroCopy.Holes)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ)
    (resolve : String → TypedIntegerParameterOccurrence Γ rows environment holes substitution)
    (term : IntegerTemplateSyntax)
    (resolveMatches : integerSyntaxResolverMatches resolve term) (origin : Nat) :
    NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
        (integerSyntaxSourceTree Γ rows environment holes substitution resolve term) =
          some ⟨.integer,
            integerSyntaxSourceExpr Γ rows environment holes substitution resolve term⟩ ∧
      ∃ output,
        NLisp.MacroContractPreservation.supportedCopy holes origin
          (integerSyntaxSupportedTemplate term) =
            some output ∧
        NLisp.MacroContractPreservation.readTyped environment output =
          some ⟨.integer,
            integerSyntaxTargetExpr Γ rows environment holes substitution resolve term⟩ ∧
        (integerSyntaxTargetExpr Γ rows environment holes substitution resolve term).erase =
          (NLisp.TypedExpansion.Expr.subst substitution
            (integerSyntaxSourceExpr Γ rows environment holes substitution resolve term)).erase := by
  obtain ⟨sourceRead, targetEvidence, substitutionEq⟩ :=
    IntegerTemplateSyntax.source_typed_template_substitution
      Γ rows environment holes substitution resolve term resolveMatches
  obtain ⟨targetEvidence⟩ := targetEvidence
  obtain ⟨output, copied, outputRead⟩ := targetEvidence.supportedCopy_readTyped origin
  exact ⟨sourceRead, output, copied, outputRead, substitutionEq⟩

/-- A nested `(+ (* x y) z)` template transports through production copying
and typed substitution. The three parameter occurrences may share names; each
occurrence carries the exact first-match typed assignment and capture evidence. -/
theorem nestedAddMulThreeHole_copy_matches_substitution
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (holes : NLisp.CMacroCopy.Holes)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ)
    (origin : Nat)
    (plusHead timesHead : NLisp.CMacroCopy.Atom)
    (plusIsPlus : plusHead.name = "+")
    (timesIsMul : timesHead.name = "*")
    (left middle right : TypedIntegerParameterOccurrence
      Γ rows environment holes substitution) :
    NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
        (.list [.atom plusHead,
          .list [.atom timesHead, .atom left.atom, .atom middle.atom],
          .atom right.atom]) =
          some ⟨.integer,
            .app (.app (.builtin .add)
              (.app (.app (.builtin .mul) (.var left.varRef)) (.var middle.varRef)))
              (.var right.varRef)⟩ ∧
      ∃ output,
        NLisp.MacroContractPreservation.supportedCopy holes origin
          (.list [.literal plusHead,
            .list [.literal timesHead, .hole left.name, .hole middle.name],
            .hole right.name]) = some output ∧
        NLisp.MacroContractPreservation.readTyped environment output =
          some ⟨.integer,
            (.app (.app (.builtin .add)
              (.app (.app (.builtin .mul) left.actual) middle.actual)) right.actual)⟩ ∧
        (((.app (.app (.builtin .add)
          (.app (.app (.builtin .mul) left.actual) middle.actual)) right.actual) :
            NLisp.TypedExpansion.Expr Γ .integer).erase) =
          (NLisp.TypedExpansion.Expr.subst substitution
            ((.app (.app (.builtin .add)
              (.app (.app (.builtin .mul) (.var left.varRef))
                (.var middle.varRef))) (.var right.varRef)) :
              NLisp.TypedExpansion.Expr (List.map Prod.snd rows) .integer)).erase := by
  have leftSourceRead := readTyped_parameter_atom rows left.name .integer
    left.assignment left.atom left.atomName left.notTrue left.notFalse left.notUnit
    left.notString left.notCharacter left.notFloat left.notInteger
  have middleSourceRead := readTyped_parameter_atom rows middle.name .integer
    middle.assignment middle.atom middle.atomName middle.notTrue middle.notFalse
    middle.notUnit middle.notString middle.notCharacter middle.notFloat middle.notInteger
  have rightSourceRead := readTyped_parameter_atom rows right.name .integer
    right.assignment right.atom right.atomName right.notTrue right.notFalse right.notUnit
    right.notString right.notCharacter right.notFloat right.notInteger
  have innerSourceRead := readTyped_parameter_integerBinary rows .mul timesHead
    left.atom middle.atom (by simpa [IntegerBinaryOperator.symbol] using timesIsMul)
    leftSourceRead middleSourceRead
  have sourceRead :
      NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment rows)
        (.list [.atom plusHead,
          .list [.atom timesHead, .atom left.atom, .atom middle.atom],
          .atom right.atom]) =
        some ⟨.integer,
          .app (.app (.builtin .add)
            (.app (.app (.builtin .mul) (.var left.varRef))
              (.var middle.varRef))) (.var right.varRef)⟩ := by
    simp [NLisp.MacroContractPreservation.readTyped, plusIsPlus,
      IntegerBinaryOperator.build, innerSourceRead, rightSourceRead]
  have innerEvidence :
      NLisp.MacroContractPreservation.TypedIntegerTemplateEvidence environment holes
        (.list [.literal timesHead, .hole left.name, .hole middle.name])
        (.app (.app (.builtin .mul) left.actual) middle.actual) := by
    exact .mul timesHead (.hole left.name) (.hole middle.name)
      left.actual middle.actual timesIsMul
      (.hole left.name left.captured left.actual left.capturedByName left.capturedRead)
      (.hole middle.name middle.captured middle.actual middle.capturedByName
        middle.capturedRead)
  have templateEvidence :
      NLisp.MacroContractPreservation.TypedIntegerTemplateEvidence environment holes
        (.list [.literal plusHead,
          .list [.literal timesHead, .hole left.name, .hole middle.name],
          .hole right.name])
        (.app (.app (.builtin .add)
          (.app (.app (.builtin .mul) left.actual) middle.actual)) right.actual) := by
    exact .add plusHead
      (.list [.literal timesHead, .hole left.name, .hole middle.name])
      (.hole right.name)
      (.app (.app (.builtin .mul) left.actual) middle.actual) right.actual
      plusIsPlus innerEvidence
      (.hole right.name right.captured right.actual right.capturedByName right.capturedRead)
  obtain ⟨output, copied, outputRead⟩ :=
    templateEvidence.supportedCopy_readTyped origin
  have substitutionEq :
      (((.app (.app (.builtin .add)
        (.app (.app (.builtin .mul) left.actual) middle.actual)) right.actual) :
          NLisp.TypedExpansion.Expr Γ .integer).erase) =
        (NLisp.TypedExpansion.Expr.subst substitution
          ((.app (.app (.builtin .add)
            (.app (.app (.builtin .mul) (.var left.varRef))
              (.var middle.varRef))) (.var right.varRef)) :
            NLisp.TypedExpansion.Expr (List.map Prod.snd rows) .integer)).erase := by
    simp [NLisp.TypedExpansion.Expr.subst, NLisp.TypedExpansion.Expr.erase,
      left.image, middle.image, right.image]
  exact ⟨sourceRead, output, copied, outputRead, substitutionEq⟩

/-- Specialize named atom reading to the parameter rows retained by a checked
typed rule. `TypedRuleContractInfo.inputContracts_aligned` proves that these
same rows supply both the syntax parameter order and contract context types. -/
theorem readTyped_typedRuleParameter
    (info : TypedRuleContractInfo) (name : String)
    (type : NLisp.TypedExpansion.Ty)
    {v : NLisp.TypedExpansion.Var (List.map Prod.snd info.inputContracts) type}
    (assignment : NamedParameterVar info.inputContracts name type v)
    (atom : NLisp.CMacroCopy.Atom) (atomName : atom.name = name)
    (notTrue : name ≠ "true") (notFalse : name ≠ "false")
    (notUnit : name ≠ "unit")
    (notString : ¬ name.startsWith "\"")
    (notCharacter : ¬ name.startsWith "#\\")
    (notFloat : ¬ NLisp.Lexical.floatLiteral name.toList)
    (notInteger : ¬ NLisp.Lexical.integerLiteral name.toList) :
    NLisp.MacroContractPreservation.readTyped
      (typedParameterEnvironment info.inputContracts) (.atom atom) =
        some ⟨type, .var v⟩ := by
  exact readTyped_parameter_atom info.inputContracts name type assignment atom atomName
    notTrue notFalse notUnit notString notCharacter notFloat notInteger

/-- A first-match position in a checked rule's parameter list determines the
typed variable read from that named template atom. Input-row alignment comes
from the retained typed rule AST, and the de Bruijn variable is constructed
from the positional index rather than supplied by the caller. -/
theorem readTyped_typedRuleParameter_atIndex
    (info : TypedRuleContractInfo) (name : String) (index : Nat)
    (nameIndex : firstParameterIndex name info.parameterNames = some index)
    (atom : NLisp.CMacroCopy.Atom) (atomName : atom.name = name)
    (notTrue : name ≠ "true") (notFalse : name ≠ "false")
    (notUnit : name ≠ "unit")
    (notString : ¬ name.startsWith "\"")
    (notCharacter : ¬ name.startsWith "#\\")
    (notFloat : ¬ NLisp.Lexical.floatLiteral name.toList)
    (notInteger : ¬ NLisp.Lexical.integerLiteral name.toList) :
    ∃ type, ∃ v : NLisp.TypedExpansion.Var
        (List.map Prod.snd info.inputContracts) type,
      v.index = index ∧
        NLisp.MacroContractPreservation.readTyped
          (typedParameterEnvironment info.inputContracts) (.atom atom) =
            some ⟨type, .var v⟩ := by
  have rowsNameIndex :
      firstParameterIndex name (info.inputContracts.map Prod.fst) = some index := by
    rw [info.inputContracts_aligned.1]
    exact nameIndex
  obtain ⟨type, v, assignment, indexEq⟩ :=
    NamedParameterVar.of_firstParameterIndex info.inputContracts name index rowsNameIndex
  refine ⟨type, v, indexEq, ?_⟩
  exact readTyped_typedRuleParameter info name type assignment atom atomName
    notTrue notFalse notUnit notString notCharacter notFloat notInteger

/-- The index returned by aligned capture lookup is the first occurrence of
the requested name in the capture-key list. Duplicate names therefore map to
their first slot, matching production `CMacroCopy.lookup`. -/
theorem lookupTypedCaptureSlotIndex_firstParameterIndex
    (name : String) (captures : List (String × Tree))
    (slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (index : Nat) (tree : Tree)
    (slot : Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term)
    (found : lookupTypedCaptureSlotIndex name captures slots =
      some (index, tree, slot)) :
    firstParameterIndex name (captures.map Prod.fst) = some index := by
  induction captures generalizing slots index tree slot with
  | nil => simp [lookupTypedCaptureSlotIndex] at found
  | cons entry captures inductionHypothesis =>
      cases slots with
      | nil => simp [lookupTypedCaptureSlotIndex] at found
      | cons headSlot slots =>
          rcases entry with ⟨key, captured⟩
          by_cases same : name = key
          · simp [lookupTypedCaptureSlotIndex, firstParameterIndex, same] at found
            cases found
            simp [firstParameterIndex, same]
            omega
          · cases tailFound : lookupTypedCaptureSlotIndex name captures slots with
            | none => simp [lookupTypedCaptureSlotIndex, same, tailFound] at found
            | some tailResult =>
                rcases tailResult with ⟨tailIndex, tailTree, tailSlot⟩
                simp [lookupTypedCaptureSlotIndex, same, tailFound] at found
                cases found
                have tailIndexCorrect := inductionHypothesis slots tailIndex
                  tailTree tailSlot tailFound
                simp [firstParameterIndex, same, tailIndexCorrect]
                omega

/-- A successful production hole lookup on a typed capture table retrieves
the same positional typed read and erased replacement term. -/
theorem TypedCaptureReads.lookup_typed_capture_slot
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (captures : List (String × Tree))
    (slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (name : String) (tree : Tree)
    (found : NLisp.CMacroCopy.lookup name captures = some tree) :
    ∃ slot, lookupTypedCaptureSlot name captures slots = some (tree, slot) ∧
      ∃ expr, NLisp.MacroContractPreservation.readTyped environment tree =
        some ⟨slot.1, expr⟩ ∧ expr.erase = slot.2 := by
  induction reads generalizing name tree with
  | nil => simp [NLisp.CMacroCopy.lookup] at found
  | @cons key captured type term expr captures slots read erase tail inductionHypothesis =>
      by_cases same : name = key
      · simp [NLisp.CMacroCopy.lookup, same] at found
        cases found
        refine ⟨⟨type, term⟩, ?_, expr, read, erase⟩
        simp [lookupTypedCaptureSlot, same]
      · have tailFound : NLisp.CMacroCopy.lookup name captures = some tree := by
          simpa [NLisp.CMacroCopy.lookup, same] using found
        obtain ⟨slot, slotFound, typed⟩ := inductionHypothesis name tree tailFound
        rcases typed with ⟨typedExpr, typedRead, typedErase⟩
        refine ⟨slot, ?_, typedExpr, typedRead, typedErase⟩
        simp [lookupTypedCaptureSlot, same, slotFound]

/-- The typed capture lookup reports the position in the contract slot list;
this is the index later used to connect a printed hole name to a typed
argument variable. -/
theorem TypedCaptureReads.lookup_typed_capture_slot_index
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (captures : List (String × Tree))
    (slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (name : String) (tree : Tree)
    (found : NLisp.CMacroCopy.lookup name captures = some tree) :
    ∃ index slot,
      lookupTypedCaptureSlotIndex name captures slots =
        some (index, tree, slot) ∧
      index < captures.length ∧
      slots.get? index = some slot ∧
      ∃ expr, NLisp.MacroContractPreservation.readTyped environment tree =
        some ⟨slot.1, expr⟩ ∧ expr.erase = slot.2 := by
  induction reads generalizing name tree with
  | nil => simp [NLisp.CMacroCopy.lookup] at found
  | @cons key captured type term expr captures slots read erase tail inductionHypothesis =>
      by_cases same : name = key
      · simp [NLisp.CMacroCopy.lookup, same] at found
        cases found
        refine ⟨0, ⟨type, term⟩, ?_, ?_, ?_, expr, read, erase⟩
        · simp [lookupTypedCaptureSlotIndex, same]
        · simp
        · simp
      · have tailFound : NLisp.CMacroCopy.lookup name captures = some tree := by
          simpa [NLisp.CMacroCopy.lookup, same] using found
        obtain ⟨index, slot, slotFound, inRange, slotAtIndex, typed⟩ :=
          inductionHypothesis name tree tailFound
        rcases typed with ⟨typedExpr, typedRead, typedErase⟩
        refine ⟨index + 1, slot, ?_, ?_, ?_, typedExpr, typedRead, typedErase⟩
        · simp [lookupTypedCaptureSlotIndex, same, slotFound]
        · simp only [List.length_cons]
          omega
        · simpa only [List.get?_cons_succ] using slotAtIndex

/-- Erase a typed substitution into an ordered list of `(type, term)` slots.
The head slot is the substitution image of `Var.zero`; later slots recurse
through `Var.succ`. -/
def typedSubstitutionSlots {Γ : List NLisp.TypedExpansion.Ty} :
    (arguments : List NLisp.TypedExpansion.Ty) →
      NLisp.TypedExpansion.Sub arguments Γ →
      List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term)
  | [], _ => []
  | type :: tail, substitution =>
      ⟨type, (substitution (.zero : NLisp.TypedExpansion.Var (type :: tail) type)).erase⟩ ::
        typedSubstitutionSlots tail (fun v =>
          substitution (.succ v))

theorem typedSubstitutionSlots_types {Γ : List NLisp.TypedExpansion.Ty}
    (arguments : List NLisp.TypedExpansion.Ty)
    (substitution : NLisp.TypedExpansion.Sub arguments Γ) :
    (typedSubstitutionSlots arguments substitution).map (fun slot => slot.1) =
      arguments := by
  induction arguments with
  | nil => rfl
  | cons type tail inductionHypothesis =>
      simp only [typedSubstitutionSlots, List.map_cons]
      exact congrArg (List.cons type)
        (inductionHypothesis (fun v => substitution (.succ v)))

/-- The slot at a typed variable's de Bruijn index is exactly the erased
substitution image of that variable. -/
theorem typedSubstitutionSlots_get_var {Γ : List NLisp.TypedExpansion.Ty}
    {arguments : List NLisp.TypedExpansion.Ty}
    (substitution : NLisp.TypedExpansion.Sub arguments Γ)
    {type : NLisp.TypedExpansion.Ty}
    (v : NLisp.TypedExpansion.Var arguments type) :
    (typedSubstitutionSlots arguments substitution).get? v.index =
      some ⟨type, (substitution v).erase⟩ := by
  induction v with
  | zero => simp [typedSubstitutionSlots, NLisp.TypedExpansion.Var.index]
  | @succ head arguments type v inductionHypothesis =>
      simp only [NLisp.TypedExpansion.Var.index, typedSubstitutionSlots,
        List.get?_cons_succ]
      exact inductionHypothesis (fun v => substitution (.succ v))

/-- If a successful named capture occupies the same positional slot as a
typed argument variable, its concrete typed read is exactly the erased image
of that variable under the macro substitution. The caller supplies the
name-to-position fact; this is the rule-parameter alignment obligation. -/
theorem TypedCaptureReads.lookup_matches_substitution_var
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (captures : List (String × Tree))
    (slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (name : String) (tree : Tree)
    (found : NLisp.CMacroCopy.lookup name captures = some tree)
    {arguments : List NLisp.TypedExpansion.Ty}
    (substitution : NLisp.TypedExpansion.Sub arguments Γ)
    (slotsAgree : slots = typedSubstitutionSlots arguments substitution)
    {type : NLisp.TypedExpansion.Ty}
    (v : NLisp.TypedExpansion.Var arguments type)
    (namePosition : ∃ index slot,
      lookupTypedCaptureSlotIndex name captures slots =
        some (index, tree, slot) ∧ index = v.index) :
    ∃ expr, NLisp.MacroContractPreservation.readTyped environment tree =
      some ⟨type, expr⟩ ∧ expr.erase = (substitution v).erase := by
  obtain ⟨index, slot, indexFound, _inRange, slotAtIndex, typedRead⟩ :=
    TypedCaptureReads.lookup_typed_capture_slot_index
      environment captures slots reads name tree found
  obtain ⟨expectedIndex, expectedSlot, expectedFound, indexEq⟩ := namePosition
  have sameIndex : index = expectedIndex := by
    rw [indexFound] at expectedFound
    cases Option.some.inj expectedFound
    rfl
  have indexIsVar : index = v.index := sameIndex.trans indexEq
  subst index
  subst expectedIndex
  rw [slotsAgree] at slotAtIndex
  have slotAtVariable := typedSubstitutionSlots_get_var substitution v
  have slotAtVarIndex :
      (typedSubstitutionSlots arguments substitution).get? v.index = some slot := by
    simpa only using slotAtIndex
  have slotEq : slot = ⟨type, (substitution v).erase⟩ :=
    Option.some.inj (slotAtVarIndex.symm.trans slotAtVariable)
  cases slotEq
  rcases typedRead with ⟨expr, read, erased⟩
  exact ⟨expr, read, erased⟩

/-- Connect a successful production parameter walk all the way to a typed
variable. The typed contract's source-name assignment is stated as
`firstParameterIndex name names = some v.index`; this preserves the C
matcher/copier's first-match behavior for repeated names. -/
theorem TypedCaptureReads.lookup_matches_substitution_var_by_parameters
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (parameters arguments : List Tree) (captures : Holes)
    (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (matched : NLisp.CExpansion.holeEntries parameters arguments =
      some captures)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (name : String) (tree : Tree)
    (found : NLisp.CMacroCopy.lookup name captures = some tree)
    {typedArguments : List NLisp.TypedExpansion.Ty}
    (substitution : NLisp.TypedExpansion.Sub typedArguments Γ)
    (slotsAgree : slots = typedSubstitutionSlots typedArguments substitution)
    {type : NLisp.TypedExpansion.Ty}
    (v : NLisp.TypedExpansion.Var typedArguments type)
    (nameIndex : firstParameterIndex name names = some v.index) :
    ∃ expr, NLisp.MacroContractPreservation.readTyped environment tree =
      some ⟨type, expr⟩ ∧ expr.erase = (substitution v).erase := by
  have namesAgree := holeEntries_preserves_parameter_names parameters
    arguments captures names parameterNames matched
  obtain ⟨index, slot, indexFound, _inRange, _slotAtIndex, _typedRead⟩ :=
    TypedCaptureReads.lookup_typed_capture_slot_index
      environment captures slots reads name tree found
  have foundIndex := lookupTypedCaptureSlotIndex_firstParameterIndex
    name captures slots index tree slot indexFound
  rw [namesAgree] at foundIndex
  have indexEq : index = v.index :=
    Option.some.inj (foundIndex.symm.trans nameIndex)
  exact TypedCaptureReads.lookup_matches_substitution_var environment captures
    slots reads name tree found substitution slotsAgree v
    ⟨index, slot, indexFound, indexEq⟩

/-- End-to-end bridge for one typed rule parameter occurrence. The retained
typed AST aligns parameter names with type rows; a first-occurrence template
atom is read as its de Bruijn variable; and the production positional matcher
plus typed invocation reads show that the captured argument is exactly the
typed substitution image used at that occurrence. -/
theorem TypedCaptureReads.typedRuleTemplateAtom_matches_invocation
    (info : TypedRuleContractInfo)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (name : String) (index : Nat)
    (atom : NLisp.CMacroCopy.Atom) (atomName : atom.name = name)
    (notTrue : name ≠ "true") (notFalse : name ≠ "false")
    (notUnit : name ≠ "unit")
    (notString : ¬ name.startsWith "\"")
    (notCharacter : ¬ name.startsWith "#\\")
    (notFloat : ¬ NLisp.Lexical.floatLiteral name.toList)
    (notInteger : ¬ NLisp.Lexical.integerLiteral name.toList)
    (parameters arguments : List Tree) (captures : Holes) (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (namesAgree : names = info.parameterNames)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some captures)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (tree : Tree) (found : NLisp.CMacroCopy.lookup name captures = some tree)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (slotsAgree : slots = typedSubstitutionSlots
      (List.map Prod.snd info.inputContracts) substitution)
    (nameIndex : firstParameterIndex name names = some index) :
    ∃ type, ∃ v : NLisp.TypedExpansion.Var
        (List.map Prod.snd info.inputContracts) type, ∃ expr :
        NLisp.TypedExpansion.Expr Γ type,
      v.index = index ∧
        NLisp.MacroContractPreservation.readTyped
          (typedParameterEnvironment info.inputContracts) (.atom atom) =
            some ⟨type, .var v⟩ ∧
        NLisp.MacroContractPreservation.readTyped environment tree =
          some ⟨type, expr⟩ ∧ expr.erase = (substitution v).erase := by
  have infoIndex : firstParameterIndex name info.parameterNames = some index := by
    rw [← namesAgree]
    exact nameIndex
  obtain ⟨type, v, indexEq, templateRead⟩ :=
    readTyped_typedRuleParameter_atIndex info name index infoIndex atom atomName
      notTrue notFalse notUnit notString notCharacter notFloat notInteger
  have nameIndexForVariable : firstParameterIndex name names = some v.index := by
    rw [indexEq]
    exact nameIndex
  obtain ⟨expr, invocationRead, substitutionImage⟩ :=
    TypedCaptureReads.lookup_matches_substitution_var_by_parameters
      environment parameters arguments captures names parameterNames matched slots
      reads name tree found substitution slotsAgree v nameIndexForVariable
  exact ⟨type, v, expr, indexEq, templateRead, invocationRead, substitutionImage⟩

/-- Construct the integer leaf evidence consumed by the arbitrary-depth
template theorem directly from checked rule rows and one typed invocation.
Capture lookup, typed read, and erased substitution image are derived from the
production positional matcher and `TypedCaptureReads`. -/
theorem integerParameterOccurrence_of_rule_capture
    (info : TypedRuleContractInfo)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (name : String) (atom : NLisp.CMacroCopy.Atom) (atomName : atom.name = name)
    (notTrue : name ≠ "true") (notFalse : name ≠ "false")
    (notUnit : name ≠ "unit")
    (notString : ¬ name.startsWith "\"")
    (notCharacter : ¬ name.startsWith "#\\")
    (notFloat : ¬ NLisp.Lexical.floatLiteral name.toList)
    (notInteger : ¬ NLisp.Lexical.integerLiteral name.toList)
    {varRef : NLisp.TypedExpansion.Var
      (List.map Prod.snd info.inputContracts) .integer}
    (assignment : NamedParameterVar info.inputContracts name .integer varRef)
    (parameters arguments : List Tree) (captures : Holes) (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (namesAgree : names = info.parameterNames)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some captures)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (tree : Tree) (found : NLisp.CMacroCopy.lookup name captures = some tree)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (slotsAgree : slots = typedSubstitutionSlots
      (List.map Prod.snd info.inputContracts) substitution) :
    ∃ occurrence : TypedIntegerParameterOccurrence Γ info.inputContracts
      environment captures substitution,
      occurrence.atom = atom ∧ occurrence.varRef = varRef ∧
        occurrence.actual.erase = (substitution varRef).erase := by
  have invocationNameIndex : firstParameterIndex name names =
      some varRef.index := by
    calc
      firstParameterIndex name names = firstParameterIndex name info.parameterNames := by
        rw [namesAgree]
      _ = firstParameterIndex name (info.inputContracts.map Prod.fst) := by
        rw [info.inputContracts_aligned.1]
      _ = some varRef.index := assignment.index_eq_firstParameterIndex
  obtain ⟨actual, capturedRead, image⟩ :=
    TypedCaptureReads.lookup_matches_substitution_var_by_parameters
      environment parameters arguments captures names parameterNames matched slots
      reads name tree found substitution slotsAgree varRef invocationNameIndex
  refine ⟨{
    atom := atom
    name := name
    varRef := varRef
    captured := tree
    actual := actual
    assignment := assignment
    atomName := atomName
    notTrue := notTrue
    notFalse := notFalse
    notUnit := notUnit
    notString := notString
    notCharacter := notCharacter
    notFloat := notFloat
    notInteger := notInteger
    capturedByName := found
    capturedRead := capturedRead
    image := image
  }, rfl, rfl, image⟩

/-- Combine checked integer-template leaf evidence with production invocation
matching. The integer row and de Bruijn variable are obtained from the
checked rule/template guard, so callers provide capture/read evidence but do
not repeat a `NamedParameterVar` assignment. -/
theorem integerParameterOccurrence_of_checked_leaf
    (info : TypedRuleContractInfo)
    (template : IntegerTemplateSyntax)
    (templateGuard : template.parametersAreIntegerInputs info = true)
    (name : String) (nameOccurs : name ∈ template.parameterNames)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (atom : NLisp.CMacroCopy.Atom) (atomName : atom.name = name)
    (notTrue : name ≠ "true") (notFalse : name ≠ "false")
    (notUnit : name ≠ "unit")
    (notString : ¬ name.startsWith "\"")
    (notCharacter : ¬ name.startsWith "#\\")
    (notFloat : ¬ NLisp.Lexical.floatLiteral name.toList)
    (notInteger : ¬ NLisp.Lexical.integerLiteral name.toList)
    (parameters arguments : List Tree) (captures : Holes) (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (namesAgree : names = info.parameterNames)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some captures)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (tree : Tree) (found : NLisp.CMacroCopy.lookup name captures = some tree)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (slotsAgree : slots = typedSubstitutionSlots
      (List.map Prod.snd info.inputContracts) substitution) :
    ∃ occurrence : TypedIntegerParameterOccurrence Γ info.inputContracts
      environment captures substitution,
      occurrence.atom = atom ∧ occurrence.actual.erase =
        (substitution occurrence.varRef).erase := by
  obtain ⟨varRef, assignment⟩ :=
    IntegerTemplateSyntax.leaf_has_typed_integer_variable
      info template name templateGuard nameOccurs
  obtain ⟨occurrence, atomEq, variableEq, image⟩ :=
    integerParameterOccurrence_of_rule_capture info environment name atom atomName
    notTrue notFalse notUnit notString notCharacter notFloat notInteger
    assignment parameters arguments captures names parameterNames namesAgree matched
    slots reads tree found substitution slotsAgree
  refine ⟨occurrence, atomEq, ?_⟩
  rw [variableEq]
  exact image

/-- Derive a complete occurrence for any used checked-template leaf directly
from the production matcher. The checked integer guard establishes that the
leaf is a legal identifier; matcher key-order preservation establishes that
its name has a capture, whose actual tree is recovered by lookup. -/
theorem integerParameterOccurrence_of_checked_leaf_from_matcher
    (info : TypedRuleContractInfo)
    (template : IntegerTemplateSyntax)
    (templateGuard : template.parametersAreIntegerInputs info = true)
    (name : String) (nameOccurs : name ∈ template.parameterNames)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (parameters arguments : List Tree) (captures : Holes) (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (namesAgree : names = info.parameterNames)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some captures)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (slotsAgree : slots = typedSubstitutionSlots
      (List.map Prod.snd info.inputContracts) substitution) :
    ∃ occurrence : TypedIntegerParameterOccurrence Γ info.inputContracts
      environment captures substitution,
      occurrence.name = name ∧
        occurrence.actual.erase = (substitution occurrence.varRef).erase := by
  have leafFacts := List.all_eq_true.mp templateGuard name nameOccurs
  simp only [Bool.and_eq_true] at leafFacts
  have declared : name ∈ info.parameterNames := by
    have containsToMem : ∀ items : List String,
        items.contains name = true → name ∈ items := by
      intro items
      induction items with
      | nil => simp [List.contains, List.elem]
      | cons head tail ih =>
          intro has
          by_cases equal : name == head
          · have nameEq : name = head := by simpa using equal
            exact List.mem_cons.mpr (Or.inl nameEq)
          · apply List.mem_cons.mpr
            right
            apply ih
            simpa [List.contains, List.elem, equal] using has
    exact containsToMem info.parameterNames leafFacts.1.1
  have nameInMatcher : name ∈ names := by simpa [namesAgree] using declared
  have captureKeys := holeEntries_preserves_parameter_names
    parameters arguments captures names parameterNames matched
  have nameInCaptureKeys : name ∈ captures.map Prod.fst := by
    rw [captureKeys]
    exact nameInMatcher
  have lookupExists := NLisp.CMacroCopy.lookup_isSome_of_mem_keys
    name captures nameInCaptureKeys
  cases found : NLisp.CMacroCopy.lookup name captures with
  | none => simp [found] at lookupExists
  | some tree =>
      have atomName : (⟨name, none, 0⟩ : NLisp.CMacroCopy.Atom).name = name := rfl
      have identifierValid := IntegerTemplateSyntax.leaf_name_is_identifier
        info template name templateGuard nameOccurs
      have literalFalse : NLisp.Lexical.literal name = false := by
        unfold NLisp.Lexical.identifier at identifierValid
        cases literal : NLisp.Lexical.literal name with
        | false => rfl
        | true => simp [literal] at identifierValid
      have notTrue : name ≠ "true" := by
        intro equal
        subst name
        simp [NLisp.Lexical.literal] at literalFalse
      have notFalse : name ≠ "false" := by
        intro equal
        subst name
        simp [NLisp.Lexical.literal] at literalFalse
      have notUnit : name ≠ "unit" := by
        intro equal
        subst name
        simp [NLisp.Lexical.literal] at literalFalse
      have notString : ¬ name.startsWith "\"" := by
        intro starts
        have literalTrue : NLisp.Lexical.literal name = true := by
          simp [NLisp.Lexical.literal, starts]
        rw [literalFalse] at literalTrue
        cases literalTrue
      have notCharacter : ¬ name.startsWith "#\\" := by
        intro starts
        have literalTrue : NLisp.Lexical.literal name = true := by
          simp [NLisp.Lexical.literal, starts]
        rw [literalFalse] at literalTrue
        cases literalTrue
      have notFloat : ¬ NLisp.Lexical.floatLiteral name.toList := by
        intro isFloat
        have literalTrue : NLisp.Lexical.literal name = true := by
          simp [NLisp.Lexical.literal, isFloat]
        rw [literalFalse] at literalTrue
        cases literalTrue
      have notInteger : ¬ NLisp.Lexical.integerLiteral name.toList := by
        intro isInteger
        have literalTrue : NLisp.Lexical.literal name = true := by
          simp [NLisp.Lexical.literal, isInteger]
        rw [literalFalse] at literalTrue
        cases literalTrue
      obtain ⟨occurrence, _atomEq, _image⟩ :=
        integerParameterOccurrence_of_checked_leaf info template templateGuard name
          nameOccurs environment ⟨name, none, 0⟩ atomName notTrue notFalse notUnit
          notString notCharacter notFloat notInteger parameters arguments captures names
          parameterNames namesAgree matched slots reads tree found substitution slotsAgree
      have occurrenceName : occurrence.name = name := by
        calc
          occurrence.name = occurrence.atom.name := occurrence.atomName.symm
          _ = (⟨name, none, 0⟩ : NLisp.CMacroCopy.Atom).name :=
            congrArg NLisp.CMacroCopy.Atom.name _atomEq
          _ = name := atomName
      exact ⟨occurrence, occurrenceName, _image⟩

/-- Build an ordered occurrence table from a list of names and a proof-relevant
constructor for each listed name. Duplicate names are retained so lookup has
the same first-match behavior as the source list. -/
noncomputable def integerOccurrenceEntriesOfNames
    (names : List String)
    (choose : ∀ name, name ∈ names →
      { occurrence : TypedIntegerParameterOccurrence Γ rows environment holes substitution //
        occurrence.name = name }) :
    List (String × TypedIntegerParameterOccurrence Γ rows environment holes substitution) :=
  match names with
  | [] => []
  | name :: tail =>
      (name, (choose name (by simp)).val) ::
        integerOccurrenceEntriesOfNames tail
          (fun key member => choose key (List.mem_cons_of_mem name member))

theorem integerOccurrenceEntriesOfNames_lookup
    (names : List String)
    (choose : ∀ name, name ∈ names →
      { occurrence : TypedIntegerParameterOccurrence Γ rows environment holes substitution //
        occurrence.name = name })
    (name : String) (member : name ∈ names) :
    ∃ occurrence,
      lookupIntegerParameterOccurrence name
        (integerOccurrenceEntriesOfNames names choose) = some occurrence ∧
      occurrence.name = name := by
  induction names with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      by_cases same : name = head
      · subst name
        refine ⟨(choose head (by simp)).val, ?_, (choose head (by simp)).property⟩
        simp [integerOccurrenceEntriesOfNames, lookupIntegerParameterOccurrence]
      · rcases member with headEq | tailMember
        · exact False.elim (same headEq)
        · let tailChoose := fun key keyMember =>
            choose key (List.mem_cons_of_mem head keyMember)
          obtain ⟨occurrence, found, occurrenceName⟩ :=
            ih tailChoose tailMember
          refine ⟨occurrence, ?_, occurrenceName⟩
          simp [integerOccurrenceEntriesOfNames,
            lookupIntegerParameterOccurrence, same, found]

private theorem mem_append_left_of_mem {α : Type} (left right : List α)
    {item : α} (member : item ∈ left) : item ∈ left ++ right := by
  induction left with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons] at member ⊢
      rcases member with same | member
      · exact Or.inl same
      · exact Or.inr (ih member)

private theorem mem_append_right_of_mem {α : Type} (left right : List α)
    {item : α} (member : item ∈ right) : item ∈ left ++ right := by
  induction left with
  | nil => simpa using member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons]
      exact Or.inr ih

theorem classifyIntegerBinary
    (macros : List String) (holes : Holes) (head : Atom)
    (leftTree rightTree : Tree) (leftTemplate rightTemplate :
      NLisp.MacroContractPreservation.SupportedTemplate)
    (headIsArithmetic : head.name = "+" ∨ head.name = "-" ∨ head.name = "*")
    (headNotMacro : macros.contains head.name = false)
    (headNotHole : NLisp.CMacroCopy.lookup head.name holes = none)
    (leftClassified : NLisp.MacroContractPreservation.classifyRecursiveMacroCopy
      macros holes leftTree = some leftTemplate)
    (rightClassified : NLisp.MacroContractPreservation.classifyRecursiveMacroCopy
      macros holes rightTree = some rightTemplate) :
    NLisp.MacroContractPreservation.classifyRecursiveMacroCopy macros holes
      (.list [.atom head, leftTree, rightTree]) =
        some (.list [.literal head, leftTemplate, rightTemplate]) := by
  simp [NLisp.MacroContractPreservation.classifyRecursiveMacroCopy,
    NLisp.MacroContractPreservation.classifyRecursiveMacroCopies,
    NLisp.CMacroCopy.counterNeutralListHead,
    NLisp.MacroContractPreservation.SupportedTemplate.toTrees,
    NLisp.MacroContractPreservation.SupportedTemplate.toTree,
    headNotMacro, headNotHole, leftClassified, rightClassified,
    headIsArithmetic] <;>
  rcases headIsArithmetic with h | h | h <;> simp [h] <;> decide

/-- Classification is structural over the supported integer syntax when the
resolver preserves names and arithmetic operators are not intercepted by the
macro or hole environments. -/
theorem integerSyntaxSourceTree_classifier_agrees
    (Γ : List NLisp.TypedExpansion.Ty)
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (holes : Holes)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ)
    (resolve : String → TypedIntegerParameterOccurrence Γ rows environment holes substitution)
    (macros : List String) (term : IntegerTemplateSyntax)
    (operatorNotMacro : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      macros.contains head.name = false)
    (operatorNotHole : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      lookup head.name holes = none)
    (resolverMatches : integerSyntaxResolverMatches resolve term) :
    NLisp.MacroContractPreservation.classifyRecursiveMacroCopy macros holes
      (integerSyntaxSourceTree Γ rows environment holes substitution resolve term) =
        some (integerSyntaxSupportedTemplate term) := by
  induction term with
  | parameter name =>
      change (resolve name).name = name at resolverMatches
      have atomName := (resolve name).atomName
      have nameMatches := resolverMatches
      have captured := (resolve name).capturedByName
      have capturedAtSyntaxName : lookup name holes =
          some (resolve name).captured := by
        simpa [nameMatches] using captured
      simp [integerSyntaxSourceTree, integerSyntaxSupportedTemplate,
        NLisp.MacroContractPreservation.classifyRecursiveMacroCopy,
        capturedAtSyntaxName, atomName, nameMatches]
  | add head headIsPlus left right leftIH rightIH =>
      rcases resolverMatches with ⟨leftMatches, rightMatches⟩
      have headNotMacro := operatorNotMacro head (Or.inl headIsPlus)
      have headNotHole := operatorNotHole head (Or.inl headIsPlus)
      have leftClassified := leftIH leftMatches
      have rightClassified := rightIH rightMatches
      simpa [integerSyntaxSourceTree, integerSyntaxSupportedTemplate] using
        classifyIntegerBinary macros holes head
          (integerSyntaxSourceTree Γ rows environment holes substitution resolve left)
          (integerSyntaxSourceTree Γ rows environment holes substitution resolve right)
          (integerSyntaxSupportedTemplate left) (integerSyntaxSupportedTemplate right)
          (Or.inl headIsPlus) headNotMacro headNotHole leftClassified rightClassified
  | sub head headIsMinus left right leftIH rightIH =>
      rcases resolverMatches with ⟨leftMatches, rightMatches⟩
      have headNotMacro := operatorNotMacro head (Or.inr (Or.inl headIsMinus))
      have headNotHole := operatorNotHole head (Or.inr (Or.inl headIsMinus))
      have leftClassified := leftIH leftMatches
      have rightClassified := rightIH rightMatches
      simpa [integerSyntaxSourceTree, integerSyntaxSupportedTemplate] using
        classifyIntegerBinary macros holes head
          (integerSyntaxSourceTree Γ rows environment holes substitution resolve left)
          (integerSyntaxSourceTree Γ rows environment holes substitution resolve right)
          (integerSyntaxSupportedTemplate left) (integerSyntaxSupportedTemplate right)
          (Or.inr (Or.inl headIsMinus)) headNotMacro headNotHole
          leftClassified rightClassified
  | mul head headIsTimes left right leftIH rightIH =>
      rcases resolverMatches with ⟨leftMatches, rightMatches⟩
      have headNotMacro := operatorNotMacro head (Or.inr (Or.inr headIsTimes))
      have headNotHole := operatorNotHole head (Or.inr (Or.inr headIsTimes))
      have leftClassified := leftIH leftMatches
      have rightClassified := rightIH rightMatches
      simpa [integerSyntaxSourceTree, integerSyntaxSupportedTemplate] using
        classifyIntegerBinary macros holes head
          (integerSyntaxSourceTree Γ rows environment holes substitution resolve left)
          (integerSyntaxSourceTree Γ rows environment holes substitution resolve right)
          (integerSyntaxSupportedTemplate left) (integerSyntaxSupportedTemplate right)
          (Or.inr (Or.inr headIsTimes)) headNotMacro headNotHole
          leftClassified rightClassified

/-- The same classifier result holds for any parsed source tree represented
by the integer syntax relation. This ignores irrelevant token identity on
parameter leaves while preserving the operator atoms exactly. -/
theorem integerSyntaxRepresentsTree_classifier_agrees
    (macros : List String) (holes : Holes)
    (term : IntegerTemplateSyntax) (tree : Tree)
    (represented : integerSyntaxRepresentsTree term tree)
    (leavesCaptured : ∀ name, name ∈ term.parameterNames →
      (lookup name holes).isSome = true)
    (operatorNotMacro : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      macros.contains head.name = false)
    (operatorNotHole : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      lookup head.name holes = none) :
    NLisp.MacroContractPreservation.classifyRecursiveMacroCopy macros holes tree =
      some (integerSyntaxSupportedTemplate term) := by
  induction term generalizing tree with
  | parameter name =>
      cases tree with
      | atom atom =>
          simp only [integerSyntaxRepresentsTree] at represented
          have atomName := represented
          have captured := leavesCaptured name (by simp [IntegerTemplateSyntax.parameterNames])
          have lookupSome : ∃ value, lookup name holes = some value := by
            cases found : lookup name holes with
            | none => simp [found] at captured
            | some value => exact ⟨value, rfl⟩
          obtain ⟨value, found⟩ := lookupSome
          simp [NLisp.MacroContractPreservation.classifyRecursiveMacroCopy,
            integerSyntaxSupportedTemplate, atomName, found]
      | list items => simp [integerSyntaxRepresentsTree] at represented
  | add head headIsPlus left right leftIH rightIH =>
      cases tree with
      | atom atom => simp [integerSyntaxRepresentsTree] at represented
      | list children =>
          cases children with
          | nil => simp [integerSyntaxRepresentsTree] at represented
          | cons child rest =>
              cases child with
              | list items => simp [integerSyntaxRepresentsTree] at represented
              | atom actual =>
                  cases rest with
                  | nil => simp [integerSyntaxRepresentsTree] at represented
                  | cons leftTree rest =>
                      cases rest with
                      | nil => simp [integerSyntaxRepresentsTree] at represented
                      | cons rightTree rest =>
                          cases rest with
                          | cons extra tail => simp [integerSyntaxRepresentsTree] at represented
                          | nil =>
                              simp only [integerSyntaxRepresentsTree] at represented
                              rcases represented with ⟨headEq, leftRep, rightRep⟩
                              subst actual
                              have headNotMacro := operatorNotMacro head (Or.inl headIsPlus)
                              have headNotHole := operatorNotHole head (Or.inl headIsPlus)
                              have leftCaptured : ∀ name, name ∈ left.parameterNames →
                                  (lookup name holes).isSome = true := by
                                intro name member
                                apply leavesCaptured name
                                exact mem_append_left_of_mem _ _ member
                              have rightCaptured : ∀ name, name ∈ right.parameterNames →
                                  (lookup name holes).isSome = true := by
                                intro name member
                                apply leavesCaptured name
                                exact mem_append_right_of_mem _ _ member
                              have leftClassified := leftIH leftTree leftRep leftCaptured
                              have rightClassified := rightIH rightTree rightRep rightCaptured
                              exact classifyIntegerBinary macros holes head leftTree rightTree
                                (integerSyntaxSupportedTemplate left)
                                (integerSyntaxSupportedTemplate right)
                                (Or.inl headIsPlus) headNotMacro headNotHole
                                leftClassified rightClassified
  | sub head headIsMinus left right leftIH rightIH =>
      cases tree with
      | atom atom => simp [integerSyntaxRepresentsTree] at represented
      | list children =>
          cases children with
          | nil => simp [integerSyntaxRepresentsTree] at represented
          | cons child rest =>
              cases child with
              | list items => simp [integerSyntaxRepresentsTree] at represented
              | atom actual =>
                  cases rest with
                  | nil => simp [integerSyntaxRepresentsTree] at represented
                  | cons leftTree rest =>
                      cases rest with
                      | nil => simp [integerSyntaxRepresentsTree] at represented
                      | cons rightTree rest =>
                          cases rest with
                          | cons extra tail => simp [integerSyntaxRepresentsTree] at represented
                          | nil =>
                              simp only [integerSyntaxRepresentsTree] at represented
                              rcases represented with ⟨headEq, leftRep, rightRep⟩
                              subst actual
                              have headNotMacro := operatorNotMacro head (Or.inr (Or.inl headIsMinus))
                              have headNotHole := operatorNotHole head (Or.inr (Or.inl headIsMinus))
                              have leftCaptured : ∀ name, name ∈ left.parameterNames →
                                  (lookup name holes).isSome = true := by
                                intro name member
                                apply leavesCaptured name
                                exact mem_append_left_of_mem _ _ member
                              have rightCaptured : ∀ name, name ∈ right.parameterNames →
                                  (lookup name holes).isSome = true := by
                                intro name member
                                apply leavesCaptured name
                                exact mem_append_right_of_mem _ _ member
                              have leftClassified := leftIH leftTree leftRep leftCaptured
                              have rightClassified := rightIH rightTree rightRep rightCaptured
                              exact classifyIntegerBinary macros holes head leftTree rightTree
                                (integerSyntaxSupportedTemplate left)
                                (integerSyntaxSupportedTemplate right)
                                (Or.inr (Or.inl headIsMinus)) headNotMacro headNotHole
                                leftClassified rightClassified
  | mul head headIsTimes left right leftIH rightIH =>
      cases tree with
      | atom atom => simp [integerSyntaxRepresentsTree] at represented
      | list children =>
          cases children with
          | nil => simp [integerSyntaxRepresentsTree] at represented
          | cons child rest =>
              cases child with
              | list items => simp [integerSyntaxRepresentsTree] at represented
              | atom actual =>
                  cases rest with
                  | nil => simp [integerSyntaxRepresentsTree] at represented
                  | cons leftTree rest =>
                      cases rest with
                      | nil => simp [integerSyntaxRepresentsTree] at represented
                      | cons rightTree rest =>
                          cases rest with
                          | cons extra tail => simp [integerSyntaxRepresentsTree] at represented
                          | nil =>
                              simp only [integerSyntaxRepresentsTree] at represented
                              rcases represented with ⟨headEq, leftRep, rightRep⟩
                              subst actual
                              have headNotMacro := operatorNotMacro head (Or.inr (Or.inr headIsTimes))
                              have headNotHole := operatorNotHole head (Or.inr (Or.inr headIsTimes))
                              have leftCaptured : ∀ name, name ∈ left.parameterNames →
                                  (lookup name holes).isSome = true := by
                                intro name member
                                apply leavesCaptured name
                                exact mem_append_left_of_mem _ _ member
                              have rightCaptured : ∀ name, name ∈ right.parameterNames →
                                  (lookup name holes).isSome = true := by
                                intro name member
                                apply leavesCaptured name
                                exact mem_append_right_of_mem _ _ member
                              have leftClassified := leftIH leftTree leftRep leftCaptured
                              have rightClassified := rightIH rightTree rightRep rightCaptured
                              exact classifyIntegerBinary macros holes head leftTree rightTree
                                (integerSyntaxSupportedTemplate left)
                                (integerSyntaxSupportedTemplate right)
                                (Or.inr (Or.inr headIsTimes)) headNotMacro headNotHole
                                leftClassified rightClassified

/-- Compose an already-typed integer supported template with a successful C
root expansion, using classifier-generated recursive-copy correspondence. -/
theorem rootExpansion_typedIntegerCopy_substitutes
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      rules fuel fresh input output final)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (template : NLisp.MacroContractPreservation.SupportedTemplate)
    (expression : NLisp.TypedExpansion.Expr Γ .integer)
    (typedEvidence : NLisp.MacroContractPreservation.TypedIntegerTemplateEvidence
      environment root.holes template expression)
    (classified : NLisp.MacroContractPreservation.classifyRecursiveMacroCopy
      (NLisp.CMacroCopy.macroNames rules) root.holes root.template = some template) :
    NLisp.MacroContractPreservation.readTyped environment output =
        some ⟨.integer, expression⟩ ∧ final = fresh := by
  obtain ⟨copyOutput, supportedCopyResult, outputRead⟩ :=
    typedEvidence.supportedCopy_readTyped root.origin
  have rootCopy :=
    NLisp.MacroContractPreservation.RootExpansionEvidence.classifiedRecursiveTemplate_copyResult
      rules fuel fresh input output final root template classified
  have rootSupportedCopy : NLisp.MacroContractPreservation.supportedCopy root.holes
      root.origin template = some output := by
    exact rootCopy.1
  have outputsAgree : output = copyOutput :=
    Option.some.inj (rootSupportedCopy.symm.trans supportedCopyResult)
  refine ⟨?_, rootCopy.2⟩
  rw [outputsAgree]
  exact outputRead

/-- Invert the matcher evidence stored in one root expansion. For an
ordinary four-field syntax-rules clause and a call headed by an atom, the
stored capture table is exactly the production positional parameter walk,
and the clause head has the same printed name as the invocation head. -/
theorem RootExpansionEvidence.matched_rule_parts
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      rules fuel fresh input output final)
    (pattern : Atom) (parameters : List Tree)
    (ruleContracts ruleOutput body : Tree)
    (called : Atom) (arguments : List Tree)
    (ruleShape : root.rule =
      .list [.list (.atom pattern :: parameters), ruleContracts, ruleOutput, body])
    (inputShape : input = .list (.atom called :: arguments)) :
    pattern.name = called.name ∧
      NLisp.CExpansion.holeEntries parameters arguments = some root.holes ∧
      root.template = body := by
  have matcher : NLisp.CExpansion.matchRule
      (.list [.list (.atom pattern :: parameters), ruleContracts, ruleOutput, body])
      (.list (.atom called :: arguments)) = some (root.holes, root.template) := by
    rw [← ruleShape, ← inputShape]
    exact root.matched
  by_cases same : pattern.name = called.name
  · cases entries : NLisp.CExpansion.holeEntries parameters arguments with
    | none => simp [NLisp.CExpansion.matchRule, same, entries] at matcher
    | some captured =>
        simp [NLisp.CExpansion.matchRule, same, entries] at matcher
        rcases matcher with ⟨captureEq, templateEq⟩
        subst captured
        exact ⟨same, rfl, templateEq.symm⟩
  · simp [NLisp.CExpansion.matchRule, same] at matcher


/-- One successful C root expansion whose matched template is represented by
the checked integer syntax has the same typed result as substitution. The root
copy is connected to the typed supported-copy theorem through the production
recursive classifier and copy correspondence. -/
theorem RootExpansionEvidence.integerSyntax_copy_substitutes
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      rules fuel fresh input output final)
    (Γ : List NLisp.TypedExpansion.Ty)
    (rows : List (String × NLisp.TypedExpansion.Ty))
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (substitution : NLisp.TypedExpansion.Sub (List.map Prod.snd rows) Γ)
    (resolve : String → TypedIntegerParameterOccurrence Γ rows environment root.holes substitution)
    (term : IntegerTemplateSyntax)
    (rootTemplateFuel : Nat)
    (rootTemplateParsed : parseIntegerTemplate? rootTemplateFuel root.template = some term)
    (operatorNotMacro : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      (NLisp.CMacroCopy.macroNames rules).contains head.name = false)
    (operatorNotHole : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      lookup head.name root.holes = none)
    (resolverMatches : integerSyntaxResolverMatches resolve term) :
    NLisp.MacroContractPreservation.readTyped environment output =
        some ⟨.integer,
          integerSyntaxTargetExpr Γ rows environment root.holes substitution resolve term⟩ ∧
      final = fresh ∧
      (integerSyntaxTargetExpr Γ rows environment root.holes substitution resolve term).erase =
        (NLisp.TypedExpansion.Expr.subst substitution
          (integerSyntaxSourceExpr Γ rows environment root.holes substitution resolve term)).erase := by
  have rootTemplateRepresented := parseIntegerTemplate?_sound rootTemplateFuel
    root.template term rootTemplateParsed
  obtain ⟨_sourceRead, evidence, substitutionEq⟩ :=
    IntegerTemplateSyntax.source_typed_template_substitution Γ rows environment root.holes
      substitution resolve term resolverMatches
  let typedEvidence := Classical.choice evidence
  have leavesCaptured : ∀ name, name ∈ term.parameterNames →
      (lookup name root.holes).isSome = true := by
    intro name member
    have nameMatches := integerSyntaxResolverMatches_name_of_mem
      resolve term resolverMatches name member
    have captured := (resolve name).capturedByName
    have found : lookup name root.holes = some (resolve name).captured := by
      simpa only [nameMatches] using captured
    simp [found]
  have classified := integerSyntaxRepresentsTree_classifier_agrees
    (NLisp.CMacroCopy.macroNames rules) root.holes term root.template rootTemplateRepresented
    leavesCaptured operatorNotMacro operatorNotHole
  have classifiedRoot :
      NLisp.MacroContractPreservation.classifyRecursiveMacroCopy
        (NLisp.CMacroCopy.macroNames rules) root.holes root.template =
          some (integerSyntaxSupportedTemplate term) := by
    exact classified
  have rootCopy := rootExpansion_typedIntegerCopy_substitutes
    rules fuel fresh input output final root environment
    (integerSyntaxSupportedTemplate term)
    (integerSyntaxTargetExpr Γ rows environment root.holes substitution resolve term)
    typedEvidence classifiedRoot
  exact ⟨rootCopy.1, rootCopy.2, substitutionEq⟩

theorem integerSyntaxEntriesMatch_of_parameter_coverage
    (entries : List (String × TypedIntegerParameterOccurrence Γ rows environment holes substitution))
    (term : IntegerTemplateSyntax)
    (covers : ∀ name, name ∈ term.parameterNames →
      ∃ occurrence,
        lookupIntegerParameterOccurrence name entries = some occurrence ∧
          occurrence.name = name) :
    integerSyntaxEntriesMatch entries term := by
  induction term with
  | parameter name => exact covers name (by simp [IntegerTemplateSyntax.parameterNames])
  | add head isPlus left right leftIH rightIH =>
      apply And.intro
      · apply leftIH
        intro name member
        exact covers name (by
          simp only [IntegerTemplateSyntax.parameterNames]
          exact mem_append_left_of_mem _ _ member)
      · apply rightIH
        intro name member
        exact covers name (by
          simp only [IntegerTemplateSyntax.parameterNames]
          exact mem_append_right_of_mem _ _ member)
  | sub head isMinus left right leftIH rightIH =>
      apply And.intro
      · apply leftIH
        intro name member
        exact covers name (by
          simp only [IntegerTemplateSyntax.parameterNames]
          exact mem_append_left_of_mem _ _ member)
      · apply rightIH
        intro name member
        exact covers name (by
          simp only [IntegerTemplateSyntax.parameterNames]
          exact mem_append_right_of_mem _ _ member)
  | mul head isTimes left right leftIH rightIH =>
      apply And.intro
      · apply leftIH
        intro name member
        exact covers name (by
          simp only [IntegerTemplateSyntax.parameterNames]
          exact mem_append_left_of_mem _ _ member)
      · apply rightIH
        intro name member
        exact covers name (by
          simp only [IntegerTemplateSyntax.parameterNames]
          exact mem_append_right_of_mem _ _ member)

/-- A checked integer template and a successful typed matcher determine a
finite occurrence table covering every parameter leaf. The table follows
source traversal order and retains repeated-name entries; production lookup
therefore selects the same first capture for every repeated occurrence. -/
theorem checkedIntegerTemplate_occurrence_table
    (info : TypedRuleContractInfo)
    (template : IntegerTemplateSyntax)
    (templateGuard : template.parametersAreIntegerInputs info = true)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (parameters arguments : List Tree) (captures : Holes) (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (namesAgree : names = info.parameterNames)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some captures)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (slotsAgree : slots = typedSubstitutionSlots
      (List.map Prod.snd info.inputContracts) substitution) :
    ∃ entries : List (String × TypedIntegerParameterOccurrence Γ
      info.inputContracts environment captures substitution),
      integerSyntaxEntriesMatch entries template := by
  let choose : ∀ name, name ∈ template.parameterNames →
      { occurrence : TypedIntegerParameterOccurrence Γ info.inputContracts
          environment captures substitution // occurrence.name = name } :=
    fun name member => by
      let existsOccurrence := integerParameterOccurrence_of_checked_leaf_from_matcher
        info template templateGuard name member environment parameters arguments captures
        names parameterNames namesAgree matched slots reads substitution slotsAgree
      exact ⟨Classical.choose existsOccurrence, (Classical.choose_spec existsOccurrence).1⟩
  let entries : List (String × TypedIntegerParameterOccurrence Γ
      info.inputContracts environment captures substitution) :=
    integerOccurrenceEntriesOfNames template.parameterNames choose
  have covers : ∀ name, name ∈ template.parameterNames →
      ∃ occurrence,
        lookupIntegerParameterOccurrence name entries = some occurrence ∧
          occurrence.name = name := by
    intro name member
    exact integerOccurrenceEntriesOfNames_lookup template.parameterNames choose name member
  exact ⟨entries,
    integerSyntaxEntriesMatch_of_parameter_coverage entries template covers⟩

/-- Compose automatic checked-template occurrence extraction all the way
through the existing production-copy/substitution theorem. The caller obtains
a resolver and copied result without supplying an occurrence table or a
resolver-matching proof. -/
theorem checkedIntegerTemplate_copy_substitutes
    (info : TypedRuleContractInfo)
    (template : IntegerTemplateSyntax)
    (templateGuard : template.parametersAreIntegerInputs info = true)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (parameters arguments : List Tree) (captures : Holes) (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (namesAgree : names = info.parameterNames)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some captures)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (slotsAgree : slots = typedSubstitutionSlots
      (List.map Prod.snd info.inputContracts) substitution)
    (origin : Nat) :
    ∃ resolve : String → TypedIntegerParameterOccurrence Γ info.inputContracts
        environment captures substitution,
      ∃ output,
        integerSyntaxResolverMatches resolve template ∧
        NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment info.inputContracts)
          (integerSyntaxSourceTree Γ info.inputContracts environment captures
            substitution resolve template) =
          some ⟨.integer, integerSyntaxSourceExpr Γ info.inputContracts environment captures
            substitution resolve template⟩ ∧
        NLisp.MacroContractPreservation.supportedCopy captures origin
          (integerSyntaxSupportedTemplate template) = some output ∧
        NLisp.MacroContractPreservation.readTyped environment output =
          some ⟨.integer, integerSyntaxTargetExpr Γ info.inputContracts environment captures
            substitution resolve template⟩ ∧
        (integerSyntaxTargetExpr Γ info.inputContracts environment captures
          substitution resolve template).erase =
          (NLisp.TypedExpansion.Expr.subst substitution
            (integerSyntaxSourceExpr Γ info.inputContracts environment captures
              substitution resolve template)).erase := by
  obtain ⟨entries, entriesMatch⟩ := checkedIntegerTemplate_occurrence_table
    info template templateGuard environment parameters arguments captures names
    parameterNames namesAgree matched slots reads substitution slotsAgree
  let nonempty := IntegerTemplateSyntax.entries_match_implies_nonempty
    entries template entriesMatch
  let resolve := integerOccurrenceTableResolverOfNonempty entries nonempty
  have resolveMatches := IntegerTemplateSyntax.entries_imply_table_resolver_matches
    entries template entriesMatch
  obtain ⟨sourceRead, output, copied, outputRead, substitutionEq⟩ :=
    IntegerTemplateSyntax.copy_substitutes Γ info.inputContracts environment captures
      substitution resolve template resolveMatches origin
  exact ⟨resolve, output, resolveMatches, sourceRead, copied, outputRead, substitutionEq⟩

/-- Start the same checked-copy result from successful extraction of the
production rule's retained template body. The parser and contract checker
supply the integer-leaf guard internally. -/
theorem checkedIntegerRule_copy_substitutes
    (fuel : Nat) (info : TypedRuleContractInfo)
    (template : IntegerTemplateSyntax)
    (extracted : checkedIntegerTemplate? fuel info = some template)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (parameters arguments : List Tree) (captures : Holes) (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (namesAgree : names = info.parameterNames)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some captures)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term))
    (reads : TypedCaptureReads environment captures slots)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (slotsAgree : slots = typedSubstitutionSlots
      (List.map Prod.snd info.inputContracts) substitution)
    (origin : Nat) :
    ∃ resolve : String → TypedIntegerParameterOccurrence Γ info.inputContracts
        environment captures substitution,
      ∃ output,
        integerSyntaxResolverMatches resolve template ∧
        NLisp.MacroContractPreservation.readTyped (typedParameterEnvironment info.inputContracts)
          (integerSyntaxSourceTree Γ info.inputContracts environment captures
            substitution resolve template) =
          some ⟨.integer, integerSyntaxSourceExpr Γ info.inputContracts environment captures
            substitution resolve template⟩ ∧
        NLisp.MacroContractPreservation.supportedCopy captures origin
          (integerSyntaxSupportedTemplate template) = some output ∧
        NLisp.MacroContractPreservation.readTyped environment output =
          some ⟨.integer, integerSyntaxTargetExpr Γ info.inputContracts environment captures
            substitution resolve template⟩ ∧
        (integerSyntaxTargetExpr Γ info.inputContracts environment captures
          substitution resolve template).erase =
          (NLisp.TypedExpansion.Expr.subst substitution
            (integerSyntaxSourceExpr Γ info.inputContracts environment captures
              substitution resolve template)).erase := by
  exact checkedIntegerTemplate_copy_substitutes info template
    (checkedIntegerTemplate?_sound fuel info template extracted).2.2
    environment parameters arguments captures names parameterNames namesAgree matched
    slots reads substitution slotsAgree origin

/-- The production C matcher's parameter walk builds one `(parameter name,
argument tree)` entry per positional pair and leaves the payload list intact. -/
theorem holeEntries_preserves_argument_order
    (parameters arguments : List Tree) (holes : Holes)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some holes) :
    holes.map Prod.snd = arguments := by
  induction parameters generalizing arguments holes with
  | nil =>
      cases arguments with
      | nil =>
          simp [NLisp.CExpansion.holeEntries] at matched
          cases matched
          rfl
      | cons argument arguments => simp [NLisp.CExpansion.holeEntries] at matched
  | cons parameter parameters inductionHypothesis =>
      cases parameter with
      | list children => simp [NLisp.CExpansion.holeEntries] at matched
      | atom parameter =>
          cases arguments with
          | nil => simp [NLisp.CExpansion.holeEntries] at matched
          | cons argument arguments =>
              simp only [NLisp.CExpansion.holeEntries,
                Option.bind_eq_bind, Option.bind_some] at matched
              cases tail : NLisp.CExpansion.holeEntries parameters arguments with
              | none => simp [tail] at matched
              | some tailHoles =>
                  simp only [tail, Option.some_bind, Option.pure_def,
                    Option.some.injEq] at matched
                  cases matched
                  have tailOrder := inductionHypothesis arguments tailHoles tail
                  simp [tailOrder]

/-- Reindex typed reads along a capture list whose payload sequence is the
same as the argument sequence. The capture names are irrelevant to the typed
read itself; the positional contract slots stay aligned. -/
theorem TypedArgumentReads.toCaptures
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    {arguments : List Tree} {slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term)}
    (reads : TypedArgumentReads environment arguments slots)
    {captures : List (String × Tree)}
    (payloadsAgree : captures.map Prod.snd = arguments) :
    TypedCaptureReads environment captures slots := by
  induction reads generalizing captures with
  | nil =>
      cases captures with
      | nil => exact .nil
      | cons capture rest => simp at payloadsAgree
  | @cons tree type term expr arguments slots read erase tail ih =>
      cases captures with
      | nil => simp at payloadsAgree
      | cons capture rest =>
          simp only [List.map_cons, List.cons.injEq] at payloadsAgree
          obtain ⟨headEq, tailEq⟩ := payloadsAgree
          cases capture with
          | mk name captured =>
              simp only [Prod.mk.injEq] at headEq
              subst captured
              exact .cons read erase (ih tailEq)

/-- A `CTypedStep`'s accepted matcher result contains the same positional
argument trees read by its typed contract substitution. Inverting the
production rule and input shapes recovers `holeEntries`; its payload-order
theorem then transfers all per-argument typed reads to the step's actual
name-indexed C hole table. -/
theorem CTypedStep.matched_input_arguments_preserve_typed_reads
    {ruleSet : List (Nat × Tree)}
    {corresponds : Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty} {result : NLisp.TypedExpansion.Ty}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (head pattern : Atom) (parameters argumentTrees : List Tree)
    (parameterSyntax₁ parameterSyntax₂ : Tree)
    (ruleShape : step.rule = .list
      [.list (.atom pattern :: parameters), parameterSyntax₁, parameterSyntax₂,
        step.template])
    (inputShape : step.input = .list (.atom head :: argumentTrees))
    (sameHead : pattern.name = head.name)
    (typedInputs : TypedArgumentReads environment argumentTrees
      (typedSubstitutionSlots arguments step.typed.substitution)) :
    TypedCaptureReads environment step.holes
      (typedSubstitutionSlots arguments step.typed.substitution) := by
  have holesMatched : NLisp.CExpansion.holeEntries parameters argumentTrees =
      some step.holes := by
    have matchedShape : NLisp.CExpansion.matchRule
        (.list [.list (.atom pattern :: parameters), parameterSyntax₁,
          parameterSyntax₂, step.template]) (.list (.atom head :: argumentTrees)) =
        some (step.holes, step.template) := by
      simpa [ruleShape, inputShape] using step.matched
    simpa [NLisp.CExpansion.matchRule, sameHead] using matchedShape
  exact TypedArgumentReads.toCaptures environment typedInputs
    (NLisp.ProofSharing.holeEntries_preserves_argument_order
      parameters argumentTrees step.holes holesMatched)

/-- Single-argument specialization that constructs the positional read
evidence directly from an actual `readTyped` result and an equality with the
CTypedStep's contract substitution. The only semantic bridge premise is that
the reader expression is exactly the typed slot supplied to the step. -/
theorem CTypedStep.matched_single_input_read_preserves_typed_reads
    {ruleSet : List (Nat × Tree)}
    {corresponds : Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {type result : NLisp.TypedExpansion.Ty}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target [type] result)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (head pattern : Atom) (parameters : List Tree)
    (tree parameterSyntax₁ parameterSyntax₂ : Tree)
    (ruleShape : step.rule = .list
      [.list (.atom pattern :: parameters), parameterSyntax₁, parameterSyntax₂,
        step.template])
    (inputShape : step.input = .list [.atom head, tree])
    (sameHead : pattern.name = head.name)
    (expr : NLisp.TypedExpansion.Expr (NLisp.ScopedSyntax.types target) type)
    (read : NLisp.MacroContractPreservation.readTyped environment tree =
      some ⟨type, expr⟩)
    (substitutionAgrees : step.typed.substitution .zero = expr) :
    TypedCaptureReads environment step.holes
      (typedSubstitutionSlots [type] step.typed.substitution) := by
  have slotsAgree : typedSubstitutionSlots [type] step.typed.substitution =
      [⟨type, expr.erase⟩] := by
    simp [typedSubstitutionSlots, substitutionAgrees]
  have positional : TypedArgumentReads environment [tree]
      (typedSubstitutionSlots [type] step.typed.substitution) := by
    rw [slotsAgree]
    exact .cons read rfl .nil
  exact CTypedStep.matched_input_arguments_preserve_typed_reads step environment
    head pattern parameters [tree] parameterSyntax₁ parameterSyntax₂
    ruleShape inputShape sameHead positional

/-- Multi-argument reader-to-capture composition. A single successful run of
the typed reader over the actual C argument list, plus equality of its erased
slot list with the CTypedStep substitution slots, supplies all positional
reads to the production matcher/hole-table correspondence theorem. -/
theorem CTypedStep.matched_input_reader_results_preserve_typed_reads
    {ruleSet : List (Nat × Tree)}
    {corresponds : Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty} {result : NLisp.TypedExpansion.Ty}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment
      (NLisp.ScopedSyntax.types target))
    (head pattern : Atom) (parameters argumentTrees : List Tree)
    (parameterSyntax₁ parameterSyntax₂ : Tree)
    (ruleShape : step.rule = .list
      [.list (.atom pattern :: parameters), parameterSyntax₁, parameterSyntax₂,
        step.template])
    (inputShape : step.input = .list (.atom head :: argumentTrees))
    (sameHead : pattern.name = head.name)
    (readerAccepted : readTypedArguments environment argumentTrees =
      some (typedSubstitutionSlots arguments step.typed.substitution)) :
    TypedCaptureReads environment step.holes
      (typedSubstitutionSlots arguments step.typed.substitution) := by
  have positional := TypedArgumentReads.of_readTypedArguments environment
    argumentTrees (typedSubstitutionSlots arguments step.typed.substitution)
    readerAccepted
  exact CTypedStep.matched_input_arguments_preserve_typed_reads step environment
    head pattern parameters argumentTrees parameterSyntax₁ parameterSyntax₂
    ruleShape inputShape sameHead positional

/-- The integer rule-body copier can take positional typed argument reads as
its invocation evidence. Production `holeEntries` preserves payload order, so
the caller need not separately construct `TypedCaptureReads`. -/
theorem checkedIntegerRule_copy_substitutes_of_typed_arguments
    (fuel : Nat) (info : TypedRuleContractInfo)
    (template : IntegerTemplateSyntax)
    (extracted : checkedIntegerTemplate? fuel info = some template)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (parameters arguments : List Tree) (captures : Holes) (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (namesAgree : names = info.parameterNames)
    (matched : NLisp.CExpansion.holeEntries parameters arguments = some captures)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (typedInputs : TypedArgumentReads environment arguments
      (typedSubstitutionSlots (List.map Prod.snd info.inputContracts) substitution))
    (origin : Nat) :
    ∃ resolve : String → TypedIntegerParameterOccurrence Γ info.inputContracts
        environment captures substitution,
      ∃ output,
        integerSyntaxResolverMatches resolve template ∧
        NLisp.MacroContractPreservation.supportedCopy captures origin
          (integerSyntaxSupportedTemplate template) = some output ∧
        NLisp.MacroContractPreservation.readTyped environment output =
          some ⟨.integer, integerSyntaxTargetExpr Γ info.inputContracts environment captures
            substitution resolve template⟩ ∧
        (integerSyntaxTargetExpr Γ info.inputContracts environment captures
          substitution resolve template).erase =
          (NLisp.TypedExpansion.Expr.subst substitution
            (integerSyntaxSourceExpr Γ info.inputContracts environment captures
              substitution resolve template)).erase := by
  have payloadsAgree := holeEntries_preserves_argument_order
    parameters arguments captures matched
  have captureReads := TypedArgumentReads.toCaptures environment typedInputs payloadsAgree
  obtain ⟨resolve, output, resolverOK, _sourceRead, copied, outputRead, substitutionEq⟩ :=
    checkedIntegerRule_copy_substitutes fuel info template extracted environment
      parameters arguments captures names parameterNames namesAgree matched
      (typedSubstitutionSlots (List.map Prod.snd info.inputContracts) substitution)
      captureReads substitution rfl origin
  exact ⟨resolve, output, resolverOK, copied, outputRead, substitutionEq⟩

/-- The checked integer rule theorem and root matcher inversion compose without
requiring callers to provide an independently parsed root body or a hand-built
occurrence resolver. The remaining premises describe the selected rule's
parameter names, this invocation's typed arguments, and the operator names
that must take the ordinary structural-copy branch. -/
theorem RootExpansionEvidence.checkedIntegerRule_copy_substitutes
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      rules fuel fresh input output final)
    (pattern : Atom) (parameters : List Tree)
    (ruleContracts ruleOutput : Tree)
    (called : Atom) (arguments : List Tree)
    (info : TypedRuleContractInfo)
    (ruleShape : root.rule = .list
      [.list (.atom pattern :: parameters), ruleContracts, ruleOutput,
        info.templateBody])
    (inputShape : input = .list (.atom called :: arguments))
    (template : IntegerTemplateSyntax) (templateFuel : Nat)
    (extracted : checkedIntegerTemplate? templateFuel info = some template)
    (Γ : List NLisp.TypedExpansion.Ty)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (names : List String)
    (parameterNames : cParameterNames parameters = some names)
    (namesAgree : names = info.parameterNames)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (typedInputs : TypedArgumentReads environment arguments
      (typedSubstitutionSlots (List.map Prod.snd info.inputContracts) substitution))
    (operatorNotMacro : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      (NLisp.CMacroCopy.macroNames rules).contains head.name = false)
    (operatorNotHole : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      lookup head.name root.holes = none) :
    ∃ resolve : String → TypedIntegerParameterOccurrence Γ info.inputContracts
        environment root.holes substitution,
      NLisp.MacroContractPreservation.readTyped environment output =
        some ⟨.integer,
          integerSyntaxTargetExpr Γ info.inputContracts environment root.holes
            substitution resolve template⟩ ∧
      final = fresh ∧
      (integerSyntaxTargetExpr Γ info.inputContracts environment root.holes
        substitution resolve template).erase =
        (NLisp.TypedExpansion.Expr.subst substitution
          (integerSyntaxSourceExpr Γ info.inputContracts environment root.holes
            substitution resolve template)).erase := by
  have matcherParts := NLisp.ProofSharing.RootExpansionEvidence.matched_rule_parts
    rules fuel fresh input output final root pattern
    parameters ruleContracts ruleOutput info.templateBody called arguments
    ruleShape inputShape
  obtain ⟨_headAgrees, holesMatched, bodyAgrees⟩ := matcherParts
  have checkedSound := checkedIntegerTemplate?_sound templateFuel info template extracted
  have bodyParsed : parseIntegerTemplate? templateFuel root.template = some template := by
    rw [bodyAgrees]
    exact checkedSound.1
  have checkedCopy := checkedIntegerRule_copy_substitutes_of_typed_arguments
    templateFuel info template extracted environment parameters arguments root.holes names
    parameterNames namesAgree holesMatched
    substitution typedInputs root.origin
  let resolve := Classical.choose checkedCopy
  have resolverMatches : integerSyntaxResolverMatches resolve template :=
    (Classical.choose_spec (Classical.choose_spec checkedCopy)).1
  have rootResult := NLisp.ProofSharing.RootExpansionEvidence.integerSyntax_copy_substitutes
    rules fuel fresh input output final root Γ info.inputContracts environment
    substitution resolve template templateFuel
    bodyParsed operatorNotMacro operatorNotHole resolverMatches
  exact ⟨resolve, rootResult.1, rootResult.2.1, rootResult.2.2⟩

/-- Variant of the checked-root theorem that starts from successful typed
metadata extraction on the selected rule AST. The decoder supplies agreement
between its parameter list and contract rows, as well as retention of the
template body, so these relationships need not be restated by the caller. -/
theorem RootExpansionEvidence.checkedRuleAST_copy_substitutes
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      rules fuel fresh input output final)
    (pattern : Atom) (parameters contracts : List Tree)
    (outputConstructor : Atom) (outputType body : Tree)
    (called : Atom) (arguments : List Tree)
    (ruleShape : root.rule = .list
      [.list (.atom pattern :: parameters), .list contracts,
        .list [.atom outputConstructor, outputType], body])
    (inputShape : input = .list (.atom called :: arguments))
    (info : TypedRuleContractInfo)
    (decoded : typedRuleContractInfo? root.rule = some info)
    (template : IntegerTemplateSyntax) (templateFuel : Nat)
    (extracted : checkedIntegerTemplate? templateFuel info = some template)
    (Γ : List NLisp.TypedExpansion.Ty)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (typedInputs : TypedArgumentReads environment arguments
      (typedSubstitutionSlots (List.map Prod.snd info.inputContracts) substitution))
    (operatorNotMacro : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      (NLisp.CMacroCopy.macroNames rules).contains head.name = false)
    (operatorNotHole : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      lookup head.name root.holes = none) :
    ∃ resolve : String → TypedIntegerParameterOccurrence Γ info.inputContracts
        environment root.holes substitution,
      pattern.name = info.macroName ∧
      NLisp.MacroContractPreservation.readTyped environment output =
        some ⟨.integer,
          integerSyntaxTargetExpr Γ info.inputContracts environment root.holes
            substitution resolve template⟩ ∧
      final = fresh ∧
      (integerSyntaxTargetExpr Γ info.inputContracts environment root.holes
        substitution resolve template).erase =
        (NLisp.TypedExpansion.Expr.subst substitution
          (integerSyntaxSourceExpr Γ info.inputContracts environment root.holes
            substitution resolve template)).erase := by
  have decodedShape : typedRuleContractInfo?
      (.list [.list (.atom pattern :: parameters), .list contracts,
        .list [.atom outputConstructor, outputType], body]) = some info := by
    rw [← ruleShape]
    exact decoded
  obtain ⟨macroName, decodedNames, bodyRetained⟩ :=
    typedRuleContractInfo?_retains_rule_fields pattern parameters contracts
      outputConstructor outputType body info decodedShape
  have selectedRuleShape : root.rule = .list
      [.list (.atom pattern :: parameters), .list contracts,
        .list [.atom outputConstructor, outputType], info.templateBody] := by
    rw [ruleShape, ← bodyRetained]
  have namesAgree : info.parameterNames = info.parameterNames := rfl
  have parameterNames : cParameterNames parameters =
      some info.parameterNames := by
    rw [cParameterNames_eq_source, decodedNames]
  obtain ⟨resolve, typedRead, freshPreserved, substitutionAgrees⟩ :=
    RootExpansionEvidence.checkedIntegerRule_copy_substitutes
    rules fuel fresh input output final root pattern parameters (.list contracts)
    (.list [.atom outputConstructor, outputType]) called arguments info
    selectedRuleShape inputShape template templateFuel extracted Γ environment
    info.parameterNames parameterNames namesAgree substitution typedInputs
    operatorNotMacro operatorNotHole
  exact ⟨resolve, macroName.symm, typedRead, freshPreserved, substitutionAgrees⟩

/-- Add the interface boundary to the selected-rule AST result. A declared
dependency whose rule is the selected root rule, together with the checked
rule/contract compatibility, fixes the interface output type to the type
proved by the copied integer template. This is still a one-step theorem: the
typed argument reads and dispatch side conditions describe this invocation. -/
theorem RootExpansionEvidence.checkedRuleAST_copy_substitutes_interface
    (interface : BindingInterface) (dependency : RuleDependency)
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      rules fuel fresh input output final)
    (dependencyOrigin : dependency.origin = root.origin)
    (dependencyRule : dependency.rule = root.rule)
    (dependencyDeclared : dependency ∈ interface.ruleDependencies)
    (info : TypedRuleContractInfo)
    (decoded : typedRuleContractInfo? root.rule = some info)
    (contract : NLisp.TypedExpansion.MacroContract
      (List.map Prod.snd info.inputContracts) .integer)
    (interfaceAccepted : interface.checkMacroContractAgainstRule
      dependency contract = true)
    (pattern : Atom) (parameters contracts : List Tree)
    (outputConstructor : Atom) (outputType body : Tree)
    (called : Atom) (arguments : List Tree)
    (ruleShape : root.rule = .list
      [.list (.atom pattern :: parameters), .list contracts,
        .list [.atom outputConstructor, outputType], body])
    (inputShape : input = .list (.atom called :: arguments))
    (template : IntegerTemplateSyntax) (templateFuel : Nat)
    (extracted : checkedIntegerTemplate? templateFuel info = some template)
    (Γ : List NLisp.TypedExpansion.Ty)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (substitution : NLisp.TypedExpansion.Sub
      (List.map Prod.snd info.inputContracts) Γ)
    (typedInputs : TypedArgumentReads environment arguments
      (typedSubstitutionSlots (List.map Prod.snd info.inputContracts) substitution))
    (operatorNotMacro : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      (NLisp.CMacroCopy.macroNames rules).contains head.name = false)
    (operatorNotHole : ∀ (head : Atom),
      (head.name = "+" ∨ head.name = "-" ∨ head.name = "*") →
      lookup head.name root.holes = none) :
    ∃ resolve : String → TypedIntegerParameterOccurrence Γ info.inputContracts
        environment root.holes substitution,
      dependency ∈ interface.ruleDependencies ∧ interface.outputType = .integer ∧
      dependency.origin = root.origin ∧ dependency.rule = root.rule ∧
      pattern.name = info.macroName ∧
      NLisp.MacroContractPreservation.readTyped environment output =
        some ⟨.integer,
          integerSyntaxTargetExpr Γ info.inputContracts environment root.holes
            substitution resolve template⟩ ∧
      final = fresh ∧
      (integerSyntaxTargetExpr Γ info.inputContracts environment root.holes
        substitution resolve template).erase =
        (NLisp.TypedExpansion.Expr.subst substitution
          (integerSyntaxSourceExpr Γ info.inputContracts environment root.holes
            substitution resolve template)).erase := by
  have contractBoundary := interface.checkMacroContractAgainstRule_sound
    dependency contract interfaceAccepted
  have outputTypeAgrees : interface.outputType = NLisp.TypedExpansion.Ty.integer :=
    contractBoundary.2.1
  obtain ⟨resolve, patternAgrees, typedRead, freshPreserved, substitutionAgrees⟩ :=
    RootExpansionEvidence.checkedRuleAST_copy_substitutes
      rules fuel fresh input output final root pattern parameters contracts
      outputConstructor outputType body called arguments ruleShape inputShape
      info decoded template templateFuel extracted Γ environment substitution
      typedInputs operatorNotMacro operatorNotHole
  exact ⟨resolve, dependencyDeclared, outputTypeAgrees, dependencyOrigin,
    dependencyRule, patternAgrees, typedRead, freshPreserved, substitutionAgrees⟩


/-- The positional matcher does not change argument payloads: typed-read
evidence for each concrete argument therefore transfers to its captured hole
entry in the same contract slot. The theorem also exposes agreement between
the interface type list and those per-invocation typed slots. -/
theorem BindingInterface.matchedCaptures_preserve_typed_argument_reads
    (interface : BindingInterface)
    (contract : NLisp.TypedExpansion.MacroContract contractArguments result)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (argumentTrees : List Tree) (holes : List (String × Tree))
    (typedSlots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (interfaceAccepted : interface.checkMacroContract contract = true)
    (slotTypes : typedSlots.map (fun slot => slot.1) = contractArguments)
    (capturedTrees : holes.map Prod.snd = argumentTrees)
    (typedInputs : TypedArgumentReads environment argumentTrees typedSlots) :
    interface.inputTypes = typedSlots.map (fun slot => slot.1) ∧
      TypedCaptureReads environment holes typedSlots := by
  have contractBoundary := interface.checkMacroContract_sound contract interfaceAccepted
  have inputTypesAgree := contractBoundary.2.1
  have captureRead : TypedCaptureReads environment holes typedSlots := by
    have transfer : ∀ {trees slots}, TypedArgumentReads environment trees slots →
        ∀ {captures}, captures.map Prod.snd = trees →
          TypedCaptureReads environment captures slots := by
      intro trees slots reads
      induction reads with
      | nil =>
          intro captures capturesEq
          cases captures with
          | nil => exact .nil
          | cons capture rest => simp at capturesEq
      | @cons tree type term expr trees slots read erase tail inductionHypothesis =>
          intro captures capturesEq
          cases captures with
          | nil => simp at capturesEq
          | cons capture rest =>
              simp only [List.map_cons, List.cons.injEq] at capturesEq
              obtain ⟨headEq, tailEq⟩ := capturesEq
              cases capture with
              | mk name captured =>
                  simp only [Prod.mk.injEq] at headEq
                  subst captured
                  exact .cons read erase (inductionHypothesis tailEq)
    exact transfer typedInputs capturedTrees
  exact ⟨inputTypesAgree.trans slotTypes.symm, captureRead⟩

/-- A successful typed read of the entire invocation argument list can be
composed directly with a checked interface and an order-preserving capture
table. The supplied slot-type equation is the contract compatibility premise;
the per-position reader evidence itself is constructed from the executable
reader result. -/
theorem BindingInterface.matchedCaptures_preserve_reader_results
    (interface : BindingInterface)
    (contract : NLisp.TypedExpansion.MacroContract contractArguments result)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (argumentTrees : List Tree) (holes : List (String × Tree))
    (typedSlots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (interfaceAccepted : interface.checkMacroContract contract = true)
    (slotTypes : typedSlots.map (fun slot => slot.1) = contractArguments)
    (capturedTrees : holes.map Prod.snd = argumentTrees)
    (readerAccepted : readTypedArguments environment argumentTrees =
      some typedSlots) :
    interface.inputTypes = typedSlots.map (fun slot => slot.1) ∧
      TypedCaptureReads environment holes typedSlots := by
  exact interface.matchedCaptures_preserve_typed_argument_reads contract
    environment argumentTrees holes typedSlots interfaceAccepted slotTypes
    capturedTrees (TypedArgumentReads.of_readTypedArguments environment
      argumentTrees typedSlots readerAccepted)

/-- Specialize capture-read transport to the actual substitution of a typed
macro step. The remaining invocation premise says each source argument tree
reads as that substitution image; once established, matching preserves the
exact replacement term and type for every named hole. -/
theorem BindingInterface.matchedCaptures_correspond_to_typed_substitution
    (interface : BindingInterface)
    (step : NLisp.MacroContractPreservation.TypedMacroStep Γ contractArguments result)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (argumentTrees : List Tree) (holes : List (String × Tree))
    (interfaceAccepted : interface.checkMacroContract step.contract = true)
    (capturedTrees : holes.map Prod.snd = argumentTrees)
    (typedInputs : TypedArgumentReads environment argumentTrees
      (typedSubstitutionSlots contractArguments step.substitution)) :
    interface.inputTypes = contractArguments ∧
      TypedCaptureReads environment holes
        (typedSubstitutionSlots contractArguments step.substitution) := by
  have captured := interface.matchedCaptures_preserve_typed_argument_reads
    step.contract environment argumentTrees holes
    (typedSubstitutionSlots contractArguments step.substitution)
    interfaceAccepted (typedSubstitutionSlots_types contractArguments step.substitution)
    capturedTrees typedInputs
  exact ⟨captured.1.trans
    (typedSubstitutionSlots_types contractArguments step.substitution), captured.2⟩

/-- Compose the checked rule-AST boundary with the production positional
matcher. A successful selected-rule check fixes the interface and AST input
type lists to the typed macro contract; a successful `holeEntries` walk then
preserves each invocation's typed argument read in the captured hole table.
This is the AST-to-capture portion of T1; template transport and the
name-to-de-Bruijn-variable premise remain separate obligations. -/
theorem BindingInterface.checkedRuleMatch_preserves_typed_captures
    (interface : BindingInterface) (dependency : RuleDependency)
    (contract : NLisp.TypedExpansion.MacroContract contractArguments result)
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (parameters argumentTrees : List Tree) (holes : Holes)
    (typedSlots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (ruleAccepted : interface.checkMacroContractAgainstRule dependency contract = true)
    (matched : NLisp.CExpansion.holeEntries parameters argumentTrees = some holes)
    (slotTypes : typedSlots.map (fun slot => slot.1) = contractArguments)
    (typedInputs : TypedArgumentReads environment argumentTrees typedSlots) :
    ∃ info, typedRuleContractInfo? dependency.rule = some info ∧
      info.inputTypes = contractArguments ∧ info.outputType = result ∧
      TypedCaptureReads environment holes typedSlots := by
  have boundary := interface.checkMacroContractAgainstRule_sound
    dependency contract ruleAccepted
  obtain ⟨interfaceInputTypes, interfaceOutputType, info, infoFound,
      _nameAgrees, _arityAgrees, ruleInputTypes, ruleOutputType⟩ := boundary
  have macroAccepted : interface.checkMacroContract contract = true := by
    unfold BindingInterface.checkMacroContractAgainstRule at ruleAccepted
    simp only [Bool.and_eq_true] at ruleAccepted
    exact ruleAccepted.1
  have argumentOrder := holeEntries_preserves_argument_order
    parameters argumentTrees holes matched
  have captures := interface.matchedCaptures_preserve_typed_argument_reads
    contract environment argumentTrees holes typedSlots macroAccepted
    slotTypes argumentOrder typedInputs
  exact ⟨info, infoFound, ruleInputTypes, ruleOutputType, captures.2⟩

/-- A production-backed `CTypedStep` whose typed contract matches the interface
preserves that interface's declared output type, while retaining both its C
`Expands` derivation and its output-to-term correspondence. -/
theorem BindingInterface.cTypedStep_preserves_interface_output_type
    (interface : BindingInterface) (rules : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List NLisp.TypedExpansion.Ty) (result : NLisp.TypedExpansion.Ty)
    (step : NLisp.MacroContractPreservation.CTypedStep rules corresponds
      source target arguments result)
    (interfaceAccepted : interface.checkMacroContract step.typed.contract = true) :
    NLisp.CExpansion.Expands rules step.input step.output ∧
      NLisp.TypedExpansion.HasType (NLisp.ScopedSyntax.types target)
        step.typed.output.erase interface.outputType ∧
      corresponds step.output step.typed.output.erase := by
  have simulation := NLisp.MacroContractPreservation.c_step_simulates_typed_step step
  have outputType := interface.checkMacroContract_sound step.typed.contract
    interfaceAccepted |>.2.2
  refine ⟨simulation.1, ?_, simulation.2.2⟩
  rw [outputType]
  exact simulation.2.1

noncomputable def instantiateAbstractHoles (code : BindingCode)
    (holes : List (String × AbstractTree)) : Holes :=
  holes.map (fun (name, tree) => (name, instantiateTree code tree))

theorem holeEntries_instantiation (code : BindingCode)
    (parameters arguments : List AbstractTree) :
    holeEntries (parameters.map (instantiateTree code))
        (arguments.map (instantiateTree code)) =
      (instantiateAbstractHoles code <$> abstractHoleEntries parameters arguments) := by
  induction parameters generalizing arguments with
  | nil => cases arguments <;> rfl
  | cons parameter parameters ih =>
      cases parameter with
      | atom parameter =>
          cases arguments with
          | nil => rfl
          | cons argument arguments =>
              simp only [List.map_cons, abstractHoleEntries, holeEntries]
              rw [ih]
              cases inner : abstractHoleEntries parameters arguments with
              | none => simp [inner]
              | some holes =>
                  simp [inner, instantiateAbstractHoles, instantiateTree,
                    instantiateAtom]
      | list children => cases arguments <;> rfl

def abstractMatchRule (rule input : AbstractTree) :
    Option (List (String × AbstractTree) × AbstractTree) :=
  match rule, input with
  | .list [.list (.atom pattern :: parameters), _, _, template],
      .list (.atom called :: arguments) =>
      if pattern.name = called.name then
        (abstractHoleEntries parameters arguments).map
          (fun holes => (holes, template))
      else none
  | _, _ => none

theorem matchRule_instantiation (code : BindingCode)
    (rule input : AbstractTree) :
    matchRule (instantiateTree code rule) (instantiateTree code input) =
      ((fun result =>
        (instantiateAbstractHoles code result.1, instantiateTree code result.2))
      <$> abstractMatchRule rule input) := by
  cases rule with
  | atom atom => rfl
  | list ruleItems =>
      cases ruleItems with
      | nil => rfl
      | cons ruleHead rest =>
          cases ruleHead with
          | atom atom => rfl
          | list parameters =>
              cases parameters with
              | nil => rfl
              | cons parameter parameters =>
                  cases parameter with
                  | list children => rfl
                  | atom pattern =>
                      cases rest with
                      | nil => rfl
                      | cons second rest =>
                          cases rest with
                          | nil => rfl
                          | cons third rest =>
                              cases rest with
                              | nil => rfl
                              | cons template tail =>
                                  cases tail with
                                  | nil =>
                                      cases input with
                                      | atom atom => rfl
                                      | list inputItems =>
                                          cases inputItems with
                                          | nil => rfl
                                          | cons called arguments =>
                                              cases called with
                                              | list children => rfl
                                              | atom called =>
                                              by_cases nameSame : pattern.name = called.name
                                              · simp only [matchRule, abstractMatchRule,
                                                  instantiateTree, instantiateAtom,
                                                  if_pos nameSame]
                                                change Option.map
                                                    (fun holes =>
                                                      (holes, instantiateTree code template))
                                                    (holeEntries
                                                      (instantiateAbstractTreeList code parameters)
                                                      (instantiateAbstractTreeList code arguments)) =
                                                  Option.map
                                                    (fun result =>
                                                      (instantiateAbstractHoles code result.1,
                                                        instantiateTree code result.2))
                                                    (Option.map
                                                      (fun holes => (holes, template))
                                                      (abstractHoleEntries parameters arguments))
                                                rw [instantiateAbstractTreeList_eq_map code parameters,
                                                  instantiateAbstractTreeList_eq_map code arguments]
                                                rw [holeEntries_instantiation]
                                                simp [Function.comp_def]
                                              · simp [matchRule, abstractMatchRule,
                                                  instantiateTree, instantiateAtom, nameSame]
                                  | cons _ _ => rfl

theorem matchRule_success_instantiation (code : BindingCode)
    (rule input : AbstractTree) :
    (matchRule (instantiateTree code rule) (instantiateTree code input)).isSome =
      (abstractMatchRule rule input).isSome := by
  rw [matchRule_instantiation]
  cases abstractMatchRule rule input <;> rfl

/-- Macro-rule shape and head-name dispatch are invariant across any two
identity realizations of the same abstract rule and call. The returned hole
values may differ, but both environments select the same branch. -/
theorem matchRule_success_cross_instantiations
    (first second : BindingCode) (rule input : AbstractTree) :
    (matchRule (instantiateTree first rule) (instantiateTree first input)).isSome =
      (matchRule (instantiateTree second rule) (instantiateTree second input)).isSome := by
  rw [matchRule_success_instantiation, matchRule_success_instantiation]

/-- A one-step transport case for a literal macro body. The rule, call, and
result are all realized from the same abstract template, so changing the
binding code changes their concrete token together while preserving the
actual production checker's decision. This is deliberately binder-free; it
isolates rule selection plus literal-copy transport from the unresolved
general symbolic-fuel copier theorem. -/
def literalStepHead : AbstractAtom := ⟨"m", none, .rigid 70⟩
def literalStepBody : AbstractAtom := ⟨"body", none, .rigid 71⟩
def literalStepRule : AbstractTree :=
  .list [.list [.atom literalStepHead], .atom literalStepHead,
    .atom literalStepHead, .atom literalStepBody]
def literalStepInput : AbstractTree :=
  .list [.atom {literalStepHead with origin := some 0}]

theorem checkStep_literal_body_instantiation (code : BindingCode) :
    ExpansionCertificate.checkStep
      [(0, instantiateTree code literalStepRule)] 0 2 9 9
      (instantiateTree code literalStepRule)
      (instantiateTree code literalStepInput)
      (.atom {instantiateAtom code literalStepBody with origin := some 0}) = true := by
  let rules : List (Nat × Tree) := [(0, instantiateTree code literalStepRule)]
  have matched : matchRule (instantiateTree code literalStepRule)
      (instantiateTree code literalStepInput) =
        some ([], .atom (instantiateAtom code literalStepBody)) := by
    simp [matchRule, instantiateTree, instantiateAtom, literalStepRule,
      literalStepInput, literalStepHead, literalStepBody, abstractTree, holeEntries]
  have copied : copyWithMacros (macroNames rules) 2 0 [] [] 9
      (.atom (instantiateAtom code literalStepBody)) =
        some (.atom {instantiateAtom code literalStepBody with origin := some 0}, 9) := by
    exact NLisp.MacroContractPreservation.copyWithMacros_literal_fuel_renames
      (macroNames rules) 1 0 [] [] 9 (instantiateAtom code literalStepBody)
      (by simp [lookup]) rfl
  change ExpansionCertificate.checkStep rules 0 2 9 9
      (instantiateTree code literalStepRule)
      (instantiateTree code literalStepInput)
      (.atom {instantiateAtom code literalStepBody with origin := some 0}) = true
  unfold ExpansionCertificate.checkStep
  rw [matched]
  simp [rules, copied]

theorem checkStep_literal_body_cross_instantiations
    (first second : BindingCode) :
    ExpansionCertificate.checkStep
      [(0, instantiateTree first literalStepRule)] 0 2 9 9
      (instantiateTree first literalStepRule)
      (instantiateTree first literalStepInput)
      (.atom {instantiateAtom first literalStepBody with origin := some 0}) =
    ExpansionCertificate.checkStep
      [(0, instantiateTree second literalStepRule)] 0 2 9 9
      (instantiateTree second literalStepRule)
      (instantiateTree second literalStepInput)
      (.atom {instantiateAtom second literalStepBody with origin := some 0}) := by
  rw [checkStep_literal_body_instantiation, checkStep_literal_body_instantiation]

/-- One-parameter captured-hole macro used to exercise cross-environment
transport for an external argument identity. -/
def holeStepHead : AbstractAtom := ⟨"capture", none, .rigid 80⟩
def holeStepParameter : AbstractAtom := ⟨"x", none, .rigid 81⟩
def holeStepArgument : AbstractAtom := ⟨"value", none, .external 0⟩
def holeStepRule : AbstractTree :=
  .list [.list [.atom holeStepHead, .atom holeStepParameter],
    .atom holeStepHead, .atom holeStepHead, .atom holeStepParameter]
def holeStepInput : AbstractTree :=
  .list [.atom {holeStepHead with origin := some 0}, .atom holeStepArgument]

theorem checkStep_hole_body_instantiation (code : BindingCode) :
    ExpansionCertificate.checkStep
      [(0, instantiateTree code holeStepRule)] 0 2 9 9
      (instantiateTree code holeStepRule)
      (instantiateTree code holeStepInput)
      (instantiateTree code (.atom holeStepArgument)) = true := by
  let rules : List (Nat × Tree) := [(0, instantiateTree code holeStepRule)]
  let holes : Holes := [(holeStepParameter.name, instantiateTree code (.atom holeStepArgument))]
  have matched : matchRule (instantiateTree code holeStepRule)
      (instantiateTree code holeStepInput) =
        some (holes, instantiateTree code (.atom holeStepParameter)) := by
    simp [matchRule, instantiateTree, instantiateAtom, holeStepRule, holeStepInput,
      holeStepHead, holeStepParameter, holeStepArgument, abstractTree,
      holeEntries, holes]
  have copied : copyWithMacros (macroNames rules) 2 0 holes [] 9
      (instantiateTree code (.atom holeStepParameter)) =
        some (instantiateTree code (.atom holeStepArgument), 9) := by
    simpa [copyWithMacros] using
      (NLisp.CMacroCopy.hole_keeps_argument
        (origin := 0) (fresh := 9) holeStepParameter.name
        (instantiateTree code (.atom holeStepArgument))
        (instantiateAtom code holeStepParameter) rfl)
  change ExpansionCertificate.checkStep rules 0 2 9 9
      (instantiateTree code holeStepRule) (instantiateTree code holeStepInput)
      (instantiateTree code (.atom holeStepArgument)) = true
  unfold ExpansionCertificate.checkStep
  rw [matched]
  simp [rules, holes, copied]

theorem checkStep_hole_body_cross_instantiations
    (first second : BindingCode) :
    ExpansionCertificate.checkStep
      [(0, instantiateTree first holeStepRule)] 0 2 9 9
      (instantiateTree first holeStepRule) (instantiateTree first holeStepInput)
      (instantiateTree first (.atom holeStepArgument)) =
    ExpansionCertificate.checkStep
      [(0, instantiateTree second holeStepRule)] 0 2 9 9
      (instantiateTree second holeStepRule) (instantiateTree second holeStepInput)
      (instantiateTree second (.atom holeStepArgument)) := by
  rw [checkStep_hole_body_instantiation, checkStep_hole_body_instantiation]

/-- The accepted captured-hole step is a derivation in NLisp's existing
`Expands` relation, not merely a checker Boolean. This is the semantic bridge
for the one-parameter transport case. -/
theorem expands_hole_body_instantiation (code : BindingCode) :
    Expands [(0, instantiateTree code holeStepRule)]
      (instantiateTree code holeStepInput)
      (instantiateTree code (.atom holeStepArgument)) := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound (checkStep_hole_body_instantiation code)
  exact Expands.macroStep 0 2 9 9 (instantiateTree code holeStepRule)
    (instantiateTree code holeStepInput) template
    (instantiateTree code (.atom holeStepArgument)) holes member matched copied

theorem expands_hole_body_under_two_instantiations
    (first second : BindingCode) :
    Expands [(0, instantiateTree first holeStepRule)]
        (instantiateTree first holeStepInput)
        (instantiateTree first (.atom holeStepArgument)) ∧
      Expands [(0, instantiateTree second holeStepRule)]
        (instantiateTree second holeStepInput)
        (instantiateTree second (.atom holeStepArgument)) := by
  exact ⟨expands_hole_body_instantiation first,
    expands_hole_body_instantiation second⟩

/-- A two-hole macro with a list body, now using the symbolic list-copy lemma
instead of unfolding the recursively defined copier. -/
def holeStepParameterTwo : AbstractAtom := ⟨"y", none, .rigid 82⟩
def holeStepArgumentTwo : AbstractAtom := ⟨"other", none, .external 1⟩
def twoHoleStepRule : AbstractTree :=
  .list [.list [.atom holeStepHead, .atom holeStepParameter,
      .atom holeStepParameterTwo],
    .atom holeStepHead, .atom holeStepHead,
    .list [.atom holeStepParameter, .atom holeStepParameterTwo]]
def twoHoleStepInput : AbstractTree :=
  .list [.atom {holeStepHead with origin := some 0},
    .atom holeStepArgument, .atom holeStepArgumentTwo]
def twoHoleStepOutput : AbstractTree :=
  .list [.atom holeStepArgument, .atom holeStepArgumentTwo]

/-- Once rule matching has supplied the corresponding concrete hole entry, a
captured atom in the copied template yields that concrete argument and leaves
the fresh counter unchanged. This is the atom-level copier bridge; compound
templates and nested macro calls still require recursive transport. -/
theorem copyWithMacros_hole_atom_instantiation
    (code : BindingCode) (macros : List String) (fuel origin fresh : Nat)
    (holes : List (String × AbstractTree)) (parameter : AbstractAtom)
    (argument : AbstractTree)
    (holeFound : lookup parameter.name
      (instantiateAbstractHoles code holes) = some (instantiateTree code argument)) :
    copyWithMacros macros (fuel + 1) origin
      (instantiateAbstractHoles code holes) [] fresh
      (.atom (instantiateAtom code parameter)) =
        some (instantiateTree code argument, fresh) := by
  simp [copyWithMacros, operations, instantiateAtom, lookup, holeFound]

/-- Concrete form of hole copying for a single atom. Unlike a closed
computation, this keeps the fresh counter and macro set symbolic. -/
theorem copyWithMacros_hole_lookup_atom
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (atom : Atom) (argument : Tree)
    (lookupFound : lookup atom.name holes = some argument) :
    copyWithMacros macros (fuel + 1) origin holes [] fresh (.atom atom) =
      some (argument, fresh) := by
  simp [copyWithMacros, operations, lookup, lookupFound]

/-- Sequentially copy a list of atom references whose names are resolved by
the hole environment. The explicit `pairs.length + 1 ≤ fuel` premise records
the actual symbolic-fuel consumption: each sibling step consumes one level,
including the final empty tail. -/
theorem copyManyWithMacros_hole_atom_pairs
    (macros : List String) (origin fresh fuel : Nat) (holes : Holes)
    (pairs : List (Atom × Tree))
    (lookupEach : ∀ pair, pair ∈ pairs → lookup pair.1.name holes = some pair.2)
    (fuelEnough : pairs.length + 1 ≤ fuel) :
    copyManyWithMacros macros fuel origin holes [] fresh
      (pairs.map fun pair => .atom pair.1) =
        some (pairs.map Prod.snd, fresh) := by
  induction pairs generalizing fuel fresh with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [copyManyWithMacros, operations]
  | cons pair tail ih =>
      cases fuel with
      | zero => omega
      | succ childFuel =>
          have tailFuelEnough : tail.length + 1 ≤ childFuel := by
            simp only [List.length_cons] at fuelEnough
            omega
          have headFound : lookup pair.1.name holes = some pair.2 :=
            lookupEach pair (by simp)
          have tailLookup : ∀ next, next ∈ tail → lookup next.1.name holes = some next.2 := by
            intro next member
            exact lookupEach next (by simp [member])
          have headCopy : (operations macros childFuel).copy origin holes [] fresh
              (.atom pair.1) = some (pair.2, fresh) := by
            cases childFuel with
            | zero => omega
            | succ grandchildFuel =>
                change copyWithMacros macros (grandchildFuel + 1) origin holes [] fresh
                  (.atom pair.1) = some (pair.2, fresh)
                exact copyWithMacros_hole_lookup_atom macros grandchildFuel origin fresh
                  holes pair.1 pair.2 headFound
          have tailCopy := ih fresh childFuel tailLookup tailFuelEnough
          have assembled := copyManyWithMacros_cons_build_succ macros childFuel origin
            holes [] fresh (.atom pair.1) (tail.map fun next => .atom next.1)
            pair.2 (tail.map Prod.snd) fresh fresh headCopy tailCopy
          simpa [copyManyWithMacros] using assembled

theorem checkStep_two_hole_body_instantiation (code : BindingCode) :
    ExpansionCertificate.checkStep
      [(0, instantiateTree code twoHoleStepRule)] 0 5 9 9
      (instantiateTree code twoHoleStepRule)
      (instantiateTree code twoHoleStepInput)
      (instantiateTree code twoHoleStepOutput) = true := by
  let rules : List (Nat × Tree) := [(0, instantiateTree code twoHoleStepRule)]
  let pairs : List (Atom × Tree) := [
    (instantiateAtom code holeStepParameter,
      instantiateTree code (.atom holeStepArgument)),
    (instantiateAtom code holeStepParameterTwo,
      instantiateTree code (.atom holeStepArgumentTwo))]
  let holes : Holes := pairs.map fun pair => (pair.1.name, pair.2)
  let items : List Tree := pairs.map fun pair => .atom pair.1
  have matched : matchRule (instantiateTree code twoHoleStepRule)
      (instantiateTree code twoHoleStepInput) =
        some (holes, instantiateTree code
          (.list [.atom holeStepParameter, .atom holeStepParameterTwo])) := by
    simp [matchRule, instantiateTree, instantiateAtom, twoHoleStepRule,
      twoHoleStepInput, holeStepHead, holeStepParameter, holeStepParameterTwo,
      holeStepArgument, holeStepArgumentTwo, abstractTree, holeEntries,
      holes, pairs]
  have lookupEach : ∀ pair, pair ∈ pairs → lookup pair.1.name holes = some pair.2 := by
    intro pair member
    simp [pairs] at member
    rcases member with member | member
    · subst pair
      simp [lookup, holes, pairs, holeStepParameter, holeStepParameterTwo,
        instantiateAtom]
    · subst pair
      have namesDistinct : "y" ≠ "x" := by decide
      simp [lookup, holes, pairs, holeStepParameter, holeStepParameterTwo,
        instantiateAtom, namesDistinct]
  have enough : pairs.length + 1 ≤ 4 := by simp [pairs]
  have manyCopied := copyManyWithMacros_hole_atom_pairs
    (macroNames rules) 0 9 4 holes pairs lookupEach enough
  have namesEq : macroNames rules = ["capture"] := by
    simp [macroNames, rules, twoHoleStepRule, instantiateTree, instantiateAtom,
      abstractTree, holeStepHead, holeStepParameter, holeStepParameterTwo,
      List.filterMap]
  have headSafe : counterNeutralListHead (macroNames rules) items = true := by
    rw [namesEq]
    simp [counterNeutralListHead, items, pairs, holeStepParameter,
      holeStepParameterTwo, instantiateAtom, List.contains] <;> decide
  have manyCopyRun : (operations (macroNames rules) 4).copyMany 0 holes [] 9 items =
      some (pairs.map Prod.snd, 9) := by
    simpa [copyManyWithMacros, items] using manyCopied
  have parentCopy : copyWithMacros (macroNames rules) 5 0 holes [] 9
      (.list items) = some (.list (pairs.map Prod.snd), 9) := by
    change (operations (macroNames rules) (4 + 1)).copy 0 holes [] 9
      (.list items) = some (.list (pairs.map Prod.snd), 9)
    rw [copyNeutralList_uses_copyMany (macroNames rules) 4 0 holes [] 9 items headSafe]
    simp [manyCopyRun]
  change ExpansionCertificate.checkStep rules 0 5 9 9
      (instantiateTree code twoHoleStepRule)
      (instantiateTree code twoHoleStepInput)
      (instantiateTree code twoHoleStepOutput) = true
  unfold ExpansionCertificate.checkStep
  simp only [matched]
  have bodyEq : instantiateTree code
      (.list [.atom holeStepParameter, .atom holeStepParameterTwo]) = .list items := by
    simp [items, pairs, instantiateTree, instantiateAtom]
  rw [bodyEq, parentCopy]
  simp [rules, holes, items, pairs, twoHoleStepOutput, instantiateTree,
    instantiateAtom]

theorem checkStep_two_hole_body_cross_instantiations
    (first second : BindingCode) :
    ExpansionCertificate.checkStep
      [(0, instantiateTree first twoHoleStepRule)] 0 5 9 9
      (instantiateTree first twoHoleStepRule)
      (instantiateTree first twoHoleStepInput)
      (instantiateTree first twoHoleStepOutput) =
    ExpansionCertificate.checkStep
      [(0, instantiateTree second twoHoleStepRule)] 0 5 9 9
      (instantiateTree second twoHoleStepRule)
      (instantiateTree second twoHoleStepInput)
      (instantiateTree second twoHoleStepOutput) := by
  rw [checkStep_two_hole_body_instantiation, checkStep_two_hole_body_instantiation]

theorem expands_two_hole_body_instantiation (code : BindingCode) :
    Expands [(0, instantiateTree code twoHoleStepRule)]
      (instantiateTree code twoHoleStepInput)
      (instantiateTree code twoHoleStepOutput) := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound (checkStep_two_hole_body_instantiation code)
  exact Expands.macroStep 0 5 9 9 (instantiateTree code twoHoleStepRule)
    (instantiateTree code twoHoleStepInput) template
    (instantiateTree code twoHoleStepOutput) holes member matched copied

theorem expands_two_hole_body_under_two_instantiations
    (first second : BindingCode) :
    Expands [(0, instantiateTree first twoHoleStepRule)]
        (instantiateTree first twoHoleStepInput)
        (instantiateTree first twoHoleStepOutput) ∧
      Expands [(0, instantiateTree second twoHoleStepRule)]
        (instantiateTree second twoHoleStepInput)
        (instantiateTree second twoHoleStepOutput) := by
  exact ⟨expands_two_hole_body_instantiation first,
    expands_two_hole_body_instantiation second⟩

/-- A macro rule whose body is a list of captured parameters. This helper is
used to state the arbitrary-arity checker theorem without baking a particular
number of holes into its syntax. -/
def capturedListRule (head : AbstractAtom)
    (pairs : List (AbstractAtom × AbstractTree)) : AbstractTree :=
  .list [.list (.atom head :: pairs.map (fun pair => .atom pair.1)),
    .atom head, .atom head,
    .list (pairs.map (fun pair => .atom pair.1))]

def capturedListInput (head : AbstractAtom)
    (pairs : List (AbstractAtom × AbstractTree)) : AbstractTree :=
  .list (.atom { head with origin := some 0 } :: pairs.map Prod.snd)

def capturedListOutput (pairs : List (AbstractAtom × AbstractTree)) : AbstractTree :=
  .list (pairs.map Prod.snd)

noncomputable def instantiateCapturedListRule (code : BindingCode)
    (pairs : List (AbstractAtom × AbstractTree)) : Tree :=
  let concretePairs : List (Atom × Tree) := pairs.map fun pair =>
    (instantiateAtom code pair.1, instantiateTree code pair.2)
  let concreteHead : Atom := instantiateAtom code ⟨"capture-list", none, .rigid 90⟩
  .list [.list (.atom concreteHead :: concretePairs.map (fun pair => .atom pair.1)),
    .atom concreteHead, .atom concreteHead,
    .list (concretePairs.map (fun pair => .atom pair.1))]

noncomputable def instantiateCapturedListInput (code : BindingCode)
    (pairs : List (AbstractAtom × AbstractTree)) : Tree :=
  let concretePairs : List (Atom × Tree) := pairs.map fun pair =>
    (instantiateAtom code pair.1, instantiateTree code pair.2)
  let concreteHead : Atom := instantiateAtom code ⟨"capture-list", none, .rigid 90⟩
  .list (.atom { concreteHead with origin := some 0 } :: concretePairs.map Prod.snd)

noncomputable def instantiateCapturedListOutput (code : BindingCode)
    (pairs : List (AbstractAtom × AbstractTree)) : Tree :=
  let concretePairs : List (Atom × Tree) := pairs.map fun pair =>
    (instantiateAtom code pair.1, instantiateTree code pair.2)
  .list (concretePairs.map Prod.snd)

private theorem holeEntries_atom_pairs
    (pairs : List (Atom × Tree)) :
    holeEntries (pairs.map (fun pair => .atom pair.1)) (pairs.map Prod.snd) =
      some (pairs.map (fun pair => (pair.1.name, pair.2))) := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih =>
      cases pair with
      | mk atom tree => simp [holeEntries, ih]

/-- Arbitrary finite list bodies of captured parameters are accepted by the
production `checkStep` at the corresponding symbolic fuel. The explicit
lookup hypothesis is the matcher-produced hole-table obligation; the fuel
`pairs.length + 2` pays for the parent list copy, each sibling, and the empty
tail. This still excludes nested body syntax and binders. -/
theorem checkStep_captured_list_body_instantiation
    (code : BindingCode) (pairs : List (AbstractAtom × AbstractTree))
    (lookupEach : ∀ pair, pair ∈ pairs →
      lookup pair.1.name
        (pairs.map fun item => (item.1.name, instantiateTree code item.2)) =
        some (instantiateTree code pair.2))
    (dispatch : counterNeutralListHead
      (macroNames [(0, instantiateCapturedListRule code pairs)])
      (pairs.map fun pair => .atom (instantiateAtom code pair.1)) = true) :
    ExpansionCertificate.checkStep
      [(0, instantiateCapturedListRule code pairs)]
      0 (pairs.length + 2) 9 9
      (instantiateCapturedListRule code pairs)
      (instantiateCapturedListInput code pairs)
      (instantiateCapturedListOutput code pairs) = true := by
  let concretePairs : List (Atom × Tree) := pairs.map fun pair =>
    (instantiateAtom code pair.1, instantiateTree code pair.2)
  let concreteHead : Atom := instantiateAtom code ⟨"capture-list", none, .rigid 90⟩
  let rule : Tree := .list [.list (.atom concreteHead ::
      concretePairs.map (fun pair => .atom pair.1)),
    .atom concreteHead, .atom concreteHead,
    .list (concretePairs.map (fun pair => .atom pair.1))]
  let input : Tree := .list
    (.atom { concreteHead with origin := some 0 } :: concretePairs.map Prod.snd)
  let output : Tree := .list (concretePairs.map Prod.snd)
  let holes : Holes := concretePairs.map fun pair => (pair.1.name, pair.2)
  have matched : matchRule rule input = some (holes,
      .list (concretePairs.map (fun pair => .atom pair.1))) := by
    change matchRule
      (.list [.list (.atom concreteHead :: concretePairs.map (fun pair => .atom pair.1)),
        .atom concreteHead, .atom concreteHead,
        .list (concretePairs.map (fun pair => .atom pair.1))])
      (.list (.atom { concreteHead with origin := some 0 } :: concretePairs.map Prod.snd)) = _
    simp only [matchRule]
    rw [holeEntries_atom_pairs]
    rfl
  have lookupEachConcrete : ∀ pair, pair ∈ concretePairs →
      lookup pair.1.name holes = some pair.2 := by
    intro pair member
    simp only [concretePairs, List.mem_map] at member
    obtain ⟨abstractPair, abstractMember, pairEq⟩ := member
    subst pair
    simpa [holes, concretePairs, List.map_map, Function.comp_def,
      instantiateAtom] using lookupEach abstractPair abstractMember
  have copied : copyWithMacros (macroNames [(0, rule)]) (pairs.length + 2)
      0 holes [] 9 (.list (concretePairs.map (fun pair => .atom pair.1))) =
        some (output, 9) := by
    have atomPairs : ∀ pair, pair ∈ concretePairs →
        lookup pair.1.name holes = some pair.2 := lookupEachConcrete
    have enough : concretePairs.length + 1 ≤ pairs.length + 1 := by
      simp [concretePairs]
    have many := copyManyWithMacros_hole_atom_pairs (macroNames [(0, rule)])
      0 9 (pairs.length + 1) holes concretePairs atomPairs enough
    have headSafe : counterNeutralListHead (macroNames [(0, rule)])
        (concretePairs.map (fun pair => .atom pair.1)) = true := by
      simpa [rule, concretePairs, concreteHead, capturedListRule,
        instantiateTree, instantiateAtom, List.map_map, Function.comp_def] using dispatch
    have manyRun : (operations (macroNames [(0, rule)]) (pairs.length + 1)).copyMany
        0 holes [] 9 (concretePairs.map (fun pair => .atom pair.1)) =
          some (concretePairs.map Prod.snd, 9) := by
      simpa [copyManyWithMacros] using many
    change (operations (macroNames [(0, rule)]) ((pairs.length + 1) + 1)).copy
      0 holes [] 9 (.list (concretePairs.map (fun pair => .atom pair.1))) =
        some (output, 9)
    rw [copyNeutralList_uses_copyMany (macroNames [(0, rule)])
      (pairs.length + 1) 0 holes [] 9
      (concretePairs.map (fun pair => .atom pair.1)) headSafe]
    simp [manyRun, output]
  have checker : ExpansionCertificate.checkStep [(0, rule)] 0
      (pairs.length + 2) 9 9 rule input output = true := by
    simp [ExpansionCertificate.checkStep, matched, copied]
  change ExpansionCertificate.checkStep [(0, rule)] 0
    (pairs.length + 2) 9 9 rule input output = true
  exact checker

/-- The arbitrary-arity captured-list checker theorem yields an actual finite
macro-step in the repository's `Expands` semantics. -/
theorem expands_captured_list_body_instantiation
    (code : BindingCode) (pairs : List (AbstractAtom × AbstractTree))
    (lookupEach : ∀ pair, pair ∈ pairs →
      lookup pair.1.name
        (pairs.map fun item => (item.1.name, instantiateTree code item.2)) =
        some (instantiateTree code pair.2))
    (dispatch : counterNeutralListHead
      (macroNames [(0, instantiateCapturedListRule code pairs)])
      (pairs.map fun pair => .atom (instantiateAtom code pair.1)) = true) :
    Expands [(0, instantiateCapturedListRule code pairs)]
      (instantiateCapturedListInput code pairs)
      (instantiateCapturedListOutput code pairs) := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound
      (checkStep_captured_list_body_instantiation code pairs lookupEach dispatch)
  exact Expands.macroStep 0 (pairs.length + 2) 9 9
    (instantiateCapturedListRule code pairs)
    (instantiateCapturedListInput code pairs) template
    (instantiateCapturedListOutput code pairs) holes member matched copied

/-- A non-hole, non-renamed atom preserves its instantiated binding identity
through literal copying; only its definition origin is updated to the active
macro origin, exactly as in `MacroContractPreservation`. -/
theorem copyWithMacros_literal_atom_instantiation
    (code : BindingCode) (macros : List String) (fuel origin fresh : Nat)
    (holes : List (String × AbstractTree)) (renames : Renames)
    (atom : AbstractAtom)
    (notHole : (lookup atom.name (instantiateAbstractHoles code holes)).isNone = true)
    (notRenamed : lookup atom.name renames = none) :
    copyWithMacros macros (fuel + 1) origin
      (instantiateAbstractHoles code holes) renames fresh
      (.atom (instantiateAtom code atom)) =
        some (.atom { instantiateAtom code atom with origin := some origin }, fresh) := by
  apply NLisp.MacroContractPreservation.copyWithMacros_literal_fuel_renames
    macros fuel origin (instantiateAbstractHoles code holes) renames fresh
    (instantiateAtom code atom)
  · simpa [instantiateAtom] using notHole
  · exact notRenamed

/-- Every successful C binder allocates the first relative generated offset
after its input counter. This is the single-binder case of the fresh-profile
transport needed for lambda, let, and match composition. -/
theorem binder_success_generated_offset_zero
    (holes : Holes) (renames : Renames) (fresh : Nat)
    (tree copied : Tree) (names : Renames) (final : Nat)
    (accepted : binder holes renames fresh tree = some (copied, names, final)) :
    ∃ atom, copied = .atom atom ∧ final = fresh + 1 ∧
      atom.token = instantiateGeneratedToken fresh 0 := by
  obtain ⟨atom, shape, finalCounter, token⟩ :=
    NLisp.CMacroCopy.binder_success_counter holes renames fresh tree copied names final accepted
  refine ⟨atom, shape, finalCounter, ?_⟩
  rw [token]
  simp [instantiateGeneratedToken, freshToken]
  omega

theorem binder_success_records_rename
    (holes : Holes) (renames : Renames) (fresh : Nat) (source : Atom)
    (copied : Tree) (finalRenames : Renames) (final : Nat)
    (accepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom, copied = .atom atom ∧ final = fresh + 1 ∧
      finalRenames = (source.name, atom) :: renames := by
  cases source with
  | mk name origin token =>
      simp only [binder] at accepted
      split at accepted
      · simp at accepted
      · simp only [Option.some.injEq, Prod.mk.injEq, Tree.atom.injEq] at accepted
        rcases accepted with ⟨rfl, rfl, rfl⟩
        exact ⟨_, rfl, rfl, rfl⟩

/-- A body reference whose spelling is present in the copier's rename
environment resolves to the stored generated identity and consumes no fresh
counter. This is the operational reference side of binder transport. -/
theorem copyWithMacros_renamed_atom_identity
    (code : BindingCode) (macros : List String) (fuel origin fresh : Nat)
    (holes : Holes) (renames : Renames) (reference : AbstractAtom)
    (renamed : Atom)
    (renameFound : lookup reference.name renames = some renamed) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.atom (instantiateAtom code reference)) =
        some (.atom ⟨renamed.name, reference.origin, renamed.token⟩, fresh) := by
  simp [copyWithMacros, operations, instantiateAtom, renameFound]

/-- A successful rename lookup implements an abstract reference exactly when
the stored binder keeps the reference spelling and its token realizes the
reference's abstract binding. This states the binding-preservation condition
needed to compose generated-binder evidence with reference copying. -/
theorem copyWithMacros_renamed_atom_abstract_identity
    (code : BindingCode) (macros : List String) (fuel origin fresh : Nat)
    (holes : Holes) (renames : Renames) (reference : AbstractAtom)
    (renamed : Atom)
    (renameFound : lookup reference.name renames = some renamed)
    (sameName : renamed.name = reference.name)
    (sameBinding : code.realize reference.binding = renamed.token) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.atom (instantiateAtom code reference)) =
        some (.atom (instantiateAtom code reference), fresh) := by
  rw [copyWithMacros_renamed_atom_identity code macros fuel origin fresh holes
    renames reference renamed renameFound]
  simp [instantiateAtom, sameName, sameBinding]

theorem copyWithMacros_renamed_concrete_atom
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (reference renamed : Atom)
    (renameFound : lookup reference.name renames = some renamed) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh (.atom reference) =
      some (.atom ⟨renamed.name, reference.origin, renamed.token⟩, fresh) := by
  simp [copyWithMacros, operations, lookup, renameFound]

/-- A concrete rename reference implements its witnessed abstract binding:
when the rename entry keeps the reference's spelling and token, the copied
atom is the realization of `abstractAtomUsing` under the same instantiation.
This connects the existing rename-environment operation directly to binding
identity preservation. -/
theorem copyWithMacros_renamed_atom_binding_witness
    (instantiation : BindingInstantiation) (macros : List String)
    (fuel origin fresh : Nat) (holes : Holes) (renames : Renames)
    (reference renamed : Atom)
    (witness : BindingWitness instantiation reference.token)
    (renameFound : lookup reference.name renames = some renamed)
    (sameName : renamed.name = reference.name)
    (sameToken : renamed.token = reference.token) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh (.atom reference) =
      some (.atom (realizeAtom instantiation
        (abstractAtomUsing instantiation reference witness)), fresh) := by
  rw [copyWithMacros_renamed_concrete_atom macros fuel origin fresh holes
    renames reference renamed renameFound]
  rw [realizeAtom_abstractAtomUsing]
  simp [sameName, sameToken]

/-- Resolve a source occurrence through the actual rename environment, then
interpret the emitted token as the abstract binding witnessed by that rename
target. The source occurrence's original token is irrelevant after lexical
resolution; this is the form needed for references to generated binders. -/
theorem copyWithMacros_renamed_reference_realizes_binding
    (instantiation : BindingInstantiation) (macros : List String)
    (fuel origin fresh : Nat) (holes : Holes) (renames : Renames)
    (reference renamed : Atom) (binding : AbstractBinding)
    (bindingRealized : instantiation.realize binding = renamed.token)
    (renameFound : lookup reference.name renames = some renamed) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh (.atom reference) =
      some (.atom (realizeAtom instantiation
        ⟨renamed.name, reference.origin, binding⟩), fresh) := by
  rw [copyWithMacros_renamed_concrete_atom macros fuel origin fresh holes
    renames reference renamed renameFound]
  simp [realizeAtom, bindingRealized]

/-- Sequential decomposition of a successful pattern copy at successor fuel.
This exposes each binder call and the exact tail environment/counter. -/
theorem copyPatternWithMacros_cons_parts_succ
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (head : Tree) (tail : List Tree) (copied : List Tree)
    (finalRenames : Renames) (final : Nat)
    (accepted : copyPatternWithMacros macros (fuel + 1) holes renames fresh
      (head :: tail) = some (copied, finalRenames, final)) :
    ∃ headCopied tailCopied names middle,
      binder holes renames fresh head = some (headCopied, names, middle) ∧
      copyPatternWithMacros macros fuel holes names middle tail =
        some (tailCopied, finalRenames, final) ∧
      copied = headCopied :: tailCopied := by
  simp only [copyPatternWithMacros, operations] at accepted
  generalize binderResult : binder holes renames fresh head = binderOption at accepted
  cases binderOption with
  | none => simp [binderResult] at accepted
  | some binderPair =>
      rcases binderPair with ⟨headCopied, names, binderFinal⟩
      generalize tailResult : (operations macros fuel).copyPattern holes names
        binderFinal tail = tailOption at accepted
      cases tailOption with
      | none => simp [binderResult, tailResult] at accepted
      | some tailPair =>
          rcases tailPair with ⟨tailCopied, endNames, endCounter⟩
          have acceptedParts := accepted
          simp [binderResult, tailResult] at acceptedParts
          rcases acceptedParts with ⟨copiedEq, namesEq, finalEq⟩
          have tailAccepted : copyPatternWithMacros macros fuel holes names binderFinal tail =
              some (tailCopied, finalRenames, final) := by
            change (operations macros fuel).copyPattern holes names binderFinal tail = _
            simpa [namesEq, finalEq] using tailResult
          refine Exists.intro headCopied ?_
          refine Exists.intro tailCopied ?_
          refine Exists.intro names ?_
          refine Exists.intro binderFinal ?_
          constructor
          · rfl
          constructor
          · exact tailAccepted
          · exact copiedEq.symm

/-- Assemble a successor-fuel pattern copy from one binder step and its tail
copy, the converse of `copyPatternWithMacros_cons_parts_succ`. -/
theorem copyPatternWithMacros_cons_build_succ
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (head : Tree) (tail : List Tree)
    (headCopied : Tree) (tailCopied : List Tree) (names : Renames)
    (middle final : Nat)
    (headAccepted : binder holes renames fresh head = some (headCopied, names, middle))
    (tailAccepted : copyPatternWithMacros macros fuel holes names middle tail =
      some (tailCopied, names, final)) :
    copyPatternWithMacros macros (fuel + 1) holes renames fresh (head :: tail) =
      some (headCopied :: tailCopied, names, final) := by
  change (do
    let (head', names', middle') ← binder holes renames fresh head
    let (tail', names'', final') ←
      (operations macros fuel).copyPattern holes names' middle' tail
    pure (head' :: tail', names'', final')) = _
  rw [headAccepted]
  change (do
    let (tail', names'', final') ←
      (operations macros fuel).copyPattern holes names middle tail
    pure (headCopied :: tail', names'', final')) = _
  have tailAccepted' : (operations macros fuel).copyPattern holes names middle tail =
      some (tailCopied, names, final) := by
    simpa [copyPatternWithMacros] using tailAccepted
  rw [tailAccepted']
  rfl

/-- Rename entries left by a successful pattern copy, in the stack order used
by `copyPatternWithMacros`: later binders precede earlier binders. -/
def patternBinderRenamePairs : List Atom → List Atom → List (String × Atom)
  | [], _ => []
  | _, [] => []
  | source :: sources, copied :: copies =>
      patternBinderRenamePairs sources copies ++ [(source.name, copied)]

/-- Binding rows whose names are atoms. This is the let-row analogue of an
atom-only pattern and keeps the source binder sequence available while the
production `copyBindingsWithMacros` operation is decomposed. -/
inductive AtomBindingRows : List Tree → List Atom → Prop where
  | nil : AtomBindingRows [] []
  | cons (source : Atom) (typ value : Tree) (tail : List Tree)
      (sources : List Atom) (tailRows : AtomBindingRows tail sources) :
      AtomBindingRows
        (.list [.list [.atom source, typ], value] :: tail) (source :: sources)

theorem AtomBindingRows.bindingTokens {rows : List Tree} {atoms : List Atom}
    (proof : AtomBindingRows rows atoms) :
    bindingTokens rows = atoms.map Atom.token := by
  induction proof with
  | nil => rfl
  | cons source typ value tail sources tailRows ih =>
      change source.token :: NLisp.CMacroCopy.bindingTokens tail =
        source.token :: sources.map Atom.token
      rw [ih]

/-- Successful sequential let-binding copying leaves exactly the generated
source-to-copy renames on the environment stack. The entries are in reverse
source order because each later binder is prepended. -/
theorem copyBindingsWithMacros_atom_environment
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (outside names : Renames) (fresh : Nat) (bindings outputs : List Tree)
    (sources : List Atom) (finalNames : Renames) (final : Nat)
    (rows : AtomBindingRows bindings sources)
    (accepted : copyBindingsWithMacros macros fuel origin holes outside names fresh bindings =
      some (outputs, finalNames, final)) :
    ∃ copiedAtoms,
      AtomBindingRows outputs copiedAtoms ∧ copiedAtoms.length = sources.length ∧
      finalNames = patternBinderRenamePairs sources copiedAtoms ++ names := by
  induction rows generalizing fuel names fresh outputs finalNames final with
  | nil =>
      cases fuel with
      | zero => simp [copyBindingsWithMacros, operations] at accepted
      | succ fuel =>
          simp only [copyBindingsWithMacros, operations] at accepted
          have tupleEq := Option.some.inj accepted
          have outputEq : outputs = [] := by
            simpa using (congrArg Prod.fst tupleEq).symm
          have namesEq : finalNames = names := by
            simpa using (congrArg (fun result : List Tree × Renames × Nat => result.2.1)
              tupleEq).symm
          subst outputs
          subst finalNames
          exact ⟨[], .nil, rfl, by simp [patternBinderRenamePairs]⟩
  | @cons source typ value tail sources tailRows ih =>
      cases fuel with
      | zero => simp [copyBindingsWithMacros, operations] at accepted
      | succ fuel =>
          obtain ⟨copiedName, names', next, copiedValue, afterValue, copiedTail,
            tailNames, binderAccepted, _valueAccepted, tailAccepted, outputShape,
            tailNamesEq⟩ :=
            NLisp.MacroTermination.copyBindingsWithMacros_cons_parts macros fuel
              origin holes outside names finalNames fresh final (.atom source) typ value tail outputs
              accepted
          obtain ⟨generated, generatedShape, namesShape, _nextEq⟩ :=
            binder_atom_success_records_lookup holes names fresh source copiedName names' next
              binderAccepted
          obtain ⟨tailAtoms, tailRowsShape, tailLength, tailEnvEq⟩ :=
            ih (fuel := fuel) (names := names') (fresh := afterValue)
              (outputs := copiedTail) (finalNames := tailNames) (final := final)
              (by simpa [copyBindingsWithMacros] using tailAccepted)
          have copiedShape : outputs =
              .list [.list [.atom generated, typ], copiedValue] :: copiedTail := by
            rw [outputShape, generatedShape]
          refine ⟨generated :: tailAtoms, ?_, ?_, ?_⟩
          · rw [copiedShape]
            exact .cons generated typ copiedValue copiedTail tailAtoms tailRowsShape
          · simp [tailLength]
          · calc
              finalNames = tailNames := tailNamesEq.symm
              _ = patternBinderRenamePairs sources tailAtoms ++ names' := tailEnvEq
              _ = patternBinderRenamePairs sources tailAtoms ++
                    (source.name, generated) :: names := by rw [namesShape]
              _ = patternBinderRenamePairs (source :: sources) (generated :: tailAtoms) ++ names := by
                    simp [patternBinderRenamePairs, List.append_assoc]

/-- Every successful copy of an atom-only pattern records exactly the emitted
atoms in the final rename environment and advances the counter by the number
of binders. No distinct-name assumption is needed for the environment shape;
callers that need every name to resolve to its own binder must additionally
exclude shadowing. -/
theorem copyPatternWithMacros_atom_environment
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (sources : List Atom) (copied : List Tree)
    (finalRenames : Renames) (final : Nat)
    (accepted : copyPatternWithMacros macros fuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final)) :
    ∃ copiedAtoms,
      copied = copiedAtoms.map Tree.atom ∧
      finalRenames = patternBinderRenamePairs sources copiedAtoms ++ renames ∧
      copiedAtoms.length = sources.length ∧
      final = fresh + sources.length := by
  induction fuel generalizing holes renames fresh sources copied finalRenames final with
  | zero => simp [copyPatternWithMacros, operations] at accepted
  | succ fuel ih =>
      cases sources with
      | nil =>
          simp only [List.map_nil, copyPatternWithMacros, operations] at accepted
          rcases Option.some.inj accepted with ⟨rfl, rfl, rfl⟩
          exact ⟨[], rfl, rfl, rfl, rfl⟩
      | cons source tail =>
          obtain ⟨headCopied, tailCopied, names, middle, binderAccepted,
              tailAccepted, outputShape⟩ :=
            copyPatternWithMacros_cons_parts_succ macros fuel holes renames fresh
              (.atom source) (tail.map Tree.atom) copied finalRenames final (by
                simpa using accepted)
          obtain ⟨headAtom, headShape, counterStep, renameStep⟩ :=
            binder_success_records_rename holes renames fresh source headCopied
              names middle binderAccepted
          have tailAccepted' : copyPatternWithMacros macros fuel holes
              ((source.name, headAtom) :: renames) (fresh + 1)
              (tail.map Tree.atom) = some (tailCopied, finalRenames, final) := by
            simpa [headShape, counterStep, renameStep] using tailAccepted
          obtain ⟨tailAtoms, tailShape, tailEnvironment, tailCounter⟩ :=
            ih holes ((source.name, headAtom) :: renames) (fresh + 1) tail
              tailCopied finalRenames final tailAccepted'
          refine ⟨headAtom :: tailAtoms, ?_, ?_, ?_, ?_⟩
          · rw [outputShape, headShape, tailShape]
            simp
          · calc
              finalRenames = patternBinderRenamePairs tail tailAtoms ++
                  ((source.name, headAtom) :: renames) := tailEnvironment
              _ = patternBinderRenamePairs (source :: tail) (headAtom :: tailAtoms) ++
                    renames := by
                simp [patternBinderRenamePairs, List.append_assoc]
          · simp [tailCounter.1]
          · calc
              final = fresh + 1 + tail.length := tailCounter.2
              _ = fresh + (tail.length + 1) := by omega

def patternBinderCopyLookup (name : String) : List Atom → List Atom → Option Atom
  | [], _ => none
  | _ :: _, [] => none
  | source :: sources, copied :: copies =>
      if name = source.name then some copied
      else patternBinderCopyLookup name sources copies

/-- Lookup result for an atom-only pattern using the rename stack's actual
shadowing order. Later binders are checked first; the returned offset is the
position of the selected copied binder in the emitted pattern. -/
def patternBinderStackLookup (name : String) : List Atom → List Atom →
    Option (Atom × Nat)
  | [], _ => none
  | _ :: _, [] => none
  | source :: sources, copied :: copies =>
      match patternBinderStackLookup name sources copies with
      | some (binder, offset) => some (binder, offset + 1)
      | none => if name = source.name then some (copied, 0) else none

theorem stringList_contains_eq_true_of_mem (items : List String) (name : String)
    (member : name ∈ items) : items.contains name = true := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      rcases member with equal | member
      · simp [List.contains, equal]
      · have tailContains := ih member
        simp [List.contains, List.elem, tailContains]
        cases name == head <;> rfl

theorem copyMacroLookup_append (name : String) (left right : List (String × Atom)) :
    lookup name (left ++ right) =
      match lookup name left with
      | some atom => some atom
      | none => lookup name right := by
  induction left with
  | nil => simp [lookup]
  | cons entry tail ih =>
      rcases entry with ⟨key, value⟩
      by_cases same : name = key
      · simp [lookup, same]
      · simp [lookup, same, ih]

theorem patternBinderRenamePairs_lookup_none_of_absent
    (name : String) (sources copies : List Atom)
    (absent : ∀ source, source ∈ sources → name ≠ source.name) :
    lookup name (patternBinderRenamePairs sources copies) = none := by
  induction sources generalizing copies with
  | nil => simp [patternBinderRenamePairs, lookup]
  | cons source tail ih =>
      cases copies with
      | nil => simp [patternBinderRenamePairs, lookup]
      | cons copied copies =>
          have headAbsent : name ≠ source.name := absent source (by simp)
          have tailAbsent : ∀ item, item ∈ tail → name ≠ item.name := by
            intro item member
            exact absent item (by simp [member])
          rw [patternBinderRenamePairs, copyMacroLookup_append,
            ih copies tailAbsent]
          simp [lookup, headAbsent]

theorem lookup_patternBinderRenamePairs_eq
    (name : String) (sources copies : List Atom)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true) :
    lookup name (patternBinderRenamePairs sources copies) =
      patternBinderCopyLookup name sources copies := by
  induction sources generalizing copies with
  | nil => cases copies <;> simp [patternBinderRenamePairs, patternBinderCopyLookup, lookup]
  | cons source tail ih =>
      cases copies with
      | nil => simp [patternBinderRenamePairs, patternBinderCopyLookup, lookup]
      | cons copied copies =>
          have distinctParts := distinct
          simp only [List.map_cons, Lexical.distinctNames, Bool.and_eq_true] at distinctParts
          rcases distinctParts with ⟨headFresh, tailDistinct⟩
          by_cases same : name = source.name
          · have absent : ∀ item, item ∈ tail → name ≠ item.name := by
              intro item member equal
              have itemName : item.name ∈ tail.map Atom.name := by
                exact List.mem_map.mpr ⟨item, member, rfl⟩
              have sourceName : source.name ∈ tail.map Atom.name := by
                simpa [same, equal.symm] using itemName
              have containsSource := stringList_contains_eq_true_of_mem
                (tail.map Atom.name) source.name sourceName
              have headNotContains : (tail.map Atom.name).contains source.name = false := by
                simpa [Lexical.distinctNames, List.map_cons] using headFresh
              have noSource : ¬ source.name ∈ tail.map Atom.name := by
                intro _
                have contradiction : true = false := containsSource.symm.trans headNotContains
                cases contradiction
              exact (noSource sourceName).elim
            have tailNone := patternBinderRenamePairs_lookup_none_of_absent
              name tail copies absent
            rw [patternBinderRenamePairs, copyMacroLookup_append, tailNone]
            simp [lookup, patternBinderCopyLookup, same]
          · rw [patternBinderRenamePairs, copyMacroLookup_append]
            rw [ih copies tailDistinct]
            cases result : patternBinderCopyLookup name tail copies <;>
              simp [result, lookup, same, patternBinderCopyLookup]

/-- Rename-pair lookup agrees with a positional lookup that models shadowing,
without requiring the source binder names to be distinct. -/
theorem lookup_patternBinderRenamePairs_eq_stack
    (name : String) (sources copies : List Atom) :
    lookup name (patternBinderRenamePairs sources copies) =
      (patternBinderStackLookup name sources copies).map Prod.fst := by
  induction sources generalizing copies with
  | nil => cases copies <;> simp [patternBinderRenamePairs, patternBinderStackLookup, lookup]
  | cons source tail ih =>
      cases copies with
      | nil => simp [patternBinderRenamePairs, patternBinderStackLookup, lookup]
      | cons copied copies =>
          simp only [patternBinderRenamePairs, copyMacroLookup_append]
          rw [ih copies]
          cases tailResult : patternBinderStackLookup name tail copies with
          | some selected =>
              cases selected with
              | mk binder offset =>
                  simp [patternBinderStackLookup, tailResult]
          | none =>
              by_cases same : name = source.name
              · subst name
                simp [patternBinderStackLookup, tailResult, lookup]
              · simp [patternBinderStackLookup, tailResult, same, lookup]

/-- A used source name selects some binder in a sufficiently long copied
pattern. The stack-aware offset identifies the innermost (last) matching
declaration when names are shadowed. -/
theorem patternBinderStackLookup_offset_bound
    (name : String) : ∀ (sources copies : List Atom) (binder : Atom)
    (offset : Nat),
      patternBinderStackLookup name sources copies = some (binder, offset) →
      offset < sources.length := by
  intro sources
  induction sources with
  | nil => simp [patternBinderStackLookup]
  | cons source tail ih =>
      intro copies binder offset found
      cases copies with
      | nil => simp [patternBinderStackLookup] at found
      | cons copied copies =>
          cases tailFound : patternBinderStackLookup name tail copies with
          | some selected =>
              cases selected with
              | mk selectedBinder selectedOffset =>
                  simp only [patternBinderStackLookup, tailFound] at found
                  have fields := Option.some.inj found
                  have offsetEq := congrArg Prod.snd fields
                  simp at offsetEq
                  have tailBound := ih copies selectedBinder selectedOffset tailFound
                  simp only [List.length_cons]
                  omega
          | none =>
              simp only [patternBinderStackLookup, tailFound] at found
              split at found
              · have fields := Option.some.inj found
                have offsetEq := congrArg Prod.snd fields
                simp at offsetEq
                simp only [List.length_cons]
                omega
              · cases found

theorem patternBinderStackLookup_some_of_name_mem
    (name : String) (sources copies : List Atom)
    (lengthBound : sources.length ≤ copies.length)
    (member : name ∈ sources.map Atom.name) :
    ∃ binder offset,
      patternBinderStackLookup name sources copies = some (binder, offset) ∧
      offset < sources.length := by
  induction sources generalizing copies with
  | nil => simp at member
  | cons source tail ih =>
      cases copies with
      | nil => simp at lengthBound
      | cons copied copies =>
          have tailBound : tail.length ≤ copies.length := by
            simp at lengthBound
            omega
          cases tailResult : patternBinderStackLookup name tail copies with
          | some selected =>
              rcases selected with ⟨binder, offset⟩
              have offsetBound := patternBinderStackLookup_offset_bound name
                tail copies binder offset tailResult
              refine ⟨binder, offset + 1, ?_, ?_⟩
              · simp [patternBinderStackLookup, tailResult]
              · simp only [List.length_cons]
                omega
          | none =>
              have memberParts : name = source.name ∨ name ∈ tail.map Atom.name := by
                simpa [List.map_cons, List.mem_cons] using member
              rcases memberParts with same | tailMember
              · subst name
                refine ⟨copied, 0, ?_, by simp⟩
                simp [patternBinderStackLookup, tailResult]
              · obtain ⟨binder, offset, found, offsetBound⟩ :=
                  ih copies tailBound tailMember
                rw [tailResult] at found
                cases found

theorem patternBinderStackLookup_some_implies_name_mem
    (name : String) : ∀ (sources copies : List Atom) (binder : Atom)
    (offset : Nat),
      patternBinderStackLookup name sources copies = some (binder, offset) →
      name ∈ sources.map Atom.name := by
  intro sources
  induction sources with
  | nil => simp [patternBinderStackLookup]
  | cons source tail ih =>
      intro copies binder offset found
      cases copies with
      | nil => simp [patternBinderStackLookup] at found
      | cons copied copies =>
          cases tailResult : patternBinderStackLookup name tail copies with
          | some selected =>
              rcases selected with ⟨tailBinder, tailOffset⟩
              have tailMember := ih copies tailBinder tailOffset tailResult
              simp [List.map_cons, List.mem_cons, tailMember]
          | none =>
              simp only [patternBinderStackLookup, tailResult] at found
              split at found
              · simp [List.map_cons, List.mem_cons] at found
                rcases found with ⟨rfl, rfl⟩
                simp only [List.map_cons, List.mem_cons]
                exact Or.inl (by assumption)
              · cases found

/-- The position returned by shadowing lookup is the source binder position
for that spelling, so it can be used to select the parallel typed descriptor. -/
theorem patternBinderStackLookup_name_at_offset
    (name : String) : ∀ (sources copies : List Atom) (binder : Atom)
    (offset : Nat),
      patternBinderStackLookup name sources copies = some (binder, offset) →
      (sources.map Atom.name).get? offset = some name := by
  intro sources
  induction sources with
  | nil => simp [patternBinderStackLookup]
  | cons source tail ih =>
      intro copies binder offset selected
      cases copies with
      | nil => simp [patternBinderStackLookup] at selected
      | cons copied copies =>
          cases tailResult : patternBinderStackLookup name tail copies with
          | some tailSelected =>
              rcases tailSelected with ⟨tailBinder, tailOffset⟩
              simp only [patternBinderStackLookup, tailResult] at selected
              have fields := Option.some.inj selected
              have binderEq := congrArg Prod.fst fields
              have offsetEq := congrArg Prod.snd fields
              simp at binderEq offsetEq
              subst binder
              subst offset
              have tailAt := ih copies tailBinder tailOffset tailResult
              simpa using tailAt
          | none =>
              simp only [patternBinderStackLookup, tailResult] at selected
              split at selected
              · have fields := Option.some.inj selected
                have binderEq := congrArg Prod.fst fields
                have offsetEq := congrArg Prod.snd fields
                simp at binderEq offsetEq
                subst binder
                subst offset
                simp only [List.map_cons, List.get?_cons_zero]
                simpa using (show name = source.name by assumption).symm
              · cases selected

/-- The stack-selected binder in a flat atom pattern is the generated token
at its selected source position. Unlike the positional lookup theorem, this
chooses the last occurrence of a duplicated name, matching shadowing. -/
theorem patternBinderStackLookup_token_offset
    (name : String) (sources copies : List Atom) (fresh : Nat)
    (copyLength : copies.length = sources.length)
    (tokenProfile : copies.map Atom.token = counterTokens fresh copies.length)
    (nameMember : name ∈ sources.map Atom.name) :
    ∃ binder offset,
      patternBinderStackLookup name sources copies = some (binder, offset) ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset := by
  induction sources generalizing copies fresh with
  | nil => simp at nameMember
  | cons source tail ih =>
      cases copies with
      | nil => simp at copyLength
      | cons copied copies =>
          have tailLength : copies.length = tail.length := by
            simp at copyLength
            omega
          have tokenParts :
              copied.token :: copies.map Atom.token =
                (3 * (fresh + 1) + 2) :: counterTokens (fresh + 1) copies.length := by
            simpa [counterTokens] using tokenProfile
          have headToken := (List.cons.inj tokenParts).1
          have tailTokens := (List.cons.inj tokenParts).2
          have memberParts : name = source.name ∨ name ∈ tail.map Atom.name := by
            simpa [List.map_cons, List.mem_cons] using nameMember
          cases tailResult : patternBinderStackLookup name tail copies with
          | some selected =>
              rcases selected with ⟨tailBinder, tailOffset⟩
              have tailMember := patternBinderStackLookup_some_implies_name_mem
                name tail copies tailBinder tailOffset tailResult
              obtain ⟨binder, offset, found, offsetBound, tokenEq⟩ :=
                ih copies (fresh + 1) tailLength tailTokens
                  tailMember
              rw [tailResult] at found
              have fields := Option.some.inj found
              have binderEq := congrArg Prod.fst fields
              have offsetEq := congrArg Prod.snd fields
              simp at binderEq offsetEq
              subst binder
              subst offset
              refine ⟨tailBinder, tailOffset + 1, ?_, ?_, ?_⟩
              · simp [patternBinderStackLookup, tailResult]
              · simp only [List.length_cons]
                omega
              · have shifted := instantiateGeneratedToken_shift fresh 1 tailOffset
                rw [← shifted]
                exact tokenEq
          | none =>
              rcases memberParts with same | tailMember
              · subst name
                refine ⟨copied, 0, ?_, by simp, ?_⟩
                · simp [patternBinderStackLookup, tailResult]
                · simpa [instantiateGeneratedToken, freshToken] using headToken
              · obtain ⟨_binder, _offset, found, _offsetBound, _tokenEq⟩ :=
                  ih copies (fresh + 1) tailLength tailTokens tailMember
                rw [tailResult] at found
                cases found

/-- A shadowing-selected position in a flat atom pattern selects the
same-position typed generated descriptor when interface metadata was
materialized in pattern order. The source spelling, generated offset, type,
and scope path therefore remain attached to one descriptor despite duplicate
names. -/
theorem patternBinderStackLookup_materialized_typed_descriptor
    (sources copies : List Atom) (name : String) (binder : Atom) (index : Nat)
    (metadata : List GeneratedBindingMetadata) (descriptors : List GeneratedBinding)
    (metadataNames : metadata.map GeneratedBindingMetadata.name =
      sources.map Atom.name)
    (materialized : materializeGeneratedBindings (sequentialBinderOffsets sources.length)
      metadata = some descriptors)
    (selected : patternBinderStackLookup name sources copies = some (binder, index)) :
    ∃ descriptor item,
      descriptors.get? index = some descriptor ∧
      metadata.get? index = some item ∧
      descriptor.offset = index ∧ descriptor.name = name ∧
      descriptor.type = item.type ∧ descriptor.scopePath = item.scopePath := by
  have indexBound := patternBinderStackLookup_offset_bound name sources copies
    binder index selected
  have sourceName := patternBinderStackLookup_name_at_offset name sources copies
    binder index selected
  have aligned := materializeGeneratedBindings_get?_correspondence
    (sequentialBinderOffsets sources.length) metadata descriptors materialized index
  have namesAt : (metadata.get? index).map GeneratedBindingMetadata.name = some name := by
    calc
      (metadata.get? index).map GeneratedBindingMetadata.name =
          (metadata.map GeneratedBindingMetadata.name).get? index := by
            rw [List.get?_map]
      _ = (sources.map Atom.name).get? index :=
        congrArg (fun entries => entries.get? index) metadataNames
      _ = some name := sourceName
  obtain ⟨item, itemAt, itemName⟩ : ∃ item, metadata.get? index = some item ∧
      item.name = name := by
    cases itemResult : metadata.get? index with
    | none => simp [itemResult] at namesAt
    | some item =>
        have nameEq : item.name = name := by
          exact Option.some.inj (by simpa [itemResult] using namesAt)
        exact ⟨item, rfl, nameEq⟩
  cases descriptorResult : descriptors.get? index with
  | none =>
      have offsetAt := aligned.1
      rw [descriptorResult, sequentialBinderOffsets_get? sources.length index indexBound] at offsetAt
      simp at offsetAt
  | some descriptor =>
      have offsetAt := aligned.1
      rw [descriptorResult, sequentialBinderOffsets_get? sources.length index indexBound] at offsetAt
      have offsetEq := Option.some.inj offsetAt
      have fieldsAt := aligned.2
      rw [descriptorResult, itemAt] at fieldsAt
      have fieldsEq := Option.some.inj fieldsAt
      refine ⟨descriptor, item, rfl, itemAt, offsetEq, ?_, ?_, ?_⟩
      · calc
          descriptor.name = item.name := congrArg GeneratedBindingMetadata.name fieldsEq
          _ = name := itemName
      · exact congrArg GeneratedBindingMetadata.type fieldsEq
      · exact congrArg GeneratedBindingMetadata.scopePath fieldsEq

/-- An arbitrary descriptor index in an actual checked match schedule keeps
its type/scope metadata and counter-relative offset together. This lifts the
flat-pattern lookup result to the globally materialized match interface; the
caller still supplies the proof that a case-local lookup position maps to
this global list index. -/
theorem materializedCheckedMatch_descriptor_at_index
    (interface result : BindingInterface) {macros : List String}
    {holes : Holes} {cases outputs : List Tree}
    {fuel origin fresh final : Nat} {names : Renames}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      checked.sources 0 = some metadata)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result)
    (copied : copyCasesWithMacros macros fuel origin holes names fresh cases =
      some (outputs, final))
    (index : Nat) (binder : GeneratedBinding)
    (binderAt : result.generated.binders.get? index = some binder) :
    ∃ item,
      metadata.get? index = some item ∧
      checked.offsetProfile.offsets.get? index = some binder.offset ∧
      item = ⟨binder.name, binder.type, binder.scopePath⟩ := by
  have aligned := materializedCheckedMatch_binders_match_copied_metadata
    interface result checked scrutineeType scopePath metadata extracted
    materialized copied
  have metadataAt := congrArg (fun entries => entries.get? index) aligned.1
  simp only [List.get?_map] at metadataAt
  rw [binderAt] at metadataAt
  have offsetAt := congrArg (fun entries => entries.get? index) aligned.2.1
  simp only [List.get?_map] at offsetAt
  rw [binderAt] at offsetAt
  refine ⟨⟨binder.name, binder.type, binder.scopePath⟩, ?_, ?_, rfl⟩
  · exact metadataAt.symm
  · exact offsetAt.symm

/-- End-to-end positional bridge for a shadowing-selected binder in one case
of an actual checked match schedule. Source-derived case names determine the
metadata row, the two schedule bases determine the global descriptor index
and copier offset, and successful C case copying supplies the concrete
materialized descriptor. -/
theorem patternBinderStackLookup_checkedMatch_typed_descriptor
    (interface result : BindingInterface) {macros : List String}
    {holes : Holes} {cases outputs : List Tree}
    {fuel origin fresh final : Nat} {renames : Renames}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (patternSources patternCopies : List Atom)
    (metadata : List GeneratedBindingMetadata)
    (sourceNames localNames : List String)
    (caseIndex patternLength indexBase offsetBase : Nat)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      checked.sources 0 = some metadata)
    (namesExtracted : extractTypedMatchBinderNamesFromSources checked.sources 0 =
      some sourceNames)
    (caseNamesExtracted : extractTypedMatchCaseBinderNamesFromSources
      checked.sources caseIndex = some localNames)
    (caseNamesMatch : localNames = patternSources.map Atom.name)
    (casePatternLength : patternSources.length = patternLength)
    (caseCount : (matchCaseBinderCounts checked.sources).get? caseIndex =
      some patternLength)
    (indexBaseEvidence : (matchCaseBinderIndexBases checked.sources).get? caseIndex =
      some indexBase)
    (offsetBaseEvidence : (matchCaseBinderOffsetBases checked.sources).get? caseIndex =
      some offsetBase)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result)
    (copied : copyCasesWithMacros macros fuel origin holes renames fresh cases =
      some (outputs, final))
    (name : String) (selectedAtom : Atom) (localIndex : Nat)
    (selected : patternBinderStackLookup name patternSources patternCopies =
      some (selectedAtom, localIndex))
    (binder : GeneratedBinding)
    (binderAt : result.generated.binders.get? (indexBase + localIndex) = some binder) :
    ∃ item,
      metadata.get? (indexBase + localIndex) = some item ∧
      binder.offset = offsetBase + localIndex ∧ binder.name = name ∧
      binder.type = item.type ∧ binder.scopePath = item.scopePath := by
  have selectedBound := patternBinderStackLookup_offset_bound name patternSources
    patternCopies selectedAtom localIndex selected
  have localBound : localIndex < localNames.length := by
    rw [caseNamesMatch]
    simpa using selectedBound
  have localBoundPattern : localIndex < patternLength := by
    rw [← casePatternLength]
    exact selectedBound
  have selectedSpelling := patternBinderStackLookup_name_at_offset name
    patternSources patternCopies selectedAtom localIndex selected
  have rowAt : localNames.get? localIndex =
      some name := by
    calc
      localNames.get? localIndex = (patternSources.map Atom.name).get? localIndex := by
        rw [caseNamesMatch]
      _ = some name := selectedSpelling
  have metadataNameAt := extractTypedMatchMetadataFromSources_get?_case_name
    checked.sources scrutineeType scopePath 0 caseIndex indexBase localIndex
    metadata sourceNames localNames
    extracted namesExtracted caseNamesExtracted indexBaseEvidence localBound
  rw [rowAt] at metadataNameAt
  obtain ⟨item, itemAt, descriptorOffsetAt, itemFields⟩ :=
    materializedCheckedMatch_descriptor_at_index interface result checked
      scrutineeType scopePath metadata extracted materialized copied
      (indexBase + localIndex) binder binderAt
  have itemNameAt : (some item).map GeneratedBindingMetadata.name = some name := by
    rw [← itemAt]
    exact metadataNameAt
  have itemName : item.name = name := by
    simpa using itemNameAt
  have scheduleOffset := matchCaseBinderOffsets_case_local_index checked.sources
    caseIndex patternLength indexBase offsetBase localIndex caseCount
    indexBaseEvidence offsetBaseEvidence localBoundPattern
  have descriptorOffset : binder.offset = offsetBase + localIndex := by
    have scheduleAt : checked.offsetProfile.offsets.get? (indexBase + localIndex) =
        some (offsetBase + localIndex) := by
      simpa [CheckedMatchCaseSchedule.offsetProfile, CheckedMatchCaseSchedule.offsets]
        using scheduleOffset
    exact Option.some.inj (descriptorOffsetAt.symm.trans scheduleAt)
  refine ⟨item, itemAt, descriptorOffset, ?_, ?_, ?_⟩
  · have itemBinderName := congrArg GeneratedBindingMetadata.name itemFields
    exact itemBinderName.symm.trans itemName
  · have itemBinderType := congrArg GeneratedBindingMetadata.type itemFields
    exact itemBinderType.symm
  · have itemBinderScope := congrArg GeneratedBindingMetadata.scopePath itemFields
    exact itemBinderScope.symm

/-- A successful copy of any flat atom-only pattern leaves a rename environment
whose lookup is exactly the source/copy positional lookup, provided source
names are distinct. This composes the operational copy schedule with the
general lookup equation; callers can use it to derive the rename premise for
each body reference without enumerating a fixed number of binders. -/
theorem copyPatternWithMacros_atom_environment_lookup
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (sources : List Atom) (copied : List Tree)
    (finalRenames : Renames) (final : Nat)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (accepted : copyPatternWithMacros macros fuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final)) :
    ∃ copiedAtoms,
      copied = copiedAtoms.map Tree.atom ∧
      finalRenames = patternBinderRenamePairs sources copiedAtoms ++ renames ∧
      copiedAtoms.length = sources.length ∧ final = fresh + sources.length ∧
      ∀ name, lookup name finalRenames =
        match patternBinderCopyLookup name sources copiedAtoms with
        | some atom => some atom
        | none => lookup name renames := by
  obtain ⟨copiedAtoms, copiedShape, namesShape, lengthShape, finalShape⟩ :=
    copyPatternWithMacros_atom_environment macros fuel holes renames fresh
      sources copied finalRenames final accepted
  refine ⟨copiedAtoms, copiedShape, namesShape, lengthShape, finalShape, ?_⟩
  intro name
  rw [namesShape, copyMacroLookup_append, lookup_patternBinderRenamePairs_eq
    name sources copiedAtoms distinct]

/-- Every source name in a sufficiently long positional binder/copy pair list
selects a copied atom. Distinctness is not needed for existence. -/
theorem patternBinderCopyLookup_some_of_name_mem
    (name : String) (sources copies : List Atom)
    (lengthBound : sources.length ≤ copies.length)
    (member : name ∈ sources.map Atom.name) :
    ∃ copied, patternBinderCopyLookup name sources copies = some copied := by
  induction sources generalizing copies with
  | nil => simp at member
  | cons source tail ih =>
      cases copies with
      | nil => simp at lengthBound
      | cons copied copies =>
          by_cases same : name = source.name
          · subst name
            exact ⟨copied, by simp [patternBinderCopyLookup]⟩
          · have tailMember : name ∈ tail.map Atom.name := by
              simpa [List.map_cons, List.mem_cons, same] using member
            have tailBound : tail.length ≤ copies.length := by
              simp at lengthBound
              omega
            obtain ⟨tailCopied, tailLookup⟩ := ih copies tailBound tailMember
            exact ⟨tailCopied, by simp [patternBinderCopyLookup, same, tailLookup]⟩

/-- Positional source/copy lookup carries the generated offset assigned by a
successful pattern-copy token profile. This relates the name-based lexical
lookup to allocation order without assuming a fixed number of binders. -/
theorem patternBinderCopyLookup_token_offset
    (name : String) (sources copies : List Atom) (fresh : Nat)
    (copyLength : copies.length = sources.length)
    (tokenProfile : copies.map Atom.token = counterTokens fresh copies.length)
    (nameMember : name ∈ sources.map Atom.name) :
    ∃ copied offset,
      patternBinderCopyLookup name sources copies = some copied ∧
      offset < sources.length ∧
      copied.token = instantiateGeneratedToken fresh offset := by
  induction sources generalizing copies fresh with
  | nil => simp at nameMember
  | cons source tail ih =>
      cases copies with
      | nil => simp at copyLength
      | cons copied copies =>
          have tailLength : copies.length = tail.length := by
            simp at copyLength
            omega
          have tokenParts :
              copied.token :: copies.map Atom.token =
                (3 * (fresh + 1) + 2) :: counterTokens (fresh + 1) copies.length := by
            simpa [counterTokens] using tokenProfile
          have headToken : copied.token = 3 * (fresh + 1) + 2 :=
            (List.cons.inj tokenParts).1
          have tailTokens : copies.map Atom.token =
              counterTokens (fresh + 1) copies.length :=
            (List.cons.inj tokenParts).2
          by_cases same : name = source.name
          · subst name
            refine ⟨copied, 0, ?_, ?_, ?_⟩
            · simp [patternBinderCopyLookup]
            · simp
            · simpa [instantiateGeneratedToken, freshToken] using headToken
          · have tailMember : name ∈ tail.map Atom.name := by
              simpa [List.map_cons, List.mem_cons, same] using nameMember
            obtain ⟨tailCopied, offset, lookupResult, offsetBound, tokenEq⟩ :=
              ih copies (fresh + 1) tailLength tailTokens tailMember
            refine ⟨tailCopied, offset + 1, ?_, ?_, ?_⟩
            · simp [patternBinderCopyLookup, same, lookupResult]
            · simpa using Nat.succ_lt_succ offsetBound
            · have shifted := instantiateGeneratedToken_shift fresh 1 offset
              rw [← shifted]
              exact tokenEq

/-- Positional lookup also transports a non-contiguous generated-token profile,
such as let binders whose initializers consume fresh counters. -/
theorem patternBinderCopyLookup_profiled_token_offset
    (name : String) (sources copies : List Atom) (offsets : List Nat) (fresh : Nat)
    (copyLength : copies.length = sources.length)
    (offsetLength : offsets.length = sources.length)
    (tokenProfile : copies.map Atom.token = offsets.map (instantiateGeneratedToken fresh))
    (nameMember : name ∈ sources.map Atom.name) :
    ∃ copied offset,
      patternBinderCopyLookup name sources copies = some copied ∧
      offset ∈ offsets ∧ copied.token = instantiateGeneratedToken fresh offset := by
  induction sources generalizing copies offsets with
  | nil => simp at nameMember
  | cons source tail ih =>
      cases copies with
      | nil => simp at copyLength
      | cons copied copies =>
          cases offsets with
          | nil => simp at offsetLength
          | cons offset offsets =>
              have tailCopyLength : copies.length = tail.length := by
                simp at copyLength
                omega
              have tailOffsetLength : offsets.length = tail.length := by
                simp at offsetLength
                omega
              have tokenParts : copied.token :: copies.map Atom.token =
                  instantiateGeneratedToken fresh offset ::
                    offsets.map (instantiateGeneratedToken fresh) := by
                simpa using tokenProfile
              have headToken := (List.cons.inj tokenParts).1
              have tailTokens := (List.cons.inj tokenParts).2
              by_cases same : name = source.name
              · subst name
                exact ⟨copied, offset, by simp [patternBinderCopyLookup],
                  by simp, headToken⟩
              · have tailMember : name ∈ tail.map Atom.name := by
                  simpa [List.map_cons, List.mem_cons, same] using nameMember
                obtain ⟨tailCopied, tailOffset, lookupResult, offsetMember, tokenEq⟩ :=
                  ih copies offsets tailCopyLength tailOffsetLength tailTokens tailMember
                exact ⟨tailCopied, tailOffset, by
                    simp [patternBinderCopyLookup, same, lookupResult],
                  List.mem_cons_of_mem _ offsetMember, tokenEq⟩

/-- The profiled lookup result also identifies its exact column position.
The index is needed to join a copied binder to metadata materialized in the
same source order when initializer expansion makes generated offsets sparse. -/
theorem patternBinderCopyLookup_profiled_token_offset_index
    (name : String) (sources copies : List Atom) (offsets : List Nat) (fresh : Nat)
    (copyLength : copies.length = sources.length)
    (offsetLength : offsets.length = sources.length)
    (tokenProfile : copies.map Atom.token = offsets.map (instantiateGeneratedToken fresh))
    (nameMember : name ∈ sources.map Atom.name) :
    ∃ copied index offset,
      patternBinderCopyLookup name sources copies = some copied ∧
      copies.get? index = some copied ∧ offsets.get? index = some offset ∧
      offset ∈ offsets ∧ copied.token = instantiateGeneratedToken fresh offset := by
  induction sources generalizing copies offsets with
  | nil => simp at nameMember
  | cons source tail ih =>
      cases copies with
      | nil => simp at copyLength
      | cons copied copies =>
          cases offsets with
          | nil => simp at offsetLength
          | cons offset offsets =>
              have tailCopyLength : copies.length = tail.length := by
                simp at copyLength
                omega
              have tailOffsetLength : offsets.length = tail.length := by
                simp at offsetLength
                omega
              have tokenParts : copied.token :: copies.map Atom.token =
                  instantiateGeneratedToken fresh offset ::
                    offsets.map (instantiateGeneratedToken fresh) := by
                simpa using tokenProfile
              have headToken := (List.cons.inj tokenParts).1
              have tailTokens := (List.cons.inj tokenParts).2
              by_cases same : name = source.name
              · subst name
                refine ⟨copied, 0, offset, by simp [patternBinderCopyLookup],
                  by simp, by simp, ?_, headToken⟩
                simp
              · have tailMember : name ∈ tail.map Atom.name := by
                  simpa [List.map_cons, List.mem_cons, same] using nameMember
                obtain ⟨tailCopied, index, tailOffset, lookupResult, copiedAt,
                  offsetAt, offsetBound, tokenEq⟩ :=
                  ih copies offsets tailCopyLength tailOffsetLength tailTokens tailMember
                refine ⟨tailCopied, index + 1, tailOffset,
                  ?_, ?_, ?_, ?_, tokenEq⟩
                · simp [patternBinderCopyLookup, same, lookupResult]
                · simpa using copiedAt
                · simpa using offsetAt
                · exact List.mem_cons_of_mem _ offsetBound

theorem AtomBindingRows.schedule_length
    {macros : List String} {holes : Holes} {bindings : List Tree}
    {sources : List Atom} {advances : List Nat}
    (rows : AtomBindingRows bindings sources)
    (schedule : CounterAdvancingBindingSchedule macros holes bindings advances) :
    advances.length = sources.length := by
  induction rows generalizing advances with
  | nil => cases schedule; rfl
  | cons source typ value tail sources tailRows ih =>
      cases schedule with
      | cons name typ' value' tail' advance advances' valueProfile tailSchedule =>
          simp [ih tailSchedule]

theorem copyBindingsWithMacros_atom_environment_generated_lookup
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (outside names : Renames) (fresh : Nat) (bindings outputs : List Tree)
    (sources : List Atom) (finalNames : Renames) (final : Nat)
    (checked : CheckedBindingSchedule macros holes bindings)
    (rows : AtomBindingRows bindings sources)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (accepted : copyBindingsWithMacros macros fuel origin holes outside names fresh bindings =
      some (outputs, finalNames, final))
    (name : String) (nameMember : name ∈ sources.map Atom.name) :
    ∃ binder offset,
      lookup name finalNames = some binder ∧
      offset ∈ relativeBindingOffsets checked.schedule ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      offset < checked.totalAdvance := by
  obtain ⟨copies, copiedRows, copiesLength, namesShape⟩ :=
    copyBindingsWithMacros_atom_environment macros fuel origin holes outside names fresh
      bindings outputs sources finalNames final rows accepted
  have offsetsLength : (relativeBindingOffsets checked.schedule).length = sources.length := by
    rw [relativeBindingOffsets_length]
    exact AtomBindingRows.schedule_length rows checked.valid
  have tokenProfile : copies.map Atom.token =
      (relativeBindingOffsets checked.schedule).map (instantiateGeneratedToken fresh) := by
    calc
      copies.map Atom.token = bindingTokens outputs :=
        (AtomBindingRows.bindingTokens copiedRows).symm
      _ = (relativeBindingOffsets checked.schedule).map
            (instantiateGeneratedToken fresh) := checked.copy_token_offsets accepted
  obtain ⟨copied, offset, positionalLookup, offsetMember, tokenEq⟩ :=
    patternBinderCopyLookup_profiled_token_offset name sources copies
      (relativeBindingOffsets checked.schedule) fresh copiesLength offsetsLength
      tokenProfile nameMember
  have renameLookup : lookup name finalNames = some copied := by
    rw [namesShape, copyMacroLookup_append,
      lookup_patternBinderRenamePairs_eq name sources copies distinct]
    rw [positionalLookup]
  exact ⟨copied, offset, renameLookup, offsetMember, tokenEq,
    checked.offsets_lt_total offset offsetMember⟩

/-- Indexed form of generated lookup. It retains the selected source position
alongside the sparse counter offset, allowing materialized typed metadata to
be joined by list position rather than by assuming offsets are contiguous. -/
theorem copyBindingsWithMacros_atom_environment_generated_lookup_index
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (outside names : Renames) (fresh : Nat) (bindings outputs : List Tree)
    (sources : List Atom) (finalNames : Renames) (final : Nat)
    (checked : CheckedBindingSchedule macros holes bindings)
    (rows : AtomBindingRows bindings sources)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (accepted : copyBindingsWithMacros macros fuel origin holes outside names fresh bindings =
      some (outputs, finalNames, final))
    (name : String) (nameMember : name ∈ sources.map Atom.name) :
    ∃ binder index offset,
      lookup name finalNames = some binder ∧
      offset ∈ relativeBindingOffsets checked.schedule ∧
      (relativeBindingOffsets checked.schedule).get? index = some offset ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      offset < checked.totalAdvance := by
  obtain ⟨copies, copiedRows, copiesLength, namesShape⟩ :=
    copyBindingsWithMacros_atom_environment macros fuel origin holes outside names fresh
      bindings outputs sources finalNames final rows accepted
  have offsetsLength : (relativeBindingOffsets checked.schedule).length = sources.length := by
    rw [relativeBindingOffsets_length]
    exact AtomBindingRows.schedule_length rows checked.valid
  have tokenProfile : copies.map Atom.token =
      (relativeBindingOffsets checked.schedule).map (instantiateGeneratedToken fresh) := by
    calc
      copies.map Atom.token = bindingTokens outputs :=
        (AtomBindingRows.bindingTokens copiedRows).symm
      _ = (relativeBindingOffsets checked.schedule).map
            (instantiateGeneratedToken fresh) := checked.copy_token_offsets accepted
  obtain ⟨copied, index, offset, positionalLookup, copiedAt, offsetAt,
      offsetMember, tokenEq⟩ :=
    patternBinderCopyLookup_profiled_token_offset_index name sources copies
      (relativeBindingOffsets checked.schedule) fresh copiesLength offsetsLength
      tokenProfile nameMember
  have renameLookup : lookup name finalNames = some copied := by
    rw [namesShape, copyMacroLookup_append,
      lookup_patternBinderRenamePairs_eq name sources copies distinct]
    rw [positionalLookup]
  exact ⟨copied, index, offset, renameLookup,
    offsetMember, offsetAt, tokenEq,
    checked.offsets_lt_total offset offsetMember⟩

theorem patternTokens_atom_map (atoms : List Atom) :
    NLisp.CMacroCopy.patternTokens (atoms.map Tree.atom) = atoms.map Atom.token := by
  induction atoms with
  | nil => rfl
  | cons head tail ih => simp [NLisp.CMacroCopy.patternTokens, ih]

/-- For an arbitrary successful atom-only pattern, every source binder name
resolves to a copied atom at a definite relative generated offset. This
composes the actual pattern-copy environment with its emitted token profile. -/
theorem copyPatternWithMacros_atom_environment_generated_lookup
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (sources : List Atom) (copied : List Tree)
    (finalRenames : Renames) (final : Nat)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (accepted : copyPatternWithMacros macros fuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final))
    (name : String) (nameMember : name ∈ sources.map Atom.name) :
    ∃ binder offset,
      lookup name finalRenames = some binder ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      final = fresh + sources.length := by
  obtain ⟨copiedAtoms, copiedShape, _namesShape, copiedLength, finalShape,
      lookupShape⟩ := copyPatternWithMacros_atom_environment_lookup macros fuel
    holes renames fresh sources copied finalRenames final distinct accepted
  have tokenProfile : copiedAtoms.map Atom.token = counterTokens fresh copiedAtoms.length := by
    calc
      copiedAtoms.map Atom.token =
          NLisp.CMacroCopy.patternTokens (copiedAtoms.map Tree.atom) :=
        (patternTokens_atom_map copiedAtoms).symm
      _ = NLisp.CMacroCopy.patternTokens copied := by rw [copiedShape]
      _ = (sequentialBinderOffsets (sources.map Tree.atom).length).map
            (instantiateGeneratedToken fresh) :=
        copyPatternWithMacros_profile_offsets macros fuel holes renames fresh
          (sources.map Tree.atom) copied finalRenames final accepted
      _ = counterTokens fresh copiedAtoms.length := by
        rw [List.length_map, copiedLength]
        exact (counterTokens_eq_relativeOffsets fresh sources.length).symm
  obtain ⟨binder, offset, binderLookup, offsetBound, tokenEq⟩ :=
    patternBinderCopyLookup_token_offset name sources copiedAtoms fresh copiedLength
      tokenProfile nameMember
  have concreteLookup : lookup name finalRenames = some binder := by
    rw [lookupShape name, binderLookup]
  exact ⟨binder, offset, concreteLookup, offsetBound, tokenEq, finalShape⟩

/-- A duplicated atom-pattern name resolves to its last emitted binder, and
that binder's stack position is exactly its generated-token offset. -/
theorem copyPatternWithMacros_atom_environment_shadowing_generated_lookup
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (sources : List Atom) (copied : List Tree)
    (finalRenames : Renames) (final : Nat)
    (accepted : copyPatternWithMacros macros fuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final))
    (name : String) (nameMember : name ∈ sources.map Atom.name) :
    ∃ binder offset,
      lookup name finalRenames = some binder ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      final = fresh + sources.length := by
  obtain ⟨copiedAtoms, copiedShape, renameShape, copyLength, finalShape⟩ :=
    copyPatternWithMacros_atom_environment macros fuel holes renames fresh
      sources copied finalRenames final accepted
  have tokenProfile : copiedAtoms.map Atom.token = counterTokens fresh copiedAtoms.length := by
    calc
      copiedAtoms.map Atom.token =
          NLisp.CMacroCopy.patternTokens (copiedAtoms.map Tree.atom) :=
        (patternTokens_atom_map copiedAtoms).symm
      _ = NLisp.CMacroCopy.patternTokens copied := by rw [copiedShape]
      _ = (sequentialBinderOffsets (sources.map Tree.atom).length).map
            (instantiateGeneratedToken fresh) :=
        copyPatternWithMacros_profile_offsets macros fuel holes renames fresh
          (sources.map Tree.atom) copied finalRenames final accepted
      _ = counterTokens fresh copiedAtoms.length := by
        rw [List.length_map, copyLength]
        exact (counterTokens_eq_relativeOffsets fresh sources.length).symm
  obtain ⟨binder, offset, stackLookup, offsetBound, tokenEq⟩ :=
    patternBinderStackLookup_token_offset name sources copiedAtoms fresh
      copyLength tokenProfile nameMember
  have concreteLookup : lookup name finalRenames = some binder := by
    rw [renameShape, copyMacroLookup_append,
      lookup_patternBinderRenamePairs_eq_stack]
    rw [stackLookup]
    simp
  exact ⟨binder, offset, concreteLookup, offsetBound, tokenEq, finalShape⟩

/-- A body atom referencing a shadowed pattern name is copied as the actual
generated identity selected by the latest declaration, under a matching
`BindingInstantiation` fresh base. -/
theorem copyPatternWithMacros_atom_environment_shadowing_reference_realizes_generated
    (instantiation : BindingInstantiation) (macros : List String)
    (patternFuel bodyFuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (sources : List Atom) (copied : List Tree)
    (finalRenames : Renames) (final : Nat) (reference : Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final))
    (nameMember : reference.name ∈ sources.map Atom.name) :
    ∃ binder offset,
      lookup reference.name finalRenames = some binder ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      final = fresh + sources.length ∧
      copyWithMacros macros (bodyFuel + 1) origin holes finalRenames final
        (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩), final) := by
  obtain ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq⟩ :=
    copyPatternWithMacros_atom_environment_shadowing_generated_lookup macros
      patternFuel holes renames fresh sources copied finalRenames final accepted
      reference.name nameMember
  have generatedRealized :
      instantiation.realize (.generated offset) = binder.token := by
    simpa [BindingInstantiation.realize, baseMatches] using tokenEq.symm
  have referenceCopy := copyWithMacros_renamed_reference_realizes_binding
    instantiation macros bodyFuel origin final holes finalRenames reference binder
      (.generated offset) generatedRealized lookupFound
  exact ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq, referenceCopy⟩

/-- Any same-spelled body reference after an arbitrary successful atom-only
pattern copy resolves to the corresponding generated offset, regardless of
the reference's original token. Its production copy is exactly the
`BindingInstantiation` realization of that resolved generated binding. -/
theorem copyPatternWithMacros_atom_environment_reference_realizes_generated
    (instantiation : BindingInstantiation) (macros : List String)
    (patternFuel bodyFuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (sources : List Atom) (copied : List Tree)
    (finalRenames : Renames) (final : Nat) (reference : Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final))
    (nameMember : reference.name ∈ sources.map Atom.name) :
    ∃ binder offset,
      lookup reference.name finalRenames = some binder ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      final = fresh + sources.length ∧
      copyWithMacros macros (bodyFuel + 1) origin holes finalRenames final
        (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩), final) := by
  obtain ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq⟩ :=
    copyPatternWithMacros_atom_environment_generated_lookup macros patternFuel
      holes renames fresh sources copied finalRenames final distinct accepted
      reference.name nameMember
  have generatedRealized :
      instantiation.realize (.generated offset) = binder.token := by
    simpa [BindingInstantiation.realize, baseMatches] using tokenEq.symm
  have referenceCopy := copyWithMacros_renamed_reference_realizes_binding
    instantiation macros bodyFuel origin final holes finalRenames reference binder
      (.generated offset) generatedRealized lookupFound
  exact ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq, referenceCopy⟩

def patternRenameAtom (sources copies : List Atom) (reference : Atom) : Atom :=
  (patternBinderCopyLookup reference.name sources copies).getD reference

/-- Two distinct atom binders in a successful pattern copy both remain
retrievable from the final rename environment. This composes the real
successive binder calls rather than assuming the final rename entries. -/
theorem copyPatternWithMacros_two_binder_lookup
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (first second : Atom) (copied : List Tree)
    (finalRenames : Renames) (final : Nat)
    (distinct : first.name ≠ second.name)
    (accepted : copyPatternWithMacros macros (fuel + 3) holes renames fresh
      [.atom first, .atom second] = some (copied, finalRenames, final)) :
    ∃ firstCopied secondCopied,
      copied = [.atom firstCopied, .atom secondCopied] ∧
      finalRenames = (second.name, secondCopied) ::
        (first.name, firstCopied) :: renames ∧
      final = fresh + 2 ∧
      lookup first.name finalRenames = some firstCopied ∧
      lookup second.name finalRenames = some secondCopied ∧
      firstCopied.token = instantiateGeneratedToken fresh 0 ∧
      secondCopied.token = instantiateGeneratedToken (fresh + 1) 0 := by
  obtain ⟨firstTree, tailTrees, firstNames, afterFirst, firstAccepted,
      tailAccepted, outputShape⟩ :=
    copyPatternWithMacros_cons_parts_succ macros (fuel + 2) holes renames fresh
      (.atom first) [.atom second] copied finalRenames final (by
        simpa [Nat.add_assoc] using accepted)
  obtain ⟨firstCopied, firstTreeShape, firstCounter, firstRenameShape⟩ :=
    binder_success_records_rename holes renames fresh first firstTree
      firstNames afterFirst firstAccepted
  have tailAccepted' : copyPatternWithMacros macros (fuel + 2) holes
      ((first.name, firstCopied) :: renames) (fresh + 1) [.atom second] =
        some (tailTrees, finalRenames, final) := by
    simpa [firstTreeShape, firstCounter, firstRenameShape, Nat.add_assoc]
      using tailAccepted
  obtain ⟨secondTree, trailingTrees, secondNames, afterSecond, secondAccepted,
      emptyAccepted, tailShape⟩ :=
    copyPatternWithMacros_cons_parts_succ macros (fuel + 1) holes
      ((first.name, firstCopied) :: renames) (fresh + 1) (.atom second) []
      tailTrees finalRenames final (by
        simpa [Nat.add_assoc] using tailAccepted')
  obtain ⟨secondCopied, secondTreeShape, secondCounter, secondRenameShape⟩ :=
    binder_success_records_rename holes ((first.name, firstCopied) :: renames)
      (fresh + 1) second secondTree secondNames afterSecond secondAccepted
  have emptyTuple : ([], secondNames, afterSecond) =
      (trailingTrees, finalRenames, final) := by
    simpa [copyPatternWithMacros, operations, Nat.add_assoc] using emptyAccepted
  have trailingEq : trailingTrees = [] := by
    have projection := congrArg (fun result : List Tree × Renames × Nat => result.1)
      emptyTuple
    exact projection.symm
  have finalNamesEq : finalRenames = secondNames := by
    have projection := congrArg (fun result : List Tree × Renames × Nat => result.2.1)
      emptyTuple
    exact projection.symm
  have copiedShape : copied = [.atom firstCopied, .atom secondCopied] := by
    rw [outputShape, firstTreeShape, tailShape, secondTreeShape]
    rw [trailingEq]
  have finalNames : finalRenames =
      (second.name, secondCopied) :: (first.name, firstCopied) :: renames := by
    calc
      finalRenames = secondNames := finalNamesEq
      _ = (second.name, secondCopied) :: (first.name, firstCopied) :: renames := by
        simpa [firstRenameShape] using secondRenameShape
  have finalCounter : final = fresh + 2 := by
    have projection := congrArg (fun result : List Tree × Renames × Nat => result.2.2)
      emptyTuple
    calc
      final = afterSecond := projection.symm
      _ = fresh + 2 := by omega
  have firstToken := binder_success_generated_offset_zero holes renames fresh
    (.atom first) firstTree firstNames afterFirst firstAccepted
  have secondToken := binder_success_generated_offset_zero holes
    ((first.name, firstCopied) :: renames) (fresh + 1)
    (.atom second) secondTree secondNames afterSecond secondAccepted
  obtain ⟨firstTokenAtom, firstTokenShape, _, firstTokenEq⟩ := firstToken
  obtain ⟨secondTokenAtom, secondTokenShape, _, secondTokenEq⟩ := secondToken
  have firstAtomEq : firstTokenAtom = firstCopied := by
    exact Tree.atom.inj (firstTokenShape.symm.trans firstTreeShape)
  have secondAtomEq : secondTokenAtom = secondCopied := by
    exact Tree.atom.inj (secondTokenShape.symm.trans secondTreeShape)
  subst firstTokenAtom
  subst secondTokenAtom
  refine ⟨firstCopied, secondCopied, copiedShape, finalNames, finalCounter, ?_, ?_,
    firstTokenEq, secondTokenEq⟩
  · rw [finalNames]
    simp [lookup, distinct]
  · rw [finalNames]
    simp [lookup]

theorem copyManyWithMacros_singleton_renamed_reference
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (reference renamed : Atom)
    (renameFound : lookup reference.name renames = some renamed) :
    (operations macros (fuel + 2)).copyMany origin holes renames fresh
      [.atom reference] =
        some ([.atom ⟨renamed.name, reference.origin, renamed.token⟩], fresh) := by
  change (operations macros (fuel + 2)).copyMany origin holes renames fresh
    [.atom reference] = _
  simp only [operations]
  simp [lookup, renameFound]

/-- A flat sequence of renamed body references is copied left-to-right without
consuming fresh IDs. Each lookup supplies the corresponding generated binder
atom; the result preserves each reference's origin. -/
theorem copyManyWithMacros_renamed_references
    (macros : List String) (origin fresh : Nat) (holes : Holes)
    (renames : Renames) (references : List Atom) (renamed : Atom → Atom)
    (renameFound : ∀ reference, reference ∈ references →
      lookup reference.name renames = some (renamed reference)) :
    (operations macros (references.length + 1)).copyMany origin holes renames fresh
      (references.map Tree.atom) =
        some ((references.map fun reference =>
          Tree.atom ⟨(renamed reference).name, reference.origin,
            (renamed reference).token⟩), fresh) := by
  induction references with
  | nil => simp [copyManyWithMacros, operations]
  | cons reference tail ih =>
      have headCopy : (operations macros (tail.length + 1)).copy origin holes renames
          fresh (.atom reference) =
            some (.atom ⟨(renamed reference).name, reference.origin,
              (renamed reference).token⟩, fresh) := by
        simpa [copyWithMacros] using
          copyWithMacros_renamed_concrete_atom macros tail.length origin fresh holes
            renames reference (renamed reference)
            (renameFound reference (by simp))
      have tailCopy : copyManyWithMacros macros (tail.length + 1) origin holes
          renames fresh (tail.map Tree.atom) =
            some ((tail.map fun item =>
              Tree.atom ⟨(renamed item).name, item.origin, (renamed item).token⟩), fresh) :=
        ih (by
          intro item member
          exact renameFound item (by simp [member]))
      simpa [List.map_cons] using
        copyManyWithMacros_cons_build_succ macros (tail.length + 1) origin holes
          renames fresh (.atom reference) (tail.map Tree.atom)
          (.atom ⟨(renamed reference).name, reference.origin,
            (renamed reference).token⟩)
          (tail.map fun item =>
            Tree.atom ⟨(renamed item).name, item.origin, (renamed item).token⟩)
          fresh fresh headCopy tailCopy

/-- A flat atom-list body transports every renamed reference when the ordinary
list-copy branch is selected. The explicit head-safety premise excludes macro
dispatch and special-form dispatch, while `copyNeutralList_uses_copyMany`
connects the outer list copy to the sequential reference theorem. -/
theorem copyWithMacros_renamed_reference_list
    (macros : List String) (origin fresh : Nat) (holes : Holes)
    (renames : Renames) (references : List Atom) (renamed : Atom → Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (renameFound : ∀ reference, reference ∈ references →
      lookup reference.name renames = some (renamed reference)) :
    copyWithMacros macros (references.length + 2) origin holes renames fresh
      (.list (references.map Tree.atom)) =
        some (.list (references.map fun reference =>
          Tree.atom ⟨(renamed reference).name, reference.origin,
            (renamed reference).token⟩), fresh) := by
  change (operations macros ((references.length + 1) + 1)).copy origin holes
    renames fresh (.list (references.map Tree.atom)) = _
  rw [NLisp.CMacroCopy.copyNeutralList_uses_copyMany macros
    (references.length + 1) origin holes renames fresh
    (references.map Tree.atom) headSafe]
  rw [copyManyWithMacros_renamed_references macros origin fresh holes renames
    references renamed renameFound]
  rfl

/-- Compose arbitrary-length successful atom-pattern copying with copying a
flat body reference list. Every body name must resolve to one of the distinct
pattern binders; the generated atom selected from the actual final rename
environment is used, while each reference retains its own origin. -/
theorem copyPatternWithMacros_atom_environment_body_references
    (macros : List String) (patternFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (copied : List Tree) (finalRenames : Renames) (bodyReferences : List Atom)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (bodyReferences.map Tree.atom) = true)
    (bodyNames : ∀ reference, reference ∈ bodyReferences →
      reference.name ∈ sources.map Atom.name)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, fresh + sources.length)) :
    ∃ copiedAtoms,
      copied = copiedAtoms.map Tree.atom ∧
      finalRenames = patternBinderRenamePairs sources copiedAtoms ++ renames ∧
      copiedAtoms.length = sources.length ∧
      copyWithMacros macros (bodyReferences.length + 2) origin holes finalRenames
        (fresh + sources.length) (.list (bodyReferences.map Tree.atom)) =
        some (.list (bodyReferences.map fun reference =>
          let renamed := patternRenameAtom sources copiedAtoms reference
          Tree.atom ⟨renamed.name, reference.origin, renamed.token⟩),
          fresh + sources.length) := by
  obtain ⟨copiedAtoms, copiedShape, namesShape, lengthShape, _, lookupShape⟩ :=
    copyPatternWithMacros_atom_environment_lookup macros patternFuel holes renames
      fresh sources copied finalRenames (fresh + sources.length) distinct accepted
  refine ⟨copiedAtoms, copiedShape, namesShape, lengthShape, ?_⟩
  apply copyWithMacros_renamed_reference_list macros origin (fresh + sources.length)
    holes finalRenames bodyReferences (patternRenameAtom sources copiedAtoms)
    headSafe ?_
  intro reference member
  have lengthBound : sources.length ≤ copiedAtoms.length := by omega
  obtain ⟨copiedAtom, copiedAtomEq⟩ := patternBinderCopyLookup_some_of_name_mem
    reference.name sources copiedAtoms lengthBound (bodyNames reference member)
  have resolved := lookupShape reference.name
  rw [copiedAtomEq] at resolved
  simpa [patternRenameAtom, copiedAtomEq] using resolved

/-- One additional syntax layer can be transported when its child is a flat
atom list. The outer copier uses `copyMany` on the singleton child, and the
child copier uses the flat-list result above. -/
theorem copyWithMacros_nested_renamed_reference_list
    (macros : List String) (origin fresh : Nat) (holes : Holes)
    (renames : Renames) (references : List Atom) (renamed : Atom → Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (renameFound : ∀ reference, reference ∈ references →
      lookup reference.name renames = some (renamed reference)) :
    copyWithMacros macros (references.length + 4) origin holes renames fresh
      (.list [.list (references.map Tree.atom)]) =
        some (.list [.list (references.map fun reference =>
          Tree.atom ⟨(renamed reference).name, reference.origin,
            (renamed reference).token⟩)], fresh) := by
  have innerCopy := copyWithMacros_renamed_reference_list macros origin fresh holes
    renames references renamed headSafe renameFound
  have outerHead : (operations macros (references.length + 2)).copy origin holes
      renames fresh (.list (references.map Tree.atom)) =
        some (.list (references.map fun reference =>
          Tree.atom ⟨(renamed reference).name, reference.origin,
            (renamed reference).token⟩), fresh) := by
    simpa using innerCopy
  have outerMany : (operations macros (references.length + 3)).copyMany origin
      holes renames fresh [.list (references.map Tree.atom)] =
        some ([.list (references.map fun reference =>
          Tree.atom ⟨(renamed reference).name, reference.origin,
            (renamed reference).token⟩)], fresh) := by
    simpa [copyManyWithMacros] using
      copyManyWithMacros_cons_build_succ macros (references.length + 2) origin holes
        renames fresh (.list (references.map Tree.atom)) []
        (.list (references.map fun reference =>
          Tree.atom ⟨(renamed reference).name, reference.origin,
            (renamed reference).token⟩))
        [] fresh fresh outerHead (by
          simp [copyManyWithMacros, operations])
  change (operations macros ((references.length + 3) + 1)).copy origin holes
    renames fresh (.list [.list (references.map Tree.atom)]) = _
  rw [NLisp.CMacroCopy.copyNeutralList_uses_copyMany macros
    (references.length + 3) origin holes renames fresh
    [.list (references.map Tree.atom)] (by simp [NLisp.CMacroCopy.counterNeutralListHead])]
  simp [outerMany]

theorem copyWithMacros_list_singleton_child
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (child childCopied : Tree)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros [child] = true)
    (fuelPositive : 0 < fuel)
    (childCopy : copyWithMacros macros fuel origin holes renames fresh child =
      some (childCopied, fresh)) :
    copyWithMacros macros (fuel + 2) origin holes renames fresh (.list [child]) =
      some (.list [childCopied], fresh) := by
  have headCopy : (operations macros fuel).copy origin holes renames fresh child =
      some (childCopied, fresh) := by
    simpa [copyWithMacros] using childCopy
  have emptyCopy : copyManyWithMacros macros fuel origin holes renames fresh [] =
      some ([], fresh) := by
    cases fuel with
    | zero => omega
    | succ fuel => simp [copyManyWithMacros, operations]
  have manyCopy : (operations macros (fuel + 1)).copyMany origin holes renames fresh
      [child] = some ([childCopied], fresh) := by
    simpa [copyManyWithMacros] using
      copyManyWithMacros_cons_build_succ macros fuel origin holes renames fresh
        child [] childCopied [] fresh fresh headCopy (by
          exact emptyCopy)
  change (operations macros ((fuel + 1) + 1)).copy origin holes renames fresh
    (.list [child]) = _
  rw [NLisp.CMacroCopy.copyNeutralList_uses_copyMany macros (fuel + 1) origin
    holes renames fresh [child] headSafe]
  simp [manyCopy]

def nestedReferenceList (depth : Nat) (references : List Atom) : Tree :=
  match depth with
  | 0 => .list (references.map Tree.atom)
  | depth + 1 => .list [nestedReferenceList depth references]

def nestedRenamedReferenceList (depth : Nat) (references : List Atom)
    (renamed : Atom → Atom) : Tree :=
  match depth with
  | 0 => .list (references.map fun reference =>
      Tree.atom ⟨(renamed reference).name, reference.origin,
        (renamed reference).token⟩)
  | depth + 1 => .list [nestedRenamedReferenceList depth references renamed]

theorem copyWithMacros_nested_reference_depth
    (macros : List String) (origin fresh : Nat) (holes : Holes)
    (renames : Renames) (references : List Atom) (renamed : Atom → Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (renameFound : ∀ reference, reference ∈ references →
      lookup reference.name renames = some (renamed reference)) :
    ∀ depth,
      copyWithMacros macros (references.length + 2 + 2 * depth) origin holes
        renames fresh (nestedReferenceList depth references) =
          some (nestedRenamedReferenceList depth references renamed, fresh) := by
  intro depth
  induction depth with
  | zero =>
      simpa [nestedReferenceList, nestedRenamedReferenceList] using
        copyWithMacros_renamed_reference_list macros origin fresh holes renames
          references renamed headSafe renameFound
  | succ depth ih =>
      have wrapped := copyWithMacros_list_singleton_child macros
        (references.length + 2 + 2 * depth) origin fresh holes renames
        (nestedReferenceList depth references)
        (nestedRenamedReferenceList depth references renamed)
        (by cases depth <;> simp [nestedReferenceList,
          NLisp.CMacroCopy.counterNeutralListHead]) (by omega) ih
      simpa [nestedReferenceList, nestedRenamedReferenceList] using wrapped

/-- The arbitrary-length atom-pattern result composes with body copying at any
unary nested-list depth. All references may select different binders; their
names must come from the distinct pattern, and their individual origins remain
unchanged. -/
theorem copyPatternWithMacros_atom_environment_nested_body_depth
    (macros : List String) (patternFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (copied : List Tree) (finalRenames : Renames) (references : List Atom)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (referenceNames : ∀ reference, reference ∈ references →
      reference.name ∈ sources.map Atom.name)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, fresh + sources.length)) :
    ∃ copiedAtoms,
      copied = copiedAtoms.map Tree.atom ∧
      finalRenames = patternBinderRenamePairs sources copiedAtoms ++ renames ∧
      copiedAtoms.length = sources.length ∧
      ∀ depth,
        copyWithMacros macros (references.length + 2 + 2 * depth) origin holes
          finalRenames (fresh + sources.length)
          (nestedReferenceList depth references) =
        some (nestedRenamedReferenceList depth references
          (patternRenameAtom sources copiedAtoms), fresh + sources.length) := by
  obtain ⟨copiedAtoms, copiedShape, namesShape, lengthShape, _, lookupShape⟩ :=
    copyPatternWithMacros_atom_environment_lookup macros patternFuel holes renames
      fresh sources copied finalRenames (fresh + sources.length) distinct accepted
  refine ⟨copiedAtoms, copiedShape, namesShape, lengthShape, ?_⟩
  intro depth
  apply copyWithMacros_nested_reference_depth macros origin
    (fresh + sources.length) holes finalRenames references
    (patternRenameAtom sources copiedAtoms) headSafe ?_ depth
  intro reference member
  have lengthBound : sources.length ≤ copiedAtoms.length := by omega
  obtain ⟨copiedAtom, copiedAtomEq⟩ := patternBinderCopyLookup_some_of_name_mem
    reference.name sources copiedAtoms lengthBound (referenceNames reference member)
  have resolved := lookupShape reference.name
  rw [copiedAtomEq] at resolved
  simpa [patternRenameAtom, copiedAtomEq] using resolved

/-- A one-element list around a renamed body reference is copied by ordinary
list congruence when its head spelling is not a macro name. The reference
therefore keeps the binder's stored generated token under one syntax layer. -/
theorem copyWithMacros_singleton_list_renamed_reference
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (reference renamed : Atom)
    (notMacro : macros.contains reference.name = false)
    (renameFound : lookup reference.name renames = some renamed)
    (notLet : reference.name ≠ "let") (notLambda : reference.name ≠ "lambda")
    (notMatch : reference.name ≠ "match") :
    copyWithMacros macros (fuel + 3) origin holes renames fresh
      (.list [.atom reference]) =
        some (.list [.atom ⟨renamed.name, reference.origin, renamed.token⟩], fresh) := by
  have headSafe : NLisp.CMacroCopy.counterNeutralListHead macros [.atom reference] = true := by
    simp [NLisp.CMacroCopy.counterNeutralListHead, notMacro, notLet, notLambda, notMatch]
  change (operations macros ((fuel + 2) + 1)).copy origin holes renames fresh
    (.list [.atom reference]) = _
  rw [NLisp.CMacroCopy.copyNeutralList_uses_copyMany macros (fuel + 2)
    origin holes renames fresh [.atom reference] headSafe]
  rw [copyManyWithMacros_singleton_renamed_reference macros fuel origin fresh
    holes renames reference renamed renameFound]
  rfl

/-- Copying one pattern binder extends the rename environment with the exact
generated atom that was emitted for that binder. Fuel `fuel + 2` is the
minimum structural allowance for the binder and the terminal empty pattern. -/
theorem copyPatternWithMacros_singleton_records_binder
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (source : Atom) (copied : Tree)
    (binderNames : Renames) (final : Nat)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, binderNames, final)) :
    copyPatternWithMacros macros (fuel + 2) holes renames fresh [.atom source] =
      some ([copied], binderNames, final) := by
  cases copied with
  | atom copiedAtom =>
      simp [copyPatternWithMacros, operations, binderAccepted]
  | list children =>
      simp [copyPatternWithMacros, operations, binderAccepted] at *

/-- End-to-end singleton pattern fact: after copying one binder, the emitted
generated identity is available from the final rename environment under its
source spelling, so the body reference rule can consume it. -/
theorem copyPatternWithMacros_singleton_binder_lookup
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    copyPatternWithMacros macros (fuel + 2) holes renames fresh [.atom source] =
      some ([copied], finalRenames, final) ∧
    ∃ atom, copied = .atom atom ∧ lookup source.name finalRenames = some atom ∧
      final = fresh + 1 := by
  obtain ⟨atom, copiedEq, counterEq, renamesEq⟩ :=
    binder_success_records_rename holes renames fresh source copied finalRenames final
      binderAccepted
  subst copied
  subst finalRenames
  subst final
  constructor
  · exact copyPatternWithMacros_singleton_records_binder macros fuel holes renames fresh
      source (.atom atom) ((source.name, atom) :: renames) (fresh + 1) binderAccepted
  · refine ⟨atom, rfl, ?_, rfl⟩
    simp [lookup]

theorem copyPatternWithMacros_singleton_lookup_offset
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom, copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      lookup source.name finalRenames = some atom ∧
      atom.token = instantiateGeneratedToken fresh 0 ∧ final = fresh + 1 := by
  obtain ⟨patternCopied, atom, copiedEq, lookupFound, finalEq⟩ :=
    copyPatternWithMacros_singleton_binder_lookup macros fuel holes renames fresh
      source copied finalRenames final binderAccepted
  have generated := binder_success_generated_offset_zero holes renames fresh
    (.atom source) copied finalRenames final binderAccepted
  obtain ⟨generatedAtom, generatedShape, _generatedFinal, tokenOffset⟩ := generated
  have atomEq : generatedAtom = atom := by
    apply Tree.atom.inj
    exact generatedShape.symm.trans copiedEq
  subst generatedAtom
  have patternCopied' : copyPatternWithMacros macros (fuel + 2) holes renames fresh
      [.atom source] = some ([.atom atom], finalRenames, final) := by
    rw [← copiedEq]
    exact patternCopied
  exact ⟨atom, patternCopied', lookupFound, tokenOffset, finalEq⟩

/-- A singleton pattern binder is available to a body reference of the same
spelling: copying that reference produces the exact token emitted for the
binder, with the reference's origin retained and no further counter use. -/
theorem copyPatternWithMacros_singleton_body_reference
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat) (reference : Atom)
    (sameName : reference.name = source.name)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom,
      copyPatternWithMacros macros (fuel + 2) holes renames fresh [.atom source] =
        some ([.atom atom], finalRenames, final) ∧
      copyWithMacros macros (fuel + 1) origin holes finalRenames (fresh + 1)
        (.atom reference) =
          some (.atom ⟨atom.name, reference.origin, atom.token⟩, fresh + 1) ∧
      atom.token = instantiateGeneratedToken fresh 0 := by
  obtain ⟨atom, patternCopied, lookupFound, tokenOffset, _finalEq⟩ :=
    copyPatternWithMacros_singleton_lookup_offset macros fuel holes renames fresh
      source copied finalRenames final binderAccepted
  have referenceFound : lookup reference.name finalRenames = some atom := by
    simpa [sameName] using lookupFound
  exact ⟨atom, patternCopied,
    copyWithMacros_renamed_concrete_atom macros fuel origin (fresh + 1) holes
      finalRenames reference atom referenceFound,
    tokenOffset⟩

/-- End-to-end singleton generated-binder/reference correspondence. A source
body occurrence can carry any original token: the pattern copier's rename
entry resolves its spelling to the generated binder, and the copied
reference is exactly the realization of `.generated 0` in the invocation's
binding instantiation. -/
theorem copyPatternWithMacros_singleton_body_reference_realizes_generated
    (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat) (reference : Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (sameName : reference.name = source.name)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom,
      copyPatternWithMacros macros (fuel + 2) holes renames fresh [.atom source] =
        some ([.atom atom], finalRenames, final) ∧
      copyWithMacros macros (fuel + 1) origin holes finalRenames (fresh + 1)
        (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨atom.name, reference.origin, .generated 0⟩), fresh + 1) ∧
      atom.token = instantiateGeneratedToken fresh 0 := by
  obtain ⟨atom, patternCopied, lookupFound, tokenOffset, _final⟩ :=
    copyPatternWithMacros_singleton_lookup_offset macros fuel holes renames fresh
      source copied finalRenames final binderAccepted
  have referenceLookup : lookup reference.name finalRenames = some atom := by
    simpa [sameName] using lookupFound
  have generatedRealized :
      instantiation.realize (.generated 0) = atom.token := by
    simpa [BindingInstantiation.realize, baseMatches] using tokenOffset.symm
  refine ⟨atom, patternCopied, ?_, tokenOffset⟩
  exact copyWithMacros_renamed_reference_realizes_binding instantiation macros
    fuel origin (fresh + 1) holes finalRenames reference atom (.generated 0)
    generatedRealized referenceLookup

/-- The concrete binder/reference copier fact can be read at the abstract
binding level: when the instantiation's fresh base is the copier's base, both
the emitted singleton pattern binder and a same-spelled body use classify as
the same generated offset. This connects a real C copier rename lookup to the
per-token abstraction witnesses; it remains restricted to one binding and
does not certify lexical scope in an arbitrary body. -/
theorem singleton_binder_body_reference_same_abstract_binding
    (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat) (reference : Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (sameName : reference.name = source.name)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom, ∃ witness : BindingWitness instantiation atom.token,
      copyPatternWithMacros macros (fuel + 2) holes renames fresh [.atom source] =
        some ([.atom atom], finalRenames, final) ∧
      copyWithMacros macros (fuel + 1) origin holes finalRenames (fresh + 1)
        (.atom reference) =
          some (.atom ⟨atom.name, reference.origin, atom.token⟩, fresh + 1) ∧
      witness.1 = .generated 0 ∧
      (abstractAtomUsing instantiation atom witness).binding =
        (abstractAtomUsing instantiation
          ⟨atom.name, reference.origin, atom.token⟩ witness).binding := by
  obtain ⟨atom, patternCopied, bodyCopied, tokenOffset⟩ :=
    copyPatternWithMacros_singleton_body_reference macros fuel holes renames
      fresh origin source copied finalRenames final reference sameName binderAccepted
  let witness : BindingWitness instantiation atom.token :=
    ⟨.generated 0, ⟨trivial, by
      rw [BindingInstantiation.realize, baseMatches]
      exact tokenOffset.symm⟩⟩
  exact ⟨atom, witness, patternCopied, bodyCopied, rfl, rfl⟩

/-- A copied singleton binder supplies the rename lookup for every occurrence
of its spelling in a flat body atom-list. All occurrences receive the one
generated token, while each source occurrence retains its own origin. -/
theorem copyPatternWithMacros_singleton_body_reference_list
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat) (references : List Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (sameName : ∀ reference, reference ∈ references →
      reference.name = source.name)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom,
      copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      copyWithMacros macros (references.length + 2) origin holes finalRenames
        (fresh + 1) (.list (references.map Tree.atom)) =
          some (.list (references.map fun reference =>
            .atom ⟨atom.name, reference.origin, atom.token⟩), fresh + 1) ∧
      atom.token = instantiateGeneratedToken fresh 0 := by
  obtain ⟨atom, patternCopied, sourceLookup, tokenOffset, _finalCounter⟩ :=
    copyPatternWithMacros_singleton_lookup_offset macros fuel holes renames fresh
      source copied finalRenames final binderAccepted
  have referenceLookup : ∀ reference, reference ∈ references →
      lookup reference.name finalRenames = some atom := by
    intro reference member
    rw [sameName reference member]
    exact sourceLookup
  exact ⟨atom, patternCopied,
    copyWithMacros_renamed_reference_list macros origin (fresh + 1) holes
      finalRenames references (fun _ => atom) headSafe referenceLookup,
    tokenOffset⟩

/-- The same bridge covers every occurrence in a flat body list: after one
pattern binder is emitted, all references selected by its rename entry carry
the same abstract generated offset. The explicit membership premise keeps
this result tied to the actual copied body sequence. -/
theorem singleton_binder_body_reference_list_abstract_bindings
    (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat) (references : List Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (sameName : ∀ reference, reference ∈ references → reference.name = source.name)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom, ∃ witness : BindingWitness instantiation atom.token,
      copyPatternWithMacros macros (fuel + 2) holes renames fresh [.atom source] =
        some ([.atom atom], finalRenames, final) ∧
      copyWithMacros macros (references.length + 2) origin holes finalRenames
        (fresh + 1) (.list (references.map Tree.atom)) =
          some (.list (references.map fun reference =>
            .atom ⟨atom.name, reference.origin, atom.token⟩), fresh + 1) ∧
      witness.1 = .generated 0 ∧
      ∀ reference, reference ∈ references →
        (abstractAtomUsing instantiation
          ⟨atom.name, reference.origin, atom.token⟩ witness).binding = .generated 0 := by
  obtain ⟨atom, patternCopied, bodyCopied, tokenOffset⟩ :=
    copyPatternWithMacros_singleton_body_reference_list macros fuel holes renames
      fresh origin source copied finalRenames final references headSafe sameName
      binderAccepted
  let witness : BindingWitness instantiation atom.token :=
    ⟨.generated 0, ⟨trivial, by
      rw [BindingInstantiation.realize, baseMatches]
      exact tokenOffset.symm⟩⟩
  exact ⟨atom, witness, patternCopied, bodyCopied, rfl,
    fun _ _ => rfl⟩

/-- The singleton-binder result also transports one nested body list. This
connects the produced rename entry through both `copyMany` and recursive
`copyWithMacros` calls, with the generated token unchanged at the inner uses. -/
theorem copyPatternWithMacros_singleton_nested_body_reference_list
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat) (references : List Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (sameName : ∀ reference, reference ∈ references →
      reference.name = source.name)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom,
      copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      copyWithMacros macros (references.length + 4) origin holes finalRenames
        (fresh + 1) (.list [.list (references.map Tree.atom)]) =
          some (.list [.list (references.map fun reference =>
            .atom ⟨atom.name, reference.origin, atom.token⟩)], fresh + 1) ∧
      atom.token = instantiateGeneratedToken fresh 0 := by
  obtain ⟨atom, patternCopied, sourceLookup, tokenOffset, _finalCounter⟩ :=
    copyPatternWithMacros_singleton_lookup_offset macros fuel holes renames fresh
      source copied finalRenames final binderAccepted
  have referenceLookup : ∀ reference, reference ∈ references →
      lookup reference.name finalRenames = some atom := by
    intro reference member
    rw [sameName reference member]
    exact sourceLookup
  exact ⟨atom, patternCopied,
    copyWithMacros_nested_renamed_reference_list macros origin (fresh + 1) holes
      finalRenames references (fun _ => atom) headSafe referenceLookup,
    tokenOffset⟩

theorem copyPatternWithMacros_singleton_nested_body_reference_depth
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat) (references : List Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (sameName : ∀ reference, reference ∈ references →
      reference.name = source.name)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom,
      copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      (∀ depth,
        copyWithMacros macros (references.length + 2 + 2 * depth) origin holes
          finalRenames (fresh + 1) (nestedReferenceList depth references) =
            some (nestedRenamedReferenceList depth references (fun _ => atom),
              fresh + 1)) ∧
      atom.token = instantiateGeneratedToken fresh 0 := by
  obtain ⟨atom, patternCopied, sourceLookup, tokenOffset, _finalCounter⟩ :=
    copyPatternWithMacros_singleton_lookup_offset macros fuel holes renames fresh
      source copied finalRenames final binderAccepted
  have referenceLookup : ∀ reference, reference ∈ references →
      lookup reference.name finalRenames = some atom := by
    intro reference member
    rw [sameName reference member]
    exact sourceLookup
  exact ⟨atom, patternCopied,
    copyWithMacros_nested_reference_depth macros origin (fresh + 1) holes
      finalRenames references (fun _ => atom) headSafe referenceLookup,
    tokenOffset⟩

/-- Lift the singleton binder abstraction bridge through every finite nesting
depth of a reference-only body. The copier equation accounts for nested list
dispatch, while the per-reference conclusion records that every occurrence
still denotes the emitted `.generated 0` binder. -/
theorem singleton_binder_nested_body_reference_depth_abstract
    (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (source : Atom) (copied : Tree)
    (finalRenames : Renames) (final : Nat) (references : List Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (sameName : ∀ reference, reference ∈ references → reference.name = source.name)
    (binderAccepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom, ∃ witness : BindingWitness instantiation atom.token,
      copyPatternWithMacros macros (fuel + 2) holes renames fresh [.atom source] =
        some ([.atom atom], finalRenames, final) ∧
      (∀ depth,
        copyWithMacros macros (references.length + 2 + 2 * depth) origin holes
          finalRenames (fresh + 1) (nestedReferenceList depth references) =
            some (nestedRenamedReferenceList depth references (fun _ => atom),
              fresh + 1)) ∧
      witness.1 = .generated 0 ∧
      ∀ reference, reference ∈ references →
        (abstractAtomUsing instantiation
          ⟨atom.name, reference.origin, atom.token⟩ witness).binding = .generated 0 := by
  obtain ⟨atom, patternCopied, bodiesCopied, tokenOffset⟩ :=
    copyPatternWithMacros_singleton_nested_body_reference_depth macros fuel holes
      renames fresh origin source copied finalRenames final references headSafe
      sameName binderAccepted
  let witness : BindingWitness instantiation atom.token :=
    ⟨.generated 0, ⟨trivial, by
      rw [BindingInstantiation.realize, baseMatches]
      exact tokenOffset.symm⟩⟩
  exact ⟨atom, witness, patternCopied, bodiesCopied, rfl,
    fun _ _ => rfl⟩

/-- The two-binder pattern result transports an arbitrarily nested body made
from references to either binder. Names are distinct, so the second binder's
newer rename entry does not hide references to the first. -/
theorem copyPatternWithMacros_two_binder_nested_body_depth
    (macros : List String) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (first second : Atom) (copied : List Tree)
    (finalRenames : Renames) (final : Nat) (references : List Atom)
    (distinct : first.name ≠ second.name)
    (nameCases : ∀ reference, reference ∈ references →
      reference.name = first.name ∨ reference.name = second.name)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (accepted : copyPatternWithMacros macros (fuel + 3) holes renames fresh
      [.atom first, .atom second] = some (copied, finalRenames, final)) :
    ∃ firstCopied secondCopied,
      copyPatternWithMacros macros (fuel + 3) holes renames fresh
        [.atom first, .atom second] =
          some ([.atom firstCopied, .atom secondCopied], finalRenames, fresh + 2) ∧
      (∀ depth,
        copyWithMacros macros (references.length + 2 + 2 * depth) origin holes
          finalRenames (fresh + 2) (nestedReferenceList depth references) =
            some (nestedRenamedReferenceList depth references
              (fun reference => if reference.name = first.name then
                firstCopied else secondCopied), fresh + 2)) := by
  obtain ⟨firstCopied, secondCopied, copiedShape, finalNames, finalCounter,
      lookupFirst, lookupSecond, _firstToken, _secondToken⟩ :=
    copyPatternWithMacros_two_binder_lookup macros fuel holes renames fresh
      first second copied finalRenames final distinct accepted
  have patternAccepted : copyPatternWithMacros macros (fuel + 3) holes renames
      fresh [.atom first, .atom second] =
        some ([.atom firstCopied, .atom secondCopied], finalRenames, fresh + 2) := by
    simpa [copiedShape, finalCounter] using accepted
  have renameFound : ∀ reference, reference ∈ references →
      lookup reference.name finalRenames = some
        (if reference.name = first.name then firstCopied else secondCopied) := by
    intro reference member
    by_cases firstName : reference.name = first.name
    · simpa [firstName] using lookupFirst
    · obtain secondName | secondName := nameCases reference member
      · exact False.elim (firstName secondName)
      · simpa [firstName, secondName, Ne.symm distinct] using lookupSecond
  refine ⟨firstCopied, secondCopied, patternAccepted, ?_⟩
  intro depth
  exact copyWithMacros_nested_reference_depth macros origin (fresh + 2) holes
    finalRenames references (fun reference => if reference.name = first.name then
      firstCopied else secondCopied) headSafe renameFound depth

/-- Abstract the two-binder nested-body result with distinct generated
offsets. Each reference in the body is classified by its source spelling and
is shown to retain the corresponding generated binding at every nesting
depth. The distinct-name premise excludes shadowing in this two-binder case. -/
theorem two_binder_nested_body_depth_abstract
    (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh origin : Nat) (first second : Atom) (copied : List Tree)
    (finalRenames : Renames) (final : Nat) (references : List Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (distinct : first.name ≠ second.name)
    (nameCases : ∀ reference, reference ∈ references →
      reference.name = first.name ∨ reference.name = second.name)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map Tree.atom) = true)
    (accepted : copyPatternWithMacros macros (fuel + 3) holes renames fresh
      [.atom first, .atom second] = some (copied, finalRenames, final)) :
    ∃ firstCopied, ∃ secondCopied,
      ∃ firstWitness : BindingWitness instantiation firstCopied.token,
      ∃ secondWitness : BindingWitness instantiation secondCopied.token,
      copyPatternWithMacros macros (fuel + 3) holes renames fresh
        [.atom first, .atom second] =
          some ([.atom firstCopied, .atom secondCopied], finalRenames, fresh + 2) ∧
      (∀ depth,
        copyWithMacros macros (references.length + 2 + 2 * depth) origin holes
          finalRenames (fresh + 2) (nestedReferenceList depth references) =
            some (nestedRenamedReferenceList depth references
              (fun reference => if reference.name = first.name then
                firstCopied else secondCopied), fresh + 2)) ∧
      firstWitness.1 = .generated 0 ∧
      secondWitness.1 = .generated 1 ∧
      ∀ reference, reference ∈ references →
        (if reference.name = first.name then
          (abstractAtomUsing instantiation
            ⟨firstCopied.name, reference.origin, firstCopied.token⟩ firstWitness).binding =
              .generated 0
        else
          (abstractAtomUsing instantiation
            ⟨secondCopied.name, reference.origin, secondCopied.token⟩ secondWitness).binding =
              .generated 1) := by
  obtain ⟨firstCopied, secondCopied, nestedAccepted⟩ :=
    copyPatternWithMacros_two_binder_nested_body_depth macros fuel holes renames
      fresh origin first second copied finalRenames final references distinct
      nameCases headSafe accepted
  obtain ⟨firstLookupCopied, secondLookupCopied, copiedShape, _names, finalCounter,
      _lookupFirst, _lookupSecond, firstToken, secondToken⟩ :=
    copyPatternWithMacros_two_binder_lookup macros fuel holes renames fresh
      first second copied finalRenames final distinct accepted
  have lookupResult : copyPatternWithMacros macros (fuel + 3) holes renames fresh
      [.atom first, .atom second] = some
        ([.atom firstLookupCopied, .atom secondLookupCopied], finalRenames,
          fresh + 2) := by
    rw [← copiedShape, ← finalCounter]
    exact accepted
  have bothResults :
      (([Tree.atom firstCopied, Tree.atom secondCopied] : List Tree),
        finalRenames, fresh + 2) =
        (([Tree.atom firstLookupCopied, Tree.atom secondLookupCopied] : List Tree),
          finalRenames, fresh + 2) :=
    Option.some.inj (nestedAccepted.1.symm.trans lookupResult)
  have copiedTrees :
      ([Tree.atom firstCopied, Tree.atom secondCopied] : List Tree) =
        ([Tree.atom firstLookupCopied, Tree.atom secondLookupCopied] : List Tree) :=
    congrArg (fun result : List Tree × Renames × Nat => result.1) bothResults
  have headCopiedEq : firstCopied = firstLookupCopied :=
    Tree.atom.inj (List.cons.inj copiedTrees |>.1)
  have tailCopiedEq : secondCopied = secondLookupCopied := by
    have tailEq := (List.cons.inj copiedTrees).2
    exact Tree.atom.inj (List.cons.inj tailEq |>.1)
  have firstToken' : firstCopied.token = instantiateGeneratedToken fresh 0 := by
    rw [headCopiedEq]
    exact firstToken
  have secondToken' :
      secondCopied.token = instantiateGeneratedToken (fresh + 1) 0 := by
    rw [tailCopiedEq]
    exact secondToken
  have firstTokenShift : instantiateGeneratedToken (fresh + 1) 0 =
      instantiateGeneratedToken fresh 1 := by
    simp [instantiateGeneratedToken, Nat.add_assoc]
  let firstWitness : BindingWitness instantiation firstCopied.token :=
    ⟨.generated 0, ⟨trivial, by
      rw [BindingInstantiation.realize, baseMatches]
      exact firstToken'.symm⟩⟩
  let secondWitness : BindingWitness instantiation secondCopied.token :=
    ⟨.generated 1, ⟨trivial, by
      rw [BindingInstantiation.realize, baseMatches]
      exact firstTokenShift.symm.trans secondToken'.symm⟩⟩
  refine ⟨firstCopied, secondCopied, firstWitness, secondWitness,
    nestedAccepted.1, nestedAccepted.2, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro reference member
    by_cases firstName : reference.name = first.name
    · simp [abstractAtomUsing, firstName]
    · obtain secondName | secondName := nameCases reference member
      · exact False.elim (firstName secondName)
      · simp [abstractAtomUsing, firstName, secondName, distinct]

end NLisp.ProofSharing
