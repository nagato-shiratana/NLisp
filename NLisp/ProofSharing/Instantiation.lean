import NLisp.ProofSharing.BindingInterface
import NLisp.MacroContractPreservation
import NLisp.CBindingWalk

/-! # Relative generated-token instantiation

This module formalizes the concrete schedule used by `CMacroCopy`: generated
token identities are `3 * counter + 2`, and a derivation consuming `count`
fresh binders from base counter `base` occupies counters `(base, base+count]`.
The proofs here formalize the arithmetic schedule and reuse the repository's
recursive counter-profile classifier where it recognizes the input. Full
generated-binder descriptor extraction remains a separate obligation.
-/

namespace NLisp.ProofSharing

def freshToken (counter : Nat) : Nat := 3 * counter + 2

/-- `offset` is zero-based within the generated interval. -/
def instantiateGeneratedToken (base offset : Nat) : Nat :=
  freshToken (base + offset + 1)

private theorem freshToken_sourceClass_early (counter : Nat) :
    freshToken counter % 3 = 2 := by
  simp [freshToken, Nat.add_mod, Nat.mul_mod]

private theorem freshToken_injective_early {left right : Nat}
    (same : freshToken left = freshToken right) : left = right := by
  have expanded : 3 * left + 2 = 3 * right + 2 := by
    simpa [freshToken] using same
  have noAdd := Nat.add_right_cancel expanded
  exact Nat.mul_left_cancel (by decide : 0 < 3) noAdd

private theorem instantiateGeneratedToken_injective_early (base : Nat)
    {left right : Nat}
    (same : instantiateGeneratedToken base left =
      instantiateGeneratedToken base right) : left = right := by
  have counters : base + left + 1 = base + right + 1 :=
    freshToken_injective_early (by simpa [instantiateGeneratedToken] using same)
  have reassociated : base + (left + 1) = base + (right + 1) := by
    simpa [Nat.add_assoc] using counters
  exact Nat.succ.inj (Nat.add_left_cancel reassociated)

/-- Concrete realization data for an abstract binding environment. External
slots map injectively into source-class identities; rigid identities remain
fixed; generated offsets use the counter schedule of `CMacroCopy`. -/
structure BindingInstantiation where
  freshBase : Nat
  externalIdentity : Nat → Nat
  rigidIdentities : List Nat
  external_injective : ∀ left right,
    externalIdentity left = externalIdentity right → left = right
  external_source_class : ∀ slot, externalIdentity slot % 3 = 1
  rigid_source_class : ∀ identity, identity ∈ rigidIdentities → identity % 3 = 1
  external_rigid_disjoint : ∀ slot identity,
    identity ∈ rigidIdentities → externalIdentity slot ≠ identity

def BindingInstantiation.Valid (instantiation : BindingInstantiation) :
    AbstractBinding → Prop
  | .builtin identity => identity % 3 = 0
  | .rigid identity => identity ∈ instantiation.rigidIdentities
  | .external _ => True
  | .generated _ => True

def BindingInstantiation.realize (instantiation : BindingInstantiation) :
    AbstractBinding → Nat
  | .builtin identity => identity
  | .rigid identity => identity
  | .external slot => instantiation.externalIdentity slot
  | .generated offset => instantiateGeneratedToken instantiation.freshBase offset

/-- Resolve a typed de Bruijn variable in the existing scoped syntax model.
Kept in this proof-sharing layer so the baseline semantics stays untouched. -/
def resolveScopedVariable {t : NLisp.TypedExpansion.Ty} :
    (scope : NLisp.ScopedSyntax.Scope) →
      NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types scope) t →
        NLisp.ScopedSyntax.Binding
  | [], v => nomatch v
  | binding :: _, .zero => binding
  | _ :: tail, .succ v => resolveScopedVariable tail v

theorem resolveScopedVariable_type {t : NLisp.TypedExpansion.Ty}
    (scope : NLisp.ScopedSyntax.Scope)
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types scope) t) :
    (resolveScopedVariable scope v).type = t := by
  induction scope with
  | nil => cases v
  | cons binding tail ih =>
      cases v with
      | zero => rfl
      | succ v => exact ih v

theorem resolveScopedVariable_identity {t : NLisp.TypedExpansion.Ty}
    (scope : NLisp.ScopedSyntax.Scope)
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types scope) t) :
    (resolveScopedVariable scope v).identity = NLisp.ScopedSyntax.bindingId scope v := by
  induction scope with
  | nil => cases v
  | cons binding tail ih =>
      cases v with
      | zero => rfl
      | succ v => exact ih v

/-- Translate an ordered C name-resolution environment to the typed lookup
environment used by the macro contract reader. The same order is retained, so
the head entry becomes de Bruijn index zero and tail entries are lifted. -/
def typedEnvironmentOfNameEntries (interpret : Nat → NLisp.TypedExpansion.Ty) :
    (entries : List NLisp.CNameResolution.Entry) →
      NLisp.MacroContractPreservation.TypedHoleEnvironment
        (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries))
  | [] => []
  | entry :: tail =>
      (entry.name, ⟨interpret entry.typeTag, .var .zero⟩) ::
        NLisp.MacroContractPreservation.liftTypedEnvironment
          (typedEnvironmentOfNameEntries interpret tail)

private theorem lookupTyped_lift_var
    {a : NLisp.TypedExpansion.Ty}
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (name : String) (type : NLisp.TypedExpansion.Ty)
    (value : NLisp.TypedExpansion.Var Γ type)
    (lookup : NLisp.MacroContractPreservation.lookupTyped name environment =
      some ⟨type, .var value⟩) :
    NLisp.MacroContractPreservation.lookupTyped name
        (NLisp.MacroContractPreservation.liftTypedEnvironment (a := a) environment) =
      some ⟨type, .var (.succ value)⟩ := by
  induction environment with
  | nil => simp [NLisp.MacroContractPreservation.lookupTyped] at lookup
  | cons head tail ih =>
      rcases head with ⟨key, data⟩
      by_cases same : name = key
      · simp [NLisp.MacroContractPreservation.lookupTyped, same,
          NLisp.MacroContractPreservation.liftTypedEnvironment] at lookup ⊢
        cases lookup
        rfl
      · have tailLookup :
            NLisp.MacroContractPreservation.lookupTyped name tail =
              some ⟨type, .var value⟩ := by
          simpa [NLisp.MacroContractPreservation.lookupTyped, same] using lookup
        simp only [NLisp.MacroContractPreservation.lookupTyped, if_neg same,
          NLisp.MacroContractPreservation.liftTypedEnvironment]
        change NLisp.MacroContractPreservation.lookupTyped name
            (NLisp.MacroContractPreservation.liftTypedEnvironment tail) =
          some ⟨type, .var (.succ value)⟩
        exact ih tailLookup

/-- A successful C name resolution, when represented in the corresponding
typed lookup environment, yields the exact de Bruijn variable for the selected
runtime binding and preserves its concrete identity. -/
theorem lookupTyped_nameEntries_resolves_to_identity
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry) (name : String)
    (entry : NLisp.CNameResolution.Entry)
    (resolved : NLisp.CNameResolution.Resolves entries name entry) :
    ∃ value : NLisp.TypedExpansion.Var
        (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries))
        (interpret entry.typeTag),
      NLisp.MacroContractPreservation.lookupTyped name
          (typedEnvironmentOfNameEntries interpret entries) =
        some ⟨interpret entry.typeTag, .var value⟩ ∧
      NLisp.ScopedSyntax.bindingId
          (NLisp.CNameResolution.scope interpret entries) value = entry.identity := by
  induction entries generalizing name entry with
  | nil => cases resolved
  | cons head tail ih =>
      cases resolved with
      | here sameName =>
          refine ⟨.zero, ?_, rfl⟩
          simp [typedEnvironmentOfNameEntries,
            NLisp.MacroContractPreservation.lookupTyped, sameName]
      | there different tailResolved =>
          obtain ⟨value, lookup, identity⟩ := ih name entry tailResolved
          refine ⟨.succ value, ?_, ?_⟩
          · simp only [typedEnvironmentOfNameEntries,
              NLisp.MacroContractPreservation.lookupTyped, if_neg different]
            exact lookupTyped_lift_var
              (typedEnvironmentOfNameEntries interpret tail) name
              (interpret entry.typeTag) value lookup
          · exact identity

/-- The previous identity bridge is available directly from C's executable
front-to-back name lookup result. -/
theorem lookupTyped_nameEntries_findName_identity
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry) (name : String)
    (entry : NLisp.CNameResolution.Entry)
    (selected : NLisp.CNameResolution.findName entries name = some entry) :
    ∃ value : NLisp.TypedExpansion.Var
        (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries))
        (interpret entry.typeTag),
      NLisp.MacroContractPreservation.lookupTyped name
          (typedEnvironmentOfNameEntries interpret entries) =
        some ⟨interpret entry.typeTag, .var value⟩ ∧
      NLisp.ScopedSyntax.bindingId
          (NLisp.CNameResolution.scope interpret entries) value = entry.identity :=
  lookupTyped_nameEntries_resolves_to_identity interpret entries name entry
    (NLisp.CNameResolution.findName_sound entries name entry selected)

/-- The typed variable selected by `findName` is positioned at the same
ordered environment entry, in addition to denoting the same identity. This
index witness lets the reader bridge feed the occurrence annotation resolver
without reconstructing a binding from identity equality. -/
theorem lookupTyped_nameEntries_findName_index
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry) (name : String)
    (entry : NLisp.CNameResolution.Entry)
    (selected : NLisp.CNameResolution.findName entries name = some entry) :
    ∃ value : NLisp.TypedExpansion.Var
        (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries))
        (interpret entry.typeTag),
      NLisp.MacroContractPreservation.lookupTyped name
          (typedEnvironmentOfNameEntries interpret entries) =
        some ⟨interpret entry.typeTag, .var value⟩ ∧
      entries.get? value.index = some entry := by
  induction entries generalizing name entry with
  | nil => simp [NLisp.CNameResolution.findName] at selected
  | cons head tail ih =>
      by_cases same : name = head.name
      · simp [NLisp.CNameResolution.findName, same] at selected
        subst entry
        refine ⟨.zero, ?_, ?_⟩
        · simp [typedEnvironmentOfNameEntries,
            NLisp.MacroContractPreservation.lookupTyped, same]
        · simp [NLisp.TypedExpansion.Var.index]
      · have tailSelected :
            NLisp.CNameResolution.findName tail name = some entry := by
          simpa [NLisp.CNameResolution.findName, same] using selected
        obtain ⟨value, lookup, indexed⟩ := ih name entry tailSelected
        refine ⟨.succ value, ?_, ?_⟩
        · simp only [typedEnvironmentOfNameEntries,
            NLisp.MacroContractPreservation.lookupTyped, if_neg same]
          exact lookupTyped_lift_var (typedEnvironmentOfNameEntries interpret tail)
            name (interpret entry.typeTag) value lookup
        · simpa [NLisp.TypedExpansion.Var.index] using indexed

/-- When an atom is classified by the typed reader as an environment name
(rather than a literal), decoding it through the environment constructed from
the same ordered C entries produces the exact de Bruijn variable selected by
C's front-to-back name lookup, hence the same concrete binding identity. -/
theorem readTyped_atom_nameEntry_identity
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (atom : NLisp.CMacroCopy.Atom) (entry : NLisp.CNameResolution.Entry)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false) :
    ∃ value : NLisp.TypedExpansion.Var
        (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries))
        (interpret entry.typeTag),
      NLisp.MacroContractPreservation.readTyped
          (typedEnvironmentOfNameEntries interpret entries)
          (.atom atom) = some ⟨interpret entry.typeTag, .var value⟩ ∧
      NLisp.ScopedSyntax.bindingId
          (NLisp.CNameResolution.scope interpret entries) value = entry.identity := by
  obtain ⟨value, lookup, identity⟩ :=
    lookupTyped_nameEntries_findName_identity interpret entries atom.name entry selected
  refine ⟨value, ?_, identity⟩
  simp [NLisp.MacroContractPreservation.readTyped, notTrue, notFalse, notUnit,
    notString, notCharacter, notFloat, notInteger, lookup]

/-- Reader decoding also recovers the exact ordered entry, not only its
identity. This index equality is the compositional input for occurrence-level
annotations and preserves distinction between shadowed same-spelling entries. -/
theorem readTyped_atom_nameEntry_index
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (atom : NLisp.CMacroCopy.Atom) (entry : NLisp.CNameResolution.Entry)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false) :
    ∃ value : NLisp.TypedExpansion.Var
        (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries))
        (interpret entry.typeTag),
      NLisp.MacroContractPreservation.readTyped
          (typedEnvironmentOfNameEntries interpret entries)
          (.atom atom) = some ⟨interpret entry.typeTag, .var value⟩ ∧
      entries.get? value.index = some entry := by
  obtain ⟨value, lookup, indexed⟩ :=
    lookupTyped_nameEntries_findName_index interpret entries atom.name entry selected
  refine ⟨value, ?_, indexed⟩
  simp [NLisp.MacroContractPreservation.readTyped, notTrue, notFalse, notUnit,
    notString, notCharacter, notFloat, notInteger, lookup]

/-- If an existing typed-reader result for an atom is a variable, its
de Bruijn index selects exactly the name-resolution entry chosen by C's
front-to-back lookup. This consumes the reader equation instead of returning
a newly recomputed variable witness. -/
theorem readTyped_atom_variable_result_selects_entry
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (atom : NLisp.CMacroCopy.Atom) (entry : NLisp.CNameResolution.Entry)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries))
      (interpret entry.typeTag))
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (typedRead : NLisp.MacroContractPreservation.readTyped
      (typedEnvironmentOfNameEntries interpret entries) (.atom atom) =
        some ⟨interpret entry.typeTag, .var value⟩) :
    entries.get? value.index = some entry := by
  obtain ⟨selectedValue, selectedRead, selectedIndex⟩ :=
    readTyped_atom_nameEntry_index interpret entries atom entry selected
      notTrue notFalse notUnit notString notCharacter notFloat notInteger
  have pairEq :
      (⟨interpret entry.typeTag, .var value⟩ :
        Σ type, NLisp.TypedExpansion.Expr
          (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries)) type) =
      ⟨interpret entry.typeTag, .var selectedValue⟩ :=
    Option.some.inj (typedRead.symm.trans selectedRead)
  cases pairEq
  exact selectedIndex

/-- The actual atom-reader result determines both its ordered name-table row
and that row's concrete binding identity. The index and identity conclusions
are transported onto the variable returned by `readTyped`, not only onto an
existentially reconstructed witness. -/
theorem readTyped_atom_variable_result_selects_entry_and_identity
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (atom : NLisp.CMacroCopy.Atom) (entry : NLisp.CNameResolution.Entry)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries))
      (interpret entry.typeTag))
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (typedRead : NLisp.MacroContractPreservation.readTyped
      (typedEnvironmentOfNameEntries interpret entries) (.atom atom) =
        some ⟨interpret entry.typeTag, .var value⟩) :
    NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope interpret entries) value = entry.identity ∧
      entries.get? value.index = some entry := by
  obtain ⟨selectedValue, selectedRead, selectedIdentity⟩ :=
    readTyped_atom_nameEntry_identity interpret entries atom entry selected
      notTrue notFalse notUnit notString notCharacter notFloat notInteger
  have selectedIndex := readTyped_atom_variable_result_selects_entry
    interpret entries atom entry value selected notTrue notFalse notUnit
      notString notCharacter notFloat notInteger typedRead
  have pairEq :
      (⟨interpret entry.typeTag, .var value⟩ :
        Σ type, NLisp.TypedExpansion.Expr
          (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries)) type) =
      ⟨interpret entry.typeTag, .var selectedValue⟩ :=
    Option.some.inj (typedRead.symm.trans selectedRead)
  cases pairEq
  exact ⟨selectedIdentity, selectedIndex⟩

/-- If the same source atom is a checked call-site reference, its actual
`readTyped` result resolves to the identity selected by the accepted
`CBindingWalk.Site`. This uses the model's `selected` identity and does not
identify it with the atom's per-occurrence token field. -/
theorem readTyped_atom_result_matches_accepted_site
    (site : NLisp.CBindingWalk.Site) (atom : NLisp.CMacroCopy.Atom)
    (interpret : Nat → NLisp.TypedExpansion.Ty) (type : NLisp.TypedExpansion.Ty)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope interpret site.environment)) type)
    (sameName : site.name = atom.name)
    (accepted : NLisp.CBindingWalk.accepts site = true)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (typedRead : NLisp.MacroContractPreservation.readTyped
      (typedEnvironmentOfNameEntries interpret site.environment) (.atom atom) =
        some ⟨type, .var value⟩) :
    NLisp.ScopedSyntax.bindingId
      (NLisp.CNameResolution.scope interpret site.environment) value = site.selected := by
  obtain ⟨entry, selected, identityEq, _callerMember⟩ :=
    NLisp.CBindingWalk.accepts_atom_selected_entry site atom sameName accepted
  obtain ⟨selectedValue, selectedRead, selectedIdentity⟩ :=
    readTyped_atom_nameEntry_identity interpret site.environment atom entry selected
      notTrue notFalse notUnit notString notCharacter notFloat notInteger
  have resultEq :
      (⟨type, .var value⟩ : Σ resultType, NLisp.TypedExpansion.Expr
        (NLisp.ScopedSyntax.types
          (NLisp.CNameResolution.scope interpret site.environment)) resultType) =
      ⟨interpret entry.typeTag, .var selectedValue⟩ :=
    Option.some.inj (typedRead.symm.trans selectedRead)
  cases resultEq
  exact selectedIdentity.trans identityEq

/-- End-to-end leaf case: when `walk` emits the supplied checked site for an
atom and the site records that atom's spelling and selected identity, the
actual typed-reader variable resolves to the same selected identity. -/
theorem readTyped_identity_of_walked_atom_site
    (fuel : Nat) (definitions : NLisp.CBindingWalk.Definitions)
    (caller : NLisp.CBindingWalk.Environment)
    (atom : NLisp.CMacroCopy.Atom) (selected : Nat)
    (site : NLisp.CBindingWalk.Site)
    (interpret : Nat → NLisp.TypedExpansion.Ty) (type : NLisp.TypedExpansion.Ty)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope interpret site.environment)) type)
    (notLiteral : NLisp.CBindingWalk.literal atom.name = false)
    (walked : NLisp.CBindingWalk.walk (fuel + 1) definitions caller
      (.atom atom selected) = some [site])
    (accepted : NLisp.CBindingWalk.accepts site = true)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (typedRead : NLisp.MacroContractPreservation.readTyped
      (typedEnvironmentOfNameEntries interpret site.environment) (.atom atom) =
        some ⟨type, .var value⟩) :
    NLisp.ScopedSyntax.bindingId
      (NLisp.CNameResolution.scope interpret site.environment) value = selected := by
  obtain ⟨actualEnv, _originLookup, sitesEq⟩ :=
    NLisp.CBindingWalk.walk_atom_nonliteral_site_shape fuel definitions caller
      atom selected [site] notLiteral walked
  have siteEq : site = ⟨atom.name, selected, actualEnv, caller⟩ := by
    simpa using sitesEq
  cases siteEq
  have resolved := readTyped_atom_result_matches_accepted_site
    (⟨atom.name, selected, actualEnv, caller⟩ : NLisp.CBindingWalk.Site) atom
    interpret type value rfl accepted notTrue notFalse notUnit notString
    notCharacter notFloat notInteger typedRead
  exact resolved

/-- A variable occurrence extracted from the intrinsically typed expansion
AST. Its context and type are retained, and `path` is the sequence of child
indices from the root of that expression. -/
structure TypedVariableOccurrence where
  context : List NLisp.TypedExpansion.Ty
  type : NLisp.TypedExpansion.Ty
  path : List Nat
  value : NLisp.TypedExpansion.Var context type

/-- Collect every variable occurrence from the typed expression language,
including occurrences below binders. Child indices follow constructor field
order; binder bodies therefore retain their extended type context. -/
def collectTypedVariableOccurrences (path : List Nat) :
    NLisp.TypedExpansion.Expr context result → List TypedVariableOccurrence
  | .var value => [⟨context, _, path, value⟩]
  | .bool _ | .int _ | .unit | .floatBits _ | .str _ | .char _ |
      .builtin _ | .nil | .none => []
  | .lam body => collectTypedVariableOccurrences (path ++ [0]) body
  | .app function argument =>
      collectTypedVariableOccurrences (path ++ [0]) function ++
        collectTypedVariableOccurrences (path ++ [1]) argument
  | .ite condition yesBranch noBranch =>
      collectTypedVariableOccurrences (path ++ [0]) condition ++
        collectTypedVariableOccurrences (path ++ [1]) yesBranch ++
        collectTypedVariableOccurrences (path ++ [2]) noBranch
  | .cons head tail =>
      collectTypedVariableOccurrences (path ++ [0]) head ++
        collectTypedVariableOccurrences (path ++ [1]) tail
  | .matchList scrutinee emptyBranch fullBranch =>
      collectTypedVariableOccurrences (path ++ [0]) scrutinee ++
        collectTypedVariableOccurrences (path ++ [1]) emptyBranch ++
        collectTypedVariableOccurrences (path ++ [2]) fullBranch
  | .some value => collectTypedVariableOccurrences (path ++ [0]) value
  | .matchOption scrutinee noneBranch someBranch =>
      collectTypedVariableOccurrences (path ++ [0]) scrutinee ++
        collectTypedVariableOccurrences (path ++ [1]) noneBranch ++
        collectTypedVariableOccurrences (path ++ [2]) someBranch
  | .fix body => collectTypedVariableOccurrences (path ++ [0]) body

/-- Enumerate the typed values substituted for every macro-contract input.
Each returned occurrence path is prefixed by its formal input index, followed
by its ordinary path inside that substituted expression. This records input
uses even when the macro output discards an argument. -/
def collectTypedSubstitutionInputOccurrences {Γ : List NLisp.TypedExpansion.Ty}
    (base : Nat) : (arguments : List NLisp.TypedExpansion.Ty) →
      NLisp.TypedExpansion.Sub arguments Γ → List TypedVariableOccurrence
  | [], _ => []
  | _ :: tail, substitution =>
      collectTypedVariableOccurrences [base] (substitution .zero) ++
        collectTypedSubstitutionInputOccurrences (base + 1) tail
          (fun {type} value => substitution (.succ value))

private theorem memAppendLeft {α : Type} (left right : List α) {value : α}
    (member : value ∈ left) : value ∈ left ++ right := by
  induction left with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons]
      rcases List.mem_cons.mp member with same | inTail
      · exact Or.inl same
      · exact Or.inr (ih inTail)

private theorem memAppendRight {α : Type} (left right : List α) {value : α}
    (member : value ∈ right) : value ∈ left ++ right := by
  induction left generalizing member with
  | nil => simpa using member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons]
      exact Or.inr (ih member)

/-- The first contract argument is present in the input-use collector at its
formal slot prefix. -/
theorem collectTypedSubstitutionInputOccurrences_head
    {Γ : List NLisp.TypedExpansion.Ty} {type : NLisp.TypedExpansion.Ty}
    (tail : List NLisp.TypedExpansion.Ty)
    (base : Nat)
    (substitution : NLisp.TypedExpansion.Sub (type :: tail) Γ)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences [base]
      (substitution (.zero : NLisp.TypedExpansion.Var (type :: tail) type))) :
    occurrence ∈ collectTypedSubstitutionInputOccurrences base
      (type :: tail) substitution := by
  simp only [collectTypedSubstitutionInputOccurrences]
  exact memAppendLeft _ _ member

/-- Every variable occurrence in any substituted contract argument appears
in the indexed input-use collection. -/
theorem collectTypedSubstitutionInputOccurrences_complete
    {Γ : List NLisp.TypedExpansion.Ty} (base : Nat)
    (arguments : List NLisp.TypedExpansion.Ty)
    (substitution : NLisp.TypedExpansion.Sub arguments Γ)
    {type : NLisp.TypedExpansion.Ty}
    (argument : NLisp.TypedExpansion.Var arguments type)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences
      [base + argument.index] (substitution argument)) :
    occurrence ∈ collectTypedSubstitutionInputOccurrences base
      arguments substitution := by
  induction arguments generalizing base type with
  | nil => cases argument
  | cons head tail ih =>
      cases argument with
      | zero =>
          simp only [collectTypedSubstitutionInputOccurrences]
          exact memAppendLeft _ _ member
      | succ argument =>
          simp only [collectTypedSubstitutionInputOccurrences]
          apply memAppendRight
          have pathEq : base + (argument.index + 1) = base + 1 + argument.index := by omega
          change occurrence ∈ collectTypedVariableOccurrences
            [base + (argument.index + 1)] (substitution (.succ argument)) at member
          rw [pathEq] at member
          exact ih (base + 1) (fun {type} value => substitution (.succ value))
            argument (by simpa using member)

/-- Follow the constructor-field path convention used by
`collectTypedVariableOccurrences` in the erased untyped AST. -/
def termAtPath : NLisp.TypedExpansion.Term → List Nat → Option NLisp.TypedExpansion.Term
  | term, [] => some term
  | .lam body, 0 :: path => termAtPath body path
  | .app function _, 0 :: path => termAtPath function path
  | .app _ argument, 1 :: path => termAtPath argument path
  | .ite condition _ _, 0 :: path => termAtPath condition path
  | .ite _ yesBranch _, 1 :: path => termAtPath yesBranch path
  | .ite _ _ noBranch, 2 :: path => termAtPath noBranch path
  | .cons head _, 0 :: path => termAtPath head path
  | .cons _ tail, 1 :: path => termAtPath tail path
  | .matchList scrutinee _ _, 0 :: path => termAtPath scrutinee path
  | .matchList _ emptyBranch _, 1 :: path => termAtPath emptyBranch path
  | .matchList _ _ fullBranch, 2 :: path => termAtPath fullBranch path
  | .some value, 0 :: path => termAtPath value path
  | .matchOption scrutinee _ _, 0 :: path => termAtPath scrutinee path
  | .matchOption _ noneBranch _, 1 :: path => termAtPath noneBranch path
  | .matchOption _ _ someBranch, 2 :: path => termAtPath someBranch path
  | .fix body, 0 :: path => termAtPath body path
  | _, _ :: _ => none

/-- The annotated binding walk and the concrete C-tree path selector commute
with `Node.erase`, including paths through nested lists. -/
theorem cBindingWalk_nodeAtPath_erases
    {tree selected : NLisp.CBindingWalk.Node} {path : List Nat}
    (atPath : NLisp.CBindingWalk.nodeAtPath tree path = some selected) :
    NLisp.CExpansion.treeAtPath tree.erase path = some selected.erase := by
  induction path generalizing tree with
  | nil =>
      have same : tree = selected := by
        simpa [NLisp.CBindingWalk.nodeAtPath] using atPath
      subst selected
      simp [NLisp.CExpansion.treeAtPath]
  | cons index path ih =>
      cases tree with
      | atom atom identity =>
          simp [NLisp.CBindingWalk.nodeAtPath] at atPath
      | list children =>
          simp only [NLisp.CBindingWalk.nodeAtPath] at atPath
          cases childAt : children.get? index with
          | none => simp [childAt] at atPath
          | some child =>
              simp only [childAt] at atPath
              have childAtPath := ih atPath
              rw [NLisp.CBindingWalk.erase_list_eq_map]
              simp only [NLisp.CExpansion.treeAtPath]
              rw [List.get?_map, childAt]
              exact childAtPath

/-- Every source site provenance witness identifies a leaf at a concrete C
tree path after erasing the walk annotations. -/
theorem cBindingWalk_siteOriginates_erased_path
    {tree : NLisp.CBindingWalk.Node} {site : NLisp.CBindingWalk.Site}
    (origin : NLisp.CBindingWalk.SiteOriginatesFromNode tree site) :
    ∃ path atom,
      NLisp.CExpansion.treeAtPath tree.erase path = some (.atom atom) ∧
      atom.name = site.name := by
  obtain ⟨path, atom, atPath, nameEq⟩ :=
    NLisp.CBindingWalk.siteOriginatesFromNode_has_path origin
  have erased := cBindingWalk_nodeAtPath_erases atPath
  exact ⟨path, atom, by simpa [NLisp.CBindingWalk.Node.erase] using erased, nameEq⟩

/-- Every collected typed variable occurrence selects the same variable index
in the erased term. This establishes internal typed-AST path fidelity; it does
not assert a relationship between the erased term and a C token tree. -/
private theorem mem_append_iff_path {α : Type} (left right : List α) (value : α) :
    value ∈ left ++ right ↔ value ∈ left ∨ value ∈ right := by
  induction left with
  | nil => simp
  | cons head tail ih => simp [ih, or_assoc]

theorem collectTypedVariableOccurrences_erasure_selects_variable
    (expression : NLisp.TypedExpansion.Expr context result) :
    ∀ basePath occurrence,
      occurrence ∈ collectTypedVariableOccurrences basePath expression →
      ∃ suffix, occurrence.path = basePath ++ suffix ∧
        termAtPath expression.erase suffix =
          some (.var occurrence.value.index) := by
  induction expression with
  | var value =>
      intro basePath occurrence member
      simp only [collectTypedVariableOccurrences] at member
      have same : occurrence = { context := _, type := _, path := basePath, value := value } := by
        simpa using member
      subst occurrence
      exact ⟨[], by simp, rfl⟩
  | bool value => intro basePath occurrence member; simp [collectTypedVariableOccurrences] at member
  | int value => intro basePath occurrence member; simp [collectTypedVariableOccurrences] at member
  | unit => intro basePath occurrence member; simp [collectTypedVariableOccurrences] at member
  | floatBits value => intro basePath occurrence member; simp [collectTypedVariableOccurrences] at member
  | str value => intro basePath occurrence member; simp [collectTypedVariableOccurrences] at member
  | char value => intro basePath occurrence member; simp [collectTypedVariableOccurrences] at member
  | builtin value => intro basePath occurrence member; simp [collectTypedVariableOccurrences] at member
  | nil => intro basePath occurrence member; simp [collectTypedVariableOccurrences] at member
  | none => intro basePath occurrence member; simp [collectTypedVariableOccurrences] at member
  | lam body ih =>
      intro basePath occurrence member
      simp only [collectTypedVariableOccurrences] at member
      obtain ⟨suffix, pathEq, selected⟩ := ih (basePath ++ [0]) occurrence member
      refine ⟨0 :: suffix, ?_, ?_⟩
      · simpa [List.append_assoc] using pathEq
      · exact selected
  | fix body ih =>
      intro basePath occurrence member
      simp only [collectTypedVariableOccurrences] at member
      obtain ⟨suffix, pathEq, selected⟩ := ih (basePath ++ [0]) occurrence member
      refine ⟨0 :: suffix, ?_, ?_⟩
      · simpa [List.append_assoc] using pathEq
      · exact selected
  | some value ih =>
      intro basePath occurrence member
      simp only [collectTypedVariableOccurrences] at member
      obtain ⟨suffix, pathEq, selected⟩ := ih (basePath ++ [0]) occurrence member
      refine ⟨0 :: suffix, ?_, ?_⟩
      · simpa [List.append_assoc] using pathEq
      · exact selected
  | app function argument ihFunction ihArgument =>
      intro basePath occurrence member
      simp only [collectTypedVariableOccurrences, mem_append_iff_path, or_assoc] at member
      rcases member with member | member
      · obtain ⟨suffix, pathEq, selected⟩ := ihFunction (basePath ++ [0]) occurrence member
        refine ⟨0 :: suffix, ?_, ?_⟩
        · simpa [List.append_assoc] using pathEq
        · exact selected
      · obtain ⟨suffix, pathEq, selected⟩ := ihArgument (basePath ++ [1]) occurrence member
        refine ⟨1 :: suffix, ?_, ?_⟩
        · simpa [List.append_assoc] using pathEq
        · exact selected
  | cons head tail ihHead ihTail =>
      intro basePath occurrence member
      simp only [collectTypedVariableOccurrences, mem_append_iff_path, or_assoc] at member
      rcases member with member | member
      · obtain ⟨suffix, pathEq, selected⟩ := ihHead (basePath ++ [0]) occurrence member
        refine ⟨0 :: suffix, ?_, ?_⟩
        · simpa [List.append_assoc] using pathEq
        · exact selected
      · obtain ⟨suffix, pathEq, selected⟩ := ihTail (basePath ++ [1]) occurrence member
        refine ⟨1 :: suffix, ?_, ?_⟩
        · simpa [List.append_assoc] using pathEq
        · exact selected
  | ite condition yesBranch noBranch ihCondition ihYes ihNo =>
      intro basePath occurrence member
      simp only [collectTypedVariableOccurrences, mem_append_iff_path, or_assoc] at member
      rcases member with member | member
      · obtain ⟨suffix, pathEq, selected⟩ := ihCondition (basePath ++ [0]) occurrence member
        refine ⟨0 :: suffix, ?_, ?_⟩
        · simpa [List.append_assoc] using pathEq
        · exact selected
      · rcases member with member | member
        · obtain ⟨suffix, pathEq, selected⟩ := ihYes (basePath ++ [1]) occurrence member
          refine ⟨1 :: suffix, ?_, ?_⟩
          · simpa [List.append_assoc] using pathEq
          · exact selected
        · obtain ⟨suffix, pathEq, selected⟩ := ihNo (basePath ++ [2]) occurrence member
          refine ⟨2 :: suffix, ?_, ?_⟩
          · simpa [List.append_assoc] using pathEq
          · exact selected
  | matchList scrutinee emptyBranch fullBranch ihScrutinee ihEmpty ihFull =>
      intro basePath occurrence member
      simp only [collectTypedVariableOccurrences, mem_append_iff_path, or_assoc] at member
      rcases member with member | member
      · obtain ⟨suffix, pathEq, selected⟩ := ihScrutinee (basePath ++ [0]) occurrence member
        refine ⟨0 :: suffix, ?_, ?_⟩
        · simpa [List.append_assoc] using pathEq
        · exact selected
      · rcases member with member | member
        · obtain ⟨suffix, pathEq, selected⟩ := ihEmpty (basePath ++ [1]) occurrence member
          refine ⟨1 :: suffix, ?_, ?_⟩
          · simpa [List.append_assoc] using pathEq
          · exact selected
        · obtain ⟨suffix, pathEq, selected⟩ := ihFull (basePath ++ [2]) occurrence member
          refine ⟨2 :: suffix, ?_, ?_⟩
          · simpa [List.append_assoc] using pathEq
          · exact selected
  | matchOption scrutinee noneBranch someBranch ihScrutinee ihNone ihSome =>
      intro basePath occurrence member
      simp only [collectTypedVariableOccurrences, mem_append_iff_path, or_assoc] at member
      rcases member with member | member
      · obtain ⟨suffix, pathEq, selected⟩ := ihScrutinee (basePath ++ [0]) occurrence member
        refine ⟨0 :: suffix, ?_, ?_⟩
        · simpa [List.append_assoc] using pathEq
        · exact selected
      · rcases member with member | member
        · obtain ⟨suffix, pathEq, selected⟩ := ihNone (basePath ++ [1]) occurrence member
          refine ⟨1 :: suffix, ?_, ?_⟩
          · simpa [List.append_assoc] using pathEq
          · exact selected
        · obtain ⟨suffix, pathEq, selected⟩ := ihSome (basePath ++ [2]) occurrence member
          refine ⟨2 :: suffix, ?_, ?_⟩
          · simpa [List.append_assoc] using pathEq
          · exact selected

/-- In the reader's binary `+` form, the left source operand becomes the
second argument under the generated builtin application, while the right
source operand is the outer application argument. This gives the exact typed
AST occurrence paths needed to relate reader output to source child paths. -/
theorem collectTypedVariableOccurrences_add_two_vars
    (left right : NLisp.TypedExpansion.Var context .integer) :
    collectTypedVariableOccurrences []
        (.app (.app (.builtin .add) (.var left)) (.var right)) =
      [⟨context, .integer, [0, 1], left⟩,
       ⟨context, .integer, [1], right⟩] := rfl

/-- If both operands of a source `(+ left right)` form decode to integer
variables, `readTyped` constructs the exact application whose typed variable
occurrences are enumerated above. -/
theorem readTyped_add_of_variable_operands
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment context)
    (left right : NLisp.CMacroCopy.Tree)
    (leftValue rightValue : NLisp.TypedExpansion.Var context .integer)
    (leftRead : NLisp.MacroContractPreservation.readTyped environment left =
      some ⟨.integer, .var leftValue⟩)
    (rightRead : NLisp.MacroContractPreservation.readTyped environment right =
      some ⟨.integer, .var rightValue⟩) :
    NLisp.MacroContractPreservation.readTyped environment
        (.list [.atom ⟨"+", none, 0⟩, left, right]) =
      some ⟨.integer,
        .app (.app (.builtin .add) (.var leftValue)) (.var rightValue)⟩ := by
  simp [NLisp.MacroContractPreservation.readTyped, leftRead, rightRead]

/-- The subtraction reader branch has the same source-child shape as `+`;
its typed result remains integer-valued. -/
theorem readTyped_sub_of_variable_operands
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment context)
    (left right : NLisp.CMacroCopy.Tree)
    (leftValue rightValue : NLisp.TypedExpansion.Var context .integer)
    (leftRead : NLisp.MacroContractPreservation.readTyped environment left =
      some ⟨.integer, .var leftValue⟩)
    (rightRead : NLisp.MacroContractPreservation.readTyped environment right =
      some ⟨.integer, .var rightValue⟩) :
    NLisp.MacroContractPreservation.readTyped environment
        (.list [.atom ⟨"-", none, 0⟩, left, right]) =
      some ⟨.integer,
        .app (.app (.builtin .sub) (.var leftValue)) (.var rightValue)⟩ := by
  simp [NLisp.MacroContractPreservation.readTyped, leftRead, rightRead]

/-- The less-than reader branch shares the same operand path map, while its
result type is boolean. -/
theorem readTyped_lt_of_variable_operands
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment context)
    (left right : NLisp.CMacroCopy.Tree)
    (leftValue rightValue : NLisp.TypedExpansion.Var context .integer)
    (leftRead : NLisp.MacroContractPreservation.readTyped environment left =
      some ⟨.integer, .var leftValue⟩)
    (rightRead : NLisp.MacroContractPreservation.readTyped environment right =
      some ⟨.integer, .var rightValue⟩) :
    NLisp.MacroContractPreservation.readTyped environment
        (.list [.atom ⟨"<", none, 0⟩, left, right]) =
      some ⟨.boolean,
        .app (.app (.builtin .lt) (.var leftValue)) (.var rightValue)⟩ := by
  simp [NLisp.MacroContractPreservation.readTyped, leftRead, rightRead]

/-- A successful variable read in the argument position of unary `not` is
preserved by the concrete typed reader, with one source argument child. -/
theorem readTyped_not_of_variable_operand
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment context)
    (argument : NLisp.CMacroCopy.Tree)
    (value : NLisp.TypedExpansion.Var context .boolean)
    (argumentRead : NLisp.MacroContractPreservation.readTyped environment argument =
      some ⟨.boolean, .var value⟩) :
    NLisp.MacroContractPreservation.readTyped environment
        (.list [.atom ⟨"not", none, 0⟩, argument]) =
      some ⟨.boolean, .app (.builtin .not) (.var value)⟩ := by
  simp [NLisp.MacroContractPreservation.readTyped, argumentRead]

/-- A successful integer-variable read in the argument position of
`to-float` is preserved, with the result type changing to floating. -/
theorem readTyped_toFloat_of_variable_operand
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment context)
    (argument : NLisp.CMacroCopy.Tree)
    (value : NLisp.TypedExpansion.Var context .integer)
    (argumentRead : NLisp.MacroContractPreservation.readTyped environment argument =
      some ⟨.integer, .var value⟩) :
    NLisp.MacroContractPreservation.readTyped environment
        (.list [.atom ⟨"to-float", none, 0⟩, argument]) =
      some ⟨.floating, .app (.builtin .toFloat) (.var value)⟩ := by
  have toFloatNeNot : "to-float" ≠ "not" := by decide
  simp [NLisp.MacroContractPreservation.readTyped, argumentRead, toFloatNeNot]

/-- The three direct children of a typed conditional are enumerated in branch
order. -/
theorem collectTypedVariableOccurrences_ite_three_vars
    (conditionValue : NLisp.TypedExpansion.Var context .boolean)
    (yesValue noValue : NLisp.TypedExpansion.Var context resultType) :
    collectTypedVariableOccurrences []
        (.ite (.var conditionValue) (.var yesValue) (.var noValue)) =
      [⟨context, .boolean, [0], conditionValue⟩,
       ⟨context, resultType, [1], yesValue⟩,
       ⟨context, resultType, [2], noValue⟩] := rfl

/-- Independent structural count of variable nodes in a typed expression. -/
def countTypedVariableNodes :
    NLisp.TypedExpansion.Expr context result → Nat
  | .var _ => 1
  | .bool _ | .int _ | .unit | .floatBits _ | .str _ | .char _ |
      .builtin _ | .nil | .none => 0
  | .lam body => countTypedVariableNodes body
  | .app function argument =>
      countTypedVariableNodes function + countTypedVariableNodes argument
  | .ite condition yesBranch noBranch =>
      countTypedVariableNodes condition + countTypedVariableNodes yesBranch +
        countTypedVariableNodes noBranch
  | .cons head tail => countTypedVariableNodes head + countTypedVariableNodes tail
  | .matchList scrutinee emptyBranch fullBranch =>
      countTypedVariableNodes scrutinee + countTypedVariableNodes emptyBranch +
        countTypedVariableNodes fullBranch
  | .some value => countTypedVariableNodes value
  | .matchOption scrutinee noneBranch someBranch =>
      countTypedVariableNodes scrutinee + countTypedVariableNodes noneBranch +
        countTypedVariableNodes someBranch
  | .fix body => countTypedVariableNodes body

/-- The path collector visits each variable node exactly once. -/
theorem collectTypedVariableOccurrences_length (path : List Nat)
    (expression : NLisp.TypedExpansion.Expr context result) :
    (collectTypedVariableOccurrences path expression).length =
      countTypedVariableNodes expression := by
  induction expression generalizing path with
  | var value => rfl
  | bool value => rfl
  | int value => rfl
  | unit => rfl
  | floatBits value => rfl
  | str value => rfl
  | char value => rfl
  | builtin value => rfl
  | lam body ih => simp [collectTypedVariableOccurrences, countTypedVariableNodes, ih]
  | app function argument functionIH argumentIH =>
      simp [collectTypedVariableOccurrences, countTypedVariableNodes,
        functionIH, argumentIH]
  | ite condition yesBranch noBranch conditionIH yesIH noIH =>
      simp [collectTypedVariableOccurrences, countTypedVariableNodes,
        conditionIH, yesIH, noIH, Nat.add_assoc]
  | nil => rfl
  | cons head tail headIH tailIH =>
      simp [collectTypedVariableOccurrences, countTypedVariableNodes,
        headIH, tailIH]
  | matchList scrutinee emptyBranch fullBranch scrutineeIH emptyIH fullIH =>
      simp [collectTypedVariableOccurrences, countTypedVariableNodes,
        scrutineeIH, emptyIH, fullIH, Nat.add_assoc]
  | none => rfl
  | some value ih => simp [collectTypedVariableOccurrences, countTypedVariableNodes, ih]
  | matchOption scrutinee noneBranch someBranch scrutineeIH noneIH someIH =>
      simp [collectTypedVariableOccurrences, countTypedVariableNodes,
        scrutineeIH, noneIH, someIH, Nat.add_assoc]
  | fix body ih => simp [collectTypedVariableOccurrences, countTypedVariableNodes, ih]

private theorem occurrencePathPrefix_lift {path suffix : List Nat}
    {occurrence : TypedVariableOccurrence} (child : Nat)
    (pathEq : occurrence.path = (path ++ [child]) ++ suffix) :
    ∃ rest, occurrence.path = path ++ rest := by
  exact ⟨child :: suffix, by simpa [List.append_assoc] using pathEq⟩

private theorem mem_append_or_of_mem {α : Type} (value : α)
    (left right : List α) (member : value ∈ left ++ right) :
    value ∈ left ∨ value ∈ right := by
  induction left with
  | nil =>
      change value ∈ right at member
      exact Or.inr member
  | cons head tail ih =>
      change value ∈ head :: (tail ++ right) at member
      cases member with
      | head => exact Or.inl (List.Mem.head tail)
      | tail _ inTail =>
        cases ih inTail with
        | inl inLeft => exact Or.inl (List.mem_cons_of_mem head inLeft)
        | inr inRight => exact Or.inr inRight

/-- Every path emitted beneath a subtree is rooted at that subtree's supplied
base path. This lets local occurrence tables be embedded under a parent edge
without changing their relative addresses. -/
theorem collectTypedVariableOccurrences_paths_extend_base (path : List Nat)
    (expression : NLisp.TypedExpansion.Expr context result)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences path expression) :
    ∃ suffix, occurrence.path = path ++ suffix := by
  induction expression generalizing path with
  | var value =>
      change occurrence ∈ [⟨_, _, path, value⟩] at member
      cases member with
      | head => exact ⟨[], by simp⟩
      | tail _ impossible => cases impossible
  | bool value => change occurrence ∈ [] at member; cases member
  | int value => change occurrence ∈ [] at member; cases member
  | unit => change occurrence ∈ [] at member; cases member
  | floatBits value => change occurrence ∈ [] at member; cases member
  | str value => change occurrence ∈ [] at member; cases member
  | char value => change occurrence ∈ [] at member; cases member
  | builtin value => change occurrence ∈ [] at member; cases member
  | lam body ih =>
      change occurrence ∈ collectTypedVariableOccurrences (path ++ [0]) body at member
      obtain ⟨suffix, pathEq⟩ := ih (path := path ++ [0]) member
      exact occurrencePathPrefix_lift 0 pathEq

  | app function argument functionIH argumentIH =>
      change occurrence ∈ collectTypedVariableOccurrences (path ++ [0]) function ++
        collectTypedVariableOccurrences (path ++ [1]) argument at member
      rcases mem_append_or_of_mem occurrence _ _ member with inFunction | inArgument
      · obtain ⟨suffix, pathEq⟩ := functionIH (path := path ++ [0]) inFunction
        exact occurrencePathPrefix_lift 0 pathEq
      · obtain ⟨suffix, pathEq⟩ := argumentIH (path := path ++ [1]) inArgument
        exact occurrencePathPrefix_lift 1 pathEq
  | ite condition yesBranch noBranch conditionIH yesIH noIH =>
      change occurrence ∈ (collectTypedVariableOccurrences (path ++ [0]) condition ++
        collectTypedVariableOccurrences (path ++ [1]) yesBranch) ++
          collectTypedVariableOccurrences (path ++ [2]) noBranch at member
      rcases mem_append_or_of_mem occurrence _ _ member with inEarlier | inNo
      · rcases mem_append_or_of_mem occurrence _ _ inEarlier with inCondition | inYes
        · obtain ⟨suffix, pathEq⟩ := conditionIH (path := path ++ [0]) inCondition
          exact occurrencePathPrefix_lift 0 pathEq
        · obtain ⟨suffix, pathEq⟩ := yesIH (path := path ++ [1]) inYes
          exact occurrencePathPrefix_lift 1 pathEq
      · obtain ⟨suffix, pathEq⟩ := noIH (path := path ++ [2]) inNo
        exact occurrencePathPrefix_lift 2 pathEq
  | nil => change occurrence ∈ [] at member; cases member
  | cons head tail headIH tailIH =>
      change occurrence ∈ collectTypedVariableOccurrences (path ++ [0]) head ++
        collectTypedVariableOccurrences (path ++ [1]) tail at member
      rcases mem_append_or_of_mem occurrence _ _ member with inHead | inTail
      · obtain ⟨suffix, pathEq⟩ := headIH (path := path ++ [0]) inHead
        exact occurrencePathPrefix_lift 0 pathEq
      · obtain ⟨suffix, pathEq⟩ := tailIH (path := path ++ [1]) inTail
        exact occurrencePathPrefix_lift 1 pathEq
  | matchList scrutinee emptyBranch fullBranch scrutineeIH emptyIH fullIH =>
      change occurrence ∈ (collectTypedVariableOccurrences (path ++ [0]) scrutinee ++
        collectTypedVariableOccurrences (path ++ [1]) emptyBranch) ++
          collectTypedVariableOccurrences (path ++ [2]) fullBranch at member
      rcases mem_append_or_of_mem occurrence _ _ member with inEarlier | inFull
      · rcases mem_append_or_of_mem occurrence _ _ inEarlier with inScrutinee | inEmpty
        · obtain ⟨suffix, pathEq⟩ := scrutineeIH (path := path ++ [0]) inScrutinee
          exact occurrencePathPrefix_lift 0 pathEq
        · obtain ⟨suffix, pathEq⟩ := emptyIH (path := path ++ [1]) inEmpty
          exact occurrencePathPrefix_lift 1 pathEq
      · obtain ⟨suffix, pathEq⟩ := fullIH (path := path ++ [2]) inFull
        exact occurrencePathPrefix_lift 2 pathEq
  | none => change occurrence ∈ [] at member; cases member
  | some value ih =>
      change occurrence ∈ collectTypedVariableOccurrences (path ++ [0]) value at member
      obtain ⟨suffix, pathEq⟩ := ih (path := path ++ [0]) member
      exact occurrencePathPrefix_lift 0 pathEq
  | matchOption scrutinee noneBranch someBranch scrutineeIH noneIH someIH =>
      change occurrence ∈ (collectTypedVariableOccurrences (path ++ [0]) scrutinee ++
        collectTypedVariableOccurrences (path ++ [1]) noneBranch) ++
          collectTypedVariableOccurrences (path ++ [2]) someBranch at member
      rcases mem_append_or_of_mem occurrence _ _ member with inEarlier | inSome
      · rcases mem_append_or_of_mem occurrence _ _ inEarlier with inScrutinee | inNone
        · obtain ⟨suffix, pathEq⟩ := scrutineeIH (path := path ++ [0]) inScrutinee
          exact occurrencePathPrefix_lift 0 pathEq
        · obtain ⟨suffix, pathEq⟩ := noneIH (path := path ++ [1]) inNone
          exact occurrencePathPrefix_lift 1 pathEq
      · obtain ⟨suffix, pathEq⟩ := someIH (path := path ++ [2]) inSome
        exact occurrencePathPrefix_lift 2 pathEq
  | fix body ih =>
      change occurrence ∈ collectTypedVariableOccurrences (path ++ [0]) body at member
      obtain ⟨suffix, pathEq⟩ := ih (path := path ++ [0]) member
      exact occurrencePathPrefix_lift 0 pathEq

/-- Occurrence addresses cannot be shallower than the traversal base. This
bound is useful when a local subtree address is embedded in a larger source
tree: the collector never drops any of the enclosing child edges. -/
theorem collectTypedVariableOccurrences_path_length_ge_base
    (path : List Nat)
    (expression : NLisp.TypedExpansion.Expr context result)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences path expression) :
    path.length ≤ occurrence.path.length := by
  obtain ⟨suffix, pathEq⟩ :=
    collectTypedVariableOccurrences_paths_extend_base path expression occurrence member
  rw [pathEq, List.length_append]
  exact Nat.le_add_right _ _

/-- Generic pairwise distinctness of a list after projecting each member to a
key. This is used for occurrence paths, where the occurrence records also
retain context and type information. -/
inductive PairwiseDistinctBy {α : Type} {κ : Type} (key : α → κ) :
    List α → Prop where
  | nil : PairwiseDistinctBy key []
  | cons {head : α} {tail : List α}
      (headFresh : ∀ value, value ∈ tail → key head ≠ key value)
      (tailDistinct : PairwiseDistinctBy key tail) :
      PairwiseDistinctBy key (head :: tail)

theorem PairwiseDistinctBy.append {α κ : Type} (key : α → κ)
    {left right : List α}
    (leftDistinct : PairwiseDistinctBy key left)
    (rightDistinct : PairwiseDistinctBy key right)
    (separated : ∀ first, first ∈ left → ∀ second, second ∈ right →
      key first ≠ key second) :
    PairwiseDistinctBy key (left ++ right) := by
  induction leftDistinct generalizing right with
  | nil => simpa using rightDistinct
  | @cons head tail headFresh _ ih =>
      apply PairwiseDistinctBy.cons
      · intro value member
        rcases mem_append_or_of_mem value tail right member with inTail | inRight
        · exact headFresh value inTail
        · exact separated head (by simp) value inRight
      · apply ih rightDistinct
        intro first firstMember second secondMember
        exact separated first (by simp [firstMember]) second secondMember

private theorem collectedOccurrencePaths_disjoint_of_distinct_edges
    (path : List Nat) (leftEdge rightEdge : Nat)
    (edgesDistinct : leftEdge ≠ rightEdge)
    (leftExpr : NLisp.TypedExpansion.Expr leftContext leftType)
    (rightExpr : NLisp.TypedExpansion.Expr rightContext rightType)
    (leftOccurrence rightOccurrence : TypedVariableOccurrence)
    (leftMember : leftOccurrence ∈
      collectTypedVariableOccurrences (path ++ [leftEdge]) leftExpr)
    (rightMember : rightOccurrence ∈
      collectTypedVariableOccurrences (path ++ [rightEdge]) rightExpr)
    (samePath : leftOccurrence.path = rightOccurrence.path) : False := by
  obtain ⟨leftSuffix, leftPath⟩ := collectTypedVariableOccurrences_paths_extend_base
    (path ++ [leftEdge]) leftExpr leftOccurrence leftMember
  obtain ⟨rightSuffix, rightPath⟩ := collectTypedVariableOccurrences_paths_extend_base
    (path ++ [rightEdge]) rightExpr rightOccurrence rightMember
  have suffixEq : [leftEdge] ++ leftSuffix = [rightEdge] ++ rightSuffix := by
    apply List.append_cancel_left (as := path)
    simpa [List.append_assoc, leftPath, rightPath] using samePath
  have edgeEq : leftEdge = rightEdge := by
    injection suffixEq with edgeEq _
  exact edgesDistinct edgeEq

/-- The typed AST collector emits at most one occurrence at each structural
path. Distinct children use distinct edge indices, and induction preserves
that separation at every expression constructor. -/
theorem collectTypedVariableOccurrences_paths_pairwise_distinct
    (path : List Nat)
    (expression : NLisp.TypedExpansion.Expr context result) :
    PairwiseDistinctBy (fun occurrence : TypedVariableOccurrence => occurrence.path)
      (collectTypedVariableOccurrences path expression) := by
  induction expression generalizing path with
  | var value =>
      apply PairwiseDistinctBy.cons
      · intro occurrence member
        cases member
      · exact PairwiseDistinctBy.nil
  | bool _ => exact PairwiseDistinctBy.nil
  | int _ => exact PairwiseDistinctBy.nil
  | unit => exact PairwiseDistinctBy.nil
  | floatBits _ => exact PairwiseDistinctBy.nil
  | str _ => exact PairwiseDistinctBy.nil
  | char _ => exact PairwiseDistinctBy.nil
  | builtin _ => exact PairwiseDistinctBy.nil
  | lam body ih =>
      simpa [collectTypedVariableOccurrences] using ih (path := path ++ [0])
  | app function argument functionIH argumentIH =>
      apply PairwiseDistinctBy.append
        (fun occurrence : TypedVariableOccurrence => occurrence.path)
        (functionIH (path := path ++ [0]))
        (argumentIH (path := path ++ [1]))
      intro left leftMember right rightMember samePath
      exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
        path 0 1 (by decide) function argument left right leftMember rightMember samePath)
  | ite condition yesBranch noBranch conditionIH yesIH noIH =>
      have firstTwo := PairwiseDistinctBy.append
        (fun occurrence : TypedVariableOccurrence => occurrence.path)
        (conditionIH (path := path ++ [0])) (yesIH (path := path ++ [1]))
        (by
          intro left leftMember right rightMember samePath
          exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
            path 0 1 (by decide) condition yesBranch left right
            leftMember rightMember samePath))
      apply PairwiseDistinctBy.append
        (fun occurrence : TypedVariableOccurrence => occurrence.path)
        firstTwo (noIH (path := path ++ [2]))
      intro left leftMember right rightMember samePath
      rcases mem_append_or_of_mem left _ _ leftMember with inCondition | inYes
      · exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
          path 0 2 (by decide) condition noBranch left right
          inCondition rightMember samePath)
      · exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
          path 1 2 (by decide) yesBranch noBranch left right
          inYes rightMember samePath)
  | nil => exact PairwiseDistinctBy.nil
  | cons head tail headIH tailIH =>
      apply PairwiseDistinctBy.append
        (fun occurrence : TypedVariableOccurrence => occurrence.path)
        (headIH (path := path ++ [0])) (tailIH (path := path ++ [1]))
      intro left leftMember right rightMember samePath
      exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
        path 0 1 (by decide) head tail left right leftMember rightMember samePath)
  | matchList scrutinee emptyBranch fullBranch scrutineeIH emptyIH fullIH =>
      have firstTwo := PairwiseDistinctBy.append
        (fun occurrence : TypedVariableOccurrence => occurrence.path)
        (scrutineeIH (path := path ++ [0])) (emptyIH (path := path ++ [1]))
        (by
          intro left leftMember right rightMember samePath
          exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
            path 0 1 (by decide) scrutinee emptyBranch left right
            leftMember rightMember samePath))
      apply PairwiseDistinctBy.append
        (fun occurrence : TypedVariableOccurrence => occurrence.path)
        firstTwo (fullIH (path := path ++ [2]))
      intro left leftMember right rightMember samePath
      rcases mem_append_or_of_mem left _ _ leftMember with inScrutinee | inEmpty
      · exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
          path 0 2 (by decide) scrutinee fullBranch left right
          inScrutinee rightMember samePath)
      · exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
          path 1 2 (by decide) emptyBranch fullBranch left right
          inEmpty rightMember samePath)
  | none => exact PairwiseDistinctBy.nil
  | some value ih =>
      simpa [collectTypedVariableOccurrences] using ih (path := path ++ [0])
  | matchOption scrutinee noneBranch someBranch scrutineeIH noneIH someIH =>
      have firstTwo := PairwiseDistinctBy.append
        (fun occurrence : TypedVariableOccurrence => occurrence.path)
        (scrutineeIH (path := path ++ [0])) (noneIH (path := path ++ [1]))
        (by
          intro left leftMember right rightMember samePath
          exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
            path 0 1 (by decide) scrutinee noneBranch left right
            leftMember rightMember samePath))
      apply PairwiseDistinctBy.append
        (fun occurrence : TypedVariableOccurrence => occurrence.path)
        firstTwo (someIH (path := path ++ [2]))
      intro left leftMember right rightMember samePath
      rcases mem_append_or_of_mem left _ _ leftMember with inScrutinee | inNone
      · exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
          path 0 2 (by decide) scrutinee someBranch left right
          inScrutinee rightMember samePath)
      · exact False.elim (collectedOccurrencePaths_disjoint_of_distinct_edges
          path 1 2 (by decide) noneBranch someBranch left right
          inNone rightMember samePath)
  | fix body ih =>
      simpa [collectTypedVariableOccurrences] using ih (path := path ++ [0])

/-- For a typed binary application whose function position contains no
variables, each operand occurrence keeps its relative suffix when translated
back into the original C tree. The function expression occupies typed path
`[0, 0]`; the operands occupy `[0, 1]` and `[1]`, corresponding to C-tree
children `[1]` and `[2]`. -/
theorem collectTypedBinaryApplication_occurrence_paths_align_source
    (source leftTree rightTree : NLisp.CMacroCopy.Tree)
    (leftSelected : NLisp.CExpansion.treeAtPath source [1] = some leftTree)
    (rightSelected : NLisp.CExpansion.treeAtPath source [2] = some rightTree)
    (functionExpr : NLisp.TypedExpansion.Expr context
      (.fn inputType (.fn inputType resultType)))
    (functionOccurrencesEmpty :
      collectTypedVariableOccurrences [0, 0] functionExpr = [])
    (leftExpr rightExpr : NLisp.TypedExpansion.Expr context inputType)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.app functionExpr leftExpr) rightExpr)) :
    (∃ suffix,
      occurrence.path = [0, 1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath leftTree suffix) ∨
    (∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([2] ++ suffix) =
        NLisp.CExpansion.treeAtPath rightTree suffix) := by
  change occurrence ∈
    (collectTypedVariableOccurrences [0, 0] functionExpr ++
      collectTypedVariableOccurrences [0, 1] leftExpr) ++
      collectTypedVariableOccurrences [1] rightExpr at member
  rcases mem_append_or_of_mem occurrence _ _ member with functionOrLeft | rightMember
  · rcases mem_append_or_of_mem occurrence _ _ functionOrLeft with
      functionMember | leftMember
    · rw [functionOccurrencesEmpty] at functionMember
      cases functionMember
    · obtain ⟨suffix, pathEq⟩ := collectTypedVariableOccurrences_paths_extend_base
        [0, 1] leftExpr occurrence leftMember
      exact Or.inl ⟨suffix, pathEq,
        NLisp.CExpansion.treeAtPath_append_eq_of_selected source leftTree [1]
          suffix leftSelected⟩
  · obtain ⟨suffix, pathEq⟩ := collectTypedVariableOccurrences_paths_extend_base
      [1] rightExpr occurrence rightMember
    exact Or.inr ⟨suffix, pathEq,
      NLisp.CExpansion.treeAtPath_append_eq_of_selected source rightTree [2]
        suffix rightSelected⟩

/-- For a typed unary application whose function position contains no
variables, every typed operand occurrence keeps its relative suffix when
translated to the unary argument subtree in the C source tree. -/
theorem collectTypedUnaryApplication_occurrence_paths_align_source
    (source argumentTree : NLisp.CMacroCopy.Tree)
    (argumentSelected : NLisp.CExpansion.treeAtPath source [1] = some argumentTree)
    (functionExpr : NLisp.TypedExpansion.Expr context (.fn inputType resultType))
    (functionOccurrencesEmpty : collectTypedVariableOccurrences [0] functionExpr = [])
    (argumentExpr : NLisp.TypedExpansion.Expr context inputType)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app functionExpr argumentExpr)) :
    ∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath argumentTree suffix := by
  change occurrence ∈ collectTypedVariableOccurrences [0] functionExpr ++
    collectTypedVariableOccurrences [1] argumentExpr at member
  rcases mem_append_or_of_mem occurrence _ _ member with functionMember | argumentMember
  · rw [functionOccurrencesEmpty] at functionMember
    cases functionMember
  · obtain ⟨suffix, pathEq⟩ := collectTypedVariableOccurrences_paths_extend_base
      [1] argumentExpr occurrence argumentMember
    exact ⟨suffix, pathEq,
      NLisp.CExpansion.treeAtPath_append_eq_of_selected source argumentTree [1]
        suffix argumentSelected⟩

/-- Unary typed occurrence paths also commute with abstract binding-code
projection, preserving the selected source subtree under `abstractTree`. -/
theorem collectTypedUnaryApplication_occurrence_paths_align_abstract
    (code : BindingCode) (source argumentTree : NLisp.CMacroCopy.Tree)
    (argumentSelected : NLisp.CExpansion.treeAtPath source [1] = some argumentTree)
    (functionExpr : NLisp.TypedExpansion.Expr context (.fn inputType resultType))
    (functionOccurrencesEmpty : collectTypedVariableOccurrences [0] functionExpr = [])
    (argumentExpr : NLisp.TypedExpansion.Expr context inputType)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app functionExpr argumentExpr)) :
    ∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([1] ++ suffix) =
        (NLisp.CExpansion.treeAtPath argumentTree suffix).map (abstractTree code) := by
  obtain ⟨suffix, pathEq, _sourcePath⟩ :=
    collectTypedUnaryApplication_occurrence_paths_align_source source argumentTree
      argumentSelected functionExpr functionOccurrencesEmpty argumentExpr occurrence member
  exact ⟨suffix, pathEq,
    abstractTreeAtPath_append_eq_of_selected code source argumentTree [1]
      suffix argumentSelected⟩

/-- Once the three component reads have succeeded, the production option-match
assembler returns the typed match expression. The reader branch uses this
same helper after performing those reads. -/
theorem assembleTypedOptionMatch_components
    {Γ : List NLisp.TypedExpansion.Ty}
    {elementType resultType : NLisp.TypedExpansion.Ty}
    (scrutineeExpr : NLisp.TypedExpansion.Expr Γ (.option elementType))
    (noneExpr : NLisp.TypedExpansion.Expr Γ resultType)
    (someExpr : NLisp.TypedExpansion.Expr (elementType :: Γ) resultType) :
    NLisp.MacroContractPreservation.assembleTypedOptionMatch
      scrutineeExpr (some ⟨resultType, noneExpr⟩)
        (some ⟨resultType, someExpr⟩) =
      some ⟨resultType, .matchOption scrutineeExpr noneExpr someExpr⟩ := by
  simp [NLisp.MacroContractPreservation.assembleTypedOptionMatch]

/-- Occurrences in the three children of a typed option match align with the
scrutinee and the two case bodies in the concrete C match tree. The case
wrappers occupy source paths `[2, 1]` and `[3, 1]`; binder depth affects the
typed variable value but not this structural path correspondence. -/
theorem collectTypedMatchOption_occurrence_paths_align_source
    (source scrutineeTree noneTree someTree : NLisp.CMacroCopy.Tree)
    (scrutineeSelected : NLisp.CExpansion.treeAtPath source [1] = some scrutineeTree)
    (noneSelected : NLisp.CExpansion.treeAtPath source [2, 1] = some noneTree)
    (someSelected : NLisp.CExpansion.treeAtPath source [3, 1] = some someTree)
    (scrutineeExpr : NLisp.TypedExpansion.Expr context (.option elementType))
    (noneExpr : NLisp.TypedExpansion.Expr context resultType)
    (someExpr : NLisp.TypedExpansion.Expr (elementType :: context) resultType)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.matchOption scrutineeExpr noneExpr someExpr)) :
    (∃ suffix,
      occurrence.path = [0] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath scrutineeTree suffix) ∨
    (∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([2, 1] ++ suffix) =
        NLisp.CExpansion.treeAtPath noneTree suffix) ∨
    (∃ suffix,
      occurrence.path = [2] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([3, 1] ++ suffix) =
        NLisp.CExpansion.treeAtPath someTree suffix) := by
  change occurrence ∈
    (collectTypedVariableOccurrences [0] scrutineeExpr ++
      collectTypedVariableOccurrences [1] noneExpr) ++
      collectTypedVariableOccurrences [2] someExpr at member
  rcases mem_append_or_of_mem occurrence _ _ member with scrutineeOrNone | someMember
  · rcases mem_append_or_of_mem occurrence _ _ scrutineeOrNone with
      scrutineeMember | noneMember
    · obtain ⟨suffix, pathEq⟩ := collectTypedVariableOccurrences_paths_extend_base
        [0] scrutineeExpr occurrence scrutineeMember
      exact Or.inl ⟨suffix, pathEq,
        NLisp.CExpansion.treeAtPath_append_eq_of_selected source scrutineeTree [1]
          suffix scrutineeSelected⟩
    · obtain ⟨suffix, pathEq⟩ := collectTypedVariableOccurrences_paths_extend_base
        [1] noneExpr occurrence noneMember
      exact Or.inr (Or.inl ⟨suffix, pathEq,
        NLisp.CExpansion.treeAtPath_append_eq_of_selected source noneTree [2, 1]
          suffix noneSelected⟩)
  · obtain ⟨suffix, pathEq⟩ := collectTypedVariableOccurrences_paths_extend_base
      [2] someExpr occurrence someMember
    exact Or.inr (Or.inr ⟨suffix, pathEq,
      NLisp.CExpansion.treeAtPath_append_eq_of_selected source someTree [3, 1]
        suffix someSelected⟩)

/-- The match-option source paths commute with abstract binding-code
projection on the scrutinee and both case bodies. -/
theorem collectTypedMatchOption_occurrence_paths_align_abstract
    (code : BindingCode) (source scrutineeTree noneTree someTree : NLisp.CMacroCopy.Tree)
    (scrutineeSelected : NLisp.CExpansion.treeAtPath source [1] = some scrutineeTree)
    (noneSelected : NLisp.CExpansion.treeAtPath source [2, 1] = some noneTree)
    (someSelected : NLisp.CExpansion.treeAtPath source [3, 1] = some someTree)
    (scrutineeExpr : NLisp.TypedExpansion.Expr context (.option elementType))
    (noneExpr : NLisp.TypedExpansion.Expr context resultType)
    (someExpr : NLisp.TypedExpansion.Expr (elementType :: context) resultType)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.matchOption scrutineeExpr noneExpr someExpr)) :
    (∃ suffix,
      occurrence.path = [0] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([1] ++ suffix) =
        (NLisp.CExpansion.treeAtPath scrutineeTree suffix).map (abstractTree code)) ∨
    (∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([2, 1] ++ suffix) =
        (NLisp.CExpansion.treeAtPath noneTree suffix).map (abstractTree code)) ∨
    (∃ suffix,
      occurrence.path = [2] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([3, 1] ++ suffix) =
        (NLisp.CExpansion.treeAtPath someTree suffix).map (abstractTree code)) := by
  rcases collectTypedMatchOption_occurrence_paths_align_source source scrutineeTree
      noneTree someTree scrutineeSelected noneSelected someSelected scrutineeExpr
      noneExpr someExpr occurrence member with
    ⟨suffix, pathEq, _⟩ | ⟨suffix, pathEq, _⟩ | ⟨suffix, pathEq, _⟩
  · exact Or.inl ⟨suffix, pathEq,
      abstractTreeAtPath_append_eq_of_selected code source scrutineeTree [1]
        suffix scrutineeSelected⟩
  · exact Or.inr (Or.inl ⟨suffix, pathEq,
      abstractTreeAtPath_append_eq_of_selected code source noneTree [2, 1]
        suffix noneSelected⟩)
  · exact Or.inr (Or.inr ⟨suffix, pathEq,
      abstractTreeAtPath_append_eq_of_selected code source someTree [3, 1]
        suffix someSelected⟩)

/-- The addition reader uses the no-variable builtin function position, so
the generic binary-application path translation specializes directly. -/
theorem collectTypedAddition_occurrence_paths_align_source
    (source leftTree rightTree : NLisp.CMacroCopy.Tree)
    (leftSelected : NLisp.CExpansion.treeAtPath source [1] = some leftTree)
    (rightSelected : NLisp.CExpansion.treeAtPath source [2] = some rightTree)
    (leftExpr rightExpr : NLisp.TypedExpansion.Expr context .integer)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.app (.builtin .add) leftExpr) rightExpr)) :
    (∃ suffix,
      occurrence.path = [0, 1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath leftTree suffix) ∨
    (∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([2] ++ suffix) =
        NLisp.CExpansion.treeAtPath rightTree suffix) := by
  exact collectTypedBinaryApplication_occurrence_paths_align_source
    source leftTree rightTree leftSelected rightSelected (.builtin .add)
    (by simp [collectTypedVariableOccurrences])
    leftExpr rightExpr occurrence member

/-- The typed binary-application source-path result lifts through binding
abstraction: each variable occurrence in either operand selects the
corresponding abstract subtree path, preserving the abstract binding role. -/
theorem collectTypedBinaryApplication_occurrence_paths_align_abstract
    (code : BindingCode) (source leftTree rightTree : NLisp.CMacroCopy.Tree)
    (leftSelected : NLisp.CExpansion.treeAtPath source [1] = some leftTree)
    (rightSelected : NLisp.CExpansion.treeAtPath source [2] = some rightTree)
    (functionExpr : NLisp.TypedExpansion.Expr context
      (.fn inputType (.fn inputType resultType)))
    (functionOccurrencesEmpty :
      collectTypedVariableOccurrences [0, 0] functionExpr = [])
    (leftExpr rightExpr : NLisp.TypedExpansion.Expr context inputType)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.app functionExpr leftExpr) rightExpr)) :
    (∃ suffix,
      occurrence.path = [0, 1] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([1] ++ suffix) =
        (NLisp.CExpansion.treeAtPath leftTree suffix).map (abstractTree code)) ∨
    (∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([2] ++ suffix) =
        (NLisp.CExpansion.treeAtPath rightTree suffix).map (abstractTree code)) := by
  rcases collectTypedBinaryApplication_occurrence_paths_align_source
      source leftTree rightTree leftSelected rightSelected functionExpr
      functionOccurrencesEmpty leftExpr rightExpr occurrence member with
    ⟨suffix, pathEq, _⟩ | ⟨suffix, pathEq, _⟩
  · exact Or.inl ⟨suffix, pathEq,
      abstractTreeAtPath_append_eq_of_selected code source leftTree [1]
        suffix leftSelected⟩
  · exact Or.inr ⟨suffix, pathEq,
      abstractTreeAtPath_append_eq_of_selected code source rightTree [2]
        suffix rightSelected⟩

/-- Collect variable uses from the intrinsically typed output attached to an
actual certified C macro step. The step's `output_corresponds` field remains
the bridge to its concrete C output tree. -/
def collectCTypedStepOutputOccurrences {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result) : List TypedVariableOccurrence :=
  collectTypedVariableOccurrences [] step.typed.output

/-- Collect every variable occurrence in the typed macro arguments supplied
to a C typed step. These occurrences come from the typed contract
substitution; matching them to concrete C input paths is a further bridge. -/
def collectCTypedStepInputOccurrences {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result) : List TypedVariableOccurrence :=
  collectTypedSubstitutionInputOccurrences 0 arguments step.typed.substitution

/-- Any variable in a selected typed macro argument is included in the
step's input-use collection. -/
theorem collectCTypedStepInputOccurrences_complete
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    {type : NLisp.TypedExpansion.Ty}
    (argument : NLisp.TypedExpansion.Var arguments type)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences
      [argument.index] (step.typed.substitution argument)) :
    occurrence ∈ collectCTypedStepInputOccurrences step := by
  exact collectTypedSubstitutionInputOccurrences_complete 0 arguments
    step.typed.substitution argument occurrence (by simpa using member)

/-- The core typed reader resolves an atomic C-tree occurrence by spelling;
the atom's concrete token and origin are not observed. This records why the
reader alone cannot discharge identity-sensitive binding resolution. -/
theorem readTyped_eq_of_same_atom_name
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment context)
    (left right : NLisp.CMacroCopy.Atom) (sameName : left.name = right.name) :
    NLisp.MacroContractPreservation.readTyped environment (.atom left) =
      NLisp.MacroContractPreservation.readTyped environment (.atom right) := by
  cases left with
  | mk leftName leftOrigin leftToken =>
      cases right with
      | mk rightName rightOrigin rightToken =>
          have namesEqual : leftName = rightName := sameName
          subst rightName
          rw [NLisp.MacroContractPreservation.readTyped.eq_1,
            NLisp.MacroContractPreservation.readTyped.eq_1]

/-- Check that an occurrence's abstract binding role is valid in an
instantiation and realizes to the concrete token identity observed by the
typed scoped syntax. This connects a checked interface use to the concrete
slot map / rigid identity / generated-token schedule. -/
instance (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (identity : Nat) :
    Decidable (instantiation.Valid use.binding ∧
      instantiation.realize use.binding = identity) := by
  cases binding : use.binding <;>
    simp only [BindingInstantiation.Valid, BindingInstantiation.realize, binding] <;>
    infer_instance

def checkTypedBindingUseRealization (instantiation : BindingInstantiation)
    (use : TypedBindingUse) (identity : Nat) : Bool :=
  decide (instantiation.Valid use.binding ∧
    instantiation.realize use.binding = identity)

theorem checkTypedBindingUseRealization_sound
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (identity : Nat)
    (accepted : checkTypedBindingUseRealization instantiation use identity = true) :
    instantiation.Valid use.binding ∧
      instantiation.realize use.binding = identity := by
  exact of_decide_eq_true accepted

theorem checkTypedBindingUseRealization_complete
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (identity : Nat)
    (validAndRealizes : instantiation.Valid use.binding ∧
      instantiation.realize use.binding = identity) :
    checkTypedBindingUseRealization instantiation use identity = true :=
  by exact decide_eq_true validAndRealizes

theorem checkTypedBindingUseRealization_eq_true_iff
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (identity : Nat) :
    checkTypedBindingUseRealization instantiation use identity = true ↔
      instantiation.Valid use.binding ∧
        instantiation.realize use.binding = identity :=
  ⟨checkTypedBindingUseRealization_sound instantiation use identity,
    checkTypedBindingUseRealization_complete instantiation use identity⟩

def typedBindingUse_witness_of_realization_check
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (identity : Nat)
    (accepted : checkTypedBindingUseRealization instantiation use identity = true) :
    Σ' binding : AbstractBinding,
      instantiation.Valid binding ∧ instantiation.realize binding = identity := by
  exact ⟨use.binding,
    (checkTypedBindingUseRealization_sound instantiation use identity accepted).1,
    (checkTypedBindingUseRealization_sound instantiation use identity accepted).2⟩

/-- Combined checker for an interface occurrence and its concrete identity.
Successful checking supplies both the typed interface admission fact and a
valid role witness for the identity resolved by the concrete instantiation. -/
def checkTypedBindingUseAtIdentity (interface : BindingInterface)
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (identity : Nat) : Bool :=
  checkTypedBindingUse interface use &&
    checkTypedBindingUseRealization instantiation use identity

theorem checkTypedBindingUseAtIdentity_sound (interface : BindingInterface)
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (identity : Nat)
    (accepted : checkTypedBindingUseAtIdentity interface instantiation use identity = true) :
    interface.AdmitsTypedBindingUse use ∧
      (∃ binding, instantiation.Valid binding ∧
        instantiation.realize binding = identity ∧ binding = use.binding) := by
  simp only [checkTypedBindingUseAtIdentity, Bool.and_eq_true] at accepted
  have realization := checkTypedBindingUseRealization_sound
    instantiation use identity accepted.2
  exact ⟨checkTypedBindingUse_sound interface use accepted.1,
    ⟨use.binding, realization.1, realization.2, rfl⟩⟩

theorem checkTypedBindingUseAtIdentity_complete (interface : BindingInterface)
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (identity : Nat)
    (admitted : interface.AdmitsTypedBindingUse use)
    (witness : ∃ binding, instantiation.Valid binding ∧
      instantiation.realize binding = identity ∧ binding = use.binding) :
    checkTypedBindingUseAtIdentity interface instantiation use identity = true := by
  obtain ⟨binding, valid, realizes, bindingMatches⟩ := witness
  have interfaceCheck := checkTypedBindingUse_complete interface use admitted
  have realizationCheck : checkTypedBindingUseRealization instantiation use identity = true := by
    apply checkTypedBindingUseRealization_complete
    constructor
    · simpa [bindingMatches] using valid
    · simpa [bindingMatches] using realizes
  simp [checkTypedBindingUseAtIdentity, interfaceCheck, realizationCheck]

/-- Variant that obtains the observed identity from a genuinely typed
de Bruijn variable in a `ScopedSyntax` environment instead of accepting an
unstructured numeric token argument. -/
def checkTypedBindingUseAtScopedVar (interface : BindingInterface)
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (scope : NLisp.ScopedSyntax.Scope)
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types scope) use.type) : Bool :=
  checkTypedBindingUseAtIdentity interface instantiation use
    (NLisp.ScopedSyntax.bindingId scope v)

theorem checkTypedBindingUseAtScopedVar_sound (interface : BindingInterface)
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (scope : NLisp.ScopedSyntax.Scope)
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types scope) use.type)
    (accepted : checkTypedBindingUseAtScopedVar interface instantiation use
      scope v = true) :
    interface.AdmitsTypedBindingUse use ∧
      (∃ binding, instantiation.Valid binding ∧
        instantiation.realize binding = NLisp.ScopedSyntax.bindingId scope v ∧
        binding = use.binding) ∧
      (resolveScopedVariable scope v).type = use.type := by
  exact ⟨(checkTypedBindingUseAtIdentity_sound interface instantiation use
      (NLisp.ScopedSyntax.bindingId scope v) accepted).1,
    (checkTypedBindingUseAtIdentity_sound interface instantiation use
      (NLisp.ScopedSyntax.bindingId scope v) accepted).2,
    resolveScopedVariable_type scope v⟩

/-- A declared generated binding is accepted at the head of a typed scope
when that head carries the token scheduled by the instantiation's fresh base.
This connects the interface offset, lexical path visibility, typed variable,
and concrete generated token in one checker result. -/
theorem checkTypedGeneratedBindingAtHead_complete
    (interface : BindingInterface) (instantiation : BindingInstantiation)
    (use : TypedBindingUse) (offset : Nat) (tail : NLisp.ScopedSyntax.Scope)
    (entry : GeneratedBinding)
    (entryMember : entry ∈ interface.generated.binders)
    (entryOffset : entry.offset = offset)
    (entryName : entry.name = use.name)
    (entryType : entry.type = use.type)
    (visible : ScopePathPrefix entry.scopePath use.scopePath)
    (useBinding : use.binding = .generated offset) :
    checkTypedBindingUseAtScopedVar interface instantiation use
      ({ identity := instantiateGeneratedToken instantiation.freshBase offset,
         type := use.type } :: tail) .zero = true := by
  have admitted : interface.AdmitsTypedBindingUse use := by
    simp only [BindingInterface.AdmitsTypedBindingUse, useBinding]
    exact ⟨entry, entryMember, entryOffset, entryName, entryType, visible⟩
  have realization :
      instantiation.Valid use.binding ∧
        instantiation.realize use.binding =
          NLisp.ScopedSyntax.bindingId
            ({ identity := instantiateGeneratedToken instantiation.freshBase offset,
               type := use.type } :: tail) (show NLisp.ScopedSyntax.Var
                  (NLisp.ScopedSyntax.types
                    ({ identity := instantiateGeneratedToken instantiation.freshBase offset,
                       type := use.type } :: tail)) use.type from .zero) := by
    simp only [useBinding]
    simp [BindingInstantiation.Valid, BindingInstantiation.realize,
      NLisp.ScopedSyntax.bindingId, instantiateGeneratedToken]
  change checkTypedBindingUseAtIdentity interface instantiation use
    (instantiateGeneratedToken instantiation.freshBase offset) = true
  apply checkTypedBindingUseAtIdentity_complete interface instantiation use _ admitted
  exact ⟨.generated offset, by simpa [useBinding] using realization.1,
    by simpa [useBinding] using realization.2, useBinding.symm⟩

/-- An accepted typed scoped use identifies the same abstract role as a C
atom at that token, provided the two realization functions agree for the
role. This is the local name-resolution-to-template-abstraction bridge. -/
theorem checkedTypedUse_matchesAbstractAtom
    (code : BindingCode) (interface : BindingInterface)
    (instantiation : BindingInstantiation) (use : TypedBindingUse)
    (scope : NLisp.ScopedSyntax.Scope)
    (value : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types scope) use.type)
    (atom : NLisp.CMacroCopy.Atom)
    (accepted : checkTypedBindingUseAtScopedVar interface instantiation use
      scope value = true)
    (realizationAgree : code.realize use.binding =
      instantiation.realize use.binding)
    (tokenMatches : NLisp.ScopedSyntax.bindingId scope value = atom.token) :
    interface.AdmitsTypedBindingUse use ∧
      (abstractAtom code atom).binding = use.binding ∧
      (resolveScopedVariable scope value).type = use.type := by
  obtain ⟨admitted, role, typeCorrect⟩ :=
    checkTypedBindingUseAtScopedVar_sound interface instantiation use scope value accepted
  obtain ⟨binding, valid, realizes, bindingMatches⟩ := role
  have codeRealizes : code.realize use.binding = atom.token := by
    rw [realizationAgree, ← bindingMatches]
    exact realizes.trans tokenMatches
  exact ⟨admitted,
    abstractAtom_binding_eq_of_realizes code atom use.binding codeRealizes,
    typeCorrect⟩

/-- One explicitly supplied interface-use record paired with a typed variable
that identifies its actual lexical binding in the scoped syntax semantics. -/
structure TypedScopedBindingUse where
  use : TypedBindingUse
  scope : NLisp.ScopedSyntax.Scope
  value : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types scope) use.type

/-- Name-resolution data paired with one typed-AST variable occurrence. The
typed AST determines type and path; a producer of binding metadata supplies
the abstract role, spelling, origin, and lexical scope. The equality proof
ensures the de Bruijn variable can be transported into that scope. -/
structure TypedOccurrenceResolution (occurrence : TypedVariableOccurrence) where
  binding : AbstractBinding
  name : String
  origin : Option Nat
  scope : NLisp.ScopedSyntax.Scope
  scopeTypesMatch : NLisp.ScopedSyntax.types scope = occurrence.context

/-- A typed de Bruijn variable at index `n` selects the `n`th entry of the
corresponding ordered C name environment, with exactly the same interpreted
type. -/
theorem typedNameEntryAtVar
    (interpret : Nat → NLisp.TypedExpansion.Ty) :
    (value : NLisp.TypedExpansion.Var context type) →
    (entries : List NLisp.CNameResolution.Entry) →
    (contextsMatch : entries.map (fun entry => interpret entry.typeTag) = context) →
    ∃ selected, entries.get? value.index = some selected ∧
      interpret selected.typeTag = type := by
  intro value
  induction value with
  | zero =>
      intro entries contextsMatch
      cases entries with
      | nil => simp at contextsMatch
      | cons head tail =>
          simp only [List.map_cons] at contextsMatch
          refine ⟨head, ?_, (List.cons.inj contextsMatch).1⟩
          simp [NLisp.TypedExpansion.Var.index]
  | succ value ih =>
      intro entries contextsMatch
      cases entries with
      | nil => simp at contextsMatch
      | cons head tail =>
          simp only [List.map_cons] at contextsMatch
          obtain ⟨selected, selectedAt, typeMatches⟩ :=
            ih tail (List.cons.inj contextsMatch).2
          refine ⟨selected, ?_, typeMatches⟩
          simpa [NLisp.TypedExpansion.Var.index] using selectedAt

/-- Construct the resolver annotation from the C name environment at the
occurrence's de Bruijn index. Its name and scope are derived from that exact
entry; role classification and macro origin remain explicit policies. -/
def resolveTypedOccurrenceFromEntries
    (occurrence : TypedVariableOccurrence)
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (scopeTypesMatch : NLisp.ScopedSyntax.types
      (NLisp.CNameResolution.scope interpret entries) = occurrence.context)
    (classify : NLisp.CNameResolution.Entry → AbstractBinding)
    (originOf : NLisp.CNameResolution.Entry → Option Nat) :
    Option (TypedOccurrenceResolution occurrence) :=
  (entries.get? occurrence.value.index).map fun selected =>
    ⟨classify selected, selected.name, originOf selected,
      NLisp.CNameResolution.scope interpret entries, scopeTypesMatch⟩

/-- If the typed variable's de Bruijn index points to a known C entry, the
occurrence resolver returns that entry's annotation without changing its
position or scope. -/
theorem resolveTypedOccurrenceFromEntries_selected
    (occurrence : TypedVariableOccurrence)
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (scopeTypesMatch : NLisp.ScopedSyntax.types
      (NLisp.CNameResolution.scope interpret entries) = occurrence.context)
    (classify : NLisp.CNameResolution.Entry → AbstractBinding)
    (originOf : NLisp.CNameResolution.Entry → Option Nat)
    (entry : NLisp.CNameResolution.Entry)
    (selected : entries.get? occurrence.value.index = some entry) :
    resolveTypedOccurrenceFromEntries occurrence interpret entries
      scopeTypesMatch classify originOf = some
        ⟨classify entry, entry.name, originOf entry,
          NLisp.CNameResolution.scope interpret entries, scopeTypesMatch⟩ := by
  simp [resolveTypedOccurrenceFromEntries, selected]

/-- Matching the occurrence context to the C scope makes environment-based
resolution total: every typed variable index denotes a real C name entry. -/
theorem resolveTypedOccurrenceFromEntries_isSome
    (occurrence : TypedVariableOccurrence)
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (scopeTypesMatch : NLisp.ScopedSyntax.types
      (NLisp.CNameResolution.scope interpret entries) = occurrence.context)
    (classify : NLisp.CNameResolution.Entry → AbstractBinding)
    (originOf : NLisp.CNameResolution.Entry → Option Nat) :
    (resolveTypedOccurrenceFromEntries occurrence interpret entries
      scopeTypesMatch classify originOf).isSome = true := by
  have contextsMatch : entries.map (fun entry => interpret entry.typeTag) =
      occurrence.context := by
    simpa [NLisp.CNameResolution.scope, NLisp.ScopedSyntax.types,
      Function.comp_def] using scopeTypesMatch
  obtain ⟨selected, selectedAt, _⟩ :=
    typedNameEntryAtVar interpret occurrence.value entries contextsMatch
  simp [resolveTypedOccurrenceFromEntries, selectedAt]

/-- A resolver result paired with the exact C name entry and a proof-carrying
abstract role for that entry's concrete identity. This is the checked variant
used when extracting reusable interface footprints. -/
structure WitnessedTypedOccurrenceResolution (instantiation : BindingInstantiation)
    (occurrence : TypedVariableOccurrence) (entries : List NLisp.CNameResolution.Entry)
    (originOf : NLisp.CNameResolution.Entry → Option Nat)
    where
  entry : NLisp.CNameResolution.Entry
  annotation : TypedOccurrenceResolution occurrence
  entrySelected : entries.get? occurrence.value.index = some entry
  annotationName : annotation.name = entry.name
  annotationOrigin : annotation.origin = originOf entry
  roleValid : instantiation.Valid annotation.binding
  roleRealizes : instantiation.realize annotation.binding = entry.identity

/-- The selected C name entry in a witnessed resolution has the typed
occurrence's type under the same type-tag interpretation. This follows from
the occurrence's de Bruijn index and the scope/context agreement; role and
origin evidence do not affect the type proof. -/
theorem WitnessedTypedOccurrenceResolution.entry_type
    (instantiation : BindingInstantiation) (occurrence : TypedVariableOccurrence)
    (entries : List NLisp.CNameResolution.Entry)
    (originOf : NLisp.CNameResolution.Entry → Option Nat)
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (resolution : WitnessedTypedOccurrenceResolution instantiation occurrence
      entries originOf)
    (scopeMatchesEntries : resolution.annotation.scope =
      NLisp.CNameResolution.scope interpret entries) :
    interpret resolution.entry.typeTag = occurrence.type := by
  have contextsMatch : entries.map (fun entry => interpret entry.typeTag) =
      occurrence.context := by
    have scopeTypesMatch := resolution.annotation.scopeTypesMatch
    rw [scopeMatchesEntries, NLisp.CNameResolution.scope,
      NLisp.ScopedSyntax.types] at scopeTypesMatch
    simpa [NLisp.CNameResolution.scope, NLisp.ScopedSyntax.types,
      Function.comp_def] using scopeTypesMatch
  obtain ⟨selected, selectedAt, typeMatches⟩ :=
    typedNameEntryAtVar interpret occurrence.value entries contextsMatch
  have selectedEq : selected = resolution.entry :=
    Option.some.inj (selectedAt.symm.trans resolution.entrySelected)
  simpa [selectedEq] using typeMatches

/-- Enumerate the abstract roles named by an interface. Builtin roles are
identity-bearing and are supplied separately by the concrete entry. -/
def interfaceBindingCandidates (interface : BindingInterface) : List AbstractBinding :=
  interface.externalBindings.map (fun binding => AbstractBinding.external binding.slot) ++
  interface.rigidBindings.map (fun binding => AbstractBinding.rigid binding.identity) ++
  interface.generated.binders.map (fun binding => AbstractBinding.generated binding.offset)

structure ValidBindingRoleResolution (instantiation : BindingInstantiation)
    (identity : Nat) where
  binding : AbstractBinding
  valid : instantiation.Valid binding
  realizes : instantiation.realize binding = identity

def findValidBindingRoleRealizing (instantiation : BindingInstantiation)
    (identity : Nat) : List AbstractBinding →
      Option (ValidBindingRoleResolution instantiation identity)
  | [] => none
  | binding :: tail =>
      letI : Decidable (instantiation.Valid binding) := by
        cases binding <;> dsimp [BindingInstantiation.Valid] <;> infer_instance
      if valid : instantiation.Valid binding then
        if realizes : instantiation.realize binding = identity then
          some ⟨binding, valid, realizes⟩
        else findValidBindingRoleRealizing instantiation identity tail
      else findValidBindingRoleRealizing instantiation identity tail

theorem findValidBindingRoleRealizing_complete (instantiation : BindingInstantiation)
    (identity : Nat) (roles : List AbstractBinding) (binding : AbstractBinding)
    (member : binding ∈ roles) (valid : instantiation.Valid binding)
    (realizes : instantiation.realize binding = identity) :
    (findValidBindingRoleRealizing instantiation identity roles).isSome = true := by
  induction roles generalizing binding valid realizes with
  | nil => simp at member
  | cons head tail ih =>
      letI : Decidable (instantiation.Valid head) := by
        cases head <;> dsimp [BindingInstantiation.Valid] <;> infer_instance
      by_cases headValid : instantiation.Valid head
      · by_cases headRealizes : instantiation.realize head = identity
        · simp [findValidBindingRoleRealizing, headValid, headRealizes]
        · have tailMember : binding ∈ tail := by
            rcases List.mem_cons.mp member with same | inTail
            · subst binding
              exact False.elim (headRealizes realizes)
            · exact inTail
          simp [findValidBindingRoleRealizing, headValid, headRealizes]
          exact ih binding tailMember valid realizes
      · have tailMember : binding ∈ tail := by
          rcases List.mem_cons.mp member with same | inTail
          · subst binding
            exact False.elim (headValid valid)
          · exact inTail
        simp [findValidBindingRoleRealizing, headValid]
        exact ih binding tailMember valid realizes

theorem findValidBindingRoleRealizing_sound (instantiation : BindingInstantiation)
    (identity : Nat) (roles : List AbstractBinding)
    (result : ValidBindingRoleResolution instantiation identity)
    (accepted : findValidBindingRoleRealizing instantiation identity roles = some result) :
    result.binding ∈ roles ∧ instantiation.Valid result.binding ∧
      instantiation.realize result.binding = identity := by
  induction roles with
  | nil => simp [findValidBindingRoleRealizing] at accepted
  | cons head tail ih =>
      letI : Decidable (instantiation.Valid head) := by
        cases head <;> dsimp [BindingInstantiation.Valid] <;> infer_instance
      by_cases headValid : instantiation.Valid head
      · by_cases headRealizes : instantiation.realize head = identity
        · simp [findValidBindingRoleRealizing, headValid, headRealizes] at accepted
          have resultValid := result.valid
          have resultRealizes := result.realizes
          cases accepted
          exact ⟨by simp, resultValid, resultRealizes⟩
        · have tailAccepted : findValidBindingRoleRealizing instantiation identity tail =
              some result := by
            simpa [findValidBindingRoleRealizing, headValid, headRealizes] using accepted
          obtain ⟨member, valid, realizes⟩ := ih tailAccepted
          exact ⟨by simp [member], valid, realizes⟩
      · have tailAccepted : findValidBindingRoleRealizing instantiation identity tail =
            some result := by
          simpa [findValidBindingRoleRealizing, headValid] using accepted
        obtain ⟨member, valid, realizes⟩ := ih tailAccepted
        exact ⟨by simp [member], valid, realizes⟩

/-- Find the interface role that realizes a concrete identity. This replaces
an unconstrained classifier callback with a finite search over the interface
and the builtin role encoded by the concrete identity. -/
def classifyInterfaceBindingIdentity (instantiation : BindingInstantiation)
    (interface : BindingInterface) (identity : Nat) :
    Option (ValidBindingRoleResolution instantiation identity) :=
  findValidBindingRoleRealizing instantiation identity
    (AbstractBinding.builtin identity :: interfaceBindingCandidates interface)

theorem classifyInterfaceBindingIdentity_complete (instantiation : BindingInstantiation)
    (interface : BindingInterface) (identity : Nat) (binding : AbstractBinding)
    (member : binding ∈ AbstractBinding.builtin identity ::
      interfaceBindingCandidates interface)
    (valid : instantiation.Valid binding)
    (realizes : instantiation.realize binding = identity) :
    (classifyInterfaceBindingIdentity instantiation interface identity).isSome = true := by
  simpa [classifyInterfaceBindingIdentity] using
    findValidBindingRoleRealizing_complete instantiation identity
      (AbstractBinding.builtin identity :: interfaceBindingCandidates interface)
      binding member valid realizes

theorem classifyInterfaceBindingIdentity_sound (instantiation : BindingInstantiation)
    (interface : BindingInterface) (identity : Nat)
    (result : ValidBindingRoleResolution instantiation identity)
    (accepted : classifyInterfaceBindingIdentity instantiation interface identity =
      some result) :
    result.binding ∈ AbstractBinding.builtin identity :: interfaceBindingCandidates interface ∧
      instantiation.Valid result.binding ∧ instantiation.realize result.binding = identity := by
  exact findValidBindingRoleRealizing_sound instantiation identity
    (AbstractBinding.builtin identity :: interfaceBindingCandidates interface)
    result (by simpa [classifyInterfaceBindingIdentity] using accepted)

/-- Resolve a typed variable occurrence through the actual ordered C name
environment, accepting it only when the selected concrete identity has an
explicit valid abstract-role witness in this instantiation. -/
def resolveTypedOccurrenceFromEntriesWithWitness
    (instantiation : BindingInstantiation) (occurrence : TypedVariableOccurrence)
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (scopeTypesMatch : NLisp.ScopedSyntax.types
      (NLisp.CNameResolution.scope interpret entries) = occurrence.context)
    (originOf : NLisp.CNameResolution.Entry → Option Nat)
    (classify : (identity : Nat) →
      Option (ValidBindingRoleResolution instantiation identity)) :
    Option (WitnessedTypedOccurrenceResolution instantiation occurrence entries originOf) :=
  match selected : entries.get? occurrence.value.index with
  | none => none
  | some entry =>
      match classify entry.identity with
      | none => none
      | some role => some {
          entry := entry
          annotation := ⟨role.binding, entry.name, originOf entry,
            NLisp.CNameResolution.scope interpret entries, scopeTypesMatch⟩
          entrySelected := selected
          annotationName := rfl
          annotationOrigin := rfl
          roleValid := role.valid
          roleRealizes := role.realizes
        }

/-- Read origin metadata from the interface row for an external or rigid
binding. Builtins and generated binders have no macro origin in this schema. -/
def interfaceOriginOfBinding (interface : BindingInterface) : AbstractBinding → Option Nat
  | .builtin _ | .generated _ => none
  | .external slot =>
      ((interface.externalBindings.find? (fun binding => binding.slot == slot)).map
        (fun binding => binding.origin)).join
  | .rigid identity =>
      ((interface.rigidBindings.find? (fun binding => binding.identity == identity)).map
        (fun binding => binding.origin)).join

/-- Derive the selected entry's origin by classifying its concrete identity
against the interface, then reading origin from that abstract role. -/
def interfaceOriginOfEntry (instantiation : BindingInstantiation)
    (interface : BindingInterface) (entry : NLisp.CNameResolution.Entry) : Option Nat :=
  ((classifyInterfaceBindingIdentity instantiation interface entry.identity).map
    (fun role => interfaceOriginOfBinding interface role.binding)).join

/-- Interface-driven variant: role classification is computed by searching
the interface's finite external/rigid/generated roles plus the builtin role,
and origin is read from the corresponding interface row. -/
def resolveTypedOccurrenceFromInterface
    (instantiation : BindingInstantiation) (interface : BindingInterface)
    (occurrence : TypedVariableOccurrence)
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (scopeTypesMatch : NLisp.ScopedSyntax.types
      (NLisp.CNameResolution.scope interpret entries) = occurrence.context)
    : Option (WitnessedTypedOccurrenceResolution instantiation occurrence entries
      (interfaceOriginOfEntry instantiation interface)) :=
  resolveTypedOccurrenceFromEntriesWithWitness instantiation occurrence interpret entries
    scopeTypesMatch (interfaceOriginOfEntry instantiation interface)
    (classifyInterfaceBindingIdentity instantiation interface)

def checkTypedScopedBindingUse (interface : BindingInterface)
    (instantiation : BindingInstantiation) (occurrence : TypedScopedBindingUse) : Bool :=
  checkTypedBindingUseAtScopedVar interface instantiation occurrence.use
    occurrence.scope occurrence.value

/-- Turn a typed-AST variable occurrence into the part of its interface-use
record determined by syntax itself: type and child path come from the AST.
Binding role, printed spelling, and origin remain supplied by name-resolution
metadata, which the typed calculus does not store. -/
def TypedVariableOccurrence.toTypedBindingUse (occurrence : TypedVariableOccurrence)
    (binding : AbstractBinding) (name : String) (origin : Option Nat) : TypedBindingUse :=
  ⟨binding, name, occurrence.type, origin, occurrence.path⟩

/-- Pair an extracted typed-AST occurrence with the scoped environment at its
path. The context equality is explicit, so the occurrence's de Bruijn index is
transported without changing its type. -/
def TypedVariableOccurrence.toTypedScopedBindingUse
    (occurrence : TypedVariableOccurrence) (binding : AbstractBinding)
    (name : String) (origin : Option Nat) (scope : NLisp.ScopedSyntax.Scope)
    (scopeTypesMatch : NLisp.ScopedSyntax.types scope = occurrence.context) :
    TypedScopedBindingUse :=
  ⟨occurrence.toTypedBindingUse binding name origin, scope,
    scopeTypesMatch.symm ▸ occurrence.value⟩

/-- A checked typed occurrence in either operand of a typed binary
application determines the exact abstract binding role at its corresponding
leaf in the abstracted source tree. The leaf-path premise is the restricted
reader/copy shape evidence; token identity and agreement between the two
realization functions are explicit. -/
theorem checkedBinaryOperandOccurrence_hasAbstractRole
    (code : BindingCode) (interface : BindingInterface)
    (instantiation : BindingInstantiation)
    (source leftTree rightTree : NLisp.CMacroCopy.Tree)
    (leftSelected : NLisp.CExpansion.treeAtPath source [1] = some leftTree)
    (rightSelected : NLisp.CExpansion.treeAtPath source [2] = some rightTree)
    (functionExpr : NLisp.TypedExpansion.Expr context
      (.fn inputType (.fn inputType resultType)))
    (functionOccurrencesEmpty :
      collectTypedVariableOccurrences [0, 0] functionExpr = [])
    (leftExpr rightExpr : NLisp.TypedExpansion.Expr context inputType)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.app functionExpr leftExpr) rightExpr))
    (annotation : TypedOccurrenceResolution occurrence)
    (leftLeaf : ∀ suffix, occurrence.path = [0, 1] ++ suffix →
      ∃ atom, NLisp.CExpansion.treeAtPath leftTree suffix = some (.atom atom) ∧
        NLisp.ScopedSyntax.bindingId annotation.scope
          (annotation.scopeTypesMatch.symm ▸ occurrence.value) = atom.token)
    (rightLeaf : ∀ suffix, occurrence.path = [1] ++ suffix →
      ∃ atom, NLisp.CExpansion.treeAtPath rightTree suffix = some (.atom atom) ∧
        NLisp.ScopedSyntax.bindingId annotation.scope
          (annotation.scopeTypesMatch.symm ▸ occurrence.value) = atom.token)
    (typedUseAccepted : checkTypedBindingUseAtScopedVar interface instantiation
      (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin)
      annotation.scope (annotation.scopeTypesMatch.symm ▸ occurrence.value) = true)
    (realizationAgree : code.realize
      (occurrence.toTypedBindingUse annotation.binding annotation.name
        annotation.origin).binding = instantiation.realize
      (occurrence.toTypedBindingUse annotation.binding annotation.name
        annotation.origin).binding) :
    (∃ suffix atom,
      occurrence.path = [0, 1] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([1] ++ suffix) =
        some (.atom (abstractAtom code atom)) ∧
      interface.AdmitsTypedBindingUse
        (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin) ∧
      (abstractAtom code atom).binding = annotation.binding) ∨
    (∃ suffix atom,
      occurrence.path = [1] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([2] ++ suffix) =
        some (.atom (abstractAtom code atom)) ∧
      interface.AdmitsTypedBindingUse
        (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin) ∧
      (abstractAtom code atom).binding = annotation.binding) := by
  let typedUse := occurrence.toTypedScopedBindingUse annotation.binding
    annotation.name annotation.origin annotation.scope annotation.scopeTypesMatch
  rcases collectTypedBinaryApplication_occurrence_paths_align_abstract code
      source leftTree rightTree leftSelected rightSelected functionExpr
      functionOccurrencesEmpty leftExpr rightExpr occurrence member with
    ⟨suffix, pathEq, abstractPath⟩ | ⟨suffix, pathEq, abstractPath⟩
  · obtain ⟨atom, leaf, tokenMatches⟩ := leftLeaf suffix pathEq
    have abstractLeaf : abstractTreeAtPath (abstractTree code source)
        ([1] ++ suffix) = some (.atom (abstractAtom code atom)) := by
      rw [abstractPath, leaf]
      simp [abstractTree]
    have checked := checkedTypedUse_matchesAbstractAtom code interface instantiation
      typedUse.use typedUse.scope typedUse.value atom typedUseAccepted realizationAgree
        tokenMatches
    exact Or.inl ⟨suffix, atom, pathEq, abstractLeaf, checked.1,
      by simpa [typedUse, TypedVariableOccurrence.toTypedScopedBindingUse] using checked.2.1⟩
  · obtain ⟨atom, leaf, tokenMatches⟩ := rightLeaf suffix pathEq
    have abstractLeaf : abstractTreeAtPath (abstractTree code source)
        ([2] ++ suffix) = some (.atom (abstractAtom code atom)) := by
      rw [abstractPath, leaf]
      simp [abstractTree]
    have checked := checkedTypedUse_matchesAbstractAtom code interface instantiation
      typedUse.use typedUse.scope typedUse.value atom typedUseAccepted realizationAgree
        tokenMatches
    exact Or.inr ⟨suffix, atom, pathEq, abstractLeaf, checked.1,
      by simpa [typedUse, TypedVariableOccurrence.toTypedScopedBindingUse] using checked.2.1⟩

/-- A checked typed occurrence in a unary application's argument identifies
the corresponding abstract binding role at the C source leaf. The source-leaf
and realization premises remain explicit because typed syntax erases tokens. -/
theorem checkedUnaryOperandOccurrence_hasAbstractRole
    (code : BindingCode) (interface : BindingInterface)
    (instantiation : BindingInstantiation)
    (source argumentTree : NLisp.CMacroCopy.Tree)
    (argumentSelected : NLisp.CExpansion.treeAtPath source [1] = some argumentTree)
    (functionExpr : NLisp.TypedExpansion.Expr context (.fn inputType resultType))
    (functionOccurrencesEmpty : collectTypedVariableOccurrences [0] functionExpr = [])
    (argumentExpr : NLisp.TypedExpansion.Expr context inputType)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app functionExpr argumentExpr))
    (annotation : TypedOccurrenceResolution occurrence)
    (argumentLeaf : ∀ suffix, occurrence.path = [1] ++ suffix →
      ∃ atom, NLisp.CExpansion.treeAtPath argumentTree suffix = some (.atom atom) ∧
        NLisp.ScopedSyntax.bindingId annotation.scope
          (annotation.scopeTypesMatch.symm ▸ occurrence.value) = atom.token)
    (typedUseAccepted : checkTypedBindingUseAtScopedVar interface instantiation
      (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin)
      annotation.scope (annotation.scopeTypesMatch.symm ▸ occurrence.value) = true)
    (realizationAgree : code.realize
      (occurrence.toTypedBindingUse annotation.binding annotation.name
        annotation.origin).binding = instantiation.realize
      (occurrence.toTypedBindingUse annotation.binding annotation.name
        annotation.origin).binding) :
    ∃ suffix atom,
      occurrence.path = [1] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([1] ++ suffix) =
        some (.atom (abstractAtom code atom)) ∧
      interface.AdmitsTypedBindingUse
        (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin) ∧
      (abstractAtom code atom).binding = annotation.binding := by
  let typedUse := occurrence.toTypedScopedBindingUse annotation.binding
    annotation.name annotation.origin annotation.scope annotation.scopeTypesMatch
  obtain ⟨suffix, pathEq, abstractPath⟩ :=
    collectTypedUnaryApplication_occurrence_paths_align_abstract code source argumentTree
      argumentSelected functionExpr functionOccurrencesEmpty argumentExpr occurrence member
  obtain ⟨atom, leaf, tokenMatches⟩ := argumentLeaf suffix pathEq
  have abstractLeaf : abstractTreeAtPath (abstractTree code source)
      ([1] ++ suffix) = some (.atom (abstractAtom code atom)) := by
    rw [abstractPath, leaf]
    simp [abstractTree]
  have checked := checkedTypedUse_matchesAbstractAtom code interface instantiation
    typedUse.use typedUse.scope typedUse.value atom typedUseAccepted realizationAgree
      tokenMatches
  exact ⟨suffix, atom, pathEq, abstractLeaf, checked.1,
    by simpa [typedUse, TypedVariableOccurrence.toTypedScopedBindingUse] using checked.2.1⟩

/-- A checked typed occurrence in any branch of an option match identifies the
corresponding abstract binding role at the concrete C source leaf. The source
leaf and realization premises make explicit the token information erased by
the typed reader. -/
theorem checkedMatchOptionOccurrence_hasAbstractRole
    (code : BindingCode) (interface : BindingInterface)
    (instantiation : BindingInstantiation)
    (source scrutineeTree noneTree someTree : NLisp.CMacroCopy.Tree)
    (scrutineeSelected : NLisp.CExpansion.treeAtPath source [1] = some scrutineeTree)
    (noneSelected : NLisp.CExpansion.treeAtPath source [2, 1] = some noneTree)
    (someSelected : NLisp.CExpansion.treeAtPath source [3, 1] = some someTree)
    (scrutineeExpr : NLisp.TypedExpansion.Expr context (.option elementType))
    (noneExpr : NLisp.TypedExpansion.Expr context resultType)
    (someExpr : NLisp.TypedExpansion.Expr (elementType :: context) resultType)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.matchOption scrutineeExpr noneExpr someExpr))
    (annotation : TypedOccurrenceResolution occurrence)
    (sourceLeaf : (∀ suffix, occurrence.path = [0] ++ suffix →
        ∃ atom, NLisp.CExpansion.treeAtPath scrutineeTree suffix = some (.atom atom) ∧
          NLisp.ScopedSyntax.bindingId annotation.scope
            (annotation.scopeTypesMatch.symm ▸ occurrence.value) = atom.token) ∧
      (∀ suffix, occurrence.path = [1] ++ suffix →
        ∃ atom, NLisp.CExpansion.treeAtPath noneTree suffix = some (.atom atom) ∧
          NLisp.ScopedSyntax.bindingId annotation.scope
            (annotation.scopeTypesMatch.symm ▸ occurrence.value) = atom.token) ∧
      (∀ suffix, occurrence.path = [2] ++ suffix →
        ∃ atom, NLisp.CExpansion.treeAtPath someTree suffix = some (.atom atom) ∧
          NLisp.ScopedSyntax.bindingId annotation.scope
            (annotation.scopeTypesMatch.symm ▸ occurrence.value) = atom.token))
    (typedUseAccepted : checkTypedBindingUseAtScopedVar interface instantiation
      (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin)
      annotation.scope (annotation.scopeTypesMatch.symm ▸ occurrence.value) = true)
    (realizationAgree : code.realize
      (occurrence.toTypedBindingUse annotation.binding annotation.name
        annotation.origin).binding = instantiation.realize
      (occurrence.toTypedBindingUse annotation.binding annotation.name
        annotation.origin).binding) :
    (∃ suffix atom,
      occurrence.path = [0] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([1] ++ suffix) =
        some (.atom (abstractAtom code atom)) ∧
      interface.AdmitsTypedBindingUse
        (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin) ∧
      (abstractAtom code atom).binding = annotation.binding) ∨
    (∃ suffix atom,
      occurrence.path = [1] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([2, 1] ++ suffix) =
        some (.atom (abstractAtom code atom)) ∧
      interface.AdmitsTypedBindingUse
        (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin) ∧
      (abstractAtom code atom).binding = annotation.binding) ∨
    (∃ suffix atom,
      occurrence.path = [2] ++ suffix ∧
      abstractTreeAtPath (abstractTree code source) ([3, 1] ++ suffix) =
        some (.atom (abstractAtom code atom)) ∧
      interface.AdmitsTypedBindingUse
        (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin) ∧
      (abstractAtom code atom).binding = annotation.binding) := by
  obtain ⟨scrutineeLeaf, noneLeaf, someLeaf⟩ := sourceLeaf
  rcases collectTypedMatchOption_occurrence_paths_align_abstract code source
      scrutineeTree noneTree someTree scrutineeSelected noneSelected someSelected
      scrutineeExpr noneExpr someExpr occurrence member with
    ⟨suffix, pathEq, abstractPath⟩ | ⟨suffix, pathEq, abstractPath⟩ |
    ⟨suffix, pathEq, abstractPath⟩
  · obtain ⟨atom, leaf, tokenMatches⟩ := scrutineeLeaf suffix pathEq
    have abstractLeaf : abstractTreeAtPath (abstractTree code source)
        ([1] ++ suffix) = some (.atom (abstractAtom code atom)) := by
      rw [abstractPath, leaf]
      simp [abstractTree]
    have checked := checkedTypedUse_matchesAbstractAtom code interface instantiation
      (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin)
      annotation.scope (annotation.scopeTypesMatch.symm ▸ occurrence.value) atom
      typedUseAccepted realizationAgree tokenMatches
    exact Or.inl ⟨suffix, atom, pathEq, abstractLeaf, checked.1, checked.2.1⟩
  · obtain ⟨atom, leaf, tokenMatches⟩ := noneLeaf suffix pathEq
    have abstractLeaf : abstractTreeAtPath (abstractTree code source)
        ([2, 1] ++ suffix) = some (.atom (abstractAtom code atom)) := by
      rw [abstractPath, leaf]
      simp [abstractTree]
    have checked := checkedTypedUse_matchesAbstractAtom code interface instantiation
      (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin)
      annotation.scope (annotation.scopeTypesMatch.symm ▸ occurrence.value) atom
      typedUseAccepted realizationAgree tokenMatches
    exact Or.inr (Or.inl ⟨suffix, atom, pathEq, abstractLeaf, checked.1, checked.2.1⟩)
  · obtain ⟨atom, leaf, tokenMatches⟩ := someLeaf suffix pathEq
    have abstractLeaf : abstractTreeAtPath (abstractTree code source)
        ([3, 1] ++ suffix) = some (.atom (abstractAtom code atom)) := by
      rw [abstractPath, leaf]
      simp [abstractTree]
    have checked := checkedTypedUse_matchesAbstractAtom code interface instantiation
      (occurrence.toTypedBindingUse annotation.binding annotation.name annotation.origin)
      annotation.scope (annotation.scopeTypesMatch.symm ▸ occurrence.value) atom
      typedUseAccepted realizationAgree tokenMatches
    exact Or.inr (Or.inr ⟨suffix, atom, pathEq, abstractLeaf, checked.1, checked.2.1⟩)

/-- Resolve a complete typed occurrence traversal. Failure is explicit when
any variable occurrence has no matching name/scope annotation; success returns
an occurrence-aligned list, so no variable can be silently omitted. -/
def resolveTypedVariableOccurrences
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence)) :
    List TypedVariableOccurrence →
      Option (List (TypedVariableOccurrence × TypedScopedBindingUse))
  | [] => some []
  | occurrence :: tail =>
      match resolve occurrence, resolveTypedVariableOccurrences resolve tail with
      | some annotation, some resolvedTail =>
          some ((occurrence, occurrence.toTypedScopedBindingUse
            annotation.binding annotation.name annotation.origin annotation.scope
            annotation.scopeTypesMatch) :: resolvedTail)
      | _, _ => none

theorem resolveTypedVariableOccurrences_first_projection
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence))
    (occurrences : List TypedVariableOccurrence)
    (resolved : List (TypedVariableOccurrence × TypedScopedBindingUse))
    (success : resolveTypedVariableOccurrences resolve occurrences = some resolved) :
    resolved.map Prod.fst = occurrences := by
  induction occurrences generalizing resolved with
  | nil =>
      change some [] = some resolved at success
      have rowsEq := Option.some.inj success
      cases rowsEq
      rfl
  | cons occurrence tail ih =>
      change (match resolve occurrence,
          resolveTypedVariableOccurrences resolve tail with
        | some annotation, some resolvedTail =>
            some ((occurrence, occurrence.toTypedScopedBindingUse
              annotation.binding annotation.name annotation.origin annotation.scope
              annotation.scopeTypesMatch) :: resolvedTail)
        | _, _ => none) = some resolved at success
      cases resolvedHead : resolve occurrence with
      | none =>
          rw [resolvedHead] at success
          cases success
      | some annotation =>
          cases resolvedTail : resolveTypedVariableOccurrences resolve tail with
          | none =>
              rw [resolvedHead, resolvedTail] at success
              cases success
          | some tailAnnotations =>
              rw [resolvedHead, resolvedTail] at success
              have rowsEq := Option.some.inj success
              cases rowsEq
              simp only [List.map_cons, Prod.fst]
              rw [ih tailAnnotations resolvedTail]

/-- Apply the totality-checked resolver directly to the output of an actual
certified typed C step. -/
def resolveCTypedStepOutputOccurrences
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence)) :=
  resolveTypedVariableOccurrences resolve (collectCTypedStepOutputOccurrences step)

/-- Collect input substitution occurrences and output occurrences in one
resolver traversal. The input side comes from the intrinsically typed
substitution images; the output side comes from the typed result attached to
the certified C step. This covers roles that occur only in a macro input,
which output-only extraction cannot see. -/
def collectCTypedStepInputOutputOccurrences
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result) : List TypedVariableOccurrence :=
  collectCTypedStepInputOccurrences step ++ collectCTypedStepOutputOccurrences step

theorem collectCTypedStepInputOccurrences_mem_inputOutput
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result) (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectCTypedStepInputOccurrences step) :
    occurrence ∈ collectCTypedStepInputOutputOccurrences step := by
  exact (mem_append_iff_path _ _ _).2 (Or.inl member)

theorem collectCTypedStepOutputOccurrences_mem_inputOutput
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result) (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectCTypedStepOutputOccurrences step) :
    occurrence ∈ collectCTypedStepInputOutputOccurrences step := by
  exact (mem_append_iff_path _ _ _).2 (Or.inr member)

/-- Resolve every variable in both typed input substitution images and the
typed output of an actual certified C step. -/
def resolveCTypedStepInputOutputOccurrences
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence)) :=
  resolveTypedVariableOccurrences resolve
    (collectCTypedStepInputOutputOccurrences step)

theorem resolveCTypedStepInputOutputOccurrences_covers_input
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence))
    (resolved : List (TypedVariableOccurrence × TypedScopedBindingUse))
    (resolvedOk : resolveCTypedStepInputOutputOccurrences step resolve =
      some resolved) :
    ∀ occurrence, occurrence ∈ collectCTypedStepInputOccurrences step →
      occurrence ∈ resolved.map Prod.fst := by
  intro occurrence member
  have allRows := resolveTypedVariableOccurrences_first_projection resolve
    (collectCTypedStepInputOutputOccurrences step) resolved resolvedOk
  rw [allRows]
  exact collectCTypedStepInputOccurrences_mem_inputOutput step occurrence member

theorem resolveCTypedStepInputOutputOccurrences_covers_output
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence))
    (resolved : List (TypedVariableOccurrence × TypedScopedBindingUse))
    (resolvedOk : resolveCTypedStepInputOutputOccurrences step resolve =
      some resolved) :
    ∀ occurrence, occurrence ∈ collectCTypedStepOutputOccurrences step →
      occurrence ∈ resolved.map Prod.fst := by
  intro occurrence member
  have allRows := resolveTypedVariableOccurrences_first_projection resolve
    (collectCTypedStepInputOutputOccurrences step) resolved resolvedOk
  rw [allRows]
  exact collectCTypedStepOutputOccurrences_mem_inputOutput step occurrence member

/-- Check every supplied typed scoped binding occurrence in a tree or trace
footprint. The footprint extraction itself remains a separate obligation. -/
def checkTypedScopedBindingUses (interface : BindingInterface)
    (instantiation : BindingInstantiation) : List TypedScopedBindingUse → Bool
  | [] => true
  | occurrence :: tail =>
      checkTypedScopedBindingUse interface instantiation occurrence &&
        checkTypedScopedBindingUses interface instantiation tail

theorem checkTypedScopedBindingUses_sound (interface : BindingInterface)
    (instantiation : BindingInstantiation) (occurrences : List TypedScopedBindingUse) :
    ∀ occurrence, occurrence ∈ occurrences →
      checkTypedScopedBindingUses interface instantiation occurrences = true →
      interface.AdmitsTypedBindingUse occurrence.use ∧
        (∃ binding, instantiation.Valid binding ∧
          instantiation.realize binding =
            NLisp.ScopedSyntax.bindingId occurrence.scope occurrence.value ∧
          binding = occurrence.use.binding) ∧
        (resolveScopedVariable occurrence.scope occurrence.value).type =
          occurrence.use.type := by
  induction occurrences with
  | nil =>
      intro occurrence member
      simp at member
  | cons head tail ih =>
      intro occurrence member accepted
      simp only [checkTypedScopedBindingUses, Bool.and_eq_true] at accepted
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      ·
        exact checkTypedBindingUseAtScopedVar_sound interface instantiation
          occurrence.use occurrence.scope occurrence.value accepted.1
      · exact ih occurrence member accepted.2

theorem checkTypedScopedBindingUses_complete (interface : BindingInterface)
    (instantiation : BindingInstantiation) (occurrences : List TypedScopedBindingUse)
    (eachAccepted : ∀ occurrence, occurrence ∈ occurrences →
      checkTypedScopedBindingUse interface instantiation occurrence = true) :
    checkTypedScopedBindingUses interface instantiation occurrences = true := by
  induction occurrences with
  | nil => rfl
  | cons head tail ih =>
      simp only [checkTypedScopedBindingUses, Bool.and_eq_true]
      constructor
      · exact eachAccepted head (by simp)
      · apply ih
        intro occurrence member
        exact eachAccepted occurrence (by simp [member])

/-- A successful resolver covers every typed variable occurrence in a
certified C-step output with an occurrence-aligned scoped binding use. If the
resolved uses pass the interface checker, each returned use is admitted and
its scoped variable has the declared type and a valid realized binding role.
This theorem concerns the typed output AST; relating its paths to an abstract
derivation-template footprint remains a separate correspondence obligation. -/
theorem resolveCTypedStepOutputOccurrences_covers_checked
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence))
    (resolved : List (TypedVariableOccurrence × TypedScopedBindingUse))
    (resolvedOk : resolveCTypedStepOutputOccurrences step resolve = some resolved)
    (interface : BindingInterface) (instantiation : BindingInstantiation)
    (checked : checkTypedScopedBindingUses interface instantiation
      (resolved.map Prod.snd) = true)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectCTypedStepOutputOccurrences step) :
    ∃ use, (occurrence, use) ∈ resolved ∧
      interface.AdmitsTypedBindingUse use.use ∧
      (∃ role, instantiation.Valid role ∧
        instantiation.realize role =
          NLisp.ScopedSyntax.bindingId use.scope use.value ∧
        role = use.use.binding) ∧
      (resolveScopedVariable use.scope use.value).type = use.use.type := by
  have projected := resolveTypedVariableOccurrences_first_projection resolve
    (collectCTypedStepOutputOccurrences step) resolved resolvedOk
  have projectedMember : occurrence ∈ resolved.map Prod.fst := by
    rw [projected]
    exact member
  obtain ⟨pair, pairMember, pairFst⟩ := List.mem_map.mp projectedMember
  cases pair with
  | mk found use =>
      have foundEq : found = occurrence := pairFst
      subst found
      have useMember : use ∈ resolved.map Prod.snd :=
        List.mem_map_of_mem (fun row : TypedVariableOccurrence × TypedScopedBindingUse => row.snd)
          pairMember
      obtain ⟨admitted, realization, typeCorrect⟩ :=
        checkTypedScopedBindingUses_sound interface instantiation (resolved.map Prod.snd)
          use useMember checked
      exact ⟨use, pairMember, admitted, realization, typeCorrect⟩

/-- One abstractly identical typed binding use observed in two concrete
instantiations. The de Bruijn scopes are kept separate because external and
generated token identities may change between realizations. -/
structure CrossInstanceTypedScopedBindingUse where
  use : TypedBindingUse
  sourceScope : NLisp.ScopedSyntax.Scope
  sourceValue : NLisp.ScopedSyntax.Var
    (NLisp.ScopedSyntax.types sourceScope) use.type
  targetScope : NLisp.ScopedSyntax.Scope
  targetValue : NLisp.ScopedSyntax.Var
    (NLisp.ScopedSyntax.types targetScope) use.type

/-- Build the paired reuse record from one typed-AST occurrence and the
resolver annotations obtained in each environment. The explicit metadata
agreement premise ensures both annotations denote the same abstract use;
their de Bruijn variables are transported into their respective scopes. -/
def TypedVariableOccurrence.toCrossInstanceTypedScopedBindingUse
    (occurrence : TypedVariableOccurrence)
    (source target : TypedOccurrenceResolution occurrence)
    (_metadataAgree : source.binding = target.binding ∧
      source.name = target.name ∧ source.origin = target.origin) :
    CrossInstanceTypedScopedBindingUse where
  use := occurrence.toTypedBindingUse source.binding source.name source.origin
  sourceScope := source.scope
  sourceValue := source.scopeTypesMatch.symm ▸ occurrence.value
  targetScope := target.scope
  targetValue := target.scopeTypesMatch.symm ▸ occurrence.value

/-- Pair complete source/target resolver traversals. A row is emitted only
when both resolvers succeed for the same AST occurrence and agree on its
abstract binding, printed name, and macro origin; any missing or mismatched
annotation makes the whole extraction fail. -/
def resolveCrossInstanceTypedVariableOccurrences
    (resolveSource resolveTarget :
      (occurrence : TypedVariableOccurrence) →
        Option (TypedOccurrenceResolution occurrence)) :
    List TypedVariableOccurrence → Option (List CrossInstanceTypedScopedBindingUse)
  | [] => some []
  | occurrence :: tail =>
      match resolveSource occurrence, resolveTarget occurrence,
          resolveCrossInstanceTypedVariableOccurrences resolveSource resolveTarget tail with
      | some source, some target, some resolvedTail =>
          if sameBinding : source.binding = target.binding then
            if sameName : source.name = target.name then
              if sameOrigin : source.origin = target.origin then
                some (occurrence.toCrossInstanceTypedScopedBindingUse source target
                  ⟨sameBinding, sameName, sameOrigin⟩ :: resolvedTail)
              else none
            else none
          else none
      | _, _, _ => none

theorem resolveCrossInstanceTypedVariableOccurrences_length
    (resolveSource resolveTarget :
      (occurrence : TypedVariableOccurrence) →
        Option (TypedOccurrenceResolution occurrence))
    (occurrences : List TypedVariableOccurrence)
    (resolved : List CrossInstanceTypedScopedBindingUse)
    (success : resolveCrossInstanceTypedVariableOccurrences resolveSource resolveTarget
      occurrences = some resolved) :
    resolved.length = occurrences.length := by
  induction occurrences generalizing resolved with
  | nil =>
      simp [resolveCrossInstanceTypedVariableOccurrences] at success
      cases success
      rfl
  | cons occurrence tail ih =>
      simp only [resolveCrossInstanceTypedVariableOccurrences] at success
      cases sourceResult : resolveSource occurrence with
      | none => simp [sourceResult] at success
      | some sourceAnnotation =>
        cases targetResult : resolveTarget occurrence with
        | none => simp [sourceResult, targetResult] at success
        | some targetAnnotation =>
          cases tailResult : resolveCrossInstanceTypedVariableOccurrences
              resolveSource resolveTarget tail with
          | none => simp [sourceResult, targetResult, tailResult] at success
          | some resolvedTail =>
            simp only [sourceResult, targetResult, tailResult] at success
            split at success
            · split at success
              · split at success
                · have rowsEq := Option.some.inj success
                  cases rowsEq
                  simp only [List.length_cons]
                  rw [ih resolvedTail tailResult]
                · simp at success
              · simp at success
            · simp at success

def CrossInstanceTypedScopedBindingUse.sourceUse
    (occurrence : CrossInstanceTypedScopedBindingUse) : TypedScopedBindingUse :=
  ⟨occurrence.use, occurrence.sourceScope, occurrence.sourceValue⟩

def CrossInstanceTypedScopedBindingUse.targetUse
    (occurrence : CrossInstanceTypedScopedBindingUse) : TypedScopedBindingUse :=
  ⟨occurrence.use, occurrence.targetScope, occurrence.targetValue⟩

def CrossInstanceTypedScopedBindingUse.reverse
    (occurrence : CrossInstanceTypedScopedBindingUse) : CrossInstanceTypedScopedBindingUse where
  use := occurrence.use
  sourceScope := occurrence.targetScope
  sourceValue := occurrence.targetValue
  targetScope := occurrence.sourceScope
  targetValue := occurrence.sourceValue

def crossInstanceSourceUses : List CrossInstanceTypedScopedBindingUse →
    List TypedScopedBindingUse
  | [] => []
  | occurrence :: rest => occurrence.sourceUse :: crossInstanceSourceUses rest

def crossInstanceTargetUses : List CrossInstanceTypedScopedBindingUse →
    List TypedScopedBindingUse
  | [] => []
  | occurrence :: rest => occurrence.targetUse :: crossInstanceTargetUses rest

theorem crossInstanceSourceUses_reverse
    (occurrences : List CrossInstanceTypedScopedBindingUse) :
    crossInstanceSourceUses (occurrences.map CrossInstanceTypedScopedBindingUse.reverse) =
      crossInstanceTargetUses occurrences := by
  induction occurrences with
  | nil => rfl
  | cons head tail ih => simp [crossInstanceSourceUses, crossInstanceTargetUses,
      CrossInstanceTypedScopedBindingUse.sourceUse,
      CrossInstanceTypedScopedBindingUse.targetUse,
      CrossInstanceTypedScopedBindingUse.reverse, ih]

theorem crossInstanceTargetUses_reverse
    (occurrences : List CrossInstanceTypedScopedBindingUse) :
    crossInstanceTargetUses (occurrences.map CrossInstanceTypedScopedBindingUse.reverse) =
      crossInstanceSourceUses occurrences := by
  induction occurrences with
  | nil => rfl
  | cons head tail ih => simp [crossInstanceSourceUses, crossInstanceTargetUses,
      CrossInstanceTypedScopedBindingUse.sourceUse,
      CrossInstanceTypedScopedBindingUse.targetUse,
      CrossInstanceTypedScopedBindingUse.reverse, ih]

/-- Sufficient condition for reusing a checked occurrence footprint across
two binding realizations: every abstract role valid at the source remains
valid at the target, and each target scoped variable resolves to the target
realization of that same role. The interface record (name, type, origin, and
visibility path) is shared unchanged. -/
theorem checkTypedScopedBindingUses_crossInstantiation_sound
    (interface : BindingInterface) (source target : BindingInstantiation)
    (occurrences : List CrossInstanceTypedScopedBindingUse)
    (sourceAccepted : checkTypedScopedBindingUses interface source
      (crossInstanceSourceUses occurrences) = true)
    (rolesPreserved : ∀ occurrence, occurrence ∈ occurrences →
      source.Valid occurrence.use.binding → target.Valid occurrence.use.binding)
    (targetIdentitiesMatch : ∀ occurrence, occurrence ∈ occurrences →
      target.realize occurrence.use.binding =
        NLisp.ScopedSyntax.bindingId occurrence.targetScope occurrence.targetValue) :
    checkTypedScopedBindingUses interface target (crossInstanceTargetUses occurrences) = true := by
  induction occurrences with
  | nil => rfl
  | cons head tail ih =>
      simp only [crossInstanceSourceUses, crossInstanceTargetUses,
        checkTypedScopedBindingUses, Bool.and_eq_true] at sourceAccepted ⊢
      have sourceFacts := checkTypedBindingUseAtScopedVar_sound interface source
        head.use head.sourceScope head.sourceValue sourceAccepted.1
      rcases sourceFacts.2.1 with
        ⟨sourceBinding, sourceRoleValid, _sourceIdentity, bindingMatches⟩
      have targetRole : target.Valid head.use.binding :=
        rolesPreserved head (by simp)
          (by simpa [← bindingMatches] using sourceRoleValid)
      have targetCheck := checkTypedBindingUseAtIdentity_complete interface target
        head.use (NLisp.ScopedSyntax.bindingId head.targetScope head.targetValue)
        sourceFacts.1
        ⟨head.use.binding, targetRole,
          targetIdentitiesMatch head (by simp), rfl⟩
      refine ⟨targetCheck, ?_⟩
      apply ih sourceAccepted.2
      · intro occurrence member sourceValid
        exact rolesPreserved occurrence (by simp [member]) sourceValid
      · intro occurrence member
        exact targetIdentitiesMatch occurrence (by simp [member])

/-- Under role-validity equivalence and exact realization of both scoped
identities, the same typed interface footprint is accepted in one environment
iff it is accepted in the other. This is the necessary-and-sufficient checker
boundary for the occurrence list; it does not itself establish extraction or
transport of an expansion derivation. -/
theorem checkTypedScopedBindingUses_crossInstantiation_iff
    (interface : BindingInterface) (source target : BindingInstantiation)
    (occurrences : List CrossInstanceTypedScopedBindingUse)
    (rolesAgree : ∀ occurrence, occurrence ∈ occurrences →
      (source.Valid occurrence.use.binding ↔ target.Valid occurrence.use.binding))
    (sourceIdentitiesMatch : ∀ occurrence, occurrence ∈ occurrences →
      source.realize occurrence.use.binding =
        NLisp.ScopedSyntax.bindingId occurrence.sourceScope occurrence.sourceValue)
    (targetIdentitiesMatch : ∀ occurrence, occurrence ∈ occurrences →
      target.realize occurrence.use.binding =
        NLisp.ScopedSyntax.bindingId occurrence.targetScope occurrence.targetValue) :
    checkTypedScopedBindingUses interface source (crossInstanceSourceUses occurrences) =
      checkTypedScopedBindingUses interface target (crossInstanceTargetUses occurrences) := by
  have forward : checkTypedScopedBindingUses interface source
      (crossInstanceSourceUses occurrences) = true →
      checkTypedScopedBindingUses interface target
        (crossInstanceTargetUses occurrences) = true := by
    intro accepted
    exact checkTypedScopedBindingUses_crossInstantiation_sound interface source target
      occurrences accepted
      (by
        intro occurrence member sourceValid
        exact (rolesAgree occurrence member).mp sourceValid)
      (by
        intro occurrence member
        exact targetIdentitiesMatch occurrence member)
  have backward : checkTypedScopedBindingUses interface target
      (crossInstanceTargetUses occurrences) = true →
      checkTypedScopedBindingUses interface source
        (crossInstanceSourceUses occurrences) = true := by
    intro accepted
    have reversed := checkTypedScopedBindingUses_crossInstantiation_sound
      interface target source
      (occurrences.map CrossInstanceTypedScopedBindingUse.reverse)
      (by simpa [crossInstanceSourceUses_reverse] using accepted)
      (by
        intro occurrence member targetValid
        obtain ⟨original, originalMember, reversedEq⟩ := List.mem_map.mp member
        subst occurrence
        exact (rolesAgree original originalMember).mpr targetValid)
      (by
        intro occurrence member
        obtain ⟨original, originalMember, reversedEq⟩ := List.mem_map.mp member
        subst occurrence
        exact sourceIdentitiesMatch original originalMember)
    simpa [crossInstanceTargetUses_reverse] using reversed
  cases sourceCheck : checkTypedScopedBindingUses interface source
      (crossInstanceSourceUses occurrences) <;>
    cases targetCheck : checkTypedScopedBindingUses interface target
      (crossInstanceTargetUses occurrences)
  · rfl
  · have impossible := backward (by simp [targetCheck])
    simp [sourceCheck] at impossible
  · have impossible := forward (by simp [sourceCheck])
    simp [targetCheck] at impossible
  · rfl

def AbstractBinding.residueClass : AbstractBinding → Nat
  | .builtin _ => 0
  | .rigid _ => 1
  | .external _ => 1
  | .generated _ => 2

/-- A checked classifier result for one concrete token. Keeping this witness
explicit makes abstraction partial: tokens outside the supplied rigid and
external environments cannot be silently assigned a role. -/
abbrev BindingWitness (instantiation : BindingInstantiation) (identity : Nat) :=
  Σ' binding : AbstractBinding,
    instantiation.Valid binding ∧ instantiation.realize binding = identity

def abstractAtomUsing (instantiation : BindingInstantiation)
    (atom : NLisp.CMacroCopy.Atom)
    (reference : BindingWitness instantiation atom.token) : AbstractAtom :=
  ⟨atom.name, atom.origin, reference.1⟩

def realizeAtom (instantiation : BindingInstantiation) (atom : AbstractAtom) :
    NLisp.CMacroCopy.Atom :=
  ⟨atom.name, atom.origin, instantiation.realize atom.binding⟩

theorem realizeAtom_abstractAtomUsing (instantiation : BindingInstantiation)
    (atom : NLisp.CMacroCopy.Atom)
    (reference : BindingWitness instantiation atom.token) :
    realizeAtom instantiation (abstractAtomUsing instantiation atom reference) = atom := by
  cases atom with
  | mk name origin token =>
      cases reference with
      | mk binding facts =>
          rcases facts with ⟨_valid, realizes⟩
          simp [realizeAtom, abstractAtomUsing, realizes]

/-- Abstract atom conversion that canonicalizes the spelling of generated
bindings while retaining spelling for rigid, external, and builtin atoms. -/
def abstractAtomUsingGeneratedName (instantiation : BindingInstantiation)
    (atom : NLisp.CMacroCopy.Atom)
    (reference : BindingWitness instantiation atom.token) : AbstractAtom :=
  match reference.1 with
  | .generated offset => ⟨"#%generated", atom.origin, .generated offset⟩
  | binding => ⟨atom.name, atom.origin, binding⟩

/-- Realize a generated abstract binding using both its relative token offset
and its relative printed name. Other binding classes keep their stored names. -/
def realizeAtomUsingGeneratedName (instantiation : BindingInstantiation)
    (generatedName : Nat → String) (atom : AbstractAtom) : NLisp.CMacroCopy.Atom :=
  match atom.binding with
  | .generated offset =>
      ⟨generatedName offset, atom.origin, instantiation.realize (.generated offset)⟩
  | _ => realizeAtom instantiation atom

/-- For a generated abstract binding, its concrete spelling is indispensable
to realization: holding the token schedule and every other atom field fixed,
the realized atoms are equal exactly when the name schedules agree at that
binding's offset. -/
theorem realizeAtomUsingGeneratedName_eq_iff_at_generated
    (instantiation : BindingInstantiation) (leftName rightName : Nat → String)
    (atom : AbstractAtom) (offset : Nat)
    (generated : atom.binding = .generated offset) :
    realizeAtomUsingGeneratedName instantiation leftName atom =
      realizeAtomUsingGeneratedName instantiation rightName atom ↔
      leftName offset = rightName offset := by
  cases atom with
  | mk name origin binding =>
      cases generated
      simp [realizeAtomUsingGeneratedName]

theorem realizeAtomUsingGeneratedName_abstractAtomUsingGeneratedName
    (instantiation : BindingInstantiation) (generatedName : Nat → String)
    (atom : NLisp.CMacroCopy.Atom)
    (reference : BindingWitness instantiation atom.token)
    (generatedNameMatches : ∀ offset, reference.1 = .generated offset →
      atom.name = generatedName offset) :
    realizeAtomUsingGeneratedName instantiation generatedName
      (abstractAtomUsingGeneratedName instantiation atom reference) = atom := by
  cases atom with
  | mk name origin token =>
      cases reference with
      | mk binding facts =>
          rcases facts with ⟨valid, realizes⟩
          cases binding with
          | builtin identity => simp [abstractAtomUsingGeneratedName,
              realizeAtomUsingGeneratedName, realizeAtom, realizes]
          | rigid identity => simp [abstractAtomUsingGeneratedName,
              realizeAtomUsingGeneratedName, realizeAtom, realizes]
          | external slot => simp [abstractAtomUsingGeneratedName,
              realizeAtomUsingGeneratedName, realizeAtom, realizes]
          | generated offset =>
              have nameEq := generatedNameMatches offset rfl
              have tokenEq : instantiateGeneratedToken instantiation.freshBase offset = token := by
                simpa [BindingInstantiation.realize] using realizes
              simp [abstractAtomUsingGeneratedName, realizeAtomUsingGeneratedName,
                BindingInstantiation.realize, nameEq.symm, tokenEq]

/-- Partial tree abstraction driven by a per-token checked role classifier.
Failure is explicit when any token lacks a valid external/rigid/generated
role witness. -/
noncomputable def abstractTreesUsing (instantiation : BindingInstantiation)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity)) :
    List NLisp.CMacroCopy.Tree → Option (List AbstractTree) :=
  NLisp.CMacroCopy.Tree.rec_1
    (motive_1 := fun _ => Option AbstractTree)
    (motive_2 := fun _ => Option (List AbstractTree))
    (fun atom =>
      match classify atom.token with
      | none => none
      | some reference => some (.atom (abstractAtomUsing instantiation atom reference)))
    (fun _ children => AbstractTree.list <$> children)
    (some [])
    (fun _ _ head tail => do
      let headValue ← head
      let tailValues ← tail
      pure (headValue :: tailValues))

noncomputable def abstractTreeUsing (instantiation : BindingInstantiation)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity)) :
    NLisp.CMacroCopy.Tree → Option AbstractTree :=
  NLisp.CMacroCopy.Tree.rec
    (motive_1 := fun _ => Option AbstractTree)
    (motive_2 := fun _ => Option (List AbstractTree))
    (fun atom =>
      match classify atom.token with
      | none => none
      | some reference => some (.atom (abstractAtomUsing instantiation atom reference)))
    (fun _ children => AbstractTree.list <$> children)
    (some [])
    (fun _ _ head tail => do
      let headAbstracted ← head
      let tailAbstracted ← tail
      pure (headAbstracted :: tailAbstracted))

noncomputable def realizeAbstractTree (instantiation : BindingInstantiation) :
    AbstractTree → NLisp.CMacroCopy.Tree :=
  AbstractTree.rec
    (motive_1 := fun _ => NLisp.CMacroCopy.Tree)
    (motive_2 := fun _ => List NLisp.CMacroCopy.Tree)
    (fun atom => NLisp.CMacroCopy.Tree.atom (realizeAtom instantiation atom))
    (fun _ children => NLisp.CMacroCopy.Tree.list children)
    []
    (fun _ _ head tail => head :: tail)

noncomputable def realizeAbstractTrees (instantiation : BindingInstantiation)
    (trees : List AbstractTree) : List NLisp.CMacroCopy.Tree :=
  AbstractTree.rec_1
    (motive_1 := fun _ => NLisp.CMacroCopy.Tree)
    (motive_2 := fun _ => List NLisp.CMacroCopy.Tree)
    (fun atom => NLisp.CMacroCopy.Tree.atom (realizeAtom instantiation atom))
    (fun _ children => NLisp.CMacroCopy.Tree.list children)
    []
    (fun _ _ head tail => head :: tail)
    trees

private theorem abstractTreeUsing_list (instantiation : BindingInstantiation)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity))
    (children : List NLisp.CMacroCopy.Tree) :
    abstractTreeUsing instantiation classify (.list children) =
      (AbstractTree.list <$> abstractTreesUsing instantiation classify children) := by
  rfl

private theorem abstractTreesUsing_cons (instantiation : BindingInstantiation)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity))
    (head : NLisp.CMacroCopy.Tree) (tail : List NLisp.CMacroCopy.Tree) :
    abstractTreesUsing instantiation classify (head :: tail) = (do
      let headAbstracted ← abstractTreeUsing instantiation classify head
      let tailAbstracted ← abstractTreesUsing instantiation classify tail
      pure (headAbstracted :: tailAbstracted)) := by
  rfl

private theorem abstractTreesUsing_nil (instantiation : BindingInstantiation)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity)) :
    abstractTreesUsing instantiation classify [] = some [] := rfl

/-- Successful role-witness abstraction followed by realization in the same
instantiation recovers the original concrete tree. This is conditional on the
explicit classifier witnesses; it does not claim that every arbitrary token
has a role in a given environment. -/
theorem realizeAbstractTree_abstractTreeUsing
    (instantiation : BindingInstantiation)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity)) :
    ∀ (tree : NLisp.CMacroCopy.Tree) (abstracted : AbstractTree),
      abstractTreeUsing instantiation classify tree = some abstracted →
      realizeAbstractTree instantiation abstracted = tree := by
  exact NLisp.CMacroCopy.Tree.rec
    (motive_1 := fun tree => ∀ abstracted,
      abstractTreeUsing instantiation classify tree = some abstracted →
      realizeAbstractTree instantiation abstracted = tree)
    (motive_2 := fun trees => ∀ abstracted,
      abstractTreesUsing instantiation classify trees = some abstracted →
      realizeAbstractTrees instantiation abstracted = trees)
    (fun atom => by
      intro abstracted accepted
      simp only [abstractTreeUsing] at accepted
      cases classified : classify atom.token with
      | none => simp [classified] at accepted
      | some reference =>
          simp only [classified, Option.some.injEq] at accepted
          cases accepted
          simpa [realizeAbstractTree] using
            congrArg NLisp.CMacroCopy.Tree.atom
              (realizeAtom_abstractAtomUsing instantiation atom reference))
    (fun children childrenIH => by
      intro abstracted accepted
      rw [abstractTreeUsing_list] at accepted
      cases childResult : abstractTreesUsing instantiation classify children with
      | none => simp [childResult] at accepted
      | some childAbstracted =>
          simp only [childResult, Option.map_some, Option.some.injEq] at accepted
          cases accepted
          simpa [realizeAbstractTree] using
            congrArg NLisp.CMacroCopy.Tree.list
              (childrenIH childAbstracted childResult))
    (by
      intro abstracted accepted
      rw [abstractTreesUsing_nil] at accepted
      cases accepted
      simp [realizeAbstractTrees])
    (by
      intro head tail headIH tailIH abstracted accepted
      rw [abstractTreesUsing_cons] at accepted
      cases headResult : abstractTreeUsing instantiation classify head with
      | none => simp [headResult] at accepted
      | some headAbstracted =>
        cases tailResult : abstractTreesUsing instantiation classify tail with
        | none => simp [headResult, tailResult] at accepted
        | some tailAbstracted =>
          simp only [headResult, tailResult, Option.pure_def,
            Option.bind_some, Option.some.injEq] at accepted
          cases accepted
          change List.cons (realizeAbstractTree instantiation headAbstracted)
            (realizeAbstractTrees instantiation tailAbstracted) = List.cons head tail
          rw [headIH headAbstracted headResult, tailIH tailAbstracted tailResult])

/-- Partial tree abstraction that canonicalizes generated names as well as
binding tokens. The classifier must certify that each generated atom's
concrete spelling is the name realized for its offset. -/
noncomputable def abstractTreesUsingGeneratedNames (instantiation : BindingInstantiation)
    (generatedName : Nat → String)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity)) :
    List NLisp.CMacroCopy.Tree → Option (List AbstractTree) :=
  NLisp.CMacroCopy.Tree.rec_1
    (motive_1 := fun _ => Option AbstractTree)
    (motive_2 := fun _ => Option (List AbstractTree))
    (fun atom =>
      match classify atom.token with
      | none => none
      | some reference =>
          match reference.1 with
          | .generated offset =>
              if atom.name = generatedName offset then
                some (.atom (abstractAtomUsingGeneratedName instantiation atom reference))
              else none
          | _ => some (.atom (abstractAtomUsingGeneratedName instantiation atom reference)))
    (fun _ children => AbstractTree.list <$> children)
    (some [])
    (fun _ _ head tail => do
      let headAbstracted ← head
      let tailAbstracted ← tail
      pure (headAbstracted :: tailAbstracted))

noncomputable def abstractTreeUsingGeneratedNames (instantiation : BindingInstantiation)
    (generatedName : Nat → String)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity)) :
    NLisp.CMacroCopy.Tree → Option AbstractTree :=
  NLisp.CMacroCopy.Tree.rec
    (motive_1 := fun _ => Option AbstractTree)
    (motive_2 := fun _ => Option (List AbstractTree))
    (fun atom =>
      match classify atom.token with
      | none => none
      | some reference =>
          match reference.1 with
          | .generated offset =>
              if atom.name = generatedName offset then
                some (.atom (abstractAtomUsingGeneratedName instantiation atom reference))
              else none
          | _ => some (.atom (abstractAtomUsingGeneratedName instantiation atom reference)))
    (fun _ children => AbstractTree.list <$> children)
    (some [])
    (fun _ _ head tail => do
      let headAbstracted ← head
      let tailAbstracted ← tail
      pure (headAbstracted :: tailAbstracted))

private theorem abstractTreeUsingGeneratedNames_list
    (instantiation : BindingInstantiation) (generatedName : Nat → String)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity))
    (children : List NLisp.CMacroCopy.Tree) :
    abstractTreeUsingGeneratedNames instantiation generatedName classify
      (.list children) =
    (AbstractTree.list <$> abstractTreesUsingGeneratedNames instantiation
      generatedName classify children) := by
  rfl

private theorem abstractTreesUsingGeneratedNames_cons
    (instantiation : BindingInstantiation) (generatedName : Nat → String)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity))
    (head : NLisp.CMacroCopy.Tree) (tail : List NLisp.CMacroCopy.Tree) :
    abstractTreesUsingGeneratedNames instantiation generatedName classify (head :: tail) =
      (do
        let headAbstracted ← abstractTreeUsingGeneratedNames instantiation
          generatedName classify head
        let tailAbstracted ← abstractTreesUsingGeneratedNames instantiation
          generatedName classify tail
        pure (headAbstracted :: tailAbstracted)) := by
  rfl

private theorem abstractTreesUsingGeneratedNames_nil
    (instantiation : BindingInstantiation) (generatedName : Nat → String)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity)) :
    abstractTreesUsingGeneratedNames instantiation generatedName classify [] = some [] := rfl

noncomputable def realizeAbstractTreeUsingGeneratedNames
    (instantiation : BindingInstantiation) (generatedName : Nat → String) :
    AbstractTree → NLisp.CMacroCopy.Tree :=
  AbstractTree.rec
    (motive_1 := fun _ => NLisp.CMacroCopy.Tree)
    (motive_2 := fun _ => List NLisp.CMacroCopy.Tree)
    (fun atom => NLisp.CMacroCopy.Tree.atom
      (realizeAtomUsingGeneratedName instantiation generatedName atom))
    (fun _ children => NLisp.CMacroCopy.Tree.list children)
    []
    (fun _ _ head tail => head :: tail)

noncomputable def realizeAbstractTreesUsingGeneratedNames
    (instantiation : BindingInstantiation) (generatedName : Nat → String)
    (trees : List AbstractTree) : List NLisp.CMacroCopy.Tree :=
  AbstractTree.rec_1
    (motive_1 := fun _ => NLisp.CMacroCopy.Tree)
    (motive_2 := fun _ => List NLisp.CMacroCopy.Tree)
    (fun atom => NLisp.CMacroCopy.Tree.atom
      (realizeAtomUsingGeneratedName instantiation generatedName atom))
    (fun _ children => NLisp.CMacroCopy.Tree.list children)
    []
    (fun _ _ head tail => head :: tail)
    trees

private theorem realizeGeneratedAtom_success
    (instantiation : BindingInstantiation) (generatedName : Nat → String)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity))
    (atom : NLisp.CMacroCopy.Atom) (abstracted : AbstractTree)
    (accepted : abstractTreeUsingGeneratedNames instantiation generatedName classify
      (.atom atom) = some abstracted) :
    realizeAbstractTreeUsingGeneratedNames instantiation generatedName abstracted =
      .atom atom := by
  simp only [abstractTreeUsingGeneratedNames] at accepted
  cases classified : classify atom.token with
  | none => simp [classified] at accepted
  | some reference =>
    rcases reference with ⟨binding, valid, realizes⟩
    cases binding with
    | builtin identity =>
        simp only [classified, Option.some.injEq] at accepted
        subst abstracted
        have tokenMatches : identity = atom.token := by
          simpa [BindingInstantiation.realize] using realizes
        cases atom with
        | mk name origin token =>
            simp [realizeAbstractTreeUsingGeneratedNames,
              abstractAtomUsingGeneratedName, realizeAtomUsingGeneratedName,
              realizeAtom, BindingInstantiation.realize, tokenMatches]
    | rigid identity =>
        simp only [classified, Option.some.injEq] at accepted
        subst abstracted
        have tokenMatches : identity = atom.token := by
          simpa [BindingInstantiation.realize] using realizes
        cases atom with
        | mk name origin token =>
            simp [realizeAbstractTreeUsingGeneratedNames,
              abstractAtomUsingGeneratedName, realizeAtomUsingGeneratedName,
              realizeAtom, BindingInstantiation.realize, tokenMatches]
    | external slot =>
        simp only [classified, Option.some.injEq] at accepted
        subst abstracted
        have tokenMatches : instantiation.externalIdentity slot = atom.token := by
          simpa [BindingInstantiation.realize] using realizes
        cases atom with
        | mk name origin token =>
            simp [realizeAbstractTreeUsingGeneratedNames,
              abstractAtomUsingGeneratedName, realizeAtomUsingGeneratedName,
              realizeAtom, BindingInstantiation.realize, tokenMatches]
    | generated offset =>
        simp only [classified] at accepted
        split at accepted
        · rename_i nameMatches
          simp only [Option.some.injEq] at accepted
          subst abstracted
          have tokenMatches : instantiateGeneratedToken instantiation.freshBase offset =
              atom.token := by
            simpa [BindingInstantiation.realize] using realizes
          cases atom with
          | mk name origin token =>
              simp [realizeAbstractTreeUsingGeneratedNames,
                abstractAtomUsingGeneratedName, realizeAtomUsingGeneratedName,
                BindingInstantiation.realize, nameMatches, nameMatches.symm,
                tokenMatches]
        · simp at accepted

theorem realizeAbstractTreeUsingGeneratedNames_abstractTreeUsingGeneratedNames
    (instantiation : BindingInstantiation) (generatedName : Nat → String)
    (classify : (identity : Nat) → Option (BindingWitness instantiation identity)) :
    ∀ (tree : NLisp.CMacroCopy.Tree) (abstracted : AbstractTree),
      abstractTreeUsingGeneratedNames instantiation generatedName classify tree =
        some abstracted →
      realizeAbstractTreeUsingGeneratedNames instantiation generatedName abstracted = tree := by
  exact NLisp.CMacroCopy.Tree.rec
    (motive_1 := fun tree => ∀ abstracted,
      abstractTreeUsingGeneratedNames instantiation generatedName classify tree =
        some abstracted →
      realizeAbstractTreeUsingGeneratedNames instantiation generatedName abstracted = tree)
    (motive_2 := fun trees => ∀ abstracted,
      abstractTreesUsingGeneratedNames instantiation generatedName classify trees =
        some abstracted →
      realizeAbstractTreesUsingGeneratedNames instantiation generatedName abstracted = trees)
    (fun atom => by
      intro abstracted accepted
      simpa [realizeAbstractTreeUsingGeneratedNames] using
        realizeGeneratedAtom_success instantiation generatedName classify atom abstracted accepted)
    (fun children childrenIH => by
      intro abstracted accepted
      rw [abstractTreeUsingGeneratedNames_list] at accepted
      cases childResult : abstractTreesUsingGeneratedNames instantiation
          generatedName classify children with
      | none => simp [childResult] at accepted
      | some childAbstracted =>
        simp only [childResult, Option.map_some, Option.some.injEq] at accepted
        subst abstracted
        simpa [realizeAbstractTreeUsingGeneratedNames] using
          congrArg NLisp.CMacroCopy.Tree.list
            (childrenIH childAbstracted childResult))
    (by
      intro abstracted accepted
      rw [abstractTreesUsingGeneratedNames_nil] at accepted
      simp only [Option.some.injEq] at accepted
      subst abstracted
      simp [realizeAbstractTreesUsingGeneratedNames])
    (by
      intro head tail headIH tailIH abstracted accepted
      rw [abstractTreesUsingGeneratedNames_cons] at accepted
      cases headResult : abstractTreeUsingGeneratedNames instantiation
          generatedName classify head with
      | none => simp [headResult] at accepted
      | some headAbstracted =>
        cases tailResult : abstractTreesUsingGeneratedNames instantiation
            generatedName classify tail with
        | none => simp [headResult, tailResult] at accepted
        | some tailAbstracted =>
          simp only [headResult, tailResult, Option.pure_def,
            Option.bind_some, Option.some.injEq] at accepted
          cases accepted
          change List.cons (realizeAbstractTreeUsingGeneratedNames
              instantiation generatedName headAbstracted)
            (realizeAbstractTreesUsingGeneratedNames instantiation generatedName
              tailAbstracted) = List.cons head tail
          rw [headIH headAbstracted headResult, tailIH tailAbstracted tailResult])

/-- Sufficient condition for sharing one abstract tree between two
instantiations: both checked abstractions must produce the same abstract
tree. Each concrete tree is then recovered under its own generated-name
schedule and binding realization. This is a syntax-level result; derivation
transport additionally needs rule and copier compatibility. -/
theorem checkedGeneratedTreeSharing_sound
    (left right : BindingInstantiation)
    (leftName rightName : Nat → String)
    (leftClassifier : (identity : Nat) →
      Option (BindingWitness left identity))
    (rightClassifier : (identity : Nat) →
      Option (BindingWitness right identity))
    (leftTree rightTree : NLisp.CMacroCopy.Tree) (abstracted : AbstractTree)
    (leftAccepted : abstractTreeUsingGeneratedNames left leftName
      leftClassifier leftTree = some abstracted)
    (rightAccepted : abstractTreeUsingGeneratedNames right rightName
      rightClassifier rightTree = some abstracted) :
    realizeAbstractTreeUsingGeneratedNames left leftName abstracted = leftTree ∧
      realizeAbstractTreeUsingGeneratedNames right rightName abstracted = rightTree := by
  exact ⟨realizeAbstractTreeUsingGeneratedNames_abstractTreeUsingGeneratedNames
      left leftName leftClassifier leftTree abstracted leftAccepted,
    realizeAbstractTreeUsingGeneratedNames_abstractTreeUsingGeneratedNames
      right rightName rightClassifier rightTree abstracted rightAccepted⟩

/-- The two generated-name schedules agree at every generated offset that
occurs in an abstract tree. This is precisely the name component of the
information needed to realize that tree identically; token-base agreement is
handled separately by `instantiateGeneratedToken_base_eq_iff`. -/
noncomputable def generatedNamesAgreeOnTree
    (leftName rightName : Nat → String) : AbstractTree → Prop :=
  AbstractTree.rec
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun atom => match atom.binding with
      | .generated offset => leftName offset = rightName offset
      | _ => True)
    (fun _ children => children)
    True
    (fun _ _ head tail => head ∧ tail)

/-- Per-node compatibility required for a shared abstract tree to realize
identically in two environments: every binding must realize to the same
token, and generated bindings must also receive the same printed name. -/
noncomputable def bindingRealizationsAgreeOnTree
    (left right : BindingInstantiation)
    (leftName rightName : Nat → String) : AbstractTree → Prop :=
  AbstractTree.rec
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun atom => left.realize atom.binding = right.realize atom.binding ∧
      match atom.binding with
      | .generated offset => leftName offset = rightName offset
      | _ => True)
    (fun _ children => children)
    True
    (fun _ _ head tail => head ∧ tail)

/-- Across two binding instantiations, equality of realized abstract trees is
equivalent to agreement on every used binding token and every used generated
name. This makes external-slot mappings and generated fresh bases explicit
parts of the reuse interface. -/
theorem realizeAbstractTreeUsingGeneratedNames_eq_iff_bindingsAgreeOnTree
    (left right : BindingInstantiation)
    (leftName rightName : Nat → String) (tree : AbstractTree) :
    realizeAbstractTreeUsingGeneratedNames left leftName tree =
      realizeAbstractTreeUsingGeneratedNames right rightName tree ↔
      bindingRealizationsAgreeOnTree left right leftName rightName tree := by
  exact AbstractTree.rec
    (motive_1 := fun tree =>
      realizeAbstractTreeUsingGeneratedNames left leftName tree =
        realizeAbstractTreeUsingGeneratedNames right rightName tree ↔
        bindingRealizationsAgreeOnTree left right leftName rightName tree)
    (motive_2 := fun trees =>
      realizeAbstractTreesUsingGeneratedNames left leftName trees =
        realizeAbstractTreesUsingGeneratedNames right rightName trees ↔
        bindingRealizationsAgreeOnTree left right leftName rightName (.list trees))
    (fun atom => by
      cases binding : atom.binding with
      | builtin identity =>
          simp [realizeAbstractTreeUsingGeneratedNames,
            realizeAbstractTreesUsingGeneratedNames, realizeAtomUsingGeneratedName,
            realizeAtom, BindingInstantiation.realize,
            bindingRealizationsAgreeOnTree, binding]
      | rigid identity =>
          simp [realizeAbstractTreeUsingGeneratedNames,
            realizeAbstractTreesUsingGeneratedNames, realizeAtomUsingGeneratedName,
            realizeAtom, BindingInstantiation.realize,
            bindingRealizationsAgreeOnTree, binding]
      | external slot =>
          simp [realizeAbstractTreeUsingGeneratedNames,
            realizeAbstractTreesUsingGeneratedNames, realizeAtomUsingGeneratedName,
            realizeAtom, BindingInstantiation.realize,
            bindingRealizationsAgreeOnTree, binding]
      | generated offset =>
          simp [realizeAbstractTreeUsingGeneratedNames,
            realizeAbstractTreesUsingGeneratedNames, realizeAtomUsingGeneratedName,
            realizeAtom, BindingInstantiation.realize,
            bindingRealizationsAgreeOnTree, binding, and_comm])
    (fun children childrenIH => by
      change (NLisp.CMacroCopy.Tree.list
          (realizeAbstractTreesUsingGeneratedNames left leftName children) =
        NLisp.CMacroCopy.Tree.list
          (realizeAbstractTreesUsingGeneratedNames right rightName children) ↔
        bindingRealizationsAgreeOnTree left right leftName rightName (.list children))
      constructor
      · intro equal
        exact childrenIH.mp (NLisp.CMacroCopy.Tree.list.inj equal)
      · intro agree
        exact congrArg NLisp.CMacroCopy.Tree.list (childrenIH.mpr agree))
    (by simp [realizeAbstractTreeUsingGeneratedNames,
      realizeAbstractTreesUsingGeneratedNames, bindingRealizationsAgreeOnTree])
    (by
      intro head tail headIH tailIH
      simp only [realizeAbstractTreeUsingGeneratedNames,
        realizeAbstractTreesUsingGeneratedNames, bindingRealizationsAgreeOnTree,
        List.cons.injEq]
      exact and_congr headIH tailIH)
    tree

/-- With a fixed token instantiation, two realizations of the same abstract
tree are equal exactly when their generated-name schedules agree on the
generated offsets that occur in the tree. -/
theorem realizeAbstractTreeUsingGeneratedNames_eq_iff_agreeOnTree
    (instantiation : BindingInstantiation)
    (leftName rightName : Nat → String) (tree : AbstractTree) :
    realizeAbstractTreeUsingGeneratedNames instantiation leftName tree =
      realizeAbstractTreeUsingGeneratedNames instantiation rightName tree ↔
      generatedNamesAgreeOnTree leftName rightName tree := by
  exact AbstractTree.rec
    (motive_1 := fun tree =>
      realizeAbstractTreeUsingGeneratedNames instantiation leftName tree =
        realizeAbstractTreeUsingGeneratedNames instantiation rightName tree ↔
        generatedNamesAgreeOnTree leftName rightName tree)
    (motive_2 := fun trees =>
      realizeAbstractTreesUsingGeneratedNames instantiation leftName trees =
        realizeAbstractTreesUsingGeneratedNames instantiation rightName trees ↔
        generatedNamesAgreeOnTree leftName rightName (.list trees))
    (fun atom => by
      cases binding : atom.binding with
      | builtin identity => simp [realizeAbstractTreeUsingGeneratedNames,
          realizeAbstractTreesUsingGeneratedNames, realizeAtomUsingGeneratedName,
          generatedNamesAgreeOnTree, binding]
      | rigid identity => simp [realizeAbstractTreeUsingGeneratedNames,
          realizeAbstractTreesUsingGeneratedNames, realizeAtomUsingGeneratedName,
          generatedNamesAgreeOnTree, binding]
      | external slot => simp [realizeAbstractTreeUsingGeneratedNames,
          realizeAbstractTreesUsingGeneratedNames, realizeAtomUsingGeneratedName,
          generatedNamesAgreeOnTree, binding]
      | generated offset =>
          simpa [realizeAbstractTreeUsingGeneratedNames,
            realizeAbstractTreesUsingGeneratedNames, generatedNamesAgreeOnTree,
            binding] using
            (realizeAtomUsingGeneratedName_eq_iff_at_generated instantiation
              leftName rightName atom offset binding))
    (fun children childrenIH => by
      change (NLisp.CMacroCopy.Tree.list
          (realizeAbstractTreesUsingGeneratedNames instantiation leftName children) =
        NLisp.CMacroCopy.Tree.list
          (realizeAbstractTreesUsingGeneratedNames instantiation rightName children) ↔
        generatedNamesAgreeOnTree leftName rightName (.list children))
      constructor
      · intro equal
        exact childrenIH.mp (NLisp.CMacroCopy.Tree.list.inj equal)
      · intro agree
        exact congrArg NLisp.CMacroCopy.Tree.list (childrenIH.mpr agree))
    (by simp [realizeAbstractTreeUsingGeneratedNames,
      realizeAbstractTreesUsingGeneratedNames, generatedNamesAgreeOnTree])
    (by
      intro head tail headIH tailIH
      simp only [realizeAbstractTreeUsingGeneratedNames,
        realizeAbstractTreesUsingGeneratedNames, generatedNamesAgreeOnTree,
        List.cons.injEq]
      exact and_congr headIH tailIH)
    tree

theorem BindingInstantiation.realize_residueClass
    (instantiation : BindingInstantiation) (binding : AbstractBinding)
    (valid : instantiation.Valid binding) :
    (instantiation.realize binding) % 3 = binding.residueClass := by
  cases binding with
  | builtin identity => simpa [BindingInstantiation.realize, AbstractBinding.residueClass]
      using valid
  | rigid identity =>
      simpa [BindingInstantiation.realize, AbstractBinding.residueClass]
        using instantiation.rigid_source_class identity valid
  | external slot =>
      exact instantiation.external_source_class slot
  | generated offset =>
      simpa [BindingInstantiation.realize, AbstractBinding.residueClass,
        instantiateGeneratedToken] using freshToken_sourceClass_early
          (instantiation.freshBase + offset + 1)

private theorem residue_classes_separate (left right : Nat) (leftClass rightClass : Nat)
    (leftResidue : left % 3 = leftClass) (rightResidue : right % 3 = rightClass)
    (classesDifferent : leftClass ≠ rightClass) (sameIdentity : left = right) : False := by
  subst right
  rw [leftResidue] at rightResidue
  exact classesDifferent rightResidue

theorem BindingInstantiation.realize_injective_on_valid
    (instantiation : BindingInstantiation) (left right : AbstractBinding)
    (leftValid : instantiation.Valid left) (rightValid : instantiation.Valid right)
    (sameIdentity : instantiation.realize left = instantiation.realize right) :
    left = right := by
  cases left with
  | builtin leftId =>
      cases right with
      | builtin rightId =>
          change leftId = rightId at sameIdentity
          cases sameIdentity
          rfl
      | rigid rightId =>
          have leftClass := instantiation.realize_residueClass (.builtin leftId) leftValid
          have rightClass := instantiation.realize_residueClass (.rigid rightId) rightValid
          exact False.elim (residue_classes_separate leftId rightId 0 1 leftClass
            rightClass (by decide) sameIdentity)
      | external rightSlot =>
          have leftClass := instantiation.realize_residueClass (.builtin leftId) leftValid
          have rightClass := instantiation.realize_residueClass (.external rightSlot) rightValid
          exact False.elim (residue_classes_separate leftId
            (instantiation.externalIdentity rightSlot) 0 1 leftClass rightClass
            (by decide) sameIdentity)
      | generated rightOffset =>
          have leftClass := instantiation.realize_residueClass (.builtin leftId) leftValid
          have rightClass := instantiation.realize_residueClass (.generated rightOffset) rightValid
          exact False.elim (residue_classes_separate leftId
            (instantiateGeneratedToken instantiation.freshBase rightOffset) 0 2
            leftClass rightClass (by decide) sameIdentity)
  | rigid leftId =>
      cases right with
      | builtin rightId =>
          have leftClass := instantiation.realize_residueClass (.rigid leftId) leftValid
          have rightClass := instantiation.realize_residueClass (.builtin rightId) rightValid
          exact False.elim (residue_classes_separate leftId rightId 1 0 leftClass
            rightClass (by decide) sameIdentity)
      | rigid rightId =>
          change leftId = rightId at sameIdentity
          cases sameIdentity
          rfl
      | external rightSlot =>
          change leftId = instantiation.externalIdentity rightSlot at sameIdentity
          exact False.elim (instantiation.external_rigid_disjoint rightSlot leftId leftValid
            sameIdentity.symm)
      | generated rightOffset =>
          have leftClass := instantiation.realize_residueClass (.rigid leftId) leftValid
          have rightClass := instantiation.realize_residueClass (.generated rightOffset) rightValid
          exact False.elim (residue_classes_separate leftId
            (instantiateGeneratedToken instantiation.freshBase rightOffset) 1 2
            leftClass rightClass (by decide) sameIdentity)
  | external leftSlot =>
      cases right with
      | builtin rightId =>
          have leftClass := instantiation.realize_residueClass (.external leftSlot) leftValid
          have rightClass := instantiation.realize_residueClass (.builtin rightId) rightValid
          exact False.elim (residue_classes_separate
            (instantiation.externalIdentity leftSlot) rightId 1 0 leftClass
            rightClass (by decide) sameIdentity)
      | rigid rightId =>
          change instantiation.externalIdentity leftSlot = rightId at sameIdentity
          exact False.elim (instantiation.external_rigid_disjoint leftSlot rightId rightValid
            sameIdentity)
      | external rightSlot =>
          change instantiation.externalIdentity leftSlot =
            instantiation.externalIdentity rightSlot at sameIdentity
          exact congrArg AbstractBinding.external
            (instantiation.external_injective leftSlot rightSlot sameIdentity)
      | generated rightOffset =>
          have leftClass := instantiation.realize_residueClass (.external leftSlot) leftValid
          have rightClass := instantiation.realize_residueClass (.generated rightOffset) rightValid
          exact False.elim (residue_classes_separate
            (instantiation.externalIdentity leftSlot)
            (instantiateGeneratedToken instantiation.freshBase rightOffset) 1 2
            leftClass rightClass (by decide) sameIdentity)
  | generated leftOffset =>
      cases right with
      | builtin rightId =>
          have leftClass := instantiation.realize_residueClass (.generated leftOffset) leftValid
          have rightClass := instantiation.realize_residueClass (.builtin rightId) rightValid
          exact False.elim (residue_classes_separate
            (instantiateGeneratedToken instantiation.freshBase leftOffset) rightId 2 0
            leftClass rightClass (by decide) sameIdentity)
      | rigid rightId =>
          have leftClass := instantiation.realize_residueClass (.generated leftOffset) leftValid
          have rightClass := instantiation.realize_residueClass (.rigid rightId) rightValid
          exact False.elim (residue_classes_separate
            (instantiateGeneratedToken instantiation.freshBase leftOffset) rightId 2 1
            leftClass rightClass (by decide) sameIdentity)
      | external rightSlot =>
          have leftClass := instantiation.realize_residueClass (.generated leftOffset) leftValid
          have rightClass := instantiation.realize_residueClass (.external rightSlot) rightValid
          exact False.elim (residue_classes_separate
            (instantiateGeneratedToken instantiation.freshBase leftOffset)
            (instantiation.externalIdentity rightSlot) 2 1 leftClass rightClass
            (by decide) sameIdentity)
      | generated rightOffset =>
          change instantiateGeneratedToken instantiation.freshBase leftOffset =
            instantiateGeneratedToken instantiation.freshBase rightOffset at sameIdentity
          exact congrArg AbstractBinding.generated
            (instantiateGeneratedToken_injective_early instantiation.freshBase sameIdentity)

/-- For bindings admitted by one checked instantiation, concrete token
equality reflects and preserves abstract reference equality. This is stronger
than preserving printed names: two same-spelled identifiers remain distinct
when their binding classes differ, and two references to the same valid
abstract binding cannot be split by realization. -/
theorem BindingInstantiation.realize_eq_iff_of_valid
    (instantiation : BindingInstantiation) (left right : AbstractBinding)
    (leftValid : instantiation.Valid left) (rightValid : instantiation.Valid right) :
    instantiation.realize left = instantiation.realize right ↔ left = right := by
  constructor
  · exact instantiation.realize_injective_on_valid left right leftValid rightValid
  · intro equal
    cases equal
    rfl

theorem classifyInterfaceBindingIdentity_unique (instantiation : BindingInstantiation)
    (interface : BindingInterface) (identity : Nat)
    (expected : AbstractBinding) (expectedValid : instantiation.Valid expected)
    (expectedRealizes : instantiation.realize expected = identity)
    (actual : ValidBindingRoleResolution instantiation identity)
    (accepted : classifyInterfaceBindingIdentity instantiation interface identity = some actual) :
    actual.binding = expected := by
  obtain ⟨_, actualValid, actualRealizes⟩ :=
    classifyInterfaceBindingIdentity_sound instantiation interface identity actual accepted
  exact (instantiation.realize_eq_iff_of_valid actual.binding expected actualValid expectedValid).mp
    (actualRealizes.trans expectedRealizes.symm)

theorem interfaceOriginOfEntry_eq_of_valid_binding
    (instantiation : BindingInstantiation) (interface : BindingInterface)
    (entry : NLisp.CNameResolution.Entry) (binding : AbstractBinding)
    (member : binding ∈ AbstractBinding.builtin entry.identity ::
      interfaceBindingCandidates interface)
    (valid : instantiation.Valid binding)
    (realizes : instantiation.realize binding = entry.identity) :
    interfaceOriginOfEntry instantiation interface entry =
      interfaceOriginOfBinding interface binding := by
  have complete := classifyInterfaceBindingIdentity_complete instantiation interface
    entry.identity binding member valid realizes
  cases classified : classifyInterfaceBindingIdentity instantiation interface entry.identity with
  | none => simp [classified] at complete
  | some result =>
      have same := classifyInterfaceBindingIdentity_unique instantiation interface
        entry.identity binding valid realizes result classified
      simp [interfaceOriginOfEntry, classified, same]

theorem readTypedAtom_buildsInterfaceOccurrence
    (instantiation : BindingInstantiation) (interface : BindingInterface)
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (atom : NLisp.CMacroCopy.Atom) (entry : NLisp.CNameResolution.Entry)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (binding : AbstractBinding)
    (candidate : binding ∈ AbstractBinding.builtin entry.identity ::
      interfaceBindingCandidates interface)
    (valid : instantiation.Valid binding)
    (realizes : instantiation.realize binding = entry.identity) :
    ∃ value : NLisp.TypedExpansion.Var
        (NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries))
        (interpret entry.typeTag),
      NLisp.MacroContractPreservation.readTyped
          (typedEnvironmentOfNameEntries interpret entries) (.atom atom) =
        some ⟨interpret entry.typeTag, .var value⟩ ∧
      ∃ resolved : WitnessedTypedOccurrenceResolution instantiation
          ⟨NLisp.ScopedSyntax.types (NLisp.CNameResolution.scope interpret entries),
            interpret entry.typeTag, [], value⟩ entries
          (interfaceOriginOfEntry instantiation interface),
        resolved.entry = entry ∧ resolved.annotation.binding = binding ∧
          resolved.annotation.origin = interfaceOriginOfBinding interface binding := by
  obtain ⟨value, read, selectedIndex⟩ := readTyped_atom_nameEntry_index
    interpret entries atom entry selected notTrue notFalse notUnit notString notCharacter
    notFloat notInteger
  have originMatch := interfaceOriginOfEntry_eq_of_valid_binding instantiation interface
    entry binding candidate valid realizes
  refine ⟨value, read, ?_⟩
  refine ⟨{
    entry := entry
    annotation := ⟨binding, entry.name, interfaceOriginOfBinding interface binding,
      NLisp.CNameResolution.scope interpret entries, rfl⟩
    entrySelected := selectedIndex
    annotationName := rfl
    annotationOrigin := originMatch.symm
    roleValid := valid
    roleRealizes := realizes
  }, rfl, rfl, rfl⟩

/-- A successful per-token abstraction preserves the equality relation between
binding references exactly. The witnesses ensure both references are valid in
the same instantiation; this does not claim classifier completeness. -/
theorem abstractAtomUsing_binding_eq_iff
    (instantiation : BindingInstantiation) (left right : NLisp.CMacroCopy.Atom)
    (leftReference : BindingWitness instantiation left.token)
    (rightReference : BindingWitness instantiation right.token) :
    (abstractAtomUsing instantiation left leftReference).binding =
        (abstractAtomUsing instantiation right rightReference).binding ↔
      left.token = right.token := by
  constructor
  · intro bindingsEqual
    have realizedEqual := congrArg (instantiation.realize) bindingsEqual
    exact (leftReference.2.2.symm.trans (realizedEqual.trans rightReference.2.2))
  · intro tokensEqual
    apply instantiation.realize_injective_on_valid
      leftReference.1 rightReference.1 leftReference.2.1 rightReference.2.1
    exact leftReference.2.2.trans (congrArg id tokensEqual |>.trans rightReference.2.2.symm)

theorem freshToken_sourceClass (counter : Nat) : freshToken counter % 3 = 2 := by
  simp [freshToken, Nat.add_mod, Nat.mul_mod]

theorem freshToken_builtinClass (counter : Nat) : freshToken counter % 3 ≠ 0 := by
  rw [freshToken_sourceClass]
  decide

theorem generated_counter_interval (base count offset : Nat)
    (within : offset < count) :
    base < base + offset + 1 ∧ base + offset + 1 ≤ base + count := by
  constructor
  · exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  · have offsetBound : offset + 1 ≤ count := Nat.succ_le_of_lt within
    exact Nat.add_le_add_left offsetBound base

theorem freshToken_injective {left right : Nat}
    (same : freshToken left = freshToken right) : left = right := by
  have expanded : 3 * left + 2 = 3 * right + 2 := by
    simpa [freshToken] using same
  have noAdd := Nat.add_right_cancel expanded
  exact Nat.mul_left_cancel (by decide : 0 < 3) noAdd

theorem instantiateGeneratedToken_in_interval (base count offset : Nat)
    (within : offset < count) :
    base < (base + offset + 1) ∧ (base + offset + 1) ≤ base + count :=
  generated_counter_interval base count offset within

/-- Every element in CMacroCopy's concrete generated-token schedule has a
relative offset in the modeled interval. This links the profile to the exact
list definition, but does not yet show that an arbitrary successful copier
run emits exactly that list. -/
theorem counterToken_has_relative_offset (base count token : Nat)
    (member : token ∈ NLisp.CMacroCopy.counterTokens base count) :
    ∃ offset, offset < count ∧
      token = instantiateGeneratedToken base offset := by
  induction count generalizing base token with
  | zero => simp [NLisp.CMacroCopy.counterTokens] at member
  | succ count ih =>
      simp only [NLisp.CMacroCopy.counterTokens, List.mem_cons] at member
      rcases member with head | tail
      · subst token
        refine ⟨0, Nat.zero_lt_succ _, ?_⟩
        simp [instantiateGeneratedToken, freshToken, Nat.add_assoc]
      · obtain ⟨offset, bound, tokenEq⟩ := ih (base + 1) token tail
        refine ⟨offset + 1, Nat.succ_lt_succ bound, ?_⟩
        calc
          token = instantiateGeneratedToken (base + 1) offset := tokenEq
          _ = instantiateGeneratedToken base (offset + 1) := by
            unfold instantiateGeneratedToken freshToken
            have counterEq :
                (base + 1) + offset + 1 = base + (offset + 1) + 1 := by
              calc
                (base + 1) + offset + 1 = base + (1 + offset) + 1 := by
                  rw [Nat.add_assoc base 1 offset]
                _ = base + (offset + 1) + 1 := by
                  rw [Nat.add_comm 1 offset]
            exact congrArg (fun counter => 3 * counter + 2) counterEq

/-- Reuse the repository's checked structural profile generator instead of
inventing a second syntax classifier. A successful result carries the exact
counter-advance contract needed by the copier. Its recognized grammar remains
the one implemented by `MacroContractPreservation`; it is not a claim about
every possible tree or macro rule. -/
def deriveCopyCounterProfile (macros : List String)
    (holes : NLisp.CMacroCopy.Holes) (tree : NLisp.CMacroCopy.Tree) :=
  NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
    macros holes tree

/-- Zero-based offsets of the let binders allocated by a sequential binding
schedule. Each initializer may itself consume fresh counters before its
binding's own token is allocated. -/
def relativeBindingOffsets : List Nat → List Nat
  | [] => []
  | advance :: tail => 0 ::
      (relativeBindingOffsets tail).map (fun offset => offset + advance + 1)

theorem relativeBindingOffsets_length (advances : List Nat) :
    (relativeBindingOffsets advances).length = advances.length := by
  induction advances with
  | nil => rfl
  | cons advance tail ih => simp [relativeBindingOffsets, ih]

def sequentialBinderOffsets (count : Nat) : List Nat :=
  relativeBindingOffsets (List.replicate count 0)

theorem sequentialBinderOffsets_length (count : Nat) :
    (sequentialBinderOffsets count).length = count := by
  simp [sequentialBinderOffsets, relativeBindingOffsets_length]

theorem sequentialBinderOffsets_get? (count index : Nat) (indexBound : index < count) :
    (sequentialBinderOffsets count).get? index = some index := by
  induction count generalizing index with
  | zero => omega
  | succ count ih =>
      have expanded : sequentialBinderOffsets (count + 1) =
          0 :: (sequentialBinderOffsets count).map (fun offset => offset + 1) := by
        simp [sequentialBinderOffsets, relativeBindingOffsets, List.replicate]
      cases index with
      | zero => simp [expanded]
      | succ index =>
          have indexBound' : index < count := by omega
          rw [expanded]
          simp only [List.get?_cons_succ, List.get?_map]
          rw [ih index indexBound']
          simp

inductive PairwiseDistinct : List Nat → Prop where
  | nil : PairwiseDistinct []
  | cons {head : Nat} {tail : List Nat} :
      (∀ value, value ∈ tail → head ≠ value) →
      PairwiseDistinct tail → PairwiseDistinct (head :: tail)

theorem PairwiseDistinct.map {values : List Nat} (distinct : PairwiseDistinct values)
    (mapFn : Nat → Nat) (injective : ∀ left right, mapFn left = mapFn right → left = right) :
    PairwiseDistinct (values.map mapFn) := by
  induction distinct with
  | nil => exact PairwiseDistinct.nil
  | @cons head tail headFresh tailDistinct ih =>
      apply PairwiseDistinct.cons
      · intro value member
        simp only [List.mem_map] at member
        obtain ⟨source, sourceMember, valueEq⟩ := member
        intro collision
        apply headFresh source sourceMember
        exact injective _ _ (by rw [valueEq, collision])
      · exact ih

theorem PairwiseDistinct.toDistinctKeys {values : List Nat}
    (distinct : PairwiseDistinct values) : distinctKeys id values = true := by
  induction distinct with
  | nil => rfl
  | @cons head tail headFresh tailDistinct ih =>
      simp only [distinctKeys, ih, Bool.and_eq_true, List.all_eq_true]
      constructor
      · intro value member
        simpa using decide_eq_true_eq.mpr (headFresh value member)
      · trivial

theorem PairwiseDistinct.append {left right : List Nat}
    (leftDistinct : PairwiseDistinct left) (rightDistinct : PairwiseDistinct right)
    (separated : ∀ first, first ∈ left → ∀ second, second ∈ right → first ≠ second) :
    PairwiseDistinct (left ++ right) := by
  induction leftDistinct generalizing right with
  | nil => simpa using rightDistinct
  | @cons head tail headFresh tailDistinct ih =>
      apply PairwiseDistinct.cons
      · intro value member
        have memberCases :=
          (NLisp.MacroContractPreservation.list_mem_append_iff value tail right).mp member
        rcases memberCases with inTail | inRight
        · exact headFresh value inTail
        · exact separated head (by simp) value inRight
      · apply ih rightDistinct
        intro first firstMember second secondMember
        exact separated first (by simp [firstMember]) second secondMember

/-- Relative binder offsets are unique: the head binder uses offset zero and
all binders in later initializers are shifted past that allocation. -/
theorem relativeBindingOffsets_nodup (advances : List Nat) :
    PairwiseDistinct (relativeBindingOffsets advances) := by
  induction advances with
  | nil => exact PairwiseDistinct.nil
  | cons advance tail ih =>
      apply PairwiseDistinct.cons
      · intro shifted member
        simp only [List.mem_map] at member
        obtain ⟨offset, _, equality⟩ := member
        omega
      · exact ih.map (fun offset => offset + advance + 1) (by
          intro left right same
          dsimp at same
          omega)

theorem relativeBindingOffsets_lt_total (advances : List Nat)
    (offset : Nat) (member : offset ∈ relativeBindingOffsets advances) :
    offset < NLisp.CMacroCopy.bindingAdvanceTotal advances := by
  induction advances generalizing offset with
  | nil => simp [relativeBindingOffsets] at member
  | cons advance tail ih =>
      simp only [relativeBindingOffsets, List.mem_cons, List.mem_map] at member
      rcases member with head | ⟨tailOffset, tailMember, rfl⟩
      · subst offset
        simp [NLisp.CMacroCopy.bindingAdvanceTotal]
        omega
      · have tailBound := ih tailOffset tailMember
        simp [NLisp.CMacroCopy.bindingAdvanceTotal]
        omega

theorem advancingBindingTokens_eq_relativeOffsets (fresh : Nat)
    (advances : List Nat) :
    NLisp.CMacroCopy.advancingBindingTokens fresh advances =
      (relativeBindingOffsets advances).map (instantiateGeneratedToken fresh) := by
  induction advances generalizing fresh with
  | nil => rfl
  | cons advance tail ih =>
      simp only [NLisp.CMacroCopy.advancingBindingTokens, relativeBindingOffsets,
        List.map_cons, List.map_map, Function.comp_def]
      change (3 * (fresh + 1) + 2) ::
          NLisp.CMacroCopy.advancingBindingTokens (fresh + 1 + advance) tail =
        instantiateGeneratedToken fresh 0 ::
          (relativeBindingOffsets tail).map
            (fun offset => instantiateGeneratedToken fresh (offset + advance + 1))
      have headEq : 3 * (fresh + 1) + 2 = instantiateGeneratedToken fresh 0 := by
        simp [instantiateGeneratedToken, freshToken]
      rw [headEq, ih (fresh + 1 + advance)]
      have pointwise (offset : Nat) :
          instantiateGeneratedToken (fresh + 1 + advance) offset =
            instantiateGeneratedToken fresh (offset + advance + 1) := by
        simp [instantiateGeneratedToken, freshToken]
        omega
      have mapsEqual (items : List Nat) :
          items.map (instantiateGeneratedToken (fresh + 1 + advance)) =
            items.map (fun offset => instantiateGeneratedToken fresh
              (offset + advance + 1)) := by
        induction items with
        | nil => rfl
        | cons head rest ihItems =>
            simp only [List.map_cons]
            rw [pointwise head, ihItems]
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.cons (instantiateGeneratedToken fresh 0))
          (mapsEqual (relativeBindingOffsets tail))

theorem advancingBindingTokens_length (fresh : Nat) (advances : List Nat) :
    (NLisp.CMacroCopy.advancingBindingTokens fresh advances).length = advances.length := by
  induction advances generalizing fresh with
  | nil => rfl
  | cons advance tail ih => simp [NLisp.CMacroCopy.advancingBindingTokens, ih]

theorem counterTokens_eq_advancingBindingTokens (fresh count : Nat) :
    NLisp.CMacroCopy.counterTokens fresh count =
      NLisp.CMacroCopy.advancingBindingTokens fresh (List.replicate count 0) := by
  induction count generalizing fresh with
  | zero => rfl
  | succ count ih =>
      simp [NLisp.CMacroCopy.counterTokens,
        NLisp.CMacroCopy.advancingBindingTokens, ih]

theorem counterTokens_eq_relativeOffsets (fresh count : Nat) :
    NLisp.CMacroCopy.counterTokens fresh count =
      (sequentialBinderOffsets count).map (instantiateGeneratedToken fresh) := by
  rw [counterTokens_eq_advancingBindingTokens]
  exact advancingBindingTokens_eq_relativeOffsets fresh (List.replicate count 0)

/-- Every successful fixed-pattern copy emits the C copier's generated-token
sequence as the corresponding relative offsets, independently of the binder
spellings and concrete token identities in the pattern. -/
theorem copyPatternWithMacros_profile_offsets
    (macros : List String) (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh : Nat)
    (pattern copied : List NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (accepted : NLisp.CMacroCopy.copyPatternWithMacros macros fuel holes renames
      fresh pattern = some (copied, finalRenames, final)) :
    NLisp.CMacroCopy.patternTokens copied =
      (sequentialBinderOffsets pattern.length).map (instantiateGeneratedToken fresh) := by
  calc
    NLisp.CMacroCopy.patternTokens copied =
        NLisp.CMacroCopy.counterTokens fresh pattern.length :=
      NLisp.CMacroCopy.copyPatternWithMacros_token_sequence macros fuel holes
        renames fresh pattern copied finalRenames final accepted
    _ = (sequentialBinderOffsets pattern.length).map
        (instantiateGeneratedToken fresh) :=
      counterTokens_eq_relativeOffsets fresh pattern.length

theorem instantiateGeneratedToken_shift (fresh shift offset : Nat) :
    instantiateGeneratedToken (fresh + shift) offset =
      instantiateGeneratedToken fresh (offset + shift) := by
  simp [instantiateGeneratedToken, freshToken]
  omega

theorem shiftedGeneratedTokenMap (fresh shift : Nat) (offsets : List Nat) :
    offsets.map (fun offset => instantiateGeneratedToken (fresh + shift) offset) =
      (offsets.map (fun offset => offset + shift)).map
        (instantiateGeneratedToken fresh) := by
  induction offsets with
  | nil => rfl
  | cons offset tail ih =>
      simp only [List.map_cons]
      rw [instantiateGeneratedToken_shift, ih]

/-- Relative generated-token offsets for every match pattern binder. Case
body counter advances shift the schedules of later cases; bound patterns add
their parameter binders at the current interval. -/
def matchCaseBinderOffsets {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance) : List Nat :=
  match sources with
  | .nil => []
  | .emptyPattern _ _ bodyAdvance _ _ tailSources =>
      (matchCaseBinderOffsets tailSources).map (fun offset => offset + bodyAdvance)
  | .boundPattern _ parameters _ _ bodyAdvance _ _ tailSources =>
      sequentialBinderOffsets parameters.length ++
        (matchCaseBinderOffsets tailSources).map
          (fun offset => offset + parameters.length + bodyAdvance)

/-- Starting descriptor-list index of each source case after flattening all
case-local binder rows. Empty-pattern cases repeat the preceding boundary. -/
def matchCaseBinderIndexBases {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance) : List Nat :=
  match sources with
  | .nil => []
  | .emptyPattern _ _ _ _ _ tailSources =>
      0 :: matchCaseBinderIndexBases tailSources
  | .boundPattern _ parameters _ _ _ _ _ tailSources =>
      0 :: (matchCaseBinderIndexBases tailSources).map
        (fun index => index + parameters.length)

/-- Number of binders introduced locally by each match case. -/
def matchCaseBinderCounts {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance) : List Nat :=
  match sources with
  | .nil => []
  | .emptyPattern _ _ _ _ _ tailSources => 0 :: matchCaseBinderCounts tailSources
  | .boundPattern _ parameters _ _ _ _ _ tailSources =>
      parameters.length :: matchCaseBinderCounts tailSources

/-- Counter-relative offset of the first binder in each case. Later case
bases include each prior pattern's binders and body counter advance. -/
def matchCaseBinderOffsetBases {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance) : List Nat :=
  match sources with
  | .nil => []
  | .emptyPattern _ _ bodyAdvance _ _ tailSources =>
      0 :: (matchCaseBinderOffsetBases tailSources).map
        (fun offset => offset + bodyAdvance)
  | .boundPattern _ parameters _ _ bodyAdvance _ _ tailSources =>
      0 :: (matchCaseBinderOffsetBases tailSources).map
        (fun offset => offset + parameters.length + bodyAdvance)

theorem matchCaseBinderIndexBases_get?_tail
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {constructor : NLisp.CMacroCopy.Tree} {parameters : List NLisp.CMacroCopy.Tree}
    {body : NLisp.CMacroCopy.Tree} {tail : List NLisp.CMacroCopy.Tree}
    {bodyAdvance tailAdvance : Nat} {bodyProfile : NLisp.CMacroCopy.CounterAdvancingInitializerAt
      macros holes body bodyAdvance}
    {tailSources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes tail tailAdvance}
    (caseIndex : Nat) :
    (matchCaseBinderIndexBases (.boundPattern constructor parameters body tail
      bodyAdvance tailAdvance bodyProfile tailSources)).get? (caseIndex + 1) =
      ((matchCaseBinderIndexBases tailSources).get? caseIndex).map
        (fun index => index + parameters.length) := by
  simp [matchCaseBinderIndexBases]

theorem matchCaseBinderIndexBases_emptyPattern_get?_tail
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {body : NLisp.CMacroCopy.Tree} {tail : List NLisp.CMacroCopy.Tree}
    {bodyAdvance tailAdvance : Nat} {bodyProfile : NLisp.CMacroCopy.CounterAdvancingInitializerAt
      macros holes body bodyAdvance}
    {tailSources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes tail tailAdvance}
    (caseIndex : Nat) :
    (matchCaseBinderIndexBases (.emptyPattern body tail bodyAdvance tailAdvance
      bodyProfile tailSources)).get? (caseIndex + 1) =
      (matchCaseBinderIndexBases tailSources).get? caseIndex := by
  simp [matchCaseBinderIndexBases]

theorem matchCaseBinderOffsetBases_get?_tail
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {constructor : NLisp.CMacroCopy.Tree} {parameters : List NLisp.CMacroCopy.Tree}
    {body : NLisp.CMacroCopy.Tree} {tail : List NLisp.CMacroCopy.Tree}
    {bodyAdvance tailAdvance : Nat} {bodyProfile : NLisp.CMacroCopy.CounterAdvancingInitializerAt
      macros holes body bodyAdvance}
    {tailSources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes tail tailAdvance}
    (caseIndex : Nat) :
    (matchCaseBinderOffsetBases (.boundPattern constructor parameters body tail
      bodyAdvance tailAdvance bodyProfile tailSources)).get? (caseIndex + 1) =
      ((matchCaseBinderOffsetBases tailSources).get? caseIndex).map
        (fun offset => offset + parameters.length + bodyAdvance) := by
  simp [matchCaseBinderOffsetBases]

theorem matchCaseBinderOffsetBases_emptyPattern_get?_tail
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {body : NLisp.CMacroCopy.Tree} {tail : List NLisp.CMacroCopy.Tree}
    {bodyAdvance tailAdvance : Nat} {bodyProfile : NLisp.CMacroCopy.CounterAdvancingInitializerAt
      macros holes body bodyAdvance}
    {tailSources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes tail tailAdvance}
    (caseIndex : Nat) :
    (matchCaseBinderOffsetBases (.emptyPattern body tail bodyAdvance tailAdvance
      bodyProfile tailSources)).get? (caseIndex + 1) =
      ((matchCaseBinderOffsetBases tailSources).get? caseIndex).map
        (fun offset => offset + bodyAdvance) := by
  simp [matchCaseBinderOffsetBases]

/-- The suffix of a bound match case's flattened offset schedule is the tail
schedule shifted by this case's pattern binders and copied body. This is the
index equation needed to lift a case-local binder position through preceding
cases without assuming that every case has the same shape. -/
theorem matchCaseBinderOffsets_boundPattern_get?_tail
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {constructor : NLisp.CMacroCopy.Tree} {parameters : List NLisp.CMacroCopy.Tree}
    {body : NLisp.CMacroCopy.Tree} {tail : List NLisp.CMacroCopy.Tree}
    {bodyAdvance tailAdvance : Nat} {bodyProfile : NLisp.CMacroCopy.CounterAdvancingInitializerAt
      macros holes body bodyAdvance}
    {tailSources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes tail tailAdvance}
    (index : Nat) :
    ((matchCaseBinderOffsets (.boundPattern constructor parameters body tail
      bodyAdvance tailAdvance bodyProfile tailSources)).get?
        (parameters.length + index)) =
      ((matchCaseBinderOffsets tailSources).get? index).map
        (fun offset => offset + parameters.length + bodyAdvance) := by
  change ((sequentialBinderOffsets parameters.length ++
      (matchCaseBinderOffsets tailSources).map
        (fun offset => offset + parameters.length + bodyAdvance)).get?
        (parameters.length + index)) =
    ((matchCaseBinderOffsets tailSources).get? index).map
      (fun offset => offset + parameters.length + bodyAdvance)
  have indexBound : (sequentialBinderOffsets parameters.length).length ≤
      parameters.length + index := by
    rw [sequentialBinderOffsets_length]
    omega
  rw [List.get?_append_right indexBound]
  simp [sequentialBinderOffsets_length, Nat.add_sub_cancel_left]

/-- Positions inside a bound case's own pattern occupy the unshifted prefix
of the flattened schedule, with offset equal to their local pattern index. -/
theorem matchCaseBinderOffsets_boundPattern_get?_pattern
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {constructor : NLisp.CMacroCopy.Tree} {parameters : List NLisp.CMacroCopy.Tree}
    {body : NLisp.CMacroCopy.Tree} {tail : List NLisp.CMacroCopy.Tree}
    {bodyAdvance tailAdvance : Nat} {bodyProfile : NLisp.CMacroCopy.CounterAdvancingInitializerAt
      macros holes body bodyAdvance}
    {tailSources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes tail tailAdvance}
    (index : Nat) (indexBound : index < parameters.length) :
    (matchCaseBinderOffsets (.boundPattern constructor parameters body tail
      bodyAdvance tailAdvance bodyProfile tailSources)).get? index = some index := by
  change (sequentialBinderOffsets parameters.length ++
      (matchCaseBinderOffsets tailSources).map
        (fun offset => offset + parameters.length + bodyAdvance)).get? index = some index
  rw [List.get?_append (by simpa [sequentialBinderOffsets_length] using indexBound)]
  exact sequentialBinderOffsets_get? parameters.length index indexBound

/-- Empty-pattern cases contribute no local binders; their copied body
advance shifts every later case's generated offset. -/
theorem matchCaseBinderOffsets_emptyPattern_get?
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {body : NLisp.CMacroCopy.Tree} {tail : List NLisp.CMacroCopy.Tree}
    {bodyAdvance tailAdvance : Nat} {bodyProfile : NLisp.CMacroCopy.CounterAdvancingInitializerAt
      macros holes body bodyAdvance}
    {tailSources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes tail tailAdvance}
    (index : Nat) :
    ((matchCaseBinderOffsets (.emptyPattern body tail bodyAdvance tailAdvance
      bodyProfile tailSources)).get? index) =
      ((matchCaseBinderOffsets tailSources).get? index).map
        (fun offset => offset + bodyAdvance) := by
  simp [matchCaseBinderOffsets]

/-- For any supported match-case position, a local pattern binder index maps
to the corresponding row index in the flattened descriptor list and to its
counter-relative offset. -/
theorem matchCaseBinderOffsets_case_local_index
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (caseIndex patternLength indexBase offsetBase localIndex : Nat)
    (caseCount : (matchCaseBinderCounts sources).get? caseIndex = some patternLength)
    (indexBaseEvidence : (matchCaseBinderIndexBases sources).get? caseIndex =
      some indexBase)
    (offsetBaseEvidence : (matchCaseBinderOffsetBases sources).get? caseIndex =
      some offsetBase)
    (localBound : localIndex < patternLength) :
    (matchCaseBinderOffsets sources).get? (indexBase + localIndex) =
      some (offsetBase + localIndex) := by
  induction sources generalizing caseIndex patternLength indexBase offsetBase localIndex with
  | nil => simp [matchCaseBinderCounts] at caseCount
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      cases caseIndex with
      | zero =>
          simp [matchCaseBinderCounts] at caseCount
          omega
      | succ caseIndex =>
          simp only [matchCaseBinderCounts, matchCaseBinderIndexBases,
            matchCaseBinderOffsetBases, List.get?_cons_succ] at caseCount indexBaseEvidence offsetBaseEvidence
          cases tailIndexResult : (matchCaseBinderIndexBases tailSources).get? caseIndex with
          | none => simp [tailIndexResult] at indexBaseEvidence
          | some tailIndexValue =>
              simp [tailIndexResult] at indexBaseEvidence
              have indexEq : tailIndexValue = indexBase := indexBaseEvidence
              cases tailOffsetResult : (matchCaseBinderOffsetBases tailSources).get? caseIndex with
              | none => simp [tailOffsetResult] at offsetBaseEvidence
              | some tailOffsetValue =>
                  simp [tailOffsetResult] at offsetBaseEvidence
                  have offsetEq : tailOffsetValue + bodyAdvance = offsetBase :=
                    offsetBaseEvidence
                  have tailResult := ih caseIndex patternLength tailIndexValue tailOffsetValue
                    localIndex caseCount tailIndexResult tailOffsetResult localBound
                  have outer := matchCaseBinderOffsets_emptyPattern_get?
                    (body := body) (tail := tail) (bodyAdvance := bodyAdvance)
                    (tailAdvance := tailAdvance) (bodyProfile := bodyProfile)
                    (tailSources := tailSources) (tailIndexValue + localIndex)
                  rw [← indexEq]
                  rw [outer, tailResult, ← offsetEq]
                  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      cases caseIndex with
      | zero =>
          have countEq : parameters.length = patternLength :=
            Option.some.inj (by simpa [matchCaseBinderCounts] using caseCount)
          have indexEq : indexBase = 0 := by
            have h := Option.some.inj (by
              simpa [matchCaseBinderIndexBases] using indexBaseEvidence)
            omega
          have offsetEq : offsetBase = 0 := by
            have h := Option.some.inj (by
              simpa [matchCaseBinderOffsetBases] using offsetBaseEvidence)
            omega
          subst indexBase
          subst offsetBase
          have localBound' : localIndex < parameters.length := by omega
          simp only [matchCaseBinderOffsets, Nat.zero_add]
          rw [List.get?_append (by
            simpa [sequentialBinderOffsets_length] using localBound')]
          simpa [Nat.zero_add] using
            sequentialBinderOffsets_get? parameters.length localIndex localBound'
      | succ caseIndex =>
          simp only [matchCaseBinderCounts, matchCaseBinderIndexBases,
            matchCaseBinderOffsetBases, List.get?_cons_succ] at caseCount indexBaseEvidence offsetBaseEvidence
          cases tailIndexResult : (matchCaseBinderIndexBases tailSources).get? caseIndex with
          | none => simp [tailIndexResult] at indexBaseEvidence
          | some tailIndexValue =>
              simp [tailIndexResult] at indexBaseEvidence
              have indexEq : tailIndexValue + parameters.length = indexBase :=
                indexBaseEvidence
              cases tailOffsetResult : (matchCaseBinderOffsetBases tailSources).get? caseIndex with
              | none => simp [tailOffsetResult] at offsetBaseEvidence
              | some tailOffsetValue =>
                  simp [tailOffsetResult] at offsetBaseEvidence
                  have offsetEq : tailOffsetValue + parameters.length + bodyAdvance =
                      offsetBase := offsetBaseEvidence
                  have tailResult := ih caseIndex patternLength tailIndexValue tailOffsetValue
                    localIndex caseCount tailIndexResult tailOffsetResult localBound
                  have outer := matchCaseBinderOffsets_boundPattern_get?_tail
                    (constructor := constructor) (parameters := parameters) (body := body)
                    (tail := tail) (bodyAdvance := bodyAdvance)
                    (tailAdvance := tailAdvance) (bodyProfile := bodyProfile)
                    (tailSources := tailSources) (tailIndexValue + localIndex)
                  have indexArith : indexBase + localIndex =
                      parameters.length + (tailIndexValue + localIndex) := by
                    rw [← indexEq]
                    omega
                  rw [indexArith, outer, tailResult, ← offsetEq]
                  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem matchCaseBinderOffsets_tokenSchedule {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance) (fresh : Nat) :
    sources.tokenSchedule fresh =
      (matchCaseBinderOffsets sources).map (instantiateGeneratedToken fresh) := by
  induction sources generalizing fresh with
  | nil => rfl
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      simp [NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources.tokenSchedule,
        matchCaseBinderOffsets, ih, shiftedGeneratedTokenMap]
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      simp only [NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources.tokenSchedule,
        matchCaseBinderOffsets, List.map_append]
      rw [counterTokens_eq_relativeOffsets]
      rw [ih (fresh + parameters.length + bodyAdvance)]
      rw [Nat.add_assoc fresh parameters.length bodyAdvance]
      rw [shiftedGeneratedTokenMap fresh (parameters.length + bodyAdvance)]
      simp [Nat.add_assoc]

theorem bindingAdvanceTotal_replicate_zero (count : Nat) :
    NLisp.CMacroCopy.bindingAdvanceTotal (List.replicate count 0) = count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp [List.replicate, NLisp.CMacroCopy.bindingAdvanceTotal, ih]
      omega

theorem sequentialBinderOffsets_lt_count (count : Nat) (offset : Nat)
    (member : offset ∈ sequentialBinderOffsets count) : offset < count := by
  have totalEq := bindingAdvanceTotal_replicate_zero count
  have bound := relativeBindingOffsets_lt_total (List.replicate count 0) offset member
  simpa [sequentialBinderOffsets, totalEq] using bound

theorem matchCaseBinderOffsets_distinct {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance) :
    PairwiseDistinct (matchCaseBinderOffsets sources) := by
  induction sources with
  | nil => exact PairwiseDistinct.nil
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      simpa [matchCaseBinderOffsets] using ih.map
        (fun offset => offset + bodyAdvance) (by
          intro left right same
          dsimp at same
          omega)
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      have prefixDistinct := relativeBindingOffsets_nodup (List.replicate parameters.length 0)
      have tailDistinct := ih.map
        (fun offset => offset + parameters.length + bodyAdvance) (by
          intro left right same
          dsimp at same
          omega)
      apply PairwiseDistinct.append prefixDistinct tailDistinct
      intro first firstMember second secondMember
      have firstBound := sequentialBinderOffsets_lt_count parameters.length first firstMember
      simp only [List.mem_map] at secondMember
      obtain ⟨tailOffset, _, secondEq⟩ := secondMember
      omega

theorem matchCaseBinderOffsets_lt_total {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (offset : Nat) (member : offset ∈ matchCaseBinderOffsets sources) : offset < advance := by
  induction sources generalizing offset with
  | nil => simp [matchCaseBinderOffsets] at member
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      simp only [matchCaseBinderOffsets, List.mem_map] at member
      obtain ⟨tailOffset, tailMember, rfl⟩ := member
      have tailBound := ih tailOffset tailMember
      omega
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      simp only [matchCaseBinderOffsets] at member
      have appendMember :=
        (NLisp.MacroContractPreservation.list_mem_append_iff offset _ _).mp member
      rcases appendMember with prefixMember | tailMember
      · have prefixBound := sequentialBinderOffsets_lt_count parameters.length offset prefixMember
        omega
      · simp only [List.mem_map] at tailMember
        obtain ⟨tailOffset, tailMember, rfl⟩ := tailMember
        have tailBound := ih tailOffset tailMember
        omega

structure CheckedMatchCaseSchedule (macros : List String)
    (holes : NLisp.CMacroCopy.Holes) (cases : List NLisp.CMacroCopy.Tree) where
  totalAdvance : Nat
  sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
    macros holes cases totalAdvance

def CheckedMatchCaseSchedule.offsets {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases) : List Nat :=
  matchCaseBinderOffsets checked.sources

def deriveMatchCaseSchedule (macros : List String)
    (holes : NLisp.CMacroCopy.Holes) (cases : List NLisp.CMacroCopy.Tree) :
    Option (CheckedMatchCaseSchedule macros holes cases) :=
  match NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
      macros holes cases with
  | none => none
  | some ⟨advance, sources⟩ => some ⟨advance, sources⟩

theorem CheckedMatchCaseSchedule.offsets_lt_total {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases) (offset : Nat)
    (member : offset ∈ checked.offsets) : offset < checked.totalAdvance :=
  matchCaseBinderOffsets_lt_total checked.sources offset member

theorem CheckedMatchCaseSchedule.offsets_distinct {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases) :
    PairwiseDistinct checked.offsets :=
  matchCaseBinderOffsets_distinct checked.sources

/-- Counter-relative generated-binder evidence shared by let and match
profiles. `offsets` are unique and lie within the copier's consumed interval. -/
structure GeneratedOffsetProfile where
  offsets : List Nat
  totalAdvance : Nat
  distinct : PairwiseDistinct offsets
  bounded : ∀ offset, offset ∈ offsets → offset < totalAdvance

/-- Binder information whose extraction depends on the syntax/type analysis.
The copier profile supplies the relative offset; this record supplies the
remaining descriptor fields without guessing them from a token spelling. -/
structure GeneratedBindingMetadata where
  name : String
  type : NLisp.TypedExpansion.Ty
  scopePath : List Nat

/-- A typed de Bruijn occurrence determines the type of the metadata row at
its corresponding ordered name-environment position. Lexical visibility is
kept as a separate premise because the typed calculus records context types
but not source-level scope paths. -/
theorem typedNameEntryMetadataAtVar
    (occurrence : TypedVariableOccurrence)
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (metadata : List GeneratedBindingMetadata)
    (contextsMatch : entries.map (fun entry => interpret entry.typeTag) =
      occurrence.context)
    (metadataAtIndex : ∀ (index : Nat) (entry : NLisp.CNameResolution.Entry),
      entries.get? index = some entry →
      ∃ item, metadata.get? index = some item ∧
        item.type = interpret entry.typeTag ∧
        ScopePathPrefix item.scopePath occurrence.path) :
    ∃ entry item,
      entries.get? occurrence.value.index = some entry ∧
      metadata.get? occurrence.value.index = some item ∧
      item.type = occurrence.type ∧
      ScopePathPrefix item.scopePath occurrence.path := by
  obtain ⟨entry, entryAtIndex, entryType⟩ :=
    typedNameEntryAtVar interpret occurrence.value entries contextsMatch
  obtain ⟨item, itemAtIndex, metadataType, visible⟩ :=
    metadataAtIndex occurrence.value.index entry entryAtIndex
  exact ⟨entry, item, entryAtIndex, itemAtIndex, metadataType.trans entryType,
    visible⟩

/-- Extract spelling and declared type from the fixed-arity typed-let binder
shape `((name Type) initializer)`. The lexical scope path is supplied by the
syntax traversal; this helper does not guess a path from names. -/
def extractLetBindingMetadata (scopePath : List Nat) :
    List NLisp.CMacroCopy.Tree → Option (List GeneratedBindingMetadata)
  | [] => some []
  | .list [.list [.atom name, bindingType], _initializer] :: tail => do
      let type ← NLisp.MacroContractPreservation.readType bindingType
      let rest ← extractLetBindingMetadata scopePath tail
      pure (⟨name.name, type, scopePath⟩ :: rest)
  | _ => none

def matchPatternBinderName? : NLisp.CMacroCopy.Tree → Option String
  | .atom atom => some atom.name
  | _ => none

/-- Extract binder spellings in copier order from the fixed match-case grammar
`((Constructor binder*) body)`. Empty patterns introduce no names. This
extractor deliberately rejects nested/non-atomic parameter forms outside the
copier profile's atomic binder rows. -/
def extractMatchCaseBinderNames : List NLisp.CMacroCopy.Tree → Option (List String)
  | [] => some []
  | .list [.list [], _body] :: tail => extractMatchCaseBinderNames tail
  | .list [.list (constructor :: parameters), _body] :: tail => do
      let names ← parameters.mapM matchPatternBinderName?
      let rest ← extractMatchCaseBinderNames tail
      pure (names ++ rest)
  | _ => none

def pairGeneratedBindingMetadata (scopePath : List Nat) :
    List String → List NLisp.TypedExpansion.Ty → Option (List GeneratedBindingMetadata)
  | [], [] => some []
  | name :: names, type :: types => do
      let rest ← pairGeneratedBindingMetadata scopePath names types
      pure (⟨name, type, scopePath⟩ :: rest)
  | _, _ => none

theorem listMapM_length_of_some {α β : Type} (f : α → Option β)
    (inputs : List α) (outputs : List β)
    (mapped : inputs.mapM f = some outputs) : outputs.length = inputs.length := by
  induction inputs generalizing outputs with
  | nil => simp [List.mapM] at mapped; cases mapped; rfl
  | cons head tail ih =>
      simp only [List.mapM_cons] at mapped
      cases headResult : f head with
      | none => simp [headResult] at mapped
      | some value =>
          cases tailResult : tail.mapM f with
          | none => simp [headResult, tailResult] at mapped
          | some rest =>
              simp [headResult, tailResult] at mapped
              cases mapped
              simp [ih rest tailResult]

theorem pairGeneratedBindingMetadata_length (scopePath : List Nat)
    (names : List String) (types : List NLisp.TypedExpansion.Ty)
    (metadata : List GeneratedBindingMetadata)
    (paired : pairGeneratedBindingMetadata scopePath names types = some metadata) :
    metadata.length = names.length ∧ metadata.length = types.length := by
  induction names generalizing types metadata with
  | nil =>
      cases types with
      | nil => simp [pairGeneratedBindingMetadata] at paired; cases paired; simp
      | cons type rest => simp [pairGeneratedBindingMetadata] at paired
  | cons name rest ih =>
      cases types with
      | nil => simp [pairGeneratedBindingMetadata] at paired
      | cons type typeRest =>
          simp only [pairGeneratedBindingMetadata] at paired
          cases tailResult : pairGeneratedBindingMetadata scopePath rest typeRest with
          | none => simp [tailResult] at paired
          | some tailMetadata =>
              simp [tailResult] at paired
              cases paired
              obtain ⟨namesLength, typesLength⟩ := ih typeRest tailMetadata tailResult
              simp only [List.length_cons]
              omega

theorem pairGeneratedBindingMetadata_names (scopePath : List Nat)
    (names : List String) (types : List NLisp.TypedExpansion.Ty)
    (metadata : List GeneratedBindingMetadata)
    (paired : pairGeneratedBindingMetadata scopePath names types = some metadata) :
    metadata.map GeneratedBindingMetadata.name = names := by
  induction names generalizing types metadata with
  | nil =>
      cases types with
      | nil =>
          simp [pairGeneratedBindingMetadata] at paired
          cases paired
          rfl
      | cons type rest => simp [pairGeneratedBindingMetadata] at paired
  | cons name tail ih =>
      cases types with
      | nil => simp [pairGeneratedBindingMetadata] at paired
      | cons type typeTail =>
          simp only [pairGeneratedBindingMetadata] at paired
          cases tailResult : pairGeneratedBindingMetadata scopePath tail typeTail with
          | none => simp [tailResult] at paired
          | some tailMetadata =>
              simp [tailResult] at paired
              cases paired
              simp only [List.map_cons, GeneratedBindingMetadata.name]
              exact congrArg (List.cons name) (ih typeTail tailMetadata tailResult)

/-- Types for the binder rows in the typed calculus' built-in list/option
match cases. Other constructors require an explicit type environment and are
rejected instead of assigned guessed types. -/
def typedPatternBinderTypes? (scrutineeType : NLisp.TypedExpansion.Ty)
    (constructor : NLisp.CMacroCopy.Tree) (binderCount : Nat) :
    Option (List NLisp.TypedExpansion.Ty) :=
  match constructor, scrutineeType with
  | .atom atom, .list element =>
      if atom.name = "Cons" && binderCount = 2 then
        some [element, .list element]
      else none
  | .atom atom, .option element =>
      if atom.name = "Some" && binderCount = 1 then some [element]
      else none
  | _, _ => none

theorem typedPatternBinderTypes_length
    (scrutineeType : NLisp.TypedExpansion.Ty) (constructor : NLisp.CMacroCopy.Tree)
    (binderCount : Nat) (types : List NLisp.TypedExpansion.Ty)
    (typed : typedPatternBinderTypes? scrutineeType constructor binderCount = some types) :
    types.length = binderCount := by
  cases constructor with
  | atom atom =>
      cases scrutineeType with
      | list element =>
          simp only [typedPatternBinderTypes?] at typed
          split at typed
          · cases typed
            simp at *
            omega
          · simp at typed
      | option element =>
          simp only [typedPatternBinderTypes?] at typed
          split at typed
          · cases typed
            simp at *
            omega
          · simp at typed
      | boolean | integer | unit | floating | string | character | fn _ _ =>
          simp [typedPatternBinderTypes?] at typed
  | list children => cases scrutineeType <;> simp [typedPatternBinderTypes?] at typed

def extractTypedMatchCaseMetadataAux (scrutineeType : NLisp.TypedExpansion.Ty)
    (scopePath : List Nat) : Nat → List NLisp.CMacroCopy.Tree →
      Option (List GeneratedBindingMetadata)
  | _, [] => some []
  | caseIndex, .list [.list [], _body] :: tail =>
      extractTypedMatchCaseMetadataAux scrutineeType scopePath (caseIndex + 1) tail
  | caseIndex, .list [.list (constructor :: parameters), _body] :: tail => do
      let names ← parameters.mapM matchPatternBinderName?
      let types ← typedPatternBinderTypes? scrutineeType constructor parameters.length
      let current ← pairGeneratedBindingMetadata (scopePath ++ [caseIndex]) names types
      let rest ← extractTypedMatchCaseMetadataAux scrutineeType scopePath (caseIndex + 1) tail
      pure (current ++ rest)
  | _, _ => none

/-- Extract name/type metadata for the typed calculus' `Cons` and `Some`
pattern binders. Each case receives a path tag appended to the caller's
lexical path, keeping same-spelled binders in different branches separate. -/
def extractTypedMatchCaseMetadata (scrutineeType : NLisp.TypedExpansion.Ty)
    (scopePath : List Nat) (cases : List NLisp.CMacroCopy.Tree) :
    Option (List GeneratedBindingMetadata) :=
  extractTypedMatchCaseMetadataAux scrutineeType scopePath 0 cases

def extractTypedMatchMetadataFromSources {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} (scrutineeType : NLisp.TypedExpansion.Ty)
    (scopePath : List Nat) : {cases : List NLisp.CMacroCopy.Tree} → {advance : Nat} →
      NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
        macros holes cases advance → Nat → Option (List GeneratedBindingMetadata)
  | _, _, .nil, _ => some []
  | _, _, .emptyPattern _ _ _ _ _ tailSources, caseIndex =>
      extractTypedMatchMetadataFromSources scrutineeType scopePath tailSources
        (caseIndex + 1)
  | _, _, .boundPattern constructor parameters _ _ _ _ _ tailSources, caseIndex => do
      let names ← parameters.mapM matchPatternBinderName?
      let types ← typedPatternBinderTypes? scrutineeType constructor parameters.length
      let current ← pairGeneratedBindingMetadata (scopePath ++ [caseIndex]) names types
      let rest ← extractTypedMatchMetadataFromSources scrutineeType scopePath tailSources
        (caseIndex + 1)
      pure (current ++ rest)

def extractTypedMatchBinderNamesFromSources {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} :
    {cases : List NLisp.CMacroCopy.Tree} → {advance : Nat} →
      NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
        macros holes cases advance → Nat → Option (List String)
  | _, _, .nil, _ => some []
  | _, _, .emptyPattern _ _ _ _ _ tailSources, caseIndex =>
      extractTypedMatchBinderNamesFromSources tailSources (caseIndex + 1)
  | _, _, .boundPattern _ parameters _ _ _ _ _ tailSources, caseIndex => do
      let names ← parameters.mapM matchPatternBinderName?
      let rest ← extractTypedMatchBinderNamesFromSources tailSources (caseIndex + 1)
      pure (names ++ rest)

/-- Binder-name row for one case in a checked match schedule, indexed from
zero independently of the metadata extractor's lexical case tag. -/
def extractTypedMatchCaseBinderNamesFromSources {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} :
    {cases : List NLisp.CMacroCopy.Tree} → {advance : Nat} →
      NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
        macros holes cases advance → Nat → Option (List String)
  | _, _, .nil, _ => none
  | _, _, .emptyPattern _ _ _ _ _ _, 0 => some []
  | _, _, .emptyPattern _ _ _ _ _ tailSources, caseIndex + 1 =>
      extractTypedMatchCaseBinderNamesFromSources tailSources caseIndex
  | _, _, .boundPattern _ parameters _ _ _ _ _ _, 0 =>
      parameters.mapM matchPatternBinderName?
  | _, _, .boundPattern _ _ _ _ _ _ _ tailSources, caseIndex + 1 =>
      extractTypedMatchCaseBinderNamesFromSources tailSources caseIndex

/-- On an atom-only pattern row, the match metadata binder-name decoder and
the production pattern-name decoder return the same ordered names. -/
theorem patternNames_eq_matchPatternBinderNames
    (trees : List NLisp.CMacroCopy.Tree) :
    NLisp.CMacroCopy.patternNames trees = trees.mapM matchPatternBinderName? := by
  induction trees with
  | nil => rfl
  | cons tree tail ih =>
      cases tree <;> simp [NLisp.CMacroCopy.patternNames, matchPatternBinderName?, ih]

theorem patternNames_success_matchPatternBinderNames {trees : List NLisp.CMacroCopy.Tree}
    {names : List String}
    (accepted : NLisp.CMacroCopy.patternNames trees = some names) :
    trees.mapM matchPatternBinderName? = some names := by
  rw [← patternNames_eq_matchPatternBinderNames trees]
  exact accepted

theorem matchPatternBinderNames_success_patternNames
    {trees : List NLisp.CMacroCopy.Tree} {names : List String}
    (accepted : trees.mapM matchPatternBinderName? = some names) :
    NLisp.CMacroCopy.patternNames trees = some names := by
  rw [patternNames_eq_matchPatternBinderNames trees]
  exact accepted

/-- A case row exposed by the checked recursive profile has exactly the
ordered binder names reported by `patternNames` on its parameter tail. This
aligns the copier's extracted atom list with the type metadata schedule. -/
theorem extractTypedMatchCaseBinderNames_case_row {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (caseIndex : Nat) (names : List String)
    (extracted : extractTypedMatchCaseBinderNamesFromSources sources caseIndex =
      some names) :
    ∃ (pattern : List NLisp.CMacroCopy.Tree) (body : NLisp.CMacroCopy.Tree),
      cases.get? caseIndex = some (.list [.list pattern, body]) ∧
      NLisp.CMacroCopy.patternNames (pattern.drop 1) = some names := by
  induction sources generalizing caseIndex names with
  | nil => simp [extractTypedMatchCaseBinderNamesFromSources] at extracted
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      cases caseIndex with
      | zero =>
          simp only [extractTypedMatchCaseBinderNamesFromSources] at extracted
          cases extracted
          exact ⟨[], body, by simp, by simp [NLisp.CMacroCopy.patternNames]⟩
      | succ index =>
          simp only [extractTypedMatchCaseBinderNamesFromSources] at extracted
          obtain ⟨pattern, tailBody, rowAt, namesAt⟩ := ih index names extracted
          exact ⟨pattern, tailBody, by simpa using rowAt, namesAt⟩
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance
      bodyProfile tailSources ih =>
      cases caseIndex with
      | zero =>
          cases decoded : parameters.mapM matchPatternBinderName? with
          | none => simp [extractTypedMatchCaseBinderNamesFromSources, decoded] at extracted
          | some rowNames =>
              have namesEq : rowNames = names := by
                simpa [extractTypedMatchCaseBinderNamesFromSources, decoded] using extracted
              have patternNamesAccepted :
                  NLisp.CMacroCopy.patternNames parameters = some rowNames :=
                matchPatternBinderNames_success_patternNames decoded
              subst names
              exact ⟨constructor :: parameters, body, by simp,
                by simpa using patternNamesAccepted⟩
      | succ index =>
          have tailExtracted :
              extractTypedMatchCaseBinderNamesFromSources tailSources index =
                some names := by
            simpa [extractTypedMatchCaseBinderNamesFromSources] using extracted
          obtain ⟨pattern, tailBody, rowAt, namesAt⟩ := ih index names tailExtracted
          exact ⟨pattern, tailBody, by simpa using rowAt, namesAt⟩

theorem extractTypedMatchMetadataFromSources_names {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (caseIndex : Nat) (metadata : List GeneratedBindingMetadata)
    (names : List String)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      sources caseIndex = some metadata)
    (namesExtracted : extractTypedMatchBinderNamesFromSources sources caseIndex =
      some names) :
    metadata.map GeneratedBindingMetadata.name = names := by
  induction sources generalizing caseIndex metadata names with
  | nil =>
      simp [extractTypedMatchMetadataFromSources,
        extractTypedMatchBinderNamesFromSources] at extracted namesExtracted
      cases extracted
      cases namesExtracted
      rfl
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      exact ih (caseIndex + 1) metadata names extracted namesExtracted
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      simp only [extractTypedMatchMetadataFromSources,
        extractTypedMatchBinderNamesFromSources] at extracted namesExtracted
      cases binderNamesResult : parameters.mapM matchPatternBinderName? with
      | none => simp [binderNamesResult] at extracted namesExtracted
      | some binderNames =>
        cases typesResult : typedPatternBinderTypes? scrutineeType constructor parameters.length with
        | none => simp [binderNamesResult, typesResult] at extracted
        | some types =>
          cases currentResult : pairGeneratedBindingMetadata
              (scopePath ++ [caseIndex]) binderNames types with
          | none => simp [binderNamesResult, typesResult, currentResult] at extracted
          | some current =>
            cases restMetadataResult : extractTypedMatchMetadataFromSources
                scrutineeType scopePath tailSources (caseIndex + 1) with
            | none => simp [binderNamesResult, typesResult, currentResult,
                restMetadataResult] at extracted
            | some restMetadata =>
              cases restNamesResult : extractTypedMatchBinderNamesFromSources
                  tailSources (caseIndex + 1) with
              | none => simp [binderNamesResult, restNamesResult] at namesExtracted
              | some restNames =>
                simp [binderNamesResult, typesResult, currentResult,
                  restMetadataResult] at extracted
                simp [binderNamesResult, restNamesResult] at namesExtracted
                cases extracted
                cases namesExtracted
                have currentNames := pairGeneratedBindingMetadata_names
                  (scopePath ++ [caseIndex]) binderNames types current currentResult
                have restNamesEq := ih (caseIndex + 1) restMetadata restNames
                  restMetadataResult restNamesResult
                simp [currentNames, restNamesEq]

/-- A binder name selected within one checked case occurs at that case's
flattened descriptor-list index in the source-driven name projection. -/
theorem extractTypedMatchBinderNamesFromSources_get?_case
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (startCase caseIndex indexBase localIndex : Nat)
    (names localNames : List String)
    (allExtracted : extractTypedMatchBinderNamesFromSources sources startCase =
      some names)
    (caseExtracted : extractTypedMatchCaseBinderNamesFromSources sources caseIndex =
      some localNames)
    (baseEvidence : (matchCaseBinderIndexBases sources).get? caseIndex =
      some indexBase)
    (localBound : localIndex < localNames.length) :
    names.get? (indexBase + localIndex) = localNames.get? localIndex := by
  induction sources generalizing startCase caseIndex indexBase names localNames localIndex with
  | nil => simp [extractTypedMatchCaseBinderNamesFromSources] at caseExtracted
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      cases caseIndex with
      | zero =>
          simp [extractTypedMatchCaseBinderNamesFromSources] at caseExtracted
          subst localNames
          have impossible : False := by
            have h : localIndex < 0 := by simpa using localBound
            exact (Nat.not_lt_zero localIndex) h
          exact impossible.elim
      | succ caseIndex =>
          simp only [extractTypedMatchBinderNamesFromSources,
            extractTypedMatchCaseBinderNamesFromSources,
            matchCaseBinderIndexBases, List.get?_cons_succ] at allExtracted caseExtracted baseEvidence
          exact ih (startCase + 1) caseIndex indexBase localIndex names localNames
            allExtracted caseExtracted baseEvidence localBound
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      cases caseIndex with
      | zero =>
          cases rowNamesResult : parameters.mapM matchPatternBinderName? with
          | none => simp [extractTypedMatchCaseBinderNamesFromSources,
              rowNamesResult] at caseExtracted allExtracted
          | some rowNames =>
              have localNamesEq : localNames = rowNames := by
                have h := Option.some.inj (by
                  simpa [extractTypedMatchCaseBinderNamesFromSources, rowNamesResult]
                    using caseExtracted)
                exact h.symm
              have baseEq : indexBase = 0 := by
                have h := Option.some.inj (by
                  simpa [matchCaseBinderIndexBases] using baseEvidence)
                omega
              have localBound' : localIndex < rowNames.length := by
                rw [← localNamesEq]
                exact localBound
              cases restNamesResult :
                  extractTypedMatchBinderNamesFromSources tailSources (startCase + 1) with
              | none => simp [extractTypedMatchBinderNamesFromSources,
                  rowNamesResult, restNamesResult] at allExtracted
              | some restNames =>
                  have allNamesEq : names = rowNames ++ restNames := by
                    have h := allExtracted
                    simp [extractTypedMatchBinderNamesFromSources,
                      rowNamesResult, restNamesResult] at h
                    exact h.symm
                  rw [allNamesEq, baseEq, localNamesEq]
                  rw [List.get?_append (by simpa using localBound')]
                  simp [Nat.zero_add]
      | succ caseIndex =>
          cases rowNamesResult : parameters.mapM matchPatternBinderName? with
          | none =>
              simp [extractTypedMatchCaseBinderNamesFromSources, rowNamesResult] at caseExtracted
              simp [extractTypedMatchBinderNamesFromSources, rowNamesResult] at allExtracted
          | some rowNames =>
              simp only [extractTypedMatchBinderNamesFromSources,
                extractTypedMatchCaseBinderNamesFromSources,
                matchCaseBinderIndexBases, List.get?_cons_succ] at allExtracted caseExtracted baseEvidence
              cases tailBaseResult : (matchCaseBinderIndexBases tailSources).get?
                  caseIndex with
              | none => simp [tailBaseResult] at baseEvidence
              | some tailBase =>
                  simp [tailBaseResult] at baseEvidence
                  have baseEq : tailBase + parameters.length = indexBase :=
                    baseEvidence
                  cases restNamesResult :
                      extractTypedMatchBinderNamesFromSources tailSources
                        (startCase + 1) with
                  | none => simp [rowNamesResult, restNamesResult] at allExtracted
                  | some restNames =>
                      have allNamesEq : names = rowNames ++ restNames := by
                        have h := allExtracted
                        simp [extractTypedMatchBinderNamesFromSources,
                          rowNamesResult, restNamesResult] at h
                        exact h.symm
                      have tailResult := ih (startCase + 1) caseIndex tailBase
                        localIndex restNames localNames restNamesResult caseExtracted
                        tailBaseResult localBound
                      have globalIndexEq : indexBase + localIndex =
                          parameters.length + (tailBase + localIndex) := by
                        rw [← baseEq]
                        omega
                      rw [allNamesEq, globalIndexEq]
                      rw [List.get?_append_right (by
                        rw [← listMapM_length_of_some
                          matchPatternBinderName? parameters rowNames rowNamesResult]
                        omega)]
                      rw [listMapM_length_of_some
                        matchPatternBinderName? parameters rowNames rowNamesResult]
                      simp [Nat.add_sub_cancel_left]
                      exact tailResult

/-- The type-metadata projection retains the source spelling at the same
case-local position, once the checked typed extraction succeeds. -/
theorem extractTypedMatchMetadataFromSources_get?_case_name
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (startCase caseIndex indexBase localIndex : Nat)
    (metadata : List GeneratedBindingMetadata) (names localNames : List String)
    (metadataExtracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      sources startCase = some metadata)
    (namesExtracted : extractTypedMatchBinderNamesFromSources sources startCase =
      some names)
    (caseExtracted : extractTypedMatchCaseBinderNamesFromSources sources caseIndex =
      some localNames)
    (baseEvidence : (matchCaseBinderIndexBases sources).get? caseIndex =
      some indexBase)
    (localBound : localIndex < localNames.length) :
    (metadata.get? (indexBase + localIndex)).map GeneratedBindingMetadata.name =
      localNames.get? localIndex := by
  have metadataNames := extractTypedMatchMetadataFromSources_names sources
    scrutineeType scopePath startCase metadata names metadataExtracted namesExtracted
  have selectedName := extractTypedMatchBinderNamesFromSources_get?_case
    sources startCase caseIndex indexBase localIndex names localNames
    namesExtracted caseExtracted baseEvidence localBound
  calc
    (metadata.get? (indexBase + localIndex)).map GeneratedBindingMetadata.name =
        (metadata.map GeneratedBindingMetadata.name).get? (indexBase + localIndex) := by
          rw [List.get?_map]
    _ = names.get? (indexBase + localIndex) :=
      congrArg (fun entries => entries.get? (indexBase + localIndex)) metadataNames
    _ = localNames.get? localIndex := selectedName

theorem extractTypedMatchMetadataFromSources_length {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (caseIndex : Nat) (metadata : List GeneratedBindingMetadata)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      sources caseIndex = some metadata) :
    metadata.length = (matchCaseBinderOffsets sources).length := by
  induction sources generalizing caseIndex metadata with
  | nil =>
      simp [extractTypedMatchMetadataFromSources, matchCaseBinderOffsets] at extracted
      cases extracted
      rfl
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      have tailLength := ih (caseIndex + 1) metadata extracted
      simpa [extractTypedMatchMetadataFromSources, matchCaseBinderOffsets] using tailLength
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      simp only [extractTypedMatchMetadataFromSources] at extracted
      cases namesResult : parameters.mapM matchPatternBinderName? with
      | none => simp [namesResult] at extracted
      | some names =>
        cases typesResult : typedPatternBinderTypes? scrutineeType constructor parameters.length with
        | none => simp [namesResult, typesResult] at extracted
        | some types =>
          cases currentResult : pairGeneratedBindingMetadata
              (scopePath ++ [caseIndex]) names types with
          | none => simp [namesResult, typesResult, currentResult] at extracted
          | some current =>
            cases restResult : extractTypedMatchMetadataFromSources scrutineeType scopePath
                tailSources (caseIndex + 1) with
            | none => simp [namesResult, typesResult, currentResult, restResult] at extracted
            | some rest =>
              simp [namesResult, typesResult, currentResult, restResult] at extracted
              cases extracted
              have namesLength := listMapM_length_of_some
                matchPatternBinderName? parameters names namesResult
              have typesLength := typedPatternBinderTypes_length
                scrutineeType constructor parameters.length types typesResult
              have currentLength := pairGeneratedBindingMetadata_length
                (scopePath ++ [caseIndex]) names types current currentResult
              have restLength := ih (caseIndex + 1) rest restResult
              simp [matchCaseBinderOffsets, List.length_append,
                sequentialBinderOffsets_length, namesLength, typesLength,
                currentLength, restLength, relativeBindingOffsets_length]

def materializeGeneratedBindings : List Nat → List GeneratedBindingMetadata →
    Option (List GeneratedBinding)
  | [], [] => some []
  | offset :: offsets, metadata :: rest => do
      let tail ← materializeGeneratedBindings offsets rest
      pure (GeneratedBinding.mk offset metadata.name metadata.type metadata.scopePath :: tail)
  | _, _ => none

theorem materializeGeneratedBindings_offsets (offsets : List Nat)
    (metadata : List GeneratedBindingMetadata) (binders : List GeneratedBinding)
    (materialized : materializeGeneratedBindings offsets metadata = some binders) :
    binders.map GeneratedBinding.offset = offsets := by
  induction offsets generalizing metadata binders with
  | nil =>
      cases metadata with
      | nil => simp [materializeGeneratedBindings] at materialized; cases materialized; rfl
      | cons head tail => simp [materializeGeneratedBindings] at materialized
  | cons offset tail ih =>
      cases metadata with
      | nil => simp [materializeGeneratedBindings] at materialized
      | cons meta rest =>
          simp only [materializeGeneratedBindings] at materialized
          cases tailResult : materializeGeneratedBindings tail rest with
          | none => simp [tailResult] at materialized
          | some tailBinders =>
              simp [tailResult] at materialized
              cases materialized
              simp [ih rest tailBinders tailResult]

theorem materializeGeneratedBindings_metadata (offsets : List Nat)
    (metadata : List GeneratedBindingMetadata) (binders : List GeneratedBinding)
    (materialized : materializeGeneratedBindings offsets metadata = some binders) :
    binders.map (fun binder =>
      GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) = metadata := by
  induction offsets generalizing metadata binders with
  | nil =>
      cases metadata with
      | nil => simp [materializeGeneratedBindings] at materialized; cases materialized; rfl
      | cons head tail => simp [materializeGeneratedBindings] at materialized
  | cons offset tail ih =>
      cases metadata with
      | nil => simp [materializeGeneratedBindings] at materialized
      | cons item rest =>
          simp only [materializeGeneratedBindings] at materialized
          cases tailResult : materializeGeneratedBindings tail rest with
          | none => simp [tailResult] at materialized
          | some tailBinders =>
              simp [tailResult] at materialized
              cases materialized
              simp [ih rest tailBinders tailResult]

/-- Materialization preserves the three parallel columns at every list
position: the generated token offset and the extracted typed descriptor fields
come from the same source entry. This makes index-based binder resolution
usable even when printed names are shadowed. -/
theorem materializeGeneratedBindings_get?_correspondence (offsets : List Nat)
    (metadata : List GeneratedBindingMetadata) (binders : List GeneratedBinding)
    (materialized : materializeGeneratedBindings offsets metadata = some binders)
    (index : Nat) :
    (binders.get? index).map GeneratedBinding.offset = offsets.get? index ∧
    (binders.get? index).map (fun binder =>
      GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) =
        metadata.get? index := by
  have offsetsEq := materializeGeneratedBindings_offsets offsets metadata binders materialized
  have metadataEq := materializeGeneratedBindings_metadata offsets metadata binders materialized
  constructor
  · simpa only [List.get?_map] using
      congrArg (fun entries => entries.get? index) offsetsEq
  · simpa only [List.get?_map] using
      congrArg (fun entries => entries.get? index) metadataEq

theorem materializeGeneratedBindings_complete (offsets : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (sameLength : offsets.length = metadata.length) :
    ∃ binders, materializeGeneratedBindings offsets metadata = some binders := by
  induction offsets generalizing metadata with
  | nil =>
      cases metadata with
      | nil => exact ⟨[], rfl⟩
      | cons head tail => simp at sameLength
  | cons offset tail ih =>
      cases metadata with
      | nil => simp at sameLength
      | cons item rest =>
          simp only [List.length_cons] at sameLength
          have tailLength : tail.length = rest.length := by omega
          obtain ⟨tailBinders, tailResult⟩ := ih rest tailLength
          exact ⟨GeneratedBinding.mk offset item.name item.type item.scopePath :: tailBinders,
            by simp [materializeGeneratedBindings, tailResult]⟩

def materializeFreshProfile (profile : GeneratedOffsetProfile)
    (metadata : List GeneratedBindingMetadata) : Option FreshProfile := do
  let binders ← materializeGeneratedBindings profile.offsets metadata
  pure ⟨profile.totalAdvance, binders⟩

theorem materializeFreshProfile_sound (profile : GeneratedOffsetProfile)
    (metadata : List GeneratedBindingMetadata) (fresh : FreshProfile)
    (materialized : materializeFreshProfile profile metadata = some fresh) :
    fresh.count = profile.totalAdvance ∧
      fresh.binders.map GeneratedBinding.offset = profile.offsets := by
  unfold materializeFreshProfile at materialized
  cases bindersResult : materializeGeneratedBindings profile.offsets metadata with
  | none => simp [bindersResult] at materialized
  | some binders =>
      simp [bindersResult] at materialized
      cases materialized
      exact ⟨rfl, materializeGeneratedBindings_offsets profile.offsets metadata binders
        bindersResult⟩

theorem materializeFreshProfile_metadata (profile : GeneratedOffsetProfile)
    (metadata : List GeneratedBindingMetadata) (fresh : FreshProfile)
    (materialized : materializeFreshProfile profile metadata = some fresh) :
    fresh.binders.map (fun binder =>
      GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) = metadata := by
  unfold materializeFreshProfile at materialized
  cases bindersResult : materializeGeneratedBindings profile.offsets metadata with
  | none => simp [bindersResult] at materialized
  | some binders =>
      simp [bindersResult] at materialized
      cases materialized
      exact materializeGeneratedBindings_metadata profile.offsets metadata binders
        bindersResult

theorem materializeFreshProfile_structurallyWellFormed
    (profile : GeneratedOffsetProfile) (metadata : List GeneratedBindingMetadata)
    (fresh : FreshProfile)
    (materialized : materializeFreshProfile profile metadata = some fresh) :
    fresh.structurallyWellFormedBool = true := by
  obtain ⟨countEq, offsetsEq⟩ :=
    materializeFreshProfile_sound profile metadata fresh materialized
  have offsetsDistinct : distinctKeys GeneratedBinding.offset fresh.binders = true := by
    rw [distinctKeys_map, offsetsEq]
    exact profile.distinct.toDistinctKeys
  have offsetsBounded : fresh.binders.all
      (fun binder => decide (binder.offset < fresh.count)) = true := by
    apply List.all_eq_true.mpr
    intro binder member
    have offsetMember : binder.offset ∈ profile.offsets := by
      rw [← offsetsEq]
      exact List.mem_map.mpr ⟨binder, member, rfl⟩
    have bound := profile.bounded binder.offset offsetMember
    simp [countEq, bound]
  simp [FreshProfile.structurallyWellFormedBool, offsetsDistinct, offsetsBounded]

def BindingInterface.withFreshProfile (interface : BindingInterface)
    (generated : FreshProfile) : BindingInterface :=
  { interface with generated := generated }

def materializeBindingInterface (interface : BindingInterface)
    (profile : GeneratedOffsetProfile) (metadata : List GeneratedBindingMetadata) :
    Option BindingInterface := do
  let generated ← materializeFreshProfile profile metadata
  pure (interface.withFreshProfile generated)

theorem materializeBindingInterface_structure_sound (interface : BindingInterface)
    (profile : GeneratedOffsetProfile) (metadata : List GeneratedBindingMetadata)
    (result : BindingInterface)
    (otherStructureAccepted : interface.nonGeneratedStructureWellFormedBool = true)
    (materialized : materializeBindingInterface interface profile metadata = some result) :
    checkInterfaceStructure result = true := by
  unfold materializeBindingInterface at materialized
  cases freshResult : materializeFreshProfile profile metadata with
  | none => simp [freshResult] at materialized
  | some fresh =>
      simp [freshResult] at materialized
      cases materialized
      have generatedAccepted := materializeFreshProfile_structurallyWellFormed
        profile metadata fresh freshResult
      unfold checkInterfaceStructure
      simp only [BindingInterface.structurallyWellFormedBool,
        BindingInterface.withFreshProfile, generatedAccepted, Bool.and_eq_true]
      exact ⟨otherStructureAccepted, trivial⟩

/-- End-to-end metadata extraction and profile installation for the supported
typed-let binding grammar. The caller supplies the lexical scope path for the
let site; malformed binder/type syntax is rejected with `none`. -/
def materializeLetBindingInterface (interface : BindingInterface)
    (profile : GeneratedOffsetProfile) (scopePath : List Nat)
    (bindings : List NLisp.CMacroCopy.Tree) : Option BindingInterface := do
  let metadata ← extractLetBindingMetadata scopePath bindings
  materializeBindingInterface interface profile metadata

theorem materializeLetBindingInterface_structure_sound (interface : BindingInterface)
    (profile : GeneratedOffsetProfile) (scopePath : List Nat)
    (bindings : List NLisp.CMacroCopy.Tree) (result : BindingInterface)
    (otherStructureAccepted : interface.nonGeneratedStructureWellFormedBool = true)
    (materialized : materializeLetBindingInterface interface profile scopePath bindings =
      some result) : checkInterfaceStructure result = true := by
  unfold materializeLetBindingInterface at materialized
  cases metadataResult : extractLetBindingMetadata scopePath bindings with
  | none => simp [metadataResult] at materialized
  | some metadata =>
      simp [metadataResult] at materialized
      exact materializeBindingInterface_structure_sound interface profile metadata
        result otherStructureAccepted materialized

def materializeTypedMatchBindingInterface (interface : BindingInterface)
    (profile : GeneratedOffsetProfile) (scrutineeType : NLisp.TypedExpansion.Ty)
    (scopePath : List Nat) (cases : List NLisp.CMacroCopy.Tree) :
    Option BindingInterface := do
  let metadata ← extractTypedMatchCaseMetadata scrutineeType scopePath cases
  materializeBindingInterface interface profile metadata

theorem materializeTypedMatchBindingInterface_structure_sound
    (interface : BindingInterface) (profile : GeneratedOffsetProfile)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (cases : List NLisp.CMacroCopy.Tree) (result : BindingInterface)
    (otherStructureAccepted : interface.nonGeneratedStructureWellFormedBool = true)
    (materialized : materializeTypedMatchBindingInterface interface profile
      scrutineeType scopePath cases = some result) :
    checkInterfaceStructure result = true := by
  unfold materializeTypedMatchBindingInterface at materialized
  cases metadataResult : extractTypedMatchCaseMetadata scrutineeType scopePath cases with
  | none => simp [metadataResult] at materialized
  | some metadata =>
      simp [metadataResult] at materialized
      exact materializeBindingInterface_structure_sound interface profile metadata
        result otherStructureAccepted materialized

def CheckedMatchCaseSchedule.offsetProfile {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases) : GeneratedOffsetProfile :=
  ⟨checked.offsets, checked.totalAdvance, checked.offsets_distinct,
    checked.offsets_lt_total⟩

theorem CheckedMatchCaseSchedule.typedMetadata_length {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      checked.sources 0 = some metadata) :
    metadata.length = checked.offsetProfile.offsets.length := by
  have count := extractTypedMatchMetadataFromSources_length checked.sources
    scrutineeType scopePath 0 metadata extracted
  simpa [CheckedMatchCaseSchedule.offsetProfile, CheckedMatchCaseSchedule.offsets,
    matchCaseBinderOffsets] using count

def materializeCheckedMatchBindingInterface (interface : BindingInterface)
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat) :
    Option BindingInterface := do
  let metadata ← extractTypedMatchMetadataFromSources scrutineeType scopePath
    checked.sources 0
  materializeBindingInterface interface checked.offsetProfile metadata

theorem materializeCheckedMatchBindingInterface_complete
    (interface : BindingInterface) {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      checked.sources 0 = some metadata) :
    ∃ result, materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result := by
  have metadataLength := checked.typedMetadata_length
    scrutineeType scopePath metadata extracted
  obtain ⟨binders, bindersResult⟩ := materializeGeneratedBindings_complete
    checked.offsetProfile.offsets metadata (by omega)
  refine ⟨interface.withFreshProfile
    ⟨checked.offsetProfile.totalAdvance, binders⟩, ?_⟩
  simp [materializeCheckedMatchBindingInterface, extracted,
    materializeBindingInterface, materializeFreshProfile, bindersResult,
    BindingInterface.withFreshProfile]

theorem materializeCheckedMatchBindingInterface_structure_sound
    (interface : BindingInterface) {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (result : BindingInterface)
    (otherStructureAccepted : interface.nonGeneratedStructureWellFormedBool = true)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result) :
    checkInterfaceStructure result = true := by
  unfold materializeCheckedMatchBindingInterface at materialized
  cases metadataResult : extractTypedMatchMetadataFromSources scrutineeType scopePath
      checked.sources 0 with
  | none => simp [metadataResult] at materialized
  | some metadata =>
      simp [metadataResult] at materialized
      exact materializeBindingInterface_structure_sound interface checked.offsetProfile
        metadata result otherStructureAccepted materialized

theorem CheckedMatchCaseSchedule.copy_token_offsets {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases outputs : List NLisp.CMacroCopy.Tree}
    {fuel origin fresh final : Nat} {names : NLisp.CMacroCopy.Renames}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (accepted : NLisp.CMacroCopy.copyCasesWithMacros macros fuel origin holes names fresh cases =
      some (outputs, final)) :
    NLisp.CMacroCopy.counterPreservingCaseTokens outputs =
      checked.offsets.map (instantiateGeneratedToken fresh) := by
  calc
    NLisp.CMacroCopy.counterPreservingCaseTokens outputs =
        checked.sources.tokenSchedule fresh :=
      NLisp.MacroContractPreservation.copyCasesWithMacros_profile_tokenSchedule
        macros fuel origin holes names fresh cases outputs final checked.totalAdvance
        checked.sources accepted
    _ = checked.offsets.map (instantiateGeneratedToken fresh) :=
      matchCaseBinderOffsets_tokenSchedule checked.sources fresh

/-- When the supported typed match metadata materializes successfully, its
interface binder offsets correspond in order to the concrete tokens emitted
by the successful C `copyCasesWithMacros` run. -/
theorem materializedCheckedMatch_binders_match_copied_tokens
    (interface result : BindingInterface) {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases outputs : List NLisp.CMacroCopy.Tree}
    {fuel origin fresh final : Nat} {names : NLisp.CMacroCopy.Renames}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      checked.sources 0 = some metadata)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result)
    (copied : NLisp.CMacroCopy.copyCasesWithMacros macros fuel origin holes names fresh cases =
      some (outputs, final)) :
    result.generated.binders.map GeneratedBinding.offset = checked.offsetProfile.offsets ∧
      NLisp.CMacroCopy.counterPreservingCaseTokens outputs =
        result.generated.binders.map
          (fun binder => instantiateGeneratedToken fresh binder.offset) := by
  unfold materializeCheckedMatchBindingInterface at materialized
  rw [extracted] at materialized
  unfold materializeBindingInterface at materialized
  cases generatedResult : materializeFreshProfile checked.offsetProfile metadata with
  | none => simp [generatedResult] at materialized
  | some generated =>
      simp [generatedResult] at materialized
      cases materialized
      have profileFacts := materializeFreshProfile_sound checked.offsetProfile
        metadata generated generatedResult
      refine ⟨profileFacts.2, ?_⟩
      calc
        NLisp.CMacroCopy.counterPreservingCaseTokens outputs =
            checked.offsets.map (instantiateGeneratedToken fresh) :=
          checked.copy_token_offsets copied
        _ = (generated.binders.map GeneratedBinding.offset).map
            (instantiateGeneratedToken fresh) :=
          congrArg (fun offsets => offsets.map (instantiateGeneratedToken fresh))
            profileFacts.2.symm
        _ = generated.binders.map
            (fun binder => instantiateGeneratedToken fresh binder.offset) := by
          simp [Function.comp_def]

/-- Successful typed-match interface materialization retains the extracted
name/type/scope-path metadata in exactly the same order as its generated
offsets. The metadata is extracted from the checked recursive copier sources,
so this does not pair independently supplied syntax with the token profile. -/
theorem materializedCheckedMatch_metadata_matches_extraction
    (interface result : BindingInterface) {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      checked.sources 0 = some metadata)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result) :
    result.generated.binders.map (fun binder =>
      GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) = metadata := by
  unfold materializeCheckedMatchBindingInterface at materialized
  rw [extracted] at materialized
  unfold materializeBindingInterface at materialized
  cases generatedResult : materializeFreshProfile checked.offsetProfile metadata with
  | none => simp [generatedResult] at materialized
  | some generated =>
      simp [generatedResult] at materialized
      cases materialized
      exact materializeFreshProfile_metadata checked.offsetProfile metadata
        generated generatedResult

/-- Combined match correspondence: one checked source walk determines binder
metadata and offsets, and both are related to the token identities emitted by
the actual C match-case copier. -/
theorem materializedCheckedMatch_binders_match_copied_metadata
    (interface result : BindingInterface) {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {cases outputs : List NLisp.CMacroCopy.Tree}
    {fuel origin fresh final : Nat} {names : NLisp.CMacroCopy.Renames}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      checked.sources 0 = some metadata)
    (materialized : materializeCheckedMatchBindingInterface interface checked
      scrutineeType scopePath = some result)
    (copied : NLisp.CMacroCopy.copyCasesWithMacros macros fuel origin holes names fresh cases =
      some (outputs, final)) :
    result.generated.binders.map (fun binder =>
        GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) = metadata ∧
      result.generated.binders.map GeneratedBinding.offset = checked.offsetProfile.offsets ∧
      NLisp.CMacroCopy.counterPreservingCaseTokens outputs =
        result.generated.binders.map
          (fun binder => instantiateGeneratedToken fresh binder.offset) := by
  have metadataFacts := materializedCheckedMatch_metadata_matches_extraction
    interface result checked scrutineeType scopePath metadata extracted materialized
  have tokenFacts := materializedCheckedMatch_binders_match_copied_tokens
    interface result checked scrutineeType scopePath metadata extracted materialized copied
  exact ⟨metadataFacts, tokenFacts.1, tokenFacts.2⟩

theorem advancingBindingTokens_injective_schedule (fresh : Nat)
    (left right : List Nat)
    (tokensEq : NLisp.CMacroCopy.advancingBindingTokens fresh left =
      NLisp.CMacroCopy.advancingBindingTokens fresh right)
    (totalEq : NLisp.CMacroCopy.bindingAdvanceTotal left =
      NLisp.CMacroCopy.bindingAdvanceTotal right) : left = right := by
  induction left generalizing right fresh with
  | nil =>
      cases right with
      | nil => rfl
      | cons advance tail =>
          have lengthEq := congrArg List.length tokensEq
          simp [advancingBindingTokens_length] at lengthEq
  | cons advance tail ih =>
      cases right with
      | nil =>
          have lengthEq := congrArg List.length tokensEq
          simp [advancingBindingTokens_length] at lengthEq
      | cons otherAdvance otherTail =>
          have tailTokensEq :
              NLisp.CMacroCopy.advancingBindingTokens (fresh + 1 + advance) tail =
                NLisp.CMacroCopy.advancingBindingTokens (fresh + 1 + otherAdvance) otherTail :=
            (List.cons.inj tokensEq).2
          cases tail with
          | nil =>
              cases otherTail with
              | nil =>
                  have advanceEq : advance + 1 = otherAdvance + 1 := by
                    simpa [NLisp.CMacroCopy.bindingAdvanceTotal] using totalEq
                  have : advance = otherAdvance := Nat.add_right_cancel advanceEq
                  cases this
                  rfl
              | cons next rest =>
                  simp [NLisp.CMacroCopy.advancingBindingTokens] at tailTokensEq
          | cons next rest =>
              cases otherTail with
              | nil =>
                  simp [NLisp.CMacroCopy.advancingBindingTokens] at tailTokensEq
              | cons otherNext otherRest =>
                  have headEq := (List.cons.inj tailTokensEq).1
                  have countersEq : fresh + 1 + advance + 1 =
                      fresh + 1 + otherAdvance + 1 := by
                    apply freshToken_injective_early
                    simpa [freshToken] using headEq
                  have advanceEq : advance = otherAdvance := by omega
                  subst otherAdvance
                  have tailTotalEq :
                      NLisp.CMacroCopy.bindingAdvanceTotal (next :: rest) =
                        NLisp.CMacroCopy.bindingAdvanceTotal (otherNext :: otherRest) := by
                    have expanded : (advance + 1) +
                        NLisp.CMacroCopy.bindingAdvanceTotal (next :: rest) =
                          (advance + 1) +
                            NLisp.CMacroCopy.bindingAdvanceTotal (otherNext :: otherRest) := by
                      simpa [NLisp.CMacroCopy.bindingAdvanceTotal] using totalEq
                    exact Nat.add_left_cancel expanded
                  have tailsEq := ih (fresh + 1 + advance) (otherNext :: otherRest)
                    tailTokensEq tailTotalEq
                  cases tailsEq
                  rfl

/-- Extract the executable initializer-advance schedule from the existing
recursive let-binding profile evidence. -/
def bindingProfileSchedule {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {bindings : List NLisp.CMacroCopy.Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileBindingSources
      macros holes bindings advance) : List Nat :=
  match sources with
  | .nil => []
  | .cons _ _ _ _ valueAdvance _ _ tailSources =>
      valueAdvance :: bindingProfileSchedule tailSources

theorem bindingAdvanceTotal_positive_of_nonempty_schedule {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    {schedule : List Nat}
    (valid : NLisp.CMacroCopy.CounterAdvancingBindingSchedule macros holes bindings schedule)
    (nonempty : bindings ≠ []) :
    0 < NLisp.CMacroCopy.bindingAdvanceTotal schedule := by
  cases valid with
  | nil => contradiction
  | cons name type value tail advance tailAdvance valueProfile tailProfile =>
      simp [NLisp.CMacroCopy.bindingAdvanceTotal]
      omega

theorem bindingProfileSchedule_valid {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    {advance : Nat} (sources :
      NLisp.MacroContractPreservation.RecursiveMacroCopyProfileBindingSources
        macros holes bindings advance) :
    NLisp.CMacroCopy.CounterAdvancingBindingSchedule macros holes bindings
      (bindingProfileSchedule sources) := by
  induction sources with
  | nil => exact .nil
  | @cons name type value tail valueAdvance tailAdvance valueProfile tailSources tailIH =>
      exact .cons name type value tail valueAdvance valueProfile
        (bindingProfileSchedule tailSources) tailIH

theorem bindingProfileSchedule_total {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    {advance : Nat} (sources :
      NLisp.MacroContractPreservation.RecursiveMacroCopyProfileBindingSources
        macros holes bindings advance) :
    NLisp.CMacroCopy.bindingAdvanceTotal (bindingProfileSchedule sources) = advance := by
  induction sources with
  | nil => rfl
  | @cons _ _ _ _ valueAdvance tailAdvance _ tailSources tailIH =>
      simp [bindingProfileSchedule, NLisp.CMacroCopy.bindingAdvanceTotal, tailIH]

/-- For a recursively derived source schedule, successful C binding copying
emits exactly the binder-token list described by the extracted profile. This
strengthens the existing existential-schedule theorem for this executable
profile representation. -/
theorem copyBindings_profiled_token_sequence
    {macros : List String} {fuel origin : Nat} {holes : NLisp.CMacroCopy.Holes}
    {outside names : NLisp.CMacroCopy.Renames} {fresh : Nat}
    {bindings outputs : List NLisp.CMacroCopy.Tree} {finalNames : NLisp.CMacroCopy.Renames}
    {final advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileBindingSources
      macros holes bindings advance)
    (accepted : NLisp.CMacroCopy.copyBindingsWithMacros macros fuel origin holes outside
      names fresh bindings = some (outputs, finalNames, final)) :
    NLisp.CMacroCopy.bindingTokens outputs =
      NLisp.CMacroCopy.advancingBindingTokens fresh (bindingProfileSchedule sources) := by
  induction sources generalizing fuel origin outside names fresh outputs finalNames final with
  | nil =>
      cases fuel with
      | zero => simp [NLisp.CMacroCopy.copyBindingsWithMacros,
          NLisp.CMacroCopy.operations] at accepted
      | succ fuel =>
          simp only [NLisp.CMacroCopy.copyBindingsWithMacros,
            NLisp.CMacroCopy.operations] at accepted
          have tupleEq := Option.some.inj accepted
          have copiedEmpty : outputs = [] := by
            simpa using (congrArg Prod.fst tupleEq).symm
          subst outputs
          rfl
  | @cons name type value tail valueAdvance tailAdvance valueProfile tailSources ih =>
      cases fuel with
      | zero => simp [NLisp.CMacroCopy.copyBindingsWithMacros,
          NLisp.CMacroCopy.operations] at accepted
      | succ fuel =>
          simp only [NLisp.CMacroCopy.copyBindingsWithMacros,
            NLisp.CMacroCopy.operations] at accepted
          generalize binderResult : NLisp.CMacroCopy.binder holes names fresh name = binderOption
            at accepted
          cases binderOption with
          | none => simp [binderResult] at accepted
          | some binderOutput =>
              rcases binderOutput with ⟨nameCopy, names', next⟩
              generalize valueResult :
                (NLisp.CMacroCopy.operations macros fuel).copy origin holes outside next value =
                  valueOption at accepted
              cases valueOption with
              | none => simp [binderResult, valueResult] at accepted
              | some valueOutput =>
                  rcases valueOutput with ⟨valueCopy, afterValue⟩
                  generalize tailResult :
                    (NLisp.CMacroCopy.operations macros fuel).copyBindings origin holes outside
                      names' afterValue tail = tailOption at accepted
                  cases tailOption with
                  | none => simp [binderResult, valueResult, tailResult] at accepted
                  | some tailOutput =>
                      rcases tailOutput with ⟨tailCopies, endNames, endCounter⟩
                      have acceptedParts := accepted
                      simp [binderResult, valueResult, tailResult] at acceptedParts
                      have copiedShape : outputs =
                        .list [.list [nameCopy, type], valueCopy] :: tailCopies :=
                        acceptedParts.1.symm
                      have binderFacts := NLisp.CMacroCopy.binder_success_counter holes names
                        fresh name nameCopy names' next (by simp [binderResult])
                      rcases binderFacts with ⟨freshAtom, atomShape, nextEq, tokenEq⟩
                      have initCounter := valueProfile fuel origin outside next valueCopy
                        afterValue valueResult
                      have tailTokenSequence := ih (fuel := fuel) (origin := origin)
                        (outside := outside) (names := names') (fresh := afterValue)
                        (outputs := tailCopies) (finalNames := endNames) (final := endCounter) (by
                          change (NLisp.CMacroCopy.operations macros fuel).copyBindings origin
                            holes outside names' afterValue tail =
                            some (tailCopies, endNames, endCounter)
                          exact tailResult)
                      rw [copiedShape]
                      simp [NLisp.CMacroCopy.bindingTokens, atomShape, tokenEq,
                        bindingProfileSchedule, NLisp.CMacroCopy.advancingBindingTokens,
                        initCounter, nextEq, tailTokenSequence]

structure CheckedBindingSchedule (macros : List String)
    (holes : NLisp.CMacroCopy.Holes) (bindings : List NLisp.CMacroCopy.Tree) where
  totalAdvance : Nat
  sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileBindingSources
    macros holes bindings totalAdvance

def CheckedBindingSchedule.schedule {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings) : List Nat :=
  bindingProfileSchedule checked.sources

theorem CheckedBindingSchedule.offsets_distinct {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings) :
    PairwiseDistinct (relativeBindingOffsets checked.schedule) :=
  relativeBindingOffsets_nodup checked.schedule

theorem CheckedBindingSchedule.valid {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings) :
    NLisp.CMacroCopy.CounterAdvancingBindingSchedule macros holes bindings checked.schedule :=
  bindingProfileSchedule_valid checked.sources

theorem CheckedBindingSchedule.total {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings) :
    NLisp.CMacroCopy.bindingAdvanceTotal checked.schedule = checked.totalAdvance :=
  bindingProfileSchedule_total checked.sources

theorem CheckedBindingSchedule.offsets_lt_total {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings) (offset : Nat)
    (member : offset ∈ relativeBindingOffsets checked.schedule) :
    offset < checked.totalAdvance := by
  have bound := relativeBindingOffsets_lt_total checked.schedule offset member
  rw [checked.total] at bound
  exact bound

def CheckedBindingSchedule.offsetProfile {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings) : GeneratedOffsetProfile :=
  ⟨relativeBindingOffsets checked.schedule, checked.totalAdvance,
    checked.offsets_distinct, checked.offsets_lt_total⟩

/-- Build a typed-let interface directly from the checked copier schedule and
the binding syntax. The caller supplies the lexical path of the let site. -/
def materializeCheckedLetBindingInterface (interface : BindingInterface)
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings)
    (scopePath : List Nat) : Option BindingInterface :=
  materializeLetBindingInterface interface checked.offsetProfile scopePath bindings

theorem materializeCheckedLetBindingInterface_structure_sound
    (interface result : BindingInterface) {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings) (scopePath : List Nat)
    (otherStructureAccepted : interface.nonGeneratedStructureWellFormedBool = true)
    (materialized : materializeCheckedLetBindingInterface interface checked scopePath =
      some result) : checkInterfaceStructure result = true := by
  exact materializeLetBindingInterface_structure_sound interface checked.offsetProfile
    scopePath bindings result otherStructureAccepted materialized

theorem CheckedBindingSchedule.copy_token_sequence {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings outputs : List NLisp.CMacroCopy.Tree}
    {fuel origin : Nat} {outside names : NLisp.CMacroCopy.Renames} {fresh : Nat}
    {finalNames : NLisp.CMacroCopy.Renames} {final : Nat}
    (checked : CheckedBindingSchedule macros holes bindings)
    (accepted : NLisp.CMacroCopy.copyBindingsWithMacros macros fuel origin holes outside
      names fresh bindings = some (outputs, finalNames, final)) :
    NLisp.CMacroCopy.bindingTokens outputs =
      NLisp.CMacroCopy.advancingBindingTokens fresh checked.schedule := by
  exact copyBindings_profiled_token_sequence checked.sources accepted

theorem CheckedBindingSchedule.copy_token_offsets {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings outputs : List NLisp.CMacroCopy.Tree}
    {fuel origin : Nat} {outside names : NLisp.CMacroCopy.Renames} {fresh : Nat}
    {finalNames : NLisp.CMacroCopy.Renames} {final : Nat}
    (checked : CheckedBindingSchedule macros holes bindings)
    (accepted : NLisp.CMacroCopy.copyBindingsWithMacros macros fuel origin holes outside
      names fresh bindings = some (outputs, finalNames, final)) :
    NLisp.CMacroCopy.bindingTokens outputs =
      (relativeBindingOffsets checked.schedule).map (instantiateGeneratedToken fresh) := by
  calc
    NLisp.CMacroCopy.bindingTokens outputs =
        NLisp.CMacroCopy.advancingBindingTokens fresh checked.schedule :=
      CheckedBindingSchedule.copy_token_sequence checked accepted
    _ = (relativeBindingOffsets checked.schedule).map (instantiateGeneratedToken fresh) :=
      advancingBindingTokens_eq_relativeOffsets fresh checked.schedule

/-- A successfully materialized typed-let interface preserves the extracted
name/type/scope descriptors in copier order, and each descriptor's generated
offset realizes to the token emitted by the actual C `copyBindingsWithMacros`
run. This joins syntax-derived interface metadata to both copied binders and
the concrete fresh-token schedule. -/
theorem materializedCheckedLet_binders_match_copied_bindings
    (interface result : BindingInterface) {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings outputs : List NLisp.CMacroCopy.Tree}
    {fuel origin fresh final : Nat} {outside names : NLisp.CMacroCopy.Renames}
    {finalNames : NLisp.CMacroCopy.Renames}
    (checked : CheckedBindingSchedule macros holes bindings)
    (scopePath : List Nat) (metadata : List GeneratedBindingMetadata)
    (extracted : extractLetBindingMetadata scopePath bindings = some metadata)
    (materialized : materializeCheckedLetBindingInterface interface checked scopePath =
      some result)
    (copied : NLisp.CMacroCopy.copyBindingsWithMacros macros fuel origin holes outside
      names fresh bindings = some (outputs, finalNames, final)) :
    result.generated.binders.map (fun binder =>
        GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) = metadata ∧
      NLisp.CMacroCopy.bindingTokens outputs = result.generated.binders.map
        (fun binder => instantiateGeneratedToken fresh binder.offset) := by
  unfold materializeCheckedLetBindingInterface at materialized
  unfold materializeLetBindingInterface at materialized
  rw [extracted] at materialized
  unfold materializeBindingInterface at materialized
  cases generatedResult : materializeFreshProfile checked.offsetProfile metadata with
  | none => simp [generatedResult] at materialized
  | some generated =>
      simp [generatedResult] at materialized
      cases materialized
      have metadataFacts := materializeFreshProfile_metadata checked.offsetProfile
        metadata generated generatedResult
      have profileFacts := materializeFreshProfile_sound checked.offsetProfile
        metadata generated generatedResult
      refine ⟨metadataFacts, ?_⟩
      calc
        NLisp.CMacroCopy.bindingTokens outputs =
            (relativeBindingOffsets checked.schedule).map
              (instantiateGeneratedToken fresh) := checked.copy_token_offsets copied
        _ = (generated.binders.map GeneratedBinding.offset).map
            (instantiateGeneratedToken fresh) :=
          congrArg (fun offsets => offsets.map (instantiateGeneratedToken fresh))
            profileFacts.2.symm
        _ = generated.binders.map
            (fun binder => instantiateGeneratedToken fresh binder.offset) := by
          simp [Function.comp_def]

/-- A checked let materialization keeps offset and type/scope metadata in
parallel columns. This positional equality supports descriptor extraction
for the exact binder selected by the copier, including sparse offsets. -/
theorem materializedCheckedLet_columns_match
    (interface result : BindingInterface) {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings)
    (scopePath : List Nat) (metadata : List GeneratedBindingMetadata)
    (extracted : extractLetBindingMetadata scopePath bindings = some metadata)
    (materialized : materializeCheckedLetBindingInterface interface checked scopePath =
      some result) :
    result.generated.binders.map GeneratedBinding.offset =
        relativeBindingOffsets checked.schedule ∧
      result.generated.binders.map (fun binder =>
        GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) = metadata := by
  unfold materializeCheckedLetBindingInterface at materialized
  unfold materializeLetBindingInterface at materialized
  rw [extracted] at materialized
  unfold materializeBindingInterface at materialized
  cases generatedResult : materializeFreshProfile checked.offsetProfile metadata with
  | none => simp [generatedResult] at materialized
  | some generated =>
      simp [generatedResult] at materialized
      cases materialized
      have metadataFacts := materializeFreshProfile_metadata checked.offsetProfile
        metadata generated generatedResult
      have offsetFacts := materializeFreshProfile_sound checked.offsetProfile
        metadata generated generatedResult
      exact ⟨offsetFacts.2, metadataFacts⟩

/-- Pointwise form of the checked-let column theorem. At any binder position,
the interface descriptor's offset and typed fields are exactly the values in
the schedule and extracted metadata at that same position. -/
theorem materializedCheckedLet_descriptor_at_index
    (interface result : BindingInterface) {macros : List String}
    {holes : NLisp.CMacroCopy.Holes} {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings)
    (scopePath : List Nat) (metadata : List GeneratedBindingMetadata)
    (extracted : extractLetBindingMetadata scopePath bindings = some metadata)
    (materialized : materializeCheckedLetBindingInterface interface checked scopePath =
      some result) (index : Nat) :
    (result.generated.binders.get? index).map GeneratedBinding.offset =
        (relativeBindingOffsets checked.schedule).get? index ∧
      (result.generated.binders.get? index).map (fun binder =>
        GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) =
          metadata.get? index := by
  obtain ⟨offsetsMatch, metadataMatch⟩ :=
    materializedCheckedLet_columns_match interface result checked scopePath metadata
      extracted materialized
  constructor
  · simpa only [List.get?_map] using congrArg (fun offsets => offsets.get? index)
      offsetsMatch
  · simpa only [List.get?_map] using congrArg (fun entries => entries.get? index)
      metadataMatch

def deriveLetBindingSchedule (macros : List String)
    (holes : NLisp.CMacroCopy.Holes) (bindings : List NLisp.CMacroCopy.Tree) :
    Option (CheckedBindingSchedule macros holes bindings) :=
  match NLisp.MacroContractPreservation.deriveRecursiveMacroCopyProfileBindingSourcesDeepWithMacroCalls
      macros holes bindings with
  | none => none
  | some ⟨advance, sources⟩ =>
      some ⟨advance, sources⟩

def deriveLetBindingOffsets (macros : List String)
    (holes : NLisp.CMacroCopy.Holes) (bindings : List NLisp.CMacroCopy.Tree) :
    Option (List Nat) :=
  (deriveLetBindingSchedule macros holes bindings).map
    (fun result => relativeBindingOffsets result.schedule)

/-- Check that a profile-derived binder offset sequence is exactly the one
recorded by the interface. This connects the concrete let/match profile
evidence to the interface's generated-binder summary; it does not claim that
the offsets alone determine names, types, or lexical paths. -/
def checkGeneratedOffsetEvidence (interface : BindingInterface)
    (offsets : List Nat) (totalAdvance : Nat) : Bool :=
  checkInterfaceStructure interface &&
    decide (interface.generated.count = totalAdvance) &&
    decide (interface.generated.binders.map GeneratedBinding.offset = offsets)

def checkGeneratedOffsetProfile (interface : BindingInterface)
    (profile : GeneratedOffsetProfile) : Bool :=
  checkGeneratedOffsetEvidence interface profile.offsets profile.totalAdvance

theorem checkGeneratedOffsetEvidence_sound (interface : BindingInterface)
    (offsets : List Nat) (totalAdvance : Nat)
    (accepted : checkGeneratedOffsetEvidence interface offsets totalAdvance = true) :
    interface.StructurallyWellFormed ∧
      interface.generated.count = totalAdvance ∧
      interface.generated.binders.map GeneratedBinding.offset = offsets := by
  unfold checkGeneratedOffsetEvidence at accepted
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact ⟨by simpa [BindingInterface.StructurallyWellFormed,
      checkInterfaceStructure] using accepted.1.1,
    accepted.1.2, accepted.2⟩

theorem checkGeneratedOffsetProfile_sound (interface : BindingInterface)
    (profile : GeneratedOffsetProfile)
    (accepted : checkGeneratedOffsetProfile interface profile = true) :
    interface.StructurallyWellFormed ∧
      interface.generated.count = profile.totalAdvance ∧
      interface.generated.binders.map GeneratedBinding.offset = profile.offsets ∧
      PairwiseDistinct profile.offsets ∧
      ∀ offset, offset ∈ profile.offsets → offset < profile.totalAdvance := by
  have evidence := checkGeneratedOffsetEvidence_sound interface profile.offsets
    profile.totalAdvance accepted
  exact ⟨evidence.1, evidence.2.1, evidence.2.2, profile.distinct, profile.bounded⟩

/-- If a checked offset profile is installed in a binding interface, its
generated descriptors realize to distinct fresh-token identities inside the
profile interval. These identities cannot collide with any source-class token
(including external and rigid bindings), independently of binder names and
types. -/
theorem checkGeneratedOffsetProfile_realizes_generated_tokens
    (interface : BindingInterface) (profile : GeneratedOffsetProfile)
    (instantiation : BindingInstantiation)
    (accepted : checkGeneratedOffsetProfile interface profile = true) :
    PairwiseDistinct (interface.generated.binders.map fun binder =>
        instantiateGeneratedToken instantiation.freshBase binder.offset) ∧
      (∀ binder, binder ∈ interface.generated.binders →
        binder.offset < interface.generated.count) ∧
      (∀ binder, binder ∈ interface.generated.binders →
        ∀ sourceToken, sourceToken % 3 = 1 →
          instantiateGeneratedToken instantiation.freshBase binder.offset ≠
            sourceToken) := by
  have evidence := checkGeneratedOffsetProfile_sound interface profile accepted
  have realizedDistinct := profile.distinct.map
    (fun offset => instantiateGeneratedToken instantiation.freshBase offset)
    (by
      intro left right equal
      exact instantiateGeneratedToken_injective_early instantiation.freshBase equal)
  have interfaceDistinct : PairwiseDistinct
      (interface.generated.binders.map fun binder =>
        instantiateGeneratedToken instantiation.freshBase binder.offset) := by
    rw [← evidence.2.2.1] at realizedDistinct
    simpa only [List.map_map, Function.comp_def] using realizedDistinct
  refine ⟨interfaceDistinct, ?_, ?_⟩
  · intro binder member
    have offsetMember : binder.offset ∈ profile.offsets := by
      rw [← evidence.2.2.1]
      exact List.mem_map.mpr ⟨binder, member, rfl⟩
    have inProfile := profile.bounded binder.offset offsetMember
    omega
  · intro binder member sourceToken sourceClass
    intro equal
    have generatedClass := freshToken_sourceClass
      (instantiation.freshBase + binder.offset + 1)
    have tokenEq : freshToken
        (instantiation.freshBase + binder.offset + 1) = sourceToken := by
      simpa [instantiateGeneratedToken, freshToken] using equal
    have classesEq : freshToken
        (instantiation.freshBase + binder.offset + 1) % 3 = sourceToken % 3 :=
      congrArg (fun token => token % 3) tokenEq
    simp [generatedClass, sourceClass] at classesEq

/-- A successfully profiled let binding list supplies offset evidence that
can be checked against a binding interface. -/
theorem CheckedBindingSchedule.offset_evidence (interface : BindingInterface)
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings)
    (wellFormed : checkInterfaceStructure interface = true)
    (recorded : interface.generated.binders.map GeneratedBinding.offset =
      relativeBindingOffsets checked.schedule)
    (counted : interface.generated.count = checked.totalAdvance) :
    checkGeneratedOffsetEvidence interface
      (relativeBindingOffsets checked.schedule) checked.totalAdvance = true := by
  simp [checkGeneratedOffsetEvidence, wellFormed, recorded, counted]

/-- Match case profiles feed the same interface offset check as let profiles,
while retaining their case-local order in `checked.offsets`. -/
theorem CheckedMatchCaseSchedule.offset_evidence (interface : BindingInterface)
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (wellFormed : checkInterfaceStructure interface = true)
    (recorded : interface.generated.binders.map GeneratedBinding.offset = checked.offsets)
    (counted : interface.generated.count = checked.totalAdvance) :
    checkGeneratedOffsetEvidence interface checked.offsets checked.totalAdvance = true := by
  simp [checkGeneratedOffsetEvidence, wellFormed, recorded, counted]

theorem CheckedBindingSchedule.offset_profile_evidence (interface : BindingInterface)
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {bindings : List NLisp.CMacroCopy.Tree}
    (checked : CheckedBindingSchedule macros holes bindings)
    (wellFormed : checkInterfaceStructure interface = true)
    (recorded : interface.generated.binders.map GeneratedBinding.offset =
      checked.offsetProfile.offsets)
    (counted : interface.generated.count = checked.offsetProfile.totalAdvance) :
    checkGeneratedOffsetProfile interface checked.offsetProfile = true := by
  simp [checkGeneratedOffsetProfile, checkGeneratedOffsetEvidence,
    CheckedBindingSchedule.offsetProfile, wellFormed, recorded, counted]

theorem CheckedMatchCaseSchedule.offset_profile_evidence (interface : BindingInterface)
    {macros : List String} {holes : NLisp.CMacroCopy.Holes}
    {cases : List NLisp.CMacroCopy.Tree}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (wellFormed : checkInterfaceStructure interface = true)
    (recorded : interface.generated.binders.map GeneratedBinding.offset =
      checked.offsetProfile.offsets)
    (counted : interface.generated.count = checked.offsetProfile.totalAdvance) :
    checkGeneratedOffsetProfile interface checked.offsetProfile = true := by
  simp [checkGeneratedOffsetProfile, checkGeneratedOffsetEvidence,
    CheckedMatchCaseSchedule.offsetProfile, wellFormed, recorded, counted]

theorem deriveLetBindingOffsets_sound (macros : List String)
    (holes : NLisp.CMacroCopy.Holes) (bindings : List NLisp.CMacroCopy.Tree)
    (offsets : List Nat) (derived : deriveLetBindingOffsets macros holes bindings = some offsets) :
    ∃ result : CheckedBindingSchedule macros holes bindings,
      deriveLetBindingSchedule macros holes bindings = some result ∧
        offsets = relativeBindingOffsets result.schedule := by
  cases scheduleResult : deriveLetBindingSchedule macros holes bindings with
  | none => simp [deriveLetBindingOffsets, scheduleResult] at derived
  | some result =>
      simp [deriveLetBindingOffsets, scheduleResult] at derived
      exact ⟨result, rfl, derived.symm⟩

theorem deriveLetBindingOffsets_bounded (macros : List String)
    (holes : NLisp.CMacroCopy.Holes) (bindings : List NLisp.CMacroCopy.Tree)
    (offsets : List Nat) (derived : deriveLetBindingOffsets macros holes bindings = some offsets)
    (offset : Nat) (member : offset ∈ offsets) :
    ∃ result : CheckedBindingSchedule macros holes bindings,
      deriveLetBindingSchedule macros holes bindings = some result ∧ offset < result.totalAdvance := by
  obtain ⟨result, scheduleEq, offsetsEq⟩ :=
    deriveLetBindingOffsets_sound macros holes bindings offsets derived
  refine ⟨result, scheduleEq, ?_⟩
  rw [offsetsEq] at member
  have bounded := relativeBindingOffsets_lt_total result.schedule offset member
  rw [result.total] at bounded
  exact bounded
/-- Any successful derived let profile exposes an exact list of relative
generated-binder offsets whose realized tokens are the concrete copier's
binding-token sequence. This bridges the profile evidence to the abstraction
used by shared templates. -/
theorem deriveLetProfile_relativeBinderTokens
    (macros : List String) (holes : NLisp.CMacroCopy.Holes)
    (bindings : List NLisp.CMacroCopy.Tree) (advance : Nat)
    (profile : NLisp.CMacroCopy.CounterAdvancingBindingsAt macros holes bindings advance)
    (fresh : Nat) :
    ∃ schedule,
      NLisp.CMacroCopy.CounterAdvancingBindingSchedule macros holes bindings schedule ∧
      NLisp.CMacroCopy.bindingAdvanceTotal schedule = advance ∧
      NLisp.CMacroCopy.advancingBindingTokens fresh schedule =
        (relativeBindingOffsets schedule).map (instantiateGeneratedToken fresh) := by
  obtain ⟨schedule, scheduleValid, totalEq⟩ := profile.toSchedule
  exact ⟨schedule, scheduleValid, totalEq,
    advancingBindingTokens_eq_relativeOffsets fresh schedule⟩

theorem deriveCopyCounterProfile_finalCounter
    (macros : List String) (holes : NLisp.CMacroCopy.Holes)
    (tree : NLisp.CMacroCopy.Tree)
    (fuel origin : Nat) (renames : NLisp.CMacroCopy.Renames) (fresh : Nat)
    (copied : NLisp.CMacroCopy.Tree) (final advance : Nat)
    (profile : NLisp.CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance)
    (derived : deriveCopyCounterProfile macros holes tree =
      some ⟨advance, profile⟩)
    (accepted : NLisp.CMacroCopy.copyWithMacros macros fuel origin holes renames fresh tree =
      some (copied, final)) :
    final = fresh + advance := by
  cases result : deriveCopyCounterProfile macros holes tree with
  | none => simp [result] at derived
  | some package =>
      have packageEq : package = PSigma.mk advance profile :=
        Option.some.inj (by simpa [result] using derived)
      cases packageEq
      exact profile fuel origin renames fresh copied final accepted

theorem instantiateGeneratedToken_injective (base : Nat)
    {left right : Nat}
    (same : instantiateGeneratedToken base left =
      instantiateGeneratedToken base right) : left = right := by
  have counters : base + left + 1 = base + right + 1 :=
    freshToken_injective (by simpa [instantiateGeneratedToken] using same)
  have reassociated : base + (left + 1) = base + (right + 1) := by
    simpa [Nat.add_assoc] using counters
  exact Nat.succ.inj (Nat.add_left_cancel reassociated)

/-- At a fixed relative offset, generated token identity determines the fresh
base exactly. The environment counter is therefore necessary to realize a
shared generated-binding offset at the correct destination identity. -/
theorem instantiateGeneratedToken_base_eq_iff (leftBase rightBase offset : Nat) :
    instantiateGeneratedToken leftBase offset =
      instantiateGeneratedToken rightBase offset ↔ leftBase = rightBase := by
  constructor
  · intro same
    have counters : leftBase + offset + 1 = rightBase + offset + 1 :=
      freshToken_injective (by simpa [instantiateGeneratedToken] using same)
    have prefixes : leftBase + offset = rightBase + offset := Nat.succ.inj counters
    exact Nat.add_right_cancel prefixes
  · intro same
    rw [same]

/-- Explicit reuse facts required by a concrete abstract tree. Builtin and
rigid identities are fixed; used external slots require equal identity maps;
used generated offsets require equal fresh bases and equal printed names. -/
noncomputable def realizationRequirementsAgreeOnTree
    (left right : BindingInstantiation)
    (leftName rightName : Nat → String) : AbstractTree → Prop :=
  AbstractTree.rec
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun atom => match atom.binding with
      | .builtin _ => True
      | .rigid _ => True
      | .external slot => left.externalIdentity slot = right.externalIdentity slot
      | .generated offset => left.freshBase = right.freshBase ∧
          leftName offset = rightName offset)
    (fun _ children => children)
    True
    (fun _ _ head tail => head ∧ tail)

theorem bindingRealizationsAgreeOnTree_iff_reuseRequirements
    (left right : BindingInstantiation)
    (leftName rightName : Nat → String) (tree : AbstractTree) :
    bindingRealizationsAgreeOnTree left right leftName rightName tree ↔
      realizationRequirementsAgreeOnTree left right leftName rightName tree := by
  exact AbstractTree.rec
    (motive_1 := fun tree =>
      bindingRealizationsAgreeOnTree left right leftName rightName tree ↔
        realizationRequirementsAgreeOnTree left right leftName rightName tree)
    (motive_2 := fun trees =>
      bindingRealizationsAgreeOnTree left right leftName rightName (.list trees) ↔
        realizationRequirementsAgreeOnTree left right leftName rightName (.list trees))
    (fun atom => by
      cases binding : atom.binding with
      | builtin identity =>
          simp [bindingRealizationsAgreeOnTree, realizationRequirementsAgreeOnTree,
            BindingInstantiation.realize, binding]
      | rigid identity =>
          simp [bindingRealizationsAgreeOnTree, realizationRequirementsAgreeOnTree,
            BindingInstantiation.realize, binding]
      | external slot =>
          simp [bindingRealizationsAgreeOnTree, realizationRequirementsAgreeOnTree,
            BindingInstantiation.realize, binding]
      | generated offset =>
          simp [bindingRealizationsAgreeOnTree, realizationRequirementsAgreeOnTree,
            BindingInstantiation.realize, instantiateGeneratedToken_base_eq_iff,
            binding, and_comm])
    (fun children childrenIH => by
      change (bindingRealizationsAgreeOnTree left right leftName rightName
          (.list children) ↔
        realizationRequirementsAgreeOnTree left right leftName rightName
          (.list children))
      exact childrenIH)
    (by simp [bindingRealizationsAgreeOnTree, realizationRequirementsAgreeOnTree])
    (by
      intro head tail headIH tailIH
      simp only [bindingRealizationsAgreeOnTree,
        realizationRequirementsAgreeOnTree, List.cons.injEq]
      exact and_congr headIH tailIH)
    tree

/-- Rephrase realization equality as the concrete minimum data used by one
abstract syntax tree: external maps on its used slots, plus generated base
and name schedules on its used offsets. -/
theorem realizeAbstractTreeUsingGeneratedNames_eq_iff_reuseRequirements
    (left right : BindingInstantiation)
    (leftName rightName : Nat → String) (tree : AbstractTree) :
    realizeAbstractTreeUsingGeneratedNames left leftName tree =
      realizeAbstractTreeUsingGeneratedNames right rightName tree ↔
      realizationRequirementsAgreeOnTree left right leftName rightName tree := by
  exact (realizeAbstractTreeUsingGeneratedNames_eq_iff_bindingsAgreeOnTree
      left right leftName rightName tree).trans
    (bindingRealizationsAgreeOnTree_iff_reuseRequirements
      left right leftName rightName tree)

/-- Evidence that every external slot and generated offset occurring in an
abstract tree is declared by a `BindingInterface`. This checks reference
coverage; type correctness and lexical visibility are separate obligations. -/
noncomputable def interfaceCoversAbstractTreeBindings
    (interface : BindingInterface) : AbstractTree → Prop :=
  AbstractTree.rec
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun atom => match atom.binding with
      | .external slot =>
          slot ∈ interface.externalBindings.map ExternalBinding.slot
      | .generated offset =>
          offset ∈ interface.generated.binders.map GeneratedBinding.offset
      | _ => True)
    (fun _ children => children)
    True
    (fun _ _ head tail => head ∧ tail)

-- Executable check that every external slot and generated offset used by an
-- abstract tree is declared in a `BindingInterface`.
mutual
  def checkInterfaceTreeBindingCoverage (interface : BindingInterface) :
      AbstractTree → Bool
    | .atom atom => match atom.binding with
        | .external slot => decide
            (slot ∈ interface.externalBindings.map ExternalBinding.slot)
        | .generated offset => decide
            (offset ∈ interface.generated.binders.map GeneratedBinding.offset)
        | _ => true
    | .list children => checkInterfaceTreeBindingCoverageList interface children

  def checkInterfaceTreeBindingCoverageList (interface : BindingInterface) :
      List AbstractTree → Bool
    | [] => true
    | head :: tail => checkInterfaceTreeBindingCoverage interface head &&
        checkInterfaceTreeBindingCoverageList interface tail
end

theorem checkInterfaceTreeBindingCoverage_sound
    (interface : BindingInterface) :
    ∀ tree, checkInterfaceTreeBindingCoverage interface tree = true →
      interfaceCoversAbstractTreeBindings interface tree := by
  exact AbstractTree.rec
    (motive_1 := fun tree =>
      checkInterfaceTreeBindingCoverage interface tree = true →
        interfaceCoversAbstractTreeBindings interface tree)
    (motive_2 := fun trees =>
      checkInterfaceTreeBindingCoverageList interface trees = true →
        interfaceCoversAbstractTreeBindings interface (.list trees))
    (fun atom => by
      intro accepted
      cases binding : atom.binding with
      | builtin identity =>
          simp [checkInterfaceTreeBindingCoverage,
            interfaceCoversAbstractTreeBindings, binding]
      | rigid identity =>
          simp [checkInterfaceTreeBindingCoverage,
            interfaceCoversAbstractTreeBindings, binding]
      | external slot =>
          simp only [checkInterfaceTreeBindingCoverage, binding] at accepted
          simp only [interfaceCoversAbstractTreeBindings, binding]
          exact of_decide_eq_true accepted
      | generated offset =>
          simp only [checkInterfaceTreeBindingCoverage, binding] at accepted
          simp only [interfaceCoversAbstractTreeBindings, binding]
          exact of_decide_eq_true accepted)
    (fun children childrenIH => by
      intro accepted
      exact childrenIH (by
        simpa [checkInterfaceTreeBindingCoverage] using accepted))
    (by
      intro accepted
      simp [checkInterfaceTreeBindingCoverageList,
        interfaceCoversAbstractTreeBindings] at accepted ⊢)
    (by
      intro head tail headIH tailIH accepted
      simp only [checkInterfaceTreeBindingCoverageList,
        checkInterfaceTreeBindingCoverage, Bool.and_eq_true,
        interfaceCoversAbstractTreeBindings] at accepted ⊢
      rcases accepted with ⟨headAccepted, tailAccepted⟩
      exact ⟨headIH headAccepted, tailIH tailAccepted⟩)

theorem checkInterfaceTreeBindingCoverage_complete
    (interface : BindingInterface) :
    ∀ tree, interfaceCoversAbstractTreeBindings interface tree →
      checkInterfaceTreeBindingCoverage interface tree = true := by
  exact AbstractTree.rec
    (motive_1 := fun tree =>
      interfaceCoversAbstractTreeBindings interface tree →
        checkInterfaceTreeBindingCoverage interface tree = true)
    (motive_2 := fun trees =>
      interfaceCoversAbstractTreeBindings interface (.list trees) →
        checkInterfaceTreeBindingCoverageList interface trees = true)
    (fun atom => by
      intro covered
      cases binding : atom.binding with
      | builtin identity => simp [checkInterfaceTreeBindingCoverage, binding]
      | rigid identity => simp [checkInterfaceTreeBindingCoverage, binding]
      | external slot =>
          simp only [interfaceCoversAbstractTreeBindings, binding] at covered
          simp only [checkInterfaceTreeBindingCoverage, binding]
          exact decide_eq_true covered
      | generated offset =>
          simp only [interfaceCoversAbstractTreeBindings, binding] at covered
          simp only [checkInterfaceTreeBindingCoverage, binding]
          exact decide_eq_true covered)
    (fun children childrenIH => by
      intro covered
      simpa [checkInterfaceTreeBindingCoverage] using childrenIH covered)
    (by intro covered; simp [checkInterfaceTreeBindingCoverageList,
      interfaceCoversAbstractTreeBindings])
    (by
      intro head tail headIH tailIH
      intro covered
      simp only [interfaceCoversAbstractTreeBindings,
        checkInterfaceTreeBindingCoverageList, checkInterfaceTreeBindingCoverage,
        Bool.and_eq_true] at covered ⊢
      exact ⟨headIH covered.1, tailIH covered.2⟩)

theorem checkInterfaceTreeBindingCoverage_eq_true_iff
    (interface : BindingInterface) (tree : AbstractTree) :
    checkInterfaceTreeBindingCoverage interface tree = true ↔
      interfaceCoversAbstractTreeBindings interface tree :=
  ⟨checkInterfaceTreeBindingCoverage_sound interface tree,
    checkInterfaceTreeBindingCoverage_complete interface tree⟩

/-- Combined structural and tree-reference check for an interface used with a
particular abstract syntax tree. -/
def checkInterfaceForAbstractTree (interface : BindingInterface)
    (tree : AbstractTree) : Bool :=
  checkInterfaceStructure interface && checkInterfaceTreeBindingCoverage interface tree

theorem checkInterfaceForAbstractTree_sound (interface : BindingInterface)
    (tree : AbstractTree)
    (accepted : checkInterfaceForAbstractTree interface tree = true) :
    checkInterfaceStructure interface = true ∧
      interfaceCoversAbstractTreeBindings interface tree := by
  simp only [checkInterfaceForAbstractTree, Bool.and_eq_true] at accepted
  exact ⟨accepted.1,
    checkInterfaceTreeBindingCoverage_sound interface tree accepted.2⟩

theorem checkInterfaceForAbstractTree_eq_true_iff (interface : BindingInterface)
    (tree : AbstractTree) :
    checkInterfaceForAbstractTree interface tree = true ↔
      checkInterfaceStructure interface = true ∧
        interfaceCoversAbstractTreeBindings interface tree := by
  simp only [checkInterfaceForAbstractTree, Bool.and_eq_true,
    checkInterfaceTreeBindingCoverage_eq_true_iff]

/-- Whether an abstract tree contains at least one generated binding. -/
noncomputable def abstractTreeUsesGeneratedBinding : AbstractTree → Prop :=
  AbstractTree.rec
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun atom => match atom.binding with
      | .generated _ => True
      | _ => False)
    (fun _ children => children)
    False
    (fun _ _ head tail => head ∨ tail)

/-- A declared binding interface suffices for equality of two realizations
of a covered abstract tree when both environments respect its external-slot
and generated-name entries, and share a base whenever the tree uses generated
bindings. No equality of unused environment entries is required. -/
theorem BindingInterface.realizationRequirements_of_tree_coverage
    (interface : BindingInterface) (left right : BindingInstantiation)
    (leftName rightName : Nat → String) (tree : AbstractTree)
    (covered : interfaceCoversAbstractTreeBindings interface tree)
    (externalCompatible : ∀ binding, binding ∈ interface.externalBindings →
      left.externalIdentity binding.slot = right.externalIdentity binding.slot)
    (leftNamesMatch : ∀ binding, binding ∈ interface.generated.binders →
      leftName binding.offset = binding.name)
    (rightNamesMatch : ∀ binding, binding ∈ interface.generated.binders →
      rightName binding.offset = binding.name)
    (generatedBaseCompatible : abstractTreeUsesGeneratedBinding tree →
      left.freshBase = right.freshBase) :
    realizationRequirementsAgreeOnTree left right leftName rightName tree := by
  exact AbstractTree.rec
    (motive_1 := fun tree =>
      interfaceCoversAbstractTreeBindings interface tree →
      (abstractTreeUsesGeneratedBinding tree → left.freshBase = right.freshBase) →
      realizationRequirementsAgreeOnTree left right leftName rightName tree)
    (motive_2 := fun trees =>
      interfaceCoversAbstractTreeBindings interface (.list trees) →
      (abstractTreeUsesGeneratedBinding (.list trees) → left.freshBase = right.freshBase) →
      realizationRequirementsAgreeOnTree left right leftName rightName (.list trees))
    (fun atom => by
      intro atomCovered baseCompatible
      cases binding : atom.binding with
      | builtin identity =>
          simp [interfaceCoversAbstractTreeBindings,
            realizationRequirementsAgreeOnTree, binding]
      | rigid identity =>
          simp [interfaceCoversAbstractTreeBindings,
            realizationRequirementsAgreeOnTree, binding]
      | external slot =>
          simp [interfaceCoversAbstractTreeBindings, binding] at atomCovered
          obtain ⟨entry, entryMem, slotEq⟩ := atomCovered
          have identityEq := externalCompatible entry entryMem
          simp only [realizationRequirementsAgreeOnTree, binding]
          change left.externalIdentity slot = right.externalIdentity slot
          rw [← slotEq]
          exact identityEq
      | generated offset =>
          simp [interfaceCoversAbstractTreeBindings, binding] at atomCovered
          obtain ⟨entry, entryMem, offsetEq⟩ := atomCovered
          have leftNameEq := leftNamesMatch entry entryMem
          have rightNameEq := rightNamesMatch entry entryMem
          have baseEq := baseCompatible (by
            simp [abstractTreeUsesGeneratedBinding, binding])
          have leftAtOffset : leftName offset = entry.name := by
            simpa [offsetEq] using leftNameEq
          have rightAtOffset : rightName offset = entry.name := by
            simpa [offsetEq] using rightNameEq
          simp only [realizationRequirementsAgreeOnTree, binding]
          exact ⟨baseEq, leftAtOffset.trans rightAtOffset.symm⟩)
    (fun children childrenIH => by
      intro childrenCovered baseCompatible
      exact childrenIH childrenCovered baseCompatible)
    (by
      intro _ _
      simp [interfaceCoversAbstractTreeBindings,
        abstractTreeUsesGeneratedBinding, realizationRequirementsAgreeOnTree])
    (by
      intro head tail headIH tailIH
      simp only [interfaceCoversAbstractTreeBindings,
        abstractTreeUsesGeneratedBinding, realizationRequirementsAgreeOnTree]
      intro coverage baseCompatible
      rcases coverage with ⟨headCovered, tailCovered⟩
      constructor
      · exact headIH headCovered (fun uses => baseCompatible (Or.inl uses))
      · exact tailIH tailCovered (fun uses => baseCompatible (Or.inr uses)))
    tree covered generatedBaseCompatible

/-- End-to-end syntactic sufficiency from a binding-interface coverage proof
to equality of the two concrete tree realizations. -/
theorem BindingInterface.realizations_equal_of_tree_coverage
    (interface : BindingInterface) (left right : BindingInstantiation)
    (leftName rightName : Nat → String) (tree : AbstractTree)
    (covered : interfaceCoversAbstractTreeBindings interface tree)
    (externalCompatible : ∀ binding, binding ∈ interface.externalBindings →
      left.externalIdentity binding.slot = right.externalIdentity binding.slot)
    (leftNamesMatch : ∀ binding, binding ∈ interface.generated.binders →
      leftName binding.offset = binding.name)
    (rightNamesMatch : ∀ binding, binding ∈ interface.generated.binders →
      rightName binding.offset = binding.name)
    (generatedBaseCompatible : abstractTreeUsesGeneratedBinding tree →
      left.freshBase = right.freshBase) :
    realizeAbstractTreeUsingGeneratedNames left leftName tree =
      realizeAbstractTreeUsingGeneratedNames right rightName tree := by
  exact (realizeAbstractTreeUsingGeneratedNames_eq_iff_reuseRequirements
    left right leftName rightName tree).mpr
      (BindingInterface.realizationRequirements_of_tree_coverage interface
        left right leftName rightName tree covered externalCompatible
        leftNamesMatch rightNamesMatch generatedBaseCompatible)

/-- Executable-check entry point for the interface-backed realization
sufficiency theorem. -/
theorem BindingInterface.realizations_equal_of_checked_abstract_tree
    (interface : BindingInterface) (left right : BindingInstantiation)
    (leftName rightName : Nat → String) (tree : AbstractTree)
    (accepted : checkInterfaceForAbstractTree interface tree = true)
    (externalCompatible : ∀ binding, binding ∈ interface.externalBindings →
      left.externalIdentity binding.slot = right.externalIdentity binding.slot)
    (leftNamesMatch : ∀ binding, binding ∈ interface.generated.binders →
      leftName binding.offset = binding.name)
    (rightNamesMatch : ∀ binding, binding ∈ interface.generated.binders →
      rightName binding.offset = binding.name)
    (generatedBaseCompatible : abstractTreeUsesGeneratedBinding tree →
      left.freshBase = right.freshBase) :
    realizeAbstractTreeUsingGeneratedNames left leftName tree =
      realizeAbstractTreeUsingGeneratedNames right rightName tree := by
  apply BindingInterface.realizations_equal_of_tree_coverage interface
    left right leftName rightName tree
    (checkInterfaceForAbstractTree_sound interface tree accepted).2
    externalCompatible leftNamesMatch rightNamesMatch generatedBaseCompatible

theorem generated_ne_sourceToken (base offset sourceToken : Nat)
    (sourceClass : sourceToken % 3 = 1) :
    instantiateGeneratedToken base offset ≠ sourceToken := by
  intro equal
  have generatedClass := freshToken_sourceClass (base + offset + 1)
  have tokenEq : freshToken (base + offset + 1) = sourceToken := by
    simpa [instantiateGeneratedToken] using equal
  have classesEqual : freshToken (base + offset + 1) % 3 = sourceToken % 3 := by
    simpa using congrArg (fun token => token % 3) tokenEq
  simp [generatedClass, sourceClass] at classesEqual

theorem generated_ne_builtinToken (base offset builtinToken : Nat)
    (builtinClass : builtinToken % 3 = 0) :
    instantiateGeneratedToken base offset ≠ builtinToken := by
  intro equal
  have generatedClass := freshToken_sourceClass (base + offset + 1)
  have tokenEq : freshToken (base + offset + 1) = builtinToken := by
    simpa [instantiateGeneratedToken] using equal
  have classesEqual : freshToken (base + offset + 1) % 3 = builtinToken % 3 := by
    simpa using congrArg (fun token => token % 3) tokenEq
  simp [generatedClass, builtinClass] at classesEqual

theorem disjoint_generated_intervals
    (leftBase leftCount rightBase rightCount : Nat)
    (ordered : leftBase + leftCount ≤ rightBase)
    {leftOffset rightOffset : Nat}
    (leftWithin : leftOffset < leftCount)
    (rightWithin : rightOffset < rightCount) :
    instantiateGeneratedToken leftBase leftOffset ≠
      instantiateGeneratedToken rightBase rightOffset := by
  intro equal
  have leftUpper := (generated_counter_interval leftBase leftCount leftOffset leftWithin).2
  have rightLower := (generated_counter_interval rightBase rightCount rightOffset rightWithin).1
  unfold instantiateGeneratedToken freshToken at equal
  have separated : leftBase + leftOffset + 1 < rightBase + rightOffset + 1 :=
    Nat.lt_of_le_of_lt (Nat.le_trans leftUpper ordered) rightLower
  have countersEqual : leftBase + leftOffset + 1 = rightBase + rightOffset + 1 :=
    freshToken_injective (by simpa [instantiateGeneratedToken, freshToken] using equal)
  exact (Nat.ne_of_lt separated) countersEqual

/-- Generated identities from two child derivations cannot collide when their
counter intervals are disjoint, regardless of which child is allocated first.
The interval bounds include each child's relative offsets, so the result is
stronger than merely comparing the two base counters. -/
theorem disjoint_generated_intervals_either_order
    (leftBase leftCount rightBase rightCount : Nat)
    (separated : leftBase + leftCount ≤ rightBase ∨
      rightBase + rightCount ≤ leftBase)
    {leftOffset rightOffset : Nat}
    (leftWithin : leftOffset < leftCount)
    (rightWithin : rightOffset < rightCount) :
    instantiateGeneratedToken leftBase leftOffset ≠
      instantiateGeneratedToken rightBase rightOffset := by
  rcases separated with leftBeforeRight | rightBeforeLeft
  · exact disjoint_generated_intervals leftBase leftCount rightBase rightCount
      leftBeforeRight leftWithin rightWithin
  · exact Ne.symm (disjoint_generated_intervals rightBase rightCount
      leftBase leftCount rightBeforeLeft rightWithin leftWithin)

/-- Within one child interval, distinct relative offsets allocate distinct
concrete C token identities. -/
theorem generated_offsets_no_collision (base : Nat) {leftOffset rightOffset : Nat}
    (different : leftOffset ≠ rightOffset) :
    instantiateGeneratedToken base leftOffset ≠
      instantiateGeneratedToken base rightOffset := by
  intro equal
  exact different (instantiateGeneratedToken_injective base equal)

end NLisp.ProofSharing
