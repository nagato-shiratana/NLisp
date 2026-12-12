import NLisp.ExpansionLowering
import NLisp.NameLowering

namespace NLisp.Named
open CBindingWalk ExpansionLowering

/- Decode operational source syntax independently of the proposed IR. Binder
and reference identities are retained. Types are checked on the original
nodes by ExpansionLowering and have no operational effect in this model. -/
def globalIndex (identity : Nat) : List Header → Option Nat
  | [] => none
  | h :: tail => if h.identity = identity then some 0 else (globalIndex identity tail).map Nat.succ

private theorem headerGetElem_eq_get? (headers : List Header) (index : Nat) :
    headers[index]? = headers.get? index := by
  by_cases inBounds : index < headers.length
  · simp only [getElem?_def, dif_pos inBounds]
    exact (List.get?_eq_some).2 ⟨inBounds, rfl⟩ |>.symm
  · simp only [getElem?_def, dif_neg inBounds]
    exact (List.get?_eq_none).2 (Nat.le_of_not_gt inBounds) |>.symm

private theorem headerAt_some_mem {headers : List Header} {index : Nat}
    {header : Header} (found : headers.get? index = some header) : header ∈ headers := by
  induction headers generalizing index with
  | nil => simp at found
  | cons head tail ih =>
      cases index with
      | zero => simp at found; subst header; simp
      | succ index =>
          have tailFound : tail.get? index = some header := by
            simpa [List.get?] using found
          exact List.mem_cons_of_mem head (ih tailFound)

/-- For distinct header identities, looking up a header at an explicit slot
forces `globalIndex` to choose that slot. This is the exact identity-to-index
fact needed to connect the checker-selected declaration with decoder lookup.
-/
theorem globalIndex_eq_of_header_at {identity index : Nat} {headers : List Header}
    {header : Header}
    (distinct : DistinctIds (headers.map Header.identity))
    (found : headers.get? index = some header)
    (identityEq : header.identity = identity) :
    globalIndex identity headers = some index := by
  induction headers generalizing index with
  | nil => simp [List.get?] at found
  | cons head tail ih =>
      cases index with
      | zero =>
          simp [List.get?] at found
          cases found
          simp [globalIndex, identityEq]
      | succ index =>
          have tailFound : tail.get? index = some header := by
            simpa [List.get?] using found
          have headNe : head.identity ≠ identity := by
            intro equal
            have headerIdentity : header.identity = head.identity := by
              calc
                header.identity = identity := identityEq
                _ = head.identity := equal.symm
            cases distinct with
            | cons absent _ =>
                have member : head.identity ∈ tail.map Header.identity :=
                  List.mem_map.mpr ⟨header, headerAt_some_mem tailFound, headerIdentity⟩
                exact absent member
          have tailDistinct : DistinctIds (tail.map Header.identity) := by
            cases distinct with
            | cons _ rest => exact rest
          have tailIndex := ih tailDistinct tailFound
          simp [globalIndex, headNe, tailIndex]

/-- The checker-selected header slot agrees with `globalIndex` under the
same distinct-identity invariant. -/
theorem globalIndex_eq_of_checkGlobal
    {fuel : Nat} {headers : List Header} {allowInference : Bool}
    {identity index : Nat} {arguments : List NLisp.Surface.Ty}
    (distinct : DistinctIds (headers.map Header.identity))
    (checked : checkGlobal fuel headers allowInference identity index arguments = true) :
    globalIndex identity headers = some index := by
  cases headerResult : headers[index]? with
  | none => simp [checkGlobal, headerResult] at checked
  | some header =>
      simp only [checkGlobal, headerResult, Bool.and_eq_true] at checked
      have identityEq : header.identity = identity :=
        (beq_iff_eq _ _).mp checked.1.1 |>.symm
      have headerFound : headers.get? index = some header := by
        rw [← headerGetElem_eq_get?]
        exact headerResult
      exact globalIndex_eq_of_header_at distinct headerFound identityEq

def parameterIds : List Node → Option (List Nat)
  | [] => some []
  | .list [id, _] :: tail => return (← binder id) :: (← parameterIds tail)
  | _ => none

/-- The C binding-walk entries corresponding to a source parameter list, in
source order. `bindParameters` later inserts these in reverse order. -/
def parameterEntries : List Node → Option (List CNameResolution.Entry)
  | [] => some []
  | .list [id, _] :: tail =>
      return (← CBindingWalk.entry id) :: (← parameterEntries tail)
  | _ => none

/-- Successful typed parameter reading preserves the binder identity sequence
used by the operational decoder. -/
theorem parameterIds_of_readParameters
    {fuel : Nat} {variables : List String} {nodes : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    (parsed : ExpansionLowering.readParameters fuel variables nodes = some parameters) :
    parameterIds nodes = some (parameters.map Prod.fst) := by
  induction nodes generalizing parameters with
  | nil =>
      simp [ExpansionLowering.readParameters] at parsed
      subst parameters
      rfl
  | cons node tail ih =>
      cases node with
      | atom atom selected => simp [ExpansionLowering.readParameters] at parsed
      | list items =>
        cases items with
        | nil => simp [ExpansionLowering.readParameters] at parsed
        | cons id rest =>
          cases rest with
          | nil => simp [ExpansionLowering.readParameters] at parsed
          | cons ty extra =>
            cases extra with
            | nil =>
              simp [ExpansionLowering.readParameters] at parsed
              rcases parsed with ⟨idValue, idParsed, typeValue, _typeParsed,
                tailParameters, tailParsed, parametersEq⟩
              rw [← parametersEq]
              have tailIds := ih tailParsed
              simp [parameterIds, idParsed, tailIds]
            | cons extraHead extraTail =>
              simp [ExpansionLowering.readParameters] at parsed

/-- The C binding walk extends a parameter environment in reverse source
order, while the typed reader records parameter identities in source order.
This theorem aligns their identity lists and includes the original context. -/
theorem bindParameters_identities_of_readParameters
    {fuel : Nat} {variables : List String} {nodes : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    {environment result : CBindingWalk.Environment}
    (typed : ExpansionLowering.readParameters fuel variables nodes = some parameters)
    (walked : CBindingWalk.bindParameters nodes environment = some result) :
    result.map CNameResolution.Entry.identity =
      (parameters.map Prod.fst).reverse ++ environment.map CNameResolution.Entry.identity := by
  induction nodes generalizing parameters environment result with
  | nil =>
      simp [ExpansionLowering.readParameters] at typed
      subst parameters
      simp [CBindingWalk.bindParameters] at walked
      subst result
      simp
  | cons node tail ih =>
      cases node with
      | atom atom selected => simp [ExpansionLowering.readParameters] at typed
      | list items =>
        cases items with
        | nil => simp [ExpansionLowering.readParameters] at typed
        | cons id rest =>
          cases rest with
          | nil => simp [ExpansionLowering.readParameters] at typed
          | cons ty extra =>
            cases extra with
            | nil =>
              simp [ExpansionLowering.readParameters] at typed
              rcases typed with ⟨identity, binderParsed, parameterType, _typeParsed,
                tailParameters, tailParsed, parametersEq⟩
              have walkedReduced :
                  (CBindingWalk.entry id).bind
                    (fun binding => CBindingWalk.bindParameters tail (binding :: environment)) =
                    some result := by
                simpa only [CBindingWalk.bindParameters] using walked
              obtain ⟨binding, entryParsed, tailWalked⟩ :=
                Option.bind_eq_some.mp walkedReduced
              obtain ⟨atom, selected, nodeEq, entryAgreement, _identifier⟩ :=
                ExpansionLowering.binder_success_entry_agreement binderParsed
              rw [nodeEq] at entryParsed
              rw [nodeEq] at entryAgreement
              have bindingEq : binding = ⟨atom.name, identity, identity⟩ :=
                Option.some.inj (entryParsed.symm.trans entryAgreement)
              have bindingIdentity : binding.identity = identity := by
                rw [bindingEq]
              have tailFacts := ih tailParsed tailWalked
              rw [← parametersEq]
              simpa [List.map_cons, List.reverse_cons, List.append_assoc,
                bindingIdentity] using tailFacts
            | cons extraHead extraTail =>
              simp [ExpansionLowering.readParameters] at typed

/-- A typed parameter read determines the corresponding CBindingWalk entries
in source order. Their identities match the typed parameter IDs, and their
names remain lexically valid for later accepted-reference lookup. -/
theorem parameterEntries_of_readParameters
    {fuel : Nat} {variables : List String} {nodes : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    (typed : ExpansionLowering.readParameters fuel variables nodes = some parameters) :
    ∃ entries, parameterEntries nodes = some entries ∧
      entries.map CNameResolution.Entry.identity = parameters.map Prod.fst ∧
      ∀ entry, entry ∈ entries → Lexical.identifier entry.name = true := by
  induction nodes generalizing parameters with
  | nil =>
      simp [ExpansionLowering.readParameters] at typed
      subst parameters
      refine ⟨[], rfl, rfl, ?_⟩
      simp
  | cons node tail ih =>
      cases node with
      | atom atom selected => simp [ExpansionLowering.readParameters] at typed
      | list items =>
        cases items with
        | nil => simp [ExpansionLowering.readParameters] at typed
        | cons id rest =>
          cases rest with
          | nil => simp [ExpansionLowering.readParameters] at typed
          | cons ty extra =>
            cases extra with
            | nil =>
              simp [ExpansionLowering.readParameters] at typed
              rcases typed with ⟨identity, binderParsed, parameterType, _typeParsed,
                tailParameters, tailParsed, parametersEq⟩
              obtain ⟨atom, selected, nodeEq, entryAgreement, identifier⟩ :=
                ExpansionLowering.binder_success_entry_agreement binderParsed
              obtain ⟨tailEntries, tailEntryParsed, tailIdentityEq, tailLexical⟩ :=
                ih tailParsed
              let headEntry : CNameResolution.Entry := ⟨atom.name, identity, identity⟩
              refine ⟨headEntry :: tailEntries, ?_, ?_, ?_⟩
              · simp [parameterEntries, entryAgreement, tailEntryParsed]
              · rw [← parametersEq]
                simp [headEntry, tailIdentityEq]
              · intro entry member
                simp only [List.mem_cons] at member
                rcases member with same | member
                · subst entry
                  simpa [headEntry] using identifier
                · exact tailLexical entry member
            | cons extraHead extraTail =>
              simp [ExpansionLowering.readParameters] at typed

/-- The C binding walk inserts exactly the entries recovered by
`parameterEntries`, in reverse source order, before the incoming environment. -/
theorem bindParameters_of_parameterEntries
    {nodes : List Node} {entries : List CNameResolution.Entry}
    {environment result : CBindingWalk.Environment}
    (parsed : parameterEntries nodes = some entries)
    (walked : CBindingWalk.bindParameters nodes environment = some result) :
    result = entries.reverse ++ environment := by
  induction nodes generalizing entries environment result with
  | nil =>
      simp [parameterEntries] at parsed
      subst entries
      simp [CBindingWalk.bindParameters] at walked
      subst result
      rfl
  | cons node tail ih =>
      cases node with
      | atom atom selected => simp [parameterEntries] at parsed
      | list items =>
        cases items with
        | nil => simp [parameterEntries] at parsed
        | cons id rest =>
          cases rest with
          | nil => simp [parameterEntries] at parsed
          | cons ty extra =>
            cases extra with
            | nil =>
              simp [parameterEntries] at parsed
              rcases parsed with ⟨binding, entryParsed, tailEntries, tailParsed, entriesEq⟩
              have walkedReduced :
                  (CBindingWalk.entry id).bind
                    (fun binding => CBindingWalk.bindParameters tail (binding :: environment)) =
                    some result := by
                simpa only [CBindingWalk.bindParameters] using walked
              obtain ⟨walkBinding, walkEntryParsed, tailWalked⟩ :=
                Option.bind_eq_some.mp walkedReduced
              have bindingEq : binding = walkBinding :=
                Option.some.inj (entryParsed.symm.trans walkEntryParsed)
              subst walkBinding
              have tailEquality := ih tailParsed tailWalked
              rw [← entriesEq]
              simpa [List.reverse_cons, List.append_assoc] using tailEquality
            | cons extraHead extraTail => simp [parameterEntries] at parsed

/-- Combine typed parameter parsing with the walk to expose the exact local
entry environment, its identity alignment with checker locals, and lexical
validity of every parameter name. -/
theorem bindParameters_checked_context
    {fuel : Nat} {variables : List String} {nodes : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    {environment result : CBindingWalk.Environment}
    (typed : ExpansionLowering.readParameters fuel variables nodes = some parameters)
    (walked : CBindingWalk.bindParameters nodes environment = some result) :
    ∃ entries, parameterEntries nodes = some entries ∧
      result = entries.reverse ++ environment ∧
      entries.map CNameResolution.Entry.identity = parameters.map Prod.fst ∧
      ∀ entry, entry ∈ entries → Lexical.identifier entry.name = true := by
  obtain ⟨entries, entriesParsed, identities, lexical⟩ :=
    parameterEntries_of_readParameters typed
  exact ⟨entries, entriesParsed,
    bindParameters_of_parameterEntries entriesParsed walked, identities, lexical⟩

private theorem parameterContext_mem_append {α : Type} (left right : List α) {entry : α}
    (member : entry ∈ left ++ right) : entry ∈ left ∨ entry ∈ right := by
  induction left with
  | nil => exact Or.inr (by simpa using member)
  | cons head tail ih =>
      have cases : entry = head ∨ entry ∈ tail ++ right := by
        simpa using member
      rcases cases with same | rest
      · exact Or.inl (by simp [same])
      · rcases ih rest with inTail | inRight
        · exact Or.inl (List.mem_cons_of_mem _ inTail)
        · exact Or.inr inRight

private theorem parameterContext_mem_append_left {α : Type} (left right : List α)
    {entry : α} (member : entry ∈ left) : entry ∈ left ++ right := by
  induction left with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with same | rest
      · subst entry
        exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (ih rest)

private theorem parameterContext_mem_append_right {α : Type} (left right : List α)
    {entry : α} (member : entry ∈ right) : entry ∈ left ++ right := by
  induction left with
  | nil => simpa using member
  | cons head tail ih => exact List.mem_cons_of_mem _ ih

private theorem parameterContext_mem_reverse {α : Type} (items : List α) {entry : α}
    (member : entry ∈ items) : entry ∈ items.reverse := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with same | rest
      · subst entry
        simpa [List.reverse_cons] using
          (parameterContext_mem_append_right tail.reverse [head] (by simp))
      · simpa [List.reverse_cons] using
          (parameterContext_mem_append_left tail.reverse [head] (ih rest))

theorem bindParameters_checked_context_lexical
    {fuel : Nat} {variables : List String} {nodes : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    {environment result : CBindingWalk.Environment}
    (typed : ExpansionLowering.readParameters fuel variables nodes = some parameters)
    (walked : CBindingWalk.bindParameters nodes environment = some result)
    (outerLexical : ∀ entry, entry ∈ environment → Lexical.identifier entry.name = true) :
    ∀ entry, entry ∈ result → Lexical.identifier entry.name = true := by
  obtain ⟨entries, _, resultEq, _, parametersLexical⟩ :=
    bindParameters_checked_context typed walked
  intro entry member
  rw [resultEq] at member
  rcases parameterContext_mem_append entries.reverse environment member with
    fromParameters | fromOuter
  · have originalMember : entry ∈ entries := by
      have reversedAgain := parameterContext_mem_reverse entries.reverse fromParameters
      simpa using reversedAgain
    exact parametersLexical entry originalMember
  · exact outerLexical entry fromOuter

theorem accepted_parameter_reference_lexical
    {fuel : Nat} {variables : List String} {nodes : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    {environment result : CBindingWalk.Environment}
    (typed : ExpansionLowering.readParameters fuel variables nodes = some parameters)
    (walked : CBindingWalk.bindParameters nodes environment = some result)
    (outerLexical : ∀ entry, entry ∈ environment → Lexical.identifier entry.name = true)
    (site : CBindingWalk.Site) (atom : CMacroCopy.Atom)
    (siteEnvironment : site.environment = result)
    (sameName : site.name = atom.name)
    (accepted : CBindingWalk.accepts site = true) :
    Lexical.identifier atom.name = true := by
  have contextLexical := bindParameters_checked_context_lexical typed walked outerLexical
  apply CBindingWalk.accepts_atom_lexical_of_environment site atom sameName accepted
  intro entry member
  rw [siteEnvironment] at member
  exact contextLexical entry member

theorem walked_parameter_reference_lexical
    {parameterFuel walkFuel : Nat} {variables : List String} {nodes : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    {outerEnvironment localEnvironment : CBindingWalk.Environment}
    (typed : ExpansionLowering.readParameters parameterFuel variables nodes =
      some parameters)
    (walkedParameters : CBindingWalk.bindParameters nodes outerEnvironment =
      some localEnvironment)
    (outerLexical : ∀ entry, entry ∈ outerEnvironment →
      Lexical.identifier entry.name = true)
    (definitions : CBindingWalk.Definitions) (atom : CMacroCopy.Atom)
    (selected : Nat) (site : CBindingWalk.Site)
    (originNone : atom.origin = none)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (walked : CBindingWalk.walk (walkFuel + 1) definitions localEnvironment
      (.atom atom selected) = some [site])
    (accepted : CBindingWalk.accepts site = true) :
    Lexical.identifier atom.name = true := by
  obtain ⟨actualEnvironment, originLookup, siteRow⟩ :=
    CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions localEnvironment
      atom selected [site] notLiteral walked
  have actualIsLocal : actualEnvironment = localEnvironment := by
    simpa [originNone] using originLookup.symm
  have siteIsLocal : site = ⟨atom.name, selected, localEnvironment, localEnvironment⟩ := by
    have rowEquality := congrArg List.head? siteRow
    have headEquality : site = ⟨atom.name, selected, actualEnvironment,
        localEnvironment⟩ := Option.some.inj (by simpa using rowEquality)
    simpa [actualIsLocal] using headEquality
  cases siteIsLocal
  exact accepted_parameter_reference_lexical typed walkedParameters outerLexical
    (⟨atom.name, selected, localEnvironment, localEnvironment⟩ : CBindingWalk.Site)
    atom rfl rfl accepted

theorem walked_global_parameter_reference_lexical
    {parameterFuel walkFuel : Nat} {forms : List Node}
    {builtins globalEnvironment outerEnvironment localEnvironment :
      CBindingWalk.Environment}
    {variables : List String} {nodes : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    (builtinsLexical : ∀ entry, entry ∈ builtins → Lexical.identifier entry.name = true)
    (globalBuild : CBindingWalk.globals forms builtins = some globalEnvironment)
    (outerIsGlobal : outerEnvironment = globalEnvironment)
    (typed : ExpansionLowering.readParameters parameterFuel variables nodes =
      some parameters)
    (walkedParameters : CBindingWalk.bindParameters nodes outerEnvironment =
      some localEnvironment)
    (definitions : CBindingWalk.Definitions) (atom : CMacroCopy.Atom)
    (selected : Nat) (site : CBindingWalk.Site)
    (originNone : atom.origin = none)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (walked : CBindingWalk.walk (walkFuel + 1) definitions localEnvironment
      (.atom atom selected) = some [site])
    (accepted : CBindingWalk.accepts site = true) :
    Lexical.identifier atom.name = true := by
  have outerLexical := CBindingWalk.globals_lexical forms builtins globalEnvironment
    builtinsLexical globalBuild
  have actualOuterLexical : ∀ entry, entry ∈ outerEnvironment →
      Lexical.identifier entry.name = true := by
    intro entry member
    rw [outerIsGlobal] at member
    exact outerLexical entry member
  exact walked_parameter_reference_lexical typed walkedParameters actualOuterLexical
    definitions atom selected site originNone notLiteral walked accepted

def letParts : List Node → Option (List Nat × List Node)
  | [] => some ([], [])
  | .list [.list [id, _], value] :: tail => do
    let id ← binder id
    let (ids, values) ← letParts tail
    pure (id :: ids, value :: values)
  | _ => none

/-- The nth decoded parallel-let binder and initializer come from the same
source binding row. This positional fact connects the decoder's reversed
identity environment, the typed binding reader's ordered columns, and
source-level path extraction without relying on binder spelling. -/
theorem letParts_get?_source_row {bindings : List Node} {ids : List Nat}
    {values : List Node} (decoded : letParts bindings = some (ids, values))
    (index identity : Nat) (value : Node)
    (identityAt : ids.get? index = some identity)
    (valueAt : values.get? index = some value) :
    ∃ binderNode typeNode,
      bindings.get? index = some (.list [.list [binderNode, typeNode], value]) ∧
      binder binderNode = some identity := by
  induction bindings generalizing ids values index with
  | nil =>
    simp [letParts] at decoded
    rcases decoded with ⟨rfl, rfl⟩
    simp at identityAt
  | cons row tail ih =>
    cases row with
    | atom atom selected => simp [letParts] at decoded
    | list rowItems =>
      cases rowItems with
      | nil => simp [letParts] at decoded
      | cons pair rest =>
        cases pair with
        | atom atom selected => simp [letParts] at decoded
        | list pairItems =>
          cases pairItems with
          | nil => simp [letParts] at decoded
          | cons binderNode pairRest =>
            cases pairRest with
            | nil => simp [letParts] at decoded
            | cons typeNode pairExtra =>
              cases pairExtra with
              | cons extra extraTail => simp [letParts] at decoded
              | nil =>
                cases rest with
                | nil => simp [letParts] at decoded
                | cons valueNode bindingTail =>
                  cases bindingTail with
                  | cons extra extraTail => simp [letParts] at decoded
                  | nil =>
                    cases binderResult : binder binderNode with
                    | none => simp [letParts, binderResult] at decoded
                    | some binderIdentity =>
                      cases tailResult : letParts tail with
                      | none => simp [letParts, binderResult, tailResult] at decoded
                      | some tailParts =>
                        rcases tailParts with ⟨tailIds, tailValues⟩
                        have decodedColumns :
                            (binderIdentity :: tailIds, valueNode :: tailValues) =
                              (ids, values) := by
                          simpa [letParts, binderResult, tailResult] using decoded
                        have idsAligned : binderIdentity :: tailIds = ids :=
                          congrArg Prod.fst decodedColumns
                        have valuesAligned : valueNode :: tailValues = values :=
                          congrArg Prod.snd decodedColumns
                        rw [← idsAligned] at identityAt
                        rw [← valuesAligned] at valueAt
                        cases index with
                        | zero =>
                          simp at identityAt valueAt
                          cases identityAt
                          cases valueAt
                          exact ⟨binderNode, typeNode, rfl, binderResult⟩
                        | succ index =>
                          simp only [List.get?_cons_succ] at identityAt valueAt
                          obtain ⟨sourceBinderNode, sourceTypeNode,
                            sourceRow, sourceBinder⟩ :=
                            ih tailResult index identityAt valueAt
                          exact ⟨sourceBinderNode, sourceTypeNode,
                            by simpa [List.get?] using sourceRow, sourceBinder⟩

/-- Typed binding reading and named let parsing preserve the same binder and
initializer sequences. -/
theorem letParts_of_readBindings
    {fuel : Nat} {variables : List String} {bindings : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)} {values : List Node}
    (parsed : ExpansionLowering.readBindings fuel variables bindings =
      some (parameters, values)) :
    letParts bindings = some (parameters.map Prod.fst, values) := by
  induction bindings generalizing fuel parameters values with
  | nil =>
      cases fuel with
      | zero => simp [ExpansionLowering.readBindings] at parsed
      | succ fuel =>
          simp [ExpansionLowering.readBindings] at parsed
          rcases parsed with ⟨rfl, rfl⟩
          rfl
  | cons node tail ih =>
      cases fuel with
      | zero => simp [ExpansionLowering.readBindings] at parsed
      | succ fuel =>
        cases node with
        | atom atom selected => simp [ExpansionLowering.readBindings] at parsed
        | list items =>
          cases items with
          | nil => simp [ExpansionLowering.readBindings] at parsed
          | cons binding rest =>
            cases binding with
            | atom atom selected => simp [ExpansionLowering.readBindings] at parsed
            | list pair =>
              cases pair with
              | nil => simp [ExpansionLowering.readBindings] at parsed
              | cons id pairRest =>
                cases pairRest with
                | nil => simp [ExpansionLowering.readBindings] at parsed
                | cons ty pairExtra =>
                  cases pairExtra with
                  | nil =>
                    cases rest with
                    | nil => simp [ExpansionLowering.readBindings] at parsed
                    | cons value bindingTail =>
                      cases bindingTail with
                      | nil =>
                        simp [ExpansionLowering.readBindings] at parsed
                        rcases parsed with ⟨idValue, idParsed, typeValue, _typeParsed,
                          tailResult, tailParsed, parsedEq⟩
                        rcases parsedEq with ⟨parametersEq, valuesEq⟩
                        rw [← parametersEq, ← valuesEq]
                        have tailParts := ih tailParsed
                        simp [letParts, idParsed, tailParts]
                      | cons extra extraTail =>
                        simp [ExpansionLowering.readBindings] at parsed
                  | cons extra extraTail => simp [ExpansionLowering.readBindings] at parsed

/-- A typed parallel-let reader result at index `i` and the named decoder's
initializer column at `i` identify one shared source binder row. The parsed
type is retained in the result alongside that row and identity. -/
theorem readBindings_get?_source_row {fuel : Nat} {variables : List String}
    {bindings : List Node} {parameters : List (Nat × NLisp.Surface.Ty)}
    {values : List Node}
    (parsed : ExpansionLowering.readBindings fuel variables bindings =
      some (parameters, values))
    (index identity : Nat) (type : NLisp.Surface.Ty) (value : Node)
    (parameterAt : parameters.get? index = some (identity, type))
    (valueAt : values.get? index = some value) :
    ∃ binderNode typeNode,
      bindings.get? index = some (.list [.list [binderNode, typeNode], value]) ∧
      binder binderNode = some identity ∧
      parameters.get? index = some (identity, type) := by
  have identityAt : (parameters.map Prod.fst).get? index = some identity := by
    simpa using congrArg (Option.map Prod.fst) parameterAt
  obtain ⟨binderNode, typeNode, rowAt, binderAt⟩ :=
    letParts_get?_source_row (letParts_of_readBindings parsed)
      index identity value identityAt valueAt
  exact ⟨binderNode, typeNode, rowAt, binderAt, parameterAt⟩

theorem letParts_lengths {bindings : List Node} {ids : List Nat} {values : List Node}
    (decoded : letParts bindings = some (ids, values)) : ids.length = values.length := by
  induction bindings generalizing ids values with
  | nil =>
      simp [letParts] at decoded
      cases decoded.1
      cases decoded.2
      rfl
  | cons head tail ih =>
      cases head with
      | atom atom selected => simp [letParts] at decoded
      | list items =>
          cases items with
          | nil => simp [letParts] at decoded
          | cons first rest =>
              cases rest with
              | nil => simp [letParts] at decoded
              | cons value extra =>
                  cases extra with
                  | cons extraHead extraTail => simp [letParts] at decoded
                  | nil =>
                      cases first with
                      | atom atom selected => simp [letParts] at decoded
                      | list pair =>
                          cases pair with
                          | nil => simp [letParts] at decoded
                          | cons id pairRest =>
                              cases pairRest with
                              | nil => simp [letParts] at decoded
                              | cons typ pairExtra =>
                                  cases pairExtra with
                                  | cons extraHead extraTail => simp [letParts] at decoded
                                  | nil =>
                                      cases hBinder : binder id with
                                      | none => simp [letParts, hBinder] at decoded
                                      | some binderId =>
                                          cases tailParts : letParts tail with
                                          | none => simp [letParts, hBinder, tailParts] at decoded
                                          | some parts =>
                                              rcases parts with ⟨tailIds, tailValues⟩
                                              have decodedParts :
                                                  some (binderId :: tailIds, value :: tailValues) =
                                                    some (ids, values) := by
                                                 simpa [letParts, hBinder, tailParts] using decoded
                                              have pairEq :
                                                  (binderId :: tailIds, value :: tailValues) =
                                                    (ids, values) := Option.some.inj decodedParts
                                              cases pairEq
                                              simp [ih tailParts]

def readPrimitive : Nat → Option Expr
  | 3 => some (.lam [0, 1] (.add (.var 0) (.var 1)))
  | 6 => some (.lam [0, 1] (.sub (.var 0) (.var 1)))
  | 9 => some (.lam [0, 1] (.mul (.var 0) (.var 1)))
  | 15 => some (.lam [0, 1] (.le (.var 0) (.var 1)))
  | 12 => some (.lam [0, 1]
      (.ite (.le (.var 1) (.var 0)) (.bool false) (.bool true)))
  | 18 => some (.lam [0, 1]
      (.ite (.le (.var 0) (.var 1)) (.bool false) (.bool true)))
  | 21 => some (.lam [0, 1] (.le (.var 1) (.var 0)))
  | 24 => some (.lam [0, 1] (.intEq (.var 0) (.var 1)))
  | 33 => some (.lam [0, 1]
      (.ite (.var 0) (.var 1) (.ite (.var 1) (.bool false) (.bool true))))
  | 36 => some (.lam [0] (.ite (.var 0) (.bool false) (.bool true)))
  | 39 => some (.lam [0, 1] (.floatBin .add (.var 0) (.var 1)))
  | 42 => some (.lam [0, 1] (.floatBin .sub (.var 0) (.var 1)))
  | 45 => some (.lam [0, 1] (.floatBin .mul (.var 0) (.var 1)))
  | 48 => some (.lam [0, 1] (.floatBin .div (.var 0) (.var 1)))
  | _ => none

/-- Primitive identities decode only to built-in lambda expressions, never
to a source local variable. This excludes the primitive fallback when
inverting a successful local-variable decode. -/
theorem readPrimitive_ne_var {index identity : Nat}
    (decoded : readPrimitive index = some (.var identity)) : False := by
  unfold readPrimitive at decoded
  split at decoded <;> simp_all

theorem readPrimitive_not_var {index identity : Nat} :
    readPrimitive index ≠ some (.var identity) := by
  intro decoded
  exact readPrimitive_ne_var decoded

theorem readPrimitive_ne_global {index globalIndex : Nat}
    (decoded : readPrimitive index = some (.global globalIndex)) : False := by
  unfold readPrimitive at decoded
  split at decoded <;> simp_all

/-- Primitive identities decode only to primitive functions, never to a
floating-point literal. This excludes the primitive fallback when inverting
an exact float result from `decodeExpr`. -/
theorem readPrimitive_ne_float {index : Nat} {value : Float}
    (decoded : readPrimitive index = some (.float value)) : False := by
  unfold readPrimitive at decoded
  split at decoded <;> simp_all

/-- An arbitrary primitive result cannot equal a floating-point literal. This
form is convenient when inversion exposes the primitive result separately
from the equality with the requested expression. -/
theorem readPrimitive_result_ne_float {index : Nat} {expression : Expr}
    {value : Float} (decoded : readPrimitive index = some expression)
    (shape : expression = .float value) : False := by
  exact readPrimitive_ne_float (decoded.trans (congrArg some shape))

/-- The primitive fallback cannot return a string literal. -/
theorem readPrimitive_ne_string {index : Nat} {value : String}
    (decoded : readPrimitive index = some (.string value)) : False := by
  unfold readPrimitive at decoded
  split at decoded <;> simp_all

/-- Primitive identities cannot decode to character literals. -/
theorem readPrimitive_ne_character {index : Nat} {value : Char}
    (decoded : readPrimitive index = some (.character value)) : False := by
  unfold readPrimitive at decoded
  split at decoded <;> simp_all

abbrev ExprListHead := ExpansionLowering.ExprListHead

abbrev classifyExprListHead := ExpansionLowering.classifyExprListHead

private def decodeLetManyStep (decode : Node → Option Expr)
    (decodeMany : List Node → Option (List Expr))
    (bindings : List Node) (body : Node) : Option Expr := do
  let (ids, values) ← letParts bindings
  let initializers ← decodeMany values
  let body ← decode body
  pure (.letMany ids initializers body)

def decodeMatchListStep (decode : Node → Option Expr)
    (empty head tail full : Node) : Option (Expr × Nat × Nat × Expr) := do
  let emptyValue ← decode empty
  let headIdentity ← binder head
  let tailIdentity ← binder tail
  let fullValue ← decode full
  pure (emptyValue, headIdentity, tailIdentity, fullValue)

private theorem decodeMatchListStep_inv
    {decode : Node → Option Expr} {empty head tail full : Node}
    {emptyValue : Expr} {headIdentity tailIdentity : Nat} {fullValue : Expr}
    (decoded : decodeMatchListStep decode empty head tail full =
      some (emptyValue, headIdentity, tailIdentity, fullValue)) :
    decode empty = some emptyValue ∧ binder head = some headIdentity ∧
      binder tail = some tailIdentity ∧ decode full = some fullValue := by
  unfold decodeMatchListStep at decoded
  rcases Option.bind_eq_some.mp decoded with ⟨parsedEmpty, emptyDecoded, headResult⟩
  rcases Option.bind_eq_some.mp headResult with ⟨parsedHead, headParsed, tailResult⟩
  rcases Option.bind_eq_some.mp tailResult with ⟨parsedTail, tailParsed, fullResult⟩
  rcases Option.bind_eq_some.mp fullResult with ⟨parsedFull, fullDecoded, tupleResult⟩
  have valuesEq : (parsedEmpty, parsedHead, parsedTail, parsedFull) =
      (emptyValue, headIdentity, tailIdentity, fullValue) := Option.some.inj tupleResult
  cases valuesEq
  exact ⟨emptyDecoded, headParsed, tailParsed, fullDecoded⟩

/-- One nonrecursive syntax-dispatch step. Recursive descent is supplied by
the caller, which keeps the application branch independently reducible. -/
private def decodeExprListStep (decode : Node → Option Expr)
    (decodeMany : List Node → Option (List Expr)) (head : Node)
    (tail : List Node) : Option Expr :=
  match classifyExprListHead head with
  | .lambda =>
    match tail with
    | [.list params, _, body] => do
      let ids ← parameterIds params
      let result ← decode body
      pure (.lam ids result)
    | _ => none
  | .ifThenElse =>
    match tail with
    | [condition, yes, no] => do
      let condition ← decode condition
      let yes ← decode yes
      let no ← decode no
      pure (.ite condition yes no)
    | _ => none
  | .letMany =>
    match tail with
    | [.list bindings, body] => decodeLetManyStep decode decodeMany bindings body
    | _ => none
  | .begin =>
    match tail with
    | first :: rest => do
      let first ← decode first
      let rest ← decodeMany rest
      pure (.begin first rest)
    | [] => none
  | .typeApp =>
    match tail with
    | fn :: _ => decode fn
    | [] => none
  | .nil =>
    match tail with | [_] => some .nil | _ => none
  | .none =>
    match tail with | [_] => some .none | _ => none
  | .cons =>
    match tail with
    | [_, headValue, tailValue] => do
      let headValue ← decode headValue
      let tailValue ← decode tailValue
      pure (.cons headValue tailValue)
    | _ => none
  | .some =>
    match tail with
    | [_, value] => (decode value).map Expr.some
    | _ => none
  | .matchExpr =>
    match tail with
    | target :: cases => do
      let target ← decode target
      match casesParts "Nil" "Cons" cases with
      | some (empty, [h, t], full) => do
        let (emptyValue, headIdentity, tailIdentity, fullValue) ←
          decodeMatchListStep decode empty h t full
        pure (.matchList target emptyValue headIdentity tailIdentity fullValue)
      | _ => do
        let (empty, [v], full) ← casesParts "None" "Some" cases | none
        let empty ← decode empty
        let v ← binder v
        let full ← decode full
        pure (.matchOption target empty v full)
    | [] => none
  | .application => do
    let function ← decode head
    let arguments ← decodeMany tail
    pure (.app function arguments)

private theorem decodeExprListStep_application
    {decode : Node → Option Expr} {decodeMany : List Node → Option (List Expr)}
    {head : Node} {tail : List Node}
    (classified : classifyExprListHead head = .application) :
    decodeExprListStep decode decodeMany head tail = (do
      let function ← decode head
      let arguments ← decodeMany tail
      pure (.app function arguments)) := by
  simp [decodeExprListStep, classified]

private theorem decodeExprListStep_some
    {decode : Node → Option Expr} {decodeMany : List Node → Option (List Expr)}
    {head : Node} {typeNode valueNode : Node}
    (classified : classifyExprListHead head = .some) :
    decodeExprListStep decode decodeMany head [typeNode, valueNode] =
      (decode valueNode).map Expr.some := by
  simp [decodeExprListStep, classified]

private theorem decodeExprListStep_cons
    {decode : Node → Option Expr} {decodeMany : List Node → Option (List Expr)}
    {head : Node} {typeNode headNode tailNode : Node}
    (classified : classifyExprListHead head = .cons) :
    decodeExprListStep decode decodeMany head [typeNode, headNode, tailNode] = (do
      let decodedHead ← decode headNode
      let decodedTail ← decode tailNode
      pure (.cons decodedHead decodedTail)) := by
  simp [decodeExprListStep, classified]

private theorem decodeExprListStep_ifThenElse
    {decode : Node → Option Expr} {decodeMany : List Node → Option (List Expr)}
    {head conditionNode yesNode noNode : Node}
    (classified : classifyExprListHead head = .ifThenElse) :
    decodeExprListStep decode decodeMany head [conditionNode, yesNode, noNode] = (do
      let condition ← decode conditionNode
      let yes ← decode yesNode
      let no ← decode noNode
      pure (.ite condition yes no)) := by
  simp [decodeExprListStep, classified]

private theorem decodeExprListStep_begin
    {decode : Node → Option Expr} {decodeMany : List Node → Option (List Expr)}
    {head firstNode : Node} {restNodes : List Node}
    (classified : classifyExprListHead head = .begin) :
    decodeExprListStep decode decodeMany head (firstNode :: restNodes) = (do
      let first ← decode firstNode
      let rest ← decodeMany restNodes
      pure (.begin first rest)) := by
  simp [decodeExprListStep, classified]

private theorem decodeExprListStep_nil
    {decode : Node → Option Expr} {decodeMany : List Node → Option (List Expr)}
    {head typeNode : Node}
    (classified : classifyExprListHead head = .nil) :
    decodeExprListStep decode decodeMany head [typeNode] = some .nil := by
  simp [decodeExprListStep, classified]

private theorem decodeExprListStep_lambda
    {decode : Node → Option Expr} {decodeMany : List Node → Option (List Expr)}
    {head resultNode bodyNode : Node} {params : List Node}
    (classified : classifyExprListHead head = .lambda) :
    decodeExprListStep decode decodeMany head [.list params, resultNode, bodyNode] = (do
      let ids ← parameterIds params
      let body ← decode bodyNode
      pure (.lam ids body)) := by
  simp [decodeExprListStep, classified]

private theorem decodeExprListStep_letMany
    {decode : Node → Option Expr} {decodeMany : List Node → Option (List Expr)}
    {head body : Node} {bindings : List Node}
    (classified : classifyExprListHead head = .letMany) :
    decodeExprListStep decode decodeMany head [.list bindings, body] =
      decodeLetManyStep decode decodeMany bindings body := by
  simp [decodeExprListStep, classified, decodeLetManyStep]

private theorem decodeExprListStep_none
    {decode : Node → Option Expr} {decodeMany : List Node → Option (List Expr)}
    {head typeNode : Node}
    (classified : classifyExprListHead head = .none) :
    decodeExprListStep decode decodeMany head [typeNode] = some .none := by
  simp [decodeExprListStep, classified]

mutual
def decodeLetMany : Nat → List Header → List Node → Node → Option Expr
  | 0, _, _, _ => none
  | fuel + 1, headers, bindings, body => do
    let (ids, values) ← letParts bindings
    let initializers ← decodeExprs fuel headers values
    let body ← decodeExpr fuel headers body
    pure (.letMany ids initializers body)

def decodeExpr : Nat → List Header → Node → Option Expr
  | 0, _, _ => none
  | fuel + 1, headers, node =>
    match node with
    | .atom a selected =>
      if a.name = "true" then if selected = 0 then some (.bool true) else none
      else if a.name = "false" then if selected = 0 then some (.bool false) else none
      else if a.name = "unit" then if selected = 0 then some .unit else none
      else if a.name.startsWith "\"" then
        if selected = 0 then (Lexical.readStringLiteral a.name).map Expr.string else none
      else if a.name.startsWith "#\\" then
        if selected = 0 then (Lexical.readCharacterLiteral a.name).map Expr.character else none
      else if Lexical.floatLiteral a.name.toList then
        if selected = 0 then (Lexical.readFloatLiteral a.name).map Expr.float else none
      else if Lexical.integerLiteral a.name.toList then
        if selected = 0 then a.name.toInt?.map Expr.int else none
      else if Lexical.identifier a.name then
        match globalIndex selected headers with
        | some index => some (.global index)
        | none => match readPrimitive selected with
          | some primitive => some primitive
          | none => some (.var selected)
      else none
    | .list (head :: tail) =>
      decodeExprListStep (decodeExpr fuel headers) (decodeExprs fuel headers) head tail
    | .list [] => none

def decodeExprs : Nat → List Header → List Node → Option (List Expr)
  | 0, _, _ => none
  | fuel + 1, headers, nodes =>
    match nodes with
    | [] => some []
    | node :: tail => return (← decodeExpr fuel headers node) :: (← decodeExprs fuel headers tail)
end

/-- A lexical identifier with no matching global or primitive identity falls
back to the source-selected local identity. This equation is the leaf rule
used by compositional certificate generation. -/
theorem decodeExpr_atom_local_of_facts
    {fuel : Nat} {headers : List Header} {atom : CMacroCopy.Atom} {selected : Nat}
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : atom.name.startsWith "\"" = false)
    (notCharacter : atom.name.startsWith "#\\" = false)
    (notFloat : Lexical.floatLiteral atom.name.toList = false)
    (notInteger : Lexical.integerLiteral atom.name.toList = false)
    (identifier : Lexical.identifier atom.name = true)
    (globalMissing : globalIndex selected headers = none)
    (primitiveMissing : readPrimitive selected = none) :
    decodeExpr (fuel + 1) headers (.atom atom selected) = some (.var selected) := by
  simp [decodeExpr, notTrue, notFalse, notUnit, notString, notCharacter,
    notFloat, notInteger, identifier, globalMissing, primitiveMissing]

/-- A source-selected global identity takes the global branch of the ordered
atom decoder once the earlier literal branches are excluded. -/
theorem decodeExpr_atom_global_of_facts
    {fuel : Nat} {headers : List Header} {atom : CMacroCopy.Atom}
    {selected index : Nat}
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : atom.name.startsWith "\"" = false)
    (notCharacter : atom.name.startsWith "#\\" = false)
    (notFloat : Lexical.floatLiteral atom.name.toList = false)
    (notInteger : Lexical.integerLiteral atom.name.toList = false)
    (identifier : Lexical.identifier atom.name = true)
    (globalFound : globalIndex selected headers = some index) :
    decodeExpr (fuel + 1) headers (.atom atom selected) = some (.global index) := by
  simp [decodeExpr, notTrue, notFalse, notUnit, notString, notCharacter,
    notFloat, notInteger, identifier, globalFound]

/-- A lambda result from the ordered atom decoder must have come through the
primitive table. Literal, keyword, and global branches cannot produce a
lambda, so the exact result exposes `readPrimitive` directly. -/
theorem decodeExpr_atom_lambda_readPrimitive {fuel : Nat} {headers : List Header}
    {atom : CMacroCopy.Atom} {selected : Nat} {parameters : List Nat}
    {body : Expr}
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) =
      some (.lam parameters body)) :
    readPrimitive selected = some (.lam parameters body) := by
  simp only [decodeExpr] at decoded
  repeat (first | split at decoded | simp_all)

/-- Exact float output from the ordered atom decoder identifies the parser
result and excludes every earlier literal branch. -/
theorem decodeExpr_atom_float_result_inv {fuel : Nat} {headers : List Header}
    {atom : CMacroCopy.Atom} {selected : Nat} {value : Float}
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) = some (.float value)) :
    Lexical.readFloatLiteral atom.name = some value ∧
      atom.name.startsWith "\"" = false ∧ atom.name.startsWith "#\\" = false ∧
      atom.name ≠ "true" ∧ atom.name ≠ "false" ∧ atom.name ≠ "unit" := by
  simp only [decodeExpr] at decoded
  repeat (first | split at decoded | simp_all)
  all_goals
    try
      apply False.elim
      apply readPrimitive_ne_float
      assumption
  all_goals
    try
      injection decoded with shape
      cases shape
  all_goals
    try simp_all

/-- Exact string output from the ordered atom decoder identifies the parser
result and records the prefix facts required to use the checker-driven leaf. -/
theorem decodeExpr_atom_string_result_inv {fuel : Nat} {headers : List Header}
    {atom : CMacroCopy.Atom} {selected : Nat} {value : String}
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) = some (.string value)) :
    Lexical.readStringLiteral atom.name = some value ∧ selected = 0 ∧
      atom.name.startsWith "\"" = true ∧ atom.name ≠ "true" ∧
      atom.name ≠ "false" ∧ atom.name ≠ "unit" := by
  simp only [decodeExpr] at decoded
  repeat (first | split at decoded | simp_all)
  all_goals
    try
      apply False.elim
      apply readPrimitive_ne_string
      assumption
  all_goals
    try
      injection decoded with shape
      cases shape
  all_goals
    try simp_all [decodeExpr, readPrimitive]

/-- Exact character output from the ordered atom decoder identifies the
literal parser result and proves that the earlier quoted-string branch did
not consume the atom. -/
theorem decodeExpr_atom_character_result_inv {fuel : Nat} {headers : List Header}
    {atom : CMacroCopy.Atom} {selected : Nat} {value : Char}
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) = some (.character value)) :
    Lexical.readCharacterLiteral atom.name = some value ∧ selected = 0 ∧
      atom.name.startsWith "\"" = false ∧ atom.name.startsWith "#\\" = true := by
  simp only [decodeExpr] at decoded
  repeat (first | split at decoded | simp_all)
  all_goals
    try
      apply False.elim
      apply readPrimitive_ne_character
      assumption
  all_goals
    try
      injection decoded with shape
      cases shape
  all_goals
    try simp_all [decodeExpr, readPrimitive]

/-- A successful global result from the ordered atom decoder proves that the
atom spelling passed the identifier branch. -/
theorem decodeExpr_atom_global_result_inv {fuel : Nat} {headers : List Header}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) =
      some (.global index)) :
    Lexical.identifier atom.name = true := by
  simp only [decodeExpr] at decoded
  repeat (first | split at decoded | simp_all)
  all_goals
    try
      apply False.elim
      apply readPrimitive_ne_global
      assumption
  all_goals
    try injection decoded with shape
    try cases shape
  all_goals simp_all


private theorem decodeExpr_list_step
    {fuel : Nat} {headers : List Header} {head : Node} {tail : List Node} :
    decodeExpr (fuel + 1) headers (.list (head :: tail)) =
      decodeExprListStep (decodeExpr fuel headers) (decodeExprs fuel headers) head tail := by
  rfl

/-- Explicit type applications are erased by the operational decoder: the
function child alone determines the named expression. -/
theorem decodeExpr_list_typeApp
    {fuel : Nat} {headers : List Header} {head function : Node} {arguments : List Node}
    (classified : classifyExprListHead head = .typeApp) :
    decodeExpr (fuel + 1) headers (.list (head :: function :: arguments)) =
      decodeExpr fuel headers function := by
  rw [decodeExpr_list_step]
  simp [decodeExprListStep, classified]

/-- The typed let branch delegates to the recursive let decoder. -/
theorem decodeExpr_list_letMany
    {fuel : Nat} {headers : List Header} {head body : Node} {bindings : List Node}
    (classified : classifyExprListHead head = .letMany) :
    decodeExpr (fuel + 1) headers (.list (head :: [.list bindings, body])) =
      decodeLetMany (fuel + 1) headers bindings body := by
  rw [decodeExpr_list_step, decodeExprListStep_letMany classified]
  rfl

/-- A successful let decode exposes the parsed binder/value lists and both
recursive decoder results. -/
theorem decodeLetMany_inv
    {fuel : Nat} {headers : List Header} {bindings : List Node} {bodyNode : Node}
    {ids : List Nat} {initializers : List Expr} {body : Expr}
    (decoded : decodeLetMany (fuel + 1) headers bindings bodyNode =
      some (.letMany ids initializers body)) :
    ∃ values, letParts bindings = some (ids, values) ∧
      decodeExprs fuel headers values = some initializers ∧
      decodeExpr fuel headers bodyNode = some body := by
  unfold decodeLetMany at decoded
  cases parts : letParts bindings with
  | none => simp [parts] at decoded
  | some pair =>
    rcases pair with ⟨parsedIds, values⟩
    cases initializersResult : decodeExprs fuel headers values with
    | none => simp [parts, initializersResult] at decoded
    | some parsedInitializers =>
      cases bodyResult : decodeExpr fuel headers bodyNode with
      | none => simp [parts, initializersResult, bodyResult] at decoded
      | some parsedBody =>
        have resultEq : Expr.letMany parsedIds parsedInitializers parsedBody =
            Expr.letMany ids initializers body := by
          simpa [parts, initializersResult, bodyResult] using decoded
        injection resultEq with idsEq initializersEq bodyEq
        subst ids
        subst initializers
        subst body
        exact ⟨values, by simpa [parts] using parts,
          by simpa [initializersResult] using initializersResult,
          by simpa [bodyResult] using bodyResult⟩

theorem decodeExpr_list_letMany_inv
    {fuel : Nat} {headers : List Header} {head bodyNode : Node}
    {bindings : List Node} {ids : List Nat} {initializers : List Expr} {body : Expr}
    (classified : classifyExprListHead head = .letMany)
    (decoded : decodeExpr (fuel + 1) headers
      (.list (head :: [.list bindings, bodyNode])) =
        some (.letMany ids initializers body)) :
    ∃ values, letParts bindings = some (ids, values) ∧
      decodeExprs fuel headers values = some initializers ∧
      decodeExpr fuel headers bodyNode = some body := by
  rw [decodeExpr_list_letMany classified] at decoded
  exact decodeLetMany_inv decoded

/-- Given the shared list-case parse, a successful list-match decode exposes
the target, empty-case, and full-case recursive decodes. -/
theorem decodeExpr_list_matchList
    {fuel : Nat} {headers : List Header} {head targetNode : Node} {cases : List Node}
    {emptyNode headNode tailNode fullNode : Node}
    (classified : classifyExprListHead head = .matchExpr)
    (parsedCases : ExpansionLowering.casesParts "Nil" "Cons" cases =
      Option.some (emptyNode, [headNode, tailNode], fullNode)) :
    decodeExpr (fuel + 1) headers (.list (head :: targetNode :: cases)) = (do
      let target ← decodeExpr fuel headers targetNode
      let (empty, headId, tailId, full) ← decodeMatchListStep
        (decodeExpr fuel headers) emptyNode headNode tailNode fullNode
      pure (Expr.matchList target empty headId tailId full)) := by
  rw [decodeExpr_list_step]
  simp [decodeExprListStep, classified, parsedCases, decodeMatchListStep]

theorem decodeExpr_list_matchList_inv
    {fuel : Nat} {headers : List Header} {head targetNode : Node} {cases : List Node}
    {emptyNode headNode tailNode fullNode : Node}
    {target empty full : Expr} {headIdentity tailIdentity : Nat}
    (classified : classifyExprListHead head = .matchExpr)
    (parsedCases : casesParts "Nil" "Cons" cases =
      some (emptyNode, [headNode, tailNode], fullNode))
    (decoded : decodeExpr (fuel + 1) headers (.list (head :: targetNode :: cases)) =
      some (.matchList target empty headIdentity tailIdentity full)) :
    decodeExpr fuel headers targetNode = some target ∧
      decodeExpr fuel headers emptyNode = some empty ∧
      binder headNode = some headIdentity ∧ binder tailNode = some tailIdentity ∧
      decodeExpr fuel headers fullNode = some full := by
  rw [decodeExpr_list_step] at decoded
  simp only [decodeExprListStep, classified, parsedCases] at decoded
  rcases Option.bind_eq_some.mp decoded with ⟨parsedTarget, targetDecoded, childrenResult⟩
  rcases Option.bind_eq_some.mp childrenResult with ⟨parsedChildren, childrenDecoded, matchResult⟩
  rcases parsedChildren with ⟨parsedEmpty, parsedHead, parsedTail, parsedFull⟩
  have resultEq : Expr.matchList parsedTarget parsedEmpty parsedHead parsedTail parsedFull =
      Expr.matchList target empty headIdentity tailIdentity full :=
    Option.some.inj matchResult
  injection resultEq with targetEq emptyEq headEq tailEq fullEq
  have childResults := decodeMatchListStep_inv childrenDecoded
  rw [headEq, tailEq] at childResults
  exact ⟨targetEq ▸ targetDecoded, emptyEq ▸ childResults.1,
    childResults.2.1, childResults.2.2.1, fullEq ▸ childResults.2.2.2⟩

/-- Option-match decoding is reached after the list-case parser fails; its
successful result exposes the target, None case, Some binder, and body. -/
theorem decodeExpr_list_matchOption
    {fuel : Nat} {headers : List Header} {head targetNode : Node} {cases : List Node}
    {emptyNode valueNode fullNode : Node}
    (classified : classifyExprListHead head = .matchExpr)
    (listCases : ExpansionLowering.casesParts "Nil" "Cons" cases = none)
    (parsedCases : ExpansionLowering.casesParts "None" "Some" cases =
      some (emptyNode, [valueNode], fullNode)) :
    decodeExpr (fuel + 1) headers (.list (head :: targetNode :: cases)) = (do
      let target ← decodeExpr fuel headers targetNode
      let empty ← decodeExpr fuel headers emptyNode
      let valueId ← binder valueNode
      let full ← decodeExpr fuel headers fullNode
      pure (Expr.matchOption target empty valueId full)) := by
  rw [decodeExpr_list_step]
  simp [decodeExprListStep, classified, listCases, parsedCases]

theorem decodeExpr_list_matchOption_inv
    {fuel : Nat} {headers : List Header} {head targetNode : Node} {cases : List Node}
    {emptyNode valueNode fullNode : Node}
    {target empty full : Expr} {valueIdentity : Nat}
    (classified : classifyExprListHead head = .matchExpr)
    (parsedCases : ExpansionLowering.casesParts "None" "Some" cases =
      some (emptyNode, [valueNode], fullNode))
    (decoded : decodeExpr (fuel + 1) headers (.list (head :: targetNode :: cases)) =
      some (.matchOption target empty valueIdentity full)) :
    decodeExpr fuel headers targetNode = some target ∧
      decodeExpr fuel headers emptyNode = some empty ∧
      binder valueNode = some valueIdentity ∧
      decodeExpr fuel headers fullNode = some full := by
  have listCases : ExpansionLowering.casesParts "Nil" "Cons" cases = Option.none := by
    cases h : ExpansionLowering.casesParts "Nil" "Cons" cases with
    | none => rfl
    | some parsed =>
        rcases parsed with ⟨nilNode, consBinders, consBody⟩
        exact False.elim (ExpansionLowering.casesParts_list_option_disjoint parsedCases h)
  rw [decodeExpr_list_step] at decoded
  simp only [decodeExprListStep, classified, listCases, parsedCases] at decoded
  rcases Option.bind_eq_some.mp decoded with ⟨parsedTarget, targetDecoded, childrenResult⟩
  rcases Option.bind_eq_some.mp childrenResult with ⟨parsedCaseTriple, casesDecoded, valueResult⟩
  have casesEq := Option.some.inj casesDecoded
  rcases casesEq with ⟨rfl, rfl, rfl⟩
  rcases Option.bind_eq_some.mp valueResult with ⟨parsedEmpty, emptyDecoded, valueResult⟩
  rcases Option.bind_eq_some.mp valueResult with ⟨parsedValue, valueParsed, fullResult⟩
  rcases Option.bind_eq_some.mp fullResult with ⟨parsedFull, fullDecoded, result⟩
  have resultEq : Expr.matchOption parsedTarget parsedEmpty parsedValue parsedFull =
      Expr.matchOption target empty valueIdentity full := Option.some.inj result
  injection resultEq with targetEq emptyEq valueEq fullEq
  exact ⟨targetEq ▸ targetDecoded, emptyEq ▸ emptyDecoded,
    valueEq ▸ valueParsed, fullEq ▸ fullDecoded⟩


/-- The generic application branch of the production decoder exposes the
successful function and argument decoders while keeping recursive children
opaque. -/
theorem decodeExpr_list_application
    {fuel : Nat} {headers : List Header} {head : Node} {tail : List Node}
    (classified : classifyExprListHead head = .application) :
    decodeExpr (fuel + 1) headers (.list (head :: tail)) = (do
      let function ← decodeExpr fuel headers head
      let arguments ← decodeExprs fuel headers tail
      pure (.app function arguments)) := by
  rw [decodeExpr_list_step, decodeExprListStep_application classified]

/-- A successful application decode yields the exact function and argument
decoder equations consumed by the parent branch. -/
theorem decodeExpr_list_application_inv
    {fuel : Nat} {headers : List Header} {head : Node} {tail : List Node}
    {function : Expr} {arguments : List Expr}
    (classified : classifyExprListHead head = .application)
    (decoded : decodeExpr (fuel + 1) headers (.list (head :: tail)) =
      some (.app function arguments)) :
    decodeExpr fuel headers head = some function ∧
      decodeExprs fuel headers tail = some arguments := by
  rw [decodeExpr_list_application classified] at decoded
  rcases Option.bind_eq_some.mp decoded with ⟨decodedFunction, functionResult, argumentResult⟩
  rcases Option.bind_eq_some.mp argumentResult with
    ⟨decodedArguments, argumentsResult, applicationResult⟩
  have resultEq : Expr.app decodedFunction decodedArguments = Expr.app function arguments :=
    Option.some.inj applicationResult
  cases resultEq
  exact ⟨functionResult, argumentsResult⟩

/-- The `.some` constructor branch decodes its value child independently of
the type annotation, whose validation belongs to the typed source checker. -/
theorem decodeExpr_list_some
    {fuel : Nat} {headers : List Header} {head typeNode valueNode : Node}
    (classified : classifyExprListHead head = .some) :
    decodeExpr (fuel + 1) headers (.list (head :: [typeNode, valueNode])) =
      (decodeExpr fuel headers valueNode).map Expr.some := by
  rw [decodeExpr_list_step, decodeExprListStep_some classified]

theorem decodeExpr_list_some_inv
    {fuel : Nat} {headers : List Header} {head typeNode valueNode : Node}
    {value : Expr}
    (classified : classifyExprListHead head = ExprListHead.some)
    (decoded : decodeExpr (fuel + 1) headers
      (.list (head :: [typeNode, valueNode])) = some (.some value)) :
    decodeExpr fuel headers valueNode = some value := by
  rw [decodeExpr_list_some classified] at decoded
  cases result : decodeExpr fuel headers valueNode with
  | none => simp [result] at decoded
  | some expression =>
      simp only [result, Option.map, Option.some.injEq] at decoded
      cases decoded
      rfl

/-- The `.cons` decoder branch exposes its head and tail recursive decodes. -/
theorem decodeExpr_list_cons
    {fuel : Nat} {headers : List Header}
    {head typeNode headNode tailNode : Node}
    (classified : classifyExprListHead head = .cons) :
    decodeExpr (fuel + 1) headers
      (.list (head :: [typeNode, headNode, tailNode])) = (do
        let decodedHead ← decodeExpr fuel headers headNode
        let decodedTail ← decodeExpr fuel headers tailNode
        pure (.cons decodedHead decodedTail)) := by
  rw [decodeExpr_list_step, decodeExprListStep_cons classified]

theorem decodeExpr_list_cons_inv
    {fuel : Nat} {headers : List Header}
    {head typeNode headNode tailNode : Node} {headValue tailValue : Expr}
    (classified : classifyExprListHead head = .cons)
    (decoded : decodeExpr (fuel + 1) headers
      (.list (head :: [typeNode, headNode, tailNode])) =
        some (.cons headValue tailValue)) :
    decodeExpr fuel headers headNode = some headValue ∧
      decodeExpr fuel headers tailNode = some tailValue := by
  rw [decodeExpr_list_cons classified] at decoded
  rcases Option.bind_eq_some.mp decoded with ⟨decodedHead, headDecoded, tailResult⟩
  rcases Option.bind_eq_some.mp tailResult with ⟨decodedTail, tailDecoded, consResult⟩
  have valuesEq : Expr.cons decodedHead decodedTail = Expr.cons headValue tailValue :=
    Option.some.inj consResult
  injection valuesEq with headEq tailEq
  exact ⟨headEq ▸ headDecoded, tailEq ▸ tailDecoded⟩

/-- The conditional decoder branch exposes its condition, yes, and no decodes. -/
theorem decodeExpr_list_ifThenElse
    {fuel : Nat} {headers : List Header}
    {head conditionNode yesNode noNode : Node}
    (classified : classifyExprListHead head = .ifThenElse) :
    decodeExpr (fuel + 1) headers
      (.list (head :: [conditionNode, yesNode, noNode])) = (do
        let condition ← decodeExpr fuel headers conditionNode
        let yes ← decodeExpr fuel headers yesNode
        let no ← decodeExpr fuel headers noNode
        pure (.ite condition yes no)) := by
  rw [decodeExpr_list_step, decodeExprListStep_ifThenElse classified]

theorem decodeExpr_list_ifThenElse_inv
    {fuel : Nat} {headers : List Header}
    {head conditionNode yesNode noNode : Node}
    {condition yes no : Expr}
    (classified : classifyExprListHead head = .ifThenElse)
    (decoded : decodeExpr (fuel + 1) headers
      (.list (head :: [conditionNode, yesNode, noNode])) = some (.ite condition yes no)) :
    decodeExpr fuel headers conditionNode = some condition ∧
      decodeExpr fuel headers yesNode = some yes ∧
      decodeExpr fuel headers noNode = some no := by
  rw [decodeExpr_list_ifThenElse classified] at decoded
  rcases Option.bind_eq_some.mp decoded with ⟨decodedCondition, conditionDecoded, yesResult⟩
  rcases Option.bind_eq_some.mp yesResult with ⟨decodedYes, yesDecoded, noResult⟩
  rcases Option.bind_eq_some.mp noResult with ⟨decodedNo, noDecoded, iteResult⟩
  have valuesEq : Expr.ite decodedCondition decodedYes decodedNo = Expr.ite condition yes no :=
    Option.some.inj iteResult
  injection valuesEq with conditionEq yesEq noEq
  exact ⟨conditionEq ▸ conditionDecoded, yesEq ▸ yesDecoded, noEq ▸ noDecoded⟩

/-- The `begin` decoder branch exposes its first expression and remaining
expression-list decodes. -/
theorem decodeExpr_list_begin
    {fuel : Nat} {headers : List Header} {head firstNode : Node}
    {restNodes : List Node}
    (classified : classifyExprListHead head = .begin) :
    decodeExpr (fuel + 1) headers (.list (head :: firstNode :: restNodes)) = (do
      let first ← decodeExpr fuel headers firstNode
      let rest ← decodeExprs fuel headers restNodes
      pure (.begin first rest)) := by
  rw [decodeExpr_list_step, decodeExprListStep_begin classified]

theorem decodeExpr_list_begin_inv
    {fuel : Nat} {headers : List Header} {head firstNode : Node}
    {restNodes : List Node} {first : Expr} {rest : List Expr}
    (classified : classifyExprListHead head = .begin)
    (decoded : decodeExpr (fuel + 1) headers
      (.list (head :: firstNode :: restNodes)) = some (.begin first rest)) :
    decodeExpr fuel headers firstNode = some first ∧
      decodeExprs fuel headers restNodes = some rest := by
  rw [decodeExpr_list_begin classified] at decoded
  rcases Option.bind_eq_some.mp decoded with ⟨decodedFirst, firstDecoded, restResult⟩
  rcases Option.bind_eq_some.mp restResult with ⟨decodedRest, restDecoded, beginResult⟩
  have valuesEq : Expr.begin decodedFirst decodedRest = Expr.begin first rest :=
    Option.some.inj beginResult
  injection valuesEq with firstEq restEq
  exact ⟨firstEq ▸ firstDecoded, restEq ▸ restDecoded⟩

/-- The nil decoder branch ignores its type node; the typed checker validates
that annotation separately. -/
theorem decodeExpr_list_nil
    {fuel : Nat} {headers : List Header} {head typeNode : Node}
    (classified : classifyExprListHead head = .nil) :
    decodeExpr (fuel + 1) headers (.list (head :: [typeNode])) = some .nil := by
  rw [decodeExpr_list_step, decodeExprListStep_nil classified]

/-- The none decoder branch ignores its type node; the typed checker validates
that annotation separately. -/
theorem decodeExpr_list_none
    {fuel : Nat} {headers : List Header} {head typeNode : Node}
    (classified : classifyExprListHead head = .none) :
    decodeExpr (fuel + 1) headers (.list (head :: [typeNode])) = some .none := by
  rw [decodeExpr_list_step, decodeExprListStep_none classified]

/-- The lambda decoder exposes its parameter identities and body decode. -/
theorem decodeExpr_list_lambda
    {fuel : Nat} {headers : List Header} {head : Node}
    {params : List Node} {resultNode bodyNode : Node}
    (classified : classifyExprListHead head = .lambda) :
    decodeExpr (fuel + 1) headers
      (.list (head :: [.list params, resultNode, bodyNode])) = (do
        let ids ← parameterIds params
        let body ← decodeExpr fuel headers bodyNode
        pure (.lam ids body)) := by
  rw [decodeExpr_list_step, decodeExprListStep_lambda classified]

theorem decodeExpr_list_lambda_inv
    {fuel : Nat} {headers : List Header} {head : Node}
    {params : List Node} {resultNode bodyNode : Node}
    {ids : List Nat} {body : Expr}
    (classified : classifyExprListHead head = .lambda)
    (decoded : decodeExpr (fuel + 1) headers
      (.list (head :: [.list params, resultNode, bodyNode])) = some (.lam ids body)) :
    parameterIds params = some ids ∧ decodeExpr fuel headers bodyNode = some body := by
  rw [decodeExpr_list_lambda classified] at decoded
  rcases Option.bind_eq_some.mp decoded with ⟨decodedIds, idsDecoded, bodyResult⟩
  rcases Option.bind_eq_some.mp bodyResult with ⟨decodedBody, bodyDecoded, lamResult⟩
  have valuesEq : Expr.lam decodedIds decodedBody = Expr.lam ids body :=
    Option.some.inj lamResult
  injection valuesEq with idsEq bodyEq
  exact ⟨idsEq ▸ idsDecoded, bodyEq ▸ bodyDecoded⟩

/-- When the C source checker classifies an atom as a local reference, its
binding identity lowers to the same PolyIR de Bruijn index. -/
theorem checked_local_atom_lowering {fuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {allowInference : Bool}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    (distinctLocals : DistinctIds locals)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals
      allowInference (.atom atom selected) (.var index) = true) :
    lower locals (.var selected) = PolyIR.erase (.var index) := by
  have selectedIndex : locals[index]? = some selected := by
    change decide (locals[index]? = some selected) = true at checked
    exact of_decide_eq_true checked
  calc
    lower locals (.var selected) = .var index :=
      lower_var_eq_of_getElem? distinctLocals selectedIndex
    _ = PolyIR.erase (.var index) := rfl

theorem decodeExprs_length {fuel : Nat} {headers : List Header} {nodes : List Node}
    {expressions : List Expr}
    (decoded : decodeExprs fuel headers nodes = some expressions) :
    expressions.length = nodes.length := by
  induction nodes generalizing fuel expressions with
  | nil =>
      cases fuel with
      | zero => simp [decodeExprs] at decoded
      | succ fuel => simp [decodeExprs] at decoded; subst expressions; rfl
  | cons node tail ih =>
      cases fuel with
      | zero => simp [decodeExprs] at decoded
      | succ fuel =>
          cases expressionResult : decodeExpr fuel headers node with
          | none => simp [decodeExprs, expressionResult] at decoded
          | some expression =>
              cases tailResult : decodeExprs fuel headers tail with
              | none => simp [decodeExprs, expressionResult, tailResult] at decoded
              | some tailExpressions =>
                  have decodedTail : decodeExprs fuel headers tail = some tailExpressions := tailResult
                  have lengthTail := ih decodedTail
                  have decodedEq : expressions = expression :: tailExpressions := by
                    simpa [decodeExprs, expressionResult, tailResult] using decoded.symm
                  subst expressions
                  simp [lengthTail]

theorem decodeLetMany_lengths {fuel : Nat} {headers : List Header}
    {bindings : List Node} {body : Node} {ids : List Nat}
    {initializers : List Expr} {decodedBody : Expr}
    (decoded : decodeLetMany fuel headers bindings body =
      some (Expr.letMany ids initializers decodedBody)) :
    ids.length = initializers.length := by
  cases fuel with
  | zero => simp [decodeLetMany] at decoded
  | succ fuel =>
      cases parts : letParts bindings with
      | none => simp [decodeLetMany, parts] at decoded
      | some pair =>
          rcases pair with ⟨partIds, values⟩
          cases expressions : decodeExprs fuel headers values with
          | none => simp [decodeLetMany, parts, expressions] at decoded
          | some partInitializers =>
              cases bodyResult : decodeExpr fuel headers body with
              | none => simp [decodeLetMany, parts, expressions, bodyResult] at decoded
              | some partBody =>
                  have resultEq :
                      Expr.letMany partIds partInitializers partBody =
                        Expr.letMany ids initializers decodedBody := by
                    simpa [decodeLetMany, parts, expressions, bodyResult] using decoded
                  cases resultEq
                  have idsLength := letParts_lengths parts
                  have initializersLength := decodeExprs_length expressions
                  omega

mutual
def letLayoutsAligned : Expr → Bool
  | .var _ | .global _ | .bool _ | .int _ | .float _ | .string _ | .character _ | .unit | .nil | .none => true
  | .lam _ body | .some body => letLayoutsAligned body
  | .app function arguments => letLayoutsAligned function && letLayoutsAlignedList arguments
  | .ite condition yes no =>
      letLayoutsAligned condition && letLayoutsAligned yes && letLayoutsAligned no
  | .add left right | .sub left right | .mul left right | .le left right
  | .intEq left right | .floatBin _ left right | .cons left right =>
      letLayoutsAligned left && letLayoutsAligned right
  | .letMany ids initializers body =>
      decide (ids.length = initializers.length) &&
        letLayoutsAlignedList initializers && letLayoutsAligned body
  | .begin first rest => letLayoutsAligned first && letLayoutsAlignedList rest
  | .matchList target empty _ _ full =>
      letLayoutsAligned target && letLayoutsAligned empty && letLayoutsAligned full
  | .matchOption target empty _ full =>
      letLayoutsAligned target && letLayoutsAligned empty && letLayoutsAligned full

def letLayoutsAlignedList : List Expr → Bool
  | [] => true
  | head :: tail => letLayoutsAligned head && letLayoutsAlignedList tail
end

/-- Immediate source-expression children, excluding binder identifiers and
type annotations. This is the structural frontier traversed by evaluation. -/
def expressionChildren : Expr → List Expr
  | .var _ | .global _ | .bool _ | .int _ | .float _ | .string _ | .character _ | .unit | .nil | .none => []
  | .lam _ body | .some body => [body]
  | .app function arguments => function :: arguments
  | .ite condition yes no => [condition, yes, no]
  | .add left right | .sub left right | .mul left right | .le left right
  | .intEq left right | .floatBin _ left right | .cons left right => [left, right]
  | .letMany _ initializers body => body :: initializers
  | .begin first rest => first :: rest
  | .matchList target empty _ _ full | .matchOption target empty _ full =>
      [target, empty, full]

/-- Any expression selected from an aligned expression list is itself
well-scoped with respect to parallel-let binder/value arities. This is the
list-elimination fact needed by the mutual evaluation-reflection proof for
applications, initializers, and begin sequences. -/
theorem letLayoutsAlignedList_mem (expressions : List Expr)
    (aligned : letLayoutsAlignedList expressions = true) {expression : Expr}
    (member : expression ∈ expressions) :
    letLayoutsAligned expression = true := by
  induction expressions with
  | nil => simp at member
  | cons head tail ih =>
      simp only [letLayoutsAlignedList, Bool.and_eq_true] at aligned
      rcases List.mem_cons.mp member with same | rest
      · simpa [same] using aligned.1
      · exact ih aligned.2 rest

theorem letLayoutsAligned_app_parts (function : Expr) (arguments : List Expr)
    (aligned : letLayoutsAligned (.app function arguments) = true) :
    letLayoutsAligned function = true ∧ letLayoutsAlignedList arguments = true := by
  simpa [letLayoutsAligned, Bool.and_eq_true] using aligned

theorem letLayoutsAligned_lam_body (parameters : List Nat)
    (body : Expr) (aligned : letLayoutsAligned (.lam parameters body) = true) :
    letLayoutsAligned body = true := by
  simpa [letLayoutsAligned] using aligned

theorem letLayoutsAligned_ite_parts (condition yes no : Expr)
    (aligned : letLayoutsAligned (.ite condition yes no) = true) :
    letLayoutsAligned condition = true ∧ letLayoutsAligned yes = true ∧
      letLayoutsAligned no = true := by
  have parts := aligned
  simp only [letLayoutsAligned, Bool.and_eq_true] at parts
  exact ⟨parts.1.1, parts.1.2, parts.2⟩

theorem letLayoutsAligned_letMany_parts (ids : List Nat) (initializers : List Expr)
    (body : Expr) (aligned : letLayoutsAligned (.letMany ids initializers body) = true) :
    ids.length = initializers.length ∧ letLayoutsAlignedList initializers = true ∧
      letLayoutsAligned body = true := by
  have parts := aligned
  simp only [letLayoutsAligned, Bool.and_eq_true, decide_eq_true_eq] at parts
  exact ⟨parts.1.1, parts.1.2, parts.2⟩

theorem letLayoutsAligned_begin_parts (first : Expr) (rest : List Expr)
    (aligned : letLayoutsAligned (.begin first rest) = true) :
    letLayoutsAligned first = true ∧ letLayoutsAlignedList rest = true := by
  simpa [letLayoutsAligned, Bool.and_eq_true] using aligned

theorem letLayoutsAligned_add_parts (left right : Expr)
    (aligned : letLayoutsAligned (.add left right) = true) :
    letLayoutsAligned left = true ∧ letLayoutsAligned right = true := by
  simpa [letLayoutsAligned, Bool.and_eq_true] using aligned

theorem letLayoutsAligned_sub_parts (left right : Expr)
    (aligned : letLayoutsAligned (.sub left right) = true) :
    letLayoutsAligned left = true ∧ letLayoutsAligned right = true := by
  simpa [letLayoutsAligned, Bool.and_eq_true] using aligned

theorem letLayoutsAligned_mul_parts (left right : Expr)
    (aligned : letLayoutsAligned (.mul left right) = true) :
    letLayoutsAligned left = true ∧ letLayoutsAligned right = true := by
  simpa [letLayoutsAligned, Bool.and_eq_true] using aligned

theorem letLayoutsAligned_le_parts (left right : Expr)
    (aligned : letLayoutsAligned (.le left right) = true) :
    letLayoutsAligned left = true ∧ letLayoutsAligned right = true := by
  simpa [letLayoutsAligned, Bool.and_eq_true] using aligned

theorem letLayoutsAligned_intEq_parts (left right : Expr)
    (aligned : letLayoutsAligned (.intEq left right) = true) :
    letLayoutsAligned left = true ∧ letLayoutsAligned right = true := by
  simpa [letLayoutsAligned, Bool.and_eq_true] using aligned

theorem letLayoutsAligned_floatBin_parts (op : Surface.FloatBinOp) (left right : Expr)
    (aligned : letLayoutsAligned (.floatBin op left right) = true) :
    letLayoutsAligned left = true ∧ letLayoutsAligned right = true := by
  simpa [letLayoutsAligned, Bool.and_eq_true] using aligned

theorem letLayoutsAligned_cons_parts (head tail : Expr)
    (aligned : letLayoutsAligned (.cons head tail) = true) :
    letLayoutsAligned head = true ∧ letLayoutsAligned tail = true := by
  simpa [letLayoutsAligned, Bool.and_eq_true] using aligned

theorem letLayoutsAligned_some_body (value : Expr)
    (aligned : letLayoutsAligned (.some value) = true) :
    letLayoutsAligned value = true := by
  simpa [letLayoutsAligned] using aligned

theorem letLayoutsAligned_matchList_parts (target empty full : Expr)
    (head tail : Nat) (aligned : letLayoutsAligned (.matchList target empty head tail full) = true) :
    letLayoutsAligned target = true ∧ letLayoutsAligned empty = true ∧
      letLayoutsAligned full = true := by
  have parts := aligned
  simp only [letLayoutsAligned, Bool.and_eq_true] at parts
  exact ⟨parts.1.1, parts.1.2, parts.2⟩

theorem letLayoutsAligned_matchOption_parts (target empty full : Expr)
    (binder : Nat) (aligned : letLayoutsAligned (.matchOption target empty binder full) = true) :
    letLayoutsAligned target = true ∧ letLayoutsAligned empty = true ∧
      letLayoutsAligned full = true := by
  have parts := aligned
  simp only [letLayoutsAligned, Bool.and_eq_true] at parts
  exact ⟨parts.1.1, parts.1.2, parts.2⟩

/-- The let-layout invariant is hereditary over every immediate expression
child, including initializers and bodies beneath binders. -/
theorem letLayoutsAligned_children (expression : Expr)
    (aligned : letLayoutsAligned expression = true) :
    ∀ child ∈ expressionChildren expression, letLayoutsAligned child = true := by
  cases expression with
  | var _ | global _ | bool _ | int _ | float _ | string _ | character _ | unit | nil | none => simp [expressionChildren]
  | lam parameters body =>
      intro child member
      simp [expressionChildren] at member
      subst child
      exact letLayoutsAligned_lam_body parameters body aligned
  | app function arguments =>
      obtain ⟨functionAligned, argumentsAligned⟩ :=
        letLayoutsAligned_app_parts function arguments aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | inArguments
      · subst child
        exact functionAligned
      · exact letLayoutsAlignedList_mem arguments argumentsAligned inArguments
  | ite condition yes no =>
      obtain ⟨conditionAligned, yesAligned, noAligned⟩ :=
        letLayoutsAligned_ite_parts condition yes no aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | same | rest
      · subst child; exact conditionAligned
      · subst child; exact yesAligned
      · rcases rest with same | impossible
        · subst child; exact noAligned
        · simp at impossible
  | add left right =>
      obtain ⟨leftAligned, rightAligned⟩ := letLayoutsAligned_add_parts left right aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | member
      · subst child; exact leftAligned
      · simp at member
        subst child
        exact rightAligned
  | sub left right =>
      obtain ⟨leftAligned, rightAligned⟩ := letLayoutsAligned_sub_parts left right aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | member
      · subst child; exact leftAligned
      · simp at member
        subst child
        exact rightAligned
  | mul left right =>
      obtain ⟨leftAligned, rightAligned⟩ := letLayoutsAligned_mul_parts left right aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | member
      · subst child; exact leftAligned
      · simp at member
        subst child
        exact rightAligned
  | le left right =>
      obtain ⟨leftAligned, rightAligned⟩ := letLayoutsAligned_le_parts left right aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | member
      · subst child; exact leftAligned
      · simp at member
        subst child
        exact rightAligned
  | intEq left right =>
      obtain ⟨leftAligned, rightAligned⟩ := letLayoutsAligned_intEq_parts left right aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | member
      · subst child; exact leftAligned
      · simp at member
        subst child
        exact rightAligned
  | floatBin op left right =>
      obtain ⟨leftAligned, rightAligned⟩ := letLayoutsAligned_floatBin_parts op left right aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | member
      · subst child; exact leftAligned
      · simp at member
        subst child
        exact rightAligned
  | letMany ids initializers body =>
      obtain ⟨_, initializersAligned, bodyAligned⟩ :=
        letLayoutsAligned_letMany_parts ids initializers body aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | member
      · subst child; exact bodyAligned
      · exact letLayoutsAlignedList_mem initializers initializersAligned member
  | begin first rest =>
      obtain ⟨firstAligned, restAligned⟩ := letLayoutsAligned_begin_parts first rest aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | member
      · subst child; exact firstAligned
      · exact letLayoutsAlignedList_mem rest restAligned member
  | cons head tail =>
      obtain ⟨headAligned, tailAligned⟩ := letLayoutsAligned_cons_parts head tail aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | member
      · subst child; exact headAligned
      · simp at member
        subst child
        exact tailAligned
  | some value =>
      intro child member
      simp [expressionChildren] at member
      subst child
      exact letLayoutsAligned_some_body value aligned
  | matchList target empty head tail full =>
      obtain ⟨targetAligned, emptyAligned, fullAligned⟩ :=
        letLayoutsAligned_matchList_parts target empty full head tail aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | same | rest
      · subst child; exact targetAligned
      · subst child; exact emptyAligned
      · rcases rest with same | impossible
        · subst child; exact fullAligned
        · simp at impossible
  | matchOption target empty binder full =>
      obtain ⟨targetAligned, emptyAligned, fullAligned⟩ :=
        letLayoutsAligned_matchOption_parts target empty full binder aligned
      intro child member
      simp only [expressionChildren, List.mem_cons] at member
      rcases member with same | same | rest
      · subst child; exact targetAligned
      · subst child; exact emptyAligned
      · rcases rest with same | impossible
        · subst child; exact fullAligned
        · simp at impossible

theorem letLayoutsAligned_letMany_lengths (ids : List Nat) (initializers : List Expr)
    (body : Expr)
    (aligned : letLayoutsAligned (.letMany ids initializers body) = true) :
    ids.length = initializers.length := by
  simp only [letLayoutsAligned] at aligned
  change (decide (ids.length = initializers.length) &&
    letLayoutsAlignedList initializers && letLayoutsAligned body) = true at aligned
  have components :
      (decide (ids.length = initializers.length) &&
        letLayoutsAlignedList initializers) = true ∧
      letLayoutsAligned body = true := by
    simpa only [Bool.and_eq_true] using aligned
  have arity : decide (ids.length = initializers.length) = true ∧
      letLayoutsAlignedList initializers = true := by
    simpa only [Bool.and_eq_true] using components.1
  exact of_decide_eq_true arity.1

def decodeExprChecked (fuel : Nat) (headers : List Header) (node : Node) : Option Expr := do
  let expression ← decodeExpr fuel headers node
  if letLayoutsAligned expression then some expression else none

theorem decodeExprChecked_spec {fuel : Nat} {headers : List Header} {node : Node}
    {expression : Expr} (decoded : decodeExprChecked fuel headers node = some expression) :
    decodeExpr fuel headers node = some expression ∧ letLayoutsAligned expression = true := by
  unfold decodeExprChecked at decoded
  cases raw : decodeExpr fuel headers node with
  | none => simp [raw] at decoded
  | some result =>
      cases aligned : letLayoutsAligned result with
      | false => simp [raw, aligned] at decoded
      | true =>
          have resultEq : result = expression := by
            apply Option.some.inj
            simpa [decodeExprChecked, raw, aligned] using decoded
          rw [← resultEq]
          exact ⟨rfl, aligned⟩

/-- Construct the checked decoder result from a compositional raw decoder
equation and an independently established layout invariant. This direction is
useful when large expressions are decoded child by child: callers can compose
raw child equations without normalizing the entire checked decoder at once. -/
theorem decodeExprChecked_of_decodeExpr_aligned
    {fuel : Nat} {headers : List Header} {node : Node} {expression : Expr}
    (decoded : decodeExpr fuel headers node = some expression)
    (aligned : letLayoutsAligned expression = true) :
    decodeExprChecked fuel headers node = some expression := by
  simp [decodeExprChecked, decoded, aligned]

/-- A variable atom that both decodes as a named local and passes the
typed source check lowers to the same de Bruijn slot. This is the leaf case
for composing decoder output with structural source checking; the recursive
expression and list cases are separate. -/
theorem decodeExpr_local_variable_lowering
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    (distinctLocals : DistinctIds locals)
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) =
      some (.var selected))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals
      allowInference (.atom atom selected) (.var index) = true) :
    (decodeExpr (fuel + 1) headers (.atom atom selected)).map (lower locals) =
      some (PolyIR.erase (.var index)) := by
  rw [decoded]
  simp only [Option.map]
  rw [checked_local_atom_lowering distinctLocals checked]

/-- Compositional correspondence between a successful named decoder result
and the typed PolyIR erasure for one expression node. -/
def decodeExprLoweringAgreement (fuel : Nat) (headers : List Header)
    (locals : List Nat) (node : Node) (expression : NLisp.Surface.Expr) : Prop :=
  ∃ named, decodeExpr fuel headers node = some named ∧
    lower locals named = PolyIR.erase expression

/-- Reconcile a checker-built agreement with the exact checked-decoder result.
This is the common adapter for recursive parent builders: the checker proves
the lowering equation, while the decoder witness fixes the exact named
expression expected by the parent's child callback. -/
theorem decodeExprLoweringAgreement.alignCheckedDecode
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {node : Node} {expression : NLisp.Surface.Expr} {named : Expr}
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals node expression)
    (decoded : decodeExprChecked (fuel + 1) headers node = Option.some named) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node expression := by
  rcases agreement with ⟨expected, expectedDecoded, lowered⟩
  have rawDecoded := (decodeExprChecked_spec decoded).1
  have namesEq : expected = named := Option.some.inj (expectedDecoded.symm.trans rawDecoded)
  subst expected
  exact ⟨named, rawDecoded, lowered⟩

/-- The global-atom leaf of checker-to-decoder lowering agreement. The
checker supplies the selected slot; distinct header identities ensure the
ordered decoder chooses that same slot. Lexical identifier evidence rules
out earlier keyword and literal branches. -/
theorem decodeExprLoweringAgreement.checkedGlobal
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (identifier : Lexical.identifier atom.name = true)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals allowInference
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  change ExpansionLowering.checkGlobal fuel headers allowInference selected index arguments = true
    at checked
  have selectedSlot := globalIndex_eq_of_checkGlobal distinctHeaders checked
  have decoded : decodeExpr (fuel + 1) headers (.atom atom selected) =
      some (.global index) := by
    have literalFalse : Lexical.literal atom.name = false := by
      cases literal : Lexical.literal atom.name with
      | false => rfl
      | true => simp [Lexical.identifier, literal] at identifier
    have notTrue : atom.name ≠ "true" := by
      intro equal
      rw [equal] at literalFalse
      have contradiction : Lexical.literal "true" = true := by decide
      rw [literalFalse] at contradiction
      contradiction
    have notFalse : atom.name ≠ "false" := by
      intro equal
      rw [equal] at literalFalse
      have contradiction : Lexical.literal "false" = true := by decide
      rw [literalFalse] at contradiction
      contradiction
    have notUnit : atom.name ≠ "unit" := by
      intro equal
      rw [equal] at literalFalse
      have contradiction : Lexical.literal "unit" = true := by decide
      rw [literalFalse] at contradiction
      contradiction
    have notQuote : atom.name.startsWith "\"" = false := by
      cases prefixResult : atom.name.startsWith "\"" with
      | false => rfl
      | true =>
          have contradiction : Lexical.literal atom.name = true := by
            simp [Lexical.literal, prefixResult]
          rw [literalFalse] at contradiction
          contradiction
    have notCharacter : atom.name.startsWith "#\\" = false := by
      cases prefixResult : atom.name.startsWith "#\\" with
      | false => rfl
      | true =>
          have contradiction : Lexical.literal atom.name = true := by
            simp [Lexical.literal, prefixResult]
          rw [literalFalse] at contradiction
          contradiction
    have notFloat : Lexical.floatLiteral atom.name.toList = false := by
      cases parsed : Lexical.floatLiteral atom.name.toList with
      | false => rfl
      | true =>
          have contradiction : Lexical.literal atom.name = true := by
            simp [Lexical.literal, parsed]
          rw [literalFalse] at contradiction
          contradiction
    have notInteger : Lexical.integerLiteral atom.name.toList = false := by
      cases parsed : Lexical.integerLiteral atom.name.toList with
      | false => rfl
      | true =>
          have contradiction : Lexical.literal atom.name = true := by
            simp [Lexical.literal, parsed]
          rw [literalFalse] at contradiction
          contradiction
    simp [decodeExpr, notTrue, notFalse, notUnit, notQuote, notCharacter,
      notFloat, notInteger, identifier, selectedSlot]
  refine ⟨.global index, decoded, ?_⟩
  simp [lower_eq, PolyIR.erase]

/-- A checked global atom needs only the exact checked-decoder result to
recover lexical identifier evidence before invoking global lowering. -/
theorem decodeExprLoweringAgreement.checkedGlobalAtom_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (decoded : decodeExprChecked (fuel + 1) headers (.atom atom selected) =
      some (.global index))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals (.atom atom selected)
      (.global index arguments) := by
  have decodedRaw := (decodeExprChecked_spec decoded).1
  have identifier := decodeExpr_atom_global_result_inv decodedRaw
  exact decodeExprLoweringAgreement.checkedGlobal distinctHeaders identifier checked

/-- Compose a checked explicit type application with the agreement for its
function child. Type arguments affect checking, while decoding and lowering
erase them from the named global reference. -/
theorem decodeExprLoweringAgreement.typeApp
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head functionNode : Node} {arguments : List Node} {index : Nat}
    {types : List NLisp.Surface.Ty}
    (classified : classifyExprListHead head = .typeApp)
    (functionAgreement : decodeExprLoweringAgreement fuel headers locals
      functionNode (.global index types)) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: functionNode :: arguments)) (.global index types) := by
  rcases functionAgreement with ⟨named, functionDecoded, lowered⟩
  refine ⟨named, ?_, ?_⟩
  · rw [decodeExpr_list_typeApp classified]
    exact functionDecoded
  · exact lowered

/-- A successful type-application check supplies the dispatcher tag needed
to lift a recursively established global-function agreement through the
type-app list node. The checker itself verifies the explicit type arguments
and their arity. -/
theorem decodeExprLoweringAgreement.checkedTypeApp
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head functionNode : Node} {arguments : List Node}
    {index : Nat} {types : List NLisp.Surface.Ty}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: functionNode :: arguments)) (.global index types) = true)
    (functionAgreement : decodeExprLoweringAgreement fuel headers locals
      functionNode (.global index types)) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: functionNode :: arguments)) (.global index types) := by
  have classified : classifyExprListHead head = .typeApp := by
    cases tag : classifyExprListHead head <;>
      simp [ExpansionLowering.checkExpr, ExpansionLowering.checkExprListStep, tag] at checked <;>
      rfl
  exact decodeExprLoweringAgreement.typeApp classified functionAgreement

/-- For a checked explicit type application with an exact checked-decoder
result, recover the polymorphic argument read and construct the function
child agreement. This closes the checker/decoder boundary for the
type-application dispatcher itself. -/
theorem decodeExprLoweringAgreement.checkedTypeApp_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head : Node} {atom : CMacroCopy.Atom}
    {selected index : Nat} {arguments : List Node}
    {types : List NLisp.Surface.Ty}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: .atom atom selected :: arguments)) (.global index types) = true)
    (decoded : decodeExprChecked (fuel + 1) headers
      (.list (head :: .atom atom selected :: arguments)) = some (.global index)) :
    classifyExprListHead head = .typeApp ∧
      ExpansionLowering.readTypes fuel variables arguments = some types ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: .atom atom selected :: arguments)) (.global index types) := by
  obtain ⟨classified, parsedAtom, parsedSelected, header, functionShape,
    headerLookup, typeAppCondition⟩ :=
    ExpansionLowering.checkExpr_list_typeApp_inv checked
  have atomEq : parsedAtom = atom := by
    cases functionShape
    rfl
  have selectedEq : parsedSelected = selected := by
    cases functionShape
    rfl
  subst parsedAtom
  subst parsedSelected
  have typeAppParts := typeAppCondition
  simp only [Bool.and_eq_true] at typeAppParts
  have argumentsRead : ExpansionLowering.readTypes fuel variables arguments = some types :=
    of_decide_eq_true typeAppParts.1.2
  have rawDecoded := (decodeExprChecked_spec decoded).1
  have functionDecoded : decodeExpr fuel headers (.atom atom selected) = some (.global index) := by
    rw [decodeExpr_list_typeApp classified] at rawDecoded
    exact rawDecoded
  have functionAgreement : decodeExprLoweringAgreement fuel headers locals
      (.atom atom selected) (.global index types) := by
    refine ⟨.global index, functionDecoded, ?_⟩
    simp [lower_eq, PolyIR.erase]
  exact ⟨classified, argumentsRead,
    decodeExprLoweringAgreement.checkedTypeApp checked functionAgreement⟩

/-- A successful global check on an arbitrary node is either a selected
global atom or an explicit type application. Exact decoder evidence fixes
the corresponding identity, so these are the complete checked global cases. -/
theorem decodeExprLoweringAgreement.checkedGlobalNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {index : Nat}
    {types : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.global index types) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node =
      some (.global index)) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node (.global index types) := by
  cases node with
  | atom atom selected =>
      exact decodeExprLoweringAgreement.checkedGlobalAtom_of_checkedDecode
        distinctHeaders decoded checked
  | list nodes =>
      cases nodes with
      | nil =>
          simp [ExpansionLowering.checkExpr] at checked
      | cons head tail =>
          cases tail with
          | nil =>
              cases classified : ExpansionLowering.classifyExprListHead head <;>
                simp [ExpansionLowering.checkExpr, ExpansionLowering.checkExprListStep,
                  classified] at checked
          | cons functionNode arguments =>
              obtain ⟨_, atom, selected, header, functionEq, _, _⟩ :=
                ExpansionLowering.checkExpr_list_typeApp_inv checked
              subst functionNode
              obtain ⟨_, _, agreement⟩ :=
                decodeExprLoweringAgreement.checkedTypeApp_of_checkedDecode
                  checked decoded
              exact agreement

/-- Fuel-polymorphic global adapter for recursive parent callbacks. The
zero-fuel case is rejected by the source checker; positive fuel reduces to
the successor form above. -/
theorem decodeExprLoweringAgreement.checkedGlobalNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {index : Nat}
    {types : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false
      node (.global index types) = true)
    (decoded : decodeExprChecked fuel headers node = some (.global index)) :
    decodeExprLoweringAgreement fuel headers locals node (.global index types) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.checkedGlobalNode_of_checkedDecode
          (fuel := fuel) distinctHeaders checked decoded)

/-- Compose global-leaf lowering with the production binding walk. An accepted
origin-free parameter reference supplies the lexical identifier fact instead
of requiring the caller to assert it independently. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_walkedParameterReference
    {fuel parameterFuel walkFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat}
    {forms : List Node} {builtins globalEnvironment outerEnvironment localEnvironment :
      CBindingWalk.Environment}
    {nodes : List Node} {parameters : List (Nat × NLisp.Surface.Ty)}
    {definitions : CBindingWalk.Definitions} {atom : CMacroCopy.Atom}
    {selected index : Nat} {site : CBindingWalk.Site}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ entry, entry ∈ builtins → Lexical.identifier entry.name = true)
    (globalBuild : CBindingWalk.globals forms builtins = some globalEnvironment)
    (outerIsGlobal : outerEnvironment = globalEnvironment)
    (typed : ExpansionLowering.readParameters parameterFuel variables nodes =
      some parameters)
    (walkedParameters : CBindingWalk.bindParameters nodes outerEnvironment =
      some localEnvironment)
    (originNone : atom.origin = none)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (walked : CBindingWalk.walk (walkFuel + 1) definitions localEnvironment
      (.atom atom selected) = some [site])
    (accepted : CBindingWalk.accepts site = true)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have identifier := walked_global_parameter_reference_lexical
    builtinsLexical globalBuild outerIsGlobal typed walkedParameters
    definitions atom selected site originNone notLiteral walked accepted
  exact decodeExprLoweringAgreement.checkedGlobal distinctHeaders identifier checked

/-- Captured-origin counterpart: lexicality of the caller and extracted
definition environments plus an accepted singleton walk site supplies the
identifier premise for the same checker-to-decoder global leaf. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_acceptedWalk
    {fuel walkFuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {definitions : CBindingWalk.Definitions}
    {environment : CBindingWalk.Environment} {atom : CMacroCopy.Atom}
    {selected index : Nat} {site : CBindingWalk.Site}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (environmentLexical : ∀ binding, binding ∈ environment →
      Lexical.identifier binding.name = true)
    (definitionsLexical : ∀ scope, scope ∈ definitions → ∀ binding,
      binding ∈ scope → Lexical.identifier binding.name = true)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (walked : CBindingWalk.walk (walkFuel + 1) definitions environment
      (.atom atom selected) = some [site])
    (accepted : CBindingWalk.accepts site = true)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have identifier := CBindingWalk.accepted_walked_atom_lexical walkFuel
    definitions environment atom selected site notLiteral walked accepted
    environmentLexical definitionsLexical
  exact decodeExprLoweringAgreement.checkedGlobal distinctHeaders identifier checked

/-- Use an accepted whole-program reference pass to supply the lexicality of
captured definition scopes for the global atom leaf. Only the current caller
environment's lexicality remains a local premise. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_programReferences
    {fuel referenceFuel walkFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites : List CBindingWalk.Site} {definitions : CBindingWalk.Definitions}
    {environment : CBindingWalk.Environment} {atom : CMacroCopy.Atom}
    {selected index : Nat} {site : CBindingWalk.Site}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (referencesAccepted : CBindingWalk.references referenceFuel forms builtins =
      some allSites)
    (globalAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (environmentLexical : ∀ binding, binding ∈ environment →
      Lexical.identifier binding.name = true)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (walked : CBindingWalk.walk (walkFuel + 1) definitions environment
      (.atom atom selected) = some [site])
    (accepted : CBindingWalk.accepts site = true)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  obtain ⟨referencedGlobals, referencedDefinitions, globalsFromReferences,
    definitionsFromReferences, referencedGlobalsLexical,
    referencedDefinitionsLexical⟩ :=
      CBindingWalk.references_environments_lexical builtinsLexical referencesAccepted
  have globalsEq : referencedGlobals = globalEnvironment :=
    Option.some.inj (globalsFromReferences.symm.trans globalAccepted)
  subst referencedGlobals
  rw [definitionsAccepted] at definitionsFromReferences
  have definitionsEq : referencedDefinitions = definitions :=
    (Option.some.inj definitionsFromReferences).symm
  subst referencedDefinitions
  have identifier := CBindingWalk.accepted_walked_atom_lexical walkFuel
    definitions environment atom selected site notLiteral walked accepted
    environmentLexical referencedDefinitionsLexical
  exact decodeExprLoweringAgreement.checkedGlobal distinctHeaders identifier checked

/-- If the accepted local atom walk's site is known to occur in the accepted
whole-program reference result, the new program-wide site invariant supplies
the atom's lexicality directly; no separate caller-environment lexicality
premise is needed. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_programSite
    {fuel referenceFuel walkFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins : CBindingWalk.Environment} {allSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {environment : CBindingWalk.Environment} {atom : CMacroCopy.Atom}
    {selected index : Nat} {site : CBindingWalk.Site}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (referencesAccepted : CBindingWalk.references referenceFuel forms builtins =
      some allSites)
    (siteMember : site ∈ allSites)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (walked : CBindingWalk.walk (walkFuel + 1) definitions environment
      (.atom atom selected) = some [site])
    (accepted : CBindingWalk.accepts site = true)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have allSitesLexical := CBindingWalk.references_sites_environments_lexical
    builtinsLexical referencesAccepted
  obtain ⟨actualEnvironment, _, siteShape⟩ :=
    CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions environment
      atom selected [site] notLiteral walked
  have siteEq : site = ⟨atom.name, selected, actualEnvironment, environment⟩ := by
    have headEquality := congrArg List.head? siteShape
    exact Option.some.inj (by simpa using headEquality)
  cases siteEq
  have identifier : Lexical.identifier atom.name = true :=
    CBindingWalk.accepts_atom_lexical_of_environment
      ⟨atom.name, selected, actualEnvironment, environment⟩ atom rfl accepted
      (fun binding member => allSitesLexical
        ⟨atom.name, selected, actualEnvironment, environment⟩ siteMember binding member)
  exact decodeExprLoweringAgreement.checkedGlobal distinctHeaders identifier checked

/-- A global atom walk anywhere inside a checked function body obtains its
site membership from the whole-program function occurrence. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionBodySite
    {fuel referenceFuel walkFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites bodySites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next inner : CBindingWalk.Environment}
    {declarationSites : List CBindingWalk.Site}
    {parts : Node × List Node × Node}
    {environment : CBindingWalk.Environment}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {site : CBindingWalk.Site} {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (referenceFuel + 1) forms builtins =
      some allSites)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (referenceFuel + 1)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some inner)
    (bodyAccepted : CBindingWalk.walk (referenceFuel + 1) definitions inner parts.2.2 =
      some bodySites)
    (siteMember : site ∈ bodySites)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (walked : CBindingWalk.walk (walkFuel + 1) definitions environment
      (.atom atom selected) = some [site])
    (accepted : CBindingWalk.accepts site = true)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have siteInReferences := CBindingWalk.references_occurrence_function_body_sites_mem
    builtinsAccepted definitionsAccepted referencesAccepted occurrence
    functionPartsAccepted parametersAccepted bodyAccepted site siteMember
  exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
    builtinsLexical referencesAccepted siteInReferences notLiteral walked accepted checked

/-- A global atom at the end of an environment-preserving child path from a
checked function body's root obtains its accepted reference site from the
whole-program function occurrence. Checker fuel and reference-walk fuel are
independent. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionBodyChildPathAtom
    {fuel referenceFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites bodySites declarationSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next inner : CBindingWalk.Environment}
    {parts : Node × List Node × Node}
    {root : Node} {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (referenceFuel + 1) forms builtins =
      some allSites)
    (allSitesAccepted : ∀ site, site ∈ allSites → CBindingWalk.accepts site = true)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (referenceFuel + 1)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some inner)
    (bodyShape : parts.2.2 = root)
    (bodyAccepted : CBindingWalk.walk (referenceFuel + 1) definitions inner root =
      some bodySites)
    (path : CBindingWalk.WalkChildPath root (.atom atom selected))
    (notLiteral : CBindingWalk.literal atom.name = false)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  obtain ⟨subfuel, childSites, childAccepted, childIncluded⟩ :=
    CBindingWalk.walk_child_path_sites_mem (referenceFuel + 1) definitions inner root
      (.atom atom selected) bodySites path bodyAccepted
  cases subfuel with
  | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
  | succ walkFuel =>
      obtain ⟨actualEnvironment, _, childSitesShape⟩ :=
        CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions inner atom
          selected childSites notLiteral childAccepted
      let site : CBindingWalk.Site :=
        ⟨atom.name, selected, actualEnvironment, inner⟩
      have childSitesEquality : childSites = [site] := by
        simpa [site] using childSitesShape
      have walked : CBindingWalk.walk (walkFuel + 1) definitions inner
          (.atom atom selected) = some [site] := by
        rw [← childSitesEquality]
        exact childAccepted
      have siteInChild : site ∈ childSites := by
        rw [childSitesEquality]
        simp
      have siteInBody := childIncluded site siteInChild
      have siteInProgram := CBindingWalk.references_occurrence_function_body_sites_mem
        builtinsAccepted definitionsAccepted referencesAccepted occurrence
        functionPartsAccepted parametersAccepted (by simpa [bodyShape] using bodyAccepted)
        site siteInBody
      exact decodeExprLoweringAgreement.checkedGlobal_of_functionBodySite
        distinctHeaders builtinsLexical builtinsAccepted definitionsAccepted
        referencesAccepted occurrence functionPartsAccepted parametersAccepted
        (by simpa [bodyShape] using bodyAccepted) siteInBody notLiteral walked
        (allSitesAccepted site siteInProgram) checked

/-- The program-site global-leaf bridge is automatic for an atom that is the
entire body of the first top-level function declaration: the declaration
walk's body sites are included in the whole-program reference result. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_headFunctionAtomBody
    {fuel referenceFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms tail : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites tailSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions} {form : Node}
    {parts : Node × List Node × Node} {inner : CBindingWalk.Environment}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {site : CBindingWalk.Site} {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (formsEq : forms = form :: tail)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (functionAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 globalEnvironment =
      some inner)
    (atomBody : parts.2.2 = .atom atom selected)
    (tailAccepted : CBindingWalk.walkProgram (referenceFuel + 1) definitions tail
      globalEnvironment = some tailSites)
    (referencesAccepted : CBindingWalk.references (referenceFuel + 1) forms builtins =
      some allSites)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (walked : CBindingWalk.walk (referenceFuel + 1) definitions inner
      (.atom atom selected) = some [site])
    (accepted : CBindingWalk.accepts site = true)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have siteMember := CBindingWalk.references_head_function_body_sites_mem
    formsEq builtinsAccepted definitionsAccepted functionAccepted parametersAccepted
    (by simpa [atomBody] using walked) tailAccepted referencesAccepted site (by simp)
  exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
    builtinsLexical referencesAccepted siteMember notLiteral walked accepted checked

/-- A global atom that is the entire body of any function declaration in an
accepted program can use the program-wide site invariant. The occurrence
witness carries the declaration's actual input environment, so this also
covers functions after value declarations and earlier functions. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionAtomBody
    {fuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites : List CBindingWalk.Site} {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next inner : CBindingWalk.Environment}
    {declarationSites bodySites : List CBindingWalk.Site}
    {parts : Node × List Node × Node}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {site : CBindingWalk.Site} {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (fuel + 1) forms builtins =
      some allSites)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (fuel + 1)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some inner)
    (atomBody : parts.2.2 = .atom atom selected)
    (bodyAccepted : CBindingWalk.walk (fuel + 1) definitions inner
      parts.2.2 = some bodySites)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (walked : CBindingWalk.walk (fuel + 1) definitions inner
      (.atom atom selected) = some [site])
    (accepted : CBindingWalk.accepts site = true)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have bodyAccepted' : CBindingWalk.walk (fuel + 1) definitions inner
      (.atom atom selected) = some bodySites := by
    simpa [atomBody] using bodyAccepted
  have bodySitesEq : bodySites = [site] :=
    Option.some.inj (bodyAccepted'.symm.trans walked)
  have bodySiteMember : site ∈ bodySites := by
    rw [bodySitesEq]
    simp
  have siteMember := CBindingWalk.references_occurrence_function_body_sites_mem
    builtinsAccepted definitionsAccepted referencesAccepted occurrence
    functionPartsAccepted parametersAccepted bodyAccepted site bodySiteMember
  exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
    builtinsLexical referencesAccepted siteMember notLiteral walked accepted checked

/-- Checker-to-decoder agreement for a global atom at the end of an
environment-preserving path in a match case that is the function body's root.
The site is obtained from the actual atom walk, then transported through the
case walker and whole-program reference traversal. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCasePathAtom
    {fuel matchFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites bodySites declarationSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next functionEnvironment : CBindingWalk.Environment}
    {parts : Node × List Node × Node}
    {matchHead scrutinee caseBody pathRoot : Node} {cases : List Node}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (matchFuel + 2) forms builtins =
      some allSites)
    (allSitesAccepted : ∀ site, site ∈ allSites → CBindingWalk.accepts site = true)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (matchFuel + 2)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some functionEnvironment)
    (matchBodyShape : parts.2.2 = .list (matchHead :: scrutinee :: cases))
    (bodyAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      parts.2.2 = some bodySites)
    (bodyMember : caseBody ∈ CBindingWalk.matchCaseBodyNodes cases)
    (caseBodyShape : caseBody = pathRoot)
    (path : CBindingWalk.WalkChildPath pathRoot (.atom atom selected))
    (isMatch : CBindingWalk.named matchHead "match" = true)
    (notLambdaMatch : CBindingWalk.named matchHead "lambda" = false)
    (notLetMatch : CBindingWalk.named matchHead "let" = false)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have matchAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      (.list (matchHead :: scrutinee :: cases)) = some bodySites := by
    simpa [matchBodyShape] using bodyAccepted
  obtain ⟨caseEnvironment, subfuel, childSites, childAccepted, childIncluded⟩ :=
    CBindingWalk.walk_match_case_child_path_sites_mem matchFuel definitions
      functionEnvironment matchHead scrutinee caseBody pathRoot (.atom atom selected)
      cases bodySites bodyMember caseBodyShape path isMatch notLambdaMatch notLetMatch
      matchAccepted
  cases subfuel with
  | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
  | succ walkFuel =>
      obtain ⟨actualEnvironment, _, childSitesShape⟩ :=
        CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions caseEnvironment
          atom selected childSites notLiteral childAccepted
      let site : CBindingWalk.Site :=
        ⟨atom.name, selected, actualEnvironment, caseEnvironment⟩
      have childSitesEquality : childSites = [site] := by
        simpa [site] using childSitesShape
      have walked : CBindingWalk.walk (walkFuel + 1) definitions caseEnvironment
          (.atom atom selected) = some [site] := by
        rw [← childSitesEquality]
        exact childAccepted
      have siteInChild : site ∈ childSites := by
        rw [childSitesEquality]
        simp
      have siteInFunctionBody : site ∈ bodySites :=
        childIncluded site siteInChild
      have siteInProgram := CBindingWalk.references_occurrence_function_body_sites_mem
        builtinsAccepted definitionsAccepted referencesAccepted occurrence
        functionPartsAccepted parametersAccepted bodyAccepted site siteInFunctionBody
      exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
        builtinsLexical referencesAccepted siteInProgram notLiteral walked
        (allSitesAccepted site siteInProgram) checked

/-- Global decoder agreement for a lambda body that is itself the body of a
match case in a function whose complete body is that match. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLambdaAtom
    {fuel matchFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites bodySites declarationSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next functionEnvironment : CBindingWalk.Environment}
    {parts : Node × List Node × Node}
    {matchHead scrutinee caseBody lambdaHead annotation : Node}
    {parameters : List Node} {cases : List Node}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (matchFuel + 2) forms builtins =
      some allSites)
    (allSitesAccepted : ∀ site, site ∈ allSites → CBindingWalk.accepts site = true)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (matchFuel + 2)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some functionEnvironment)
    (matchBodyShape : parts.2.2 = .list (matchHead :: scrutinee :: cases))
    (bodyAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      parts.2.2 = some bodySites)
    (caseBodyMember : caseBody ∈ CBindingWalk.matchCaseBodyNodes cases)
    (caseBodyShape : caseBody =
      .list [lambdaHead, .list parameters, annotation, .atom atom selected])
    (isLambda : CBindingWalk.named lambdaHead "lambda" = true)
    (isMatch : CBindingWalk.named matchHead "match" = true)
    (notLambdaMatch : CBindingWalk.named matchHead "lambda" = false)
    (notLetMatch : CBindingWalk.named matchHead "let" = false)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have matchAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      (.list (matchHead :: scrutinee :: cases)) = some bodySites := by
    simpa [matchBodyShape] using bodyAccepted
  obtain ⟨caseEnvironment, lambdaEnvironment, subfuel, atomSites, _, atomAccepted,
      atomIncluded⟩ :=
    CBindingWalk.walk_match_case_lambda_body_member_sites_mem matchFuel definitions
      functionEnvironment matchHead scrutinee caseBody lambdaHead annotation
      (.atom atom selected) parameters cases bodySites caseBodyMember caseBodyShape
      isLambda isMatch notLambdaMatch notLetMatch matchAccepted
  cases subfuel with
  | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at atomAccepted
  | succ walkFuel =>
      obtain ⟨actualEnvironment, _, atomSitesShape⟩ :=
        CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions lambdaEnvironment
          atom selected atomSites notLiteral atomAccepted
      let site : CBindingWalk.Site :=
        ⟨atom.name, selected, actualEnvironment, lambdaEnvironment⟩
      have atomSitesEquality : atomSites = [site] := by
        simpa [site] using atomSitesShape
      have walked : CBindingWalk.walk (walkFuel + 1) definitions lambdaEnvironment
          (.atom atom selected) = some [site] := by
        rw [← atomSitesEquality]
        exact atomAccepted
      have siteInAtomSites : site ∈ atomSites := by
        rw [atomSitesEquality]
        simp
      have siteInMatch := atomIncluded site siteInAtomSites
      have siteInReferences := CBindingWalk.references_occurrence_function_body_sites_mem
        builtinsAccepted definitionsAccepted referencesAccepted occurrence
        functionPartsAccepted parametersAccepted bodyAccepted site siteInMatch
      exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
        builtinsLexical referencesAccepted siteInReferences notLiteral walked
        (allSitesAccepted site siteInReferences) checked

/-- Global decoder agreement for an atom below a lambda body in a selected
match case. The lambda edge changes the binding environment; subsequent
`WalkChildPath` edges preserve that extended environment. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLambdaPathAtom
    {fuel matchFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites bodySites declarationSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next functionEnvironment : CBindingWalk.Environment}
    {parts : Node × List Node × Node}
    {matchHead scrutinee caseBody lambdaHead annotation pathRoot : Node}
    {parameters : List Node} {cases : List Node}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (matchFuel + 2) forms builtins =
      some allSites)
    (allSitesAccepted : ∀ site, site ∈ allSites → CBindingWalk.accepts site = true)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (matchFuel + 2)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some functionEnvironment)
    (matchBodyShape : parts.2.2 = .list (matchHead :: scrutinee :: cases))
    (bodyAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      parts.2.2 = some bodySites)
    (caseBodyMember : caseBody ∈ CBindingWalk.matchCaseBodyNodes cases)
    (caseBodyShape : caseBody =
      .list [lambdaHead, .list parameters, annotation, pathRoot])
    (path : CBindingWalk.WalkChildPath pathRoot (.atom atom selected))
    (isLambda : CBindingWalk.named lambdaHead "lambda" = true)
    (isMatch : CBindingWalk.named matchHead "match" = true)
    (notLambdaMatch : CBindingWalk.named matchHead "lambda" = false)
    (notLetMatch : CBindingWalk.named matchHead "let" = false)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have matchAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      (.list (matchHead :: scrutinee :: cases)) = some bodySites := by
    simpa [matchBodyShape] using bodyAccepted
  obtain ⟨caseEnvironment, lambdaEnvironment, subfuel, childSites, childAccepted,
      childIncluded⟩ :=
    CBindingWalk.walk_match_case_lambda_child_path_sites_mem matchFuel definitions
      functionEnvironment matchHead scrutinee caseBody lambdaHead annotation pathRoot
      (.atom atom selected) parameters cases bodySites caseBodyMember caseBodyShape path
      isLambda isMatch notLambdaMatch notLetMatch matchAccepted
  cases subfuel with
  | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
  | succ walkFuel =>
      obtain ⟨actualEnvironment, _, childSitesShape⟩ :=
        CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions lambdaEnvironment
          atom selected childSites notLiteral childAccepted
      let site : CBindingWalk.Site :=
        ⟨atom.name, selected, actualEnvironment, lambdaEnvironment⟩
      have childSitesEquality : childSites = [site] := by
        simpa [site] using childSitesShape
      have walked : CBindingWalk.walk (walkFuel + 1) definitions lambdaEnvironment
          (.atom atom selected) = some [site] := by
        rw [← childSitesEquality]
        exact childAccepted
      have siteInChild : site ∈ childSites := by
        rw [childSitesEquality]
        simp
      have siteInFunctionBody := childIncluded site siteInChild
      have siteInProgram := CBindingWalk.references_occurrence_function_body_sites_mem
        builtinsAccepted definitionsAccepted referencesAccepted occurrence
        functionPartsAccepted parametersAccepted bodyAccepted site siteInFunctionBody
      exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
        builtinsLexical referencesAccepted siteInProgram notLiteral walked
        (allSitesAccepted site siteInProgram) checked

/-- Global decoder agreement for a nonliteral atom reached through an
environment-preserving path inside a selected parallel-let initializer in a
match case, when the function body itself is that match. The binding walk
keeps the initializer in the case environment, while the whole-program
reference traversal supplies the accepted lexical site. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetInitializerPathAtom
    {fuel matchFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites bodySites declarationSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next functionEnvironment : CBindingWalk.Environment}
    {parts : Node × List Node × Node}
    {matchHead scrutinee caseBody letHead letBody initializer pathRoot : Node}
    {bindings cases : List Node}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (matchFuel + 2) forms builtins =
      some allSites)
    (allSitesAccepted : ∀ site, site ∈ allSites → CBindingWalk.accepts site = true)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (matchFuel + 2)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some functionEnvironment)
    (matchBodyShape : parts.2.2 = .list (matchHead :: scrutinee :: cases))
    (bodyAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      parts.2.2 = some bodySites)
    (caseBodyMember : caseBody ∈ CBindingWalk.matchCaseBodyNodes cases)
    (caseBodyShape : caseBody = .list [letHead, .list bindings, letBody])
    (initializerMember : initializer ∈ CBindingWalk.bindingValueNodes bindings)
    (pathShape : initializer = pathRoot)
    (path : CBindingWalk.WalkChildPath pathRoot (.atom atom selected))
    (isLet : CBindingWalk.named letHead "let" = true)
    (notLambdaLet : CBindingWalk.named letHead "lambda" = false)
    (isMatch : CBindingWalk.named matchHead "match" = true)
    (notLambdaMatch : CBindingWalk.named matchHead "lambda" = false)
    (notLetMatch : CBindingWalk.named matchHead "let" = false)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have matchAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      (.list (matchHead :: scrutinee :: cases)) = some bodySites := by
    simpa [matchBodyShape] using bodyAccepted
  obtain ⟨caseEnvironment, subfuel, childSites, childAccepted, childIncluded⟩ :=
    CBindingWalk.walk_match_case_let_initializer_child_path_sites_mem matchFuel
      definitions functionEnvironment matchHead scrutinee caseBody letHead letBody
      initializer (.atom atom selected) bindings cases bodySites caseBodyMember
      caseBodyShape initializerMember (by simpa [pathShape] using path) isLet
      notLambdaLet isMatch notLambdaMatch notLetMatch matchAccepted
  cases subfuel with
  | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
  | succ walkFuel =>
      obtain ⟨actualEnvironment, _, childSitesShape⟩ :=
        CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions caseEnvironment
          atom selected childSites notLiteral childAccepted
      let site : CBindingWalk.Site :=
        ⟨atom.name, selected, actualEnvironment, caseEnvironment⟩
      have childSitesEquality : childSites = [site] := by
        simpa [site] using childSitesShape
      have walked : CBindingWalk.walk (walkFuel + 1) definitions caseEnvironment
          (.atom atom selected) = some [site] := by
        rw [← childSitesEquality]
        exact childAccepted
      have siteInChild : site ∈ childSites := by
        rw [childSitesEquality]
        simp
      have siteInFunctionBody := childIncluded site siteInChild
      have siteInProgram := CBindingWalk.references_occurrence_function_body_sites_mem
        builtinsAccepted definitionsAccepted referencesAccepted occurrence
        functionPartsAccepted parametersAccepted bodyAccepted site siteInFunctionBody
      exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
        builtinsLexical referencesAccepted siteInProgram notLiteral walked
        (allSitesAccepted site siteInProgram) checked

/-- Global decoder agreement for an atom reached through a path in the body of
a parallel let nested in a match case. The path is walked in the final let
environment, including all binding identities introduced by the let. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetBodyPathAtom
    {fuel matchFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites bodySites declarationSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next functionEnvironment : CBindingWalk.Environment}
    {parts : Node × List Node × Node}
    {matchHead scrutinee caseBody letHead letBody : Node}
    {bindings cases : List Node}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (matchFuel + 2) forms builtins =
      some allSites)
    (allSitesAccepted : ∀ site, site ∈ allSites → CBindingWalk.accepts site = true)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (matchFuel + 2)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some functionEnvironment)
    (matchBodyShape : parts.2.2 = .list (matchHead :: scrutinee :: cases))
    (bodyAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      parts.2.2 = some bodySites)
    (caseBodyMember : caseBody ∈ CBindingWalk.matchCaseBodyNodes cases)
    (caseBodyShape : caseBody = .list [letHead, .list bindings, letBody])
    (path : CBindingWalk.WalkChildPath letBody (.atom atom selected))
    (isLet : CBindingWalk.named letHead "let" = true)
    (notLambdaLet : CBindingWalk.named letHead "lambda" = false)
    (isMatch : CBindingWalk.named matchHead "match" = true)
    (notLambdaMatch : CBindingWalk.named matchHead "lambda" = false)
    (notLetMatch : CBindingWalk.named matchHead "let" = false)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have matchAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      (.list (matchHead :: scrutinee :: cases)) = some bodySites := by
    simpa [matchBodyShape] using bodyAccepted
  obtain ⟨caseEnvironment, finalEnvironment, subfuel, childSites, childAccepted,
      childIncluded⟩ :=
    CBindingWalk.walk_match_case_let_body_child_path_sites_mem matchFuel definitions
      functionEnvironment matchHead scrutinee caseBody letHead letBody
      (.atom atom selected) bindings cases bodySites caseBodyMember caseBodyShape path
      isLet notLambdaLet isMatch notLambdaMatch notLetMatch matchAccepted
  cases subfuel with
  | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
  | succ walkFuel =>
      obtain ⟨actualEnvironment, _, childSitesShape⟩ :=
        CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions finalEnvironment
          atom selected childSites notLiteral childAccepted
      let site : CBindingWalk.Site :=
        ⟨atom.name, selected, actualEnvironment, finalEnvironment⟩
      have childSitesEquality : childSites = [site] := by
        simpa [site] using childSitesShape
      have walked : CBindingWalk.walk (walkFuel + 1) definitions finalEnvironment
          (.atom atom selected) = some [site] := by
        rw [← childSitesEquality]
        exact childAccepted
      have siteInChild : site ∈ childSites := by
        rw [childSitesEquality]
        simp
      have siteInFunctionBody := childIncluded site siteInChild
      have siteInProgram := CBindingWalk.references_occurrence_function_body_sites_mem
        builtinsAccepted definitionsAccepted referencesAccepted occurrence
        functionPartsAccepted parametersAccepted bodyAccepted site siteInFunctionBody
      exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
        builtinsLexical referencesAccepted siteInProgram notLiteral walked
        (allSitesAccepted site siteInProgram) checked

/-- Global decoder agreement for a lambda-bound path inside a parallel-let
initializer of a match case. The initializer walk uses the case environment;
the lambda body walk uses the parameter-extended environment. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetLambdaInitializerPathAtom
    {fuel matchFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites bodySites declarationSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next functionEnvironment : CBindingWalk.Environment}
    {parts : Node × List Node × Node}
    {matchHead scrutinee caseBody letHead letBody initializer lambdaHead annotation
      lambdaBody : Node}
    {bindings parameters cases : List Node}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (matchFuel + 2) forms builtins =
      some allSites)
    (allSitesAccepted : ∀ site, site ∈ allSites → CBindingWalk.accepts site = true)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (matchFuel + 2)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some functionEnvironment)
    (matchBodyShape : parts.2.2 = .list (matchHead :: scrutinee :: cases))
    (bodyAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      parts.2.2 = some bodySites)
    (caseBodyMember : caseBody ∈ CBindingWalk.matchCaseBodyNodes cases)
    (caseBodyShape : caseBody = .list [letHead, .list bindings, letBody])
    (initializerMember : initializer ∈ CBindingWalk.bindingValueNodes bindings)
    (initializerShape : initializer =
      .list [lambdaHead, .list parameters, annotation, lambdaBody])
    (path : CBindingWalk.WalkChildPath lambdaBody (.atom atom selected))
    (isLambda : CBindingWalk.named lambdaHead "lambda" = true)
    (isLet : CBindingWalk.named letHead "let" = true)
    (notLambdaLet : CBindingWalk.named letHead "lambda" = false)
    (isMatch : CBindingWalk.named matchHead "match" = true)
    (notLambdaMatch : CBindingWalk.named matchHead "lambda" = false)
    (notLetMatch : CBindingWalk.named matchHead "let" = false)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have matchAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      (.list (matchHead :: scrutinee :: cases)) = some bodySites := by
    simpa [matchBodyShape] using bodyAccepted
  obtain ⟨caseEnvironment, lambdaEnvironment, subfuel, childSites, childAccepted,
      childIncluded⟩ :=
    CBindingWalk.walk_match_case_let_initializer_lambda_child_path_sites_mem matchFuel
      definitions functionEnvironment matchHead scrutinee caseBody letHead letBody
      initializer lambdaHead annotation lambdaBody (.atom atom selected) bindings
      parameters cases bodySites caseBodyMember caseBodyShape initializerMember
      initializerShape path isLambda isLet notLambdaLet isMatch notLambdaMatch notLetMatch
      matchAccepted
  cases subfuel with
  | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
  | succ walkFuel =>
      obtain ⟨actualEnvironment, _, childSitesShape⟩ :=
        CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions lambdaEnvironment
          atom selected childSites notLiteral childAccepted
      let site : CBindingWalk.Site :=
        ⟨atom.name, selected, actualEnvironment, lambdaEnvironment⟩
      have childSitesEquality : childSites = [site] := by
        simpa [site] using childSitesShape
      have walked : CBindingWalk.walk (walkFuel + 1) definitions lambdaEnvironment
          (.atom atom selected) = some [site] := by
        rw [← childSitesEquality]
        exact childAccepted
      have siteInChild : site ∈ childSites := by
        rw [childSitesEquality]
        simp
      have siteInFunctionBody := childIncluded site siteInChild
      have siteInProgram := CBindingWalk.references_occurrence_function_body_sites_mem
        builtinsAccepted definitionsAccepted referencesAccepted occurrence
        functionPartsAccepted parametersAccepted bodyAccepted site siteInFunctionBody
      exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
        builtinsLexical referencesAccepted siteInProgram notLiteral walked
        (allSitesAccepted site siteInProgram) checked

/-- Global decoder agreement through nested binder changes: the selected
match-case let initializer is a lambda, its body is a parallel let, and the
target atom lies on an environment-preserving path in that inner let body. -/
theorem decodeExprLoweringAgreement.checkedGlobal_of_functionMatchCaseLetLambdaInnerLetBodyPathAtom
    {fuel matchFuel : Nat} {headers : List Header}
    {variables : List String} {locals : List Nat} {forms : List Node}
    {builtins globalEnvironment : CBindingWalk.Environment}
    {allSites bodySites declarationSites : List CBindingWalk.Site}
    {definitions : CBindingWalk.Definitions}
    {form : Node} {targetEnvironment next functionEnvironment : CBindingWalk.Environment}
    {parts : Node × List Node × Node}
    {matchHead scrutinee caseBody letHead letBody initializer lambdaHead annotation
      lambdaBody innerLetHead innerLetBody : Node}
    {bindings parameters innerBindings cases : List Node}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (builtinsAccepted : CBindingWalk.globals forms builtins = some globalEnvironment)
    (definitionsAccepted : CBindingWalk.definitionScopes forms globalEnvironment =
      some definitions)
    (referencesAccepted : CBindingWalk.references (matchFuel + 2) forms builtins =
      some allSites)
    (allSitesAccepted : ∀ site, site ∈ allSites → CBindingWalk.accepts site = true)
    (occurrence : CBindingWalk.ProgramDeclarationOccurrence (matchFuel + 2)
      definitions forms globalEnvironment form targetEnvironment declarationSites next)
    (functionPartsAccepted : CBindingWalk.functionParts form = some parts)
    (parametersAccepted : CBindingWalk.bindParameters parts.2.1 targetEnvironment =
      some functionEnvironment)
    (matchBodyShape : parts.2.2 = .list (matchHead :: scrutinee :: cases))
    (bodyAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      parts.2.2 = some bodySites)
    (caseBodyMember : caseBody ∈ CBindingWalk.matchCaseBodyNodes cases)
    (caseBodyShape : caseBody = .list [letHead, .list bindings, letBody])
    (initializerMember : initializer ∈ CBindingWalk.bindingValueNodes bindings)
    (initializerShape : initializer =
      .list [lambdaHead, .list parameters, annotation, lambdaBody])
    (lambdaBodyShape : lambdaBody =
      .list [innerLetHead, .list innerBindings, innerLetBody])
    (path : CBindingWalk.WalkChildPath innerLetBody (.atom atom selected))
    (isLambda : CBindingWalk.named lambdaHead "lambda" = true)
    (isInnerLet : CBindingWalk.named innerLetHead "let" = true)
    (notLambdaInnerLet : CBindingWalk.named innerLetHead "lambda" = false)
    (isLet : CBindingWalk.named letHead "let" = true)
    (notLambdaLet : CBindingWalk.named letHead "lambda" = false)
    (isMatch : CBindingWalk.named matchHead "match" = true)
    (notLambdaMatch : CBindingWalk.named matchHead "lambda" = false)
    (notLetMatch : CBindingWalk.named matchHead "let" = false)
    (notLiteral : CBindingWalk.literal atom.name = false)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.global index arguments) := by
  have matchAccepted : CBindingWalk.walk (matchFuel + 2) definitions functionEnvironment
      (.list (matchHead :: scrutinee :: cases)) = some bodySites := by
    simpa [matchBodyShape] using bodyAccepted
  obtain ⟨caseEnvironment, finalEnvironment, subfuel, childSites, childAccepted,
      childIncluded⟩ :=
    CBindingWalk.walk_match_case_let_initializer_lambda_let_body_child_path_sites_mem
      matchFuel definitions functionEnvironment matchHead scrutinee caseBody letHead
      letBody initializer lambdaHead annotation lambdaBody innerLetHead innerLetBody
      (.atom atom selected) bindings parameters innerBindings cases bodySites caseBodyMember
      caseBodyShape initializerMember initializerShape lambdaBodyShape path isLambda
      isInnerLet notLambdaInnerLet isLet notLambdaLet isMatch notLambdaMatch notLetMatch
      matchAccepted
  cases subfuel with
  | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
  | succ walkFuel =>
      obtain ⟨actualEnvironment, _, childSitesShape⟩ :=
        CBindingWalk.walk_atom_nonliteral_site_shape walkFuel definitions finalEnvironment
          atom selected childSites notLiteral childAccepted
      let site : CBindingWalk.Site :=
        ⟨atom.name, selected, actualEnvironment, finalEnvironment⟩
      have childSitesEquality : childSites = [site] := by
        simpa [site] using childSitesShape
      have walked : CBindingWalk.walk (walkFuel + 1) definitions finalEnvironment
          (.atom atom selected) = some [site] := by
        rw [← childSitesEquality]
        exact childAccepted
      have siteInChild : site ∈ childSites := by
        rw [childSitesEquality]
        simp
      have siteInFunctionBody := childIncluded site siteInChild
      have siteInProgram := CBindingWalk.references_occurrence_function_body_sites_mem
        builtinsAccepted definitionsAccepted referencesAccepted occurrence
        functionPartsAccepted parametersAccepted bodyAccepted site siteInFunctionBody
      exact decodeExprLoweringAgreement.checkedGlobal_of_programSite distinctHeaders
        builtinsLexical referencesAccepted siteInProgram notLiteral walked
        (allSitesAccepted site siteInProgram) checked

private def duplicateIdentityHeaders : List Header :=
  [⟨5, [], [], .integer, .atom ⟨"zero", none, 0⟩ 5, 0, "first"⟩,
   ⟨5, [], [], .integer, .atom ⟨"one", none, 1⟩ 5, 1, "second"⟩]

private def duplicateIdentityNode : Node := .atom ⟨"g", none, 2⟩ 5

/-- The production decoder picks the first matching global identity, while
the production source checker accepts an explicitly supplied later slot with
the same identity. This concrete boundary case shows why global-identity
uniqueness must be part of any checker-to-decoder T1 bridge (or its interface
must carry the selected declaration explicitly). -/
theorem duplicate_global_identity_decoding_uses_first_slot :
    decodeExpr 1 duplicateIdentityHeaders duplicateIdentityNode =
      some (.global 0) := rfl

theorem duplicate_global_identity_checker_accepts_later_slot :
    ExpansionLowering.checkExpr 1 duplicateIdentityHeaders [] [] false
      duplicateIdentityNode (.global 1 []) = true := rfl

/-- A successful typed check on a boolean atom directly constructs its named
decode/lowering agreement. This is a checker-driven base case for recursive
agreement synthesis. -/
theorem decodeExprLoweringAgreement.checkedBool
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Bool}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.bool value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.bool value) := by
  cases value with
  | false =>
      simp [ExpansionLowering.checkExpr] at checked
      rcases checked with ⟨selectedZero, nameMatches⟩
      have selectedEq : selected = 0 := selectedZero
      have nameEq : atom.name = "false" := nameMatches
      subst selected
      refine ⟨.bool false, ?_, ?_⟩
      · simp_all [decodeExpr] <;> decide
      · simp [lower_eq, PolyIR.erase]
  | true =>
      simp [ExpansionLowering.checkExpr] at checked
      rcases checked with ⟨selectedZero, nameMatches⟩
      have selectedEq : selected = 0 := selectedZero
      have nameEq : atom.name = "true" := nameMatches
      subst selected
      refine ⟨.bool true, ?_, ?_⟩
      · simp_all [decodeExpr] <;> decide
      · simp [lower_eq, PolyIR.erase]

/-- A successful typed check on a unit atom directly constructs its named
decode/lowering agreement. -/
theorem decodeExprLoweringAgreement.checkedUnit
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) .unit = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) .unit := by
  simp [ExpansionLowering.checkExpr] at checked
  rcases checked with ⟨selectedZero, nameMatches⟩
  have selectedEq : selected = 0 := selectedZero
  have nameEq : atom.name = "unit" := nameMatches
  subst selected
  refine ⟨.unit, ?_, ?_⟩
  · have notTrue : ¬ ("unit" = "true") := by decide
    have notFalse : ¬ ("unit" = "false") := by decide
    simp [decodeExpr, nameEq, notTrue, notFalse]
  · simp [lower_eq, PolyIR.erase]

/-- Boolean agreement for an arbitrary node follows directly from checker
inversion and the existing keyword-specific atom agreement. -/
theorem decodeExprLoweringAgreement.checkedBoolNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : Bool}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.bool value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node (.bool value) := by
  obtain ⟨atom, selected, nodeEq, atomChecked⟩ :=
    ExpansionLowering.checkExpr_bool_shape checked
  have agreement := decodeExprLoweringAgreement.checkedBool atomChecked
  simpa [nodeEq] using agreement

/-- Checked-decoder form of boolean agreement. The exact result supplies the
raw decoder witness while checker inversion identifies the reserved atom. -/
theorem decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : Bool}
    (decoded : decodeExprChecked (fuel + 1) headers node = some (.bool value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.bool value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node (.bool value) := by
  have rawDecoded := (decodeExprChecked_spec decoded).1
  obtain ⟨named, namedDecoded, lowered⟩ :=
    decodeExprLoweringAgreement.checkedBoolNode checked
  have namedEq : named = .bool value := Option.some.inj (namedDecoded.symm.trans rawDecoded)
  subst named
  exact ⟨.bool value, rawDecoded, lowered⟩

/-- Fuel-polymorphic Boolean child adapter. Parent checker splits expose the
child fuel as an arbitrary natural; zero fuel is impossible for a successful
check, and positive fuel reduces to the usual successor theorem. -/
theorem decodeExprLoweringAgreement.checkedBoolNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : Bool} {named : Expr}
    (decoded : decodeExprChecked fuel headers node = Option.some named)
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false
      node (.bool value) = true) :
    decodeExprLoweringAgreement fuel headers locals node (.bool value) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.alignCheckedDecode
          (decodeExprLoweringAgreement.checkedBoolNode (fuel := fuel) checked)
          decoded)

/-- Unit agreement for an arbitrary node follows directly from checker
inversion and the existing reserved-keyword atom agreement. -/
theorem decodeExprLoweringAgreement.checkedUnitNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node .unit = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node .unit := by
  obtain ⟨atom, selected, nodeEq, atomChecked⟩ :=
    ExpansionLowering.checkExpr_unit_shape checked
  have agreement := decodeExprLoweringAgreement.checkedUnit atomChecked
  simpa [nodeEq] using agreement

/-- Checked-decoder form of unit agreement, mirroring the boolean wrapper. -/
theorem decodeExprLoweringAgreement.checkedUnitNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    (decoded : decodeExprChecked (fuel + 1) headers node = some .unit)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node .unit = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node .unit := by
  have rawDecoded := (decodeExprChecked_spec decoded).1
  obtain ⟨named, namedDecoded, lowered⟩ :=
    decodeExprLoweringAgreement.checkedUnitNode checked
  have namedEq : named = .unit := Option.some.inj (namedDecoded.symm.trans rawDecoded)
  subst named
  exact ⟨.unit, rawDecoded, lowered⟩

/-- A successful string-literal check supplies the parser result used by the
ordered named decoder, so the decoder and typed lowering agree on the leaf. -/
theorem decodeExprLoweringAgreement.checkedString
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : String}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.string value) = true)
    (startsQuote : atom.name.startsWith "\"" = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.string value) := by
  change (selected == 0 && Lexical.readStringLiteral atom.name == some value) = true
    at checked
  have parts : (selected == 0) = true ∧
      (Lexical.readStringLiteral atom.name == some value) = true := by
    simpa only [Bool.and_eq_true] using checked
  have selectedEq : selected = 0 := (beq_iff_eq selected 0).mp parts.1
  have parsedValue : Lexical.readStringLiteral atom.name = some value :=
    (beq_iff_eq _ _).mp parts.2
  have notTrue : atom.name ≠ "true" := by
    intro equal
    rw [equal] at startsQuote
    have impossible : ("true" : String).startsWith "\"" = false := by decide
    rw [impossible] at startsQuote
    contradiction
  have notFalse : atom.name ≠ "false" := by
    intro equal
    rw [equal] at startsQuote
    have impossible : ("false" : String).startsWith "\"" = false := by decide
    rw [impossible] at startsQuote
    contradiction
  have notUnit : atom.name ≠ "unit" := by
    intro equal
    rw [equal] at startsQuote
    have impossible : ("unit" : String).startsWith "\"" = false := by decide
    rw [impossible] at startsQuote
    contradiction
  refine ⟨.string value, ?_, ?_⟩
  · simp [decodeExpr, notTrue, notFalse, notUnit, selectedEq, startsQuote, parsedValue]
  · simp [lower_eq, PolyIR.erase]

/-- A checked string leaf agrees with the decoder whenever its exact output is
known. Decoder inversion supplies the prefix conditions for the ordered
literal branches. -/
theorem decodeExprLoweringAgreement.checkedString_of_decoded
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : String}
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) = some (.string value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.string value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.string value) := by
  obtain ⟨_parsedValue, _selectedZero, startsQuote,
      _notTrue, _notFalse, _notUnit⟩ := decodeExpr_atom_string_result_inv decoded
  exact decodeExprLoweringAgreement.checkedString checked startsQuote

/-- A successful character-literal check supplies the parser result used by
the ordered named decoder, so the decoder and typed lowering agree. -/
theorem decodeExprLoweringAgreement.checkedCharacter
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Char}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.character value) = true)
    (startsCharacter : atom.name.startsWith "#\\" = true)
    (notQuote : atom.name.startsWith "\"" = false) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.character value) := by
  change (selected == 0 && Lexical.readCharacterLiteral atom.name == some value) = true
    at checked
  have parts : (selected == 0) = true ∧
      (Lexical.readCharacterLiteral atom.name == some value) = true := by
    simpa only [Bool.and_eq_true] using checked
  have selectedEq : selected = 0 := (beq_iff_eq selected 0).mp parts.1
  have parsedValue : Lexical.readCharacterLiteral atom.name = some value :=
    (beq_iff_eq _ _).mp parts.2
  have notTrue : atom.name ≠ "true" := by
    intro equal
    rw [equal] at startsCharacter
    have impossible : ("true" : String).startsWith "#\\" = false := by decide
    rw [impossible] at startsCharacter
    contradiction
  have notFalse : atom.name ≠ "false" := by
    intro equal
    rw [equal] at startsCharacter
    have impossible : ("false" : String).startsWith "#\\" = false := by decide
    rw [impossible] at startsCharacter
    contradiction
  have notUnit : atom.name ≠ "unit" := by
    intro equal
    rw [equal] at startsCharacter
    have impossible : ("unit" : String).startsWith "#\\" = false := by decide
    rw [impossible] at startsCharacter
    contradiction
  refine ⟨.character value, ?_, ?_⟩
  · simp [decodeExpr, notTrue, notFalse, notUnit, selectedEq, notQuote,
      startsCharacter, parsedValue]
  · simp [lower_eq, PolyIR.erase]

/-- Exact character decoder output supplies the ordered-branch facts for the
checker-driven character agreement. -/
theorem decodeExprLoweringAgreement.checkedCharacter_of_decoded
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Char}
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) = some (.character value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.character value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.character value) := by
  obtain ⟨parsedValue, _selectedZero, notQuote, startsCharacter⟩ :=
    decodeExpr_atom_character_result_inv decoded
  exact decodeExprLoweringAgreement.checkedCharacter checked startsCharacter notQuote

/-- Checked-decoder wrapper for string leaves. -/
theorem decodeExprLoweringAgreement.checkedString_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : String}
    (decoded : decodeExprChecked (fuel + 1) headers (.atom atom selected) =
      some (.string value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.string value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.string value) :=
  decodeExprLoweringAgreement.checkedString_of_decoded
    (decodeExprChecked_spec decoded).1 checked

/-- Checked-decoder wrapper for character leaves. -/
theorem decodeExprLoweringAgreement.checkedCharacter_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Char}
    (decoded : decodeExprChecked (fuel + 1) headers (.atom atom selected) =
      some (.character value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.character value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.character value) :=
  decodeExprLoweringAgreement.checkedCharacter_of_decoded
    (decodeExprChecked_spec decoded).1 checked

/-- A checked integer atom agrees with operational decoding once the lexical
source boundary excludes the earlier keyword/string/character branches. The
float branch is discharged from the checker-provided integer grammar. -/
theorem decodeExprLoweringAgreement.checkedInt
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Int}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.int value) = true)
    (notString : atom.name.startsWith "\"" = false)
    (notCharacter : atom.name.startsWith "#\\" = false) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.int value) := by
  obtain ⟨selectedEq, integerLexical, parsedValue⟩ :=
    ExpansionLowering.checkExpr_atom_int_inv checked
  have noKeyword := Lexical.integerLiteral_not_keywords atom.name integerLexical
  have notFloat := Lexical.integerLiteral_not_floatLiteral atom.name.toList integerLexical
  refine ⟨.int value, ?_, ?_⟩
  · simp [decodeExpr, noKeyword.1, noKeyword.2.1, noKeyword.2.2,
      notString, notCharacter, notFloat, selectedEq, integerLexical, parsedValue]
  · simp [lower_eq, PolyIR.erase]

/-- An exact integer result from the operational decoder supplies the ordered
literal-branch exclusions needed by the checker-driven integer agreement.
This lets recursive callers use decoder evidence directly instead of carrying
independent prefix assumptions. -/
theorem decodeExprLoweringAgreement.checkedInt_of_decoded
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Int}
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) = some (.int value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.int value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.int value) := by
  obtain ⟨selectedZero, integerLexical, _⟩ :=
    ExpansionLowering.checkExpr_atom_int_inv checked
  have selectedEq : selected = 0 := selectedZero
  subst selected
  have noKeywords := Lexical.integerLiteral_not_keywords atom.name integerLexical
  have notString : atom.name.startsWith "\"" = false := by
    cases stringPrefix : atom.name.startsWith "\"" with
    | false => rfl
    | true =>
        cases parsed : Lexical.readStringLiteral atom.name with
        | none => simp [decodeExpr, stringPrefix, noKeywords.1,
            noKeywords.2.1, noKeywords.2.2, parsed] at decoded
        | some value' =>
            have impossible : False := by
              simp [decodeExpr, stringPrefix, noKeywords.1,
                noKeywords.2.1, noKeywords.2.2, parsed] at decoded
            exact impossible.elim
  have notCharacter : atom.name.startsWith "#\\" = false := by
    cases characterPrefix : atom.name.startsWith "#\\" with
    | false => rfl
    | true =>
        cases parsed : Lexical.readCharacterLiteral atom.name with
        | none => simp [decodeExpr, noKeywords.1, noKeywords.2.1,
            noKeywords.2.2, notString, characterPrefix, parsed] at decoded
        | some value' =>
            have impossible : False := by
              simp [decodeExpr, noKeywords.1, noKeywords.2.1,
                noKeywords.2.2, notString, characterPrefix, parsed] at decoded
            exact impossible.elim
  exact decodeExprLoweringAgreement.checkedInt checked notString notCharacter

/-- A checked float atom agrees with decoding when the exact parser result is
also available. The checker uses `Float` BEq, which is not lawful in Lean 4.8,
so its Boolean success alone cannot be turned into this exact-value premise. -/
theorem decodeExprLoweringAgreement.checkedFloat
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Float}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.float value) = true)
    (parsedValue : Lexical.readFloatLiteral atom.name = some value)
    (notString : atom.name.startsWith "\"" = false)
    (notCharacter : atom.name.startsWith "#\\" = false) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.float value) := by
  obtain ⟨selectedEq, _comparison⟩ := ExpansionLowering.checkExpr_atom_float_inv checked
  have floatLexical := Lexical.readFloatLiteral_lexical parsedValue
  have noKeyword := Lexical.floatLiteral_not_keywords atom.name floatLexical
  refine ⟨.float value, ?_, ?_⟩
  · simp [decodeExpr, noKeyword.1, noKeyword.2.1, noKeyword.2.2,
      notString, notCharacter, selectedEq, floatLexical, parsedValue]
  · simp [lower_eq, PolyIR.erase]

/-- A checked float leaf agrees with decoding when exact decoder output is
available. The decoder inversion supplies the parser value and branch
exclusions, avoiding an unlawful `Float` BEq-to-equality conversion. -/
theorem decodeExprLoweringAgreement.checkedFloat_of_decoded
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Float}
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) = some (.float value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.float value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.float value) := by
  obtain ⟨parsedValue, notString, notCharacter, _notTrue, _notFalse, _notUnit⟩ :=
    decodeExpr_atom_float_result_inv decoded
  exact decodeExprLoweringAgreement.checkedFloat checked parsedValue
    notString notCharacter

/-- Checked-decoder wrapper for integer leaves. -/
theorem decodeExprLoweringAgreement.checkedInt_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Int}
    (decoded : decodeExprChecked (fuel + 1) headers (.atom atom selected) =
      some (.int value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.int value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.int value) :=
  decodeExprLoweringAgreement.checkedInt_of_decoded
    (decodeExprChecked_spec decoded).1 checked

/-- Integer agreement for an arbitrary node follows from the checked decoder
result and typed checker: the checker inversion recovers the exact atom. -/
theorem decodeExprLoweringAgreement.checkedIntNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : Int}
    (decoded : decodeExprChecked (fuel + 1) headers node = some (.int value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.int value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node (.int value) := by
  obtain ⟨atom, selected, nodeEq, atomChecked⟩ :=
    ExpansionLowering.checkExpr_int_shape checked
  have decodedRaw := (decodeExprChecked_spec decoded).1
  have decodedAtom : decodeExpr (fuel + 1) headers (.atom atom selected) =
      some (.int value) := by
    simpa [nodeEq] using decodedRaw
  have agreement := decodeExprLoweringAgreement.checkedInt_of_decoded
    decodedAtom atomChecked
  simpa [nodeEq] using agreement

/-- Checked-decoder wrapper for floating-point leaves. The exact value comes
from the decoder result, so no unsound conversion from Float BEq is needed. -/
theorem decodeExprLoweringAgreement.checkedFloat_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Float}
    (decoded : decodeExprChecked (fuel + 1) headers (.atom atom selected) =
      some (.float value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.float value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.float value) :=
  decodeExprLoweringAgreement.checkedFloat_of_decoded
    (decodeExprChecked_spec decoded).1 checked

/-- Float agreement for an arbitrary node uses the exact checked-decoder
output, preserving the restriction against deriving equality from Float BEq. -/
theorem decodeExprLoweringAgreement.checkedFloatNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : Float}
    (decoded : decodeExprChecked (fuel + 1) headers node = some (.float value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.float value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node (.float value) := by
  obtain ⟨atom, selected, nodeEq, atomChecked⟩ :=
    ExpansionLowering.checkExpr_float_shape checked
  have decodedRaw := (decodeExprChecked_spec decoded).1
  have decodedAtom : decodeExpr (fuel + 1) headers (.atom atom selected) =
      some (.float value) := by
    simpa [nodeEq] using decodedRaw
  have agreement := decodeExprLoweringAgreement.checkedFloat_of_decoded
    decodedAtom atomChecked
  simpa [nodeEq] using agreement

/-- String agreement for an arbitrary node, using exact checked-decoder
evidence after inverting the typed checker to an atom. -/
theorem decodeExprLoweringAgreement.checkedStringNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : String}
    (decoded : decodeExprChecked (fuel + 1) headers node = some (.string value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.string value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node (.string value) := by
  obtain ⟨atom, selected, nodeEq, atomChecked⟩ :=
    ExpansionLowering.checkExpr_string_shape checked
  have decodedAtom : decodeExprChecked (fuel + 1) headers (.atom atom selected) =
      some (.string value) := by
    simpa [nodeEq] using decoded
  have agreement := decodeExprLoweringAgreement.checkedString_of_checkedDecode
    decodedAtom atomChecked
  simpa [nodeEq] using agreement

/-- Character agreement for an arbitrary node, using exact checked-decoder
evidence after inverting the typed checker to an atom. -/
theorem decodeExprLoweringAgreement.checkedCharacterNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : Char}
    (decoded : decodeExprChecked (fuel + 1) headers node = some (.character value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.character value) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node (.character value) := by
  obtain ⟨atom, selected, nodeEq, atomChecked⟩ :=
    ExpansionLowering.checkExpr_character_shape checked
  have decodedAtom : decodeExprChecked (fuel + 1) headers (.atom atom selected) =
      some (.character value) := by
    simpa [nodeEq] using decoded
  have agreement := decodeExprLoweringAgreement.checkedCharacter_of_checkedDecode
    decodedAtom atomChecked
  simpa [nodeEq] using agreement

/-- Package the checked local-variable leaf as the recursive agreement
relation consumed by the forward constructor lemmas below. -/
theorem decodeExprLoweringAgreement.localVariable
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool}
    {atom : CMacroCopy.Atom} {selected index : Nat}
    (distinctLocals : DistinctIds locals)
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) =
      some (.var selected))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals
      allowInference (.atom atom selected) (.var index) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.var index) := by
  refine ⟨.var selected, decoded, ?_⟩
  have lowered := decodeExpr_local_variable_lowering
    distinctLocals decoded checked
  simp only [decoded, Option.map] at lowered
  exact Option.some.inj lowered

/-- Build a checked local-variable agreement from the lexical and identity
facts that make the ordered decoder choose the local-variable fallback. The
three conditions are kept explicit because `checkExpr`'s variable branch
checks the selected slot but not the token spelling or global/primitive ID
disjointness. -/
theorem decodeExprLoweringAgreement.checkedLocalVariable
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected index : Nat}
    (distinctLocals : DistinctIds locals)
    (identifier : Lexical.identifier atom.name = true)
    (globalMissing : globalIndex selected headers = none)
    (primitiveMissing : readPrimitive selected = none)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.var index) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.var index) := by
  have decoded : decodeExpr (fuel + 1) headers (.atom atom selected) = some (.var selected) := by
    have identifierFacts := identifier
    simp [Lexical.identifier, Lexical.literal] at identifierFacts
    simp [decodeExpr, globalMissing, primitiveMissing, Lexical.identifier,
      Lexical.literal, identifierFacts]
  exact decodeExprLoweringAgreement.localVariable distinctLocals decoded checked

/-- A successfully decoded atom that also passes the source checker already
has enough ordered-decoder evidence for the local-variable case.  This form
is useful when the checked decoder is the producer of the named expression:
it avoids re-proving identifier, global-absence, and primitive-absence facts
from the atom spelling. -/
theorem decodeExprLoweringAgreement.checkedLocalVariable_of_decoded
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected index : Nat}
    (distinctLocals : DistinctIds locals)
    (decoded : decodeExpr (fuel + 1) headers (.atom atom selected) =
      some (.var selected))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.var index) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.var index) :=
  decodeExprLoweringAgreement.localVariable distinctLocals decoded checked

/-- Use the checked top-level decoder result directly for a local atom. The
`decodeExprChecked_spec` projection recovers the exact unchecked decoder
result, so callers do not need to unfold the let-layout validation wrapper. -/
theorem decodeExprLoweringAgreement.checkedLocalVariable_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected index : Nat}
    (distinctLocals : DistinctIds locals)
    (decoded : decodeExprChecked (fuel + 1) headers (.atom atom selected) =
      some (.var selected))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.var index) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.var index) := by
  exact decodeExprLoweringAgreement.checkedLocalVariable_of_decoded
    distinctLocals (decodeExprChecked_spec decoded).1 checked

/-- Arbitrary-node local-variable agreement follows from the exact checked
decoder result. The checker recovers the selected local identity; decoder
inversion uses the primitive-result exclusion to show the ordered decoder
selected that same identity. -/
theorem decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {index selected : Nat}
    (distinctLocals : DistinctIds locals)
    (decoded : decodeExprChecked (fuel + 1) headers node = some (.var selected))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.var index) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node (.var index) := by
  obtain ⟨atom, atomSelected, nodeEq, atomChecked⟩ :=
    ExpansionLowering.checkExpr_variable_shape checked
  have decodedAtom : decodeExprChecked (fuel + 1) headers (.atom atom atomSelected) =
      some (.var selected) := by
    simpa [nodeEq] using decoded
  have selectedEq : atomSelected = selected := by
    have raw := (decodeExprChecked_spec decodedAtom).1
    unfold decodeExpr at raw
    repeat' (first | split at raw)
    all_goals simp_all
    all_goals
      exfalso
      exact readPrimitive_ne_var (by assumption)
  subst atomSelected
  have agreement := decodeExprLoweringAgreement.checkedLocalVariable_of_checkedDecode
    distinctLocals decodedAtom atomChecked
  simpa [nodeEq] using agreement

/-- List counterpart of `decodeExprLoweringAgreement`. -/
def decodeExprsLoweringAgreement (fuel : Nat) (headers : List Header)
    (locals : List Nat) (nodes : List Node)
    (expressions : List NLisp.Surface.Expr) : Prop :=
  ∃ named, decodeExprs fuel headers nodes = some named ∧
    lowerMany locals named = PolyIR.eraseList expressions

/-- The bounded list decoder combines successful head and tail results in
the expected order. -/
theorem decodeExprs_cons_success
    {fuel : Nat} {headers : List Header} {node : Node} {nodes : List Node}
    {named : Expr} {namedTail : List Expr}
    (headDecoded : decodeExpr fuel headers node = some named)
    (tailDecoded : decodeExprs fuel headers nodes = some namedTail) :
    decodeExprs (fuel + 1) headers (node :: nodes) = some (named :: namedTail) := by
  simp [decodeExprs, headDecoded, tailDecoded]

/-- A nonempty successful list decode exposes the successful head and tail
decodes, without unfolding either recursive child decoder. -/
theorem decodeExprs_cons_inv
    {fuel : Nat} {headers : List Header} {node : Node} {nodes : List Node}
    {named : Expr} {namedTail : List Expr}
    (decoded : decodeExprs (fuel + 1) headers (node :: nodes) =
      some (named :: namedTail)) :
    decodeExpr fuel headers node = some named ∧
      decodeExprs fuel headers nodes = some namedTail := by
  simp only [decodeExprs] at decoded
  change Option.bind (decodeExpr fuel headers node)
    (fun head => Option.bind (decodeExprs fuel headers nodes)
      (fun rest => some (head :: rest))) = some (named :: namedTail) at decoded
  rcases Option.bind_eq_some.mp decoded with ⟨head, headResult, tailResult⟩
  rcases Option.bind_eq_some.mp tailResult with ⟨rest, restResult, outputResult⟩
  have outputEq : head :: rest = named :: namedTail := Option.some.inj outputResult
  have headEq : head = named := (List.cons.inj outputEq).1
  have tailEq : rest = namedTail := (List.cons.inj outputEq).2
  exact ⟨headEq ▸ headResult, tailEq ▸ restResult⟩

/-- A successful decoder result for a nonempty expression list preserves
lowering agreement when its head and tail already have matching lowerings. -/
theorem decodeExprs_cons_lowering
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {node : Node} {nodes : List Node} {named : Expr} {namedTail : List Expr}
    {expression : NLisp.Surface.Expr}
    {expressions : List NLisp.Surface.Expr}
    (decoded : decodeExprs fuel headers (node :: nodes) = some (named :: namedTail))
    (headLowered : lower locals named = PolyIR.erase expression)
    (tailLowered : lowerMany locals namedTail = PolyIR.eraseList expressions) :
    decodeExprsLoweringAgreement fuel headers locals (node :: nodes)
      (expression :: expressions) := by
  refine ⟨named :: namedTail, decoded, ?_⟩
  calc
    lowerMany locals (named :: namedTail) =
        lower locals named :: lowerMany locals namedTail := by
      simpa only [] using (lowerMany_eq locals (named :: namedTail))
    _ = PolyIR.erase expression :: PolyIR.eraseList expressions := by
      rw [headLowered, tailLowered]
    _ = PolyIR.eraseList (expression :: expressions) := by
      simp only [PolyIR.eraseList]

/-- Lift head/tail decoder-lowering agreements through one successful list
decoder step. -/
theorem decodeExprsLoweringAgreement.cons
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {node : Node} {nodes : List Node}
    {expression : NLisp.Surface.Expr} {expressions : List NLisp.Surface.Expr}
    (headAgreement : decodeExprLoweringAgreement fuel headers locals node expression)
    (tailAgreement : decodeExprsLoweringAgreement fuel headers locals nodes expressions) :
    decodeExprsLoweringAgreement (fuel + 1) headers locals (node :: nodes)
      (expression :: expressions) := by
  rcases headAgreement with ⟨named, headDecoded, headLowered⟩
  rcases tailAgreement with ⟨namedTail, tailDecoded, tailLowered⟩
  exact decodeExprs_cons_lowering
    (decodeExprs_cons_success headDecoded tailDecoded) headLowered tailLowered

/-- Synthesize a checked expression-list agreement from head and tail
builders that consume the corresponding recursive checker results. -/
theorem decodeExprsLoweringAgreement.checkedCons
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {node : Node} {nodes : List Node}
    {expression : NLisp.Surface.Expr} {expressions : List NLisp.Surface.Expr}
    (checked : ExpansionLowering.checkExprs (fuel + 1) headers variables locals
      (node :: nodes) (expression :: expressions) = true)
    (headBuilder : ExpansionLowering.checkExpr fuel headers variables locals false
      node expression = true →
      decodeExprLoweringAgreement fuel headers locals node expression)
    (tailBuilder : ExpansionLowering.checkExprs fuel headers variables locals
      nodes expressions = true →
      decodeExprsLoweringAgreement fuel headers locals nodes expressions) :
    decodeExprsLoweringAgreement (fuel + 1) headers locals
      (node :: nodes) (expression :: expressions) := by
  obtain ⟨headChecked, tailChecked⟩ := ExpansionLowering.checkExprs_cons_inv checked
  exact decodeExprsLoweringAgreement.cons
    (headBuilder headChecked) (tailBuilder tailChecked)

/-- Synthesize a checked expression-list agreement by induction on checker
fuel. `leafBuilder` is the expression-level recursive step; the induction
supplies it to each element and reuses the list theorem for the tail. -/
theorem decodeExprsLoweringAgreement.ofChecked
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {nodes : List Node} {expressions : List NLisp.Surface.Expr}
    (leafBuilder : ∀ {fuel : Nat} {headers : List Header} {variables : List String}
      {locals : List Nat} {node : Node} {expression : NLisp.Surface.Expr},
      ExpansionLowering.checkExpr fuel headers variables locals false node expression = true →
      decodeExprLoweringAgreement fuel headers locals node expression)
    (checked : ExpansionLowering.checkExprs fuel headers variables locals nodes expressions = true) :
    decodeExprsLoweringAgreement fuel headers locals nodes expressions := by
  induction fuel generalizing headers variables locals nodes expressions leafBuilder with
  | zero => simp [ExpansionLowering.checkExprs] at checked
  | succ fuel ih =>
      cases nodes with
      | nil =>
          cases expressions with
          | nil =>
              refine ⟨[], ?_, ?_⟩
              · simp [decodeExprs]
              · simp [lowerMany_eq, PolyIR.eraseList]
          | cons expression expressions =>
              simp [ExpansionLowering.checkExprs] at checked
      | cons node nodes =>
          cases expressions with
          | nil => simp [ExpansionLowering.checkExprs] at checked
          | cons expression expressions =>
              obtain ⟨headChecked, tailChecked⟩ :=
                ExpansionLowering.checkExprs_cons_inv checked
              exact decodeExprsLoweringAgreement.cons
                (leafBuilder headChecked) (ih leafBuilder tailChecked)

/-- Split a nonempty list agreement back into head and tail agreements.
The output-length theorem rules out a successful empty decoder result. -/
theorem decodeExprsLoweringAgreement.cons_inv
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {node : Node} {nodes : List Node}
    {expression : NLisp.Surface.Expr} {expressions : List NLisp.Surface.Expr}
    (agreement : decodeExprsLoweringAgreement (fuel + 1) headers locals
      (node :: nodes) (expression :: expressions)) :
    decodeExprLoweringAgreement fuel headers locals node expression ∧
      decodeExprsLoweringAgreement fuel headers locals nodes expressions := by
  rcases agreement with ⟨named, decoded, lowered⟩
  cases named with
  | nil =>
      have impossible : 0 = (node :: nodes).length := by
        simpa using (decodeExprs_length decoded).symm
      simp at impossible
  | cons namedHead namedTail =>
      obtain ⟨headDecoded, tailDecoded⟩ := decodeExprs_cons_inv decoded
      have loweredParts :
          lower locals namedHead :: lowerMany locals namedTail =
            PolyIR.erase expression :: PolyIR.eraseList expressions := by
        have equality := lowered
        rw [lowerMany_eq, PolyIR.eraseList] at equality
        simpa only [] using equality
      have headLowered := (List.cons.inj loweredParts).1
      have tailLowered := (List.cons.inj loweredParts).2
      exact ⟨⟨namedHead, headDecoded, headLowered⟩,
        ⟨namedTail, tailDecoded, tailLowered⟩⟩

/-- Split a nonempty list agreement and its source-check evidence together,
so both recursive children retain the corresponding decoder and checker
premises. -/
theorem decodeExprsLoweringAgreement.cons_inv_checked
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {node : Node} {nodes : List Node}
    {expression : NLisp.Surface.Expr} {expressions : List NLisp.Surface.Expr}
    (agreement : decodeExprsLoweringAgreement (fuel + 1) headers locals
      (node :: nodes) (expression :: expressions))
    (checked : ExpansionLowering.checkExprs (fuel + 1) headers variables locals
      (node :: nodes) (expression :: expressions) = true) :
    (decodeExprLoweringAgreement fuel headers locals node expression ∧
      ExpansionLowering.checkExpr fuel headers variables locals false node expression = true) ∧
    (decodeExprsLoweringAgreement fuel headers locals nodes expressions ∧
      ExpansionLowering.checkExprs fuel headers variables locals nodes expressions = true) := by
  obtain ⟨headAgreement, tailAgreement⟩ :=
    decodeExprsLoweringAgreement.cons_inv agreement
  obtain ⟨headChecked, tailChecked⟩ := ExpansionLowering.checkExprs_cons_inv checked
  exact ⟨⟨headAgreement, headChecked⟩, ⟨tailAgreement, tailChecked⟩⟩

/-- A successful named decoder application preserves the lowering agreement
when its function and argument results already agree with the typed erasures.
This is the application constructor step used by recursive decoder proofs. -/
theorem decodeExpr_application_lowering
    {fuel : Nat} {headers : List Header} {locals : List Nat} {node : Node}
    {namedFunction : Expr} {namedArguments : List Expr}
    {function : NLisp.Surface.Expr} {argumentExpressions : List NLisp.Surface.Expr}
    (decoded : decodeExpr fuel headers node = some (.app namedFunction namedArguments))
    (functionLowered : lower locals namedFunction = PolyIR.erase function)
    (argumentsLowered : lowerMany locals namedArguments =
      PolyIR.eraseList argumentExpressions) :
    decodeExprLoweringAgreement fuel headers locals node
      (.app function argumentExpressions) := by
  refine ⟨.app namedFunction namedArguments, decoded, ?_⟩
  calc
    lower locals (.app namedFunction namedArguments) =
        .app (lower locals namedFunction) (lowerMany locals namedArguments) := by
      simpa only [] using (lower_eq locals (.app namedFunction namedArguments))
    _ = .app (PolyIR.erase function) (PolyIR.eraseList argumentExpressions) := by
      rw [functionLowered, argumentsLowered]
    _ = PolyIR.erase (.app function argumentExpressions) := by
      simp only [PolyIR.erase]

/-- Build parent lowering agreement for an application from the decoder's
successful parent equation and the two recursive child agreements. This is
the forward/compositional counterpart to
`decodeExprLoweringAgreement_application_inv`. -/
theorem decodeExprLoweringAgreement.application
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head : Node} {tail : List Node}
    {function : NLisp.Surface.Expr} {arguments : List NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .application)
    (functionAgreement : decodeExprLoweringAgreement fuel headers locals head function)
    (argumentsAgreement : decodeExprsLoweringAgreement fuel headers locals
      tail arguments) :
    decodeExprLoweringAgreement (fuel + 1) headers locals (.list (head :: tail))
      (.app function arguments) := by
  rcases functionAgreement with ⟨namedFunction, functionDecoded, functionLowered⟩
  rcases argumentsAgreement with ⟨namedArguments, argumentsDecoded, argumentsLowered⟩
  have parentDecoded : decodeExpr (fuel + 1) headers (.list (head :: tail)) =
      some (.app namedFunction namedArguments) := by
    rw [decodeExpr_list_application classified]
    simp [functionDecoded, argumentsDecoded]
  exact decodeExpr_application_lowering parentDecoded functionLowered argumentsLowered

/-- Couple application agreement construction to the typed checker split.
The result retains the inferred-function check and argument-list check. -/
theorem decodeExprLoweringAgreement.checkedApplication
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head : Node} {tail : List Node}
    {function : NLisp.Surface.Expr} {arguments : List NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .application)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: tail)) (.app function arguments) = true)
    (functionAgreement : ExpansionLowering.checkExpr fuel headers variables locals true
      head function = true → decodeExprLoweringAgreement fuel headers locals head function)
    (argumentsAgreement : ExpansionLowering.checkExprs fuel headers variables locals
      tail arguments = true → decodeExprsLoweringAgreement fuel headers locals tail arguments) :
    ExpansionLowering.checkExpr fuel headers variables locals true head function = true ∧
      ExpansionLowering.checkExprs fuel headers variables locals tail arguments = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals (.list (head :: tail))
        (.app function arguments) := by
  obtain ⟨functionChecked, argumentsChecked⟩ :=
    ExpansionLowering.checkExpr_list_application_inv classified checked
  exact ⟨functionChecked, argumentsChecked,
    decodeExprLoweringAgreement.application classified
      (functionAgreement functionChecked) (argumentsAgreement argumentsChecked)⟩

/-- Checker-driven application composition from an arbitrary outer node.
The typed checker determines the generic-call branch and exposes the exact
function/argument source nodes before recursive agreement is composed. -/
theorem decodeExprLoweringAgreement.checkedApplicationNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    {function : NLisp.Surface.Expr} {arguments : List NLisp.Surface.Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.app function arguments) = true)
    (functionAgreement : ∀ {functionNode},
      ExpansionLowering.checkExpr fuel headers variables locals true functionNode function = true →
      decodeExprLoweringAgreement fuel headers locals functionNode function)
    (argumentsAgreement : ∀ {argumentNodes},
      ExpansionLowering.checkExprs fuel headers variables locals argumentNodes arguments = true →
      decodeExprsLoweringAgreement fuel headers locals argumentNodes arguments) :
    ∃ head argumentNodes,
      node = .list (head :: argumentNodes) ∧
      ExpansionLowering.checkExpr fuel headers variables locals true head function = true ∧
      ExpansionLowering.checkExprs fuel headers variables locals argumentNodes arguments = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: argumentNodes)) (.app function arguments) := by
  obtain ⟨head, argumentNodes, nodeEq, classified, functionChecked, argumentsChecked⟩ :=
    ExpansionLowering.checkExpr_application_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: argumentNodes)) (.app function arguments) = true := by
    simpa [nodeEq] using checked
  obtain ⟨functionCheckedBuilt, argumentsCheckedBuilt, agreement⟩ :=
    decodeExprLoweringAgreement.checkedApplication classified checkedShape
      functionAgreement argumentsAgreement
  exact ⟨head, argumentNodes, nodeEq, functionCheckedBuilt,
    argumentsCheckedBuilt, agreement⟩

/-- Build a `.some` parent's lowering agreement from its decoded value
child. The annotation is erased by `PolyIR.erase`; its type validity remains
the typed checker's separate obligation. -/
theorem decodeExprLoweringAgreement.some
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head typeNode valueNode : Node} {ty : NLisp.Surface.Ty}
    {value : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.some)
    (valueAgreement : decodeExprLoweringAgreement fuel headers locals valueNode value) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [typeNode, valueNode])) (.some ty value) := by
  rcases valueAgreement with ⟨namedValue, valueDecoded, valueLowered⟩
  have parentDecoded : decodeExpr (fuel + 1) headers
      (.list (head :: [typeNode, valueNode])) =
        Option.some (Expr.some namedValue) := by
    rw [decodeExpr_list_some classified]
    simp [valueDecoded]
  refine ⟨.some namedValue, parentDecoded, ?_⟩
  calc
    lower locals (.some namedValue) = PolyIR.Term.some (lower locals namedValue) := by
      rw [lower_eq]
    _ = PolyIR.Term.some (PolyIR.erase value) := by rw [valueLowered]
    _ = PolyIR.erase (.some ty value) := by simp [PolyIR.erase]

/-- Combine typed-checker inversion with the forward `.some` constructor.
This is the recursive proof step for a present-option value. -/
theorem decodeExprLoweringAgreement.checkedSome
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head typeNode valueNode : Node}
    {ty : NLisp.Surface.Ty} {value : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.some)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode, valueNode])) (.some ty value) = true)
    (valueAgreement : ExpansionLowering.checkExpr fuel headers variables locals false
      valueNode value = true → decodeExprLoweringAgreement fuel headers locals valueNode value) :
    ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      ExpansionLowering.checkExpr fuel headers variables locals false valueNode value = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [typeNode, valueNode])) (.some ty value) := by
  obtain ⟨typeRead, valueChecked⟩ :=
    ExpansionLowering.checkExpr_list_some_inv classified checked
  exact ⟨typeRead, valueChecked,
    decodeExprLoweringAgreement.some classified (valueAgreement valueChecked)⟩

/-- Checker-driven `.some` composition when the caller knows only the outer
node. The checker inversion recovers the source tag and exact child nodes,
then the recursive child builder is applied to the checked value. -/
theorem decodeExprLoweringAgreement.checkedSomeNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    {ty : NLisp.Surface.Ty} {value : NLisp.Surface.Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.some ty value) = true)
    (valueAgreement : ∀ {valueNode},
      ExpansionLowering.checkExpr fuel headers variables locals false valueNode value = true →
      decodeExprLoweringAgreement fuel headers locals valueNode value) :
    ∃ head typeNode valueNode,
      node = .list (head :: [typeNode, valueNode]) ∧
      ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      ExpansionLowering.checkExpr fuel headers variables locals false valueNode value = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [typeNode, valueNode])) (.some ty value) := by
  obtain ⟨head, typeNode, valueNode, nodeEq, classified, _, _⟩ :=
    ExpansionLowering.checkExpr_some_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode, valueNode])) (.some ty value) = true := by
    simpa [nodeEq] using checked
  obtain ⟨typeReadBuilt, valueCheckedBuilt, agreement⟩ :=
    decodeExprLoweringAgreement.checkedSome classified checkedShape valueAgreement
  exact ⟨head, typeNode, valueNode, nodeEq, typeReadBuilt, valueCheckedBuilt, agreement⟩

/-- Build the `.some` child agreement directly from the checked parent's
decoder result. The aligned-layout fact carried by `decodeExprChecked` is
projected to the value child, so the recursive premise receives the exact
checked child result as well as its source-check evidence. -/
theorem decodeExprLoweringAgreement.checkedSomeNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty}
    {value : NLisp.Surface.Expr} {namedValue : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.some ty value) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node =
      Option.some (Expr.some namedValue))
    (valueAgreement : ∀ {valueNode : Node} {named : Expr},
      ExpansionLowering.checkExpr fuel headers variables locals false valueNode value = true →
      decodeExprChecked fuel headers valueNode = Option.some named →
      decodeExprLoweringAgreement fuel headers locals valueNode value) :
    ∃ head typeNode valueNode,
      node = .list (head :: [typeNode, valueNode]) ∧
      ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      ExpansionLowering.checkExpr fuel headers variables locals false valueNode value = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals node (.some ty value) := by
  obtain ⟨head, typeNode, valueNode, nodeEq, classified, typeRead, valueChecked⟩ :=
    ExpansionLowering.checkExpr_some_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode, valueNode])) (.some ty value) = true := by
    simpa [nodeEq] using checked
  have parentDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: [typeNode, valueNode])) =
        Option.some (NLisp.Named.Expr.some namedValue) := by
    simpa [nodeEq] using parentDecoded
  have valueDecoded := decodeExpr_list_some_inv classified decodedShape
  have parentAligned := (decodeExprChecked_spec decoded).2
  have valueAligned := letLayoutsAligned_some_body namedValue parentAligned
  have checkedValueDecoded : decodeExprChecked fuel headers valueNode = Option.some namedValue := by
    simp [decodeExprChecked, valueDecoded, valueAligned]
  obtain ⟨_, _, agreement⟩ := decodeExprLoweringAgreement.checkedSome
    classified checkedShape (fun childChecked =>
      valueAgreement childChecked checkedValueDecoded)
  exact ⟨head, typeNode, valueNode, nodeEq, typeRead, valueChecked, by
    simpa [nodeEq] using agreement⟩

/-- Compose child agreements through the production conditional decoder and
the named-to-PolyIR lowering. -/
theorem decodeExprLoweringAgreement.ifThenElse
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head conditionNode yesNode noNode : Node}
    {condition yes no : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.ifThenElse)
    (conditionAgreement : decodeExprLoweringAgreement fuel headers locals
      conditionNode condition)
    (yesAgreement : decodeExprLoweringAgreement fuel headers locals yesNode yes)
    (noAgreement : decodeExprLoweringAgreement fuel headers locals noNode no) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [conditionNode, yesNode, noNode]))
      (.ite condition yes no) := by
  rcases conditionAgreement with ⟨namedCondition, conditionDecoded, conditionLowered⟩
  rcases yesAgreement with ⟨namedYes, yesDecoded, yesLowered⟩
  rcases noAgreement with ⟨namedNo, noDecoded, noLowered⟩
  have parentDecoded : decodeExpr (fuel + 1) headers
      (.list (head :: [conditionNode, yesNode, noNode])) =
        Option.some (Expr.ite namedCondition namedYes namedNo) := by
    rw [decodeExpr_list_ifThenElse classified]
    simp [conditionDecoded, yesDecoded, noDecoded]
  refine ⟨.ite namedCondition namedYes namedNo, parentDecoded, ?_⟩
  calc
    lower locals (.ite namedCondition namedYes namedNo) =
        PolyIR.Term.ite (lower locals namedCondition) (lower locals namedYes)
          (lower locals namedNo) := by rw [lower_eq]
    _ = PolyIR.Term.ite (PolyIR.erase condition) (PolyIR.erase yes)
        (PolyIR.erase no) := by rw [conditionLowered, yesLowered, noLowered]
    _ = PolyIR.erase (.ite condition yes no) := by simp [PolyIR.erase]

/-- Couple conditional agreement construction to all three child checks. -/
theorem decodeExprLoweringAgreement.checkedIfThenElse
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head conditionNode yesNode noNode : Node}
    {condition yes no : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .ifThenElse)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [conditionNode, yesNode, noNode])) (.ite condition yes no) = true)
    (conditionAgreement : ExpansionLowering.checkExpr fuel headers variables locals false
      conditionNode condition = true → decodeExprLoweringAgreement fuel headers locals conditionNode condition)
    (yesAgreement : ExpansionLowering.checkExpr fuel headers variables locals false
      yesNode yes = true → decodeExprLoweringAgreement fuel headers locals yesNode yes)
    (noAgreement : ExpansionLowering.checkExpr fuel headers variables locals false
      noNode no = true → decodeExprLoweringAgreement fuel headers locals noNode no) :
    (ExpansionLowering.checkExpr fuel headers variables locals false conditionNode condition = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false yesNode yes = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false noNode no = true) ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [conditionNode, yesNode, noNode])) (.ite condition yes no) := by
  obtain ⟨conditionChecked, yesChecked, noChecked⟩ :=
    ExpansionLowering.checkExpr_list_ifThenElse_inv classified checked
  exact ⟨⟨conditionChecked, yesChecked, noChecked⟩,
    decodeExprLoweringAgreement.ifThenElse classified
      (conditionAgreement conditionChecked) (yesAgreement yesChecked) (noAgreement noChecked)⟩

/-- Checker-driven conditional composition from an arbitrary outer node.
The checker inversion recovers the exact three source children, after which
the recursive agreement builders discharge each accepted child. -/
theorem decodeExprLoweringAgreement.checkedIfThenElseNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    {condition yes no : NLisp.Surface.Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.ite condition yes no) = true)
    (conditionAgreement : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child condition = true →
      decodeExprLoweringAgreement fuel headers locals child condition)
    (yesAgreement : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child yes = true →
      decodeExprLoweringAgreement fuel headers locals child yes)
    (noAgreement : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child no = true →
      decodeExprLoweringAgreement fuel headers locals child no) :
    ∃ head conditionNode yesNode noNode,
      node = .list (head :: [conditionNode, yesNode, noNode]) ∧
      ExpansionLowering.checkExpr fuel headers variables locals false conditionNode condition = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false yesNode yes = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false noNode no = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [conditionNode, yesNode, noNode])) (.ite condition yes no) := by
  obtain ⟨head, conditionNode, yesNode, noNode, nodeEq, classified,
      conditionChecked, yesChecked, noChecked⟩ :=
    ExpansionLowering.checkExpr_ifThenElse_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [conditionNode, yesNode, noNode])) (.ite condition yes no) = true := by
    simpa [nodeEq] using checked
  obtain ⟨_, agreement⟩ :=
    decodeExprLoweringAgreement.checkedIfThenElse classified checkedShape
      conditionAgreement yesAgreement noAgreement
  exact ⟨head, conditionNode, yesNode, noNode, nodeEq,
    conditionChecked, yesChecked, noChecked, agreement⟩

/-- Build conditional child agreements directly from the checked parent's
decoder result. The three raw child decodes and aligned-layout facts are
projected from the exact parent result before invoking recursive builders. -/
theorem decodeExprLoweringAgreement.checkedIfThenElseNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    {condition yes no : NLisp.Surface.Expr}
    {namedCondition namedYes namedNo : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.ite condition yes no) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node =
      Option.some (Expr.ite namedCondition namedYes namedNo))
    (conditionAgreement : ∀ {child : Node} {named : Expr},
      ExpansionLowering.checkExpr fuel headers variables locals false child condition = true →
      decodeExprChecked fuel headers child = Option.some named →
      decodeExprLoweringAgreement fuel headers locals child condition)
    (yesAgreement : ∀ {child : Node} {named : Expr},
      ExpansionLowering.checkExpr fuel headers variables locals false child yes = true →
      decodeExprChecked fuel headers child = Option.some named →
      decodeExprLoweringAgreement fuel headers locals child yes)
    (noAgreement : ∀ {child : Node} {named : Expr},
      ExpansionLowering.checkExpr fuel headers variables locals false child no = true →
      decodeExprChecked fuel headers child = Option.some named →
      decodeExprLoweringAgreement fuel headers locals child no) :
    ∃ head conditionNode yesNode noNode,
      node = .list (head :: [conditionNode, yesNode, noNode]) ∧
      ExpansionLowering.checkExpr fuel headers variables locals false conditionNode condition = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false yesNode yes = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false noNode no = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals node (.ite condition yes no) := by
  obtain ⟨head, conditionNode, yesNode, noNode, nodeEq, classified,
      conditionChecked, yesChecked, noChecked⟩ :=
    ExpansionLowering.checkExpr_ifThenElse_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [conditionNode, yesNode, noNode])) (.ite condition yes no) = true := by
    simpa [nodeEq] using checked
  have parentDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: [conditionNode, yesNode, noNode])) =
        Option.some (NLisp.Named.Expr.ite namedCondition namedYes namedNo) := by
    simpa [nodeEq] using parentDecoded
  obtain ⟨conditionDecoded, yesDecoded, noDecoded⟩ :=
    decodeExpr_list_ifThenElse_inv classified decodedShape
  have parentAligned := (decodeExprChecked_spec decoded).2
  obtain ⟨conditionAligned, yesAligned, noAligned⟩ :=
    letLayoutsAligned_ite_parts namedCondition namedYes namedNo parentAligned
  have checkedConditionDecoded : decodeExprChecked fuel headers conditionNode =
      Option.some namedCondition := by
    simp [decodeExprChecked, conditionDecoded, conditionAligned]
  have checkedYesDecoded : decodeExprChecked fuel headers yesNode =
      Option.some namedYes := by
    simp [decodeExprChecked, yesDecoded, yesAligned]
  have checkedNoDecoded : decodeExprChecked fuel headers noNode =
      Option.some namedNo := by
    simp [decodeExprChecked, noDecoded, noAligned]
  obtain ⟨_, agreement⟩ := decodeExprLoweringAgreement.checkedIfThenElse
    classified checkedShape
    (fun childChecked => conditionAgreement childChecked checkedConditionDecoded)
    (fun childChecked => yesAgreement childChecked checkedYesDecoded)
    (fun childChecked => noAgreement childChecked checkedNoDecoded)
  exact ⟨head, conditionNode, yesNode, noNode, nodeEq,
    conditionChecked, yesChecked, noChecked, by simpa [nodeEq] using agreement⟩

/-- Compose the two recursive children of a typed `Cons` source form with the
production decoder and the lowering/erasure equations. -/
theorem decodeExprLoweringAgreement.cons
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head typeNode headNode tailNode : Node} {ty : NLisp.Surface.Ty}
    {headValue tailValue : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.cons)
    (headAgreement : decodeExprLoweringAgreement fuel headers locals
      headNode headValue)
    (tailAgreement : decodeExprLoweringAgreement fuel headers locals
      tailNode tailValue) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [typeNode, headNode, tailNode]))
      (.cons ty headValue tailValue) := by
  rcases headAgreement with ⟨namedHead, headDecoded, headLowered⟩
  rcases tailAgreement with ⟨namedTail, tailDecoded, tailLowered⟩
  have parentDecoded : decodeExpr (fuel + 1) headers
      (.list (head :: [typeNode, headNode, tailNode])) =
        Option.some (Expr.cons namedHead namedTail) := by
    rw [decodeExpr_list_cons classified]
    simp [headDecoded, tailDecoded]
  refine ⟨.cons namedHead namedTail, parentDecoded, ?_⟩
  calc
    lower locals (.cons namedHead namedTail) =
        PolyIR.Term.cons (lower locals namedHead) (lower locals namedTail) := by
      rw [lower_eq]
    _ = PolyIR.Term.cons (PolyIR.erase headValue) (PolyIR.erase tailValue) := by
      rw [headLowered, tailLowered]
    _ = PolyIR.erase (.cons ty headValue tailValue) := by simp [PolyIR.erase]

/-- Combine checker inversion with the forward typed `Cons` constructor,
retaining the annotation read and both recursive child checks. -/
theorem decodeExprLoweringAgreement.checkedCons
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head typeNode headNode tailNode : Node}
    {ty : NLisp.Surface.Ty} {headValue tailValue : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.cons)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode, headNode, tailNode]))
      (.cons ty headValue tailValue) = true)
    (headAgreement : ExpansionLowering.checkExpr fuel headers variables locals false
      headNode headValue = true → decodeExprLoweringAgreement fuel headers locals headNode headValue)
    (tailAgreement : ExpansionLowering.checkExpr fuel headers variables locals false
      tailNode tailValue = true → decodeExprLoweringAgreement fuel headers locals tailNode tailValue) :
    ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      (ExpansionLowering.checkExpr fuel headers variables locals false headNode headValue = true ∧
        ExpansionLowering.checkExpr fuel headers variables locals false tailNode tailValue = true) ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [typeNode, headNode, tailNode]))
        (.cons ty headValue tailValue) := by
  obtain ⟨typeRead, headChecked, tailChecked⟩ :=
    ExpansionLowering.checkExpr_list_cons_inv classified checked
  exact ⟨typeRead, ⟨headChecked, tailChecked⟩,
    decodeExprLoweringAgreement.cons classified
      (headAgreement headChecked) (tailAgreement tailChecked)⟩

/-- Checker-driven `Cons` composition from an arbitrary outer node. The
checker inversion recovers the annotation and both child nodes before the
recursive agreement builders are applied. -/
theorem decodeExprLoweringAgreement.checkedConsNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty}
    {headValue tailValue : NLisp.Surface.Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.cons ty headValue tailValue) = true)
    (headAgreement : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child headValue = true →
      decodeExprLoweringAgreement fuel headers locals child headValue)
    (tailAgreement : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child tailValue = true →
      decodeExprLoweringAgreement fuel headers locals child tailValue) :
    ∃ head typeNode headNode tailNode,
      node = .list (head :: [typeNode, headNode, tailNode]) ∧
      ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      ExpansionLowering.checkExpr fuel headers variables locals false headNode headValue = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false tailNode tailValue = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [typeNode, headNode, tailNode]))
        (.cons ty headValue tailValue) := by
  obtain ⟨head, typeNode, headNode, tailNode, nodeEq, classified,
      typeRead, headChecked, tailChecked⟩ :=
    ExpansionLowering.checkExpr_cons_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode, headNode, tailNode]))
      (.cons ty headValue tailValue) = true := by
    simpa [nodeEq] using checked
  obtain ⟨typeReadBuilt, ⟨headCheckedBuilt, tailCheckedBuilt⟩, agreement⟩ :=
    decodeExprLoweringAgreement.checkedCons classified checkedShape
      headAgreement tailAgreement
  exact ⟨head, typeNode, headNode, tailNode, nodeEq, typeReadBuilt,
    headCheckedBuilt, tailCheckedBuilt, agreement⟩

/-- Build both `Cons` child agreements directly from the checked parent's
decoder result. Decoder inversion exposes each raw child result and the
layout invariant is projected independently to both children. -/
theorem decodeExprLoweringAgreement.checkedConsNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty}
    {headValue tailValue : NLisp.Surface.Expr} {namedHead namedTail : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.cons ty headValue tailValue) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node =
      Option.some (Expr.cons namedHead namedTail))
    (headAgreement : ∀ {child : Node} {named : Expr},
      ExpansionLowering.checkExpr fuel headers variables locals false child headValue = true →
      decodeExprChecked fuel headers child = Option.some named →
      decodeExprLoweringAgreement fuel headers locals child headValue)
    (tailAgreement : ∀ {child : Node} {named : Expr},
      ExpansionLowering.checkExpr fuel headers variables locals false child tailValue = true →
      decodeExprChecked fuel headers child = Option.some named →
      decodeExprLoweringAgreement fuel headers locals child tailValue) :
    ∃ head typeNode headNode tailNode,
      node = .list (head :: [typeNode, headNode, tailNode]) ∧
      ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      ExpansionLowering.checkExpr fuel headers variables locals false headNode headValue = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false tailNode tailValue = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals node
        (.cons ty headValue tailValue) := by
  obtain ⟨head, typeNode, headNode, tailNode, nodeEq, classified,
      typeRead, headChecked, tailChecked⟩ := ExpansionLowering.checkExpr_cons_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode, headNode, tailNode]))
      (.cons ty headValue tailValue) = true := by
    simpa [nodeEq] using checked
  have parentDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: [typeNode, headNode, tailNode])) =
        Option.some (NLisp.Named.Expr.cons namedHead namedTail) := by
    simpa [nodeEq] using parentDecoded
  obtain ⟨headDecoded, tailDecoded⟩ := decodeExpr_list_cons_inv classified decodedShape
  have parentAligned := (decodeExprChecked_spec decoded).2
  obtain ⟨headAligned, tailAligned⟩ := letLayoutsAligned_cons_parts namedHead namedTail parentAligned
  have checkedHeadDecoded : decodeExprChecked fuel headers headNode = Option.some namedHead := by
    simp [decodeExprChecked, headDecoded, headAligned]
  have checkedTailDecoded : decodeExprChecked fuel headers tailNode = Option.some namedTail := by
    simp [decodeExprChecked, tailDecoded, tailAligned]
  obtain ⟨typeReadBuilt, ⟨headCheckedBuilt, tailCheckedBuilt⟩, agreement⟩ :=
    decodeExprLoweringAgreement.checkedCons classified checkedShape
      (fun childChecked => headAgreement childChecked checkedHeadDecoded)
      (fun childChecked => tailAgreement childChecked checkedTailDecoded)
  exact ⟨head, typeNode, headNode, tailNode, nodeEq, typeReadBuilt,
    headCheckedBuilt, tailCheckedBuilt, by simpa [nodeEq] using agreement⟩

/-- Compose a `begin` form from agreement for its first expression and the
remaining expression list. -/
theorem decodeExprLoweringAgreement.begin
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head firstNode : Node} {restNodes : List Node}
    {first : NLisp.Surface.Expr} {rest : List NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.begin)
    (firstAgreement : decodeExprLoweringAgreement fuel headers locals firstNode first)
    (restAgreement : decodeExprsLoweringAgreement fuel headers locals restNodes rest) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: firstNode :: restNodes)) (.begin first rest) := by
  rcases firstAgreement with ⟨namedFirst, firstDecoded, firstLowered⟩
  rcases restAgreement with ⟨namedRest, restDecoded, restLowered⟩
  have parentDecoded : decodeExpr (fuel + 1) headers
      (.list (head :: firstNode :: restNodes)) =
        Option.some (NLisp.Named.Expr.begin namedFirst namedRest) := by
    rw [decodeExpr_list_begin classified]
    simp [firstDecoded, restDecoded]
  refine ⟨NLisp.Named.Expr.begin namedFirst namedRest, parentDecoded, ?_⟩
  calc
    lower locals (NLisp.Named.Expr.begin namedFirst namedRest) =
        PolyIR.Term.begin (lower locals namedFirst) (lowerMany locals namedRest) := by
      rw [lower_eq]
    _ = PolyIR.Term.begin (PolyIR.erase first) (PolyIR.eraseList rest) := by
      rw [firstLowered, restLowered]
    _ = PolyIR.erase (.begin first rest) := by simp [PolyIR.erase]

/-- Couple `begin` agreement construction to the checker evidence for its
first expression and remaining expression list. -/
theorem decodeExprLoweringAgreement.checkedBegin
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head firstNode : Node} {restNodes : List Node}
    {first : NLisp.Surface.Expr} {rest : List NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.begin)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: firstNode :: restNodes)) (.begin first rest) = true)
    (firstAgreement : ExpansionLowering.checkExpr fuel headers variables locals false
      firstNode first = true → decodeExprLoweringAgreement fuel headers locals firstNode first)
    (restAgreement : ExpansionLowering.checkExprs fuel headers variables locals
      restNodes rest = true → decodeExprsLoweringAgreement fuel headers locals restNodes rest) :
    ExpansionLowering.checkExpr fuel headers variables locals false firstNode first = true ∧
      ExpansionLowering.checkExprs fuel headers variables locals restNodes rest = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: firstNode :: restNodes)) (.begin first rest) := by
  obtain ⟨firstChecked, restChecked⟩ :=
    ExpansionLowering.checkExpr_list_begin_inv classified checked
  exact ⟨firstChecked, restChecked,
    decodeExprLoweringAgreement.begin classified
      (firstAgreement firstChecked) (restAgreement restChecked)⟩

/-- Checker-driven `begin` composition from an arbitrary outer node. The
checker recovers the first child and the remaining expression list, and the
existing recursive builders compose both parts. -/
theorem decodeExprLoweringAgreement.checkedBeginNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    {first : NLisp.Surface.Expr} {rest : List NLisp.Surface.Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.begin first rest) = true)
    (firstAgreement : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child first = true →
      decodeExprLoweringAgreement fuel headers locals child first)
    (restAgreement : ∀ {children : List Node},
      ExpansionLowering.checkExprs fuel headers variables locals children rest = true →
      decodeExprsLoweringAgreement fuel headers locals children rest) :
    ∃ head firstNode restNodes,
      node = .list (head :: firstNode :: restNodes) ∧
      ExpansionLowering.checkExpr fuel headers variables locals false firstNode first = true ∧
      ExpansionLowering.checkExprs fuel headers variables locals restNodes rest = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: firstNode :: restNodes)) (.begin first rest) := by
  obtain ⟨head, firstNode, restNodes, nodeEq, classified, firstChecked, restChecked⟩ :=
    ExpansionLowering.checkExpr_begin_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: firstNode :: restNodes)) (.begin first rest) = true := by
    simpa [nodeEq] using checked
  obtain ⟨firstCheckedBuilt, restCheckedBuilt, agreement⟩ :=
    decodeExprLoweringAgreement.checkedBegin classified checkedShape
      firstAgreement restAgreement
  exact ⟨head, firstNode, restNodes, nodeEq,
    firstCheckedBuilt, restCheckedBuilt, agreement⟩

/-- A typed nil annotation is erased, so its decoder result is already a
lowering agreement without recursive child premises. -/
theorem decodeExprLoweringAgreement.nil
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head typeNode : Node} {ty : NLisp.Surface.Ty}
    (classified : classifyExprListHead head = ExprListHead.nil) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [typeNode])) (.nil ty) := by
  refine ⟨.nil, decodeExpr_list_nil classified, ?_⟩
  rw [lower_eq]
  rfl

/-- A typed none annotation is erased, so its decoder result is already a
lowering agreement without recursive child premises. -/
theorem decodeExprLoweringAgreement.none
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head typeNode : Node} {ty : NLisp.Surface.Ty}
    (classified : classifyExprListHead head = ExprListHead.none) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [typeNode])) (.none ty) := by
  refine ⟨.none, decodeExpr_list_none classified, ?_⟩
  rw [lower_eq]
  rfl

/-- A typed checker result validates the annotation and constructs the
decoder/lowering agreement for `Nil`. -/
theorem decodeExprLoweringAgreement.checkedNil
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head typeNode : Node} {ty : NLisp.Surface.Ty}
    (classified : classifyExprListHead head = .nil)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode])) (.nil ty) = true) :
    ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [typeNode])) (.nil ty) := by
  exact ⟨ExpansionLowering.checkExpr_list_nil_inv classified checked,
    decodeExprLoweringAgreement.nil classified⟩

/-- The corresponding checker-driven result for a typed `None` annotation. -/
theorem decodeExprLoweringAgreement.checkedNone
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head typeNode : Node} {ty : NLisp.Surface.Ty}
    (classified : classifyExprListHead head = .none)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode])) (.none ty) = true) :
    ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [typeNode])) (.none ty) := by
  exact ⟨ExpansionLowering.checkExpr_list_none_inv classified checked,
    decodeExprLoweringAgreement.none classified⟩

/-- Checker-driven `Nil` agreement from an arbitrary outer node. -/
theorem decodeExprLoweringAgreement.checkedNilNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.nil ty) = true) :
    ∃ head typeNode,
      node = .list [head, typeNode] ∧
      ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list [head, typeNode]) (.nil ty) := by
  obtain ⟨head, typeNode, nodeEq, classified, _⟩ :=
    ExpansionLowering.checkExpr_nil_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list [head, typeNode]) (.nil ty) = true := by
    simpa [nodeEq] using checked
  obtain ⟨typeReadBuilt, agreement⟩ :=
    decodeExprLoweringAgreement.checkedNil classified checkedShape
  exact ⟨head, typeNode, nodeEq, typeReadBuilt, agreement⟩

/-- The corresponding checker-driven `None` agreement. -/
theorem decodeExprLoweringAgreement.checkedNoneNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.none ty) = true) :
    ∃ head typeNode,
      node = .list [head, typeNode] ∧
      ExpansionLowering.readType fuel variables typeNode = Option.some ty ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list [head, typeNode]) (.none ty) := by
  obtain ⟨head, typeNode, nodeEq, classified, _⟩ :=
    ExpansionLowering.checkExpr_none_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list [head, typeNode]) (.none ty) = true := by
    simpa [nodeEq] using checked
  obtain ⟨typeReadBuilt, agreement⟩ :=
    decodeExprLoweringAgreement.checkedNone classified checkedShape
  exact ⟨head, typeNode, nodeEq, typeReadBuilt, agreement⟩

/-- Exact checked-decoder variant of the arbitrary-node `Nil` builder. -/
theorem decodeExprLoweringAgreement.checkedNilNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty}
    (decoded : decodeExprChecked (fuel + 1) headers node =
      Option.some NLisp.Named.Expr.nil)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (NLisp.Surface.Expr.nil ty) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node
      (NLisp.Surface.Expr.nil ty) := by
  have rawDecoded := (decodeExprChecked_spec decoded).1
  obtain ⟨head, typeNode, nodeEq, _typeRead, agreement⟩ :=
    decodeExprLoweringAgreement.checkedNilNode checked
  subst node
  rcases agreement with ⟨named, namedDecoded, lowered⟩
  have namedEq : named = NLisp.Named.Expr.nil :=
    Option.some.inj (namedDecoded.symm.trans rawDecoded)
  subst named
  exact ⟨NLisp.Named.Expr.nil, rawDecoded, lowered⟩

/-- Exact checked-decoder variant of the arbitrary-node `None` builder. -/
theorem decodeExprLoweringAgreement.checkedNoneNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty}
    (decoded : decodeExprChecked (fuel + 1) headers node =
      Option.some NLisp.Named.Expr.none)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (NLisp.Surface.Expr.none ty) = true) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node
      (NLisp.Surface.Expr.none ty) := by
  have rawDecoded := (decodeExprChecked_spec decoded).1
  obtain ⟨head, typeNode, nodeEq, _typeRead, agreement⟩ :=
    decodeExprLoweringAgreement.checkedNoneNode checked
  subst node
  rcases agreement with ⟨named, namedDecoded, lowered⟩
  have namedEq : named = NLisp.Named.Expr.none :=
    Option.some.inj (namedDecoded.symm.trans rawDecoded)
  subst named
  exact ⟨NLisp.Named.Expr.none, rawDecoded, lowered⟩

/-- Fuel-polymorphic adapter for typed `Nil` children of checked parents. -/
theorem decodeExprLoweringAgreement.checkedNilNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty} {named : Expr}
    (decoded : decodeExprChecked fuel headers node = Option.some named)
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false
      node (.nil ty) = true) :
    decodeExprLoweringAgreement fuel headers locals node (.nil ty) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      obtain ⟨head, typeNode, nodeEq, _, agreement⟩ :=
        decodeExprLoweringAgreement.checkedNilNode (fuel := fuel) checked
      subst node
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.alignCheckedDecode
          (fuel := fuel) agreement decoded)

/-- Fuel-polymorphic adapter for typed `None` children of checked parents. -/
theorem decodeExprLoweringAgreement.checkedNoneNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty} {named : Expr}
    (decoded : decodeExprChecked fuel headers node = Option.some named)
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false
      node (.none ty) = true) :
    decodeExprLoweringAgreement fuel headers locals node (.none ty) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      obtain ⟨head, typeNode, nodeEq, _, agreement⟩ :=
        decodeExprLoweringAgreement.checkedNoneNode (fuel := fuel) checked
      subst node
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.alignCheckedDecode
          (fuel := fuel) agreement decoded)

/-- Compose a typed lambda from binder metadata and an agreement for its body
under those binder identities. The typed parameter reader and operational
decoder are linked by `parameterIds_of_readParameters`. -/
theorem decodeExprLoweringAgreement.lambda
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head : Node} {params : List Node} {resultNode bodyNode : Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    {types : List NLisp.Surface.Ty} {result : NLisp.Surface.Ty}
    {body : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.lambda)
    (parametersParsed : ExpansionLowering.readParameters fuel variables params = Option.some parameters)
    (typesMatch : parameters.map Prod.snd = types)
    (bodyAgreement : decodeExprLoweringAgreement fuel headers
      (parameters.map Prod.fst ++ locals) bodyNode body) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [.list params, resultNode, bodyNode]))
      (.lam types result body) := by
  rcases bodyAgreement with ⟨namedBody, bodyDecoded, bodyLowered⟩
  let ids := parameters.map Prod.fst
  have idsParsed : parameterIds params = Option.some ids :=
    parameterIds_of_readParameters parametersParsed
  have parentDecoded : decodeExpr (fuel + 1) headers
      (.list (head :: [.list params, resultNode, bodyNode])) =
        Option.some (Expr.lam ids namedBody) := by
    rw [decodeExpr_list_lambda classified]
    simp [ids, idsParsed, bodyDecoded]
  have idsArity : ids.length = types.length := by
    dsimp [ids]
    calc
      (parameters.map Prod.fst).length = parameters.length := List.length_map parameters Prod.fst
      _ = (parameters.map Prod.snd).length := (List.length_map parameters Prod.snd).symm
      _ = types.length := congrArg List.length typesMatch
  refine ⟨Expr.lam ids namedBody, parentDecoded, ?_⟩
  calc
    lower locals (Expr.lam ids namedBody) =
        PolyIR.Term.lam ids.length (lower (ids ++ locals) namedBody) := by
      rw [lower_eq]
    _ = PolyIR.Term.lam types.length (PolyIR.erase body) := by
      rw [idsArity, bodyLowered]
    _ = PolyIR.erase (.lam types result body) := by simp [PolyIR.erase]

/-- Couple typed lambda checking to reader-aligned binder identities and the
body agreement. The result exposes the result-type read and body check. -/
theorem decodeExprLoweringAgreement.checkedLambda
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head : Node} {params : List Node} {resultNode bodyNode : Node}
    {parameters : List (Nat × NLisp.Surface.Ty)}
    {types : List NLisp.Surface.Ty} {result : NLisp.Surface.Ty}
    {body : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.lambda)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [.list params, resultNode, bodyNode]))
      (.lam types result body) = true)
    (parametersParsed : ExpansionLowering.readParameters fuel variables params =
      Option.some parameters)
    (bodyAgreement : ExpansionLowering.checkExpr fuel headers variables
      (parameters.map Prod.fst ++ locals) false bodyNode body = true →
      decodeExprLoweringAgreement fuel headers
        (parameters.map Prod.fst ++ locals) bodyNode body) :
    ExpansionLowering.readType fuel variables resultNode = Option.some result ∧
      ExpansionLowering.checkExpr fuel headers variables
        (parameters.map Prod.fst ++ locals) false bodyNode body = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [.list params, resultNode, bodyNode])) (.lam types result body) := by
  obtain ⟨parsed, parsedRead, resultRead, parsedTypes, bodyChecked⟩ :=
    ExpansionLowering.checkExpr_list_lambda_inv classified checked
  have parsedEq : parsed = parameters :=
    Option.some.inj (parsedRead.symm.trans parametersParsed)
  subst parsed
  exact ⟨resultRead, bodyChecked,
    decodeExprLoweringAgreement.lambda classified parametersParsed parsedTypes
      (bodyAgreement bodyChecked)⟩

/-- The named primitive table lowers to the erasure of the surface primitive
selected by the typed checker. All binder identities are local to the
primitive lambda, so its result is independent of the surrounding locals. -/
theorem readPrimitive_lowering_eq_of_checkPrimitive
    {selected : Nat} {parameters : List NLisp.Surface.Ty}
    {result : NLisp.Surface.Ty} {body : NLisp.Surface.Expr}
    {locals : List Nat} {named : Expr}
    (checked : ExpansionLowering.checkPrimitive selected
      (.lam parameters result body) = true)
    (namedDecoded : readPrimitive selected = some named) :
    lower locals named = PolyIR.erase (.lam parameters result body) := by
  rcases ExpansionLowering.checkPrimitive_selected_ids checked with
    h3 | h6 | h9 | h15 | h12 | h18 | h21 | h24 | h33 | h36 | h39 | h42 | h45 | h48
  all_goals subst selected
  all_goals
    have surfaceEq := ExpansionLowering.checkPrimitive_eq_primitive checked
    cases named with
    | lam ids namedBody =>
        simp only [readPrimitive] at namedDecoded
        simp only [ExpansionLowering.primitive] at surfaceEq
        injection namedDecoded with lamEq
        injection lamEq with idsEq bodyEq
        subst ids
        subst namedBody
        injection surfaceEq with surfLamEq
        injection surfLamEq with paramsEq resultEq surfaceBodyEq
        subst parameters
        subst result
        subst body
        simp only [lower_eq, PolyIR.erase]
        simp [position]
    | _ => simp [readPrimitive] at namedDecoded

/-- An exact checked decode of a primitive lambda supplies both the ordered
decoder result and the surface lowering equality, eliminating the need for a
caller-provided primitive agreement callback. -/
theorem decodeExprLoweringAgreement.checkedPrimitiveLambda_of_checkedDecode
    {fuel : Nat} {headers : List Header}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat}
    {parameters : List NLisp.Surface.Ty} {result : NLisp.Surface.Ty}
    {body : NLisp.Surface.Expr} {namedParameters : List Nat} {namedBody : Expr}
    (checked : ExpansionLowering.checkPrimitive selected (.lam parameters result body) = true)
    (decoded : decodeExprChecked (fuel + 1) headers (.atom atom selected) =
      Option.some (Expr.lam namedParameters namedBody)) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.atom atom selected) (.lam parameters result body) := by
  have rawDecoded := (decodeExprChecked_spec decoded).1
  have primitiveDecoded := decodeExpr_atom_lambda_readPrimitive rawDecoded
  exact ⟨.lam namedParameters namedBody, rawDecoded,
    readPrimitive_lowering_eq_of_checkPrimitive checked primitiveDecoded⟩

/-- Checker-driven lambda composition from an arbitrary node. List lambdas
use the checker-produced binder identities for the body recursion; primitive
lambda atoms are delegated to the atom agreement builder. -/
theorem decodeExprLoweringAgreement.checkedLambdaNode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {types : List NLisp.Surface.Ty}
    {result : NLisp.Surface.Ty} {body : NLisp.Surface.Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.lam types result body) = true)
    (primitiveAgreement : ∀ {atom : CMacroCopy.Atom} {selected : Nat},
      ExpansionLowering.checkPrimitive selected (.lam types result body) = true →
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.atom atom selected) (.lam types result body))
    (bodyAgreement : ∀ {head : Node} {params : List Node} {resultNode bodyNode : Node}
        {parameters : List (Nat × NLisp.Surface.Ty)},
      ExpansionLowering.readParameters fuel variables params = Option.some parameters →
      ExpansionLowering.checkExpr fuel headers variables
        (parameters.map Prod.fst ++ locals) false bodyNode body = true →
      decodeExprLoweringAgreement fuel headers
        (parameters.map Prod.fst ++ locals) bodyNode body) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node
      (.lam types result body) := by
  rcases ExpansionLowering.checkExpr_lambda_shape checked with primitive | listForm
  · obtain ⟨atom, selected, nodeEq, primitiveChecked⟩ := primitive
    subst node
    exact primitiveAgreement primitiveChecked
  · obtain ⟨head, params, resultNode, bodyNode, parameters, nodeEq,
      classified, parametersParsed, resultRead, typesMatch, bodyChecked⟩ := listForm
    have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
        (.list (head :: [.list params, resultNode, bodyNode]))
        (.lam types result body) = true := by
      simpa [nodeEq] using checked
    obtain ⟨_, ⟨_, agreement⟩⟩ :=
      decodeExprLoweringAgreement.checkedLambda
        (fuel := fuel) (headers := headers) (variables := variables)
        (locals := locals) (head := head) (params := params)
        (resultNode := resultNode) (bodyNode := bodyNode)
        (parameters := parameters) (types := types) (result := result) (body := body)
        classified checkedShape parametersParsed
        (fun checkedBody => bodyAgreement (head := head) (params := params)
          (resultNode := resultNode) (bodyNode := bodyNode) (parameters := parameters)
          parametersParsed checkedBody)
    rw [nodeEq]
    exact agreement

/-- Lambda composition from an exact parent decode. In the list-lambda case,
decoder inversion exposes the body result, the aligned-layout invariant
upgrades it to a checked body decode, and parameter parsing equates the
decoder's binder identities with the checker's extended local environment. -/
theorem decodeExprLoweringAgreement.checkedLambdaNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {types : List NLisp.Surface.Ty}
    {result : NLisp.Surface.Ty} {body : NLisp.Surface.Expr}
    {namedParameters : List Nat} {namedBody : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.lam types result body) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node =
      Option.some (Expr.lam namedParameters namedBody))
    (bodyBuilder : ∀ {head : Node} {params : List Node}
        {resultNode bodyNode : Node} {parameters : List (Nat × NLisp.Surface.Ty)}
        {named : Expr},
      ExpansionLowering.readParameters fuel variables params = Option.some parameters →
      ExpansionLowering.checkExpr fuel headers variables
        (parameters.map Prod.fst ++ locals) false bodyNode body = true →
      decodeExprChecked fuel headers bodyNode = Option.some named →
      decodeExprLoweringAgreement fuel headers
        (parameters.map Prod.fst ++ locals) bodyNode body) :
    decodeExprLoweringAgreement (fuel + 1) headers locals node
      (.lam types result body) := by
  rcases ExpansionLowering.checkExpr_lambda_shape checked with primitive | listForm
  · obtain ⟨atom, selected, nodeEq, primitiveChecked⟩ := primitive
    subst node
    exact decodeExprLoweringAgreement.checkedPrimitiveLambda_of_checkedDecode
      primitiveChecked (by simpa using decoded)
  · obtain ⟨head, params, resultNode, bodyNode, parameters, nodeEq,
      classified, parametersParsed, resultRead, typesMatch, bodyChecked⟩ := listForm
    have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
        (.list (head :: [.list params, resultNode, bodyNode]))
        (.lam types result body) = true := by
      simpa [nodeEq] using checked
    have parentDecoded := (decodeExprChecked_spec decoded).1
    have decodedShape : decodeExpr (fuel + 1) headers
        (.list (head :: [.list params, resultNode, bodyNode])) =
          Option.some (Expr.lam namedParameters namedBody) := by
      simpa [nodeEq] using parentDecoded
    obtain ⟨decodedParameters, bodyDecoded⟩ :=
      decodeExpr_list_lambda_inv classified decodedShape
    have parsedIds := parameterIds_of_readParameters parametersParsed
    have namedParametersEq : namedParameters = parameters.map Prod.fst :=
      Option.some.inj (decodedParameters.symm.trans parsedIds)
    subst namedParameters
    have parentAligned := (decodeExprChecked_spec decoded).2
    have bodyAligned : letLayoutsAligned namedBody = true :=
      letLayoutsAligned_lam_body (parameters.map Prod.fst) namedBody parentAligned
    have checkedBodyDecoded : decodeExprChecked fuel headers bodyNode = Option.some namedBody := by
      simp [decodeExprChecked, bodyDecoded, bodyAligned]
    have composed := decodeExprLoweringAgreement.checkedLambda classified checkedShape
      parametersParsed (fun checkedBody =>
        bodyBuilder (head := head) (params := params) (resultNode := resultNode)
          (bodyNode := bodyNode) (parameters := parameters) (named := namedBody)
          parametersParsed checkedBody checkedBodyDecoded)
    rcases composed with ⟨_, _, agreement⟩
    simpa [nodeEq] using agreement

/-- Compose a parallel let from reader-aligned binder/initializer metadata
and agreements for both initializer expressions and the body under the new
binder identities. -/
theorem decodeExprLoweringAgreement.letMany
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head bodyNode : Node} {bindings : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)} {inputs : List Node}
    {types : List NLisp.Surface.Ty} {values : List NLisp.Surface.Expr}
    {body : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.letMany)
    (bindingsParsed : ExpansionLowering.readBindings fuel variables bindings =
      Option.some (parameters, inputs))
    (initializersAgreement : decodeExprsLoweringAgreement fuel headers locals inputs values)
    (bodyAgreement : decodeExprLoweringAgreement fuel headers
      (parameters.map Prod.fst ++ locals) bodyNode body) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body) := by
  rcases initializersAgreement with ⟨namedInitializers, initializersDecoded, initializersLowered⟩
  rcases bodyAgreement with ⟨namedBody, bodyDecoded, bodyLowered⟩
  let ids := parameters.map Prod.fst
  have parsedParts : letParts bindings = Option.some (ids, inputs) :=
    letParts_of_readBindings bindingsParsed
  have parentDecoded : decodeExpr (fuel + 1) headers
      (.list (head :: [.list bindings, bodyNode])) =
        Option.some (Expr.letMany ids namedInitializers namedBody) := by
    rw [decodeExpr_list_letMany classified]
    simp [decodeLetMany, parsedParts, initializersDecoded, bodyDecoded]
  refine ⟨Expr.letMany ids namedInitializers namedBody, parentDecoded, ?_⟩
  calc
    lower locals (Expr.letMany ids namedInitializers namedBody) =
        PolyIR.Term.letMany (lowerMany locals namedInitializers)
          (lower (ids ++ locals) namedBody) := by
      rw [lower_eq]
    _ = PolyIR.Term.letMany (PolyIR.eraseList values) (PolyIR.erase body) := by
      rw [initializersLowered, bodyLowered]
    _ = PolyIR.erase (.letMany types values body) := by simp [PolyIR.erase]

/-- Couple parallel-let agreement construction to the checked reader result,
initializer checks, and body check under the parsed binder identities. -/
theorem decodeExprLoweringAgreement.checkedLetMany
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head bodyNode : Node} {bindings : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)} {inputs : List Node}
    {types : List NLisp.Surface.Ty} {values : List NLisp.Surface.Expr}
    {body : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.letMany)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body) = true)
    (bindingsParsed : ExpansionLowering.readBindings fuel variables bindings =
      Option.some (parameters, inputs))
    (initializersAgreement : ExpansionLowering.checkExprs fuel headers variables locals
      inputs values = true → decodeExprsLoweringAgreement fuel headers locals inputs values)
    (bodyAgreement : ExpansionLowering.checkExpr fuel headers variables
      (parameters.map Prod.fst ++ locals) false bodyNode body = true →
      decodeExprLoweringAgreement fuel headers
        (parameters.map Prod.fst ++ locals) bodyNode body) :
    ExpansionLowering.readBindings fuel variables bindings = Option.some (parameters, inputs) ∧
      parameters.map Prod.snd = types ∧
      ExpansionLowering.checkExprs fuel headers variables locals inputs values = true ∧
      ExpansionLowering.checkExpr fuel headers variables
        (parameters.map Prod.fst ++ locals) false bodyNode body = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: [.list bindings, bodyNode])) (.letMany types values body) := by
  obtain ⟨parsed, parsedInputs, parsedRead, parsedTypes, inputsChecked, bodyChecked⟩ :=
    ExpansionLowering.checkExpr_list_letMany_inv classified checked
  have parsedEq : (parsed, parsedInputs) = (parameters, inputs) :=
    Option.some.inj (parsedRead.symm.trans bindingsParsed)
  cases parsedEq
  have initializerAgreement := initializersAgreement inputsChecked
  have checkedBodyAgreement := bodyAgreement bodyChecked
  exact ⟨bindingsParsed, parsedTypes, inputsChecked, bodyChecked,
    decodeExprLoweringAgreement.letMany classified bindingsParsed
      initializerAgreement checkedBodyAgreement⟩

/-- Compose a list match from its target, empty-case, and nonempty-case
agreements, using the same case parser and binder identities as the decoder. -/
theorem decodeExprLoweringAgreement.matchList
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head targetNode : Node} {cases : List Node}
    {emptyNode headNode tailNode fullNode : Node} {headId tailId : Nat}
    {target empty full : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.matchExpr)
    (parsedCases : ExpansionLowering.casesParts "Nil" "Cons" cases =
      Option.some (emptyNode, [headNode, tailNode], fullNode))
    (headParsed : ExpansionLowering.binder headNode = Option.some headId)
    (tailParsed : ExpansionLowering.binder tailNode = Option.some tailId)
    (targetAgreement : decodeExprLoweringAgreement fuel headers locals targetNode target)
    (emptyAgreement : decodeExprLoweringAgreement fuel headers locals emptyNode empty)
    (fullAgreement : decodeExprLoweringAgreement fuel headers (headId :: tailId :: locals)
      fullNode full) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: targetNode :: cases)) (.matchList target empty full) := by
  rcases targetAgreement with ⟨namedTarget, targetDecoded, targetLowered⟩
  rcases emptyAgreement with ⟨namedEmpty, emptyDecoded, emptyLowered⟩
  rcases fullAgreement with ⟨namedFull, fullDecoded, fullLowered⟩
  have parentDecoded : decodeExpr (fuel + 1) headers
      (.list (head :: targetNode :: cases)) = Option.some
        (Expr.matchList namedTarget namedEmpty headId tailId namedFull) := by
    rw [decodeExpr_list_matchList classified parsedCases]
    simp [targetDecoded, emptyDecoded, headParsed, tailParsed, fullDecoded,
      decodeMatchListStep]
  refine ⟨Expr.matchList namedTarget namedEmpty headId tailId namedFull,
    parentDecoded, ?_⟩
  calc
    lower locals (Expr.matchList namedTarget namedEmpty headId tailId namedFull) =
        PolyIR.Term.matchList (lower locals namedTarget) (lower locals namedEmpty)
          (lower (headId :: tailId :: locals) namedFull) := by
      rw [lower_eq]
    _ = PolyIR.Term.matchList (PolyIR.erase target) (PolyIR.erase empty)
          (PolyIR.erase full) := by
      rw [targetLowered, emptyLowered, fullLowered]
    _ = PolyIR.erase (.matchList target empty full) := by simp [PolyIR.erase]

theorem decodeExprLoweringAgreement.matchOption
    {fuel : Nat} {headers : List Header} {locals : List Nat}
    {head targetNode : Node} {cases : List Node}
    {emptyNode valueNode fullNode : Node} {valueId : Nat}
    {target empty full : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.matchExpr)
    (parsedCases : ExpansionLowering.casesParts "None" "Some" cases =
      Option.some (emptyNode, [valueNode], fullNode))
    (valueParsed : ExpansionLowering.binder valueNode = Option.some valueId)
    (targetAgreement : decodeExprLoweringAgreement fuel headers locals targetNode target)
    (emptyAgreement : decodeExprLoweringAgreement fuel headers locals emptyNode empty)
    (fullAgreement : decodeExprLoweringAgreement fuel headers (valueId :: locals)
      fullNode full) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: targetNode :: cases)) (.matchOption target empty full) := by
  have listCases : ExpansionLowering.casesParts "Nil" "Cons" cases = Option.none := by
    cases parsed : ExpansionLowering.casesParts "Nil" "Cons" cases with
    | none => rfl
    | some listCase =>
        exact False.elim
          (ExpansionLowering.casesParts_list_option_disjoint parsedCases parsed)
  rcases targetAgreement with ⟨namedTarget, targetDecoded, targetLowered⟩
  rcases emptyAgreement with ⟨namedEmpty, emptyDecoded, emptyLowered⟩
  rcases fullAgreement with ⟨namedFull, fullDecoded, fullLowered⟩
  have parentDecoded : decodeExpr (fuel + 1) headers
      (.list (head :: targetNode :: cases)) = Option.some
        (Expr.matchOption namedTarget namedEmpty valueId namedFull) := by
    rw [decodeExpr_list_matchOption classified listCases parsedCases]
    simp [targetDecoded, emptyDecoded, valueParsed, fullDecoded]
  refine ⟨Expr.matchOption namedTarget namedEmpty valueId namedFull, parentDecoded, ?_⟩
  calc
    lower locals (Expr.matchOption namedTarget namedEmpty valueId namedFull) =
        PolyIR.Term.matchOption (lower locals namedTarget) (lower locals namedEmpty)
          (lower (valueId :: locals) namedFull) := by
      rw [lower_eq]
    _ = PolyIR.Term.matchOption (PolyIR.erase target) (PolyIR.erase empty)
          (PolyIR.erase full) := by
      rw [targetLowered, emptyLowered, fullLowered]
    _ = PolyIR.erase (.matchOption target empty full) := by simp [PolyIR.erase]

/-- Couple list-match checking to decoder agreement while taking branch
agreements as families indexed by the checker-discovered binders and nodes. -/
theorem decodeExprLoweringAgreement.checkedMatchList
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head targetNode : Node} {cases : List Node}
    {target empty full : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.matchExpr)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: targetNode :: cases)) (.matchList target empty full) = true)
    (targetAgreement : ExpansionLowering.checkExpr fuel headers variables locals false
      targetNode target = true →
      decodeExprLoweringAgreement fuel headers locals targetNode target)
    (emptyAgreement : ∀ emptyNode,
      ExpansionLowering.checkExpr fuel headers variables locals false emptyNode empty = true →
      decodeExprLoweringAgreement fuel headers locals emptyNode empty)
    (fullAgreement : ∀ headId tailId fullNode,
      ExpansionLowering.checkExpr fuel headers variables (headId :: tailId :: locals)
        false fullNode full = true →
      decodeExprLoweringAgreement fuel headers (headId :: tailId :: locals) fullNode full) :
    ∃ emptyNode headNode tailNode fullNode headId tailId,
      ExpansionLowering.casesParts "Nil" "Cons" cases =
        Option.some (emptyNode, [headNode, tailNode], fullNode) ∧
      ExpansionLowering.binder headNode = Option.some headId ∧
      ExpansionLowering.binder tailNode = Option.some tailId ∧
      ExpansionLowering.checkExpr fuel headers variables locals false targetNode target = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false emptyNode empty = true ∧
      ExpansionLowering.checkExpr fuel headers variables (headId :: tailId :: locals)
        false fullNode full = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: targetNode :: cases)) (.matchList target empty full) := by
  obtain ⟨emptyNode, headNode, tailNode, fullNode, headId, tailId,
      parsedCases, headParsed, tailParsed, targetChecked, emptyChecked, fullChecked⟩ :=
    ExpansionLowering.checkExpr_list_matchList_inv classified checked
  refine ⟨emptyNode, headNode, tailNode, fullNode, headId, tailId,
    parsedCases, headParsed, tailParsed, targetChecked, emptyChecked, fullChecked, ?_⟩
  exact decodeExprLoweringAgreement.matchList classified parsedCases headParsed tailParsed
    (targetAgreement targetChecked) (emptyAgreement emptyNode emptyChecked)
    (fullAgreement headId tailId fullNode fullChecked)

/-- Option-match counterpart: select the full-branch agreement using the
value binder identity returned by the typed checker. -/
theorem decodeExprLoweringAgreement.checkedMatchOption
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head targetNode : Node} {cases : List Node}
    {target empty full : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = ExprListHead.matchExpr)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: targetNode :: cases)) (.matchOption target empty full) = true)
    (targetAgreement : ExpansionLowering.checkExpr fuel headers variables locals false
      targetNode target = true →
      decodeExprLoweringAgreement fuel headers locals targetNode target)
    (emptyAgreement : ∀ emptyNode,
      ExpansionLowering.checkExpr fuel headers variables locals false emptyNode empty = true →
      decodeExprLoweringAgreement fuel headers locals emptyNode empty)
    (fullAgreement : ∀ valueId fullNode,
      ExpansionLowering.checkExpr fuel headers variables (valueId :: locals)
        false fullNode full = true →
      decodeExprLoweringAgreement fuel headers (valueId :: locals) fullNode full) :
    ∃ emptyNode valueNode fullNode valueId,
      ExpansionLowering.casesParts "None" "Some" cases =
        Option.some (emptyNode, [valueNode], fullNode) ∧
      ExpansionLowering.binder valueNode = Option.some valueId ∧
      ExpansionLowering.checkExpr fuel headers variables locals false targetNode target = true ∧
      ExpansionLowering.checkExpr fuel headers variables locals false emptyNode empty = true ∧
      ExpansionLowering.checkExpr fuel headers variables (valueId :: locals)
        false fullNode full = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals
        (.list (head :: targetNode :: cases)) (.matchOption target empty full) := by
  obtain ⟨emptyNode, valueNode, fullNode, valueId,
      parsedCases, valueParsed, targetChecked, emptyChecked, fullChecked⟩ :=
    ExpansionLowering.checkExpr_list_matchOption_inv classified checked
  refine ⟨emptyNode, valueNode, fullNode, valueId,
    parsedCases, valueParsed, targetChecked, emptyChecked, fullChecked, ?_⟩
  exact decodeExprLoweringAgreement.matchOption classified parsedCases valueParsed
    (targetAgreement targetChecked) (emptyAgreement emptyNode emptyChecked)
    (fullAgreement valueId fullNode fullChecked)

/-- A lowering equal to an application exposes the corresponding named
application and both child lowerings. Only the outer constructor is unfolded. -/
theorem lower_app_shape {locals : List Nat} {named : Expr}
    {function : NLisp.Surface.Expr} {arguments : List NLisp.Surface.Expr}
    (h : lower locals named = PolyIR.erase (.app function arguments)) :
    ∃ namedFunction namedArguments,
      named = .app namedFunction namedArguments ∧
      lower locals namedFunction = PolyIR.erase function ∧
      lowerMany locals namedArguments = PolyIR.eraseList arguments := by
  cases named with
  | app namedFunction namedArguments =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h
      exact ⟨namedFunction, namedArguments, rfl,
        (PolyIR.Term.app.inj h).1, (PolyIR.Term.app.inj h).2⟩
  | _ =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h

/-- A lowering equal to an option constructor exposes its named child and
the child's lowering. Only the outer constructor is unfolded. -/
theorem lower_some_shape {locals : List Nat} {named : Expr}
    {ty : NLisp.Surface.Ty} {value : NLisp.Surface.Expr}
    (h : lower locals named = PolyIR.erase (.some ty value)) :
    ∃ namedValue,
      named = .some namedValue ∧ lower locals namedValue = PolyIR.erase value := by
  cases named with
  | some namedValue =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h
      exact ⟨namedValue, rfl, (PolyIR.Term.some.inj h)⟩
  | _ =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h

/-- A lowering equal to a list constructor exposes both named children and
their corresponding lowerings. -/
theorem lower_cons_shape {locals : List Nat} {named : Expr}
    {ty : NLisp.Surface.Ty} {head tail : NLisp.Surface.Expr}
    (h : lower locals named = PolyIR.erase (.cons ty head tail)) :
    ∃ namedHead namedTail,
      named = .cons namedHead namedTail ∧
      lower locals namedHead = PolyIR.erase head ∧
      lower locals namedTail = PolyIR.erase tail := by
  cases named with
  | cons namedHead namedTail =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h
      injection h with headEquality tailEquality
      exact ⟨namedHead, namedTail, rfl, headEquality, tailEquality⟩
  | _ =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h

/-- A lowering equal to a conditional exposes its three named children and
the corresponding child lowerings. -/
theorem lower_ite_shape {locals : List Nat} {named : Expr}
    {condition yes no : NLisp.Surface.Expr}
    (h : lower locals named = PolyIR.erase (.ite condition yes no)) :
    ∃ namedCondition namedYes namedNo,
      named = .ite namedCondition namedYes namedNo ∧
      lower locals namedCondition = PolyIR.erase condition ∧
      lower locals namedYes = PolyIR.erase yes ∧
      lower locals namedNo = PolyIR.erase no := by
  cases named with
  | ite namedCondition namedYes namedNo =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h
      injection h with conditionEquality yesEquality noEquality
      exact ⟨namedCondition, namedYes, namedNo, rfl,
        conditionEquality, yesEquality, noEquality⟩
  | _ =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h

/-- A lowering equal to `begin` exposes its first named expression and
remaining named list with their corresponding lowerings. -/
theorem lower_begin_shape {locals : List Nat} {named : Expr}
    {first : NLisp.Surface.Expr} {rest : List NLisp.Surface.Expr}
    (h : lower locals named = PolyIR.erase (.begin first rest)) :
    ∃ namedFirst namedRest,
      named = .begin namedFirst namedRest ∧
      lower locals namedFirst = PolyIR.erase first ∧
      lowerMany locals namedRest = PolyIR.eraseList rest := by
  cases named with
  | begin namedFirst namedRest =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h
      injection h with firstEquality restEquality
      exact ⟨namedFirst, namedRest, rfl, firstEquality, restEquality⟩
  | _ =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h

/-- Equality with the erased nil constructor forces the named nil shape. -/
theorem lower_nil_shape {locals : List Nat} {named : Expr}
    {ty : NLisp.Surface.Ty}
    (h : lower locals named = PolyIR.erase (.nil ty)) : named = .nil := by
  cases named <;> try rfl
  all_goals
    rw [lower_eq] at h
    simp only [PolyIR.erase] at h

/-- Equality with a typed erased lambda exposes the named binder sequence,
the body lowering under those binders, and the matching lambda arity. -/
theorem lower_lam_shape {locals : List Nat} {named : Expr}
    {types : List NLisp.Surface.Ty} {result : NLisp.Surface.Ty}
    {body : NLisp.Surface.Expr}
    (h : lower locals named = PolyIR.erase (.lam types result body)) :
    ∃ ids namedBody,
      named = .lam ids namedBody ∧ ids.length = types.length ∧
        lower (ids ++ locals) namedBody = PolyIR.erase body := by
  cases named with
  | lam ids namedBody =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h
      injection h with arityEquality bodyEquality
      exact ⟨ids, namedBody, rfl, arityEquality, bodyEquality⟩
  | _ =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h

/-- Equality with the erased parallel-let shape exposes both initializer and
body lowerings, with the body under the let binders. -/
theorem lower_letMany_shape {locals : List Nat} {named : Expr}
    {types : List NLisp.Surface.Ty} {values : List NLisp.Surface.Expr}
    {body : NLisp.Surface.Expr}
    (h : lower locals named = PolyIR.erase (.letMany types values body)) :
    ∃ ids initializers namedBody,
      named = .letMany ids initializers namedBody ∧
      lowerMany locals initializers = PolyIR.eraseList values ∧
      lower (ids ++ locals) namedBody = PolyIR.erase body := by
  cases named with
  | letMany ids initializers namedBody =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h
      injection h with initializersEquality bodyEquality
      exact ⟨ids, initializers, namedBody, rfl, initializersEquality, bodyEquality⟩
  | _ =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h

/-- Equality with an erased list match exposes its three child lowerings and
the extended identity context of the nonempty case. -/
theorem lower_matchList_shape {locals : List Nat} {named : Expr}
    {target empty full : NLisp.Surface.Expr}
    (h : lower locals named = PolyIR.erase (.matchList target empty full)) :
    ∃ namedTarget namedEmpty head tail namedFull,
      named = .matchList namedTarget namedEmpty head tail namedFull ∧
      lower locals namedTarget = PolyIR.erase target ∧
      lower locals namedEmpty = PolyIR.erase empty ∧
      lower (head :: tail :: locals) namedFull = PolyIR.erase full := by
  cases named with
  | matchList namedTarget namedEmpty head tail namedFull =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h
      injection h with targetEquality emptyEquality fullEquality
      exact ⟨namedTarget, namedEmpty, head, tail, namedFull, rfl,
        targetEquality, emptyEquality, fullEquality⟩
  | _ =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h

/-- Equality with an erased option match exposes its child lowerings and the
extended identity context of the present case. -/
theorem lower_matchOption_shape {locals : List Nat} {named : Expr}
    {target empty full : NLisp.Surface.Expr}
    (h : lower locals named = PolyIR.erase (.matchOption target empty full)) :
    ∃ namedTarget namedEmpty binder namedFull,
      named = .matchOption namedTarget namedEmpty binder namedFull ∧
      lower locals namedTarget = PolyIR.erase target ∧
      lower locals namedEmpty = PolyIR.erase empty ∧
      lower (binder :: locals) namedFull = PolyIR.erase full := by
  cases named with
  | matchOption namedTarget namedEmpty binder namedFull =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h
      injection h with targetEquality emptyEquality fullEquality
      exact ⟨namedTarget, namedEmpty, binder, namedFull, rfl,
        targetEquality, emptyEquality, fullEquality⟩
  | _ =>
      rw [lower_eq] at h
      simp only [PolyIR.erase] at h

/-- Equality with the erased none constructor forces the named none shape. -/
theorem lower_none_shape {locals : List Nat} {named : Expr}
    {ty : NLisp.Surface.Ty}
    (h : lower locals named = PolyIR.erase (.none ty)) : named = .none := by
  cases named <;> try rfl
  all_goals
    rw [lower_eq] at h
    simp only [PolyIR.erase] at h

/-- A checked and lowering-aligned application splits into aligned function
and argument children, retaining the checker's distinct inference policy for
the function position. -/
theorem decodeExpr_application_lowering_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head : Node} {tail : List Node}
    {namedFunction : Expr} {namedArguments : List Expr}
    {function : NLisp.Surface.Expr} {arguments : List NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .application)
    (decoded : decodeExpr (fuel + 1) headers (.list (head :: tail)) =
      some (.app namedFunction namedArguments))
    (lowered : lower locals (.app namedFunction namedArguments) =
      PolyIR.erase (.app function arguments))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: tail)) (.app function arguments) = true) :
    (decodeExprLoweringAgreement fuel headers locals head function ∧
      ExpansionLowering.checkExpr fuel headers variables locals true head function = true) ∧
    (decodeExprsLoweringAgreement fuel headers locals tail arguments ∧
      ExpansionLowering.checkExprs fuel headers variables locals tail arguments = true) := by
  have decodedChildren := decodeExpr_list_application_inv classified decoded
  have checkedChildren := ExpansionLowering.checkExpr_list_application_inv classified checked
  have loweredApplication :
      PolyIR.Term.app (lower locals namedFunction) (lowerMany locals namedArguments) =
        PolyIR.Term.app (PolyIR.erase function) (PolyIR.eraseList arguments) := by
    calc
      PolyIR.Term.app (lower locals namedFunction) (lowerMany locals namedArguments) =
          lower locals (.app namedFunction namedArguments) := by
        exact (lower_eq locals (.app namedFunction namedArguments)).symm
      _ = PolyIR.erase (.app function arguments) := lowered
      _ = PolyIR.Term.app (PolyIR.erase function) (PolyIR.eraseList arguments) := by
        simp only [PolyIR.erase]
  have loweringChildren :
      lower locals namedFunction = PolyIR.erase function ∧
        lowerMany locals namedArguments = PolyIR.eraseList arguments := by
    injection loweredApplication with functionEquality argumentsEquality
    exact ⟨functionEquality, argumentsEquality⟩
  exact
    ⟨⟨⟨namedFunction, decodedChildren.1, loweringChildren.1⟩, checkedChildren.1⟩,
      ⟨⟨namedArguments, decodedChildren.2, loweringChildren.2⟩, checkedChildren.2⟩⟩

/-- The application result shape can be recovered from lowering agreement
itself. This removes the need for callers to separately expose the existential
named decoder result before splitting an accepted source application. -/
theorem decodeExprLoweringAgreement_application_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head : Node} {tail : List Node}
    {function : NLisp.Surface.Expr} {arguments : List NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .application)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: tail)) (.app function arguments))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: tail)) (.app function arguments) = true) :
    (decodeExprLoweringAgreement fuel headers locals head function ∧
      ExpansionLowering.checkExpr fuel headers variables locals true head function = true) ∧
    (decodeExprsLoweringAgreement fuel headers locals tail arguments ∧
      ExpansionLowering.checkExprs fuel headers variables locals tail arguments = true) := by
  rcases agreement with ⟨named, decoded, lowered⟩
  obtain ⟨namedFunction, namedArguments, namedShape, _, _⟩ :=
    lower_app_shape lowered
  subst named
  exact decodeExpr_application_lowering_inv classified decoded lowered checked

/-- A general checked lowering agreement for `.some` splits to its value
child agreement and child check, retaining the source type annotation match. -/
theorem decodeExprLoweringAgreement_some_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head typeNode valueNode : Node}
    {ty : NLisp.Surface.Ty} {value : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .some)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [typeNode, valueNode])) (.some ty value))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode, valueNode])) (.some ty value) = true) :
    readType fuel variables typeNode = some ty ∧
      (decodeExprLoweringAgreement fuel headers locals valueNode value ∧
        ExpansionLowering.checkExpr fuel headers variables locals false valueNode value = true) := by
  rcases agreement with ⟨named, decoded, lowered⟩
  obtain ⟨namedValue, namedShape, valueLowered⟩ := lower_some_shape lowered
  subst named
  have valueDecoded := decodeExpr_list_some_inv classified decoded
  obtain ⟨typeRead, valueChecked⟩ := ExpansionLowering.checkExpr_list_some_inv classified checked
  exact ⟨typeRead, ⟨⟨namedValue, valueDecoded, valueLowered⟩, valueChecked⟩⟩

/-- A general checked lowering agreement for `.cons` splits into matching
head and tail child agreements and checks, together with its type annotation. -/
theorem decodeExprLoweringAgreement_cons_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {headNode typeNode headNodeValue tailNodeValue : Node}
    {ty : NLisp.Surface.Ty} {head tail : NLisp.Surface.Expr}
    (classified : classifyExprListHead headNode = .cons)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (headNode :: [typeNode, headNodeValue, tailNodeValue]))
      (.cons ty head tail))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (headNode :: [typeNode, headNodeValue, tailNodeValue]))
      (.cons ty head tail) = true) :
    ExpansionLowering.readType fuel variables typeNode = some ty ∧
      (decodeExprLoweringAgreement fuel headers locals headNodeValue head ∧
        ExpansionLowering.checkExpr fuel headers variables locals false headNodeValue head = true) ∧
      (decodeExprLoweringAgreement fuel headers locals tailNodeValue tail ∧
        ExpansionLowering.checkExpr fuel headers variables locals false tailNodeValue tail = true) := by
  rcases agreement with ⟨named, decoded, lowered⟩
  obtain ⟨namedHead, namedTail, namedShape, headLowered, tailLowered⟩ :=
    lower_cons_shape lowered
  subst named
  obtain ⟨headDecoded, tailDecoded⟩ := decodeExpr_list_cons_inv classified decoded
  obtain ⟨typeRead, headChecked, tailChecked⟩ :=
    ExpansionLowering.checkExpr_list_cons_inv classified checked
  exact ⟨typeRead,
    ⟨⟨namedHead, headDecoded, headLowered⟩, headChecked⟩,
    ⟨⟨namedTail, tailDecoded, tailLowered⟩, tailChecked⟩⟩

/-- A general checked lowering agreement for a conditional splits into
condition and branch child agreements/checks. -/
theorem decodeExprLoweringAgreement_ifThenElse_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head conditionNode yesNode noNode : Node}
    {condition yes no : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .ifThenElse)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [conditionNode, yesNode, noNode])) (.ite condition yes no))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [conditionNode, yesNode, noNode])) (.ite condition yes no) = true) :
    (decodeExprLoweringAgreement fuel headers locals conditionNode condition ∧
      ExpansionLowering.checkExpr fuel headers variables locals false conditionNode condition = true) ∧
    (decodeExprLoweringAgreement fuel headers locals yesNode yes ∧
      ExpansionLowering.checkExpr fuel headers variables locals false yesNode yes = true) ∧
    (decodeExprLoweringAgreement fuel headers locals noNode no ∧
      ExpansionLowering.checkExpr fuel headers variables locals false noNode no = true) := by
  rcases agreement with ⟨named, decoded, lowered⟩
  obtain ⟨namedCondition, namedYes, namedNo, namedShape,
      conditionLowered, yesLowered, noLowered⟩ := lower_ite_shape lowered
  subst named
  obtain ⟨conditionDecoded, yesDecoded, noDecoded⟩ :=
    decodeExpr_list_ifThenElse_inv classified decoded
  obtain ⟨conditionChecked, yesChecked, noChecked⟩ :=
    ExpansionLowering.checkExpr_list_ifThenElse_inv classified checked
  exact ⟨⟨⟨namedCondition, conditionDecoded, conditionLowered⟩, conditionChecked⟩,
    ⟨⟨namedYes, yesDecoded, yesLowered⟩, yesChecked⟩,
    ⟨⟨namedNo, noDecoded, noLowered⟩, noChecked⟩⟩

/-- A general checked lowering agreement for `begin` splits into the first
expression and the remaining expression-list agreement. -/
theorem decodeExprLoweringAgreement_begin_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head firstNode : Node} {restNodes : List Node}
    {first : NLisp.Surface.Expr} {rest : List NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .begin)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: firstNode :: restNodes)) (.begin first rest))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: firstNode :: restNodes)) (.begin first rest) = true) :
    (decodeExprLoweringAgreement fuel headers locals firstNode first ∧
      ExpansionLowering.checkExpr fuel headers variables locals false firstNode first = true) ∧
    (decodeExprsLoweringAgreement fuel headers locals restNodes rest ∧
      ExpansionLowering.checkExprs fuel headers variables locals restNodes rest = true) := by
  rcases agreement with ⟨named, decoded, lowered⟩
  obtain ⟨namedFirst, namedRest, namedShape, firstLowered, restLowered⟩ :=
    lower_begin_shape lowered
  subst named
  obtain ⟨firstDecoded, restDecoded⟩ := decodeExpr_list_begin_inv classified decoded
  obtain ⟨firstChecked, restChecked⟩ :=
    ExpansionLowering.checkExpr_list_begin_inv classified checked
  exact ⟨⟨⟨namedFirst, firstDecoded, firstLowered⟩, firstChecked⟩,
    ⟨⟨namedRest, restDecoded, restLowered⟩, restChecked⟩⟩

/-- A general checked lowering agreement for `Nil` yields its validated
source type annotation. The decoder's output shape is fixed by the head tag. -/
theorem decodeExprLoweringAgreement_nil_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head typeNode : Node} {ty : NLisp.Surface.Ty}
    (classified : classifyExprListHead head = .nil)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [typeNode])) (.nil ty))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode])) (.nil ty) = true) :
    ExpansionLowering.readType fuel variables typeNode = some ty := by
  rcases agreement with ⟨named, _, lowered⟩
  have namedShape := lower_nil_shape lowered
  subst named
  exact ExpansionLowering.checkExpr_list_nil_inv classified checked

/-- A general checked lowering agreement for `None` yields its validated
source type annotation. The decoder's output shape is fixed by the head tag. -/
theorem decodeExprLoweringAgreement_none_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head typeNode : Node} {ty : NLisp.Surface.Ty}
    (classified : classifyExprListHead head = .none)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [typeNode])) (.none ty))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [typeNode])) (.none ty) = true) :
    ExpansionLowering.readType fuel variables typeNode = some ty := by
  rcases agreement with ⟨named, _, lowered⟩
  have namedShape := lower_none_shape lowered
  subst named
  exact ExpansionLowering.checkExpr_list_none_inv classified checked

/-- A checked lowering agreement for a lambda splits into its body under the
same binder identities, and proves that decoder and typed reader agree on
those identities. -/
theorem decodeExprLoweringAgreement_lambda_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head : Node} {params : List Node} {resultNode bodyNode : Node}
    {types : List NLisp.Surface.Ty} {result : NLisp.Surface.Ty}
    {body : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .lambda)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [.list params, resultNode, bodyNode])) (.lam types result body))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [.list params, resultNode, bodyNode])) (.lam types result body) = true) :
    ∃ parameters, ExpansionLowering.readParameters fuel variables params = some parameters ∧
      ExpansionLowering.readType fuel variables resultNode = some result ∧
      parameters.map Prod.snd = types ∧
      (decodeExprLoweringAgreement fuel headers (parameters.map Prod.fst ++ locals)
          bodyNode body ∧
        ExpansionLowering.checkExpr fuel headers variables (parameters.map Prod.fst ++ locals)
          false bodyNode body = true) := by
  rcases agreement with ⟨named, decoded, lowered⟩
  obtain ⟨namedIds, namedBody, namedShape, arityEquality, bodyLowered⟩ :=
    lower_lam_shape lowered
  subst named
  obtain ⟨decodedIds, bodyDecoded⟩ := decodeExpr_list_lambda_inv classified decoded
  obtain ⟨parameters, parametersParsed, resultParsed, typesMatch, bodyChecked⟩ :=
    ExpansionLowering.checkExpr_list_lambda_inv classified checked
  have decodedIds' := parameterIds_of_readParameters parametersParsed
  have idsAgreement : namedIds = parameters.map Prod.fst :=
    Option.some.inj (decodedIds.symm.trans decodedIds')
  subst namedIds
  exact ⟨parameters, parametersParsed, resultParsed, typesMatch,
    ⟨⟨namedBody, bodyDecoded, bodyLowered⟩, bodyChecked⟩⟩

/-- A checked parallel let splits into aligned initializer-list evidence in the
outer context and body evidence under the binder identities. Typed reading and
named parsing are shown to return the same identity and initializer lists. -/
theorem decodeExprLoweringAgreement_letMany_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head bodyNode : Node} {bindings : List Node}
    {types : List NLisp.Surface.Ty} {values : List NLisp.Surface.Expr}
    {body : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .letMany)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body) = true) :
    ∃ parameters inputs,
      ExpansionLowering.readBindings fuel variables bindings = some (parameters, inputs) ∧
      parameters.map Prod.snd = types ∧
      (decodeExprsLoweringAgreement fuel headers locals inputs values ∧
        ExpansionLowering.checkExprs fuel headers variables locals inputs values = true) ∧
      (decodeExprLoweringAgreement fuel headers (parameters.map Prod.fst ++ locals)
          bodyNode body ∧
        ExpansionLowering.checkExpr fuel headers variables
          (parameters.map Prod.fst ++ locals) false bodyNode body = true) := by
  rcases agreement with ⟨named, decoded, lowered⟩
  obtain ⟨ids, initializers, namedBody, namedShape, initializersLowered, bodyLowered⟩ :=
    lower_letMany_shape lowered
  subst named
  obtain ⟨decodedValues, namedParts, initializersDecoded, bodyDecoded⟩ :=
    decodeExpr_list_letMany_inv classified decoded
  obtain ⟨parameters, inputs, parametersParsed, typesMatch, inputsChecked, bodyChecked⟩ :=
    ExpansionLowering.checkExpr_list_letMany_inv classified checked
  have typedParts := letParts_of_readBindings parametersParsed
  have childrenAgreement : (ids, decodedValues) = (parameters.map Prod.fst, inputs) :=
    Option.some.inj (namedParts.symm.trans typedParts)
  cases childrenAgreement
  exact ⟨parameters, decodedValues, parametersParsed, typesMatch,
    ⟨⟨⟨initializers, initializersDecoded, initializersLowered⟩, inputsChecked⟩,
      ⟨⟨namedBody, bodyDecoded, bodyLowered⟩, bodyChecked⟩⟩⟩

/-- A checked list match splits into target, empty-case, and full-case child
agreements. The case parser and typed checker also agree on both binder IDs. -/
theorem decodeExprLoweringAgreement_matchList_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head targetNode : Node} {cases : List Node}
    {target empty full : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .matchExpr)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: targetNode :: cases)) (.matchList target empty full))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: targetNode :: cases)) (.matchList target empty full) = true) :
    ∃ emptyNode headNode tailNode fullNode headId tailId,
      ExpansionLowering.casesParts "Nil" "Cons" cases =
        some (emptyNode, [headNode, tailNode], fullNode) ∧
      ExpansionLowering.binder headNode = some headId ∧
      ExpansionLowering.binder tailNode = some tailId ∧
      (decodeExprLoweringAgreement fuel headers locals targetNode target ∧
        ExpansionLowering.checkExpr fuel headers variables locals false
          targetNode target = true) ∧
      (decodeExprLoweringAgreement fuel headers locals emptyNode empty ∧
        ExpansionLowering.checkExpr fuel headers variables locals false
          emptyNode empty = true) ∧
      (decodeExprLoweringAgreement fuel headers (headId :: tailId :: locals)
          fullNode full ∧
        ExpansionLowering.checkExpr fuel headers variables (headId :: tailId :: locals)
          false fullNode full = true) := by
  rcases agreement with ⟨named, decoded, lowered⟩
  obtain ⟨namedTarget, namedEmpty, namedHeadId, namedTailId, namedFull,
      namedShape, targetLowered, emptyLowered, fullLowered⟩ :=
    lower_matchList_shape lowered
  subst named
  obtain ⟨emptyNode, headNode, tailNode, fullNode, headId, tailId,
      parsedCases, headParsed, tailParsed, targetChecked, emptyChecked, fullChecked⟩ :=
    ExpansionLowering.checkExpr_list_matchList_inv classified checked
  obtain ⟨targetDecoded, emptyDecoded, decoderHeadParsed, decoderTailParsed, fullDecoded⟩ :=
    decodeExpr_list_matchList_inv classified parsedCases decoded
  have headIdsEqual : namedHeadId = headId :=
    Option.some.inj (decoderHeadParsed.symm.trans headParsed)
  have tailIdsEqual : namedTailId = tailId :=
    Option.some.inj (decoderTailParsed.symm.trans tailParsed)
  rw [headIdsEqual, tailIdsEqual] at fullLowered
  exact ⟨emptyNode, headNode, tailNode, fullNode, headId, tailId,
    parsedCases, headParsed, tailParsed,
    ⟨⟨namedTarget, targetDecoded, targetLowered⟩, targetChecked⟩,
    ⟨⟨namedEmpty, emptyDecoded, emptyLowered⟩, emptyChecked⟩,
    ⟨⟨namedFull, fullDecoded, fullLowered⟩, fullChecked⟩⟩

/-- A checked option match splits into target, None-case, and Some-case child
agreements, with the decoder and typed checker agreeing on the value binder. -/
theorem decodeExprLoweringAgreement_matchOption_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head targetNode : Node} {cases : List Node}
    {target empty full : NLisp.Surface.Expr}
    (classified : classifyExprListHead head = .matchExpr)
    (agreement : decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: targetNode :: cases)) (.matchOption target empty full))
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: targetNode :: cases)) (.matchOption target empty full) = true) :
    ∃ emptyNode valueNode fullNode valueId,
      ExpansionLowering.casesParts "None" "Some" cases =
        some (emptyNode, [valueNode], fullNode) ∧
      ExpansionLowering.binder valueNode = some valueId ∧
      (decodeExprLoweringAgreement fuel headers locals targetNode target ∧
        ExpansionLowering.checkExpr fuel headers variables locals false
          targetNode target = true) ∧
      (decodeExprLoweringAgreement fuel headers locals emptyNode empty ∧
        ExpansionLowering.checkExpr fuel headers variables locals false
          emptyNode empty = true) ∧
      (decodeExprLoweringAgreement fuel headers (valueId :: locals) fullNode full ∧
        ExpansionLowering.checkExpr fuel headers variables (valueId :: locals)
          false fullNode full = true) := by
  rcases agreement with ⟨named, decoded, lowered⟩
  obtain ⟨namedTarget, namedEmpty, namedValueId, namedFull,
      namedShape, targetLowered, emptyLowered, fullLowered⟩ :=
    lower_matchOption_shape lowered
  subst named
  obtain ⟨emptyNode, valueNode, fullNode, valueId,
      parsedCases, valueParsed, targetChecked, emptyChecked, fullChecked⟩ :=
    ExpansionLowering.checkExpr_list_matchOption_inv classified checked
  obtain ⟨targetDecoded, emptyDecoded, decoderValueParsed, fullDecoded⟩ :=
    decodeExpr_list_matchOption_inv classified parsedCases decoded
  have valueIdsEqual : namedValueId = valueId :=
    Option.some.inj (decoderValueParsed.symm.trans valueParsed)
  rw [valueIdsEqual] at fullLowered
  exact ⟨emptyNode, valueNode, fullNode, valueId, parsedCases, valueParsed,
    ⟨⟨namedTarget, targetDecoded, targetLowered⟩, targetChecked⟩,
    ⟨⟨namedEmpty, emptyDecoded, emptyLowered⟩, emptyChecked⟩,
    ⟨⟨namedFull, fullDecoded, fullLowered⟩, fullChecked⟩⟩

/- Global value initializers use the same recursive let-layout validation as
function bodies. The unchecked decoder remains available for intermediate
subexpressions, while this list decoder is the top-level acceptance boundary. -/
def decodeExprsChecked : Nat → List Header → List Node → Option (List Expr)
  | 0, _, _ => none
  | fuel + 1, headers, [] => some []
  | fuel + 1, headers, node :: tail => do
      let expression ← decodeExprChecked fuel headers node
      let rest ← decodeExprsChecked fuel headers tail
      pure (expression :: rest)

/-- A successful checked list decode exposes its head and tail decodes. -/
theorem decodeExprsChecked_cons_inv {fuel : Nat} {headers : List Header}
    {node : Node} {nodes : List Node} {named : Expr} {namedTail : List Expr}
    (decoded : decodeExprsChecked (fuel + 1) headers (node :: nodes) =
      some (named :: namedTail)) :
    decodeExprChecked fuel headers node = some named ∧
      decodeExprsChecked fuel headers nodes = some namedTail := by
  simp only [decodeExprsChecked] at decoded
  cases headResult : decodeExprChecked fuel headers node with
  | none => simp [headResult] at decoded
  | some head =>
      cases tailResult : decodeExprsChecked fuel headers nodes with
      | none => simp [headResult, tailResult] at decoded
      | some tail =>
          have valuesEq : head :: tail = named :: namedTail := by
            simpa [headResult, tailResult] using decoded
          obtain ⟨rfl, rfl⟩ := List.cons.inj valuesEq
          exact ⟨rfl, rfl⟩

theorem decodeExprsChecked_length {fuel : Nat} {headers : List Header}
    {nodes : List Node} {expressions : List Expr}
    (decoded : decodeExprsChecked fuel headers nodes = some expressions) :
    expressions.length = nodes.length := by
  induction nodes generalizing fuel expressions with
  | nil =>
      cases fuel with
      | zero => simp [decodeExprsChecked] at decoded
      | succ fuel =>
          simp [decodeExprsChecked] at decoded
          cases decoded
          rfl
  | cons node tail ih =>
      cases fuel with
      | zero => simp [decodeExprsChecked] at decoded
      | succ fuel =>
          cases headResult : decodeExprChecked fuel headers node with
          | none => simp [decodeExprsChecked, headResult] at decoded
          | some head =>
              cases tailResult : decodeExprsChecked fuel headers tail with
              | none => simp [decodeExprsChecked, headResult, tailResult] at decoded
              | some rest =>
                  have resultEq : head :: rest = expressions := by
                    simpa [decodeExprsChecked, headResult, tailResult] using decoded
                  cases resultEq
                  simp only [List.length_cons]
                  have tailLength := ih (fuel := fuel) (expressions := rest) tailResult
                  simp [tailLength]

theorem decodeExprsChecked_aligned {fuel : Nat} {headers : List Header}
    {nodes : List Node} {expressions : List Expr}
    (decoded : decodeExprsChecked fuel headers nodes = some expressions) :
    ∀ expression ∈ expressions, letLayoutsAligned expression = true := by
  induction nodes generalizing fuel expressions with
  | nil =>
      cases fuel with
      | zero => simp [decodeExprsChecked] at decoded
      | succ fuel =>
          simp [decodeExprsChecked] at decoded
          cases decoded
          intro expression member
          simp at member
  | cons node tail ih =>
      cases fuel with
      | zero => simp [decodeExprsChecked] at decoded
      | succ fuel =>
          cases headResult : decodeExprChecked fuel headers node with
          | none => simp [decodeExprsChecked, headResult] at decoded
          | some head =>
              cases tailResult : decodeExprsChecked fuel headers tail with
              | none => simp [decodeExprsChecked, headResult, tailResult] at decoded
              | some rest =>
                  have resultEq : head :: rest = expressions := by
                    simpa [decodeExprsChecked, headResult, tailResult] using decoded
                  cases resultEq
                  intro expression member
                  simp only [List.mem_cons] at member
                  rcases member with same | member
                  · cases same
                    exact (decodeExprChecked_spec headResult).2
                  · exact ih tailResult expression member

/-- Rebuild the checked list decoder from the ordinary list decoder when
every decoded element satisfies the layout invariant. -/
theorem decodeExprsChecked_of_decodeExprs_aligned
    {fuel : Nat} {headers : List Header} {nodes : List Node}
    {expressions : List Expr}
    (decoded : decodeExprs fuel headers nodes = Option.some expressions)
    (aligned : letLayoutsAlignedList expressions = true) :
    decodeExprsChecked fuel headers nodes = Option.some expressions := by
  induction fuel generalizing headers nodes expressions with
  | zero => simp [decodeExprs] at decoded
  | succ fuel ih =>
      cases nodes with
      | nil =>
          cases expressions with
          | nil => simp [decodeExprs, decodeExprsChecked]
          | cons expression expressions => simp [decodeExprs] at decoded
      | cons node nodes =>
          cases expressions with
          | nil =>
              have impossible : 0 = (node :: nodes).length := by
                simpa using (decodeExprs_length decoded).symm
              simp at impossible
          | cons expression expressions =>
              obtain ⟨headDecoded, tailDecoded⟩ := decodeExprs_cons_inv decoded
              have alignedParts : letLayoutsAligned expression = true ∧
                  letLayoutsAlignedList expressions = true := by
                simpa only [letLayoutsAlignedList, Bool.and_eq_true] using aligned
              have headAligned : letLayoutsAligned expression = true :=
                alignedParts.1
              have tailAligned : letLayoutsAlignedList expressions = true :=
                alignedParts.2
              have checkedHead : decodeExprChecked fuel headers node =
                  Option.some expression := by
                simp [decodeExprChecked, headDecoded, headAligned]
              have checkedTail := ih tailDecoded tailAligned
              simp [decodeExprsChecked, checkedHead, checkedTail]

/-- Synthesize a checked expression-list agreement from both the typed
checker result and the exact checked decoder result. Each recursive leaf
builder receives the matching per-node checked decode. -/
theorem decodeExprsLoweringAgreement.ofCheckedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {nodes : List Node}
    {expressions : List NLisp.Surface.Expr} {namedExpressions : List Expr}
    (leafBuilder : ∀ {childFuel : Nat} {node : Node}
      {expression : NLisp.Surface.Expr} {named : Expr},
      ExpansionLowering.checkExpr childFuel headers variables locals false node expression = true →
      decodeExprChecked childFuel headers node = Option.some named →
      decodeExprLoweringAgreement childFuel headers locals node expression)
    (checked : ExpansionLowering.checkExprs fuel headers variables locals
      nodes expressions = true)
    (decoded : decodeExprsChecked fuel headers nodes = Option.some namedExpressions) :
    decodeExprsLoweringAgreement fuel headers locals nodes expressions := by
  induction fuel generalizing nodes expressions namedExpressions leafBuilder with
  | zero => simp [ExpansionLowering.checkExprs] at checked
  | succ fuel ih =>
      cases nodes with
      | nil =>
          cases expressions with
          | nil =>
              cases namedExpressions with
              | nil =>
                  refine ⟨[], ?_, ?_⟩
                  · simp [decodeExprs]
                  · simp [lowerMany_eq, PolyIR.eraseList]
              | cons named names => simp [decodeExprsChecked] at decoded
          | cons expression expressions =>
              simp [ExpansionLowering.checkExprs] at checked
      | cons node nodes =>
          cases expressions with
          | nil => simp [ExpansionLowering.checkExprs] at checked
          | cons expression expressions =>
              obtain ⟨headChecked, tailChecked⟩ :=
                ExpansionLowering.checkExprs_cons_inv checked
              cases headDecoded : decodeExprChecked fuel headers node with
              | none => simp [decodeExprsChecked, headDecoded] at decoded
              | some named =>
                  cases tailDecoded : decodeExprsChecked fuel headers nodes with
                  | none => simp [decodeExprsChecked, headDecoded, tailDecoded] at decoded
                  | some namedTail =>
                      have resultEq : named :: namedTail = namedExpressions := by
                        simpa [decodeExprsChecked, headDecoded, tailDecoded] using decoded
                      cases resultEq
                      exact decodeExprsLoweringAgreement.cons
                        (leafBuilder headChecked headDecoded)
                        (ih leafBuilder tailChecked tailDecoded)

/-- List agreement for a source list built by mapping a family of surface
expressions over payloads. The family-specific builder is passed the aligned
payload at each head, avoiding an unconstrained expression-family callback. -/
theorem decodeExprsLoweringAgreement.ofCheckedMap
    {α : Type} {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {nodes : List Node} {values : List α}
    {namedExpressions : List Expr} (source : α → NLisp.Surface.Expr)
    (leafBuilder : ∀ {childFuel : Nat} {node : Node} {value : α} {named : Expr},
      ExpansionLowering.checkExpr childFuel headers variables locals false node
        (source value) = true →
      decodeExprChecked childFuel headers node = Option.some named →
      decodeExprLoweringAgreement childFuel headers locals node (source value))
    (checked : ExpansionLowering.checkExprs fuel headers variables locals nodes
      (values.map source) = true)
    (decoded : decodeExprsChecked fuel headers nodes = Option.some namedExpressions) :
    decodeExprsLoweringAgreement fuel headers locals nodes (values.map source) := by
  induction fuel generalizing nodes values namedExpressions with
  | zero => simp [ExpansionLowering.checkExprs] at checked
  | succ fuel ih =>
      cases nodes with
      | nil =>
          cases values with
          | nil =>
              have namesNil : namedExpressions = [] := by
                simpa [decodeExprsChecked] using decoded.symm
              subst namedExpressions
              refine ⟨[], ?_, ?_⟩
              · simp [decodeExprs]
              · simp [lowerMany_eq, PolyIR.eraseList]
          | cons value values => simp [ExpansionLowering.checkExprs] at checked
      | cons node nodes =>
          cases values with
          | nil => simp [ExpansionLowering.checkExprs] at checked
          | cons value values =>
              obtain ⟨headChecked, tailChecked⟩ :=
                ExpansionLowering.checkExprs_cons_inv checked
              cases namedExpressions with
              | nil => simp [decodeExprsChecked] at decoded
              | cons named namedTail =>
                  obtain ⟨headDecoded, tailDecoded⟩ :=
                    decodeExprsChecked_cons_inv decoded
                  exact decodeExprsLoweringAgreement.cons
                    (leafBuilder headChecked headDecoded)
                    (ih tailChecked tailDecoded)

/-- Specialized singleton integer-list builder. Unlike the general checked
list builder, the element constructor is fixed by the surface list, so a
caller need not supply an expression-family leaf builder. -/
theorem decodeExprsLoweringAgreement.checkedSingletonInt_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {nodes : List Node} {value : Int}
    (checked : ExpansionLowering.checkExprs (fuel + 1) headers variables locals
      nodes [.int value] = true)
    (decoded : decodeExprsChecked (fuel + 1) headers nodes =
      Option.some [.int value]) :
    decodeExprsLoweringAgreement (fuel + 1) headers locals nodes [.int value] := by
  cases fuel with
  | zero =>
      cases nodes with
      | nil => simp [ExpansionLowering.checkExprs] at checked
      | cons node nodes => simp [ExpansionLowering.checkExprs,
          ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      cases nodes with
      | nil => simp [ExpansionLowering.checkExprs] at checked
      | cons node nodes =>
          cases nodes with
          | nil =>
              have childChecked : ExpansionLowering.checkExpr (fuel + 1) headers
                  variables locals false node (.int value) = true := by
                simpa [ExpansionLowering.checkExprs] using checked
              have childDecoded : decodeExprChecked (fuel + 1) headers node =
                  Option.some (.int value) := by
                simpa [decodeExprsChecked] using decoded
              exact decodeExprsLoweringAgreement.cons
                (decodeExprLoweringAgreement.checkedIntNode_of_checkedDecode
                  childDecoded childChecked)
                (by
                  refine ⟨[], ?_, ?_⟩
                  · simp [decodeExprs]
                  · simp [lowerMany_eq, PolyIR.eraseList])
          | cons next rest => simp [ExpansionLowering.checkExprs] at checked

/-- Build a checked `begin` agreement directly from its exact parent decode.
The first child and remaining expression list decodes are recovered from the
parent branch; list-layout evidence upgrades the latter to checked decoding. -/
theorem decodeExprLoweringAgreement.checkedBeginNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    {first : NLisp.Surface.Expr} {rest : List NLisp.Surface.Expr}
    {namedFirst : Expr} {namedRest : List Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.begin first rest) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node =
      Option.some (Expr.begin namedFirst namedRest))
    (firstBuilder : ∀ {child : Node} {named : Expr},
      ExpansionLowering.checkExpr fuel headers variables locals false child first = true →
      decodeExprChecked fuel headers child = Option.some named →
      decodeExprLoweringAgreement fuel headers locals child first)
    (restBuilder : ∀ {children : List Node} {named : List Expr},
      ExpansionLowering.checkExprs fuel headers variables locals children rest = true →
      decodeExprsChecked fuel headers children = Option.some named →
      decodeExprsLoweringAgreement fuel headers locals children rest) :
    ∃ head firstNode restNodes,
      node = .list (head :: firstNode :: restNodes) ∧
      ExpansionLowering.checkExpr fuel headers variables locals false firstNode first = true ∧
      ExpansionLowering.checkExprs fuel headers variables locals restNodes rest = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals node (.begin first rest) := by
  obtain ⟨head, firstNode, restNodes, nodeEq, classified, firstChecked, restChecked⟩ :=
    ExpansionLowering.checkExpr_begin_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: firstNode :: restNodes)) (.begin first rest) = true := by
    simpa [nodeEq] using checked
  have parentDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: firstNode :: restNodes)) =
        Option.some (Expr.begin namedFirst namedRest) := by
    simpa [nodeEq] using parentDecoded
  obtain ⟨firstDecoded, restDecoded⟩ := decodeExpr_list_begin_inv classified decodedShape
  have parentAligned := (decodeExprChecked_spec decoded).2
  obtain ⟨firstAligned, restAligned⟩ :=
    letLayoutsAligned_begin_parts namedFirst namedRest parentAligned
  have checkedFirstDecoded : decodeExprChecked fuel headers firstNode =
      Option.some namedFirst := by
    simp [decodeExprChecked, firstDecoded, firstAligned]
  have checkedRestDecoded : decodeExprsChecked fuel headers restNodes =
      Option.some namedRest :=
    decodeExprsChecked_of_decodeExprs_aligned restDecoded restAligned
  obtain ⟨firstCheckedBuilt, restCheckedBuilt, agreement⟩ :=
    decodeExprLoweringAgreement.checkedBegin classified checkedShape
      (fun childChecked => firstBuilder childChecked checkedFirstDecoded)
      (fun childrenChecked => restBuilder childrenChecked checkedRestDecoded)
  exact ⟨head, firstNode, restNodes, nodeEq, firstCheckedBuilt,
    restCheckedBuilt, by simpa [nodeEq] using agreement⟩

/-- Compose a checked parallel-let agreement from an exact parent decode.
Reader/decode binder identities are aligned first, then the parent layout
invariant supplies checked decoder results for the initializer list and body
at their distinct lexical scopes. -/
theorem decodeExprLoweringAgreement.checkedLetManyNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head bodyNode : Node} {bindings : List Node}
    {types : List NLisp.Surface.Ty} {values : List NLisp.Surface.Expr}
    {body : NLisp.Surface.Expr}
    {namedParameters : List Nat} {namedInitializers : List Expr} {namedBody : Expr}
    (classified : classifyExprListHead head = ExprListHead.letMany)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body) = true)
    (decoded : decodeExprChecked (fuel + 1) headers
      (.list (head :: [.list bindings, bodyNode])) =
        Option.some (Expr.letMany namedParameters namedInitializers namedBody))
    (initializersBuilder : ∀ {inputs : List Node},
      ExpansionLowering.checkExprs fuel headers variables locals inputs values = true →
      decodeExprsChecked fuel headers inputs = Option.some namedInitializers →
      decodeExprsLoweringAgreement fuel headers locals inputs values)
    (bodyBuilder : ∀ {parameters : List (Nat × NLisp.Surface.Ty)}
        {inputs : List Node},
      ExpansionLowering.readBindings fuel variables bindings =
        Option.some (parameters, inputs) →
      ExpansionLowering.checkExpr fuel headers variables
        (parameters.map Prod.fst ++ locals) false bodyNode body = true →
      decodeExprChecked fuel headers bodyNode = Option.some namedBody →
      decodeExprLoweringAgreement fuel headers
        (parameters.map Prod.fst ++ locals) bodyNode body) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body) := by
  obtain ⟨parsed, parsedInputs, parsedRead, parsedTypes, initializersChecked,
      bodyChecked⟩ := ExpansionLowering.checkExpr_list_letMany_inv classified checked
  have bindingsParsed : ExpansionLowering.readBindings fuel variables bindings =
      Option.some (parsed, parsedInputs) := parsedRead
  have parsedParts := letParts_of_readBindings bindingsParsed
  have parentDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: [.list bindings, bodyNode])) =
        Option.some (Expr.letMany namedParameters namedInitializers namedBody) :=
    parentDecoded
  obtain ⟨decodedValues, partsDecoded, initializersDecoded, bodyDecoded⟩ :=
    decodeExpr_list_letMany_inv classified decodedShape
  have identitiesAligned : (namedParameters, decodedValues) =
      (parsed.map Prod.fst, parsedInputs) :=
    Option.some.inj (partsDecoded.symm.trans parsedParts)
  cases identitiesAligned
  have parentAligned := (decodeExprChecked_spec decoded).2
  obtain ⟨_, initializersAligned, bodyAligned⟩ :=
    letLayoutsAligned_letMany_parts (parsed.map Prod.fst) namedInitializers namedBody
      parentAligned
  have checkedInitializersDecoded : decodeExprsChecked fuel headers parsedInputs =
      Option.some namedInitializers :=
    decodeExprsChecked_of_decodeExprs_aligned initializersDecoded initializersAligned
  have checkedBodyDecoded : decodeExprChecked fuel headers bodyNode =
      Option.some namedBody := by
    simp [decodeExprChecked, bodyDecoded, bodyAligned]
  have composed := decodeExprLoweringAgreement.checkedLetMany classified checked bindingsParsed
    (fun childChecked => initializersBuilder childChecked checkedInitializersDecoded)
    (fun childChecked =>
      bodyBuilder bindingsParsed childChecked checkedBodyDecoded)
  rcases composed with ⟨_, _, _, _, agreement⟩
  exact agreement

/-- Compose an option-match agreement from its exact checked parent decode.
The checker and decoder must select the same `Some` binder; the validated
parent layout then upgrades each branch decode at its proper lexical scope. -/
theorem decodeExprLoweringAgreement.checkedMatchOptionNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head targetNode : Node} {cases : List Node}
    {target empty full : NLisp.Surface.Expr}
    {namedTarget namedEmpty namedFull : Expr} {namedValueId : Nat}
    (classified : classifyExprListHead head = ExprListHead.matchExpr)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: targetNode :: cases)) (.matchOption target empty full) = true)
    (decoded : decodeExprChecked (fuel + 1) headers
      (.list (head :: targetNode :: cases)) =
        Option.some (Expr.matchOption namedTarget namedEmpty namedValueId namedFull))
    (targetBuilder : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child target = true →
      decodeExprChecked fuel headers child = Option.some namedTarget →
      decodeExprLoweringAgreement fuel headers locals child target)
    (emptyBuilder : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child empty = true →
      decodeExprChecked fuel headers child = Option.some namedEmpty →
      decodeExprLoweringAgreement fuel headers locals child empty)
    (fullBuilder : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables (namedValueId :: locals)
        false child full = true →
      decodeExprChecked fuel headers child = Option.some namedFull →
      decodeExprLoweringAgreement fuel headers (namedValueId :: locals) child full) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: targetNode :: cases)) (.matchOption target empty full) := by
  obtain ⟨emptyNode, valueNode, fullNode, valueId, parsedCases, valueParsed,
      targetChecked, emptyChecked, fullChecked⟩ :=
    ExpansionLowering.checkExpr_list_matchOption_inv classified checked
  have rawParent := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: targetNode :: cases)) =
        Option.some (Expr.matchOption namedTarget namedEmpty namedValueId namedFull) :=
    rawParent
  obtain ⟨targetDecoded, emptyDecoded, decodedValueParsed, fullDecoded⟩ :=
    decodeExpr_list_matchOption_inv classified parsedCases decodedShape
  have valueIdsAligned : namedValueId = valueId :=
    Option.some.inj (decodedValueParsed.symm.trans valueParsed)
  cases valueIdsAligned
  have parentAligned := (decodeExprChecked_spec decoded).2
  obtain ⟨targetAligned, emptyAligned, fullAligned⟩ :=
    letLayoutsAligned_matchOption_parts namedTarget namedEmpty namedFull namedValueId
      parentAligned
  have checkedTargetDecoded : decodeExprChecked fuel headers targetNode =
      Option.some namedTarget := by
    simp [decodeExprChecked, targetDecoded, targetAligned]
  have checkedEmptyDecoded : decodeExprChecked fuel headers emptyNode =
      Option.some namedEmpty := by
    simp [decodeExprChecked, emptyDecoded, emptyAligned]
  have checkedFullDecoded : decodeExprChecked fuel headers fullNode =
      Option.some namedFull := by
    simp [decodeExprChecked, fullDecoded, fullAligned]
  exact decodeExprLoweringAgreement.matchOption classified parsedCases valueParsed
    (targetBuilder targetChecked checkedTargetDecoded)
    (emptyBuilder emptyChecked checkedEmptyDecoded)
    (fullBuilder fullChecked checkedFullDecoded)

/-- Compose a list-match agreement from its exact checked parent decode.
Both `Cons` binders are aligned with the typed case parser before the
full-branch checked decode is lifted under their shared lexical scope. -/
theorem decodeExprLoweringAgreement.checkedMatchListNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {head targetNode : Node} {cases : List Node}
    {target empty full : NLisp.Surface.Expr}
    {namedTarget namedEmpty namedFull : Expr}
    {namedHeadId namedTailId : Nat}
    (classified : classifyExprListHead head = ExprListHead.matchExpr)
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: targetNode :: cases)) (.matchList target empty full) = true)
    (decoded : decodeExprChecked (fuel + 1) headers
      (.list (head :: targetNode :: cases)) =
        Option.some (Expr.matchList namedTarget namedEmpty namedHeadId namedTailId namedFull))
    (targetBuilder : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child target = true →
      decodeExprChecked fuel headers child = Option.some namedTarget →
      decodeExprLoweringAgreement fuel headers locals child target)
    (emptyBuilder : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables locals false child empty = true →
      decodeExprChecked fuel headers child = Option.some namedEmpty →
      decodeExprLoweringAgreement fuel headers locals child empty)
    (fullBuilder : ∀ {child : Node},
      ExpansionLowering.checkExpr fuel headers variables
        (namedHeadId :: namedTailId :: locals) false child full = true →
      decodeExprChecked fuel headers child = Option.some namedFull →
      decodeExprLoweringAgreement fuel headers
        (namedHeadId :: namedTailId :: locals) child full) :
    decodeExprLoweringAgreement (fuel + 1) headers locals
      (.list (head :: targetNode :: cases)) (.matchList target empty full) := by
  obtain ⟨emptyNode, headNode, tailNode, fullNode, headId, tailId,
      parsedCases, headParsed, tailParsed, targetChecked, emptyChecked, fullChecked⟩ :=
    ExpansionLowering.checkExpr_list_matchList_inv classified checked
  have rawParent := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: targetNode :: cases)) =
        Option.some (Expr.matchList namedTarget namedEmpty namedHeadId namedTailId namedFull) :=
    rawParent
  obtain ⟨targetDecoded, emptyDecoded, decodedHeadParsed, decodedTailParsed, fullDecoded⟩ :=
    decodeExpr_list_matchList_inv classified parsedCases decodedShape
  have headIdsAligned : namedHeadId = headId :=
    Option.some.inj (decodedHeadParsed.symm.trans headParsed)
  have tailIdsAligned : namedTailId = tailId :=
    Option.some.inj (decodedTailParsed.symm.trans tailParsed)
  cases headIdsAligned
  cases tailIdsAligned
  have parentAligned := (decodeExprChecked_spec decoded).2
  obtain ⟨targetAligned, emptyAligned, fullAligned⟩ :=
    letLayoutsAligned_matchList_parts namedTarget namedEmpty namedFull
      namedHeadId namedTailId parentAligned
  have checkedTargetDecoded : decodeExprChecked fuel headers targetNode =
      Option.some namedTarget := by
    simp [decodeExprChecked, targetDecoded, targetAligned]
  have checkedEmptyDecoded : decodeExprChecked fuel headers emptyNode =
      Option.some namedEmpty := by
    simp [decodeExprChecked, emptyDecoded, emptyAligned]
  have checkedFullDecoded : decodeExprChecked fuel headers fullNode =
      Option.some namedFull := by
    simp [decodeExprChecked, fullDecoded, fullAligned]
  exact decodeExprLoweringAgreement.matchList classified parsedCases headParsed tailParsed
    (targetBuilder targetChecked checkedTargetDecoded)
    (emptyBuilder emptyChecked checkedEmptyDecoded)
    (fullBuilder fullChecked checkedFullDecoded)

/-- Application agreement from a successful exact parent decode. It recovers
the function and argument decoder results, projects their layout evidence,
and synthesizes the argument-list agreement using the checked list builder. -/
theorem decodeExprLoweringAgreement.checkedApplicationNode_of_checkedDecode
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    {function : NLisp.Surface.Expr} {arguments : List NLisp.Surface.Expr}
    {namedFunction : Expr} {namedArguments : List Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.app function arguments) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node =
      Option.some (Expr.app namedFunction namedArguments))
    (functionBuilder : ∀ {functionNode : Node} {named : Expr},
      ExpansionLowering.checkExpr fuel headers variables locals true
        functionNode function = true →
      decodeExprChecked fuel headers functionNode = Option.some named →
      decodeExprLoweringAgreement fuel headers locals functionNode function)
    (argumentsBuilder : ∀ {argumentNodes : List Node}
      {named : List Expr},
      ExpansionLowering.checkExprs fuel headers variables locals
        argumentNodes arguments = true →
      decodeExprsChecked fuel headers argumentNodes = Option.some named →
      decodeExprsLoweringAgreement fuel headers locals argumentNodes arguments) :
    ∃ head argumentNodes,
      node = .list (head :: argumentNodes) ∧
      ExpansionLowering.checkExpr fuel headers variables locals true head function = true ∧
      ExpansionLowering.checkExprs fuel headers variables locals argumentNodes arguments = true ∧
      decodeExprLoweringAgreement (fuel + 1) headers locals node
        (.app function arguments) := by
  obtain ⟨head, argumentNodes, nodeEq, classified, functionChecked, argumentsChecked⟩ :=
    ExpansionLowering.checkExpr_application_shape checked
  have checkedShape : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.list (head :: argumentNodes)) (.app function arguments) = true := by
    simpa [nodeEq] using checked
  have parentDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers (.list (head :: argumentNodes)) =
      Option.some (NLisp.Named.Expr.app namedFunction namedArguments) := by
    simpa [nodeEq] using parentDecoded
  obtain ⟨functionDecoded, argumentsDecoded⟩ :=
    decodeExpr_list_application_inv classified decodedShape
  have parentAligned := (decodeExprChecked_spec decoded).2
  obtain ⟨functionAligned, argumentsAligned⟩ :=
    letLayoutsAligned_app_parts namedFunction namedArguments parentAligned
  have checkedFunctionDecoded : decodeExprChecked fuel headers head =
      Option.some namedFunction := by
    simp [decodeExprChecked, functionDecoded, functionAligned]
  have checkedArgumentsDecoded : decodeExprsChecked fuel headers argumentNodes =
      Option.some namedArguments :=
    decodeExprsChecked_of_decodeExprs_aligned argumentsDecoded argumentsAligned
  obtain ⟨functionCheckedBuilt, argumentsCheckedBuilt, agreement⟩ :=
    decodeExprLoweringAgreement.checkedApplication classified checkedShape
      (fun childChecked => functionBuilder childChecked checkedFunctionDecoded)
      (fun childrenChecked => argumentsBuilder childrenChecked checkedArgumentsDecoded)
  exact ⟨head, argumentNodes, nodeEq, functionCheckedBuilt,
    argumentsCheckedBuilt, by simpa [nodeEq] using agreement⟩

theorem decodeExprChecked_letMany_lengths {fuel : Nat} {headers : List Header}
    {node : Node} {ids : List Nat} {initializers : List Expr} {body : Expr}
    (decoded : decodeExprChecked fuel headers node =
      some (.letMany ids initializers body)) :
    ids.length = initializers.length := by
  exact letLayoutsAligned_letMany_lengths ids initializers body
    (decodeExprChecked_spec decoded).2

theorem decodeExprChecked_letMany_evaluation_reflected
    {fuel : Nat} {headers : List Header} {node : Node}
    {ids : List Nat} {initializers : List Expr} {body : Expr}
    (decoded : decodeExprChecked fuel headers node =
      some (.letMany ids initializers body))
    (program : Definitions) (env : Environment)
    (argumentsReflected : ∀ {irValues},
      PolyIR.ArgumentsEvaluate (lowerDefinitions program) (lowerEnv env)
        (lowerMany (identities env) initializers) irValues →
      ∃ sourceValues, ArgumentsEvaluate program env initializers sourceValues ∧
        lowerValues sourceValues = irValues)
    (bodyReflected : ∀ (sourceValues : List Value) (irValues : List PolyIR.Value),
      sourceValues.length = ids.length → lowerValues sourceValues = irValues →
      ∀ {value},
        PolyIR.Evaluates (lowerDefinitions program) (irValues ++ lowerEnv env)
          (lower (ids ++ identities env) body) value →
        ∃ sourceValue, Evaluates program (bind ids sourceValues ++ env) body sourceValue ∧
          lowerValue sourceValue = value)
    (value : PolyIR.Value)
    (evaluated : PolyIR.Evaluates (lowerDefinitions program) (lowerEnv env)
      (lower (identities env) (.letMany ids initializers body)) value) :
    ∃ sourceValue, Evaluates program env (.letMany ids initializers body) sourceValue ∧
      lowerValue sourceValue = value := by
  exact letMany_evaluation_reflected program env ids initializers body
    (decodeExprChecked_letMany_lengths decoded).symm argumentsReflected bodyReflected
    value evaluated

def definitionsLetLayoutsAligned (definitions : Definitions) : Bool :=
  definitions.all (fun definition => letLayoutsAligned definition.2)

/- This stronger invariant rules out the missing-variable alias introduced by
`position`'s total fallback. `locals` are lexical binder identities, with the
first identity corresponding to de Bruijn index zero. -/
mutual
inductive IdentityScoped : List Nat → Expr → Prop where
  | var : ∀ {locals}, identity ∈ locals → IdentityScoped locals (.var identity)
  | global : ∀ {locals}, IdentityScoped locals (.global index)
  | bool : ∀ {locals}, IdentityScoped locals (.bool value)
  | int : ∀ {locals}, IdentityScoped locals (.int value)
  | float : ∀ {locals}, IdentityScoped locals (.float value)
  | string : ∀ {locals}, IdentityScoped locals (.string value)
  | character : ∀ {locals}, IdentityScoped locals (.character value)
  | unit : ∀ {locals}, IdentityScoped locals .unit
  | lam : ∀ {locals}, IdentityScoped (parameters ++ locals) body →
      IdentityScoped locals (.lam parameters body)
  | app : ∀ {locals}, IdentityScoped locals function → IdentityScopedList locals arguments →
      IdentityScoped locals (.app function arguments)
  | ite : ∀ {locals}, IdentityScoped locals condition → IdentityScoped locals yes →
      IdentityScoped locals no → IdentityScoped locals (.ite condition yes no)
  | add : ∀ {locals}, IdentityScoped locals left → IdentityScoped locals right →
      IdentityScoped locals (.add left right)
  | sub : ∀ {locals}, IdentityScoped locals left → IdentityScoped locals right →
      IdentityScoped locals (.sub left right)
  | mul : ∀ {locals}, IdentityScoped locals left → IdentityScoped locals right →
      IdentityScoped locals (.mul left right)
  | le : ∀ {locals}, IdentityScoped locals left → IdentityScoped locals right →
      IdentityScoped locals (.le left right)
  | intEq : ∀ {locals}, IdentityScoped locals left → IdentityScoped locals right →
      IdentityScoped locals (.intEq left right)
  | floatBin : ∀ {locals}, IdentityScoped locals left → IdentityScoped locals right →
      IdentityScoped locals (.floatBin operation left right)
  | letMany : ∀ {locals}, IdentityScopedList locals initializers →
      IdentityScoped (parameters ++ locals) body →
      IdentityScoped locals (.letMany parameters initializers body)
  | begin : ∀ {locals}, IdentityScoped locals first → IdentityScopedList locals rest →
      IdentityScoped locals (.begin first rest)
  | nil : ∀ {locals}, IdentityScoped locals .nil
  | cons : ∀ {locals}, IdentityScoped locals head → IdentityScoped locals tail →
      IdentityScoped locals (.cons head tail)
  | none : ∀ {locals}, IdentityScoped locals .none
  | some : ∀ {locals}, IdentityScoped locals value → IdentityScoped locals (.some value)
  | matchList : ∀ {locals}, IdentityScoped locals target → IdentityScoped locals empty →
      IdentityScoped (headIdentity :: tailIdentity :: locals) full →
      IdentityScoped locals (.matchList target empty headIdentity tailIdentity full)
  | matchOption : ∀ {locals}, IdentityScoped locals target → IdentityScoped locals empty →
      IdentityScoped (identity :: locals) full →
      IdentityScoped locals (.matchOption target empty identity full)

inductive IdentityScopedList : List Nat → List Expr → Prop where
  | nil : ∀ {locals}, IdentityScopedList locals []
  | cons : ∀ {locals}, IdentityScoped locals head → IdentityScopedList locals tail →
      IdentityScopedList locals (head :: tail)
end

/-- The scoped function and argument list are available independently when
splitting an application proof. -/
theorem identityScoped_app_parts {locals : List Nat} (function : Expr)
    (arguments : List Expr)
    (scopeProof : IdentityScoped locals (.app function arguments)) :
    IdentityScoped locals function ∧ IdentityScopedList locals arguments := by
  cases scopeProof with
  | app functionScoped argumentsScoped => exact ⟨functionScoped, argumentsScoped⟩

/-- A lambda body is scoped beneath its parameter identities. -/
theorem identityScoped_lambda_body {locals parameters : List Nat} (body : Expr)
    (scopeProof : IdentityScoped locals (.lam parameters body)) :
    IdentityScoped (parameters ++ locals) body := by
  cases scopeProof with
  | lam bodyScoped => exact bodyScoped

/-- A parallel let scopes every initializer in the incoming environment and
its body under the complete binder prefix. -/
theorem identityScoped_letMany_parts {locals ids : List Nat}
    (initializers : List Expr) (body : Expr)
    (scopeProof : IdentityScoped locals (.letMany ids initializers body)) :
    IdentityScopedList locals initializers ∧ IdentityScoped (ids ++ locals) body := by
  cases scopeProof with
  | letMany initializersScoped bodyScoped => exact ⟨initializersScoped, bodyScoped⟩

/-- `begin` evaluates every child in the same identity context. -/
theorem identityScoped_begin_parts {locals : List Nat} (first : Expr)
    (rest : List Expr)
    (scopeProof : IdentityScoped locals (.begin first rest)) :
    IdentityScoped locals first ∧ IdentityScopedList locals rest := by
  cases scopeProof with
  | begin firstScoped restScoped => exact ⟨firstScoped, restScoped⟩

/-- A list match keeps the empty branch in the incoming context and adds the
head/tail identities only in the cons branch. -/
theorem identityScoped_matchList_parts {locals : List Nat} (target empty : Expr)
    (headIdentity tailIdentity : Nat) (full : Expr)
    (scopeProof : IdentityScoped locals
      (.matchList target empty headIdentity tailIdentity full)) :
    IdentityScoped locals target ∧ IdentityScoped locals empty ∧
      IdentityScoped (headIdentity :: tailIdentity :: locals) full := by
  cases scopeProof with
  | matchList targetScoped emptyScoped fullScoped =>
      exact ⟨targetScoped, emptyScoped, fullScoped⟩

/-- An option match adds its identity only in the Some branch. -/
theorem identityScoped_matchOption_parts {locals : List Nat} (target empty : Expr)
    (identity : Nat) (full : Expr)
    (scopeProof : IdentityScoped locals (.matchOption target empty identity full)) :
    IdentityScoped locals target ∧ IdentityScoped locals empty ∧
      IdentityScoped (identity :: locals) full := by
  cases scopeProof with
  | matchOption targetScoped emptyScoped fullScoped =>
      exact ⟨targetScoped, emptyScoped, fullScoped⟩

/-- Every member of a scoped expression row inherits the same local identity
context. -/
theorem identityScopedList_mem {locals : List Nat} (expressions : List Expr)
    (scopeProof : IdentityScopedList locals expressions) {expression : Expr}
    (member : expression ∈ expressions) : IdentityScoped locals expression := by
  induction expressions with
  | nil => cases scopeProof; simp at member
  | cons head tail ih =>
      cases scopeProof with
      | cons headScoped tailScoped =>
          simp only [List.mem_cons] at member
          rcases member with same | member
          · cases same
            exact headScoped
          · exact ih tailScoped member

/-- A scoped variable is lowered to an in-range PolyIR environment index.
This rules out the out-of-range fallback used for a missing source identity. -/
theorem identityScoped_variable_lower_index {locals : List Nat} {identity : Nat}
    (scopeProof : IdentityScoped locals (.var identity)) :
    position identity locals < locals.length := by
  cases scopeProof with
  | var present => exact position_lt_length_of_mem identity locals present

/-- Every built-in function body synthesized by the decoder is scoped under
the identities of its parameters. -/
theorem readPrimitive_identityScoped {identity : Nat} {expression : Expr}
    (decoded : readPrimitive identity = some expression) :
    IdentityScoped [] expression := by
  unfold readPrimitive at decoded
  split at decoded <;> cases decoded <;> repeat' (first | constructor | simp)

theorem acceptedSite_variable_identityScoped (site : CBindingWalk.Site)
    (accepted : CBindingWalk.accepts site = true) :
    IdentityScoped (site.caller.map (fun entry => entry.identity))
      (.var site.selected) := by
  obtain ⟨binding, member, identityEq⟩ :=
    CBindingWalk.accepts_selected_identity_in_caller site accepted
  apply IdentityScoped.var
  rw [← identityEq]
  exact List.mem_map.mpr ⟨binding, member, rfl⟩

theorem acceptedCheck_reference_sites_identityScoped (fuel : Nat)
    (forms : List Node) (builtins : CBindingWalk.Environment)
    (accepted : CBindingWalk.check fuel forms builtins = true) :
    ∃ sites, CBindingWalk.references fuel forms builtins = some sites ∧
      ∀ site ∈ sites,
        IdentityScoped (site.caller.map (fun entry => entry.identity))
          (.var site.selected) := by
  obtain ⟨sites, decoded, siteFacts⟩ :=
    CBindingWalk.check_selected_identities_in_caller fuel forms builtins accepted
  refine ⟨sites, decoded, ?_⟩
  intro site member
  apply IdentityScoped.var
  exact siteFacts site member |>.2

/- Runtime closure scope is indexed by the captured identities, so an identity
used under the closure's parameter prefix must resolve in that prefix or in
the environment that was actually captured. -/
mutual
inductive ValueIdentityScoped : Value → Prop where
  | bool : ValueIdentityScoped (.bool value)
  | int : ValueIdentityScoped (.int value)
  | float : ValueIdentityScoped (.float value)
  | string : ValueIdentityScoped (.string value)
  | character : ValueIdentityScoped (.character value)
  | unit : ValueIdentityScoped .unit
  | closure : IdentityScoped (parameters ++ identities captured) body →
      EnvironmentIdentityScoped captured →
      ValueIdentityScoped (.closure parameters body captured)
  | global : ValueIdentityScoped (.global index)
  | nil : ValueIdentityScoped .nil
  | cons : ValueIdentityScoped head → ValueIdentityScoped tail →
      ValueIdentityScoped (.cons head tail)
  | none : ValueIdentityScoped .none
  | some : ValueIdentityScoped value → ValueIdentityScoped (.some value)

inductive EnvironmentIdentityScoped : Environment → Prop where
  | nil : EnvironmentIdentityScoped []
  | cons : ValueIdentityScoped value → EnvironmentIdentityScoped rest →
      EnvironmentIdentityScoped ((identity, value) :: rest)
end

theorem environmentIdentityScoped_append (left right : Environment)
    (leftScoped : EnvironmentIdentityScoped left)
    (rightScoped : EnvironmentIdentityScoped right) :
    EnvironmentIdentityScoped (left ++ right) := by
  induction left with
  | nil => exact rightScoped
  | cons head tail ih =>
      cases leftScoped with
      | cons valueScoped tailScoped => exact .cons valueScoped (ih tailScoped)

theorem environmentIdentityScoped_bind_append (ids : List Nat) (values : List Value)
    (environment : Environment)
    (valuesScoped : ∀ value ∈ values, ValueIdentityScoped value)
    (environmentScoped : EnvironmentIdentityScoped environment) :
    EnvironmentIdentityScoped (bind ids values ++ environment) := by
  induction ids generalizing values with
  | nil => simpa [bind] using environmentScoped
  | cons id rest ih =>
      cases values with
      | nil => simpa [bind] using environmentScoped
      | cons value tail =>
          have valueScoped := valuesScoped value (by simp)
          have tailScoped : ∀ item ∈ tail, ValueIdentityScoped item := by
            intro item member
            exact valuesScoped item (by simp [member])
          simpa [bind] using EnvironmentIdentityScoped.cons valueScoped
            (ih tail tailScoped)

theorem lambdaValue_identityScoped (environment : Environment) (parameters : List Nat)
    (body : Expr) (environmentScoped : EnvironmentIdentityScoped environment)
    (bodyScoped : IdentityScoped (parameters ++ identities environment) body) :
    ValueIdentityScoped (.closure parameters body environment) :=
  .closure bodyScoped environmentScoped

/-- Every definition body is well-scoped under its parameter identities. -/
def programIdentityScoped (program : Definitions) : Prop :=
  ∀ parameters body, (parameters, body) ∈ program → IdentityScoped parameters body

theorem programIdentityScoped_lookup (program : Definitions) (index : Nat)
    (parameters : List Nat) (body : Expr)
    (programScoped : programIdentityScoped program)
    (found : program[index]? = some (parameters, body)) :
    IdentityScoped parameters body := by
  induction program generalizing index with
  | nil =>
      have indexInvalid : ¬ index < 0 := by omega
      simp [getElem?_def, indexInvalid] at found
  | cons definition rest ih =>
      cases index with
      | zero =>
          have same : definition = (parameters, body) := by
            simpa [getElem?_def] using found
          cases same
          exact programScoped parameters body (by simp)
      | succ index =>
          have foundTail : rest[index]? = some (parameters, body) := by
            simpa [getElem?_def, List.length_cons, Nat.succ_lt_succ_iff] using found
          have restScoped : programIdentityScoped rest := by
            intro ps expression member
            exact programScoped ps expression (List.mem_cons_of_mem _ member)
          exact ih index restScoped foundTail

theorem environmentIdentityScoped_lookup (environment : Environment) (identity : Nat)
    (value : Value) (environmentScoped : EnvironmentIdentityScoped environment)
    (found : lookup identity environment = some value) : ValueIdentityScoped value := by
  induction environment with
  | nil => simp [lookup] at found
  | cons entry rest ih =>
      rcases entry with ⟨key, current⟩
      cases environmentScoped with
      | cons currentScoped restScoped =>
          by_cases same : key = identity
          · subst key
            have currentEq : current = value := by simpa [lookup] using found
            cases currentEq
            exact currentScoped
          · have tailFound : lookup identity rest = some value := by
              simpa [lookup, same] using found
            exact ih restScoped tailFound

/-- Identity scope is preserved by finite Named evaluation. In particular,
closures retain a body scoped by their parameter identities followed by the
identities of the captured environment. -/
theorem evaluation_preserves_valueIdentityScoped (program : Definitions)
    (programScoped : programIdentityScoped program) :
    ∀ {environment : Environment} {expression : Expr} {value : Value},
      Evaluates program environment expression value →
      EnvironmentIdentityScoped environment →
      IdentityScoped (identities environment) expression → ValueIdentityScoped value := by
  apply Evaluates.rec (program := program)
    (motive_1 := fun environment expression value _ =>
      EnvironmentIdentityScoped environment →
        IdentityScoped (identities environment) expression → ValueIdentityScoped value)
    (motive_2 := fun environment expressions values _ =>
      EnvironmentIdentityScoped environment →
        IdentityScopedList (identities environment) expressions →
        ∀ value ∈ values, ValueIdentityScoped value)
    (motive_3 := fun environment expressions previous value _ =>
      EnvironmentIdentityScoped environment →
        IdentityScopedList (identities environment) expressions →
        ValueIdentityScoped previous → ValueIdentityScoped value)
  all_goals intros
  all_goals try assumption
  all_goals try exact ValueIdentityScoped.bool
  all_goals try exact ValueIdentityScoped.int
  all_goals try exact ValueIdentityScoped.float
  all_goals try exact ValueIdentityScoped.string
  all_goals try exact ValueIdentityScoped.character
  all_goals try exact ValueIdentityScoped.unit
  all_goals try exact ValueIdentityScoped.global
  all_goals try exact ValueIdentityScoped.nil
  all_goals try exact ValueIdentityScoped.none
  case var =>
    rename_i identity environment value found environmentScoped expressionScoped
    exact environmentIdentityScoped_lookup environment identity value environmentScoped found
  case lam =>
    rename_i environment parameters body environmentScoped expressionScoped
    cases expressionScoped with
    | lam bodyScoped => exact ValueIdentityScoped.closure bodyScoped environmentScoped
  case appClosure =>
    rename_i environment function parameters body captured arguments values result
      evalFunction evalArguments arity evalBody ihFunction ihArguments ihBody
      environmentScoped expressionScoped
    cases expressionScoped with
    | app functionScoped argumentsScoped =>
      have functionScopedValue := ihFunction environmentScoped functionScoped
      have valuesScoped : ∀ value ∈ values, ValueIdentityScoped value :=
        ihArguments environmentScoped argumentsScoped
      cases functionScopedValue with
      | closure bodyScoped capturedScoped =>
          have bodyEnvironmentScoped := environmentIdentityScoped_bind_append
            parameters values captured valuesScoped capturedScoped
          have bodyScope : IdentityScoped
              (identities (bind parameters values ++ captured)) body := by
            rw [identities_bind_append parameters values captured arity]
            exact bodyScoped
          exact ihBody bodyEnvironmentScoped bodyScope
  case appGlobal =>
    rename_i environment function index arguments values parameters body result
      evalFunction evalArguments definitionFound arity evalBody ihFunction ihArguments ihBody
      environmentScoped expressionScoped
    cases expressionScoped with
    | app functionScoped argumentsScoped =>
      have valuesScoped : ∀ value ∈ values, ValueIdentityScoped value :=
        ihArguments environmentScoped argumentsScoped
      have bodyScoped := programIdentityScoped_lookup program index parameters body
        programScoped definitionFound
      have bodyEnvironmentScoped := environmentIdentityScoped_bind_append
        parameters values [] valuesScoped EnvironmentIdentityScoped.nil
      have bodyScope : IdentityScoped (identities (bind parameters values)) body := by
        rw [bind_identifiers parameters values arity]
        simpa using bodyScoped
      exact ihBody (by simpa using bodyEnvironmentScoped) bodyScope
  case ifTrue =>
    rename_i environment condition yes value no evalCondition evalYes ihCondition ihYes
      environmentScoped expressionScoped
    cases expressionScoped with
    | ite _ yesScoped _ => exact ihYes environmentScoped yesScoped
  case ifFalse =>
    rename_i environment condition no value yes evalCondition evalNo ihCondition ihNo
      environmentScoped expressionScoped
    cases expressionScoped with
    | ite _ _ noScoped => exact ihNo environmentScoped noScoped
  case letMany =>
    rename_i environment initializers values identifiers body result evalInitializers arity
      evalBody ihInitializers ihBody environmentScoped expressionScoped
    cases expressionScoped with
    | letMany initializersScoped bodyScoped =>
      have valuesScoped : ∀ value ∈ values, ValueIdentityScoped value :=
        ihInitializers environmentScoped initializersScoped
      have bodyEnvironmentScoped := environmentIdentityScoped_bind_append
        identifiers values environment valuesScoped environmentScoped
      have bodyScope : IdentityScoped
          (identities (bind identifiers values ++ environment)) body := by
        rw [identities_bind_append identifiers values environment arity]
        exact bodyScoped
      exact ihBody bodyEnvironmentScoped bodyScope
  case begin =>
    rename_i environment first previous rest result evalFirst evalRest ihFirst ihRest
      environmentScoped expressionScoped
    cases expressionScoped with
    | begin firstScoped restScoped =>
      exact ihRest environmentScoped restScoped (ihFirst environmentScoped firstScoped)
  case cons =>
    rename_i environment head headValue tail tailValue evalHead evalTail ihHead ihTail
      environmentScoped expressionScoped
    cases expressionScoped with
    | cons headScoped tailScoped =>
      exact ValueIdentityScoped.cons (ihHead environmentScoped headScoped)
        (ihTail environmentScoped tailScoped)
  case some =>
    rename_i environment expression value evalExpression ihExpression environmentScoped
      expressionScoped
    cases expressionScoped with
    | some valueScoped => exact ValueIdentityScoped.some (ihExpression environmentScoped valueScoped)
  case matchNil =>
    rename_i environment target empty value headBinder tailBinder full evalTarget evalEmpty
      ihTarget ihEmpty environmentScoped expressionScoped
    cases expressionScoped with
    | matchList _ emptyScoped _ => exact ihEmpty environmentScoped emptyScoped
  case matchCons =>
    rename_i environment target headValue tailValue headBinder tailBinder full value empty
      evalTarget evalFull ihTarget ihFull environmentScoped expressionScoped
    cases expressionScoped with
    | matchList _ _ fullScoped =>
      cases ihTarget environmentScoped (by assumption) with
      | cons headScoped tailScoped =>
        exact ihFull (.cons headScoped (.cons tailScoped environmentScoped)) fullScoped
  case matchNone =>
    rename_i environment target empty value binder full evalTarget evalEmpty ihTarget ihEmpty
      environmentScoped expressionScoped
    cases expressionScoped with
    | matchOption _ emptyScoped _ => exact ihEmpty environmentScoped emptyScoped
  case matchSome =>
    rename_i environment target item binder full value empty evalTarget evalFull ihTarget ihFull
      environmentScoped expressionScoped
    cases expressionScoped with
    | matchOption targetScoped _ fullScoped =>
      cases ihTarget environmentScoped targetScoped with
      | some itemScoped => exact ihFull (.cons itemScoped environmentScoped) fullScoped
  case nil =>
    rename_i environmentScoped expressionsScoped value member
    simp at member
  case cons =>
    rename_i environment head headValue tail values evalHead evalTail ihHead ihTail
      environmentScoped expressionsScoped value member
    cases expressionsScoped with
    | cons headScoped tailScoped =>
      rcases List.mem_cons.mp member with same | member
      · cases same
        exact ihHead environmentScoped headScoped
      · exact ihTail environmentScoped tailScoped _ member
  case cons =>
    rename_i environment head headValue tail previous result evalHead evalTail ihHead ihTail
      environmentScoped expressionsScoped previousScoped
    cases expressionsScoped with
    | cons headScoped tailScoped =>
      exact ihTail environmentScoped tailScoped (ihHead environmentScoped headScoped)

/- Runtime closures carry their source body and captured source environment.
This recursive invariant records that every such body obeys the binder/value
arity condition and that the condition remains true for closures nested in
captured lists, pairs, and options. -/
mutual
inductive ValueWellScoped : Value → Prop where
  | bool : ValueWellScoped (.bool value)
  | int : ValueWellScoped (.int value)
  | float : ValueWellScoped (.float value)
  | string : ValueWellScoped (.string value)
  | character : ValueWellScoped (.character value)
  | unit : ValueWellScoped .unit
  | closure : letLayoutsAligned body = true → EnvironmentWellScoped captured →
      ValueWellScoped (.closure parameters body captured)
  | global : ValueWellScoped (.global index)
  | nil : ValueWellScoped .nil
  | cons : ValueWellScoped head → ValueWellScoped tail →
      ValueWellScoped (.cons head tail)
  | none : ValueWellScoped .none
  | some : ValueWellScoped value → ValueWellScoped (.some value)

inductive EnvironmentWellScoped : Environment → Prop where
  | nil : EnvironmentWellScoped []
  | cons : ValueWellScoped value → EnvironmentWellScoped rest →
      EnvironmentWellScoped ((identity, value) :: rest)
end

abbrev valueWellScoped := ValueWellScoped
abbrev environmentWellScoped := EnvironmentWellScoped

/-- A closure's value-scope invariant packages both the body scope under its
parameter/captured identities and the scope invariant for the captured cells. -/
theorem valueIdentityScoped_closure_parts (parameters : List Nat) (body : Expr)
    (captured : Environment)
    (scopeProof : ValueIdentityScoped (.closure parameters body captured)) :
    IdentityScoped (parameters ++ identities captured) body ∧
      EnvironmentIdentityScoped captured := by
  cases scopeProof with
  | closure bodyScoped capturedScoped => exact ⟨bodyScoped, capturedScoped⟩

/-- A closure's layout invariant packages aligned nested `letMany` forms in
its body and well-scoped captured values. -/
theorem valueWellScoped_closure_parts (parameters : List Nat) (body : Expr)
    (captured : Environment)
    (scopeProof : ValueWellScoped (.closure parameters body captured)) :
    letLayoutsAligned body = true ∧ EnvironmentWellScoped captured := by
  cases scopeProof with
  | closure bodyAligned capturedScoped => exact ⟨bodyAligned, capturedScoped⟩

/-- Combined checked `letMany` invariants: identity references in initializers
use the old context, body references use the complete binder prefix, nested
layouts are aligned, and the row lengths agree. -/
theorem identityScoped_letMany_aligned {locals ids : List Nat}
    (initializers : List Expr) (body : Expr)
    (scopeProof : IdentityScoped locals (.letMany ids initializers body))
    (layoutProof : letLayoutsAligned (.letMany ids initializers body) = true) :
    IdentityScopedList locals initializers ∧
      IdentityScoped (ids ++ locals) body ∧
      ids.length = initializers.length ∧
      letLayoutsAlignedList initializers = true ∧ letLayoutsAligned body = true := by
  obtain ⟨initializersScoped, bodyScoped⟩ :=
    identityScoped_letMany_parts initializers body scopeProof
  obtain ⟨rowAligned, initializersAligned, bodyAligned⟩ :=
    letLayoutsAligned_letMany_parts ids initializers body layoutProof
  exact ⟨initializersScoped, bodyScoped, rowAligned, initializersAligned, bodyAligned⟩

def programWellScoped (definitions : Definitions) : Prop :=
  definitionsLetLayoutsAligned definitions = true

def executionWellScoped (definitions : Definitions) (environment : Environment) : Prop :=
  programWellScoped definitions ∧ environmentWellScoped environment

theorem environmentWellScoped_append (left right : Environment)
    (leftScoped : environmentWellScoped left)
    (rightScoped : environmentWellScoped right) :
    environmentWellScoped (left ++ right) := by
  induction left with
  | nil => exact rightScoped
  | cons head tail ih =>
      cases leftScoped with
      | cons valueScoped tailScoped => exact .cons valueScoped (ih tailScoped)

theorem environmentWellScoped_bind_append (ids : List Nat) (values : List Value)
    (environment : Environment)
    (valuesScoped : ∀ value ∈ values, valueWellScoped value)
    (environmentScoped : environmentWellScoped environment) :
    environmentWellScoped (bind ids values ++ environment) := by
  induction ids generalizing values with
  | nil => simpa [bind] using environmentScoped
  | cons id rest ih =>
      cases values with
      | nil => simpa [bind] using environmentScoped
      | cons value tail =>
          have valueScoped : valueWellScoped value := valuesScoped value (by simp)
          have tailScoped : ∀ item ∈ tail, valueWellScoped item := by
            intro item member
            exact valuesScoped item (by simp [member])
          simpa [bind] using EnvironmentWellScoped.cons valueScoped
            (ih tail tailScoped)

def decodeFunctions (fuel : Nat) (headers : List Header) : List Header → Option Definitions
  | [] => some []
  | h :: tail => do
    let body ← decodeExprChecked fuel headers h.body
    let rest ← decodeFunctions fuel headers tail
    pure ((h.parameters.map Prod.fst, body) :: rest)

/- For decoding only, an annotated top-level value is represented as a
zero-argument header. This puts value references after all function indices;
the header body is retained as the initializer node. -/
def GlobalHeader.decodeHeader (header : GlobalHeader) : Header :=
  ⟨header.identity, [], [], header.type, header.initializer, header.order, header.name⟩

@[simp] theorem GlobalHeader.decodeHeader_order (header : GlobalHeader) :
    (GlobalHeader.decodeHeader header).order = header.order := rfl

def decodeHeadersWithGlobals (functions : List Header) (values : List GlobalHeader) :
    List Header :=
  functions ++ values.map GlobalHeader.decodeHeader

theorem globalIndex_mappedValues (identity : Nat) (values : List GlobalHeader) :
    globalIndex identity (values.map GlobalHeader.decodeHeader) =
      globalValueIndex identity values := by
  induction values with
  | nil => rfl
  | cons header tail ih =>
      by_cases same : header.identity = identity
      · simp [globalIndex, globalValueIndex, GlobalHeader.decodeHeader, same]
      · simp [globalIndex, globalValueIndex, GlobalHeader.decodeHeader, same, ih]

theorem globalIndex_append_of_none (identity : Nat) (left suffix : List Header)
    (prefixMissing : globalIndex identity left = none) :
    globalIndex identity (left ++ suffix) =
      (globalIndex identity suffix).map (left.length + ·) := by
  induction left with
  | nil => simp [globalIndex]
  | cons head tail ih =>
      by_cases same : head.identity = identity
      · simp [globalIndex, same] at prefixMissing
      · have tailMissing : globalIndex identity tail = none := by
          simpa [globalIndex, same] using prefixMissing
        cases suffixResult : globalIndex identity suffix with
        | none =>
            calc
              globalIndex identity (head :: (tail ++ suffix)) =
                  Option.map Nat.succ (globalIndex identity (tail ++ suffix)) := by
                simp [globalIndex, same]
              _ = Option.map Nat.succ
                  (Option.map (fun i => tail.length + i) (globalIndex identity suffix)) := by
                rw [ih tailMissing]
              _ = Option.map (fun i => (head :: tail).length + i) none := by
                simp [suffixResult]
        | some value =>
            calc
              globalIndex identity (head :: (tail ++ suffix)) =
                  Option.map Nat.succ (globalIndex identity (tail ++ suffix)) := by
                simp [globalIndex, same]
              _ = Option.map Nat.succ
                  (Option.map (fun i => tail.length + i) (globalIndex identity suffix)) := by
                rw [ih tailMissing]
              _ = Option.map (fun i => (head :: tail).length + i) (some value) := by
                simp [suffixResult, List.length_cons]
                omega

theorem globalIndex_value_reference (identity slot : Nat) (functions : List Header)
    (values : List GlobalHeader)
    (functionMissing : globalIndex identity functions = none)
    (valueFound : globalValueIndex identity values = some slot) :
    globalIndex identity (decodeHeadersWithGlobals functions values) =
      some (functions.length + slot) := by
  rw [decodeHeadersWithGlobals, globalIndex_append_of_none identity functions
    (values.map GlobalHeader.decodeHeader) functionMissing, globalIndex_mappedValues]
  simp [valueFound]

def decodeGlobalInitializers (fuel : Nat) (functions : List Header)
    (values : List GlobalHeader) : Option (List Expr) :=
  decodeExprsChecked fuel (decodeHeadersWithGlobals functions values)
    (values.map GlobalHeader.initializer)

theorem decodeGlobalInitializers_length {fuel : Nat} {functions : List Header}
    {values : List GlobalHeader} {initializers : List Expr}
    (decoded : decodeGlobalInitializers fuel functions values = some initializers) :
    initializers.length = values.length := by
  have expressionsDecoded :
      decodeExprsChecked fuel (decodeHeadersWithGlobals functions values)
        (values.map GlobalHeader.initializer) = some initializers := by
    simpa [decodeGlobalInitializers] using decoded
  have length := decodeExprsChecked_length expressionsDecoded
  simpa using length

theorem decodeGlobalInitializers_aligned {fuel : Nat} {functions : List Header}
    {values : List GlobalHeader} {initializers : List Expr}
    (decoded : decodeGlobalInitializers fuel functions values = some initializers) :
    ∀ expression ∈ initializers, letLayoutsAligned expression = true := by
  apply decodeExprsChecked_aligned
  simpa [decodeGlobalInitializers] using decoded

def decodeProgramWithGlobals (fuel : Nat) (functions : List Header)
    (values : List GlobalHeader) :
    Option (Definitions × List Surface.Ty × List Expr) := do
  let headers := decodeHeadersWithGlobals functions values
  let definitions ← decodeFunctions fuel headers functions
  let initializers ← decodeGlobalInitializers fuel functions values
  return (definitions, values.map GlobalHeader.type, initializers)

theorem decodeProgramWithGlobals_isSome_of_components
    (fuel : Nat) (functions : List Header) (values : List GlobalHeader)
    (functionDecoded : ∃ definitions,
      decodeFunctions fuel (decodeHeadersWithGlobals functions values) functions =
        some definitions)
    (initializersDecoded : ∃ initializers,
      decodeGlobalInitializers fuel functions values = some initializers) :
    (decodeProgramWithGlobals fuel functions values).isSome = true := by
  rcases functionDecoded with ⟨definitions, hd⟩
  rcases initializersDecoded with ⟨initializers, hi⟩
  simp [decodeProgramWithGlobals, hd, hi]

def decodeTopLevelProgram (fuel : Nat) (forms : List Node) :
    Option (Definitions × List Surface.Ty × List Expr) := do
  let layout ← readProgramHeaders fuel 0 forms
  decodeProgramWithGlobals fuel layout.functions layout.globals

theorem decodeTopLevelProgram_isSome_of_components
    (fuel : Nat) (forms : List Node) (layout : ProgramHeaders)
    (headersDecoded : readProgramHeaders fuel 0 forms = some layout)
    (functionDecoded : ∃ definitions,
      decodeFunctions fuel (decodeHeadersWithGlobals layout.functions layout.globals)
        layout.functions = some definitions)
    (initializersDecoded : ∃ initializers,
      decodeGlobalInitializers fuel layout.functions layout.globals = some initializers) :
    (decodeTopLevelProgram fuel forms).isSome = true := by
  unfold decodeTopLevelProgram
  rw [headersDecoded]
  exact decodeProgramWithGlobals_isSome_of_components fuel
    layout.functions layout.globals functionDecoded initializersDecoded

/- Preserve the mixed declaration sequence alongside the established decoded
function/value projections. This is the interface needed by consumers that
must reconstruct a source-order GlobalProgramEntry layout. -/
def decodeTopLevelProgramWithHeaders (fuel : Nat) (forms : List Node) :
    Option (ProgramHeaders × Definitions × List Surface.Ty × List Expr) := do
  let layout ← readProgramHeaders fuel 0 forms
  let (definitions, slotTypes, initializers) ←
    decodeProgramWithGlobals fuel layout.functions layout.globals
  return (layout, definitions, slotTypes, initializers)

theorem decodeTopLevelProgramWithHeaders_project
    (fuel : Nat) (forms : List Node) (layout : ProgramHeaders)
    (definitions : Definitions) (slotTypes : List Surface.Ty) (initializers : List Expr)
    (decoded : decodeTopLevelProgramWithHeaders fuel forms =
      some (layout, definitions, slotTypes, initializers)) :
    decodeTopLevelProgram fuel forms = some (definitions, slotTypes, initializers) := by
  unfold decodeTopLevelProgramWithHeaders at decoded
  cases layoutResult : readProgramHeaders fuel 0 forms with
  | none => simp [layoutResult] at decoded
  | some actualLayout =>
      cases programResult : decodeProgramWithGlobals fuel actualLayout.functions actualLayout.globals with
      | none => simp [layoutResult, programResult] at decoded
      | some actualProgram =>
          rcases actualProgram with ⟨actualDefinitions, actualTypes, actualInitializers⟩
          simp [layoutResult, programResult] at decoded
          obtain ⟨rfl, rfl, rfl, rfl⟩ := decoded
          simp [decodeTopLevelProgram, layoutResult, programResult]

theorem decodeProgramWithGlobals_layout (fuel : Nat) (functions : List Header)
    (values : List GlobalHeader) (definitions : Definitions) (slotTypes : List Surface.Ty)
    (initializers : List Expr)
    (decoded : decodeProgramWithGlobals fuel functions values =
      some (definitions, slotTypes, initializers)) :
    slotTypes = values.map GlobalHeader.type ∧ slotTypes.length = initializers.length := by
  unfold decodeProgramWithGlobals at decoded
  cases functionResult : decodeFunctions fuel (decodeHeadersWithGlobals functions values) functions with
  | none => simp [functionResult] at decoded
  | some decodedDefinitions =>
      cases initializerResult : decodeGlobalInitializers fuel functions values with
      | none => simp [functionResult, initializerResult] at decoded
      | some decodedInitializers =>
          have resultEq :
              (decodedDefinitions, values.map GlobalHeader.type, decodedInitializers) =
                (definitions, slotTypes, initializers) := by
            simpa [functionResult, initializerResult] using decoded
          cases resultEq
          simp only [List.length_map]
          exact ⟨trivial,
            by simpa only [List.length_map] using
              (decodeGlobalInitializers_length initializerResult).symm⟩

theorem decodeProgramWithGlobals_initializers_aligned (fuel : Nat)
    (functions : List Header) (values : List GlobalHeader)
    (definitions : Definitions) (slotTypes : List Surface.Ty)
    (initializers : List Expr)
    (decoded : decodeProgramWithGlobals fuel functions values =
      some (definitions, slotTypes, initializers)) :
    ∀ expression ∈ initializers, letLayoutsAligned expression = true := by
  unfold decodeProgramWithGlobals at decoded
  cases functionResult : decodeFunctions fuel (decodeHeadersWithGlobals functions values) functions with
  | none => simp [functionResult] at decoded
  | some decodedDefinitions =>
      cases initializerResult : decodeGlobalInitializers fuel functions values with
      | none => simp [functionResult, initializerResult] at decoded
      | some decodedInitializers =>
          have resultEq :
              (decodedDefinitions, values.map GlobalHeader.type, decodedInitializers) =
                (definitions, slotTypes, initializers) := by
            simpa [functionResult, initializerResult] using decoded
          cases resultEq
          exact decodeGlobalInitializers_aligned initializerResult

theorem decodeTopLevelProgram_layout (fuel : Nat) (forms : List Node)
    (definitions : Definitions) (slotTypes : List Surface.Ty) (initializers : List Expr)
    (decoded : decodeTopLevelProgram fuel forms =
      some (definitions, slotTypes, initializers)) :
    slotTypes.length = initializers.length := by
  unfold decodeTopLevelProgram at decoded
  cases layoutResult : readProgramHeaders fuel 0 forms with
  | none => simp [layoutResult] at decoded
  | some layout =>
      have innerDecoded :
          decodeProgramWithGlobals fuel layout.functions layout.globals =
            some (definitions, slotTypes, initializers) := by
        simpa [layoutResult] using decoded
      exact (decodeProgramWithGlobals_layout fuel layout.functions layout.globals
        definitions slotTypes initializers innerDecoded).2

theorem decodeTopLevelProgram_initializers_aligned (fuel : Nat) (forms : List Node)
    (definitions : Definitions) (slotTypes : List Surface.Ty)
    (initializers : List Expr)
    (decoded : decodeTopLevelProgram fuel forms =
      some (definitions, slotTypes, initializers)) :
    ∀ expression ∈ initializers, letLayoutsAligned expression = true := by
  unfold decodeTopLevelProgram at decoded
  cases layoutResult : readProgramHeaders fuel 0 forms with
  | none => simp [layoutResult] at decoded
  | some layout =>
      have innerDecoded :
          decodeProgramWithGlobals fuel layout.functions layout.globals =
            some (definitions, slotTypes, initializers) := by
        simpa [layoutResult] using decoded
      exact decodeProgramWithGlobals_initializers_aligned fuel layout.functions
        layout.globals definitions slotTypes initializers innerDecoded

theorem decodeFunctions_letLayoutsAligned (fuel : Nat) (headers : List Header)
    (functions : List Header) (definitions : Definitions)
    (decoded : decodeFunctions fuel headers functions = some definitions) :
    definitionsLetLayoutsAligned definitions = true := by
  induction functions generalizing definitions with
  | nil =>
      have definitionsEq : [] = definitions := Option.some.inj (by
        simpa [decodeFunctions] using decoded)
      cases definitionsEq
      rfl
  | cons header tail ih =>
      cases bodyResult : decodeExprChecked fuel headers header.body with
      | none =>
          simp [decodeFunctions, bodyResult] at decoded
      | some body =>
          cases restResult : decodeFunctions fuel headers tail with
          | none =>
              simp [decodeFunctions, bodyResult, restResult] at decoded
          | some rest =>
              have definitionsEq : (header.parameters.map Prod.fst, body) :: rest = definitions := by
                simpa [decodeFunctions, bodyResult, restResult] using decoded
              cases definitionsEq
              have tailAligned : definitionsLetLayoutsAligned rest = true := ih rest restResult
              have bodyAligned := (decodeExprChecked_spec bodyResult).2
              change (letLayoutsAligned body && definitionsLetLayoutsAligned rest) = true
              rw [bodyAligned, tailAligned]
              rfl

def decodeProgram (fuel : Nat) (forms : List Node) : Option Definitions := do
  let headers ← forms.mapM (readHeader fuel)
  decodeFunctions fuel headers headers

/- Raw decoding preserves the exact operational syntax but leaves checked
let-layout validation to the caller. This is useful when the caller already
has an independent well-scoped/type-checking derivation for the same forms. -/
def decodeFunctionsRaw (fuel : Nat) (headers : List Header) : List Header → Option Definitions
  | [] => some []
  | header :: tail => do
      let body ← decodeExpr fuel headers header.body
      let rest ← decodeFunctionsRaw fuel headers tail
      pure ((header.parameters.map Prod.fst, body) :: rest)

def decodeProgramRaw (fuel : Nat) (forms : List Node) : Option Definitions := do
  let headers ← forms.mapM (readHeader fuel)
  decodeFunctionsRaw fuel headers headers

theorem decodeFunctions_exists_of_each (fuel : Nat) (headers functions : List Header)
    (bodyDecodes : ∀ header ∈ functions,
      ∃ body, decodeExprChecked fuel headers header.body = some body) :
    ∃ definitions, decodeFunctions fuel headers functions = some definitions := by
  induction functions with
  | nil => exact ⟨[], by simp [decodeFunctions]⟩
  | cons header tail ih =>
      obtain ⟨body, bodyDecoded⟩ := bodyDecodes header (by simp)
      have tailDecodes : ∀ item ∈ tail,
          ∃ body, decodeExprChecked fuel headers item.body = some body := by
        intro item member
        exact bodyDecodes item (by simp [member])
      obtain ⟨definitions, tailDecoded⟩ := ih tailDecodes
      exact ⟨(header.parameters.map Prod.fst, body) :: definitions,
        by simp [decodeFunctions, bodyDecoded, tailDecoded]⟩

theorem decodeProgram_isSome_of_components (fuel : Nat) (forms : List Node)
    (headers : List Header)
    (headersDecoded : forms.mapM (readHeader fuel) = some headers)
    (bodiesDecoded : ∀ header ∈ headers,
      ∃ body, decodeExprChecked fuel headers header.body = some body) :
    (decodeProgram fuel forms).isSome = true := by
  simp only [decodeProgram, headersDecoded]
  obtain ⟨definitions, decoded⟩ :=
    decodeFunctions_exists_of_each fuel headers headers bodiesDecoded
  simp [decoded]

theorem decodeProgram_letLayoutsAligned (fuel : Nat) (forms : List Node)
    (definitions : Definitions)
    (decoded : decodeProgram fuel forms = some definitions) :
    definitionsLetLayoutsAligned definitions = true := by
  unfold decodeProgram at decoded
  cases headersResult : forms.mapM (readHeader fuel) with
  | none => simp [headersResult] at decoded
  | some headers =>
      have functionsDecoded : decodeFunctions fuel headers headers = some definitions := by
        simpa [headersResult] using decoded
      exact decodeFunctions_letLayoutsAligned fuel headers headers definitions functionsDecoded

theorem decodeTopLevelProgram_functions_wellScoped (fuel : Nat) (forms : List Node)
    (definitions : Definitions) (slotTypes : List Surface.Ty)
    (initializers : List Expr)
    (decoded : decodeTopLevelProgram fuel forms =
      some (definitions, slotTypes, initializers)) :
    programWellScoped definitions := by
  unfold decodeTopLevelProgram at decoded
  cases layoutResult : readProgramHeaders fuel 0 forms with
  | none => simp [layoutResult] at decoded
  | some layout =>
      have innerDecoded :
          decodeProgramWithGlobals fuel layout.functions layout.globals =
            some (definitions, slotTypes, initializers) := by
        simpa [layoutResult] using decoded
      unfold decodeProgramWithGlobals at innerDecoded
      cases functionResult : decodeFunctions fuel
          (decodeHeadersWithGlobals layout.functions layout.globals) layout.functions with
      | none => simp [functionResult] at innerDecoded
      | some decodedDefinitions =>
          cases initializerResult : decodeGlobalInitializers fuel
              layout.functions layout.globals with
          | none => simp [functionResult, initializerResult] at innerDecoded
          | some decodedInitializers =>
              have resultEq :
                  (decodedDefinitions, layout.globals.map GlobalHeader.type,
                    decodedInitializers) = (definitions, slotTypes, initializers) := by
                simpa [functionResult, initializerResult] using innerDecoded
              cases resultEq
              exact decodeFunctions_letLayoutsAligned fuel
                (decodeHeadersWithGlobals layout.functions layout.globals)
                layout.functions definitions functionResult

theorem decodeTopLevelProgram_wellScoped (fuel : Nat) (forms : List Node)
    (definitions : Definitions) (slotTypes : List Surface.Ty)
    (initializers : List Expr)
    (decoded : decodeTopLevelProgram fuel forms =
      some (definitions, slotTypes, initializers)) :
    programWellScoped definitions ∧
      ∀ expression ∈ initializers, letLayoutsAligned expression = true := by
  exact ⟨decodeTopLevelProgram_functions_wellScoped fuel forms definitions
    slotTypes initializers decoded,
    decodeTopLevelProgram_initializers_aligned fuel forms definitions
      slotTypes initializers decoded⟩

/-- A successful mixed top-level decode exposes the exact header layout that
produced it, along with the value-slot type order, initializer count, and the
well-scopedness conditions needed by later typed runtime-layout construction. -/
theorem decodeTopLevelProgram_layout_and_initializer_conditions
    (fuel : Nat) (forms : List Node) (definitions : Definitions)
    (slotTypes : List Surface.Ty) (initializers : List Expr)
    (decoded : decodeTopLevelProgram fuel forms =
      some (definitions, slotTypes, initializers)) :
    ∃ layout : ProgramHeaders,
      readProgramHeaders fuel 0 forms = some layout ∧
      slotTypes = layout.globals.map GlobalHeader.type ∧
      slotTypes.length = initializers.length ∧
      programWellScoped definitions ∧
      ∀ expression ∈ initializers, letLayoutsAligned expression = true := by
  have decodedOriginal := decoded
  unfold decodeTopLevelProgram at decoded
  cases layoutResult : readProgramHeaders fuel 0 forms with
  | none => simp [layoutResult] at decoded
  | some layout =>
      have innerDecoded :
          decodeProgramWithGlobals fuel layout.functions layout.globals =
            some (definitions, slotTypes, initializers) := by
        simpa [layoutResult] using decoded
      have layoutFacts := decodeProgramWithGlobals_layout fuel layout.functions
        layout.globals definitions slotTypes initializers innerDecoded
      have scopedFacts := decodeTopLevelProgram_wellScoped fuel forms definitions
        slotTypes initializers decodedOriginal
      exact ⟨layout, rfl, layoutFacts.1, layoutFacts.2,
        scopedFacts.1, scopedFacts.2⟩

theorem decodedProgram_wellScoped (fuel : Nat) (forms : List Node)
    (definitions : Definitions)
    (decoded : decodeProgram fuel forms = some definitions) :
    programWellScoped definitions :=
  decodeProgram_letLayoutsAligned fuel forms definitions decoded

theorem lambda_closure_wellScoped (env : Environment) (parameters : List Nat)
    (body : Expr) (envScoped : environmentWellScoped env)
    (bodyAligned : letLayoutsAligned body = true) :
    valueWellScoped (.closure parameters body env) := by
  exact .closure bodyAligned envScoped

theorem sourceLambdaEvaluation_preserves_wellScoped (environment : Environment)
    (parameters : List Nat) (body : Expr)
    (environmentScoped : environmentWellScoped environment)
    (bodyAligned : letLayoutsAligned body = true) :
    valueWellScoped (.closure parameters body environment) :=
  lambda_closure_wellScoped environment parameters body environmentScoped bodyAligned

theorem definitionsLetLayoutsAligned_mem (definitions : Definitions)
    (aligned : definitionsLetLayoutsAligned definitions = true)
    (definition : List Nat × Expr) (member : definition ∈ definitions) :
    letLayoutsAligned definition.2 = true := by
  unfold definitionsLetLayoutsAligned at aligned
  exact List.all_eq_true.mp aligned definition member

theorem environmentWellScoped_lookup (environment : Environment) (identity : Nat)
    (value : Value) (scopeProof : environmentWellScoped environment)
    (found : lookup identity environment = some value) :
    valueWellScoped value := by
  induction environment with
  | nil => simp [lookup] at found
  | cons entry rest ih =>
      rcases entry with ⟨key, current⟩
      cases scopeProof with
      | cons currentScoped restScoped =>
          simp only [lookup] at found
          split at found
          · have same : current = value := Option.some.inj found
            cases same
            exact currentScoped
          · exact ih restScoped found

theorem decodeProgram_member_letMany_lengths (fuel : Nat) (forms : List Node)
    (definitions : Definitions) (decoded : decodeProgram fuel forms = some definitions)
    (parameters ids : List Nat) (initializers : List Expr) (body : Expr)
    (member : (parameters, .letMany ids initializers body) ∈ definitions) :
    ids.length = initializers.length := by
  apply letLayoutsAligned_letMany_lengths ids initializers body
  exact definitionsLetLayoutsAligned_mem definitions
    (decodeProgram_letLayoutsAligned fuel forms definitions decoded)
    (parameters, .letMany ids initializers body) member

private theorem definition_mem_of_getElem? {definitions : Definitions} {index : Nat}
    {definition : List Nat × Expr} (found : definitions[index]? = some definition) :
    definition ∈ definitions := by
  induction definitions generalizing index with
  | nil =>
      have impossible : False := by
        have indexInvalid : ¬ index < 0 := by omega
        simp [getElem?_def, indexInvalid] at found
      exact False.elim impossible
  | cons head tail ih =>
      cases index with
      | zero =>
          have same : head = definition := by simpa [getElem?_def] using found
          subst definition
          simp
      | succ index =>
          have foundTail : tail[index]? = some definition := by
            simpa [getElem?_def, List.length_cons, Nat.succ_lt_succ_iff] using found
          exact List.mem_cons_of_mem _ (ih foundTail)

theorem program_lookup_body_wellScoped (program : Definitions) (index : Nat)
    (parameters : List Nat) (body : Expr)
    (programScoped : programWellScoped program)
    (found : program[index]? = some (parameters, body)) :
    letLayoutsAligned body = true := by
  have member := definition_mem_of_getElem? found
  exact definitionsLetLayoutsAligned_mem program
    (by simpa [programWellScoped] using programScoped) (parameters, body) member

theorem closureApplication_environment_wellScoped
    (parameters : List Nat) (body : Expr) (captured : Environment)
    (values : List Value)
    (closureScoped : valueWellScoped (.closure parameters body captured))
    (valuesScoped : ∀ value ∈ values, valueWellScoped value)
    (_arity : values.length = parameters.length) :
    letLayoutsAligned body = true ∧
      environmentWellScoped (bind parameters values ++ captured) := by
  cases closureScoped with
  | closure bodyAligned capturedScoped =>
      exact ⟨bodyAligned, environmentWellScoped_bind_append parameters values captured
        valuesScoped capturedScoped⟩

/-- A finite Named evaluation starting in a well-scoped environment preserves
the recursive closure/binder invariant, provided every program body and every
let layout is aligned. This is the source-side invariant needed to reflect
closures produced by an erased execution back through later applications. -/
theorem evaluation_preserves_valueWellScoped (program : Definitions)
    (programScoped : programWellScoped program) :
    ∀ {environment : Environment} {expression : Expr} {value : Value},
      Evaluates program environment expression value →
      environmentWellScoped environment → letLayoutsAligned expression = true →
      valueWellScoped value := by
  apply Evaluates.rec (program := program)
    (motive_1 := fun environment expression value _ =>
      environmentWellScoped environment → letLayoutsAligned expression = true →
        valueWellScoped value)
    (motive_2 := fun environment expressions values _ =>
      environmentWellScoped environment →
        (∀ expression ∈ expressions, letLayoutsAligned expression = true) →
        ∀ value ∈ values, valueWellScoped value)
    (motive_3 := fun environment expressions previous value _ =>
      environmentWellScoped environment →
        (∀ expression ∈ expressions, letLayoutsAligned expression = true) →
        valueWellScoped previous →
        valueWellScoped value)
  all_goals intros
  all_goals try assumption
  all_goals try (exact ValueWellScoped.bool)
  all_goals try (exact ValueWellScoped.int)
  all_goals try (exact ValueWellScoped.float)
  all_goals try (exact ValueWellScoped.string)
  all_goals try (exact ValueWellScoped.character)
  all_goals try (exact ValueWellScoped.unit)
  all_goals try (exact ValueWellScoped.global)
  all_goals try (exact ValueWellScoped.nil)
  all_goals try (exact ValueWellScoped.none)
  case var =>
    rename_i identity environment value found environmentScoped _aligned
    exact environmentWellScoped_lookup environment identity value environmentScoped found
  case lam =>
    rename_i environment parameters body environmentScoped aligned
    have bodyAligned : letLayoutsAligned body = true := by
      simpa [letLayoutsAligned] using aligned
    exact ValueWellScoped.closure bodyAligned environmentScoped
  case appClosure =>
    rename_i environment function parameters body captured arguments values result
      evalFunction evalArguments arity evalBody ihFunction ihArguments ihBody
      environmentScoped aligned
    rcases letLayoutsAligned_app_parts function arguments aligned with
      ⟨functionAligned, argumentsAligned⟩
    have functionScoped := ihFunction environmentScoped functionAligned
    have argumentsScoped : ∀ value ∈ values, valueWellScoped value :=
      ihArguments environmentScoped (by
        intro expression member
        exact letLayoutsAlignedList_mem arguments argumentsAligned member)
    obtain ⟨bodyAligned, bodyEnvironmentScoped⟩ := closureApplication_environment_wellScoped
      parameters body captured values functionScoped argumentsScoped arity
    simpa using ihBody bodyEnvironmentScoped bodyAligned
  case appGlobal =>
    rename_i environment function index arguments values parameters body result
      evalFunction evalArguments definitionFound arity evalBody ihFunction ihArguments ihBody
      environmentScoped aligned
    rcases letLayoutsAligned_app_parts function arguments aligned with
      ⟨functionAligned, argumentsAligned⟩
    have argumentsScoped : ∀ value ∈ values, valueWellScoped value :=
      ihArguments environmentScoped (by
        intro expression member
        exact letLayoutsAlignedList_mem arguments argumentsAligned member)
    have bodyAligned := program_lookup_body_wellScoped program index parameters body
      programScoped definitionFound
    have callEnvironmentScoped := environmentWellScoped_bind_append parameters values []
      argumentsScoped EnvironmentWellScoped.nil
    exact ihBody (by simpa using callEnvironmentScoped) bodyAligned
  case ifTrue =>
    rename_i environment condition yes result no evalCondition evalYes ihCondition ihYes
      environmentScoped aligned
    exact ihYes environmentScoped
      (letLayoutsAligned_ite_parts condition yes no aligned).2.1
  case ifFalse =>
    rename_i environment condition no result yes evalCondition evalNo ihCondition ihNo
      environmentScoped aligned
    exact ihNo environmentScoped
      (letLayoutsAligned_ite_parts condition yes no aligned).2.2
  case letMany =>
    rename_i environment initializers values ids body result evalInitializers arity evalBody
      ihInitializers ihBody environmentScoped aligned
    rcases letLayoutsAligned_letMany_parts ids initializers body aligned with
      ⟨_arityAligned, initializersAligned, bodyAligned⟩
    have valuesScoped : ∀ value ∈ values, valueWellScoped value :=
      ihInitializers environmentScoped (by
        intro expression member
        exact letLayoutsAlignedList_mem initializers initializersAligned member)
    have bodyEnvironmentScoped := environmentWellScoped_bind_append ids values environment
      valuesScoped environmentScoped
    exact ihBody bodyEnvironmentScoped bodyAligned
  case begin =>
    rename_i environment first previous rest result evalFirst evalRest ihFirst ihRest
      environmentScoped aligned
    rcases letLayoutsAligned_begin_parts first rest aligned with
      ⟨firstAligned, restAligned⟩
    exact ihRest environmentScoped (by
      intro expression member
      exact letLayoutsAlignedList_mem rest restAligned member)
      (ihFirst environmentScoped firstAligned)
  case cons =>
    rename_i environment head headValue tail tailValue evalHead evalTail ihHead ihTail
      environmentScoped aligned
    rcases letLayoutsAligned_cons_parts head tail aligned with ⟨headAligned, tailAligned⟩
    exact ValueWellScoped.cons (ihHead environmentScoped headAligned)
      (ihTail environmentScoped tailAligned)
  case some =>
    rename_i environment expression value evalExpression ihExpression environmentScoped aligned
    exact ValueWellScoped.some (ihExpression environmentScoped
      (letLayoutsAligned_some_body expression aligned))
  case matchNil =>
    rename_i environment target empty value head tail full evalTarget evalEmpty ihTarget ihEmpty
      environmentScoped aligned
    rcases letLayoutsAligned_matchList_parts target empty full head tail aligned with
      ⟨_targetAligned, emptyAligned, _fullAligned⟩
    exact ihEmpty environmentScoped emptyAligned
  case matchCons =>
    rename_i environment target headValue tailValue headBinder tailBinder full value empty
      evalTarget evalFull ihTarget ihFull environmentScoped aligned
    rcases letLayoutsAligned_matchList_parts target empty full headBinder tailBinder aligned with
      ⟨_targetAligned, _emptyAligned, fullAligned⟩
    have pairScoped := ihTarget environmentScoped
      (letLayoutsAligned_matchList_parts target empty full headBinder tailBinder aligned).1
    cases pairScoped with
    | cons headScoped tailScoped =>
        exact ihFull (.cons headScoped (.cons tailScoped environmentScoped)) fullAligned
  case matchNone =>
    rename_i environment target empty value binder full evalTarget evalEmpty ihTarget ihEmpty
      environmentScoped aligned
    rcases letLayoutsAligned_matchOption_parts target empty full binder aligned with
      ⟨_targetAligned, emptyAligned, _fullAligned⟩
    exact ihEmpty environmentScoped emptyAligned
  case matchSome =>
    rename_i environment target item binder full value empty evalTarget evalFull ihTarget ihFull
      environmentScoped aligned
    rcases letLayoutsAligned_matchOption_parts target empty full binder aligned with
      ⟨targetAligned, _emptyAligned, fullAligned⟩
    cases h : ihTarget environmentScoped targetAligned with
    | some itemScoped => exact ihFull (.cons itemScoped environmentScoped) fullAligned
  case nil =>
    rename_i environment envScoped _ value member
    simp at member
  case cons =>
    rename_i environment head headValue tail values evalHead evalTail ihHead ihTail
      environmentScoped aligned value member
    simp only [List.mem_cons] at member
    rcases member with same | inTail
    · cases same
      exact ihHead environmentScoped (aligned head (by simp))
    · exact ihTail environmentScoped
        (fun expression inTail' => aligned expression (List.mem_cons_of_mem _ inTail'))
        value inTail
  case cons =>
    rename_i environment head headValue tail result previous evalHead evalTail ihHead ihTail
      environmentScoped aligned previousScoped
    have headScoped := ihHead environmentScoped (aligned head (by simp))
    exact ihTail environmentScoped
      (fun expression member => aligned expression (List.mem_cons_of_mem _ member)) headScoped

/-- A body obtained from a successfully decoded function program inherits the
same closure-safe result invariant from decoding and finite evaluation. -/
theorem decodeProgram_body_evaluation_preserves_valueWellScoped
    (fuel : Nat) (forms : List Node) (definitions : Definitions)
    (decoded : decodeProgram fuel forms = some definitions)
    (index : Nat) (parameters : List Nat) (body : Expr)
    (found : definitions[index]? = some (parameters, body))
    (environment : Environment) (value : Value)
    (environmentScoped : environmentWellScoped environment)
    (evaluated : Evaluates definitions environment body value) :
    valueWellScoped value := by
  apply evaluation_preserves_valueWellScoped definitions
    (decodedProgram_wellScoped fuel forms definitions decoded) evaluated environmentScoped
  exact program_lookup_body_wellScoped definitions index parameters body
    (decodedProgram_wellScoped fuel forms definitions decoded) found

/-- Initializers returned by the mixed top-level decoder also preserve the
closure-safe invariant when they evaluate in a well-scoped environment. -/
theorem decodeTopLevel_initializer_evaluation_preserves_valueWellScoped
    (fuel : Nat) (forms : List Node) (definitions : Definitions)
    (slotTypes : List Surface.Ty) (initializers : List Expr)
    (decoded : decodeTopLevelProgram fuel forms =
      some (definitions, slotTypes, initializers))
    (environment : Environment) (expression : Expr) (value : Value)
    (member : expression ∈ initializers)
    (environmentScoped : environmentWellScoped environment)
    (evaluated : Evaluates definitions environment expression value) :
    valueWellScoped value := by
  have aligned := decodeTopLevelProgram_wellScoped fuel forms definitions slotTypes
    initializers decoded
  apply evaluation_preserves_valueWellScoped definitions aligned.1 evaluated environmentScoped
  exact aligned.2 expression member

theorem decodeProgram_lookup_letMany_lengths (fuel : Nat) (forms : List Node)
    (definitions : Definitions) (decoded : decodeProgram fuel forms = some definitions)
    {index : Nat} {parameters ids : List Nat} {initializers : List Expr} {body : Expr}
    (found : definitions[index]? = some (parameters, .letMany ids initializers body)) :
    ids.length = initializers.length :=
  decodeProgram_member_letMany_lengths fuel forms definitions decoded parameters ids
    initializers body (definition_mem_of_getElem? found)

/-- Fuel-polymorphic unit leaf adapter for recursive checker-driven proofs. -/
theorem decodeExprLoweringAgreement.checkedUnitNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node}
    (decoded : decodeExprChecked fuel headers node = Option.some .unit)
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false node .unit = true) :
    decodeExprLoweringAgreement fuel headers locals node .unit := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.alignCheckedDecode
          (decodeExprLoweringAgreement.checkedUnitNode (fuel := fuel) checked) decoded)

/-- Fuel-polymorphic integer leaf adapter for recursive checker-driven proofs. -/
theorem decodeExprLoweringAgreement.checkedIntNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : Int}
    (decoded : decodeExprChecked fuel headers node = Option.some (.int value))
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false
      node (.int value) = true) :
    decodeExprLoweringAgreement fuel headers locals node (.int value) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.alignCheckedDecode
          (decodeExprLoweringAgreement.checkedIntNode_of_checkedDecode
            (fuel := fuel) decoded checked) decoded)

/-- Fuel-polymorphic floating-point leaf adapter. Exact decoder evidence
preserves Float values without relying on a decidable equality instance. -/
theorem decodeExprLoweringAgreement.checkedFloatNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : Float}
    (decoded : decodeExprChecked fuel headers node = Option.some (.float value))
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false
      node (.float value) = true) :
    decodeExprLoweringAgreement fuel headers locals node (.float value) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.alignCheckedDecode
          (decodeExprLoweringAgreement.checkedFloatNode_of_checkedDecode
            (fuel := fuel) decoded checked) decoded)

/-- Fuel-polymorphic string leaf adapter. -/
theorem decodeExprLoweringAgreement.checkedStringNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : String}
    (decoded : decodeExprChecked fuel headers node = Option.some (.string value))
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false
      node (.string value) = true) :
    decodeExprLoweringAgreement fuel headers locals node (.string value) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.alignCheckedDecode
          (decodeExprLoweringAgreement.checkedStringNode_of_checkedDecode
            (fuel := fuel) decoded checked) decoded)

/-- Fuel-polymorphic character leaf adapter. -/
theorem decodeExprLoweringAgreement.checkedCharacterNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {value : Char}
    (decoded : decodeExprChecked fuel headers node = Option.some (.character value))
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false
      node (.character value) = true) :
    decodeExprLoweringAgreement fuel headers locals node (.character value) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.alignCheckedDecode
          (decodeExprLoweringAgreement.checkedCharacterNode_of_checkedDecode
            (fuel := fuel) decoded checked) decoded)

/-- Fuel-polymorphic local-variable adapter used under recursive binders. -/
theorem decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {index selected : Nat}
    (distinctLocals : DistinctIds locals)
    (decoded : decodeExprChecked fuel headers node = Option.some (.var selected))
    (checked : ExpansionLowering.checkExpr fuel headers variables locals false
      node (.var index) = true) :
    decodeExprLoweringAgreement fuel headers locals node (.var index) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.alignCheckedDecode
          (decodeExprLoweringAgreement.checkedLocalVariableNode_of_checkedDecode
            (fuel := fuel) distinctLocals decoded checked) decoded)

/-- Fuel-polymorphic checked global atom adapter, including inference mode.
This is the function-position leaf used by recursive application proofs for
polymorphic global calls. -/
theorem decodeExprLoweringAgreement.checkedGlobalAtom_of_checkedDecodeAtFuel
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool} {atom : CMacroCopy.Atom}
    {selected index : Nat} {arguments : List NLisp.Surface.Ty}
    (distinctHeaders : DistinctIds (headers.map Header.identity))
    (decoded : decodeExprChecked fuel headers (.atom atom selected) =
      Option.some (.global index))
    (checked : ExpansionLowering.checkExpr fuel headers variables locals allowInference
      (.atom atom selected) (.global index arguments) = true) :
    decodeExprLoweringAgreement fuel headers locals
      (.atom atom selected) (.global index arguments) := by
  cases fuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ fuel =>
      have rawDecoded := (decodeExprChecked_spec decoded).1
      have identifier := decodeExpr_atom_global_result_inv rawDecoded
      simpa only [Nat.succ_eq_add_one] using
        (decodeExprLoweringAgreement.checkedGlobal distinctHeaders identifier checked)

/-- Fuel-indexed application adapter for recursive certificate synthesis.
It takes evidence at the exact parent fuel selected by the caller, then
hands the structurally smaller child fuel and exact child decoder results to
the compositional application builder. -/
theorem decodeExprLoweringAgreement.checkedApplicationNode_of_checkedDecodeAtFuel
    {parentFuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {function : NLisp.Surface.Expr}
    {arguments : List NLisp.Surface.Expr} {namedFunction : Expr}
    {namedArguments : List Expr}
    (checked : ExpansionLowering.checkExpr parentFuel headers variables locals false
      node (.app function arguments) = true)
    (decoded : decodeExprChecked parentFuel headers node =
      Option.some (Expr.app namedFunction namedArguments))
    (functionBuilder : ∀ {child : Node} {named : Expr},
      ExpansionLowering.checkExpr (parentFuel - 1) headers variables locals true
        child function = true →
      decodeExprChecked (parentFuel - 1) headers child = Option.some named →
      decodeExprLoweringAgreement (parentFuel - 1) headers locals child function)
    (argumentsBuilder : ∀ {children : List Node} {named : List Expr},
      ExpansionLowering.checkExprs (parentFuel - 1) headers variables locals
        children arguments = true →
      decodeExprsChecked (parentFuel - 1) headers children = Option.some named →
      decodeExprsLoweringAgreement (parentFuel - 1) headers locals children arguments) :
    decodeExprLoweringAgreement parentFuel headers locals node
      (.app function arguments) := by
  cases parentFuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ childFuel =>
      obtain ⟨_, _, _, _, _, agreement⟩ :=
        decodeExprLoweringAgreement.checkedApplicationNode_of_checkedDecode
          checked decoded functionBuilder argumentsBuilder
      simpa only [Nat.succ_eq_add_one, Nat.succ_sub_one] using
        agreement

/-- Fuel-indexed `Cons` adapter matching the application adapter above. -/
theorem decodeExprLoweringAgreement.checkedConsNode_of_checkedDecodeAtFuel
    {parentFuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {node : Node} {ty : NLisp.Surface.Ty}
    {headValue tailValue : NLisp.Surface.Expr} {namedHead namedTail : Expr}
    (checked : ExpansionLowering.checkExpr parentFuel headers variables locals false
      node (.cons ty headValue tailValue) = true)
    (decoded : decodeExprChecked parentFuel headers node =
      Option.some (Expr.cons namedHead namedTail))
    (headBuilder : ∀ {child : Node} {named : Expr},
      ExpansionLowering.checkExpr (parentFuel - 1) headers variables locals false
        child headValue = true →
      decodeExprChecked (parentFuel - 1) headers child = Option.some named →
      decodeExprLoweringAgreement (parentFuel - 1) headers locals child headValue)
    (tailBuilder : ∀ {child : Node} {named : Expr},
      ExpansionLowering.checkExpr (parentFuel - 1) headers variables locals false
        child tailValue = true →
      decodeExprChecked (parentFuel - 1) headers child = Option.some named →
      decodeExprLoweringAgreement (parentFuel - 1) headers locals child tailValue) :
    decodeExprLoweringAgreement parentFuel headers locals node
      (.cons ty headValue tailValue) := by
  cases parentFuel with
  | zero => simp [ExpansionLowering.checkExpr] at checked
  | succ childFuel =>
      obtain ⟨_, _, _, _, _, _, _, _, agreement⟩ :=
        decodeExprLoweringAgreement.checkedConsNode_of_checkedDecode
          checked decoded headBuilder tailBuilder
      simpa only [Nat.succ_eq_add_one, Nat.succ_sub_one] using agreement

/-- If the source checker accepts an application and the checked decoder
succeeds on the same node, the decoder result must have the application
constructor. This constructor-indexed decoder inversion lets recursive proof
synthesis select the matching child builders without guessing the decoded
shape. -/
theorem decodeExprChecked_application_shape
    {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat} {allowInference : Bool}
    {node : CBindingWalk.Node} {function : NLisp.Surface.Expr}
    {arguments : List NLisp.Surface.Expr} {named : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals
      allowInference node (.app function arguments) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node = some named) :
    ∃ namedFunction namedArguments,
      named = Expr.app namedFunction namedArguments := by
  obtain ⟨head, tail, nodeEq, classified, _, _⟩ :=
    ExpansionLowering.checkExpr_application_shape checked
  have rawDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers (.list (head :: tail)) =
      some named := by
    simpa [nodeEq] using rawDecoded
  rw [decodeExpr_list_application classified] at decodedShape
  cases functionDecoded : decodeExpr fuel headers head with
  | none => simp [functionDecoded] at decodedShape
  | some namedFunction =>
      cases argumentsDecoded : decodeExprs fuel headers tail with
      | none => simp [functionDecoded, argumentsDecoded] at decodedShape
      | some namedArguments =>
          have namedEq : Expr.app namedFunction namedArguments = named := by
            simpa [functionDecoded, argumentsDecoded] using decodedShape
          exact ⟨namedFunction, namedArguments, namedEq.symm⟩

/-- Constructor-shape inversion for typed `Cons` nodes, paired with a
successful checked decode. -/
theorem decodeExprChecked_cons_shape
    {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat} {allowInference : Bool}
    {node : CBindingWalk.Node} {ty : NLisp.Surface.Ty}
    {headValue tailValue : NLisp.Surface.Expr} {named : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals
      allowInference node (.cons ty headValue tailValue) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node = some named) :
    ∃ namedHead namedTail,
      named = Expr.cons namedHead namedTail := by
  obtain ⟨head, typeNode, headNode, tailNode, nodeEq, classified, _, _, _⟩ :=
    ExpansionLowering.checkExpr_cons_shape checked
  have rawDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: [typeNode, headNode, tailNode])) = some named := by
    simpa [nodeEq] using rawDecoded
  rw [decodeExpr_list_cons classified] at decodedShape
  cases headDecoded : decodeExpr fuel headers headNode with
  | none => simp [headDecoded] at decodedShape
  | some namedHead =>
      cases tailDecoded : decodeExpr fuel headers tailNode with
      | none => simp [headDecoded, tailDecoded] at decodedShape
      | some namedTail =>
          have namedEq : Expr.cons namedHead namedTail = named := by
            simpa [headDecoded, tailDecoded] using decodedShape
          exact ⟨namedHead, namedTail, namedEq.symm⟩

/-- Constructor-shape inversion for typed conditionals. -/
theorem decodeExprChecked_ite_shape
    {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat} {allowInference : Bool}
    {node : CBindingWalk.Node} {condition yes no : NLisp.Surface.Expr}
    {named : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals
      allowInference node (.ite condition yes no) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node = some named) :
    ∃ namedCondition namedYes namedNo,
      named = Expr.ite namedCondition namedYes namedNo := by
  obtain ⟨head, conditionNode, yesNode, noNode, nodeEq, classified, _, _, _⟩ :=
    ExpansionLowering.checkExpr_ifThenElse_shape checked
  have rawDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: [conditionNode, yesNode, noNode])) = some named := by
    simpa [nodeEq] using rawDecoded
  rw [decodeExpr_list_ifThenElse classified] at decodedShape
  cases conditionDecoded : decodeExpr fuel headers conditionNode with
  | none => simp [conditionDecoded] at decodedShape
  | some namedCondition =>
      cases yesDecoded : decodeExpr fuel headers yesNode with
      | none => simp [conditionDecoded, yesDecoded] at decodedShape
      | some namedYes =>
          cases noDecoded : decodeExpr fuel headers noNode with
          | none => simp [conditionDecoded, yesDecoded, noDecoded] at decodedShape
          | some namedNo =>
              have namedEq : Expr.ite namedCondition namedYes namedNo = named := by
                simpa [conditionDecoded, yesDecoded, noDecoded] using decodedShape
              exact ⟨namedCondition, namedYes, namedNo, namedEq.symm⟩

/-- Constructor-shape inversion for typed `Some` nodes. The type annotation is
validated by the checker but erased by the named decoder. -/
theorem decodeExprChecked_some_shape
    {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat} {allowInference : Bool}
    {node : CBindingWalk.Node} {ty : NLisp.Surface.Ty}
    {value : NLisp.Surface.Expr} {named : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals
      allowInference node (.some ty value) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node = some named) :
    ∃ namedValue, named = Expr.some namedValue := by
  obtain ⟨head, typeNode, valueNode, nodeEq, classified, _, _⟩ :=
    ExpansionLowering.checkExpr_some_shape checked
  have rawDecoded := (decodeExprChecked_spec decoded).1
  have decodedShape : decodeExpr (fuel + 1) headers
      (.list (head :: [typeNode, valueNode])) = some named := by
    simpa [nodeEq] using rawDecoded
  rw [decodeExpr_list_some classified] at decodedShape
  cases valueDecoded : decodeExpr fuel headers valueNode with
  | none => simp [valueDecoded] at decodedShape
  | some namedValue =>
      have namedEq : Expr.some namedValue = named := by
        simpa [valueDecoded] using decodedShape
      exact ⟨namedValue, namedEq.symm⟩

/-- Reserved boolean atoms have the same constructor in the checked named
decoder whenever the typed source checker accepts the boolean expression. -/
theorem decodeExprChecked_bool_shape
    {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat} {node : CBindingWalk.Node}
    {value : Bool} {named : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      node (.bool value) = true)
    (decoded : decodeExprChecked (fuel + 1) headers node = some named) :
    named = Expr.bool value := by
  obtain ⟨atom, selected, nodeEq, atomChecked⟩ :=
    ExpansionLowering.checkExpr_bool_shape checked
  have rawDecoded := (decodeExprChecked_spec decoded).1
  have decodedAtom : decodeExpr (fuel + 1) headers (.atom atom selected) = some named := by
    simpa [nodeEq] using rawDecoded
  cases value with
  | false =>
      simp [ExpansionLowering.checkExpr] at atomChecked
      rcases atomChecked with ⟨selectedZero, nameMatches⟩
      have selectedEq : selected = 0 := selectedZero
      have nameEq : atom.name = "false" := nameMatches
      have notTrue : ("false" : String) ≠ "true" := by decide
      have resultEq : Expr.bool false = named := by
        simpa [decodeExpr, selectedEq, nameEq, notTrue] using decodedAtom
      exact resultEq.symm
  | true =>
      simp [ExpansionLowering.checkExpr] at atomChecked
      rcases atomChecked with ⟨selectedZero, nameMatches⟩
      have selectedEq : selected = 0 := selectedZero
      have nameEq : atom.name = "true" := nameMatches
      have notFalse : ("true" : String) ≠ "false" := by decide
      have resultEq : Expr.bool true = named := by
        simpa [decodeExpr, selectedEq, nameEq, notFalse] using decodedAtom
      exact resultEq.symm

/-- Reserved integer atoms have the exact integer constructor in the checked
named decoder whenever the typed source checker accepts the integer expression. -/
theorem decodeExprChecked_int_shape
    {fuel : Nat} {headers : List ExpansionLowering.Header}
    {variables : List String} {locals : List Nat}
    {atom : CMacroCopy.Atom} {selected : Nat}
    {value : Int} {named : Expr}
    (checked : ExpansionLowering.checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.int value) = true)
    (notString : atom.name.startsWith "\"" = false)
    (notCharacter : atom.name.startsWith "#\\" = false)
    (decoded : decodeExprChecked (fuel + 1) headers (.atom atom selected) = some named) :
    named = Expr.int value := by
  obtain ⟨selectedEq, integerLexical, parsedValue⟩ :=
    ExpansionLowering.checkExpr_atom_int_inv checked
  have noKeyword := Lexical.integerLiteral_not_keywords atom.name integerLexical
  have notFloat := Lexical.integerLiteral_not_floatLiteral atom.name.toList integerLexical
  have expectedRaw : decodeExpr (fuel + 1) headers (.atom atom selected) =
      some (.int value) := by
    simp [decodeExpr, noKeyword.1, noKeyword.2.1, noKeyword.2.2,
      notString, notCharacter, notFloat, selectedEq, integerLexical, parsedValue]
  have actualRaw := (decodeExprChecked_spec decoded).1
  exact Option.some.inj (expectedRaw.symm.trans actualRaw).symm

end NLisp.Named
