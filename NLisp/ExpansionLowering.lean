import NLisp.CBindingWalk
import NLisp.SurfaceChecker

namespace NLisp.ExpansionLowering
open CBindingWalk Surface

/- This checker consumes the *same annotated nodes* checked by CBindingWalk.
It checks a proposed lowering, without trusting the Python converter. Its
fuel bounds checking depth; false can also mean insufficient fuel. -/
def name : Node → Option String
  | .atom a _ => some a.name
  | _ => none

def binder : Node → Option Nat
  | .atom a _ => if Lexical.identifier a.name then some a.token else none
  | _ => none

/-- A successful source binder read is tied to an identifier spelling and
returns that atom's raw token identity. This is the lexical half of the
boundary needed when extending a checked local context. -/
theorem binder_success_identity_lexical {node : Node} {identity : Nat}
    (parsed : binder node = some identity) :
    ∃ atom selected, node = .atom atom selected ∧ identity = atom.token ∧
      Lexical.identifier atom.name = true := by
  cases node with
  | atom atom selected =>
      simp only [binder] at parsed
      split at parsed
      · rename_i identifier
        have identityEq := Option.some.inj parsed
        subst identity
        exact ⟨atom, selected, rfl, rfl, identifier⟩
      · simp at parsed
  | list nodes => simp [binder] at parsed

/-- The binding-walk environment entry made from a successfully parsed
parameter binder has the same spelling and token identity as the typed
parameter identity. -/
theorem binder_success_entry_agreement {node : Node} {identity : Nat}
    (parsed : binder node = some identity) :
    ∃ atom selected,
      node = .atom atom selected ∧
      CBindingWalk.entry node = some ⟨atom.name, identity, identity⟩ ∧
      Lexical.identifier atom.name = true := by
  obtain ⟨atom, selected, nodeEq, identityEq, lexical⟩ :=
    binder_success_identity_lexical parsed
  subst node
  subst identity
  exact ⟨atom, selected, rfl, by simp [CBindingWalk.entry, lexical], lexical⟩

def indexOf (value : String) : List String → Option Nat
  | [] => none
  | head :: tail => if value = head then some 0 else (indexOf value tail).map Nat.succ

mutual
def readType : Nat → List String → Node → Option Ty
  | 0, _, _ => none
  | fuel + 1, variables, node =>
    match node with
    | .atom a _ =>
      match indexOf a.name variables with
      | some i => some (.var i)
      | none => match a.name with
        | "Integer" => some .integer
        | "Boolean" => some .boolean
        | "Float" => some .float
        | "String" => some .string
        | "Character" => some .character
        | "Unit" => some .unit
        | _ => none
    | .list [head, t] => do
      let t ← readType fuel variables t
      if name head = some "List" then pure (.list t)
      else if name head = some "Option" then pure (.option t)
      else none
    | .list [head, .list args, result] => do
      if name head ≠ some "Function" then none else
      return .fn (← readTypes fuel variables args) (← readType fuel variables result)
    | _ => none

def readTypes : Nat → List String → List Node → Option (List Ty)
  | 0, _, _ => none
  | fuel + 1, variables, nodes =>
    match nodes with
    | [] => some []
    | head :: tail => return (← readType fuel variables head) :: (← readTypes fuel variables tail)
end

def readParameters (fuel : Nat) (variables : List String) :
    List Node → Option (List (Nat × Ty))
  | [] => some []
  | .list [id, t] :: tail => return (← binder id, ← readType fuel variables t) ::
      (← readParameters fuel variables tail)
  | _ => none

def readBindings : Nat → List String → List Node → Option (List (Nat × Ty) × List Node)
  | 0, _, _ => none
  | fuel + 1, variables, bindings =>
    match bindings with
    | [] => some ([], [])
    | .list [.list [id, t], value] :: tail => do
      let id ← binder id
      let t ← readType fuel variables t
      let (rest, values) ← readBindings fuel variables tail
      pure ((id, t) :: rest, value :: values)
    | _ => none

/-- Inverting one successful typed-let row exposes the parsed identity, type,
and recursive result in source order. -/
theorem readBindings_row_inv {fuel : Nat} {variables : List String}
    {idNode typeNode value : Node} {tail : List Node}
    {parameters : List (Nat × Ty)} {values : List Node}
    (parsed : readBindings (fuel + 1) variables
      (.list [.list [idNode, typeNode], value] :: tail) =
        some (parameters, values)) :
    ∃ identity type restParameters restValues,
      binder idNode = some identity ∧
      readType fuel variables typeNode = some type ∧
      readBindings fuel variables tail = some (restParameters, restValues) ∧
      parameters = (identity, type) :: restParameters ∧
      values = value :: restValues := by
  cases binderResult : binder idNode with
  | none => simp [readBindings, binderResult] at parsed
  | some identity =>
    cases typeResult : readType fuel variables typeNode with
    | none => simp [readBindings, binderResult, typeResult] at parsed
    | some type =>
      cases tailResult : readBindings fuel variables tail with
      | none => simp [readBindings, binderResult, typeResult, tailResult] at parsed
      | some tailRows =>
        rcases tailRows with ⟨restParameters, restValues⟩
        have columns : ((identity, type) :: restParameters, value :: restValues) =
            (parameters, values) := by
          have parsedEq : some ((identity, type) :: restParameters,
              value :: restValues) = some (parameters, values) := by
            simpa [readBindings, binderResult, typeResult, tailResult] using parsed
          exact Option.some.inj parsedEq
        have parametersAligned : (identity, type) :: restParameters = parameters :=
          congrArg Prod.fst columns
        have valuesAligned : value :: restValues = values := congrArg Prod.snd columns
        exact ⟨identity, type, restParameters, restValues, by simp [binderResult],
          by simp [typeResult],
          by simp [tailResult], parametersAligned.symm, valuesAligned.symm⟩

/-- Any selected successful `readBindings` parameter and initializer point to
one source row whose type node parses to that parameter type. The fuel index
accounts for one unit consumed per preceding let row. -/
theorem readBindings_get?_typed_row {fuel index : Nat} {variables : List String}
    {bindings : List Node} {parameters : List (Nat × Ty)} {values : List Node}
    (parsed : readBindings (fuel + index + 1) variables bindings =
      some (parameters, values))
    (identity : Nat) (type : Ty) (value : Node)
    (parameterAt : parameters.get? index = some (identity, type))
    (valueAt : values.get? index = some value) :
    ∃ binderNode typeNode,
      bindings.get? index = some (.list [.list [binderNode, typeNode], value]) ∧
      binder binderNode = some identity ∧ readType fuel variables typeNode = some type := by
  induction bindings generalizing fuel parameters values index parameterAt valueAt with
  | nil =>
    simp [readBindings] at parsed
    rcases parsed with ⟨rfl, rfl⟩
    simp at parameterAt
  | cons row tail ih =>
    cases row with
    | atom atom selected => simp [readBindings] at parsed
    | list rowItems =>
      cases rowItems with
      | nil => simp [readBindings] at parsed
      | cons pair rest =>
        cases pair with
        | atom atom selected => simp [readBindings] at parsed
        | list pairItems =>
          cases pairItems with
          | nil => simp [readBindings] at parsed
          | cons binderNode pairRest =>
            cases pairRest with
            | nil => simp [readBindings] at parsed
            | cons typeNode pairExtra =>
              cases pairExtra with
              | cons extra extraTail => simp [readBindings] at parsed
              | nil =>
                cases rest with
                | nil => simp [readBindings] at parsed
                | cons valueNode bindingTail =>
                  cases bindingTail with
                  | cons extra extraTail => simp [readBindings] at parsed
                  | nil =>
                    obtain ⟨binderIdentity, binderType, tailParameters,
                      tailValues, binderAtHead, typeAtHead, tailParsed,
                      parametersAtHead, valuesAtHead⟩ :=
                      readBindings_row_inv (fuel := fuel + index) parsed
                    rw [parametersAtHead] at parameterAt
                    rw [valuesAtHead] at valueAt
                    cases index with
                    | zero =>
                      simp at parameterAt valueAt
                      rcases parameterAt with ⟨rfl, rfl⟩
                      cases valueAt
                      exact ⟨binderNode, typeNode, rfl, binderAtHead,
                        by simpa using typeAtHead⟩
                    | succ index =>
                      simp only [List.get?_cons_succ] at parameterAt valueAt
                      have tailParsedFuel :
                          readBindings (fuel + index + 1) variables tail =
                            some (tailParameters, tailValues) := by
                        simpa only [Nat.add_succ] using tailParsed
                      obtain ⟨selectedBinder, selectedTypeNode, selectedRow,
                        selectedIdentity, selectedType⟩ :=
                        ih tailParsedFuel parameterAt valueAt
                      exact ⟨selectedBinder, selectedTypeNode,
                        by simpa [List.get?] using selectedRow,
                        selectedIdentity, selectedType⟩

structure Header where
  identity : Nat
  variables : List String
  parameters : List (Nat × Ty)
  result : Ty
  body : Node
  /- Original mixed top-level declaration position. Function-only readers use
  the default; `readProgramHeaders` records the actual position. -/
  order : Nat
  name : String

/- A top-level value keeps its annotated source identity and declaration
position. `order` is the position among all normalized top-level forms, so
initialization order survives when function declarations are interspersed. -/
structure GlobalHeader where
  identity : Nat
  type : Ty
  initializer : Node
  order : Nat
  name : String

def Header.signature (h : Header) : Signature :=
  ⟨h.variables.length, h.parameters.map Prod.snd, h.result⟩

def readHeader (fuel : Nat) : Node → Option Header
  | .list [head, id, .list parameters, result, body] => do
    if name head ≠ some "defun" then none else
    return ⟨← binder id, [], ← readParameters fuel [] parameters, ← readType fuel [] result, body,
      0, (← name id)⟩
  | .list [head, id, .list [quantifier, .list variables, .list parameters, result], body] => do
    if name head ≠ some "defun" ∨ name quantifier ≠ some "forall" then none else
    let variables ← variables.mapM name
    if !Lexical.distinctNames variables then none else
    return ⟨← binder id, variables, ← readParameters fuel variables parameters,
      ← readType fuel variables result, body, 0, (← name id)⟩
  | _ => none

/-- Successful parsing of a polymorphic function form preserves its body
node exactly in the resulting header. This projection lets certificate
proofs connect body-level checker evidence back to the corresponding source
node without reducing the entire program parser. -/
theorem readHeader_poly_body {fuel : Nat} {head identifier quantifier : Node}
    {variables parameters : List Node} {result body : Node} {header : Header}
    (parsed : readHeader fuel
      (.list [head, identifier, .list [quantifier, .list variables,
        .list parameters, result], body]) = some header) :
    header.body = body := by
  cases resultRead : readHeader fuel
      (.list [head, identifier, .list [quantifier, .list variables,
        .list parameters, result], body]) with
  | none => simp [resultRead] at parsed
  | some actual =>
      have headerEq : actual = header := Option.some.inj (by simpa [resultRead] using parsed)
      subst header
      cases actual with
      | mk identity typeVariables parsedParameters parsedResult sourceBody order functionName =>
          simp only [readHeader] at resultRead
          split at resultRead
          · simp at resultRead
          · cases mapNames : variables.mapM name with
            | none => simp [mapNames] at resultRead
            | some parsedVariables =>
                rw [mapNames] at resultRead
                cases distinct : Lexical.distinctNames parsedVariables with
                | false => simp [distinct] at resultRead
                | true =>
                    simp [distinct, Option.bind_eq_some, Option.some.injEq] at resultRead
                    rcases resultRead with ⟨binderId, _binderRead, rest⟩
                    rcases rest with ⟨parameterValues, _parametersRead, rest⟩
                    rcases rest with ⟨resultType, _typeRead, rest⟩
                    rcases rest with ⟨parsedName, _nameRead, fields⟩
                    rcases fields with ⟨_identityEq, fields⟩
                    rcases fields with ⟨_variablesEq, fields⟩
                    rcases fields with ⟨_parametersEq, fields⟩
                    rcases fields with ⟨_resultEq, fields⟩
                    rcases fields with ⟨bodyEq, _fields⟩
                    exact bodyEq.symm

/-- The corresponding body projection for a monomorphic function form. -/
theorem readHeader_plain_body {fuel : Nat} {head identifier : Node}
    {parameters : List Node} {result body : Node} {header : Header}
    (parsed : readHeader fuel
      (.list [head, identifier, .list parameters, result, body]) = some header) :
    header.body = body := by
  cases resultRead : readHeader fuel
      (.list [head, identifier, .list parameters, result, body]) with
  | none => simp [resultRead] at parsed
  | some actual =>
      have headerEq : actual = header := Option.some.inj (by simpa [resultRead] using parsed)
      subst header
      cases actual with
      | mk identity typeVariables parsedParameters parsedResult sourceBody order functionName =>
          simp only [readHeader] at resultRead
          split at resultRead
          · simp at resultRead
          · simp [Option.bind_eq_some, Option.some.injEq] at resultRead
            rcases resultRead with ⟨binderId, _binderRead, parameterValues,
              _parametersRead, resultType, _typeRead, parsedName, _nameRead, fields⟩
            rcases fields with ⟨_, _, _, _, bodyEq, _, _⟩
            exact bodyEq.symm

def readGlobalHeader (fuel order : Nat) : Node → Option GlobalHeader
  | .list [head, .list [identifier, annotation], initializer] => do
      if name head ≠ some "define" then none else
      return ⟨← binder identifier, ← readType fuel [] annotation, initializer, order,
        (← name identifier)⟩
  | _ => none

def readGlobalHeaders (fuel : Nat) : Nat → List Node → Option (List GlobalHeader)
  | _, [] => some []
  | order, form :: tail => do
      match readGlobalHeader fuel order form with
      | some value => return value :: (← readGlobalHeaders fuel (order + 1) tail)
      | none =>
          if (readHeader fuel form).isSome then
            readGlobalHeaders fuel (order + 1) tail
          else none

inductive TopLevelDeclaration where
  | function (header : Header)
  | global (header : GlobalHeader)

def TopLevelDeclaration.identity : TopLevelDeclaration → Nat
  | .function header => header.identity
  | .global header => header.identity

def TopLevelDeclaration.name : TopLevelDeclaration → String
  | .function header => header.name
  | .global header => header.name

def TopLevelDeclaration.sourceOrder : TopLevelDeclaration → Nat
  | .function header => header.order
  | .global header => header.order

def TopLevelDeclaration.toNameEntry (declaration : TopLevelDeclaration) :
    CNameResolution.Entry :=
  ⟨declaration.name, declaration.identity, 0⟩

def TopLevelDeclaration.functions : List TopLevelDeclaration → List Header
  | [] => []
  | .function header :: rest => header :: functions rest
  | .global _ :: rest => functions rest

def TopLevelDeclaration.globals : List TopLevelDeclaration → List GlobalHeader
  | [] => []
  | .function _ :: rest => globals rest
  | .global header :: rest => header :: globals rest

structure ProgramHeaders where
  functions : List Header
  globals : List GlobalHeader
  declarations : List TopLevelDeclaration

def ProgramHeaders.namedEnvironment (headers : ProgramHeaders) : List CNameResolution.Entry :=
  headers.declarations.map TopLevelDeclaration.toNameEntry

theorem ProgramHeaders.findNameIndex_selects_declaration
    (headers : ProgramHeaders) (name : String) (binding : CNameResolution.Entry)
    (found : CNameResolution.findName headers.namedEnvironment name = some binding) :
    ∃ index declaration,
      CNameResolution.findNameIndex headers.namedEnvironment name = some index ∧
      headers.declarations.get? index = some declaration ∧
      declaration.identity = binding.identity := by
  obtain ⟨index, indexFound, namedAt⟩ :=
    CNameResolution.findNameIndex_complete headers.namedEnvironment name binding found
  cases declarationAt : headers.declarations.get? index with
  | none =>
      have namedNone : headers.namedEnvironment.get? index = none := by
        simp [ProgramHeaders.namedEnvironment, List.get?_map, declarationAt]
      rw [namedAt] at namedNone
      contradiction
  | some declaration =>
      have selectedEntry : TopLevelDeclaration.toNameEntry declaration = binding := by
        have mapped : (headers.declarations.get? index).map
            TopLevelDeclaration.toNameEntry = some binding := by
          simpa [ProgramHeaders.namedEnvironment, List.get?_map] using namedAt
        have mapped' := mapped
        rw [declarationAt] at mapped'
        exact Option.some.inj (by simpa using mapped')
      have identityAgreement : declaration.identity = binding.identity := by
        have entryIdentity := congrArg CNameResolution.Entry.identity selectedEntry
        simpa [TopLevelDeclaration.toNameEntry] using entryIdentity
      exact ⟨index, declaration, indexFound, declarationAt, identityAgreement⟩

/- Read mixed top-level declarations in one pass. Each output list preserves
its source order, and every define retains its original form position. -/
def readProgramHeaders (fuel : Nat) : Nat → List Node → Option ProgramHeaders
  | _, [] => some ⟨[], [], []⟩
  | order, form :: tail => do
      let rest ← readProgramHeaders fuel (order + 1) tail
      match readHeader fuel form with
      | some function =>
          let ordered := { function with order := order }
          pure ⟨ordered :: rest.functions, rest.globals,
            TopLevelDeclaration.function ordered :: rest.declarations⟩
      | none => do
          let global ← readGlobalHeader fuel order form
          pure ⟨rest.functions, global :: rest.globals,
            TopLevelDeclaration.global global :: rest.declarations⟩

/-- A function found at the head of a mixed top-level source list keeps that
source position in its Header while the recursive tail remains in source
order. -/
theorem readProgramHeaders_cons_function (fuel start : Nat) (form : Node)
    (tail : List Node) (header : Header) (rest : ProgramHeaders)
    (headRead : readHeader fuel form = some header)
    (tailRead : readProgramHeaders fuel (start + 1) tail = some rest) :
    readProgramHeaders fuel start (form :: tail) =
      some ⟨{ header with order := start } :: rest.functions, rest.globals,
        TopLevelDeclaration.function { header with order := start } :: rest.declarations⟩ := by
  simp [readProgramHeaders, headRead, tailRead]

/-- Invert a successful mixed-program parse when the first form is known to
be a function. The result exposes its order-adjusted header at the head of the
function table, which is useful for aligning source bodies with checker rows. -/
theorem readProgramHeaders_cons_function_inv
    (fuel start : Nat) (form : Node) (tail : List Node)
    (header : Header) (program : ProgramHeaders)
    (headRead : readHeader fuel form = some header)
    (parsed : readProgramHeaders fuel start (form :: tail) = some program) :
    ∃ rest, readProgramHeaders fuel (start + 1) tail = some rest ∧
      program.functions = {header with order := start} :: rest.functions ∧
      program.globals = rest.globals := by
  cases tailRead : readProgramHeaders fuel (start + 1) tail with
  | none => simp [readProgramHeaders, tailRead, headRead] at parsed
  | some rest =>
      have resultEq :
          some ⟨{header with order := start} :: rest.functions, rest.globals,
            TopLevelDeclaration.function {header with order := start} :: rest.declarations⟩ =
            some program := by
        simpa [readProgramHeaders, tailRead, headRead] using parsed
      have fields := Option.some.inj resultEq
      cases fields
      exact ⟨rest, rfl, rfl, rfl⟩

/-- The mixed-program parser agrees with a simple function-row parser when
every source form is a function. `readHeader` results retain their input
order, and the globals table stays empty. -/
def functionProgramHeaders : Nat → List Header → ProgramHeaders
  | _, [] => ⟨[], [], []⟩
  | start, header :: tail =>
      let ordered := {header with order := start}
      let rest := functionProgramHeaders (start + 1) tail
      ⟨ordered :: rest.functions, rest.globals,
        TopLevelDeclaration.function ordered :: rest.declarations⟩

theorem readProgramHeaders_of_readHeaders (fuel start : Nat)
    (forms : List Node) (headers : List Header)
    (parsed : forms.mapM (readHeader fuel) = some headers) :
    readProgramHeaders fuel start forms = some (functionProgramHeaders start headers) := by
  induction forms generalizing headers start with
  | nil =>
      simp only [List.mapM_nil] at parsed
      cases parsed
      rfl
  | cons form tail ih =>
      simp only [List.mapM_cons] at parsed
      cases headRead : readHeader fuel form with
      | none => simp [headRead] at parsed
      | some header =>
          cases tailRead : tail.mapM (readHeader fuel) with
          | none => simp [headRead, tailRead] at parsed
          | some tailHeaders =>
              have rowsEq : header :: tailHeaders = headers := by
                simpa [headRead, tailRead] using parsed
              cases rowsEq
              have tailParsed := ih (start + 1) tailHeaders tailRead
              rw [readProgramHeaders_cons_function fuel start form tail header
                (functionProgramHeaders (start + 1) tailHeaders) headRead
                tailParsed]
              rfl

/-- A value found at the head of a mixed top-level source list retains its
source position, and remains ahead of later values in the globals list. -/
theorem readProgramHeaders_cons_global (fuel start : Nat) (form : Node)
    (tail : List Node) (global : GlobalHeader) (rest : ProgramHeaders)
    (headNotFunction : readHeader fuel form = none)
    (headRead : readGlobalHeader fuel start form = some global)
    (tailRead : readProgramHeaders fuel (start + 1) tail = some rest) :
    readProgramHeaders fuel start (form :: tail) =
      some ⟨rest.functions, global :: rest.globals,
        TopLevelDeclaration.global global :: rest.declarations⟩ := by
  simp [readProgramHeaders, headNotFunction, headRead, tailRead]

theorem readProgramHeaders_declarations_project (fuel start : Nat)
    (forms : List Node) (headers : ProgramHeaders)
    (decoded : readProgramHeaders fuel start forms = some headers) :
    TopLevelDeclaration.functions headers.declarations = headers.functions ∧
      TopLevelDeclaration.globals headers.declarations = headers.globals := by
  induction forms generalizing start headers with
  | nil =>
      simp [readProgramHeaders] at decoded
      cases decoded
      simp [TopLevelDeclaration.functions, TopLevelDeclaration.globals]
  | cons form tail ih =>
      unfold readProgramHeaders at decoded
      cases tailRead : readProgramHeaders fuel (start + 1) tail with
      | none => simp [tailRead] at decoded
      | some rest =>
          cases functionRead : readHeader fuel form with
          | some function =>
              simp [tailRead, functionRead] at decoded
              cases decoded
              obtain ⟨functions, globals⟩ := ih (start + 1) rest tailRead
              simp [TopLevelDeclaration.functions, TopLevelDeclaration.globals,
                functions, globals]
          | none =>
              cases globalRead : readGlobalHeader fuel start form with
              | none => simp [tailRead, functionRead, globalRead] at decoded
              | some global =>
                  simp [tailRead, functionRead, globalRead] at decoded
                  cases decoded
                  obtain ⟨functions, globals⟩ := ih (start + 1) rest tailRead
                  simp [TopLevelDeclaration.functions, TopLevelDeclaration.globals,
                    functions, globals]

/- Global values use their position among value declarations for store slots;
the source token remains the key used to resolve references. `order` on the
header is reserved for initialization order and is not a slot number. -/
def globalValueIndex (identity : Nat) : List GlobalHeader → Option Nat
  | [] => none
  | header :: tail =>
      if header.identity = identity then some 0
      else (globalValueIndex identity tail).map Nat.succ

private theorem getElem?_some_lt_length {α : Type} (items : List α)
    (index : Nat) (item : α) (found : items[index]? = some item) :
    index < items.length := by
  simp only [getElem?_def] at found
  split at found
  · assumption
  · contradiction

theorem globalValueIndex_lookup_sound (identity : Nat) (headers : List GlobalHeader)
    (slot : Nat) (resolved : globalValueIndex identity headers = some slot) :
    ∃ header, headers[slot]? = some header ∧ header.identity = identity := by
  induction headers generalizing slot with
  | nil => simp [globalValueIndex, getElem?_def] at resolved
  | cons head tail ih =>
      by_cases same : head.identity = identity
      · simp [globalValueIndex, same] at resolved
        subst slot
        exact ⟨head, by simp [getElem?_def], same⟩
      · cases tailResult : globalValueIndex identity tail with
        | none => simp [globalValueIndex, same, tailResult] at resolved
        | some tailSlot =>
            have slotEq : tailSlot + 1 = slot := by
              simpa [globalValueIndex, same, tailResult] using resolved
            subst slot
            obtain ⟨header, headerEntry, identityEq⟩ := ih tailSlot tailResult
            have tailFound : tail[tailSlot]? = some header := headerEntry
            have tailBound := getElem?_some_lt_length tail tailSlot header tailFound
            have headerEntry' : (head :: tail)[tailSlot + 1]? = some header := by
              have valueEquality : tail[tailSlot] = header := by
                simp only [getElem?_def] at tailFound
                split at tailFound
                · exact Option.some.inj tailFound
                · contradiction
              have headBound : tailSlot + 1 < (head :: tail).length := by
                simpa only [Nat.add_one, List.length_cons] using
                  Nat.succ_lt_succ tailBound
              simp only [List.length_cons, Nat.add_one] at headBound ⊢
              change (if h : tailSlot.succ < tail.length.succ then
                some ((head :: tail)[tailSlot.succ]) else none) = some header
              rw [dif_pos headBound]
              simpa using valueEquality
            exact ⟨header, headerEntry', identityEq⟩

def globalValueReferenceIndex (functionCount identity : Nat)
    (headers : List GlobalHeader) : Option Nat :=
  (globalValueIndex identity headers).map (functionCount + ·)

theorem globalValueReferenceIndex_sound (functionCount identity index : Nat)
    (headers : List GlobalHeader)
    (resolved : globalValueReferenceIndex functionCount identity headers = some index) :
    ∃ slot header, index = functionCount + slot ∧ headers[slot]? = some header ∧
      header.identity = identity := by
  cases valueIndex : globalValueIndex identity headers with
  | none => simp [globalValueReferenceIndex, valueIndex] at resolved
  | some slot =>
      have indexEq : functionCount + slot = index := by
        simpa [globalValueReferenceIndex, valueIndex] using resolved
      obtain ⟨header, headerEntry, identityEq⟩ :=
        globalValueIndex_lookup_sound identity headers slot valueIndex
      exact ⟨slot, header, indexEq.symm, headerEntry, identityEq⟩

mutual
def occurs : Nat → Nat → Ty → Bool
  | 0, _, _ => false
  | fuel + 1, typeIndex, t => match t with
    | .var i => i == typeIndex
    | .fn args result => occursMany fuel typeIndex args || occurs fuel typeIndex result
    | .list t | .option t => occurs fuel typeIndex t
    | _ => false
def occursMany : Nat → Nat → List Ty → Bool
  | 0, _, _ => false
  | fuel + 1, typeIndex, ts => match ts with
    | [] => false
    | t :: ts => occurs fuel typeIndex t || occursMany fuel typeIndex ts
end

def inferrable (fuel : Nat) (h : Header) : Bool :=
  (List.range h.variables.length).all (fun i => occursMany fuel i (h.parameters.map Prod.snd))

def checkGlobal (fuel : Nat) (headers : List Header) (allowInference : Bool)
    (selected index : Nat) (arguments : List Ty) : Bool :=
  match headers[index]? with
  | none => false
  | some h => selected == h.identity && arguments.length == h.variables.length &&
      (h.variables.isEmpty || (allowInference && inferrable fuel h))

def primitive : Nat → Option Expr
  | 3 => some (.lam [.integer, .integer] .integer (.add (.var 0) (.var 1)))
  | 6 => some (.lam [.integer, .integer] .integer (.sub (.var 0) (.var 1)))
  | 9 => some (.lam [.integer, .integer] .integer (.mul (.var 0) (.var 1)))
  | 15 => some (.lam [.integer, .integer] .boolean (.le (.var 0) (.var 1)))
  | 12 => some (.lam [.integer, .integer] .boolean
      (.ite (.le (.var 1) (.var 0)) (.bool false) (.bool true)))
  | 18 => some (.lam [.integer, .integer] .boolean
      (.ite (.le (.var 0) (.var 1)) (.bool false) (.bool true)))
  | 21 => some (.lam [.integer, .integer] .boolean (.le (.var 1) (.var 0)))
  | 24 => some (.lam [.integer, .integer] .boolean (.intEq (.var 0) (.var 1)))
  | 33 => some (.lam [.boolean, .boolean] .boolean
      (.ite (.var 0) (.var 1) (.ite (.var 1) (.bool false) (.bool true))))
  | 36 => some (.lam [.boolean] .boolean
      (.ite (.var 0) (.bool false) (.bool true)))
  | 39 => some (.lam [.float, .float] .float
      (.floatBin .add (.var 0) (.var 1)))
  | 42 => some (.lam [.float, .float] .float
      (.floatBin .sub (.var 0) (.var 1)))
  | 45 => some (.lam [.float, .float] .float
      (.floatBin .mul (.var 0) (.var 1)))
  | 48 => some (.lam [.float, .float] .float
      (.floatBin .div (.var 0) (.var 1)))
  | _ => none

/- A restricted structural comparison avoids invoking the converter or the
type checker to recognize a primitive's fixed lambda representation. Keep the
selected identity as the outer match: its inversion is substantially smaller
than one match over the identity, result type, and full expression tree. -/
def primitiveBodyMatches (selected : Nat) (result : Ty) (body : Expr) : Bool :=
  match selected with
  | 3 => match result, body with
    | .integer, .add (.var 0) (.var 1) => true
    | _, _ => false
  | 6 => match result, body with
    | .integer, .sub (.var 0) (.var 1) => true
    | _, _ => false
  | 9 => match result, body with
    | .integer, .mul (.var 0) (.var 1) => true
    | _, _ => false
  | 15 => match result, body with
    | .boolean, .le (.var 0) (.var 1) => true
    | _, _ => false
  | 12 => match result, body with
    | .boolean, .ite (.le (.var 1) (.var 0)) (.bool false) (.bool true) => true
    | _, _ => false
  | 18 => match result, body with
    | .boolean, .ite (.le (.var 0) (.var 1)) (.bool false) (.bool true) => true
    | _, _ => false
  | 21 => match result, body with
    | .boolean, .le (.var 1) (.var 0) => true
    | _, _ => false
  | 24 => match result, body with
    | .boolean, .intEq (.var 0) (.var 1) => true
    | _, _ => false
  | 33 => match result, body with
    | .boolean, .ite (.var 0) (.var 1)
        (.ite (.var 1) (.bool false) (.bool true)) => true
    | _, _ => false
  | 36 => match result, body with
    | .boolean, .ite (.var 0) (.bool false) (.bool true) => true
    | _, _ => false
  | 39 => match result, body with
    | .float, .floatBin .add (.var 0) (.var 1) => true
    | _, _ => false
  | 42 => match result, body with
    | .float, .floatBin .sub (.var 0) (.var 1) => true
    | _, _ => false
  | 45 => match result, body with
    | .float, .floatBin .mul (.var 0) (.var 1) => true
    | _, _ => false
  | 48 => match result, body with
    | .float, .floatBin .div (.var 0) (.var 1) => true
    | _, _ => false
  | _ => false

def checkPrimitive (selected : Nat) : Expr → Bool
  | .lam parameters result body =>
    (if selected == 39 || selected == 42 || selected == 45 || selected == 48 then
      decide (parameters = [.float, .float])
     else if selected == 33 then decide (parameters = [.boolean, .boolean])
     else if selected == 36 then decide (parameters = [.boolean])
     else decide (parameters = [.integer, .integer])) &&
      primitiveBodyMatches selected result body
  | _ => false

/-- A successful primitive-lambda check can select only one of the concrete
builtin identities. Keeping this finite inversion lemma separate lets later
decoder proofs branch on the selected identity before expanding the lambda
body shape. -/
theorem checkPrimitive_selected_ids {selected : Nat} {parameters : List Ty}
    {result : Ty} {body : Expr}
    (checked : checkPrimitive selected (.lam parameters result body) = true) :
    selected = 3 ∨ selected = 6 ∨ selected = 9 ∨ selected = 15 ∨
      selected = 12 ∨ selected = 18 ∨ selected = 21 ∨ selected = 24 ∨
      selected = 33 ∨ selected = 36 ∨ selected = 39 ∨ selected = 42 ∨
      selected = 45 ∨ selected = 48 := by
  simp only [checkPrimitive] at checked
  repeat (first | split at checked | simp_all [primitiveBodyMatches])

/-- A successful structural check identifies the exact surface primitive,
including its declared parameter and result types. This is the shape bridge
needed to compare primitive atoms with their decoder output. -/
theorem checkPrimitive_eq_primitive {selected : Nat} {parameters : List Ty}
    {result : Ty} {body : Expr}
    (checked : checkPrimitive selected (.lam parameters result body) = true) :
    primitive selected = some (.lam parameters result body) := by
  rcases checkPrimitive_selected_ids checked with h3 | h6 | h9 | h15 | h12 |
    h18 | h21 | h24 | h33 | h36 | h39 | h42 | h45 | h48
  all_goals subst selected
  all_goals
    simp only [checkPrimitive] at checked
    repeat (first | split at checked | simp_all [primitiveBodyMatches, primitive])

def caseParts (tag : String) : Node → Option (List Node × Node)
  | .list [.list (head :: bindings), body] =>
    if name head = some tag then some (bindings, body) else none
  | _ => none

theorem caseParts_success_inv {tag : String} {node : Node} {bindings : List Node}
    {body : Node} (parsed : caseParts tag node = some (bindings, body)) :
    ∃ head, node = .list [.list (head :: bindings), body] ∧ name head = some tag := by
  cases node with
  | atom atom selected => simp [caseParts] at parsed
  | list children =>
      cases children with
      | nil => simp [caseParts] at parsed
      | cons first rest =>
          cases first with
          | atom atom selected => simp [caseParts] at parsed
          | list inner =>
              cases inner with
              | nil => simp [caseParts] at parsed
              | cons head bindings' =>
                  cases rest with
                  | nil => simp [caseParts] at parsed
                  | cons body rest' =>
                      cases rest' with
                      | nil =>
                          simp only [caseParts] at parsed
                          split at parsed
                          · have pairEq := Option.some.inj parsed
                            rcases pairEq with ⟨rfl, rfl⟩
                            exact ⟨head, rfl, by assumption⟩
                          · contradiction
                      | cons extra rest'' => simp [caseParts] at parsed

theorem caseParts_tag_unique {tag₁ tag₂ : String} {node : Node}
    {bindings₁ bindings₂ : List Node} {body₁ body₂ : Node}
    (parsed₁ : caseParts tag₁ node = some (bindings₁, body₁))
    (parsed₂ : caseParts tag₂ node = some (bindings₂, body₂)) : tag₁ = tag₂ := by
  obtain ⟨head₁, shape₁, tagEq₁⟩ := caseParts_success_inv parsed₁
  obtain ⟨head₂, shape₂, tagEq₂⟩ := caseParts_success_inv parsed₂
  have nodeEq := shape₁.symm.trans shape₂
  injection nodeEq with childrenEq
  injection childrenEq with innerEq bodyEq
  have headsAndBindings : head₁ :: bindings₁ = head₂ :: bindings₂ := by
    injection innerEq
  injection headsAndBindings with headEq bindingsEq
  subst head₂
  exact Option.some.inj (tagEq₁.symm.trans tagEq₂)

def casesParts (empty full : String) (cases : List Node) :
    Option (Node × List Node × Node) := do
  let [a, b] := cases | none
  match caseParts empty a, caseParts full b with
  | some ([], e), some (bindings, f) => pure (e, bindings, f)
  | _, _ =>
    let ([], e) ← caseParts empty b | none
    let (bindings, f) ← caseParts full a
    pure (e, bindings, f)

theorem casesParts_success_inv {emptyTag fullTag : String} {cases : List Node}
    {emptyNode fullNode : Node} {binders : List Node}
    (parsed : casesParts emptyTag fullTag cases = some (emptyNode, binders, fullNode)) :
    ∃ first second, cases = [first, second] ∧
      ((caseParts emptyTag first = some ([], emptyNode) ∧
        caseParts fullTag second = some (binders, fullNode)) ∨
       (caseParts emptyTag second = some ([], emptyNode) ∧
        caseParts fullTag first = some (binders, fullNode))) := by
  cases cases with
  | nil => simp [casesParts] at parsed
  | cons first rest =>
      cases rest with
      | nil => simp [casesParts] at parsed
      | cons second tail =>
          cases tail with
          | cons extra more => simp [casesParts] at parsed
          | nil =>
              simp only [casesParts] at parsed
              refine ⟨first, second, rfl, ?_⟩
              split at parsed
              · have tupleEq := Option.some.inj parsed
                rcases tupleEq with ⟨rfl, rfl, rfl⟩
                exact Or.inl ⟨by assumption, by assumption⟩
              · rcases Option.bind_eq_some.mp parsed with ⟨emptyPair, emptyParsed, rest⟩
                rcases emptyPair with ⟨emptyBindings, parsedEmpty⟩
                cases emptyBindings with
                | cons value tail => simp at rest
                | nil =>
                    rcases Option.bind_eq_some.mp rest with ⟨fullPair, fullParsed, result⟩
                    rcases fullPair with ⟨fullBindings, parsedFull⟩
                    have tupleEq := Option.some.inj result
                    rcases tupleEq with ⟨rfl, rfl, rfl⟩
                    exact Or.inr ⟨by assumption, by assumption⟩

theorem casesParts_list_option_disjoint {cases : List Node}
    {noneNode : Node} {someBinders : List Node} {someBody : Node}
    {nilNode : Node} {consBinders : List Node} {consBody : Node}
    (optionParsed : casesParts "None" "Some" cases =
      some (noneNode, someBinders, someBody))
    (listParsed : casesParts "Nil" "Cons" cases =
      some (nilNode, consBinders, consBody)) : False := by
  obtain ⟨first, second, casesEq, optionOrder⟩ := casesParts_success_inv optionParsed
  obtain ⟨first', second', orderEq, listOrder⟩ := casesParts_success_inv listParsed
  cases casesEq
  cases orderEq
  rcases optionOrder with optionOrder | optionOrder
  · rcases listOrder with listOrder | listOrder
    · have tags := caseParts_tag_unique optionOrder.1 listOrder.1
      have different : "None" ≠ "Nil" := by decide
      exact different tags
    · have tags := caseParts_tag_unique optionOrder.1 listOrder.2
      have different : "None" ≠ "Cons" := by decide
      exact different tags
  · rcases listOrder with listOrder | listOrder
    · have tags := caseParts_tag_unique optionOrder.1 listOrder.2
      have different : "None" ≠ "Cons" := by decide
      exact different tags
    · have tags := caseParts_tag_unique optionOrder.1 listOrder.1
      have different : "None" ≠ "Nil" := by decide
      exact different tags

/-- Shared syntactic classification for special expression list forms. -/
inductive ExprListHead
  | lambda | ifThenElse | letMany | begin | typeApp
  | nil | none | cons | some | matchExpr | application
  deriving DecidableEq

def classifyExprListHead (head : Node) : ExprListHead :=
  match name head with
  | some "lambda" => .lambda
  | some "if" => .ifThenElse
  | some "let" => .letMany
  | some "begin" => .begin
  | some "type-app" => .typeApp
  | some "Nil" => .nil
  | some "None" => .none
  | some "Cons" => .cons
  | some "Some" => .some
  | some "match" => .matchExpr
  | _ => .application

def checkExprListStep
    (check : Bool → List Nat → Node → Expr → Bool)
    (checkMany : List Nat → List Node → List Expr → Bool)
    (fuel : Nat) (headers : List Header) (variables : List String) (locals : List Nat)
    (head : Node) (tail : List Node) (expression : Expr) : Bool :=
  match classifyExprListHead head with
  | .lambda =>
    match tail, expression with
    | [.list params, result, body], .lam types ret output =>
      match readParameters fuel variables params, readType fuel variables result with
      | some parsed, some r => decide (parsed.map Prod.snd = types ∧ r = ret) &&
          check false (parsed.map Prod.fst ++ locals) body output
      | _, _ => false
    | _, _ => false
  | .ifThenElse =>
    match tail, expression with
    | [condition, yes, no], .ite condition' yes' no' =>
      check false locals condition condition' && check false locals yes yes' &&
        check false locals no no'
    | _, _ => false
  | .letMany =>
    match tail, expression with
    | [.list bindings, body], .letMany types values output =>
      match readBindings fuel variables bindings with
      | some (parameters, inputs) =>
        decide (parameters.map Prod.snd = types) && checkMany locals inputs values &&
          check false (parameters.map Prod.fst ++ locals) body output
      | none => false
    | _, _ => false
  | .begin =>
    match tail, expression with
    | first :: rest, .begin first' rest' =>
      check false locals first first' && checkMany locals rest rest'
    | _, _ => false
  | .typeApp =>
    match tail, expression with
    | .atom _ selected :: arguments, .global index types =>
      match headers[index]? with
      | some h => selected == h.identity && !h.variables.isEmpty &&
          decide (readTypes fuel variables arguments = some types) &&
          types.length == h.variables.length
      | none => false
    | _, _ => false
  | .nil =>
    match tail, expression with
    | [t], .nil t' => decide (readType fuel variables t = some t')
    | _, _ => false
  | .none =>
    match tail, expression with
    | [t], .none t' => decide (readType fuel variables t = some t')
    | _, _ => false
  | .cons =>
    match tail, expression with
    | [t, h, ts], .cons t' h' ts' => decide (readType fuel variables t = some t') &&
        check false locals h h' && check false locals ts ts'
    | _, _ => false
  | .some =>
    match tail, expression with
    | [t, value], .some t' value' => decide (readType fuel variables t = some t') &&
        check false locals value value'
    | _, _ => false
  | .matchExpr =>
    match tail, expression with
    | target :: cases, .matchList target' empty' full' =>
      match casesParts "Nil" "Cons" cases with
      | some (empty, [h, t], full) =>
        match binder h, binder t with
        | some h, some t => check false locals target target' &&
            check false locals empty empty' && check false (h :: t :: locals) full full'
        | _, _ => false
      | _ => false
    | target :: cases, .matchOption target' empty' full' =>
      match casesParts "None" "Some" cases with
      | some (empty, [v], full) =>
        match binder v with
        | some v => check false locals target target' && check false locals empty empty' &&
            check false (v :: locals) full full'
        | none => false
      | _ => false
    | _, _ => false
  | .application =>
    match expression with
    | .app function arguments => check true locals head function &&
        checkMany locals tail arguments
    | _ => false

private theorem checkExprListStep_application
    {check : Bool → List Nat → Node → Expr → Bool}
    {checkMany : List Nat → List Node → List Expr → Bool}
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head : Node} {tail : List Node} {function : Expr} {arguments : List Expr}
    (classified : classifyExprListHead head = .application) :
    checkExprListStep check checkMany fuel headers variables locals head tail
      (.app function arguments) =
      (check true locals head function && checkMany locals tail arguments) := by
  simp [checkExprListStep, classified]

private theorem checkExprListStep_some
    {check : Bool → List Nat → Node → Expr → Bool}
    {checkMany : List Nat → List Node → List Expr → Bool}
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head typeNode valueNode : Node} {ty : Ty} {value : Expr}
    (classified : classifyExprListHead head = .some) :
    checkExprListStep check checkMany fuel headers variables locals head
      [typeNode, valueNode] (.some ty value) =
      (decide (readType fuel variables typeNode = some ty) &&
        check false locals valueNode value) := by
  simp [checkExprListStep, classified]

private theorem checkExprListStep_cons
    {check : Bool → List Nat → Node → Expr → Bool}
    {checkMany : List Nat → List Node → List Expr → Bool}
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head typeNode headNode tailNode : Node} {ty : Ty}
    {headValue tailValue : Expr}
    (classified : classifyExprListHead head = .cons) :
    checkExprListStep check checkMany fuel headers variables locals head
      [typeNode, headNode, tailNode] (.cons ty headValue tailValue) =
      (decide (readType fuel variables typeNode = some ty) &&
        check false locals headNode headValue &&
        check false locals tailNode tailValue) := by
  simp [checkExprListStep, classified]

private theorem checkExprListStep_ifThenElse
    {check : Bool → List Nat → Node → Expr → Bool}
    {checkMany : List Nat → List Node → List Expr → Bool}
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head conditionNode yesNode noNode : Node}
    {condition yes no : Expr}
    (classified : classifyExprListHead head = .ifThenElse) :
    checkExprListStep check checkMany fuel headers variables locals head
      [conditionNode, yesNode, noNode] (.ite condition yes no) =
      (check false locals conditionNode condition &&
        check false locals yesNode yes &&
        check false locals noNode no) := by
  simp [checkExprListStep, classified]

private theorem checkExprListStep_begin
    {check : Bool → List Nat → Node → Expr → Bool}
    {checkMany : List Nat → List Node → List Expr → Bool}
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head firstNode : Node} {restNodes : List Node}
    {first : Expr} {rest : List Expr}
    (classified : classifyExprListHead head = .begin) :
    checkExprListStep check checkMany fuel headers variables locals head
      (firstNode :: restNodes) (.begin first rest) =
      (check false locals firstNode first && checkMany locals restNodes rest) := by
  simp [checkExprListStep, classified]

private theorem checkExprListStep_nil
    {check : Bool → List Nat → Node → Expr → Bool}
    {checkMany : List Nat → List Node → List Expr → Bool}
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head typeNode : Node} {ty : Ty}
    (classified : classifyExprListHead head = .nil) :
    checkExprListStep check checkMany fuel headers variables locals head [typeNode]
      (.nil ty) = decide (readType fuel variables typeNode = some ty) := by
  simp [checkExprListStep, classified]

private theorem checkExprListStep_lambda
    {check : Bool → List Nat → Node → Expr → Bool}
    {checkMany : List Nat → List Node → List Expr → Bool}
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head : Node} {params : List Node} {resultNode bodyNode : Node}
    {types : List Ty} {result : Ty} {body : Expr}
    (classified : classifyExprListHead head = .lambda) :
    checkExprListStep check checkMany fuel headers variables locals head
      [.list params, resultNode, bodyNode] (.lam types result body) =
      match readParameters fuel variables params, readType fuel variables resultNode with
      | some parsed, some resultType =>
          decide (parsed.map Prod.snd = types ∧ resultType = result) &&
            check false (parsed.map Prod.fst ++ locals) bodyNode body
      | _, _ => false := by
  simp [checkExprListStep, classified]

private theorem checkExprListStep_none
    {check : Bool → List Nat → Node → Expr → Bool}
    {checkMany : List Nat → List Node → List Expr → Bool}
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head typeNode : Node} {ty : Ty}
    (classified : classifyExprListHead head = .none) :
    checkExprListStep check checkMany fuel headers variables locals head [typeNode]
      (.none ty) = decide (readType fuel variables typeNode = some ty) := by
  simp [checkExprListStep, classified]

mutual
def checkExpr : Nat → List Header → List String → List Nat → Bool → Node → Expr → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, headers, variables, locals, allowInference, node, expression =>
    match node with
    | .atom a selected =>
      match expression with
      | .var index => decide (locals[index]? = some selected)
      | .global index arguments => checkGlobal fuel headers allowInference selected index arguments
      | .int n => selected == 0 && Lexical.integerLiteral a.name.toList && a.name.toInt? == some n
      | .float x => selected == 0 && Lexical.readFloatLiteral a.name == some x
      | .string value => selected == 0 && Lexical.readStringLiteral a.name == some value
      | .character value => selected == 0 && Lexical.readCharacterLiteral a.name == some value
      | .bool b => selected == 0 && a.name == (if b then "true" else "false")
      | .unit => selected == 0 && a.name == "unit"
      | e => checkPrimitive selected e
    | .list (head :: tail) =>
      checkExprListStep
        (fun inference currentLocals child childExpr =>
          checkExpr fuel headers variables currentLocals inference child childExpr)
        (fun currentLocals children childExprs =>
          checkExprs fuel headers variables currentLocals children childExprs)
        fuel headers variables locals head tail expression
    | .list [] => false

def checkExprs : Nat → List Header → List String → List Nat → List Node → List Expr → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, headers, variables, locals, inputs, outputs =>
    match inputs, outputs with
    | [], [] => true
    | input :: inputs, output :: outputs =>
      checkExpr fuel headers variables locals false input output &&
        checkExprs fuel headers variables locals inputs outputs
    | _, _ => false

end

private theorem checkExpr_list_step
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head : Node} {tail : List Node} {expression : Expr} :
    checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: tail)) expression =
      checkExprListStep
        (fun inference currentLocals child childExpr =>
          checkExpr fuel headers variables currentLocals inference child childExpr)
        (fun currentLocals children childExprs =>
          checkExprs fuel headers variables currentLocals children childExprs)
        fuel headers variables locals head tail expression := by
  rfl

/-- A successful integer-atom check exposes the selected identity, lexical
classification, and parsed integer. These are the exact facts needed to
connect the checker branch to the ordered named decoder. -/
theorem checkExpr_atom_int_inv
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Int}
    (accepted : checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.int value) = true) :
    selected = 0 ∧ Lexical.integerLiteral atom.name.toList = true ∧
      atom.name.toInt? = some value := by
  change (selected == 0 && Lexical.integerLiteral atom.name.toList &&
    atom.name.toInt? == some value) = true at accepted
  have joined : (selected == 0 && Lexical.integerLiteral atom.name.toList) = true ∧
      (atom.name.toInt? == some value) = true := by
    simpa only [Bool.and_eq_true] using accepted
  have firstParts : (selected == 0) = true ∧
      Lexical.integerLiteral atom.name.toList = true := by
    simpa only [Bool.and_eq_true] using joined.1
  have parts : (selected == 0) = true ∧ Lexical.integerLiteral atom.name.toList = true ∧
      (atom.name.toInt? == some value) = true := ⟨firstParts.1, firstParts.2, joined.2⟩
  rcases parts with ⟨selectedZero, lexical, parsed⟩
  have selectedEq : selected = 0 := by
    exact (beq_iff_eq selected 0).mp selectedZero
  have parsedEq : atom.name.toInt? = some value := by
    exact (beq_iff_eq atom.name.toInt? (some value)).mp parsed
  exact ⟨selectedEq, lexical, parsedEq⟩

/-- A successful integer-expression check can only be represented by an
annotated atom; list dispatch has no integer-literal branch. -/
theorem checkExpr_int_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {value : Int}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.int value) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.int value) = true := by
  cases node with
  | atom atom selected => exact ⟨atom, selected, rfl, accepted⟩
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases classified : classifyExprListHead head <;>
            simp [checkExpr, checkExprListStep, classified] at accepted

/-- A successful float-atom check exposes the selected identity and parsed
float value used by the named decoder. -/
theorem checkExpr_atom_float_inv
    {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Float}
    (accepted : checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.float value) = true) :
    selected = 0 ∧ (Lexical.readFloatLiteral atom.name == some value) = true := by
  change (selected == 0 && Lexical.readFloatLiteral atom.name == some value) = true at accepted
  have parts : (selected == 0) = true ∧
      (Lexical.readFloatLiteral atom.name == some value) = true := by
    simpa only [Bool.and_eq_true] using accepted
  have selectedEq : selected = 0 := (beq_iff_eq selected 0).mp parts.1
  exact ⟨selectedEq, parts.2⟩

/-- A successful float-expression check for an arbitrary node recovers an
annotated atom; list dispatch has no float-literal constructor. -/
theorem checkExpr_float_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {value : Float}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.float value) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.float value) = true := by
  cases node with
  | atom atom selected => exact ⟨atom, selected, rfl, accepted⟩
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases classified : classifyExprListHead head <;>
            simp [checkExpr, checkExprListStep, classified] at accepted

/-- A successful string-expression check for an arbitrary node recovers an
annotated atom. -/
theorem checkExpr_string_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {value : String}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.string value) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.string value) = true := by
  cases node with
  | atom atom selected => exact ⟨atom, selected, rfl, accepted⟩
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases classified : classifyExprListHead head <;>
            simp [checkExpr, checkExprListStep, classified] at accepted

/-- A successful character-expression check for an arbitrary node recovers
an annotated atom. -/
theorem checkExpr_character_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {value : Char}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.character value) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.character value) = true := by
  cases node with
  | atom atom selected => exact ⟨atom, selected, rfl, accepted⟩
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases classified : classifyExprListHead head <;>
            simp [checkExpr, checkExprListStep, classified] at accepted

/-- A successful boolean-expression check for an arbitrary node recovers an
annotated atom with the exact keyword spelling. -/
theorem checkExpr_bool_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {value : Bool}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.bool value) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.bool value) = true := by
  cases node with
  | atom atom selected => exact ⟨atom, selected, rfl, accepted⟩
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases classified : classifyExprListHead head <;>
            simp [checkExpr, checkExprListStep, classified] at accepted

/-- A successful unit-expression check for an arbitrary node recovers an
annotated atom with the reserved unit spelling. -/
theorem checkExpr_unit_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node .unit = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) .unit = true := by
  cases node with
  | atom atom selected => exact ⟨atom, selected, rfl, accepted⟩
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases classified : classifyExprListHead head <;>
            simp [checkExpr, checkExprListStep, classified] at accepted

/-- A successful local-variable check for an arbitrary node recovers the
annotated atom carrying the selected local identity. -/
theorem checkExpr_variable_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {index : Nat}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.var index) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.var index) = true := by
  cases node with
  | atom atom selected => exact ⟨atom, selected, rfl, accepted⟩
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases classified : classifyExprListHead head <;>
            simp [checkExpr, checkExprListStep, classified] at accepted


/-- The generic application branch of the typed source checker splits into
its function and argument-list checks. -/
theorem checkExpr_list_application
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head : Node} {tail : List Node}
    {function : Expr} {arguments : List Expr}
    (classified : classifyExprListHead head = .application) :
    checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: tail)) (.app function arguments) =
      (checkExpr fuel headers variables locals true head function &&
        checkExprs fuel headers variables locals tail arguments) := by
  rw [checkExpr_list_step, checkExprListStep_application classified]

theorem checkExpr_list_application_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head : Node} {tail : List Node}
    {function : Expr} {arguments : List Expr}
    (classified : classifyExprListHead head = .application)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: tail)) (.app function arguments) = true) :
    checkExpr fuel headers variables locals true head function = true ∧
      checkExprs fuel headers variables locals tail arguments = true := by
  rw [checkExpr_list_application classified] at accepted
  simpa only [Bool.and_eq_true] using accepted

/-- A successful explicit type-application check exposes its function atom,
header lookup, and the remaining polymorphic-arity/type-argument condition.
The final Boolean is kept intact so callers can project only the metadata they
need without duplicating the dispatcher's conjunction layout. -/
theorem checkExpr_list_typeApp_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {head functionNode : Node} {arguments : List Node}
    {index : Nat} {types : List Ty}
    (accepted : checkExpr (fuel + 1) headers variables locals false
      (.list (head :: functionNode :: arguments)) (.global index types) = true) :
    classifyExprListHead head = .typeApp ∧
      ∃ atom selected header,
        functionNode = .atom atom selected ∧
        headers[index]? = some header ∧
        (selected == header.identity && !header.variables.isEmpty &&
          decide (readTypes fuel variables arguments = some types) &&
          types.length == header.variables.length) = true := by
  have classified : classifyExprListHead head = .typeApp := by
    cases tag : classifyExprListHead head <;>
      simp [checkExpr_list_step, checkExprListStep, tag] at accepted <;> rfl
  rw [checkExpr_list_step] at accepted
  simp only [checkExprListStep, classified] at accepted
  cases functionNode with
  | atom atom selected =>
      cases headerLookup : headers[index]? with
      | none => simp [headerLookup] at accepted
      | some header =>
          simp only [headerLookup] at accepted
          exact ⟨classified, atom, selected, header, rfl, rfl, accepted⟩
  | list nodes => simp at accepted

/-- A successful typed `.some` check exposes both its type annotation match
and its recursively checked value child. -/
theorem checkExpr_list_some_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head typeNode valueNode : Node} {ty : Ty} {value : Expr}
    (classified : classifyExprListHead head = .some)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [typeNode, valueNode])) (.some ty value) = true) :
    readType fuel variables typeNode = some ty ∧
      checkExpr fuel headers variables locals false valueNode value = true := by
  rw [checkExpr_list_step, checkExprListStep_some classified] at accepted
  have parts : decide (readType fuel variables typeNode = some ty) = true ∧
      checkExpr fuel headers variables locals false valueNode value = true := by
    simpa only [Bool.and_eq_true] using accepted
  exact ⟨of_decide_eq_true parts.1, parts.2⟩

/-- A successful `.some` check fixes the syntactic head tag. This form is
useful to generic structural proofs that do not receive the classifier result
as an explicit argument. -/
theorem checkExpr_list_some_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head typeNode valueNode : Node} {ty : Ty} {value : Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [typeNode, valueNode])) (.some ty value) = true) :
    classifyExprListHead head = .some := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at accepted <;>
    rfl

/-- Recover the exact source node shape for a successful `.some` check when
the caller only knows the outer node. -/
theorem checkExpr_some_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {ty : Ty} {value : Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.some ty value) = true) :
    ∃ head typeNode valueNode,
      node = .list (head :: [typeNode, valueNode]) ∧
      classifyExprListHead head = .some ∧
      readType fuel variables typeNode = some ty ∧
      checkExpr fuel headers variables locals false valueNode value = true := by
  cases node with
  | atom atom selected => simp [checkExpr, checkPrimitive] at accepted
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases tail with
          | nil =>
              cases classified : classifyExprListHead head <;>
                simp [checkExpr, checkExprListStep, classified] at accepted
          | cons typeNode tail =>
              cases tail with
              | nil =>
                  cases classified : classifyExprListHead head <;>
                    simp [checkExpr, checkExprListStep, classified] at accepted
              | cons valueNode rest =>
                  cases rest with
                  | nil =>
                      have classified := checkExpr_list_some_classified accepted
                      obtain ⟨typeRead, valueChecked⟩ :=
                        checkExpr_list_some_inv classified accepted
                      exact ⟨head, typeNode, valueNode, rfl, classified,
                        typeRead, valueChecked⟩
                  | cons extra rest =>
                      cases classified : classifyExprListHead head <;>
                        simp [checkExpr, checkExprListStep, classified] at accepted

/-- Recover the exact source node shape for a successful conditional check
when the caller only knows the outer node. -/
theorem checkExpr_ifThenElse_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {condition yes no : Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.ite condition yes no) = true) :
    ∃ head conditionNode yesNode noNode,
      node = .list (head :: [conditionNode, yesNode, noNode]) ∧
      classifyExprListHead head = .ifThenElse ∧
      checkExpr fuel headers variables locals false conditionNode condition = true ∧
      checkExpr fuel headers variables locals false yesNode yes = true ∧
      checkExpr fuel headers variables locals false noNode no = true := by
  cases node with
  | atom atom selected => simp [checkExpr, checkPrimitive] at accepted
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases tail with
          | nil =>
              cases classified : classifyExprListHead head <;>
                simp [checkExpr, checkExprListStep, classified] at accepted
          | cons conditionNode tail =>
              cases tail with
              | nil =>
                  cases classified : classifyExprListHead head <;>
                    simp [checkExpr, checkExprListStep, classified] at accepted
              | cons yesNode rest =>
                  cases rest with
                  | nil =>
                      cases classified : classifyExprListHead head <;>
                        simp [checkExpr, checkExprListStep, classified] at accepted
                  | cons noNode rest =>
                      cases rest with
                      | nil =>
                          have classified : classifyExprListHead head = .ifThenElse := by
                            cases h : classifyExprListHead head <;>
                              simp [checkExpr, checkExprListStep, h] at accepted <;> rfl
                          rw [checkExpr_list_step] at accepted
                          rw [checkExprListStep_ifThenElse classified] at accepted
                          simp only [Bool.and_eq_true] at accepted
                          exact ⟨head, conditionNode, yesNode, noNode, rfl, classified,
                            accepted.1.1, accepted.1.2, accepted.2⟩
                      | cons extra rest =>
                          cases classified : classifyExprListHead head <;>
                            simp [checkExpr, checkExprListStep, classified] at accepted

/-- Recover the application head and argument nodes from any outer node
accepted by the typed checker. Applications admit any finite tail length. -/
theorem checkExpr_application_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {function : Expr} {arguments : List Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.app function arguments) = true) :
    ∃ head tail,
      node = .list (head :: tail) ∧
      classifyExprListHead head = .application ∧
      checkExpr fuel headers variables locals true head function = true ∧
      checkExprs fuel headers variables locals tail arguments = true := by
  cases node with
  | atom atom selected => simp [checkExpr, checkPrimitive] at accepted
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          have classified : classifyExprListHead head = .application := by
            cases h : classifyExprListHead head <;>
              simp [checkExpr, checkExprListStep, h] at accepted <;> rfl
          rw [checkExpr_list_step,
            checkExprListStep_application classified] at accepted
          simp only [Bool.and_eq_true] at accepted
          exact ⟨head, tail, rfl, classified, accepted.1, accepted.2⟩

/-- Recover a typed `Cons` annotation and its two value children from a
successful check on an arbitrary outer node. -/
theorem checkExpr_cons_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {ty : Ty} {headValue tailValue : Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.cons ty headValue tailValue) = true) :
    ∃ head typeNode headNode tailNode,
      node = .list (head :: [typeNode, headNode, tailNode]) ∧
      classifyExprListHead head = .cons ∧
      readType fuel variables typeNode = some ty ∧
      checkExpr fuel headers variables locals false headNode headValue = true ∧
      checkExpr fuel headers variables locals false tailNode tailValue = true := by
  cases node with
  | atom atom selected => simp [checkExpr, checkPrimitive] at accepted
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases tail with
          | nil => cases classified : classifyExprListHead head <;>
              simp [checkExpr, checkExprListStep, classified] at accepted
          | cons typeNode tail =>
              cases tail with
              | nil => cases classified : classifyExprListHead head <;>
                  simp [checkExpr, checkExprListStep, classified] at accepted
              | cons headNode tail =>
                  cases tail with
                  | nil => cases classified : classifyExprListHead head <;>
                      simp [checkExpr, checkExprListStep, classified] at accepted
                  | cons tailNode rest =>
                      cases rest with
                      | nil =>
                          have classified : classifyExprListHead head = .cons := by
                            cases h : classifyExprListHead head <;>
                              simp [checkExpr, checkExprListStep, h] at accepted <;> rfl
                          rw [checkExpr_list_step] at accepted
                          rw [checkExprListStep_cons classified] at accepted
                          simp only [Bool.and_eq_true] at accepted
                          exact ⟨head, typeNode, headNode, tailNode, rfl, classified,
                            of_decide_eq_true accepted.1.1, accepted.1.2, accepted.2⟩
                      | cons extra rest =>
                          cases classified : classifyExprListHead head <;>
                            simp [checkExpr, checkExprListStep, classified] at accepted

/-- Recover the first expression and remaining child list for a successful
typed `begin` check on an arbitrary outer node. -/
theorem checkExpr_begin_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {first : Expr} {rest : List Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.begin first rest) = true) :
    ∃ head firstNode restNodes,
      node = .list (head :: firstNode :: restNodes) ∧
      classifyExprListHead head = .begin ∧
      checkExpr fuel headers variables locals false firstNode first = true ∧
      checkExprs fuel headers variables locals restNodes rest = true := by
  cases node with
  | atom atom selected => simp [checkExpr, checkPrimitive] at accepted
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases tail with
          | nil => cases classified : classifyExprListHead head <;>
              simp [checkExpr, checkExprListStep, classified] at accepted
          | cons firstNode restNodes =>
              have classified : classifyExprListHead head = .begin := by
                cases h : classifyExprListHead head <;>
                  simp [checkExpr, checkExprListStep, h] at accepted <;> rfl
              rw [checkExpr_list_step] at accepted
              rw [checkExprListStep_begin classified] at accepted
              simp only [Bool.and_eq_true] at accepted
              exact ⟨head, firstNode, restNodes, rfl, classified,
                accepted.1, accepted.2⟩

/-- Recover a typed `Nil` annotation from any node accepted by the checker. -/
theorem checkExpr_nil_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {ty : Ty}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.nil ty) = true) :
    ∃ head typeNode,
      node = .list [head, typeNode] ∧
      classifyExprListHead head = .nil ∧ readType fuel variables typeNode = some ty := by
  cases node with
  | atom atom selected => simp [checkExpr, checkPrimitive] at accepted
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases tail with
          | nil => cases classified : classifyExprListHead head <;>
              simp [checkExpr, checkExprListStep, classified] at accepted
          | cons typeNode rest =>
              cases rest with
              | nil =>
                  have classified : classifyExprListHead head = .nil := by
                    cases h : classifyExprListHead head <;>
                      simp [checkExpr, checkExprListStep, h] at accepted <;> rfl
                  rw [checkExpr_list_step] at accepted
                  rw [checkExprListStep_nil classified] at accepted
                  exact ⟨head, typeNode, rfl, classified, of_decide_eq_true accepted⟩
              | cons extra rest =>
                  cases classified : classifyExprListHead head <;>
                    simp [checkExpr, checkExprListStep, classified] at accepted

/-- Recover a typed `None` annotation from any node accepted by the checker. -/
theorem checkExpr_none_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {ty : Ty}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.none ty) = true) :
    ∃ head typeNode,
      node = .list [head, typeNode] ∧
      classifyExprListHead head = .none ∧ readType fuel variables typeNode = some ty := by
  cases node with
  | atom atom selected => simp [checkExpr, checkPrimitive] at accepted
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases tail with
          | nil => cases classified : classifyExprListHead head <;>
              simp [checkExpr, checkExprListStep, classified] at accepted
          | cons typeNode rest =>
              cases rest with
              | nil =>
                  have classified : classifyExprListHead head = .none := by
                    cases h : classifyExprListHead head <;>
                      simp [checkExpr, checkExprListStep, h] at accepted <;> rfl
                  rw [checkExpr_list_step] at accepted
                  rw [checkExprListStep_none classified] at accepted
                  exact ⟨head, typeNode, rfl, classified, of_decide_eq_true accepted⟩
              | cons extra rest =>
                  cases classified : classifyExprListHead head <;>
                    simp [checkExpr, checkExprListStep, classified] at accepted

/-- Successful source checks determine the list-form dispatcher tag. These
inversions let structural checker/lowering proofs dispatch without carrying a
separate syntactic classification premise. -/
theorem checkExpr_list_application_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head : Node} {tail : List Node}
    {function : Expr} {arguments : List Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: tail)) (.app function arguments) = true) :
    classifyExprListHead head = .application := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at accepted <;> rfl

theorem checkExpr_list_ifThenElse_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head conditionNode yesNode noNode : Node}
    {condition yes no : Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [conditionNode, yesNode, noNode])) (.ite condition yes no) = true) :
    classifyExprListHead head = .ifThenElse := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at accepted <;> rfl

theorem checkExpr_list_cons_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head typeNode headNode tailNode : Node} {ty : Ty}
    {headValue tailValue : Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [typeNode, headNode, tailNode]))
      (.cons ty headValue tailValue) = true) :
    classifyExprListHead head = .cons := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at accepted <;> rfl

theorem checkExpr_list_begin_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head firstNode : Node} {restNodes : List Node}
    {first : Expr} {rest : List Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: firstNode :: restNodes)) (.begin first rest) = true) :
    classifyExprListHead head = .begin := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at accepted <;> rfl

theorem checkExpr_list_lambda_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head : Node} {params : List Node}
    {resultNode bodyNode : Node} {types : List Ty} {result : Ty} {body : Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [.list params, resultNode, bodyNode]))
      (.lam types result body) = true) :
    classifyExprListHead head = .lambda := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at accepted <;> rfl

theorem checkExpr_list_letMany_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head bodyNode : Node} {bindings : List Node}
    {types : List Ty} {values : List Expr} {body : Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body) = true) :
    classifyExprListHead head = .letMany := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at accepted <;> rfl

theorem checkExpr_list_match_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head targetNode : Node} {cases : List Node}
    {target empty full : Expr}
    (acceptedList : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: targetNode :: cases)) (.matchList target empty full) = true) :
    classifyExprListHead head = .matchExpr := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at acceptedList <;> rfl

theorem checkExpr_optionMatch_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head targetNode : Node} {cases : List Node}
    {target empty full : Expr}
    (acceptedOption : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: targetNode :: cases)) (.matchOption target empty full) = true) :
    classifyExprListHead head = .matchExpr := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at acceptedOption <;> rfl

theorem checkExpr_list_nil_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head typeNode : Node} {ty : Ty}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [typeNode])) (.nil ty) = true) :
    classifyExprListHead head = .nil := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at accepted <;> rfl

theorem checkExpr_list_none_classified
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head typeNode : Node} {ty : Ty}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [typeNode])) (.none ty) = true) :
    classifyExprListHead head = .none := by
  cases classified : classifyExprListHead head <;>
    simp [checkExpr_list_step, checkExprListStep, classified] at accepted <;> rfl

/-- A successful typed `.cons` check exposes its type annotation match and
both recursively checked value children. -/
theorem checkExpr_list_cons_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head typeNode headNode tailNode : Node} {ty : Ty}
    {headValue tailValue : Expr}
    (classified : classifyExprListHead head = .cons)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [typeNode, headNode, tailNode]))
      (.cons ty headValue tailValue) = true) :
    readType fuel variables typeNode = some ty ∧
      checkExpr fuel headers variables locals false headNode headValue = true ∧
      checkExpr fuel headers variables locals false tailNode tailValue = true := by
  rw [checkExpr_list_step, checkExprListStep_cons classified] at accepted
  simp only [Bool.and_eq_true] at accepted
  exact ⟨of_decide_eq_true accepted.1.1, accepted.1.2, accepted.2⟩

/-- A successful conditional check exposes the condition and both branches. -/
theorem checkExpr_list_ifThenElse_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head conditionNode yesNode noNode : Node}
    {condition yes no : Expr}
    (classified : classifyExprListHead head = .ifThenElse)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [conditionNode, yesNode, noNode])) (.ite condition yes no) = true) :
    checkExpr fuel headers variables locals false conditionNode condition = true ∧
      checkExpr fuel headers variables locals false yesNode yes = true ∧
      checkExpr fuel headers variables locals false noNode no = true := by
  rw [checkExpr_list_step, checkExprListStep_ifThenElse classified] at accepted
  simp only [Bool.and_eq_true] at accepted
  exact ⟨accepted.1.1, accepted.1.2, accepted.2⟩

/-- A successful typed `begin` check exposes its first child and the checked
remaining expression list. -/
theorem checkExpr_list_begin_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head firstNode : Node} {restNodes : List Node}
    {first : Expr} {rest : List Expr}
    (classified : classifyExprListHead head = .begin)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: firstNode :: restNodes)) (.begin first rest) = true) :
    checkExpr fuel headers variables locals false firstNode first = true ∧
      checkExprs fuel headers variables locals restNodes rest = true := by
  rw [checkExpr_list_step, checkExprListStep_begin classified] at accepted
  simpa only [Bool.and_eq_true] using accepted

/-- A successful typed `Nil` check exposes its type annotation read. -/
theorem checkExpr_list_nil_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head typeNode : Node} {ty : Ty}
    (classified : classifyExprListHead head = .nil)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [typeNode])) (.nil ty) = true) :
    readType fuel variables typeNode = some ty := by
  rw [checkExpr_list_step, checkExprListStep_nil classified] at accepted
  exact of_decide_eq_true accepted

/-- A successful typed `None` check exposes its type annotation read. -/
theorem checkExpr_list_none_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head typeNode : Node} {ty : Ty}
    (classified : classifyExprListHead head = .none)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [typeNode])) (.none ty) = true) :
    readType fuel variables typeNode = some ty := by
  rw [checkExpr_list_step, checkExprListStep_none classified] at accepted
  exact of_decide_eq_true accepted

/-- A successful typed lambda check returns the parsed binders and type
equalities together with the body check under those binder identities. -/
theorem checkExpr_list_lambda_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head : Node} {params : List Node}
    {resultNode bodyNode : Node} {types : List Ty} {result : Ty} {body : Expr}
    (classified : classifyExprListHead head = .lambda)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [.list params, resultNode, bodyNode]))
      (.lam types result body) = true) :
    ∃ parsed, readParameters fuel variables params = some parsed ∧
      readType fuel variables resultNode = some result ∧
      parsed.map Prod.snd = types ∧
      checkExpr fuel headers variables (parsed.map Prod.fst ++ locals) false
        bodyNode body = true := by
  rw [checkExpr_list_step] at accepted
  simp only [checkExprListStep, classified] at accepted
  cases parsed : readParameters fuel variables params with
  | none => simp [parsed] at accepted
  | some parameters =>
      cases resultType : readType fuel variables resultNode with
      | none => simp [parsed, resultType] at accepted
      | some actualResult =>
          simp [parsed, resultType] at accepted
          have metadata : parameters.map Prod.snd = types ∧ actualResult = result :=
            accepted.1
          have bodyChecked := accepted.2
          have resultEq : actualResult = result := metadata.2
          subst actualResult
          exact ⟨parameters, rfl, rfl, metadata.1, bodyChecked⟩

/-- Recover a lambda's exact source shape and binder environment from a
successful check on an arbitrary outer node. -/
theorem checkExpr_lambda_shape
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {node : Node} {types : List Ty} {result : Ty} {body : Expr}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.lam types result body) = true) :
    (∃ atom selected, node = .atom atom selected ∧
      checkPrimitive selected (.lam types result body) = true) ∨
    (∃ head params resultNode bodyNode parsed,
      node = .list (head :: [.list params, resultNode, bodyNode]) ∧
      classifyExprListHead head = .lambda ∧
      readParameters fuel variables params = some parsed ∧
      readType fuel variables resultNode = some result ∧
      parsed.map Prod.snd = types ∧
      checkExpr fuel headers variables (parsed.map Prod.fst ++ locals) false
        bodyNode body = true) := by
  cases node with
  | atom atom selected => exact Or.inl ⟨atom, selected, rfl, accepted⟩
  | list nodes =>
      cases nodes with
      | nil => simp [checkExpr] at accepted
      | cons head tail =>
          cases tail with
          | nil => cases classified : classifyExprListHead head <;>
              simp [checkExpr, checkExprListStep, classified] at accepted
          | cons paramsNode tail =>
              cases paramsNode with
              | atom atom selected =>
                  cases classified : classifyExprListHead head <;>
                    simp [checkExpr, checkExprListStep, classified] at accepted
              | list params =>
                  cases tail with
                  | nil => cases classified : classifyExprListHead head <;>
                      simp [checkExpr, checkExprListStep, classified] at accepted
                  | cons resultNode tail =>
                      cases tail with
                      | nil => cases classified : classifyExprListHead head <;>
                          simp [checkExpr, checkExprListStep, classified] at accepted
                      | cons bodyNode rest =>
                          cases rest with
                          | nil =>
                              have classified : classifyExprListHead head = .lambda := by
                                cases h : classifyExprListHead head <;>
                                  simp [checkExpr, checkExprListStep, h] at accepted <;> rfl
                              have shapeAccepted : checkExpr (fuel + 1) headers variables locals
                                  allowInference
                                  (.list (head :: [.list params, resultNode, bodyNode]))
                                  (.lam types result body) = true := by
                                simpa using accepted
                              obtain ⟨parsed, parsedRead, resultRead, parsedTypes, bodyChecked⟩ :=
                                checkExpr_list_lambda_inv classified shapeAccepted
                              exact Or.inr ⟨head, params, resultNode, bodyNode, parsed,
                                rfl, classified, parsedRead, resultRead, parsedTypes, bodyChecked⟩
                          | cons extra rest =>
                              cases classified : classifyExprListHead head <;>
                                simp [checkExpr, checkExprListStep, classified] at accepted

/-- A successful typed parallel-let check exposes the parsed binders,
initializer checks in the outer context, and body check under the binders. -/
theorem checkExpr_list_letMany_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head bodyNode : Node} {bindings : List Node}
    {types : List Ty} {values : List Expr} {body : Expr}
    (classified : classifyExprListHead head = .letMany)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: [.list bindings, bodyNode])) (.letMany types values body) = true) :
    ∃ parsed inputs, readBindings fuel variables bindings = some (parsed, inputs) ∧
      parsed.map Prod.snd = types ∧
      checkExprs fuel headers variables locals inputs values = true ∧
      checkExpr fuel headers variables (parsed.map Prod.fst ++ locals) false
        bodyNode body = true := by
  rw [checkExpr_list_step] at accepted
  simp only [checkExprListStep, classified] at accepted
  cases parsed : readBindings fuel variables bindings with
  | none => simp [parsed] at accepted
  | some parsedPair =>
      rcases parsedPair with ⟨parameters, inputs⟩
      simp [parsed] at accepted
      rcases accepted with ⟨⟨typesMatch, valuesChecked⟩, bodyChecked⟩
      have metadata : parameters.map Prod.snd = types := typesMatch
      exact ⟨parameters, inputs, rfl, metadata, valuesChecked, bodyChecked⟩

/-- A successful typed list match check exposes its source case nodes, both
binder identities, and all three checks at their respective scopes. -/
theorem checkExpr_list_matchList_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head targetNode : Node} {cases : List Node}
    {target empty full : Expr}
    (classified : classifyExprListHead head = .matchExpr)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: targetNode :: cases)) (.matchList target empty full) = true) :
    ∃ emptyNode headNode tailNode fullNode headId tailId,
      casesParts "Nil" "Cons" cases = some (emptyNode, [headNode, tailNode], fullNode) ∧
      binder headNode = some headId ∧ binder tailNode = some tailId ∧
      checkExpr fuel headers variables locals false targetNode target = true ∧
      checkExpr fuel headers variables locals false emptyNode empty = true ∧
      checkExpr fuel headers variables (headId :: tailId :: locals) false fullNode full = true := by
  rw [checkExpr_list_step] at accepted
  simp only [checkExprListStep, classified] at accepted
  cases parsedCases : casesParts "Nil" "Cons" cases with
  | none => simp [parsedCases] at accepted
  | some parsed =>
      rcases parsed with ⟨emptyNode, binders, fullNode⟩
      cases binders with
      | nil => simp [parsedCases] at accepted
      | cons headNode rest =>
          cases rest with
          | nil => simp [parsedCases] at accepted
          | cons tailNode extra =>
              cases extra with
              | cons extraNode extraTail => simp [parsedCases] at accepted
              | nil =>
                  cases headParsed : binder headNode with
                  | none => simp [parsedCases, headParsed] at accepted
                  | some headId =>
                      cases tailParsed : binder tailNode with
                      | none => simp [parsedCases, headParsed, tailParsed] at accepted
                      | some tailId =>
                          simp [parsedCases, headParsed, tailParsed] at accepted
                          rcases accepted with ⟨⟨targetChecked, emptyChecked⟩, fullChecked⟩
                          exact ⟨emptyNode, headNode, tailNode, fullNode, headId, tailId,
                            by simpa [parsedCases] using parsedCases,
                            headParsed, tailParsed, targetChecked, emptyChecked, fullChecked⟩

/-- A successful typed option match check exposes its source case nodes, the
present-case binder identity, and all child checks at their respective scopes. -/
theorem checkExpr_list_matchOption_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {allowInference : Bool} {head targetNode : Node} {cases : List Node}
    {target empty full : Expr}
    (classified : classifyExprListHead head = .matchExpr)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: targetNode :: cases)) (.matchOption target empty full) = true) :
    ∃ emptyNode valueNode fullNode valueId,
      casesParts "None" "Some" cases = some (emptyNode, [valueNode], fullNode) ∧
      binder valueNode = some valueId ∧
      checkExpr fuel headers variables locals false targetNode target = true ∧
      checkExpr fuel headers variables locals false emptyNode empty = true ∧
      checkExpr fuel headers variables (valueId :: locals) false fullNode full = true := by
  rw [checkExpr_list_step] at accepted
  simp only [checkExprListStep, classified] at accepted
  cases parsedCases : casesParts "None" "Some" cases with
  | none => simp [parsedCases] at accepted
  | some parsed =>
      rcases parsed with ⟨emptyNode, binders, fullNode⟩
      cases binders with
      | nil => simp [parsedCases] at accepted
      | cons valueNode rest =>
          cases rest with
          | cons extra extraTail => simp [parsedCases] at accepted
          | nil =>
              cases valueParsed : binder valueNode with
              | none => simp [parsedCases, valueParsed] at accepted
              | some valueId =>
                  simp [parsedCases, valueParsed] at accepted
                  rcases accepted with ⟨⟨targetChecked, emptyChecked⟩, fullChecked⟩
                  exact ⟨emptyNode, valueNode, fullNode, valueId,
                    by simpa [parsedCases] using parsedCases,
                    valueParsed, targetChecked, emptyChecked, fullChecked⟩

/-- A successful nonempty typed-source check splits into accepted head and
tail checks at the recursive fuel. -/
theorem checkExprs_cons_inv
    {fuel : Nat} {headers : List Header} {variables : List String} {locals : List Nat}
    {node : Node} {nodes : List Node} {expression : Expr} {expressions : List Expr}
    (accepted : checkExprs (fuel + 1) headers variables locals
      (node :: nodes) (expression :: expressions) = true) :
    checkExpr fuel headers variables locals false node expression = true ∧
      checkExprs fuel headers variables locals nodes expressions = true := by
  change (checkExpr fuel headers variables locals false node expression &&
    checkExprs fuel headers variables locals nodes expressions) = true at accepted
  cases headChecked : checkExpr fuel headers variables locals false node expression with
  | false => simp [headChecked] at accepted
  | true =>
      cases tailChecked : checkExprs fuel headers variables locals nodes expressions with
      | false => simp [headChecked, tailChecked] at accepted
      | true => exact ⟨rfl, rfl⟩

def signatureMatches (header : Header) (signature : Signature) : Bool :=
  decide (header.variables.length = signature.typeArity ∧
    header.parameters.map Prod.snd = signature.parameters ∧ header.result = signature.result)

def checkFunctions (fuel : Nat) (all : List Header) :
    List Header → List Signature → List Expr → Bool
  | [], [], [] => true
  | h :: hs, s :: ss, body :: bodies =>
    signatureMatches h s && checkExpr fuel all h.variables (h.parameters.map Prod.fst) false h.body body &&
      checkFunctions fuel all hs ss bodies
  | _, _, _ => false

/-- Every position in three aligned function tables has a successful body
check, and the tables have the same shape. -/
def FunctionBodiesChecked (fuel : Nat) (all : List Header) :
    List Header → List Signature → List Expr → Prop
  | [], [], [] => True
  | header :: headers, _ :: signatures, body :: bodies =>
      checkExpr fuel all header.variables (header.parameters.map Prod.fst)
        false header.body body = true ∧
        FunctionBodiesChecked fuel all headers signatures bodies
  | _, _, _ => False

/-- Whole-function acceptance yields reusable checked-body evidence for every
function, preserving the checker’s header/signature/body alignment. -/
theorem checkFunctions_bodies_checked (fuel : Nat) (all : List Header)
    (headers : List Header) (signatures : List Signature) (bodies : List Expr)
    (accepted : checkFunctions fuel all headers signatures bodies = true) :
    FunctionBodiesChecked fuel all headers signatures bodies := by
  induction headers generalizing signatures bodies with
  | nil =>
      cases signatures <;> cases bodies <;>
        simp [checkFunctions, FunctionBodiesChecked] at accepted ⊢
  | cons header headers ih =>
      cases signatures with
      | nil => simp [checkFunctions, FunctionBodiesChecked] at accepted
      | cons signature signatures =>
          cases bodies with
          | nil => simp [checkFunctions, FunctionBodiesChecked] at accepted
          | cons body bodies =>
              simp only [checkFunctions, Bool.and_eq_true] at accepted
              refine ⟨accepted.1.2, ?_⟩
              exact ih signatures bodies accepted.2

/-- Project the checker result for any aligned function-table position from
`FunctionBodiesChecked`. The header, signature, and source-body lookups share
one index, so generated lowering proofs can consume the original program
checker evidence without recomputing each body check. -/
theorem FunctionBodiesChecked.body_at
    {fuel : Nat} {all headers : List Header}
    {signatures : List Signature} {bodies : List Expr}
    {index : Nat} {header : Header} {signature : Signature} {body : Expr}
    (checked : FunctionBodiesChecked fuel all headers signatures bodies)
    (headerAt : headers.get? index = some header)
    (signatureAt : signatures.get? index = some signature)
    (bodyAt : bodies.get? index = some body) :
    checkExpr fuel all header.variables (header.parameters.map Prod.fst)
      false header.body body = true := by
  induction index generalizing headers signatures bodies header signature body with
  | zero =>
      cases headers with
      | nil => simp at headerAt
      | cons firstHeader headers =>
          cases signatures with
          | nil => simp at signatureAt
          | cons firstSignature signatures =>
              cases bodies with
              | nil => simp at bodyAt
              | cons firstBody bodies =>
                  simp only [List.get?] at headerAt signatureAt bodyAt
                  cases headerAt
                  cases signatureAt
                  cases bodyAt
                  exact checked.1
  | succ index ih =>
      cases headers with
      | nil => simp at headerAt
      | cons firstHeader headers =>
          cases signatures with
          | nil => simp at signatureAt
          | cons firstSignature signatures =>
              cases bodies with
              | nil => simp at bodyAt
              | cons firstBody bodies =>
                  have headerTail : headers.get? index = some header := by
                    simpa only [List.get?] using headerAt
                  have signatureTail : signatures.get? index = some signature := by
                    simpa only [List.get?] using signatureAt
                  have bodyTail : bodies.get? index = some body := by
                    simpa only [List.get?] using bodyAt
                  exact ih checked.2 headerTail signatureTail bodyTail

def checkProgram (fuel : Nat) (forms : List Node) (signatures : List Signature) (bodies : List Expr) : Bool :=
  match forms.mapM (readHeader fuel) with
  | none => false
  | some headers => checkFunctions fuel headers headers signatures bodies

/-- Whole-program acceptance exposes the exact headers parsed by
`checkProgram`, together with reusable checked-body evidence over that same
header list. -/
theorem checkProgram_bodies_checked (fuel : Nat) (forms : List Node)
    (signatures : List Signature) (bodies : List Expr)
    (accepted : checkProgram fuel forms signatures bodies = true) :
    ∃ headers, forms.mapM (readHeader fuel) = some headers ∧
      FunctionBodiesChecked fuel headers headers signatures bodies := by
  cases parsed : forms.mapM (readHeader fuel) with
  | none => simp [checkProgram, parsed] at accepted
  | some headers =>
      have functionsAccepted : checkFunctions fuel headers headers signatures bodies = true := by
        simpa [checkProgram, parsed] using accepted
      exact ⟨headers, rfl,
        checkFunctions_bodies_checked fuel headers headers signatures bodies functionsAccepted⟩

/-- A successful whole-program check exposes the typed checker evidence for
the first function body.  Keeping this projection as a theorem lets downstream
lowering proofs consume the checker result instead of re-running the body
checker independently. -/
theorem checkFunctions_head_body_checked (fuel : Nat) (all : List Header)
    (header : Header) (headers : List Header) (signature : Signature)
    (signatures : List Signature) (body : Expr) (bodies : List Expr)
    (accepted : checkFunctions fuel all (header :: headers)
      (signature :: signatures) (body :: bodies) = true) :
    checkExpr fuel all header.variables (header.parameters.map Prod.fst)
      false header.body body = true := by
  simp only [checkFunctions, Bool.and_eq_true] at accepted
  exact accepted.1.2

/-- The corresponding signature check is also available from the same
whole-program acceptance proof. -/
theorem checkFunctions_head_signature_checked (fuel : Nat) (all : List Header)
    (header : Header) (headers : List Header) (signature : Signature)
    (signatures : List Signature) (body : Expr) (bodies : List Expr)
    (accepted : checkFunctions fuel all (header :: headers)
      (signature :: signatures) (body :: bodies) = true) :
    signatureMatches header signature = true := by
  simp only [checkFunctions, Bool.and_eq_true] at accepted
  exact accepted.1.1

def checkMain (fuel : Nat) (forms : List Node) (index : Nat) : Bool :=
  match forms[index]? with
  | some form@(.list (_ :: identifier :: _)) =>
    name identifier == some "main" &&
      match readHeader fuel form with
      | some h => signatureMatches h ⟨0, [], .integer⟩
      | none => false
  | _ => false

theorem local_reference_preserved (fuel : Nat) (a : CMacroCopy.Atom) (selected index : Nat)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.atom a selected) (.var index) = true) : locals[index]? = some selected := by
  exact of_decide_eq_true accepted

theorem signatures_preserved (accepted : signatureMatches header signature = true) :
    header.signature = signature := by
  have h := of_decide_eq_true accepted
  cases header
  cases signature
  simp_all [Header.signature]

end NLisp.ExpansionLowering
