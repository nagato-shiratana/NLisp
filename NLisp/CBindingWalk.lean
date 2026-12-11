import NLisp.CMacroCopy
import NLisp.TypedExpansion
import NLisp.Lexical

namespace NLisp.CBindingWalk

open CNameResolution
open NLisp.Lexical

/- Annotated C output. The independently executed walk constructs environments
from declarations and lexical binders, never from C's environment observations. -/
inductive Node where
  | atom : CMacroCopy.Atom → Nat → Node
  | list : List Node → Node
  deriving Repr

noncomputable def Node.erase : Node → CMacroCopy.Tree :=
  Node.rec (motive_1 := fun _ => CMacroCopy.Tree)
    (motive_2 := fun _ => List CMacroCopy.Tree)
    (fun a _ => CMacroCopy.Tree.atom a) (fun _ children => CMacroCopy.Tree.list children)
    [] (fun _ _ head tail => head :: tail)

theorem eraseChildren_eq_map (nodes : List Node) :
    Node.rec_1 (fun atom _ => CMacroCopy.Tree.atom atom)
      (fun _ children => CMacroCopy.Tree.list children) []
      (fun _ _ head tail => head :: tail) nodes = nodes.map Node.erase := by
  induction nodes with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons]
      rw [ih]
      rfl

theorem erase_list_eq_map (nodes : List Node) :
    Node.erase (.list nodes) = CMacroCopy.Tree.list (nodes.map Node.erase) := by
  change CMacroCopy.Tree.list
      (Node.rec_1 (fun atom _ => CMacroCopy.Tree.atom atom)
        (fun _ children => CMacroCopy.Tree.list children) []
        (fun _ _ head tail => head :: tail) nodes) =
      CMacroCopy.Tree.list (nodes.map Node.erase)
  exact congrArg CMacroCopy.Tree.list (eraseChildren_eq_map nodes)

/-- Structural membership of an annotated atom spelling and selected binding
identity below a node. The raw atom token is intentionally not conflated with
the walk's resolved `selected` identity. -/
inductive ContainsAtomSelection : Node → String → Nat → Prop
  | atom (atom : CMacroCopy.Atom) (selected : Nat) :
      ContainsAtomSelection (.atom atom selected) atom.name selected
  | child {trees : List Node} {tree : Node} {name : String} {selected : Nat}
      (member : tree ∈ trees)
      (contains : ContainsAtomSelection tree name selected) :
      ContainsAtomSelection (.list trees) name selected

/-- Follow a child-index path in the annotated source tree. -/
def nodeAtPath : Node → List Nat → Option Node
  | tree, [] => some tree
  | .list children, index :: path => do
      let child ← children.get? index
      nodeAtPath child path
  | .atom _ _, _ :: _ => none

private theorem mem_has_get?_index {α : Type} {items : List α} {item : α}
    (member : item ∈ items) : ∃ index, items.get? index = some item := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      rcases member with same | member
      · subst item
        exact ⟨0, rfl⟩
      · obtain ⟨index, selected⟩ := ih member
        exact ⟨index + 1, by simpa using selected⟩

/-- Structural atom-selection evidence determines a concrete child-index path
to an annotated source atom, retaining raw token and resolved identity as
separate fields. -/
theorem containsAtomSelection_has_path
    {tree : Node} {name : String} {selected : Nat}
    (contains : ContainsAtomSelection tree name selected) :
    ∃ path atom, nodeAtPath tree path = some (.atom atom selected) ∧ atom.name = name := by
  induction contains with
  | atom atom selected =>
      exact ⟨[], atom, rfl, rfl⟩
  | @child trees tree name selected member contains ih =>
      obtain ⟨index, indexSelected⟩ := mem_has_get?_index member
      obtain ⟨path, atom, pathSelected, nameEq⟩ := ih
      refine ⟨index :: path, atom, ?_, nameEq⟩
      simp [nodeAtPath, indexSelected, pathSelected]

noncomputable def Node.nodeCount : Node → Nat :=
  Node.rec (motive_1 := fun _ => Nat)
    (motive_2 := fun _ => Nat)
    (fun _ _ => 1) (fun _ children => children + 1)
    0 (fun _ _ head tail => head + tail)

abbrev Environment := List Entry
abbrev Definitions := List Environment

structure Site where
  name : String
  selected : Nat
  environment : Environment
  caller : Environment
  deriving Repr

def SiteEnvironmentsLexical (sites : List Site) : Prop :=
  ∀ site, site ∈ sites → ∀ binding, binding ∈ site.environment →
    Lexical.identifier binding.name = true

def SiteOriginatesFromNode (tree : Node) (site : Site) : Prop :=
  ∃ name selected, ContainsAtomSelection tree name selected ∧
    site.name = name ∧ site.selected = selected

def SiteOriginatesFromNodes (trees : List Node) (site : Site) : Prop :=
  ∃ tree, tree ∈ trees ∧ SiteOriginatesFromNode tree site

/-- Any source-provenance witness for a walk site yields an explicit path to
the annotated source atom. The path carries the raw atom token while the
site's `selected` identity remains independently available. -/
theorem siteOriginatesFromNode_has_path
    {tree : Node} {site : Site}
    (origin : SiteOriginatesFromNode tree site) :
    ∃ path atom,
      nodeAtPath tree path = some (.atom atom site.selected) ∧
      atom.name = site.name := by
  obtain ⟨name, selected, contains, nameEq, selectedEq⟩ := origin
  obtain ⟨path, atom, atPath, atomName⟩ := containsAtomSelection_has_path contains
  refine ⟨path, atom, ?_, ?_⟩
  · rw [selectedEq]
    exact atPath
  · exact atomName.trans nameEq.symm

theorem SiteOriginatesFromNode.list_child {trees : List Node} {tree : Node}
    {site : Site} (member : tree ∈ trees)
    (origin : SiteOriginatesFromNode tree site) :
    SiteOriginatesFromNode (.list trees) site := by
  obtain ⟨name, selected, contains, nameEq, selectedEq⟩ := origin
  exact ⟨name, selected, .child member contains, nameEq, selectedEq⟩

theorem SiteOriginatesFromNode.list_toNodes {trees : List Node} {site : Site}
    (origin : SiteOriginatesFromNode (.list trees) site) :
    SiteOriginatesFromNodes trees site := by
  obtain ⟨name, selected, contains, nameEq, selectedEq⟩ := origin
  cases contains with
  | child member childContains =>
      exact ⟨_, member, ⟨name, selected, childContains, nameEq, selectedEq⟩⟩

/- IDs are disjoint from lexer tokens (1 mod 3) and fresh binders (2 mod 3). -/
def builtinEnvironment : Environment :=
  (["+", "-", "*", "<", "<=", ">", ">=", "integer=", "quotient", "remainder",
    "boolean=", "not", "float+", "float-", "float*", "float/", "float<", "float<=",
    "float>", "float>=", "float=", "to-float", "float-truncate", "string=",
    "string-append", "character="].enum.map
      (fun (index, name) => (⟨name, 3 * (index + 1), 3 * (index + 1)⟩ : Entry))).reverse

theorem builtinEnvironment_floatArithmetic_ids :
    findName builtinEnvironment "float+" = some ⟨"float+", 39, 39⟩ ∧
    findName builtinEnvironment "float-" = some ⟨"float-", 42, 42⟩ ∧
    findName builtinEnvironment "float*" = some ⟨"float*", 45, 45⟩ ∧
    findName builtinEnvironment "float/" = some ⟨"float/", 48, 48⟩ := by
  decide

/-- The 26 entries in C's builtin table are assigned the same stable
three-step identities used by name resolution. This pins every C builtin
spelling to the identity consumed by the Lean annotated-tree walk. -/
theorem builtinEnvironment_all_ids :
    findName builtinEnvironment "+" = some ⟨"+", 3, 3⟩ ∧
    findName builtinEnvironment "-" = some ⟨"-", 6, 6⟩ ∧
    findName builtinEnvironment "*" = some ⟨"*", 9, 9⟩ ∧
    findName builtinEnvironment "<" = some ⟨"<", 12, 12⟩ ∧
    findName builtinEnvironment "<=" = some ⟨"<=", 15, 15⟩ ∧
    findName builtinEnvironment ">" = some ⟨">", 18, 18⟩ ∧
    findName builtinEnvironment ">=" = some ⟨">=", 21, 21⟩ ∧
    findName builtinEnvironment "integer=" = some ⟨"integer=", 24, 24⟩ ∧
    findName builtinEnvironment "quotient" = some ⟨"quotient", 27, 27⟩ ∧
    findName builtinEnvironment "remainder" = some ⟨"remainder", 30, 30⟩ ∧
    findName builtinEnvironment "boolean=" = some ⟨"boolean=", 33, 33⟩ ∧
    findName builtinEnvironment "not" = some ⟨"not", 36, 36⟩ ∧
    findName builtinEnvironment "float+" = some ⟨"float+", 39, 39⟩ ∧
    findName builtinEnvironment "float-" = some ⟨"float-", 42, 42⟩ ∧
    findName builtinEnvironment "float*" = some ⟨"float*", 45, 45⟩ ∧
    findName builtinEnvironment "float/" = some ⟨"float/", 48, 48⟩ ∧
    findName builtinEnvironment "float<" = some ⟨"float<", 51, 51⟩ ∧
    findName builtinEnvironment "float<=" = some ⟨"float<=", 54, 54⟩ ∧
    findName builtinEnvironment "float>" = some ⟨"float>", 57, 57⟩ ∧
    findName builtinEnvironment "float>=" = some ⟨"float>=", 60, 60⟩ ∧
    findName builtinEnvironment "float=" = some ⟨"float=", 63, 63⟩ ∧
    findName builtinEnvironment "to-float" = some ⟨"to-float", 66, 66⟩ ∧
    findName builtinEnvironment "float-truncate" = some ⟨"float-truncate", 69, 69⟩ ∧
    findName builtinEnvironment "string=" = some ⟨"string=", 72, 72⟩ ∧
    findName builtinEnvironment "string-append" = some ⟨"string-append", 75, 75⟩ ∧
    findName builtinEnvironment "character=" = some ⟨"character=", 78, 78⟩ := by
  decide

/-- Primitive identities used by the independently typed expansion model.
The order is the C `builtin_specs` order, which is also the order used when
assigning stable identities above. -/
def builtinPrimitive : String → Option TypedExpansion.Primitive
  | "+" => some .add | "-" => some .sub | "*" => some .mul
  | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge
  | "integer=" => some .intEq | "quotient" => some .quotient
  | "remainder" => some .remainder | "boolean=" => some .boolEq | "not" => some .not
  | "float+" => some .fadd | "float-" => some .fsub | "float*" => some .fmul
  | "float/" => some .fdiv | "float<" => some .flt | "float<=" => some .fle
  | "float>" => some .fgt | "float>=" => some .fge | "float=" => some .floatEq
  | "to-float" => some .toFloat | "float-truncate" => some .truncate
  | "string=" => some .stringEq | "string-append" => some .append
  | "character=" => some .charEq | _ => none

theorem builtinEnvironment_primitiveRows :
    (builtinEnvironment.reverse.map (fun entry => (entry.identity,
      builtinPrimitive entry.name))) =
    [(3, some .add), (6, some .sub), (9, some .mul), (12, some .lt),
     (15, some .le), (18, some .gt), (21, some .ge), (24, some .intEq),
     (27, some .quotient), (30, some .remainder), (33, some .boolEq),
     (36, some .not), (39, some .fadd), (42, some .fsub), (45, some .fmul),
     (48, some .fdiv), (51, some .flt), (54, some .fle), (57, some .fgt),
     (60, some .fge), (63, some .floatEq), (66, some .toFloat),
     (69, some .truncate), (72, some .stringEq), (75, some .append),
     (78, some .charEq)] := by
  decide

theorem builtinEnvironment_primitiveTypeRows :
    (builtinEnvironment.reverse.map (fun entry => (entry.identity,
      (builtinPrimitive entry.name).map TypedExpansion.Primitive.type))) =
    [(3, some (.fn .integer (.fn .integer .integer))),
     (6, some (.fn .integer (.fn .integer .integer))),
     (9, some (.fn .integer (.fn .integer .integer))),
     (12, some (.fn .integer (.fn .integer .boolean))),
     (15, some (.fn .integer (.fn .integer .boolean))),
     (18, some (.fn .integer (.fn .integer .boolean))),
     (21, some (.fn .integer (.fn .integer .boolean))),
     (24, some (.fn .integer (.fn .integer .boolean))),
     (27, some (.fn .integer (.fn .integer (.option .integer)))),
     (30, some (.fn .integer (.fn .integer (.option .integer)))),
     (33, some (.fn .boolean (.fn .boolean .boolean))),
     (36, some (.fn .boolean .boolean)),
     (39, some (.fn .floating (.fn .floating .floating))),
     (42, some (.fn .floating (.fn .floating .floating))),
     (45, some (.fn .floating (.fn .floating .floating))),
     (48, some (.fn .floating (.fn .floating .floating))),
     (51, some (.fn .floating (.fn .floating .boolean))),
     (54, some (.fn .floating (.fn .floating .boolean))),
     (57, some (.fn .floating (.fn .floating .boolean))),
     (60, some (.fn .floating (.fn .floating .boolean))),
     (63, some (.fn .floating (.fn .floating .boolean))),
     (66, some (.fn .integer .floating)),
     (69, some (.fn .floating (.option .integer))),
     (72, some (.fn .string (.fn .string .boolean))),
     (75, some (.fn .string (.fn .string .string))),
     (78, some (.fn .character (.fn .character .boolean)))] := by
  decide

/-- The two registered String builtins have the C table's intended curried
types and executable Text semantics: byte comparison is Lean string equality,
and byte-buffer concatenation decodes to Lean string append (including NUL). -/
theorem builtinStringOperations_CText_semantics (left right : String) :
    builtinPrimitive "string=" = some .stringEq ∧
      TypedExpansion.Primitive.type .stringEq =
        .fn .string (.fn .string .boolean) ∧
      CTextModel.stringEqual (CTextModel.ofString left) (CTextModel.ofString right) =
        decide (left = right) ∧
    builtinPrimitive "string-append" = some .append ∧
      TypedExpansion.Primitive.type .append =
        .fn .string (.fn .string .string) ∧
      CTextModel.stringAppend (CTextModel.ofString left) (CTextModel.ofString right) =
        CTextModel.ofString (left ++ right) ∧
      decodeUtf8 (CTextModel.stringAppend (CTextModel.ofString left)
        (CTextModel.ofString right)).bytes = some (left ++ right) := by
  exact ⟨rfl, rfl, CTextModel.stringEqual_ofString_iff left right,
    rfl, rfl, CTextModel.stringAppend_ofString left right,
    CTextModel.decode_stringAppend_ofString left right⟩

/-- C stores a character as its Unicode scalar value. Equality on those
`uint32_t` values agrees with Lean `Char` equality, and the registered
character builtin has the matching curried primitive type. -/
theorem builtinCharacterEquality_semantics (left right : Char) :
    builtinPrimitive "character=" = some .charEq ∧
      TypedExpansion.Primitive.type .charEq =
        .fn .character (.fn .character .boolean) ∧
      (left.toNat == right.toNat) = decide (left = right) := by
  have charValueInjective : left.toNat = right.toNat → left = right := by
    intro same
    rw [← Lexical.char_ofNat_toNat_identity left,
      ← Lexical.char_ofNat_toNat_identity right, same]
  refine ⟨rfl, rfl, ?_⟩
  by_cases same : left.toNat = right.toNat
  · have charactersEqual := charValueInjective same
    subst right
    simp
  · have different : (left.toNat == right.toNat) = false :=
      (beq_eq_false_iff_ne _ _).mpr same
    have charactersDifferent : left ≠ right := by
      intro equality
      exact same (congrArg Char.toNat equality)
    simp [different, charactersDifferent]

def entry : Node → Option Entry
  | .atom a _ => if Lexical.identifier a.name then some ⟨a.name, a.token, a.token⟩ else none
  | _ => none

theorem entry_lexical {node : Node} {binding : Entry}
    (parsed : entry node = some binding) : Lexical.identifier binding.name = true := by
  cases node with
  | atom atom selected =>
      simp only [entry] at parsed
      split at parsed
      · injection parsed with row
        cases row
        assumption
      · simp at parsed
  | list items => simp [entry] at parsed

def named : Node → String → Bool
  | .atom a _, name => a.name == name
  | _, _ => false

def literal := Lexical.literal

def bindParameters : List Node → Environment → Option Environment
  | [], env => some env
  | .list [name, _] :: tail, env => do
      let binding ← entry name
      bindParameters tail (binding :: env)
  | _, _ => none

theorem bindParameters_lexical (nodes : List Node) (environment result : Environment)
    (environmentLexical : ∀ binding, binding ∈ environment →
      Lexical.identifier binding.name = true)
    (parsed : bindParameters nodes environment = some result) :
    ∀ binding, binding ∈ result → Lexical.identifier binding.name = true := by
  induction nodes generalizing environment result with
  | nil =>
      simp [bindParameters] at parsed
      cases parsed
      exact environmentLexical
  | cons head tail ih =>
      cases head with
      | atom atom selected => simp [bindParameters, entry] at parsed
      | list items =>
          cases items with
          | nil => simp [bindParameters, entry] at parsed
          | cons name rest =>
              cases rest with
              | nil => simp [bindParameters, entry] at parsed
              | cons annotation trailing =>
                  cases trailing with
                  | cons trailingHead trailingTail =>
                      simp [bindParameters, entry] at parsed
                  | nil =>
                      have unfolded :
                          (entry name).bind (fun newBinding =>
                            bindParameters tail (newBinding :: environment)) = some result := by
                        simpa [bindParameters] using parsed
                      obtain ⟨newBinding, parsedEntry, parsedTail⟩ :=
                        Option.bind_eq_some.mp unfolded
                      have newBindingLexical := entry_lexical parsedEntry
                      have extendedLexical :
                          ∀ binding, binding ∈ newBinding :: environment →
                            Lexical.identifier binding.name = true := by
                        intro binding member
                        rcases List.mem_cons.mp member with same | old
                        · simpa [same] using newBindingLexical
                        · exact environmentLexical binding old
                      exact ih (newBinding :: environment) result
                        extendedLexical parsedTail

def bindPatterns (parameters : List Node) (env : Environment) : Option Environment :=
  parameters.foldrM (fun node current => do return (← entry node) :: current) env

theorem bindPatterns_lexical (parameters : List Node) (environment result : Environment)
    (environmentLexical : ∀ binding, binding ∈ environment →
      Lexical.identifier binding.name = true)
    (parsed : bindPatterns parameters environment = some result) :
    ∀ binding, binding ∈ result → Lexical.identifier binding.name = true := by
  induction parameters generalizing environment result with
  | nil =>
      have parsedEq : some environment = some result := by
        simpa only [bindPatterns, List.foldrM_nil] using parsed
      cases parsedEq
      exact environmentLexical
  | cons node tail ih =>
      have folded :
          (List.foldrM (fun node current => do return (← entry node) :: current)
            environment tail).bind (fun current => do return (← entry node) :: current) =
            some result := by
        simpa only [bindPatterns, List.foldrM_cons] using parsed
      obtain ⟨inner, tailParsed, nodeParsed⟩ := Option.bind_eq_some.mp folded
      cases parsedEntry : entry node with
      | none => simp [parsedEntry] at nodeParsed
      | some newBinding =>
          have resultEq : newBinding :: inner = result := by
            simpa [parsedEntry] using nodeParsed
          cases resultEq
          have innerLexical := ih environment inner environmentLexical tailParsed
          have newBindingLexical := entry_lexical parsedEntry
          intro binding member
          rcases List.mem_cons.mp member with same | old
          · simpa [same] using newBindingLexical
          · exact innerLexical binding old

def functionParts : Node → Option (Node × List Node × Node)
  | .list [head, name, .list parameters, _, body] =>
      if named head "defun" then some (name, parameters, body) else none
  | .list [head, name, .list [forallHead, _, .list parameters, _], body] =>
      if named head "defun" && named forallHead "forall" then some (name, parameters, body) else none
  | _ => none

def valueParts : Node → Option (Node × Node)
  | .list [head, .list [name, _], value] =>
      if named head "define" then some (name, value) else none
  | _ => none

def globals (forms : List Node) (builtins : Environment) : Option Environment :=
  forms.foldlM (fun env form =>
    match functionParts form with
    | some (name, _, _) => do return (← entry name) :: env
    | none => if (valueParts form).isSome then some env else none) builtins

theorem globals_lexical (forms : List Node) (builtins result : Environment)
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (accepted : globals forms builtins = some result) :
    ∀ binding, binding ∈ result → Lexical.identifier binding.name = true := by
  induction forms generalizing builtins result with
  | nil =>
      simp [globals] at accepted
      cases accepted
      exact builtinsLexical
  | cons form tail ih =>
      cases function : functionParts form with
      | some parts =>
          cases parsed : entry parts.1 with
          | none => simp [globals, function, parsed] at accepted
          | some binding =>
              have tailAccepted : globals tail (binding :: builtins) = some result := by
                simpa [globals, function, parsed] using accepted
              have bindingLexical := entry_lexical parsed
              have extendedLexical : ∀ item, item ∈ binding :: builtins →
                  Lexical.identifier item.name = true := by
                intro item member
                rcases List.mem_cons.mp member with same | old
                · simpa [same] using bindingLexical
                · exact builtinsLexical item old
              exact ih (binding :: builtins) result extendedLexical tailAccepted
      | none =>
          by_cases hasValue : (valueParts form).isSome
          · have tailAccepted : globals tail builtins = some result := by
              simpa [globals, function, hasValue] using accepted
            exact ih builtins result builtinsLexical tailAccepted
          · simp [globals, function, hasValue] at accepted

theorem builtinEnvironment_lexical :
    ∀ binding, binding ∈ builtinEnvironment → Lexical.identifier binding.name = true := by
  decide

def definitionScopes : List Node → Environment → Option Definitions
  | [], env => some [env]
  | form :: tail, env => do
      let next : Environment ← match valueParts form with
        | some (name, _) => (entry name).map (fun binding => binding :: env)
        | none => if (functionParts form).isSome then some env else none
      return env :: (← definitionScopes tail next)

structure WalkOperations where
  walk : Definitions → Environment → Node → Option (List Site)
  walkMany : Definitions → Environment → List Node → Option (List Site)
  walkBindings : Definitions → Environment → Environment → List Node → Option (List Site × Environment)
  walkMatch : Definitions → Environment → List Node → Option (List Site)
  walkCases : Definitions → Environment → List Node → Option (List Site)

def walkOperations : Nat → WalkOperations
  | 0 => ⟨fun _ _ _ => none, fun _ _ _ => none, fun _ _ _ _ => none,
      fun _ _ _ => none, fun _ _ _ => none⟩
  | fuel + 1 =>
      let previous := walkOperations fuel
      { walk := fun definitions env tree =>
          match tree with
          | .atom a selected =>
              if literal a.name then
                if selected == 0 then some [] else none
              else do
                let actualEnv ← match a.origin with
                  | none => some env
                  | some index => definitions[index]?
                pure [⟨a.name, selected, actualEnv, env⟩]
          | .list items => do
              match items with
              | [] => none
              | head :: tail =>
                  if named head "lambda" then
                    match tail with
                    | [.list parameters, _, body] =>
                        previous.walk definitions (← bindParameters parameters env) body
                    | _ => none
                  else if named head "let" then
                    match tail with
                    | [.list bindings, body] =>
                        let (sites, inner) ← previous.walkBindings definitions env env bindings
                        return sites ++ (← previous.walk definitions inner body)
                    | _ => none
                  else if named head "match" then previous.walkMatch definitions env items
                  else if named head "type-app" then
                    match tail with
                    | fn :: _ => previous.walk definitions env fn
                    | _ => none
                  else if named head "Nil" || named head "None" then some []
                  else if named head "Some" || named head "Cons" then previous.walkMany definitions env (tail.drop 1)
                  else if named head "if" || named head "begin" then previous.walkMany definitions env tail
                  else previous.walkMany definitions env items
        walkMany := fun definitions env trees =>
          match trees with
          | [] => some []
          | head :: tail => do
              return (← previous.walk definitions env head) ++ (← previous.walkMany definitions env tail)
        walkBindings := fun definitions env inner trees =>
          match trees with
          | [] => some ([], inner)
          | .list [.list [name, _], value] :: tail => do
              let binding ← entry name
              let sites ← previous.walk definitions env value
              let (remaining, final) ← previous.walkBindings definitions env (binding :: inner) tail
              return (sites ++ remaining, final)
          | _ => none
        walkMatch := fun definitions env trees =>
          match trees with
          | _ :: scrutinee :: cases => do
              return (← previous.walk definitions env scrutinee) ++ (← previous.walkCases definitions env cases)
          | _ => none
        walkCases := fun definitions env trees =>
          match trees with
          | [] => some []
          | .list [.list (_ :: parameters), body] :: tail => do
              let inner ← bindPatterns parameters env
              return (← previous.walk definitions inner body) ++ (← previous.walkCases definitions env tail)
          | _ => none }

def walk (fuel : Nat) := (walkOperations fuel).walk
def walkMany (fuel : Nat) := (walkOperations fuel).walkMany
def walkBindings (fuel : Nat) := (walkOperations fuel).walkBindings
def walkMatch (fuel : Nat) := (walkOperations fuel).walkMatch
def walkCases (fuel : Nat) := (walkOperations fuel).walkCases

private theorem site_mem_append_iff_bindings (left right : List Site) (site : Site) :
    site ∈ left ++ right ↔ site ∈ left ∨ site ∈ right := by
  induction left with
  | nil => simp
  | cons head tail ih => simp [ih, or_assoc]

def bindingValueNodes : List Node → List Node
  | .list [.list [_, _], value] :: tail => value :: bindingValueNodes tail
  | _ => []

def matchCaseBodyNodes : List Node → List Node
  | .list [.list (_ :: _), body] :: tail => body :: matchCaseBodyNodes tail
  | _ => []

/-- Every site emitted while processing a let-binding sequence originates in
one of the value expressions in that sequence. The child walker premise is
kept explicit so callers can instantiate it with the structural theorem for
the corresponding expression grammar. -/
theorem walkBindings_sites_originate_from_source
    (fuel : Nat) (definitions : Definitions) (env inner : Environment)
    (bindings : List Node) (sites : List Site) (final : Environment)
    (walkOrigin : ∀ subfuel, subfuel ≤ fuel → ∀ currentEnv tree childSites,
      tree ∈ bindingValueNodes bindings →
      walk subfuel definitions currentEnv tree = some childSites →
        ∀ site, site ∈ childSites → SiteOriginatesFromNode tree site)
    (accepted : walkBindings fuel definitions env inner bindings = some (sites, final)) :
    ∀ site, site ∈ sites → SiteOriginatesFromNode (.list bindings) site := by
  induction fuel generalizing env inner bindings sites final with
  | zero => simp [walkBindings, walkOperations] at accepted
  | succ fuel ih =>
      cases bindings with
      | nil =>
          simp [walkBindings, walkOperations] at accepted
          rcases accepted with ⟨sitesEq, _⟩
          cases sitesEq
          intro site siteMember
          simp at siteMember
      | cons binding tail =>
          cases binding with
          | atom atom selected =>
              simp [walkBindings, walkOperations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [walkBindings, walkOperations] at accepted
              | cons header remainder =>
                  cases header with
                  | atom atom selected =>
                      simp [walkBindings, walkOperations] at accepted
                  | list nameAndType =>
                      cases nameAndType with
                      | nil => simp [walkBindings, walkOperations] at accepted
                      | cons name rest =>
                          cases rest with
                          | nil => simp [walkBindings, walkOperations] at accepted
                          | cons annotation extra =>
                              cases extra with
                              | cons _ _ => simp [walkBindings, walkOperations] at accepted
                              | nil =>
                                  cases remainder with
                                  | nil => simp [walkBindings, walkOperations] at accepted
                                  | cons value remainderTail =>
                                      cases remainderTail with
                                      | cons _ _ => simp [walkBindings, walkOperations] at accepted
                                      | nil =>
                                          simp only [walkBindings, walkOperations] at accepted
                                          obtain ⟨bindingEntry, _entryAccepted, afterEntry⟩ :=
                                            Option.bind_eq_some.mp accepted
                                          obtain ⟨valueSites, valueAccepted, afterValue⟩ :=
                                            Option.bind_eq_some.mp afterEntry
                                          obtain ⟨tailPair, tailAccepted, resultEq⟩ :=
                                            Option.bind_eq_some.mp afterValue
                                          cases tailPair with
                                          | mk tailSites tailFinal =>
                                              cases Option.some.inj resultEq
                                              have tailOrigins := ih env (bindingEntry :: inner)
                                                tail tailSites tailFinal
                                                (fun subfuel subfuelBound currentEnv tree childSites
                                                    treeMember childAccepted site member =>
                                                  walkOrigin subfuel (by omega) currentEnv tree
                                                    childSites (by
                                                      simpa [bindingValueNodes, treeMember])
                                                    childAccepted site member)
                                                tailAccepted
                                              intro site siteMember
                                              have joined : site ∈ valueSites ++ tailSites := by
                                                simpa using siteMember
                                              rcases (site_mem_append_iff_bindings _ _ _).mp joined with
                                                valueMember | tailMember
                                              · have valueOrigin := walkOrigin fuel (by omega)
                                                  env value valueSites (by
                                                    simp [bindingValueNodes]) valueAccepted
                                                  site valueMember
                                                have inBinding : SiteOriginatesFromNode
                                                    (.list [.list [name, annotation], value]) site :=
                                                  SiteOriginatesFromNode.list_child
                                                    (trees := [.list [name, annotation], value])
                                                    (tree := value) (by simp) valueOrigin
                                                exact SiteOriginatesFromNode.list_child
                                                  (trees := .list [.list [name, annotation], value] :: tail)
                                                  (tree := .list [.list [name, annotation], value])
                                                  (by simp) inBinding
                                              · have sourceOrigin := tailOrigins site tailMember
                                                rcases sourceOrigin with
                                                  ⟨originName, originSelected, origin⟩
                                                rcases origin with ⟨contains, nameEq, selectedEq⟩
                                                cases contains with
                                                | child tailMember containsAtom =>
                                                    exact ⟨originName, originSelected,
                                                      .child (List.mem_cons_of_mem
                                                        (.list [.list [name, annotation], value])
                                                        tailMember) containsAtom,
                                                      nameEq, selectedEq⟩

theorem walkBindings_final_environment_lexical
    (fuel : Nat) (definitions : Definitions) (env inner : Environment)
    (bindings : List Node) (sites : List Site) (final : Environment)
    (envLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (innerLexical : ∀ binding, binding ∈ inner →
      Lexical.identifier binding.name = true)
    (accepted : walkBindings fuel definitions env inner bindings =
      some (sites, final)) :
    ∀ binding, binding ∈ final → Lexical.identifier binding.name = true := by
  induction fuel generalizing env inner bindings sites final with
  | zero => simp [walkBindings, walkOperations] at accepted
  | succ fuel ih =>
      cases bindings with
      | nil =>
          simp [walkBindings, walkOperations] at accepted
          obtain ⟨sitesEq, finalEq⟩ := accepted
          cases sitesEq
          cases finalEq
          exact innerLexical
      | cons binding tail =>
          cases binding with
          | atom atom selected => simp [walkBindings, walkOperations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [walkBindings, walkOperations] at accepted
              | cons header remainder =>
                  cases header with
                  | atom atom selected => simp [walkBindings, walkOperations] at accepted
                  | list nameAndType =>
                      cases nameAndType with
                      | nil => simp [walkBindings, walkOperations] at accepted
                      | cons name rest =>
                          cases rest with
                          | nil => simp [walkBindings, walkOperations] at accepted
                          | cons annotation extra =>
                              cases extra with
                              | cons _ _ => simp [walkBindings, walkOperations] at accepted
                              | nil =>
                                  cases remainder with
                                  | nil => simp [walkBindings, walkOperations] at accepted
                                  | cons value remainderTail =>
                                      cases remainderTail with
                                      | cons _ _ => simp [walkBindings, walkOperations] at accepted
                                      | nil =>
                                          simp only [walkBindings, walkOperations] at accepted
                                          obtain ⟨bindingEntry, entryAccepted, afterEntry⟩ :=
                                            Option.bind_eq_some.mp accepted
                                          obtain ⟨valueSites, valueAccepted, afterValue⟩ :=
                                            Option.bind_eq_some.mp afterEntry
                                          obtain ⟨tailPair, tailAccepted, resultEq⟩ :=
                                            Option.bind_eq_some.mp afterValue
                                          cases tailPair with
                                          | mk tailSites tailFinal =>
                                              have resultPair :
                                                  (valueSites ++ tailSites, tailFinal) =
                                                    (sites, final) := by
                                                simpa using resultEq
                                              rcases Prod.mk.inj resultPair with
                                                ⟨_sitesEq, finalEq⟩
                                              subst final
                                              have bindingEntryLexical := entry_lexical entryAccepted
                                              have extendedInnerLexical :
                                                  ∀ item, item ∈ bindingEntry :: inner →
                                                    Lexical.identifier item.name = true := by
                                                intro item member
                                                rcases List.mem_cons.mp member with same | old
                                                · simpa [same] using bindingEntryLexical
                                                · exact innerLexical item old
                                              exact ih env (bindingEntry :: inner) tail
                                                tailSites tailFinal envLexical
                                                extendedInnerLexical tailAccepted

theorem walkBindings_sites_lexical_of_walk
    (fuel : Nat) (definitions : Definitions) (env inner : Environment)
    (bindings : List Node) (sites : List Site) (final : Environment)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (walkLexical : ∀ subfuel, subfuel ≤ fuel → ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment → Lexical.identifier binding.name = true) →
      ∀ tree childSites, walk subfuel definitions localEnvironment tree = some childSites →
        SiteEnvironmentsLexical childSites)
    (accepted : walkBindings fuel definitions env inner bindings =
      some (sites, final)) :
    SiteEnvironmentsLexical sites := by
  induction fuel generalizing env inner bindings sites final with
  | zero => simp [walkBindings, walkOperations] at accepted
  | succ fuel ih =>
      cases bindings with
      | nil =>
          simp [walkBindings, walkOperations] at accepted
          obtain ⟨sitesEq, _finalEq⟩ := accepted
          cases sitesEq
          simp [SiteEnvironmentsLexical]
      | cons binding tail =>
          cases binding with
          | atom atom selected => simp [walkBindings, walkOperations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [walkBindings, walkOperations] at accepted
              | cons header remainder =>
                  cases header with
                  | atom atom selected => simp [walkBindings, walkOperations] at accepted
                  | list nameAndType =>
                      cases nameAndType with
                      | nil => simp [walkBindings, walkOperations] at accepted
                      | cons name rest =>
                          cases rest with
                          | nil => simp [walkBindings, walkOperations] at accepted
                          | cons annotation extra =>
                              cases extra with
                              | cons _ _ => simp [walkBindings, walkOperations] at accepted
                              | nil =>
                                  cases remainder with
                                  | nil => simp [walkBindings, walkOperations] at accepted
                                  | cons value remainderTail =>
                                      cases remainderTail with
                                      | cons _ _ => simp [walkBindings, walkOperations] at accepted
                                      | nil =>
                                          simp only [walkBindings, walkOperations] at accepted
                                          obtain ⟨bindingEntry, _entryAccepted, afterEntry⟩ :=
                                            Option.bind_eq_some.mp accepted
                                          obtain ⟨valueSites, valueAccepted, afterValue⟩ :=
                                            Option.bind_eq_some.mp afterEntry
                                          obtain ⟨tailPair, tailAccepted, resultEq⟩ :=
                                            Option.bind_eq_some.mp afterValue
                                          cases tailPair with
                                          | mk tailSites tailFinal =>
                                              have resultPair :
                                                  (valueSites ++ tailSites, tailFinal) =
                                                    (sites, final) := by
                                                simpa using resultEq
                                              rcases Prod.mk.inj resultPair with
                                                ⟨sitesEq, _finalEq⟩
                                              have tailLexical := ih env (bindingEntry :: inner)
                                                tail tailSites tailFinal environmentLexical
                                                (fun subfuel subfuelBound localEnvironment
                                                    localLexical tree childSites childAccepted =>
                                                  walkLexical subfuel (by omega) localEnvironment
                                                    localLexical tree childSites childAccepted)
                                                tailAccepted
                                              intro site siteMember binding bindingMember
                                              have joined : site ∈ valueSites ++ tailSites := by
                                                rw [sitesEq]
                                                exact siteMember
                                              rcases (site_mem_append_iff_bindings _ _ _).mp
                                                  joined with valueMember | tailMember
                                              · exact walkLexical fuel (by omega) env
                                                  environmentLexical value valueSites
                                                  valueAccepted site valueMember binding bindingMember
                                              · exact tailLexical site tailMember binding bindingMember

/-- Match-case walking composes the body sites of each pattern-bound case and
the recursively walked remaining cases. The premise supplies provenance for
the body expressions selected by `matchCaseBodyNodes`. -/
theorem walkCases_sites_originate_from_source
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (cases : List Node) (sites : List Site)
    (walkOrigin : ∀ subfuel, subfuel ≤ fuel → ∀ currentEnv tree childSites,
      tree ∈ matchCaseBodyNodes cases →
      walk subfuel definitions currentEnv tree = some childSites →
        ∀ site, site ∈ childSites → SiteOriginatesFromNode tree site)
    (accepted : walkCases fuel definitions env cases = some sites) :
    ∀ site, site ∈ sites → SiteOriginatesFromNode (.list cases) site := by
  induction fuel generalizing env cases sites with
  | zero => simp [walkCases, walkOperations] at accepted
  | succ fuel ih =>
      cases cases with
      | nil =>
          cases sites with
          | nil => simp [SiteEnvironmentsLexical]
          | cons site rest => simp [walkCases, walkOperations] at accepted
      | cons caseNode tail =>
          cases caseNode with
          | atom atom selected =>
              simp [walkCases, walkOperations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [walkCases, walkOperations] at accepted
              | cons pattern remainder =>
                  cases pattern with
                  | atom atom selected =>
                      simp [walkCases, walkOperations] at accepted
                  | list patternParts =>
                      cases patternParts with
                      | nil => simp [walkCases, walkOperations] at accepted
                      | cons constructor parameters =>
                          cases remainder with
                          | nil => simp [walkCases, walkOperations] at accepted
                          | cons body rest =>
                              cases rest with
                              | cons _ _ => simp [walkCases, walkOperations] at accepted
                              | nil =>
                                  simp only [walkCases, walkOperations] at accepted
                                  obtain ⟨inner, patternAccepted, afterPattern⟩ :=
                                    Option.bind_eq_some.mp accepted
                                  obtain ⟨bodySites, bodyAccepted, afterBody⟩ :=
                                    Option.bind_eq_some.mp afterPattern
                                  obtain ⟨tailSites, tailAccepted, resultEq⟩ :=
                                    Option.bind_eq_some.mp afterBody
                                  cases Option.some.inj resultEq
                                  have tailOrigins := ih env tail tailSites
                                        (fun subfuel subfuelBound currentEnv tree childSites
                                            treeMember childAccepted site member =>
                                          walkOrigin subfuel (by omega) currentEnv tree childSites
                                            (by simpa [matchCaseBodyNodes, treeMember])
                                            childAccepted site member)
                                      tailAccepted
                                  intro site siteMember
                                  have joined : site ∈ bodySites ++ tailSites := by
                                    simpa using siteMember
                                  rcases (site_mem_append_iff_bindings _ _ _).mp joined with
                                    bodyMember | tailMember
                                  · have bodyOrigin := walkOrigin fuel (by omega) inner body
                                      bodySites (by simp [matchCaseBodyNodes]) bodyAccepted
                                      site bodyMember
                                    have caseOrigin : SiteOriginatesFromNode
                                        (.list [.list (constructor :: parameters), body]) site :=
                                      SiteOriginatesFromNode.list_child
                                        (trees := [.list (constructor :: parameters), body])
                                        (tree := body) (by simp) bodyOrigin
                                    exact SiteOriginatesFromNode.list_child
                                      (trees := .list [.list (constructor :: parameters), body] :: tail)
                                      (tree := .list [.list (constructor :: parameters), body])
                                      (by simp) caseOrigin
                                  · have tailOrigin := tailOrigins site tailMember
                                    rcases tailOrigin with
                                      ⟨originName, originSelected, origin⟩
                                    rcases origin with ⟨contains, nameEq, selectedEq⟩
                                    cases contains with
                                    | child tailMember containsAtom =>
                                        exact ⟨originName, originSelected,
                                          .child (List.mem_cons_of_mem
                                            (.list [.list (constructor :: parameters), body])
                                            tailMember) containsAtom,
                                          nameEq, selectedEq⟩

theorem walkCases_sites_lexical_of_walk
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (cases : List Node) (sites : List Site)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (walkLexical : ∀ subfuel, subfuel ≤ fuel → ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment → Lexical.identifier binding.name = true) →
      ∀ tree childSites, walk subfuel definitions localEnvironment tree = some childSites →
        SiteEnvironmentsLexical childSites)
    (accepted : walkCases fuel definitions env cases = some sites) :
    SiteEnvironmentsLexical sites := by
  induction fuel generalizing env cases sites with
  | zero => simp [walkCases, walkOperations] at accepted
  | succ fuel ih =>
      cases cases with
      | nil =>
          cases sites with
          | nil => simp [SiteEnvironmentsLexical]
          | cons site rest => simp [walkCases, walkOperations] at accepted
      | cons caseNode tail =>
          cases caseNode with
          | atom atom selected => simp [walkCases, walkOperations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [walkCases, walkOperations] at accepted
              | cons pattern remainder =>
                  cases pattern with
                  | atom atom selected => simp [walkCases, walkOperations] at accepted
                  | list patternParts =>
                      cases patternParts with
                      | nil => simp [walkCases, walkOperations] at accepted
                      | cons constructor parameters =>
                          cases remainder with
                          | nil => simp [walkCases, walkOperations] at accepted
                          | cons body rest =>
                              cases rest with
                              | cons _ _ => simp [walkCases, walkOperations] at accepted
                              | nil =>
                                  simp only [walkCases, walkOperations] at accepted
                                  obtain ⟨inner, patternAccepted, afterPattern⟩ :=
                                    Option.bind_eq_some.mp accepted
                                  obtain ⟨bodySites, bodyAccepted, afterBody⟩ :=
                                    Option.bind_eq_some.mp afterPattern
                                  obtain ⟨tailSites, tailAccepted, resultEq⟩ :=
                                    Option.bind_eq_some.mp afterBody
                                  cases Option.some.inj resultEq
                                  have innerLexical := bindPatterns_lexical parameters env inner
                                    environmentLexical patternAccepted
                                  have tailLexical := ih env tail tailSites
                                    environmentLexical
                                    (fun subfuel subfuelBound localEnvironment localLexical
                                        tree childSites childAccepted =>
                                      walkLexical subfuel (by omega) localEnvironment
                                        localLexical tree childSites childAccepted)
                                    tailAccepted
                                  intro site siteMember binding bindingMember
                                  have joined : site ∈ bodySites ++ tailSites := by
                                    simpa using siteMember
                                  rcases (site_mem_append_iff_bindings _ _ _).mp joined with
                                    bodyMember | tailMember
                                  · exact walkLexical fuel (by omega) inner innerLexical
                                      body bodySites bodyAccepted site bodyMember binding
                                      bindingMember
                                  · exact tailLexical site tailMember binding bindingMember

theorem walkCases_sites_originate_from_case_nodes
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (cases : List Node) (sites : List Site)
    (walkOrigin : ∀ subfuel, subfuel ≤ fuel → ∀ currentEnv tree childSites,
      tree ∈ matchCaseBodyNodes cases →
      walk subfuel definitions currentEnv tree = some childSites →
        ∀ site, site ∈ childSites → SiteOriginatesFromNode tree site)
    (accepted : walkCases fuel definitions env cases = some sites) :
    ∀ site, site ∈ sites → SiteOriginatesFromNodes cases site := by
  intro site siteMember
  exact SiteOriginatesFromNode.list_toNodes
    (walkCases_sites_originate_from_source fuel definitions env cases sites
      walkOrigin accepted site siteMember)

/-- A successful match-walk preserves provenance separately for its
scrutinee and case-list outputs. -/
theorem walkMatch_sites_originate_from_scrutinee_and_cases
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head scrutinee : Node) (cases : List Node) (sites : List Site)
    (accepted : walkMatch (fuel + 1) definitions env
      (head :: scrutinee :: cases) = some sites)
    (scrutineeOrigin : ∀ childSites,
      walk fuel definitions env scrutinee = some childSites →
        ∀ site, site ∈ childSites → SiteOriginatesFromNode scrutinee site)
    (casesOrigin : ∀ childSites,
      walkCases fuel definitions env cases = some childSites →
        ∀ site, site ∈ childSites → SiteOriginatesFromNodes cases site) :
    ∀ site, site ∈ sites →
      SiteOriginatesFromNode (.list (head :: scrutinee :: cases)) site := by
  have components : ∃ scrutineeSites caseSites,
      walk fuel definitions env scrutinee = some scrutineeSites ∧
      walkCases fuel definitions env cases = some caseSites ∧
      scrutineeSites ++ caseSites = sites := by
    simp [walkMatch, walkOperations] at accepted
    rcases accepted with ⟨scrutineeSites, scrutineeAccepted, afterScrutinee⟩
    rcases afterScrutinee with ⟨caseSites, casesAccepted, resultEq⟩
    exact ⟨scrutineeSites, caseSites, by simpa [walk] using scrutineeAccepted,
      by simpa [walkCases] using casesAccepted, resultEq⟩
  obtain ⟨scrutineeSites, caseSites, scrutineeAccepted, casesAccepted, sitesEq⟩ := components
  intro site siteMember
  have joined : site ∈ scrutineeSites ++ caseSites := by simpa [sitesEq] using siteMember
  rcases (site_mem_append_iff_bindings _ _ _).mp joined with fromScrutinee | fromCases
  · exact SiteOriginatesFromNode.list_child (by simp)
      (scrutineeOrigin scrutineeSites scrutineeAccepted site fromScrutinee)
  · obtain ⟨source, sourceMember, sourceOrigin⟩ :=
      casesOrigin caseSites casesAccepted site fromCases
    exact SiteOriginatesFromNode.list_child
      (List.mem_cons_of_mem head (List.mem_cons_of_mem scrutinee sourceMember)) sourceOrigin

theorem walkMatch_sites_lexical_of_walk
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head scrutinee : Node) (cases : List Node) (sites : List Site)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (walkLexical : ∀ subfuel, subfuel ≤ fuel → ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment → Lexical.identifier binding.name = true) →
      ∀ tree childSites, walk subfuel definitions localEnvironment tree = some childSites →
        SiteEnvironmentsLexical childSites)
    (accepted : walkMatch (fuel + 1) definitions env
      (head :: scrutinee :: cases) = some sites) :
    SiteEnvironmentsLexical sites := by
  have components : ∃ scrutineeSites caseSites,
      walk fuel definitions env scrutinee = some scrutineeSites ∧
      walkCases fuel definitions env cases = some caseSites ∧
      scrutineeSites ++ caseSites = sites := by
    simp [walkMatch, walkOperations] at accepted
    rcases accepted with ⟨scrutineeSites, scrutineeAccepted, afterScrutinee⟩
    rcases afterScrutinee with ⟨caseSites, casesAccepted, resultEq⟩
    exact ⟨scrutineeSites, caseSites, by simpa [walk] using scrutineeAccepted,
      by simpa [walkCases] using casesAccepted, resultEq⟩
  obtain ⟨scrutineeSites, caseSites, scrutineeAccepted, casesAccepted, sitesEq⟩ := components
  have scrutineeLexical := walkLexical fuel (by omega) env environmentLexical
    scrutinee scrutineeSites scrutineeAccepted
  have casesLexical := walkCases_sites_lexical_of_walk fuel definitions env cases caseSites
    environmentLexical
    (fun subfuel subfuelBound localEnvironment localLexical tree childSites childAccepted =>
      walkLexical subfuel (by omega) localEnvironment localLexical tree childSites childAccepted)
    casesAccepted
  intro site siteMember binding bindingMember
  have memberAppend : site ∈ scrutineeSites ++ caseSites := by
    rw [sitesEq]
    exact siteMember
  rcases (site_mem_append_iff_bindings _ _ _).mp memberAppend with fromScrutinee | fromCases
  · exact scrutineeLexical site fromScrutinee binding bindingMember
  · exact casesLexical site fromCases binding bindingMember

/-- The ordinary `walk` dispatcher preserves source provenance through the
`match` special form, provided the scrutinee and pattern-bound case bodies do. -/
theorem walk_match_sites_originate_from_scrutinee_and_cases
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head scrutinee : Node) (cases : List Node) (sites : List Site)
    (isMatch : named head "match" = true)
    (notLambda : named head "lambda" = false)
    (notLet : named head "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (head :: scrutinee :: cases)) = some sites)
    (scrutineeOrigin : ∀ childSites,
      walk fuel definitions env scrutinee = some childSites →
        ∀ site, site ∈ childSites → SiteOriginatesFromNode scrutinee site)
    (caseWalkOrigin : ∀ subfuel, subfuel ≤ fuel →
      ∀ currentEnv tree childSites,
        tree ∈ matchCaseBodyNodes cases →
        walk subfuel definitions currentEnv tree = some childSites →
          ∀ site, site ∈ childSites → SiteOriginatesFromNode tree site) :
    ∀ site, site ∈ sites →
      SiteOriginatesFromNode (.list (head :: scrutinee :: cases)) site := by
  have matchAccepted : walkMatch (fuel + 1) definitions env
      (head :: scrutinee :: cases) = some sites := by
    simpa only [walk, walkOperations, notLambda, notLet, isMatch] using accepted
  exact walkMatch_sites_originate_from_scrutinee_and_cases fuel definitions env head scrutinee
    cases sites matchAccepted scrutineeOrigin
    (fun childSites childAccepted =>
      walkCases_sites_originate_from_case_nodes fuel definitions env cases childSites
        caseWalkOrigin childAccepted)

/-- For a lambda-shaped annotated node, provenance for the recursively walked
body lifts to the enclosing source list. Parameter binding changes the
environment but leaves each emitted atom's spelling and selected identity
attached to its source position. -/
theorem walk_lambda_sites_originate_from_body
    (fuel : Nat) (definitions : Definitions) (env inner : Environment)
    (head annotation body : Node) (parameters : List Node) (sites : List Site)
    (isLambda : named head "lambda" = true)
    (parametersBound : bindParameters parameters env = some inner)
    (accepted : walk (fuel + 1) definitions env
      (.list [head, .list parameters, annotation, body]) = some sites)
    (bodyOrigin : ∀ childSites, walk fuel definitions inner body = some childSites →
      ∀ site, site ∈ childSites → SiteOriginatesFromNode body site) :
    ∀ site, site ∈ sites →
      SiteOriginatesFromNode (.list [head, .list parameters, annotation, body]) site := by
  have bodyAccepted : walk fuel definitions inner body = some sites := by
    simpa [walk, walkOperations, isLambda, parametersBound] using accepted
  intro site siteMember
  exact SiteOriginatesFromNode.list_child (by simp)
    (bodyOrigin sites bodyAccepted site siteMember)

/-- A `let` emits sites from its binding values followed by sites from its
body.  This constructor lemma composes those two source witnesses at the
enclosing node while leaving the environment-sensitive walks explicit. -/
private theorem site_mem_append_iff_let (left right : List Site) (site : Site) :
    site ∈ left ++ right ↔ site ∈ left ∨ site ∈ right := by
  induction left with
  | nil => simp
  | cons head tail ih => simp [ih, or_assoc]

theorem walk_let_sites_originate_from_bindings_and_body
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head bindingsNode body : Node) (bindings : List Node) (sites : List Site)
    (isLet : named head "let" = true)
    (notLambda : named head "lambda" = false)
    (bindingsNodeEq : bindingsNode = .list bindings)
    (accepted : walk (fuel + 1) definitions env
      (.list [head, bindingsNode, body]) = some sites)
    (bindingsWalkOrigin : ∀ subfuel, subfuel ≤ fuel →
      ∀ currentEnv tree childSites,
        tree ∈ bindingValueNodes bindings →
        walk subfuel definitions currentEnv tree = some childSites →
          ∀ site, site ∈ childSites → SiteOriginatesFromNode tree site)
    (bodyOrigin : ∀ final childSites,
      walk fuel definitions final body = some childSites →
        ∀ site, site ∈ childSites → SiteOriginatesFromNode body site) :
    ∀ site, site ∈ sites →
      SiteOriginatesFromNode (.list [head, bindingsNode, body]) site := by
  have walkEq : walk (fuel + 1) definitions env
      (.list [head, .list bindings, body]) = some sites := by
    simpa [bindingsNodeEq] using accepted
  have component : ∃ bindingSites,
      ∃ final, walkBindings fuel definitions env env bindings = some (bindingSites, final) ∧
      ∃ bodySites, walk fuel definitions final body = some bodySites ∧
        bindingSites ++ bodySites = sites := by
    simp [walk, walkOperations, notLambda, isLet] at walkEq
    rcases walkEq with ⟨pair, hBindings, bodyData⟩
    rcases bodyData with ⟨bodySites, hBody, hSites⟩
    cases pair with
    | mk bindingSites final =>
        exact ⟨bindingSites, final, by simpa [walk] using hBindings,
          bodySites, by simpa [walk] using hBody, hSites⟩
  obtain ⟨bindingSites, final, bindingAccepted, bodySites, bodyAccepted, sitesEq⟩ := component
  have bindingOrigins := walkBindings_sites_originate_from_source fuel definitions env env
    bindings bindingSites final bindingsWalkOrigin bindingAccepted
  intro site siteMember
  have joined : site ∈ bindingSites ++ bodySites := by simpa [sitesEq] using siteMember
  rcases (site_mem_append_iff_let _ _ _).mp joined with fromBinding | fromBody
  · exact SiteOriginatesFromNode.list_child (by simp [bindingsNodeEq])
      (bindingOrigins site fromBinding)
  · exact SiteOriginatesFromNode.list_child (by simp) (bodyOrigin final bodySites bodyAccepted site
      fromBody)

theorem walk_lambda_sites_lexical_of_body
    (fuel : Nat) (definitions : Definitions) (env inner : Environment)
    (head annotation body : Node) (parameters : List Node) (sites : List Site)
    (isLambda : named head "lambda" = true)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (parametersBound : bindParameters parameters env = some inner)
    (accepted : walk (fuel + 1) definitions env
      (.list [head, .list parameters, annotation, body]) = some sites)
    (bodyLexical : ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment → Lexical.identifier binding.name = true) →
      ∀ childSites, walk fuel definitions localEnvironment body = some childSites →
        SiteEnvironmentsLexical childSites) :
    SiteEnvironmentsLexical sites := by
  have innerLexical := bindParameters_lexical parameters env inner
    environmentLexical parametersBound
  have bodyAccepted : walk fuel definitions inner body = some sites := by
    simpa [walk, walkOperations, isLambda, parametersBound] using accepted
  exact bodyLexical inner innerLexical sites bodyAccepted

theorem walk_let_sites_lexical_of_bindings_and_body
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head bindingsNode body : Node) (bindings : List Node) (sites : List Site)
    (isLet : named head "let" = true)
    (notLambda : named head "lambda" = false)
    (bindingsNodeEq : bindingsNode = .list bindings)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (accepted : walk (fuel + 1) definitions env
      (.list [head, bindingsNode, body]) = some sites)
    (walkLexical : ∀ subfuel, subfuel ≤ fuel → ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment → Lexical.identifier binding.name = true) →
      ∀ tree childSites, walk subfuel definitions localEnvironment tree = some childSites →
        SiteEnvironmentsLexical childSites) :
    SiteEnvironmentsLexical sites := by
  have walkEq : walk (fuel + 1) definitions env
      (.list [head, .list bindings, body]) = some sites := by
    simpa [bindingsNodeEq] using accepted
  have component : ∃ bindingSites final bodySites,
      walkBindings fuel definitions env env bindings = some (bindingSites, final) ∧
      walk fuel definitions final body = some bodySites ∧
      bindingSites ++ bodySites = sites := by
    simp [walk, walkOperations, notLambda, isLet] at walkEq
    rcases walkEq with ⟨pair, pairAccepted⟩
    rcases pairAccepted with ⟨bindingsAccepted, bodyData⟩
    rcases bodyData with ⟨bodySites, bodyAccepted, sitesEq⟩
    cases pair with
    | mk bindingSites final =>
        exact ⟨bindingSites, final, bodySites,
          by simpa [walk] using bindingsAccepted,
          by simpa [walk] using bodyAccepted, sitesEq⟩
  obtain ⟨bindingSites, final, bodySites, bindingsAccepted, bodyAccepted, sitesEq⟩ := component
  have bindingSitesLexical := walkBindings_sites_lexical_of_walk fuel definitions env env
    bindings bindingSites final environmentLexical
    (fun subfuel subfuelBound localEnvironment localLexical tree childSites childAccepted =>
      walkLexical subfuel (by omega) localEnvironment localLexical tree childSites childAccepted)
    bindingsAccepted
  have finalLexical := walkBindings_final_environment_lexical fuel definitions env env
    bindings bindingSites final environmentLexical environmentLexical bindingsAccepted
  have bodySitesLexical := walkLexical fuel (by omega) final finalLexical body bodySites bodyAccepted
  intro site siteMember binding bindingMember
  have memberAppend : site ∈ bindingSites ++ bodySites := by
    rw [sitesEq]
    exact siteMember
  rcases (site_mem_append_iff_let _ _ _).mp memberAppend with fromBinding | fromBody
  · exact bindingSitesLexical site fromBinding binding bindingMember
  · exact bodySitesLexical site fromBody binding bindingMember

/-- A successful `let` walk includes every site emitted by its body walk,
using the final environment produced by its bindings. -/
theorem walk_let_body_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head bindingsNode body : Node) (bindings : List Node) (sites : List Site)
    (isLet : named head "let" = true)
    (notLambda : named head "lambda" = false)
    (bindingsNodeEq : bindingsNode = .list bindings)
    (accepted : walk (fuel + 1) definitions env
      (.list [head, bindingsNode, body]) = some sites) :
    ∃ bindingSites final bodySites,
      walkBindings fuel definitions env env bindings = some (bindingSites, final) ∧
      walk fuel definitions final body = some bodySites ∧
      (∀ site, site ∈ bindingSites → site ∈ sites) ∧
      ∀ site, site ∈ bodySites → site ∈ sites := by
  have walkEq : walk (fuel + 1) definitions env
      (.list [head, .list bindings, body]) = some sites := by
    simpa [bindingsNodeEq] using accepted
  have component : ∃ bindingSites final bodySites,
      walkBindings fuel definitions env env bindings = some (bindingSites, final) ∧
      walk fuel definitions final body = some bodySites ∧
      bindingSites ++ bodySites = sites := by
    simp [walk, walkOperations, notLambda, isLet] at walkEq
    rcases walkEq with ⟨pair, pairAccepted⟩
    rcases pairAccepted with ⟨bindingsAccepted, bodyData⟩
    rcases bodyData with ⟨bodySites, bodyAccepted, sitesEq⟩
    cases pair with
    | mk bindingSites final =>
        exact ⟨bindingSites, final, bodySites,
          by simpa [walk] using bindingsAccepted,
          by simpa [walk] using bodyAccepted, sitesEq⟩
  obtain ⟨bindingSites, final, bodySites, bindingsAccepted, bodyAccepted, sitesEq⟩ :=
    component
  refine ⟨bindingSites, final, bodySites, bindingsAccepted, bodyAccepted, ?_, ?_⟩
  · intro site siteMember
    rw [← sitesEq]
    exact (site_mem_append_iff_let _ _ _).mpr (Or.inl siteMember)
  · intro site siteMember
    rw [← sitesEq]
    exact (site_mem_append_iff_let _ _ _).mpr (Or.inr siteMember)

/-- `if` and `begin` preserve the source identity of sites produced by their
branch/sequence children.  The recursive `walkMany` proof is supplied at the
child-list boundary, while this theorem handles the enclosing syntax node. -/
theorem walk_if_sites_originate_from_branches
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : Node) (branches : List Node) (sites : List Site)
    (isSequence : named head "if" = true ∨ named head "begin" = true)
    (priorBranches : named head "lambda" = false ∧ named head "let" = false ∧
      named head "match" = false ∧ named head "type-app" = false ∧
      named head "Nil" = false ∧ named head "None" = false ∧
      named head "Some" = false ∧ named head "Cons" = false)
    (accepted : walk (fuel + 1) definitions env (.list (head :: branches)) = some sites)
    (branchesOrigin : ∀ childSites,
      walkMany fuel definitions env branches = some childSites →
        ∀ site, site ∈ childSites → SiteOriginatesFromNodes branches site) :
    ∀ site, site ∈ sites →
      SiteOriginatesFromNode (.list (head :: branches)) site := by
  have childrenAccepted : walkMany fuel definitions env branches = some sites := by
    simp [walk, walkOperations, isSequence, priorBranches] at accepted ⊢
    exact accepted
  intro site siteMember
  obtain ⟨source, sourceMember, sourceOrigin⟩ :=
    branchesOrigin sites childrenAccepted site siteMember
  exact SiteOriginatesFromNode.list_child (by simp [sourceMember]) sourceOrigin

def walkSpecialHeadNames : List String :=
  ["lambda", "let", "match", "type-app", "Nil", "None", "Some", "Cons",
    "if", "begin"]

private theorem site_mem_append_iff (left right : List Site) (site : Site) :
    site ∈ left ++ right ↔ site ∈ left ∨ site ∈ right := by
  induction left with
  | nil => simp
  | cons head tail ih => simp [ih, or_assoc]

/-- The mutually recursive list walker preserves source provenance: every
emitted site's spelling and selected identity occur together at some atom in
the input node list. The caller supplies the corresponding provenance theorem
for each child walk; recursive list composition is proved here. -/
theorem walkMany_sites_originate_from_nodes
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (trees : List Node) (sites : List Site)
    (walkOrigin : ∀ subfuel, subfuel ≤ fuel → ∀ tree childSites,
      tree ∈ trees → walk subfuel definitions env tree = some childSites →
        ∀ site, site ∈ childSites → SiteOriginatesFromNode tree site)
    (accepted : walkMany fuel definitions env trees = some sites) :
    ∀ site, site ∈ sites → SiteOriginatesFromNodes trees site := by
  induction fuel generalizing trees sites with
  | zero => simp [walkMany, walkOperations] at accepted
  | succ fuel ih =>
      cases trees with
      | nil =>
          simp [walkMany, walkOperations] at accepted
          subst sites
          intro site siteMember
          simp at siteMember
      | cons head tail =>
          change (do
            let headSites ← walk fuel definitions env head
            let tailSites ← walkMany fuel definitions env tail
            pure (headSites ++ tailSites)) = some sites at accepted
          obtain ⟨headSites, headAccepted, tailBind⟩ := Option.bind_eq_some.mp accepted
          obtain ⟨tailSites, tailAccepted, sitesEq⟩ := Option.bind_eq_some.mp tailBind
          have sitesEq' : headSites ++ tailSites = sites := by simpa using sitesEq
          have tailOrigins := ih tail tailSites
            (fun subfuel subfuelBound tree childSites treeMember childAccepted site member =>
              walkOrigin subfuel (by omega) tree childSites
                (List.mem_cons_of_mem head treeMember) childAccepted site member)
            tailAccepted
          intro site siteMember
          have appendMember : site ∈ headSites ++ tailSites := by
            rw [sitesEq']
            exact siteMember
          have appendSides : site ∈ headSites ∨ site ∈ tailSites := by
            exact (site_mem_append_iff _ _ _).mp appendMember
          rcases appendSides with headMember | tailMember
          · obtain ⟨name, selected, contains, nameEq, selectedEq⟩ :=
              walkOrigin fuel (by omega) head headSites (by simp) headAccepted site headMember
            exact ⟨head, by simp, name, selected, contains, nameEq, selectedEq⟩
          · obtain ⟨source, sourceMember, origin⟩ := tailOrigins site tailMember
            exact ⟨source, by simp [sourceMember], origin⟩

inductive WalkManyOccurrence : Nat → List Node → Node → Nat → Prop
  | head (fuel : Nat) (head : Node) (tail : List Node) :
      WalkManyOccurrence (fuel + 1) (head :: tail) head fuel
  | tail (fuel : Nat) (head : Node) (tail : List Node) {tree : Node}
      {subfuel : Nat}
      (occurrence : WalkManyOccurrence fuel tail tree subfuel) :
      WalkManyOccurrence (fuel + 1) (head :: tail) tree subfuel

/-- A binding-value occurrence records the environment used for parallel-let
initializers and the traversal fuel assigned within the binding list. -/
inductive WalkBindingsOccurrence : Nat → Definitions → Environment → Environment →
    List Node → Node → Nat → Prop
  | head (fuel : Nat) (definitions : Definitions) (env inner : Environment)
      (name annotation value : Node) (tail : List Node) (binding : Entry)
      (bindingAccepted : entry name = some binding) :
      WalkBindingsOccurrence (fuel + 1) definitions env inner
        (.list [.list [name, annotation], value] :: tail) value fuel
  | tail (fuel : Nat) (definitions : Definitions) (env inner : Environment)
      (name annotation value : Node) (tail : List Node) (binding : Entry)
      (bindingAccepted : entry name = some binding)
      {tree : Node} {subfuel : Nat}
      (occurrence : WalkBindingsOccurrence fuel definitions env (binding :: inner)
        tail tree subfuel) :
      WalkBindingsOccurrence (fuel + 1) definitions env inner
        (.list [.list [name, annotation], value] :: tail) tree subfuel

inductive WalkCasesOccurrence : Nat → Definitions → Environment → List Node →
    Node → Environment → Nat → Prop
  | head (fuel : Nat) (definitions : Definitions) (env : Environment)
      (constructor : Node) (parameters : List Node) (body : Node) (tail : List Node)
      (inner : Environment)
      (patternsAccepted : bindPatterns parameters env = some inner) :
      WalkCasesOccurrence (fuel + 1) definitions env
        (.list [.list (constructor :: parameters), body] :: tail)
        body inner fuel
  | tail (fuel : Nat) (definitions : Definitions) (env : Environment)
      (constructor : Node) (parameters : List Node) (headBody : Node) (tail : List Node)
      {headInner : Environment} {body : Node} {inner : Environment} {subfuel : Nat}
      (headPatternsAccepted : bindPatterns parameters env = some headInner)
      (occurrence : WalkCasesOccurrence fuel definitions env tail body inner subfuel) :
      WalkCasesOccurrence (fuel + 1) definitions env
        (.list [.list (constructor :: parameters), headBody] :: tail) body inner subfuel

/-- Accepted binding traversal yields an occurrence witness and successful
walk for every initializer listed by `bindingValueNodes`. -/
theorem walkBindings_occurrence_of_value_mem
    (fuel : Nat) (definitions : Definitions) (env inner : Environment)
    (bindings : List Node) (sites : List Site) (final : Environment)
    (value : Node) (valueMember : value ∈ bindingValueNodes bindings)
    (accepted : walkBindings fuel definitions env inner bindings =
      some (sites, final)) :
    ∃ subfuel localSites,
      WalkBindingsOccurrence fuel definitions env inner bindings value subfuel ∧
      walk subfuel definitions env value = some localSites ∧
      ∀ site, site ∈ localSites → site ∈ sites := by
  induction fuel generalizing env inner bindings sites final value with
  | zero => simp [walkBindings, walkOperations] at accepted
  | succ fuel ih =>
      cases bindings with
      | nil => simp [bindingValueNodes] at valueMember
      | cons bindingNode tail =>
          cases bindingNode with
          | atom atom selected => simp [bindingValueNodes] at valueMember
          | list fields =>
              cases fields with
              | nil => simp [bindingValueNodes] at valueMember
              | cons header remainder =>
                  cases header with
                  | atom atom selected => simp [bindingValueNodes] at valueMember
                  | list nameAndType =>
                      cases nameAndType with
                      | nil => simp [bindingValueNodes] at valueMember
                      | cons name rest =>
                          cases rest with
                          | nil => simp [bindingValueNodes] at valueMember
                          | cons annotation extra =>
                              cases extra with
                              | cons _ _ => simp [bindingValueNodes] at valueMember
                              | nil =>
                                  cases remainder with
                                  | nil => simp [bindingValueNodes] at valueMember
                                  | cons initializer remainderTail =>
                                      cases remainderTail with
                                      | cons _ _ => simp [bindingValueNodes] at valueMember
                                      | nil =>
                                          simp only [bindingValueNodes] at valueMember
                                          simp only [walkBindings, walkOperations] at accepted
                                          obtain ⟨binding, bindingAccepted, afterEntry⟩ :=
                                            Option.bind_eq_some.mp accepted
                                          obtain ⟨initializerSites, initializerAccepted,
                                              afterInitializer⟩ :=
                                            Option.bind_eq_some.mp afterEntry
                                          obtain ⟨tailPair, tailAccepted, resultEq⟩ :=
                                            Option.bind_eq_some.mp afterInitializer
                                          cases tailPair with
                                          | mk tailSites tailFinal =>
                                              have resultPair := Option.some.inj resultEq
                                              have sitesEq : initializerSites ++ tailSites = sites :=
                                                congrArg Prod.fst resultPair
                                              have finalEq : tailFinal = final :=
                                                congrArg Prod.snd resultPair
                                              rcases List.mem_cons.mp valueMember with
                                                valueEq | tailMember
                                              · subst value
                                                refine ⟨fuel, initializerSites,
                                                  .head fuel definitions env inner name
                                                    annotation initializer tail binding
                                                    bindingAccepted,
                                                  initializerAccepted, ?_⟩
                                                intro site siteMember
                                                rw [← sitesEq]
                                                exact (site_mem_append_iff_bindings _ _ _).mpr
                                                  (Or.inl siteMember)
                                              · obtain ⟨subfuel, localSites, occurrence,
                                                  localAccepted, localIncluded⟩ :=
                                                  ih env (binding :: inner) tail tailSites
                                                    tailFinal value tailMember tailAccepted
                                                cases finalEq
                                                refine ⟨subfuel, localSites,
                                                  .tail fuel definitions env inner name
                                                    annotation initializer tail binding
                                                    bindingAccepted occurrence,
                                                  localAccepted, ?_⟩
                                                intro site siteMember
                                                have inTail := localIncluded site siteMember
                                                rw [← sitesEq]
                                                exact (site_mem_append_iff_bindings _ _ _).mpr
                                                  (Or.inr inTail)

/-- Every node-level walk result at the fuel assigned by `walkMany` is
included in its concatenated result. The occurrence records the fuel decrease
as the traversal advances through the input list. -/
theorem walkMany_occurrence_sites_mem
    {fuel : Nat} {definitions : Definitions} {env : Environment}
    {trees : List Node} {sites localSites : List Site} {tree : Node}
    {subfuel : Nat}
    (occurrence : WalkManyOccurrence fuel trees tree subfuel)
    (accepted : walkMany fuel definitions env trees = some sites)
    (subwalkAccepted : walk subfuel definitions env tree = some localSites) :
    ∀ site, site ∈ localSites → site ∈ sites := by
  induction occurrence generalizing sites localSites with
  | head fuel head tail =>
      change (do
        let headSites ← walk fuel definitions env head
        let tailSites ← walkMany fuel definitions env tail
        pure (headSites ++ tailSites)) = some sites at accepted
      obtain ⟨headSites, headAccepted, tailBind⟩ := Option.bind_eq_some.mp accepted
      obtain ⟨tailSites, _, sitesEq⟩ := Option.bind_eq_some.mp tailBind
      have sitesEq' : headSites ++ tailSites = sites := by simpa using sitesEq
      have sameSites : localSites = headSites :=
        Option.some.inj (subwalkAccepted.symm.trans headAccepted)
      intro site siteMember
      have inHead : site ∈ headSites := by simpa [sameSites] using siteMember
      rw [← sitesEq']
      exact (site_mem_append_iff _ _ _).mpr (Or.inl inHead)
  | @tail fuel head tail tree subfuel occurrence ih =>
      change (do
        let headSites ← walk fuel definitions env head
        let tailSites ← walkMany fuel definitions env tail
        pure (headSites ++ tailSites)) = some sites at accepted
      obtain ⟨headSites, _, tailBind⟩ := Option.bind_eq_some.mp accepted
      obtain ⟨tailSites, tailAccepted, sitesEq⟩ := Option.bind_eq_some.mp tailBind
      have sitesEq' : headSites ++ tailSites = sites := by simpa using sitesEq
      intro site siteMember
      have inTail : site ∈ tailSites :=
        ih tailAccepted subwalkAccepted site siteMember
      rw [← sitesEq']
      exact (site_mem_append_iff _ _ _).mpr (Or.inr inTail)

/-- Sites from a particular pattern-bound case body occur in the accepted
`walkCases` result. The occurrence records both the body environment and the
fuel assigned at its position. -/
theorem walkCases_occurrence_sites_mem
    {fuel : Nat} {definitions : Definitions} {env : Environment}
    {cases : List Node} {body : Node} {inner : Environment} {subfuel : Nat}
    {sites localSites : List Site}
    (occurrence : WalkCasesOccurrence fuel definitions env cases body inner subfuel)
    (accepted : walkCases fuel definitions env cases = some sites)
    (bodyAccepted : walk subfuel definitions inner body = some localSites) :
    ∀ site, site ∈ localSites → site ∈ sites := by
  induction occurrence generalizing sites localSites with
  | head fuel definitions env constructor parameters body tail inner patternsAccepted =>
      simp only [walkCases, walkOperations] at accepted
      obtain ⟨actualInner, actualPatternsAccepted, afterPatterns⟩ :=
        Option.bind_eq_some.mp accepted
      obtain ⟨bodySites, actualBodyAccepted, afterBody⟩ :=
        Option.bind_eq_some.mp afterPatterns
      obtain ⟨tailSites, _, resultEq⟩ := Option.bind_eq_some.mp afterBody
      have innerEq : actualInner = inner :=
        Option.some.inj (actualPatternsAccepted.symm.trans patternsAccepted)
      subst actualInner
      have sameBodySites : localSites = bodySites := Option.some.inj
        (bodyAccepted.symm.trans actualBodyAccepted)
      have sitesEq : bodySites ++ tailSites = sites := by
        exact Option.some.inj resultEq
      intro site siteMember
      have inBody : site ∈ bodySites := by simpa [sameBodySites] using siteMember
      rw [← sitesEq]
      exact (site_mem_append_iff_bindings _ _ _).mpr (Or.inl inBody)
  | @tail fuel definitions env constructor parameters headBody tail headInner body inner
      subfuel headPatternsAccepted occurrence ih =>
      simp only [walkCases, walkOperations] at accepted
      obtain ⟨actualInner, _, afterPatterns⟩ := Option.bind_eq_some.mp accepted
      obtain ⟨bodySites, _, afterBody⟩ := Option.bind_eq_some.mp afterPatterns
      obtain ⟨tailSites, tailAccepted, resultEq⟩ := Option.bind_eq_some.mp afterBody
      have sitesEq : bodySites ++ tailSites = sites := Option.some.inj resultEq
      intro site siteMember
      have inTail : site ∈ tailSites := ih tailAccepted bodyAccepted site siteMember
      rw [← sitesEq]
      exact (site_mem_append_iff_bindings _ _ _).mpr (Or.inr inTail)

/-- Accepted `walkCases` supplies an indexed occurrence and successful local
walk for every node listed by `matchCaseBodyNodes`. -/
theorem walkCases_occurrence_of_body_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (cases : List Node) (sites : List Site) (body : Node)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (accepted : walkCases fuel definitions env cases = some sites) :
    ∃ inner subfuel localSites,
      WalkCasesOccurrence fuel definitions env cases body inner subfuel ∧
      walk subfuel definitions inner body = some localSites := by
  induction fuel generalizing env cases sites body with
  | zero => simp [walkCases, walkOperations] at accepted
  | succ fuel ih =>
      cases cases with
      | nil => simp [matchCaseBodyNodes] at bodyMember
      | cons caseNode tail =>
          cases caseNode with
          | atom atom selected => simp [matchCaseBodyNodes] at bodyMember
          | list fields =>
              cases fields with
              | nil => simp [matchCaseBodyNodes] at bodyMember
              | cons pattern remainder =>
                  cases pattern with
                  | atom atom selected => simp [matchCaseBodyNodes] at bodyMember
                  | list patternParts =>
                      cases patternParts with
                      | nil => simp [matchCaseBodyNodes] at bodyMember
                      | cons constructor parameters =>
                          cases remainder with
                          | nil => simp [matchCaseBodyNodes] at bodyMember
                          | cons bodyNode rest =>
                              cases rest with
                              | cons _ _ => simp [matchCaseBodyNodes] at bodyMember
                              | nil =>
                                  simp only [matchCaseBodyNodes] at bodyMember
                                  simp only [walkCases, walkOperations] at accepted
                                  obtain ⟨inner, patternAccepted, afterPattern⟩ :=
                                    Option.bind_eq_some.mp accepted
                                  obtain ⟨bodySites, bodyAccepted, afterBody⟩ :=
                                    Option.bind_eq_some.mp afterPattern
                                  obtain ⟨tailSites, tailAccepted, _⟩ :=
                                    Option.bind_eq_some.mp afterBody
                                  rcases List.mem_cons.mp bodyMember with bodyEq | tailMember
                                  · subst body
                                    exact ⟨inner, fuel, bodySites,
                                      .head fuel definitions env constructor parameters
                                        bodyNode tail inner patternAccepted,
                                      bodyAccepted⟩
                                  · obtain ⟨inner, subfuel, localSites, occurrence,
                                        bodyAccepted⟩ :=
                                      ih env tail tailSites body tailMember tailAccepted
                                    exact ⟨inner, subfuel, localSites,
                                      .tail fuel definitions env constructor parameters
                                        bodyNode tail patternAccepted occurrence,
                                      bodyAccepted⟩

/-- A successful `walkMany` supplies both the fuel at which each listed node
is visited and that node's successful walk result. -/
theorem walkMany_occurrence_of_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (trees : List Node) (sites : List Site) (tree : Node)
    (treeMember : tree ∈ trees)
    (accepted : walkMany (fuel + 1) definitions env trees = some sites) :
    ∃ subfuel localSites,
      WalkManyOccurrence (fuel + 1) trees tree subfuel ∧
        walk subfuel definitions env tree = some localSites := by
  induction fuel generalizing trees sites tree with
  | zero =>
      cases trees with
      | nil => simp at treeMember
      | cons head tail => simp [walkMany, walkOperations] at accepted
  | succ fuel ih =>
      cases trees with
      | nil => simp at treeMember
      | cons head tail =>
          have accepted' : (do
              let headSites ← walk (fuel + 1) definitions env head
              let tailSites ← walkMany (fuel + 1) definitions env tail
              pure (headSites ++ tailSites)) = some sites := by
            change (do
              let headSites ← walk (fuel + 1) definitions env head
              let tailSites ← walkMany (fuel + 1) definitions env tail
              pure (headSites ++ tailSites)) = some sites at accepted
            exact accepted
          obtain ⟨headSites, headAccepted, tailBind⟩ :=
            Option.bind_eq_some.mp accepted'
          obtain ⟨tailSites, tailAccepted, _⟩ := Option.bind_eq_some.mp tailBind
          cases treeMember with
          | head => exact ⟨fuel + 1, headSites, .head (fuel + 1) tree tail, headAccepted⟩
          | tail _ member =>
              obtain ⟨subfuel, localSites, occurrence, subwalkAccepted⟩ :=
                ih tail tailSites tree member tailAccepted
              exact ⟨subfuel, localSites, .tail (fuel + 1) head tail occurrence,
                subwalkAccepted⟩

def walkOrdinaryHead (head : Node) : Prop :=
  ∀ name, name ∈ walkSpecialHeadNames → named head name = false

/-- For every branch node selected from an accepted `if` or `begin`, the
enclosing walk contains all sites from that branch's assigned-fuel walk. -/
theorem walk_if_branch_occurrence_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : Node) (branches : List Node) (sites : List Site) (branch : Node)
    (isSequence : named head "if" = true ∨ named head "begin" = true)
    (priorBranches : named head "lambda" = false ∧ named head "let" = false ∧
      named head "match" = false ∧ named head "type-app" = false ∧
      named head "Nil" = false ∧ named head "None" = false ∧
      named head "Some" = false ∧ named head "Cons" = false)
    (branchMember : branch ∈ branches)
    (accepted : walk (fuel + 2) definitions env (.list (head :: branches)) = some sites) :
    ∃ subfuel branchSites,
      walk subfuel definitions env branch = some branchSites ∧
        ∀ site, site ∈ branchSites → site ∈ sites := by
  have branchesAccepted : walkMany (fuel + 1) definitions env branches = some sites := by
    simpa [walk, walkOperations, isSequence, priorBranches] using accepted
  obtain ⟨subfuel, branchSites, occurrence, branchAccepted⟩ :=
    walkMany_occurrence_of_mem fuel definitions env branches sites branch branchMember
      branchesAccepted
  exact ⟨subfuel, branchSites, branchAccepted,
    walkMany_occurrence_sites_mem occurrence branchesAccepted branchAccepted⟩

/-- The same assigned-fuel site inclusion for any node in an ordinary
application. The ordinary-head condition ensures the dispatcher delegates the
complete head-and-arguments list to `walkMany`. -/
theorem walk_ordinary_child_occurrence_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : Node) (arguments : List Node) (sites : List Site) (child : Node)
    (ordinaryHead : walkOrdinaryHead head)
    (childMember : child ∈ head :: arguments)
    (accepted : walk (fuel + 2) definitions env (.list (head :: arguments)) = some sites) :
    ∃ subfuel childSites,
      walk subfuel definitions env child = some childSites ∧
        ∀ site, site ∈ childSites → site ∈ sites := by
  have notLambda := ordinaryHead "lambda" (by simp [walkSpecialHeadNames])
  have notLet := ordinaryHead "let" (by simp [walkSpecialHeadNames])
  have notMatch := ordinaryHead "match" (by simp [walkSpecialHeadNames])
  have notTypeApp := ordinaryHead "type-app" (by simp [walkSpecialHeadNames])
  have notNil := ordinaryHead "Nil" (by simp [walkSpecialHeadNames])
  have notNone := ordinaryHead "None" (by simp [walkSpecialHeadNames])
  have notSome := ordinaryHead "Some" (by simp [walkSpecialHeadNames])
  have notCons := ordinaryHead "Cons" (by simp [walkSpecialHeadNames])
  have notIf := ordinaryHead "if" (by simp [walkSpecialHeadNames])
  have notBegin := ordinaryHead "begin" (by simp [walkSpecialHeadNames])
  have accepted' := accepted
  simp [walk, walkOperations, notLambda, notLet, notMatch, notTypeApp,
    notNil, notNone, notSome, notCons, notIf, notBegin] at accepted'
  obtain ⟨headSites, headAccepted, tailSites, tailAccepted, sitesEq⟩ := accepted'
  have childrenAccepted : walkMany (fuel + 1) definitions env (head :: arguments) =
      some sites := by
    change (do
      let headSites ← walk fuel definitions env head
      let tailSites ← walkMany fuel definitions env arguments
      pure (headSites ++ tailSites)) = some sites
    change walk fuel definitions env head = some headSites at headAccepted
    change walkMany fuel definitions env arguments = some tailSites at tailAccepted
    rw [headAccepted, tailAccepted]
    simpa using sitesEq
  obtain ⟨subfuel, childSites, occurrence, childAccepted⟩ :=
    walkMany_occurrence_of_mem fuel definitions env (head :: arguments) sites child
      childMember childrenAccepted
  exact ⟨subfuel, childSites, childAccepted,
    walkMany_occurrence_sites_mem occurrence childrenAccepted childAccepted⟩

/-- The ordinary-application child inclusion lemma at arbitrary input fuel.
Successful walking rules out the two insufficient fuel cases. -/
theorem walk_ordinary_child_occurrence_sites_mem_at_fuel
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : Node) (arguments : List Node) (sites : List Site) (child : Node)
    (ordinaryHead : walkOrdinaryHead head)
    (childMember : child ∈ head :: arguments)
    (accepted : walk fuel definitions env (.list (head :: arguments)) = some sites) :
    ∃ subfuel childSites,
      walk subfuel definitions env child = some childSites ∧
        ∀ site, site ∈ childSites → site ∈ sites := by
  cases fuel with
  | zero => simp [walk, walkOperations] at accepted
  | succ fuel =>
      cases fuel with
      | zero =>
          have notLambda := ordinaryHead "lambda" (by simp [walkSpecialHeadNames])
          have notLet := ordinaryHead "let" (by simp [walkSpecialHeadNames])
          have notMatch := ordinaryHead "match" (by simp [walkSpecialHeadNames])
          have notTypeApp := ordinaryHead "type-app" (by simp [walkSpecialHeadNames])
          have notNil := ordinaryHead "Nil" (by simp [walkSpecialHeadNames])
          have notNone := ordinaryHead "None" (by simp [walkSpecialHeadNames])
          have notSome := ordinaryHead "Some" (by simp [walkSpecialHeadNames])
          have notCons := ordinaryHead "Cons" (by simp [walkSpecialHeadNames])
          have notIf := ordinaryHead "if" (by simp [walkSpecialHeadNames])
          have notBegin := ordinaryHead "begin" (by simp [walkSpecialHeadNames])
          simp [walk, walkOperations, notLambda, notLet, notMatch, notTypeApp,
            notNil, notNone, notSome, notCons, notIf, notBegin] at accepted
      | succ fuel =>
          exact walk_ordinary_child_occurrence_sites_mem fuel definitions env head
            arguments sites child ordinaryHead childMember accepted

/-- A successful type application provides its function walk at the fuel
assigned by the dispatcher, at any parent fuel. -/
theorem walk_typeApp_function_occurrence_sites_mem_at_fuel
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head function : Node) (rest : List Node) (sites : List Site)
    (isTypeApp : named head "type-app" = true)
    (notLambda : named head "lambda" = false)
    (notLet : named head "let" = false)
    (notMatch : named head "match" = false)
    (accepted : walk fuel definitions env
      (.list (head :: function :: rest)) = some sites) :
    ∃ subfuel functionSites,
      walk subfuel definitions env function = some functionSites ∧
      ∀ site, site ∈ functionSites → site ∈ sites := by
  cases fuel with
  | zero => simp [walk, walkOperations] at accepted
  | succ fuel =>
      have functionAccepted : walk fuel definitions env function = some sites := by
        simpa [walk, walkOperations, isTypeApp, notLambda, notLet, notMatch] using
          accepted
      exact ⟨fuel, sites, functionAccepted, fun _ siteMember => siteMember⟩

/-- A successful `if` or `begin` walk supplies the selected branch walk at
arbitrary input fuel. -/
theorem walk_sequence_branch_occurrence_sites_mem_at_fuel
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : Node) (branches : List Node) (sites : List Site) (branch : Node)
    (isSequence : named head "if" = true ∨ named head "begin" = true)
    (priorBranches : named head "lambda" = false ∧ named head "let" = false ∧
      named head "match" = false ∧ named head "type-app" = false ∧
      named head "Nil" = false ∧ named head "None" = false ∧
      named head "Some" = false ∧ named head "Cons" = false)
    (branchMember : branch ∈ branches)
    (accepted : walk fuel definitions env (.list (head :: branches)) = some sites) :
    ∃ subfuel branchSites,
      walk subfuel definitions env branch = some branchSites ∧
      ∀ site, site ∈ branchSites → site ∈ sites := by
  cases fuel with
  | zero => simp [walk, walkOperations] at accepted
  | succ fuel =>
      cases fuel with
      | zero =>
          cases branches with
          | nil => cases branchMember
          | cons first rest =>
              simp [walk, walkOperations, isSequence, priorBranches] at accepted
      | succ fuel =>
          exact walk_if_branch_occurrence_sites_mem fuel definitions env head
            branches sites branch isSequence priorBranches branchMember accepted

/-- A successful lambda walk provides its parameter-bound environment and
the body walk at the assigned fuel. -/
theorem walk_lambda_body_occurrence_sites_mem_at_fuel
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head annotation body : Node) (parameters : List Node) (sites : List Site)
    (isLambda : named head "lambda" = true)
    (accepted : walk fuel definitions env
      (.list [head, .list parameters, annotation, body]) = some sites) :
    ∃ inner,
      bindParameters parameters env = some inner ∧
      walk (fuel - 1) definitions inner body = some sites := by
  cases fuel with
  | zero => simp [walk, walkOperations] at accepted
  | succ fuel =>
      simp only [walk, walkOperations, isLambda] at accepted
      obtain ⟨inner, parametersAccepted, bodyAccepted⟩ :=
        Option.bind_eq_some.mp accepted
      exact ⟨inner, parametersAccepted, by simpa using bodyAccepted⟩

/-- A successful let walk exposes the initializer traversal, final parallel-let
environment, and body walk at arbitrary parent fuel. -/
theorem walk_let_body_occurrence_sites_mem_at_fuel
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head bindingsNode body : Node) (bindings : List Node) (sites : List Site)
    (isLet : named head "let" = true)
    (notLambda : named head "lambda" = false)
    (bindingsNodeEq : bindingsNode = .list bindings)
    (accepted : walk fuel definitions env
      (.list [head, bindingsNode, body]) = some sites) :
    ∃ bindingSites final bodySites,
      walkBindings (fuel - 1) definitions env env bindings = some (bindingSites, final) ∧
      walk (fuel - 1) definitions final body = some bodySites ∧
      (∀ site, site ∈ bindingSites → site ∈ sites) ∧
      ∀ site, site ∈ bodySites → site ∈ sites := by
  cases fuel with
  | zero => simp [walk, walkOperations] at accepted
  | succ fuel =>
      simpa using walk_let_body_sites_mem fuel definitions env head bindingsNode body
        bindings sites isLet notLambda bindingsNodeEq accepted

/-- A path through recursive child positions. The source and destination
environments are explicit so lambda edges can extend the environment. -/
inductive WalkChildPath : Node → Node → Prop
  | child {head : Node} {arguments : List Node} {child : Node}
      (ordinaryHead : walkOrdinaryHead head)
      (childMember : child ∈ head :: arguments) :
      WalkChildPath (.list (head :: arguments)) child
  | typeAppFunction {head function : Node} {rest : List Node}
      (isTypeApp : named head "type-app" = true)
      (notLambda : named head "lambda" = false)
      (notLet : named head "let" = false)
      (notMatch : named head "match" = false) :
      WalkChildPath (.list (head :: function :: rest)) function
  | sequenceBranch {head branch : Node} {branches : List Node}
      (isSequence : named head "if" = true ∨ named head "begin" = true)
      (priorBranches : named head "lambda" = false ∧ named head "let" = false ∧
        named head "match" = false ∧ named head "type-app" = false ∧
        named head "Nil" = false ∧ named head "None" = false ∧
        named head "Some" = false ∧ named head "Cons" = false)
      (branchMember : branch ∈ branches) :
      WalkChildPath (.list (head :: branches)) branch
  | trans {parent middle child : Node}
      (outer : WalkChildPath parent middle)
      (inner : WalkChildPath middle child) :
      WalkChildPath parent child

/-- Every descendant selected by a `WalkChildPath` has a successful
assigned-fuel walk, and its sites remain in the root walk result. -/
theorem walk_child_path_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (parent child : Node) (sites : List Site)
    (path : WalkChildPath parent child)
    (accepted : walk fuel definitions env parent = some sites) :
    ∃ subfuel childSites,
      walk subfuel definitions env child = some childSites ∧
      ∀ site, site ∈ childSites → site ∈ sites := by
  induction path generalizing fuel sites with
  | @child head arguments child ordinaryHead childMember =>
      exact walk_ordinary_child_occurrence_sites_mem_at_fuel fuel definitions env
        head arguments sites child ordinaryHead childMember accepted
  | @typeAppFunction head function rest isTypeApp notLambda notLet notMatch =>
      exact walk_typeApp_function_occurrence_sites_mem_at_fuel fuel definitions env
        head function rest sites isTypeApp notLambda notLet notMatch accepted
  | @sequenceBranch head branch branches isSequence priorBranches branchMember =>
      exact walk_sequence_branch_occurrence_sites_mem_at_fuel fuel definitions env
        head branches sites branch isSequence priorBranches branchMember accepted
  | @trans parent middle child outer inner ihOuter ihInner =>
      obtain ⟨middleFuel, middleSites, middleAccepted, middleIncluded⟩ :=
        ihOuter fuel sites accepted
      obtain ⟨childFuel, childSites, childAccepted, childIncluded⟩ :=
        ihInner middleFuel middleSites middleAccepted
      exact ⟨childFuel, childSites, childAccepted, fun site siteMember =>
        middleIncluded site (childIncluded site siteMember)⟩

/-- A successful type application emits exactly the sites from its function
child walk, so child-site membership transfers without changing the site list. -/
theorem walk_typeApp_function_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head function : Node) (rest : List Node) (sites childSites : List Site)
    (isTypeApp : named head "type-app" = true)
    (notLambda : named head "lambda" = false)
    (notLet : named head "let" = false)
    (notMatch : named head "match" = false)
    (accepted : walk (fuel + 1) definitions env
      (.list (head :: function :: rest)) = some sites)
    (childAccepted : walk fuel definitions env function = some childSites) :
    ∀ site, site ∈ childSites → site ∈ sites := by
  have functionAccepted : walk fuel definitions env function = some sites := by
    simpa [walk, walkOperations, notLambda, notLet, notMatch, isTypeApp] using accepted
  have sitesEquality : childSites = sites :=
    Option.some.inj (childAccepted.symm.trans functionAccepted)
  intro site siteMember
  simpa [sitesEquality] using siteMember

/-- Lambda body sites are retained verbatim after the parameter environment
has been installed. This lets a recursive proof carry child membership through
the binding-context change. -/
theorem walk_lambda_body_sites_mem
    (fuel : Nat) (definitions : Definitions) (env inner : Environment)
    (head annotation body : Node) (parameters : List Node)
    (sites bodySites : List Site)
    (isLambda : named head "lambda" = true)
    (parametersBound : bindParameters parameters env = some inner)
    (accepted : walk (fuel + 1) definitions env
      (.list [head, .list parameters, annotation, body]) = some sites)
    (bodyAccepted : walk fuel definitions inner body = some bodySites) :
    ∀ site, site ∈ bodySites → site ∈ sites := by
  have bodyAcceptedExact : walk fuel definitions inner body = some sites := by
    simpa [walk, walkOperations, isLambda, parametersBound] using accepted
  have sitesEquality : bodySites = sites :=
    Option.some.inj (bodyAccepted.symm.trans bodyAcceptedExact)
  intro site siteMember
  simpa [sitesEquality] using siteMember

/-- The scrutinee sites of a successful `match` are part of the enclosing
site list; case-body sites occupy the second append segment. -/
theorem walk_match_scrutinee_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head scrutinee : Node) (cases : List Node) (sites : List Site)
    (isMatch : named head "match" = true)
    (notLambda : named head "lambda" = false)
    (notLet : named head "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (head :: scrutinee :: cases)) = some sites) :
    ∃ scrutineeSites,
      walk fuel definitions env scrutinee = some scrutineeSites ∧
      ∀ site, site ∈ scrutineeSites → site ∈ sites := by
  have matchAccepted : walkMatch (fuel + 1) definitions env
      (head :: scrutinee :: cases) = some sites := by
    simpa only [walk, walkOperations, notLambda, notLet, isMatch] using accepted
  have components : ∃ scrutineeSites caseSites,
      walk fuel definitions env scrutinee = some scrutineeSites ∧
      walkCases fuel definitions env cases = some caseSites ∧
      scrutineeSites ++ caseSites = sites := by
    simp [walkMatch, walkOperations] at matchAccepted
    rcases matchAccepted with ⟨scrutineeSites, scrutineeAccepted, afterScrutinee⟩
    rcases afterScrutinee with ⟨caseSites, casesAccepted, resultEq⟩
    exact ⟨scrutineeSites, caseSites, by simpa [walk] using scrutineeAccepted,
      by simpa [walkCases] using casesAccepted, resultEq⟩
  obtain ⟨scrutineeSites, caseSites, scrutineeAccepted, casesAccepted, sitesEq⟩ :=
    components
  refine ⟨scrutineeSites, scrutineeAccepted, ?_⟩
  intro site siteMember
  rw [← sitesEq]
  exact (site_mem_append_iff_bindings _ _ _).mpr (Or.inl siteMember)

/-- The case-walker segment of a successful `match` is included in the
enclosing site list. This exposes the aggregate case body evidence to the
recursive match decoder. -/
theorem walk_match_case_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head scrutinee : Node) (cases : List Node) (sites : List Site)
    (isMatch : named head "match" = true)
    (notLambda : named head "lambda" = false)
    (notLet : named head "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (head :: scrutinee :: cases)) = some sites) :
    ∃ scrutineeSites caseSites,
      walk fuel definitions env scrutinee = some scrutineeSites ∧
      walkCases fuel definitions env cases = some caseSites ∧
      ∀ site, site ∈ caseSites → site ∈ sites := by
  have matchAccepted : walkMatch (fuel + 1) definitions env
      (head :: scrutinee :: cases) = some sites := by
    simpa only [walk, walkOperations, notLambda, notLet, isMatch] using accepted
  have components : ∃ scrutineeSites caseSites,
      walk fuel definitions env scrutinee = some scrutineeSites ∧
      walkCases fuel definitions env cases = some caseSites ∧
      scrutineeSites ++ caseSites = sites := by
    simp [walkMatch, walkOperations] at matchAccepted
    rcases matchAccepted with ⟨scrutineeSites, scrutineeAccepted, afterScrutinee⟩
    rcases afterScrutinee with ⟨caseSites, casesAccepted, resultEq⟩
    exact ⟨scrutineeSites, caseSites, by simpa [walk] using scrutineeAccepted,
      by simpa [walkCases] using casesAccepted, resultEq⟩
  obtain ⟨scrutineeSites, caseSites, scrutineeAccepted, casesAccepted, sitesEq⟩ :=
    components
  refine ⟨scrutineeSites, caseSites, scrutineeAccepted, casesAccepted, ?_⟩
  intro site siteMember
  rw [← sitesEq]
  exact (site_mem_append_iff_bindings _ _ _).mpr (Or.inr siteMember)

/-- A particular pattern-bound case body lifts through both the case-list walk
and the enclosing match walk. -/
theorem walk_match_case_body_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head scrutinee body : Node) (cases : List Node) (inner : Environment)
    (subfuel : Nat) (sites localSites : List Site)
    (isMatch : named head "match" = true)
    (notLambda : named head "lambda" = false)
    (notLet : named head "let" = false)
    (occurrence : WalkCasesOccurrence fuel definitions env cases body inner subfuel)
    (bodyAccepted : walk subfuel definitions inner body = some localSites)
    (accepted : walk (fuel + 2) definitions env
      (.list (head :: scrutinee :: cases)) = some sites) :
    ∀ site, site ∈ localSites → site ∈ sites := by
  obtain ⟨_, caseSites, _, casesAccepted, casesIncluded⟩ :=
    walk_match_case_sites_mem fuel definitions env head scrutinee cases sites
      isMatch notLambda notLet accepted
  have bodyIncluded := walkCases_occurrence_sites_mem occurrence casesAccepted bodyAccepted
  intro site siteMember
  exact casesIncluded site (bodyIncluded site siteMember)

/-- A body listed by `matchCaseBodyNodes` is walked in its pattern-bound
environment, and its sites occur in the enclosing accepted match walk. -/
theorem walk_match_case_body_member_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head scrutinee body : Node) (cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (isMatch : named head "match" = true)
    (notLambda : named head "lambda" = false)
    (notLet : named head "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (head :: scrutinee :: cases)) = some sites) :
    ∃ inner subfuel localSites,
      walk subfuel definitions inner body = some localSites ∧
      ∀ site, site ∈ localSites → site ∈ sites := by
  obtain ⟨_, caseSites, _, casesAccepted, _⟩ :=
    walk_match_case_sites_mem fuel definitions env head scrutinee cases sites
      isMatch notLambda notLet accepted
  obtain ⟨inner, subfuel, localSites, occurrence, bodyAccepted⟩ :=
    walkCases_occurrence_of_body_mem fuel definitions env cases caseSites body
      bodyMember casesAccepted
  exact ⟨inner, subfuel, localSites, bodyAccepted,
    walk_match_case_body_sites_mem fuel definitions env head scrutinee body cases
      inner subfuel sites localSites isMatch notLambda notLet occurrence
      bodyAccepted accepted⟩

/-- Lift sites from a direct child of an ordinary-application case body into
the enclosing accepted match walk. -/
theorem walk_match_case_ordinary_child_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body applicationHead child : Node)
    (cases arguments : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = .list (applicationHead :: arguments))
    (ordinaryHead : walkOrdinaryHead applicationHead)
    (childMember : child ∈ applicationHead :: arguments)
    (isMatch : named matchHead "match" = true)
    (notLambda : named matchHead "lambda" = false)
    (notLet : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ inner subfuel childSites,
      walk subfuel definitions inner child = some childSites ∧
      ∀ site, site ∈ childSites → site ∈ sites := by
  obtain ⟨inner, bodyFuel, bodySites, bodyAccepted, bodyIncluded⟩ :=
    walk_match_case_body_member_sites_mem fuel definitions env matchHead scrutinee
      body cases sites bodyMember isMatch notLambda notLet accepted
  rw [bodyShape] at bodyAccepted
  obtain ⟨subfuel, childSites, childAccepted, childIncluded⟩ :=
    walk_ordinary_child_occurrence_sites_mem_at_fuel bodyFuel definitions inner
      applicationHead arguments bodySites child ordinaryHead childMember bodyAccepted
  exact ⟨inner, subfuel, childSites, childAccepted, fun site siteMember =>
    bodyIncluded site (childIncluded site siteMember)⟩

/-- Lift any finite environment-preserving child path inside a listed
match-case body to the enclosing accepted match's sites. -/
theorem walk_match_case_child_path_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body parent child : Node)
    (cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = parent)
    (path : WalkChildPath parent child)
    (isMatch : named matchHead "match" = true)
    (notLambda : named matchHead "lambda" = false)
    (notLet : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ inner subfuel childSites,
      walk subfuel definitions inner child = some childSites ∧
      ∀ site, site ∈ childSites → site ∈ sites := by
  obtain ⟨inner, bodyFuel, bodySites, bodyAccepted, bodyIncluded⟩ :=
    walk_match_case_body_member_sites_mem fuel definitions env matchHead scrutinee
      body cases sites bodyMember isMatch notLambda notLet accepted
  rw [bodyShape] at bodyAccepted
  obtain ⟨subfuel, childSites, childAccepted, childIncluded⟩ :=
    walk_child_path_sites_mem bodyFuel definitions inner parent child
      bodySites path bodyAccepted
  exact ⟨inner, subfuel, childSites, childAccepted, fun site siteMember =>
    bodyIncluded site (childIncluded site siteMember)⟩

/-- Lift the body of a lambda that is itself a listed match-case body into
the enclosing match walk, retaining both binder environments. -/
theorem walk_match_case_lambda_body_member_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body lambdaHead annotation lambdaBody : Node)
    (parameters : List Node) (cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = .list [lambdaHead, .list parameters, annotation, lambdaBody])
    (isLambda : named lambdaHead "lambda" = true)
    (isMatch : named matchHead "match" = true)
    (notLambda : named matchHead "lambda" = false)
    (notLet : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ caseEnv lambdaEnv subfuel bodySites,
      bindParameters parameters caseEnv = some lambdaEnv ∧
      walk subfuel definitions lambdaEnv lambdaBody = some bodySites ∧
      ∀ site, site ∈ bodySites → site ∈ sites := by
  obtain ⟨caseEnv, caseFuel, caseBodySites, caseBodyAccepted, caseBodyIncluded⟩ :=
    walk_match_case_body_member_sites_mem fuel definitions env matchHead scrutinee
      body cases sites bodyMember isMatch notLambda notLet accepted
  rw [bodyShape] at caseBodyAccepted
  obtain ⟨lambdaEnv, parametersAccepted, lambdaBodyAccepted⟩ :=
    walk_lambda_body_occurrence_sites_mem_at_fuel caseFuel definitions caseEnv
      lambdaHead annotation lambdaBody parameters caseBodySites isLambda caseBodyAccepted
  exact ⟨caseEnv, lambdaEnv, caseFuel - 1, caseBodySites, parametersAccepted,
    lambdaBodyAccepted, fun site siteMember => caseBodyIncluded site siteMember⟩

/-- Compose a child path inside a lambda body with its binder-extended
environment and the enclosing match-case traversal. -/
theorem walk_match_case_lambda_child_path_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body lambdaHead annotation lambdaBody child : Node)
    (parameters : List Node) (cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = .list [lambdaHead, .list parameters, annotation, lambdaBody])
    (path : WalkChildPath lambdaBody child)
    (isLambda : named lambdaHead "lambda" = true)
    (isMatch : named matchHead "match" = true)
    (notLambda : named matchHead "lambda" = false)
    (notLet : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ (caseEnv lambdaEnv : Environment) (subfuel : Nat) (childSites : List Site),
      walk subfuel definitions lambdaEnv child = some childSites ∧
      ∀ site, site ∈ childSites → site ∈ sites := by
  obtain ⟨caseEnv, lambdaEnv, bodyFuel, bodySites, parametersAccepted,
      bodyAccepted, bodyIncluded⟩ :=
    walk_match_case_lambda_body_member_sites_mem fuel definitions env matchHead
      scrutinee body lambdaHead annotation lambdaBody parameters cases sites bodyMember
      bodyShape isLambda isMatch notLambda notLet accepted
  obtain ⟨childFuel, childSites, childAccepted, childIncluded⟩ :=
    walk_child_path_sites_mem bodyFuel definitions lambdaEnv lambdaBody child bodySites
      path bodyAccepted
  exact ⟨caseEnv, lambdaEnv, childFuel, childSites, childAccepted,
    fun site siteMember => bodyIncluded site (childIncluded site siteMember)⟩

/-- Lift a let body nested in a match case through the let's final environment
and into the parent match site list. -/
theorem walk_match_case_let_body_member_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body letHead letBody : Node)
    (bindings : List Node) (cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = .list [letHead, .list bindings, letBody])
    (isLet : named letHead "let" = true)
    (notLambda : named letHead "lambda" = false)
    (isMatch : named matchHead "match" = true)
    (notLambdaMatch : named matchHead "lambda" = false)
    (notLetMatch : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ caseEnv final subfuel bindingSites bodySites,
      walkBindings subfuel definitions caseEnv caseEnv bindings =
        some (bindingSites, final) ∧
      walk subfuel definitions final letBody = some bodySites ∧
      ∀ site, site ∈ bodySites → site ∈ sites := by
  obtain ⟨caseEnv, caseFuel, caseBodySites, caseBodyAccepted, caseBodyIncluded⟩ :=
    walk_match_case_body_member_sites_mem fuel definitions env matchHead scrutinee
      body cases sites bodyMember isMatch notLambdaMatch notLetMatch accepted
  rw [bodyShape] at caseBodyAccepted
  obtain ⟨bindingSites, final, letBodySites, bindingsAccepted, letBodyAccepted,
      _, letBodyIncluded⟩ :=
    walk_let_body_occurrence_sites_mem_at_fuel caseFuel definitions caseEnv letHead
      (.list bindings) letBody bindings caseBodySites isLet notLambda rfl caseBodyAccepted
  refine ⟨caseEnv, final, caseFuel - 1, bindingSites, letBodySites,
    bindingsAccepted, letBodyAccepted, ?_⟩
  intro site siteMember
  exact caseBodyIncluded site (letBodyIncluded site siteMember)

/-- Compose a child path in a let body with the final parallel-let environment
and the enclosing match-case traversal. -/
theorem walk_match_case_let_body_child_path_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body letHead letBody child : Node)
    (bindings : List Node) (cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = .list [letHead, .list bindings, letBody])
    (path : WalkChildPath letBody child)
    (isLet : named letHead "let" = true)
    (notLambda : named letHead "lambda" = false)
    (isMatch : named matchHead "match" = true)
    (notLambdaMatch : named matchHead "lambda" = false)
    (notLetMatch : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ (caseEnv final : Environment) (subfuel : Nat) (childSites : List Site),
      walk subfuel definitions final child = some childSites ∧
      ∀ site, site ∈ childSites → site ∈ sites := by
  obtain ⟨caseEnv, final, bodyFuel, bindingSites, bodySites, bindingsAccepted,
      bodyAccepted, bodyIncluded⟩ :=
    walk_match_case_let_body_member_sites_mem fuel definitions env matchHead scrutinee
      body letHead letBody bindings cases sites bodyMember bodyShape isLet notLambda
      isMatch notLambdaMatch notLetMatch accepted
  obtain ⟨childFuel, childSites, childAccepted, childIncluded⟩ :=
    walk_child_path_sites_mem bodyFuel definitions final letBody child bodySites path
      bodyAccepted
  exact ⟨caseEnv, final, childFuel, childSites, childAccepted,
    fun site siteMember => bodyIncluded site (childIncluded site siteMember)⟩

/-- Extract an individual initializer walk from a let nested in a match case
and lift its sites into the parent match result. -/
theorem walk_match_case_let_initializer_member_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body letHead letBody value : Node)
    (bindings : List Node) (cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = .list [letHead, .list bindings, letBody])
    (valueMember : value ∈ bindingValueNodes bindings)
    (isLet : named letHead "let" = true)
    (notLambda : named letHead "lambda" = false)
    (isMatch : named matchHead "match" = true)
    (notLambdaMatch : named matchHead "lambda" = false)
    (notLetMatch : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ caseEnv bindingFuel subfuel localSites,
      WalkBindingsOccurrence bindingFuel definitions caseEnv caseEnv
        bindings value subfuel ∧
      walk subfuel definitions caseEnv value = some localSites ∧
      ∀ site, site ∈ localSites → site ∈ sites := by
  obtain ⟨caseEnv, caseFuel, caseBodySites, caseBodyAccepted, caseBodyIncluded⟩ :=
    walk_match_case_body_member_sites_mem fuel definitions env matchHead scrutinee
      body cases sites bodyMember isMatch notLambdaMatch notLetMatch accepted
  rw [bodyShape] at caseBodyAccepted
  obtain ⟨bindingSites, final, letBodySites, bindingsAccepted, _, bindingIncluded,
      _⟩ :=
    walk_let_body_occurrence_sites_mem_at_fuel caseFuel definitions caseEnv letHead
      (.list bindings) letBody bindings caseBodySites isLet notLambda rfl caseBodyAccepted
  obtain ⟨subfuel, localSites, occurrence, valueAccepted, valueIncluded⟩ :=
    walkBindings_occurrence_of_value_mem (caseFuel - 1) definitions caseEnv caseEnv
      bindings bindingSites final value valueMember bindingsAccepted
  exact ⟨caseEnv, caseFuel - 1, subfuel, localSites, occurrence, valueAccepted,
    fun site siteMember => caseBodyIncluded site (bindingIncluded site
      (valueIncluded site siteMember))⟩

/-- Compose an environment-preserving child path inside a selected parallel-let
initializer with its enclosing case and match traversals. -/
theorem walk_match_case_let_initializer_child_path_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body letHead letBody initializer child : Node)
    (bindings : List Node) (cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = .list [letHead, .list bindings, letBody])
    (initializerMember : initializer ∈ bindingValueNodes bindings)
    (path : WalkChildPath initializer child)
    (isLet : named letHead "let" = true)
    (notLambda : named letHead "lambda" = false)
    (isMatch : named matchHead "match" = true)
    (notLambdaMatch : named matchHead "lambda" = false)
    (notLetMatch : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ caseEnv subfuel childSites,
      walk subfuel definitions caseEnv child = some childSites ∧
      ∀ site, site ∈ childSites → site ∈ sites := by
  obtain ⟨caseEnv, _, subfuel, initializerSites, occurrence, initializerAccepted,
      initializerIncluded⟩ :=
    walk_match_case_let_initializer_member_sites_mem fuel definitions env matchHead
      scrutinee body letHead letBody initializer bindings cases sites bodyMember bodyShape
      initializerMember isLet notLambda isMatch notLambdaMatch notLetMatch accepted
  obtain ⟨childFuel, childSites, childAccepted, childIncluded⟩ :=
    walk_child_path_sites_mem subfuel definitions caseEnv initializer child
      initializerSites path initializerAccepted
  exact ⟨caseEnv, childFuel, childSites, childAccepted, fun site siteMember =>
    initializerIncluded site (childIncluded site siteMember)⟩

/-- Compose a lambda binder edge inside a selected parallel-let initializer
with a child path in the lambda body and the enclosing match traversal. -/
theorem walk_match_case_let_initializer_lambda_child_path_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body letHead letBody initializer lambdaHead annotation
      lambdaBody child : Node)
    (bindings parameters cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = .list [letHead, .list bindings, letBody])
    (initializerMember : initializer ∈ bindingValueNodes bindings)
    (initializerShape : initializer =
      .list [lambdaHead, .list parameters, annotation, lambdaBody])
    (path : WalkChildPath lambdaBody child)
    (isLambda : named lambdaHead "lambda" = true)
    (isLet : named letHead "let" = true)
    (notLambdaLet : named letHead "lambda" = false)
    (isMatch : named matchHead "match" = true)
    (notLambdaMatch : named matchHead "lambda" = false)
    (notLetMatch : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ (caseEnv lambdaEnv : Environment) (subfuel : Nat) (childSites : List Site),
      walk subfuel definitions lambdaEnv child = some childSites ∧
      ∀ site, site ∈ childSites → site ∈ sites := by
  obtain ⟨caseEnv, _, initializerFuel, initializerSites, _, initializerAccepted,
      initializerIncluded⟩ :=
    walk_match_case_let_initializer_member_sites_mem fuel definitions env matchHead
      scrutinee body letHead letBody initializer bindings cases sites bodyMember bodyShape
      initializerMember isLet notLambdaLet isMatch notLambdaMatch notLetMatch accepted
  cases initializerFuel with
  | zero => simp [walk, walkOperations] at initializerAccepted
  | succ initializerFuel =>
      have initializerAccepted' : walk (initializerFuel + 1) definitions caseEnv
          (.list [lambdaHead, .list parameters, annotation, lambdaBody]) =
            some initializerSites := by
        simpa [initializerShape] using initializerAccepted
      obtain ⟨lambdaEnv, parametersAccepted, lambdaBodyAccepted⟩ :=
        walk_lambda_body_occurrence_sites_mem_at_fuel (initializerFuel + 1)
          definitions caseEnv lambdaHead annotation lambdaBody parameters initializerSites
          isLambda initializerAccepted'
      obtain ⟨childFuel, childSites, childAccepted, childIncluded⟩ :=
        walk_child_path_sites_mem initializerFuel definitions lambdaEnv lambdaBody child
          initializerSites path lambdaBodyAccepted
      exact ⟨caseEnv, lambdaEnv, childFuel, childSites, childAccepted,
        fun site siteMember => initializerIncluded site
          (childIncluded site siteMember)⟩

/-- Compose an outer let initializer, its lambda binder, an inner let body
environment, and an environment-preserving child path into the match sites. -/
theorem walk_match_case_let_initializer_lambda_let_body_child_path_sites_mem
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (matchHead scrutinee body letHead letBody initializer lambdaHead annotation
      lambdaBody innerLetHead innerLetBody child : Node)
    (bindings parameters innerBindings cases : List Node) (sites : List Site)
    (bodyMember : body ∈ matchCaseBodyNodes cases)
    (bodyShape : body = .list [letHead, .list bindings, letBody])
    (initializerMember : initializer ∈ bindingValueNodes bindings)
    (initializerShape : initializer =
      .list [lambdaHead, .list parameters, annotation, lambdaBody])
    (lambdaBodyShape : lambdaBody =
      .list [innerLetHead, .list innerBindings, innerLetBody])
    (path : WalkChildPath innerLetBody child)
    (isLambda : named lambdaHead "lambda" = true)
    (isInnerLet : named innerLetHead "let" = true)
    (notLambdaInnerLet : named innerLetHead "lambda" = false)
    (isLet : named letHead "let" = true)
    (notLambdaLet : named letHead "lambda" = false)
    (isMatch : named matchHead "match" = true)
    (notLambdaMatch : named matchHead "lambda" = false)
    (notLetMatch : named matchHead "let" = false)
    (accepted : walk (fuel + 2) definitions env
      (.list (matchHead :: scrutinee :: cases)) = some sites) :
    ∃ (caseEnv final : Environment) (subfuel : Nat) (childSites : List Site),
      walk subfuel definitions final child = some childSites ∧
      ∀ site, site ∈ childSites → site ∈ sites := by
  obtain ⟨caseEnv, _, initializerFuel, initializerSites, _, initializerAccepted,
      initializerIncluded⟩ :=
    walk_match_case_let_initializer_member_sites_mem fuel definitions env matchHead
      scrutinee body letHead letBody initializer bindings cases sites bodyMember bodyShape
      initializerMember isLet notLambdaLet isMatch notLambdaMatch notLetMatch accepted
  cases initializerFuel with
  | zero => simp [walk, walkOperations] at initializerAccepted
  | succ initializerFuel =>
      have initializerAccepted' : walk (initializerFuel + 1) definitions caseEnv
          (.list [lambdaHead, .list parameters, annotation, lambdaBody]) =
            some initializerSites := by
        simpa [initializerShape] using initializerAccepted
      obtain ⟨lambdaEnv, _, lambdaBodyAccepted⟩ :=
        walk_lambda_body_occurrence_sites_mem_at_fuel (initializerFuel + 1)
          definitions caseEnv lambdaHead annotation lambdaBody parameters initializerSites
          isLambda initializerAccepted'
      have lambdaBodyAccepted' : walk initializerFuel definitions lambdaEnv
          (.list [innerLetHead, .list innerBindings, innerLetBody]) =
            some initializerSites := by
        have fuelEquality : initializerFuel + 1 - 1 = initializerFuel := by omega
        rw [← lambdaBodyShape]
        simpa [fuelEquality] using lambdaBodyAccepted
      obtain ⟨bindingSites, innerFinal, innerBodySites, innerBindingsAccepted,
          innerBodyAccepted, _, innerBodyIncluded⟩ :=
        walk_let_body_occurrence_sites_mem_at_fuel initializerFuel definitions lambdaEnv
          innerLetHead (.list innerBindings) innerLetBody innerBindings initializerSites
          isInnerLet notLambdaInnerLet (by simp) lambdaBodyAccepted'
      obtain ⟨childFuel, childSites, childAccepted, childIncluded⟩ :=
        walk_child_path_sites_mem (initializerFuel - 1) definitions innerFinal
          innerLetBody child innerBodySites path innerBodyAccepted
      exact ⟨caseEnv, innerFinal, childFuel, childSites, childAccepted,
        fun site siteMember => initializerIncluded site
          (innerBodyIncluded site (childIncluded site siteMember))⟩

noncomputable def nodeListNodeCount (nodes : List Node) : Nat :=
  CMacroCopy.treeListNodeCount (nodes.map Node.erase)

noncomputable def annotatedNodeListCount : List Node → Nat
  | [] => 0
  | head :: tail => Node.nodeCount head + annotatedNodeListCount tail

theorem annotatedNodeListCount_cons (head : Node) (tail : List Node) :
    annotatedNodeListCount (head :: tail) =
      Node.nodeCount head + annotatedNodeListCount tail := rfl

theorem nodeCount_list_eq_annotatedNodeListCount (nodes : List Node) :
    Node.nodeCount (.list nodes) = annotatedNodeListCount nodes + 1 := by
  induction nodes with
  | nil => simp [Node.nodeCount, annotatedNodeListCount]
  | cons head tail ih =>
      simp [Node.nodeCount] at ih
      simp [Node.nodeCount, annotatedNodeListCount]
      omega

theorem nodeListNodeCount_cons (head : Node) (tail : List Node) :
    nodeListNodeCount (head :: tail) =
      CMacroCopy.treeNodeCount (Node.erase head) + nodeListNodeCount tail := rfl

/-- If every child walk emits no more sites than syntax nodes, the mutually
recursive list walker emits no more sites than the full input node list. -/
theorem walkMany_sites_le_nodeCount
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (trees : List Node) (sites : List Site)
    (walkBound : ∀ subfuel, subfuel ≤ fuel → ∀ tree childSites,
      walk subfuel definitions env tree = some childSites →
        childSites.length ≤ CMacroCopy.treeNodeCount (Node.erase tree))
    (accepted : walkMany fuel definitions env trees = some sites) :
    sites.length ≤ nodeListNodeCount trees := by
  induction fuel generalizing trees sites with
  | zero => simp [walkMany, walkOperations] at accepted
  | succ fuel ih =>
      cases trees with
      | nil =>
          simp [walkMany, walkOperations] at accepted
          subst sites
          simp [nodeListNodeCount]
      | cons head tail =>
          change (do
            let headSites ← walk fuel definitions env head
            let tailSites ← walkMany fuel definitions env tail
            pure (headSites ++ tailSites)) = some sites at accepted
          obtain ⟨headSites, headAccepted, tailBind⟩ := Option.bind_eq_some.mp accepted
          obtain ⟨tailSites, tailAccepted, sitesEq⟩ := Option.bind_eq_some.mp tailBind
          have headBound := walkBound fuel (by omega) head headSites headAccepted
          have tailBound := ih tail tailSites
            (fun subfuel subfuelBound tree childSites childAccepted =>
              walkBound subfuel (by omega) tree childSites childAccepted)
            tailAccepted
          have sitesEq' : headSites ++ tailSites = sites := by simpa using sitesEq
          rw [← sitesEq']
          simp only [List.length_append, nodeListNodeCount_cons]
          omega

theorem walkMany_sites_lexical_of_rows
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (trees : List Node) (sites : List Site)
    (walkLexical : ∀ subfuel, subfuel ≤ fuel → ∀ tree childSites,
      walk subfuel definitions env tree = some childSites →
        ∀ site, site ∈ childSites →
          ∀ binding, binding ∈ site.environment → Lexical.identifier binding.name = true)
    (accepted : walkMany fuel definitions env trees = some sites) :
    ∀ site, site ∈ sites →
      ∀ binding, binding ∈ site.environment → Lexical.identifier binding.name = true := by
  induction fuel generalizing trees sites with
  | zero => simp [walkMany, walkOperations] at accepted
  | succ fuel ih =>
      cases trees with
      | nil =>
          simp [walkMany, walkOperations] at accepted
          subst sites
          simp
      | cons head tail =>
          change (do
            let headSites ← walk fuel definitions env head
            let tailSites ← walkMany fuel definitions env tail
            pure (headSites ++ tailSites)) = some sites at accepted
          obtain ⟨headSites, headAccepted, tailBind⟩ := Option.bind_eq_some.mp accepted
          obtain ⟨tailSites, tailAccepted, sitesEq⟩ := Option.bind_eq_some.mp tailBind
          have sitesEq' : headSites ++ tailSites = sites := by simpa using sitesEq
          have tailLexical := ih tail tailSites
            (fun subfuel subfuelBound tree childSites childAccepted site siteMember binding bindingMember =>
              walkLexical subfuel (by omega) tree childSites childAccepted site siteMember
                binding bindingMember)
            tailAccepted
          intro site siteMember binding bindingMember
          have appendMember : site ∈ headSites ++ tailSites := by
            rw [sitesEq']
            exact siteMember
          have appendSides : site ∈ headSites ∨ site ∈ tailSites :=
            (site_mem_append_iff _ _ _).mp appendMember
          rcases appendSides with fromHead | fromTail
          · exact walkLexical fuel (by omega) head headSites headAccepted
              site fromHead binding bindingMember
          · exact tailLexical site fromTail binding bindingMember

theorem walk_if_sites_lexical_of_branches
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : Node) (branches : List Node) (sites : List Site)
    (isSequence : named head "if" = true ∨ named head "begin" = true)
    (priorBranches : named head "lambda" = false ∧ named head "let" = false ∧
      named head "match" = false ∧ named head "type-app" = false ∧
      named head "Nil" = false ∧ named head "None" = false ∧
      named head "Some" = false ∧ named head "Cons" = false)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (accepted : walk (fuel + 1) definitions env (.list (head :: branches)) = some sites)
    (walkLexical : ∀ subfuel, subfuel ≤ fuel → ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment → Lexical.identifier binding.name = true) →
      ∀ tree childSites, walk subfuel definitions localEnvironment tree = some childSites →
        SiteEnvironmentsLexical childSites) :
    SiteEnvironmentsLexical sites := by
  have branchesAccepted : walkMany fuel definitions env branches = some sites := by
    simp [walk, walkOperations, isSequence, priorBranches] at accepted ⊢
    exact accepted
  exact walkMany_sites_lexical_of_rows fuel definitions env branches sites
    (fun subfuel subfuelBound tree childSites childAccepted site siteMember binding bindingMember =>
      walkLexical subfuel (by omega) env environmentLexical tree childSites childAccepted
        site siteMember binding bindingMember)
    branchesAccepted

theorem walk_ordinary_sites_lexical_of_nodes
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : Node) (arguments : List Node) (sites : List Site)
    (ordinaryHead : walkOrdinaryHead head)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (accepted : walk (fuel + 1) definitions env (.list (head :: arguments)) = some sites)
    (walkLexical : ∀ subfuel, subfuel ≤ fuel → ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment → Lexical.identifier binding.name = true) →
      ∀ tree childSites, walk subfuel definitions localEnvironment tree = some childSites →
        SiteEnvironmentsLexical childSites) :
    SiteEnvironmentsLexical sites := by
  have notLambda := ordinaryHead "lambda" (by simp [walkSpecialHeadNames])
  have notLet := ordinaryHead "let" (by simp [walkSpecialHeadNames])
  have notMatch := ordinaryHead "match" (by simp [walkSpecialHeadNames])
  have notTypeApp := ordinaryHead "type-app" (by simp [walkSpecialHeadNames])
  have notNil := ordinaryHead "Nil" (by simp [walkSpecialHeadNames])
  have notNone := ordinaryHead "None" (by simp [walkSpecialHeadNames])
  have notSome := ordinaryHead "Some" (by simp [walkSpecialHeadNames])
  have notCons := ordinaryHead "Cons" (by simp [walkSpecialHeadNames])
  have notIf := ordinaryHead "if" (by simp [walkSpecialHeadNames])
  have notBegin := ordinaryHead "begin" (by simp [walkSpecialHeadNames])
  have argumentsAccepted : walkMany fuel definitions env (head :: arguments) = some sites := by
    simp [walk, walkOperations, notLambda, notLet, notMatch, notTypeApp,
      notNil, notNone, notSome, notCons, notIf, notBegin] at accepted ⊢
    exact accepted
  exact walkMany_sites_lexical_of_rows fuel definitions env (head :: arguments) sites
    (fun subfuel subfuelBound tree childSites childAccepted site siteMember binding bindingMember =>
      walkLexical subfuel (by omega) env environmentLexical tree childSites childAccepted
        site siteMember binding bindingMember)
    argumentsAccepted

theorem walk_typeApp_sites_lexical_of_function
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head function : Node) (rest : List Node) (sites : List Site)
    (isTypeApp : named head "type-app" = true)
    (notLambda : named head "lambda" = false)
    (notLet : named head "let" = false)
    (notMatch : named head "match" = false)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (accepted : walk (fuel + 1) definitions env
      (.list (head :: function :: rest)) = some sites)
    (walkLexical : ∀ subfuel, subfuel ≤ fuel → ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment → Lexical.identifier binding.name = true) →
      ∀ tree childSites, walk subfuel definitions localEnvironment tree = some childSites →
        SiteEnvironmentsLexical childSites) :
    SiteEnvironmentsLexical sites := by
  have functionAccepted : walk fuel definitions env function = some sites := by
    simpa [walk, walkOperations, notLambda, notLet, notMatch, isTypeApp] using accepted
  exact walkLexical fuel (by omega) env environmentLexical function sites functionAccepted

/-- The same list-walker argument over annotated syntax's native measure.
This form composes directly with structural `Node.nodeCount` bounds and does
not require erasing the annotated tree first. -/
theorem walkMany_sites_le_annotatedNodeCount
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (trees : List Node) (sites : List Site)
    (walkBound : ∀ subfuel, subfuel ≤ fuel → ∀ tree childSites,
      walk subfuel definitions env tree = some childSites →
        childSites.length ≤ Node.nodeCount tree)
    (accepted : walkMany fuel definitions env trees = some sites) :
    sites.length ≤ annotatedNodeListCount trees := by
  induction fuel generalizing trees sites with
  | zero => simp [walkMany, walkOperations] at accepted
  | succ fuel ih =>
      cases trees with
      | nil =>
          simp [walkMany, walkOperations] at accepted
          subst sites
          simp [annotatedNodeListCount]
      | cons head tail =>
          change (do
            let headSites ← walk fuel definitions env head
            let tailSites ← walkMany fuel definitions env tail
            pure (headSites ++ tailSites)) = some sites at accepted
          obtain ⟨headSites, headAccepted, tailBind⟩ := Option.bind_eq_some.mp accepted
          obtain ⟨tailSites, tailAccepted, sitesEq⟩ := Option.bind_eq_some.mp tailBind
          have headBound := walkBound fuel (by omega) head headSites headAccepted
          have tailBound := ih tail tailSites
            (fun subfuel subfuelBound tree childSites childAccepted =>
              walkBound subfuel (by omega) tree childSites childAccepted)
            tailAccepted
          have sitesEq' : headSites ++ tailSites = sites := by simpa using sitesEq
          rw [← sitesEq']
          simp only [List.length_append, annotatedNodeListCount_cons]
          omega

/-- A row-indexed variant only asks for pointwise walk bounds on nodes that
actually occur in the input list. -/
theorem walkMany_sites_le_annotatedNodeCount_of_rows
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (trees : List Node) (sites : List Site)
    (walkBound : ∀ subfuel, subfuel ≤ fuel → ∀ tree, tree ∈ trees →
      ∀ childSites, walk subfuel definitions env tree = some childSites →
        childSites.length ≤ Node.nodeCount tree)
    (accepted : walkMany fuel definitions env trees = some sites) :
    sites.length ≤ annotatedNodeListCount trees := by
  induction fuel generalizing trees sites with
  | zero => simp [walkMany, walkOperations] at accepted
  | succ fuel ih =>
      cases trees with
      | nil =>
          simp [walkMany, walkOperations] at accepted
          subst sites
          simp [annotatedNodeListCount]
      | cons head tail =>
          change (do
            let headSites ← walk fuel definitions env head
            let tailSites ← walkMany fuel definitions env tail
            pure (headSites ++ tailSites)) = some sites at accepted
          obtain ⟨headSites, headAccepted, tailBind⟩ := Option.bind_eq_some.mp accepted
          obtain ⟨tailSites, tailAccepted, sitesEq⟩ := Option.bind_eq_some.mp tailBind
          have headBound := walkBound fuel (by omega) head (by simp) headSites headAccepted
          have tailBound := ih tail tailSites
            (fun subfuel subfuelBound tree member childSites childAccepted =>
              walkBound subfuel (by omega) tree (List.mem_cons_of_mem head member)
                childSites childAccepted)
            tailAccepted
          have sitesEq' : headSites ++ tailSites = sites := by simpa using sitesEq
          rw [← sitesEq']
          simp only [List.length_append, annotatedNodeListCount_cons]
          omega

theorem walk_atom_sites_length_le_one (fuel : Nat) (definitions : Definitions)
    (env : Environment) (atom : CMacroCopy.Atom) (selected : Nat) (sites : List Site)
    (accepted : walk fuel definitions env (.atom atom selected) = some sites) :
    sites.length ≤ 1 := by
  cases fuel with
  | zero => simp [walk, walkOperations] at accepted
  | succ fuel =>
      by_cases isLiteral : literal atom.name
      · by_cases selectedZero : selected == 0
        · simp [walk, walkOperations, isLiteral, selectedZero] at accepted
          rcases accepted with ⟨_, rfl⟩
          simp
        · simp_all [walk, walkOperations, isLiteral, selectedZero]
      · cases origin : atom.origin with
        | none =>
            simp [walk, walkOperations, isLiteral, origin] at accepted
            cases accepted
            simp
        | some index =>
            cases found : definitions[index]? with
            | none => simp [walk, walkOperations, isLiteral, origin, found] at accepted
            | some actualEnv =>
                simp [walk, walkOperations, isLiteral, origin, found] at accepted
                cases accepted
                simp

theorem walk_atom_sites_le_nodeCount (fuel : Nat) (definitions : Definitions)
    (env : Environment) (atom : CMacroCopy.Atom) (selected : Nat) (sites : List Site)
    (accepted : walk fuel definitions env (.atom atom selected) = some sites) :
    sites.length ≤ Node.nodeCount (.atom atom selected) := by
  have sitesBound := walk_atom_sites_length_le_one fuel definitions env atom selected
    sites accepted
  have atomCount : Node.nodeCount (.atom atom selected) = 1 := by
    simp [Node.nodeCount]
  omega

theorem walk_nilNone_sites_le_nodeCount
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (atom : CMacroCopy.Atom) (selected : Nat) (tail : List Node)
    (sites : List Site)
    (nilOrNone : (atom.name == "Nil" || atom.name == "None") = true)
    (accepted : walk (fuel + 1) definitions env
      (.list (Node.atom atom selected :: tail)) = some sites) :
    sites.length ≤ Node.nodeCount (.list (Node.atom atom selected :: tail)) := by
  have sitesEmpty : sites = [] := by
    cases isNil : (atom.name == "Nil") with
    | true =>
        have isNilEq : atom.name = "Nil" := of_decide_eq_true isNil
        have notLambda : "Nil" ≠ "lambda" := by decide
        have notLet : "Nil" ≠ "let" := by decide
        have notMatch : "Nil" ≠ "match" := by decide
        have notTypeApp : "Nil" ≠ "type-app" := by decide
        simpa [walk, walkOperations, named, isNilEq, notLambda, notLet,
          notMatch, notTypeApp] using accepted.symm
    | false =>
        have isNoneEq : atom.name = "None" := by
          simpa [isNil] using nilOrNone
        have isNone : (atom.name == "None") = true := by simp [isNoneEq]
        have notLambda : "None" ≠ "lambda" := by decide
        have notLet : "None" ≠ "let" := by decide
        have notMatch : "None" ≠ "match" := by decide
        have notTypeApp : "None" ≠ "type-app" := by decide
        simpa [walk, walkOperations, named, isNil, isNone, isNoneEq,
          notLambda, notLet, notMatch, notTypeApp] using accepted.symm
  subst sites
  simp

/-- On a flat list of annotated atoms, the reference walk emits at most one
site per atom.  This gives an unconditional syntax-node bound for the common
case where a call's operator and operands are all identifiers or literals. -/
theorem walkMany_atomList_sites_le_nodeCount
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (atoms : List (CMacroCopy.Atom × Nat)) (sites : List Site)
    (accepted : walkMany fuel definitions env
      (atoms.map (fun atom => Node.atom atom.1 atom.2)) = some sites) :
    sites.length ≤ nodeListNodeCount
      (atoms.map (fun atom => Node.atom atom.1 atom.2)) := by
  induction atoms generalizing sites fuel with
  | nil =>
      cases fuel <;> simp [walkMany, walkOperations] at accepted
      cases accepted
      simp [nodeListNodeCount]
  | cons atom rest ih =>
      cases fuel with
      | zero => simp [walkMany, walkOperations] at accepted
      | succ fuel =>
          change (do
            let headSites ← walk fuel definitions env (Node.atom atom.1 atom.2)
            let tailSites ← walkMany fuel definitions env
              (rest.map (fun item => Node.atom item.1 item.2))
            pure (headSites ++ tailSites)) = some sites at accepted
          obtain ⟨headSites, headAccepted, tailBind⟩ := Option.bind_eq_some.mp accepted
          obtain ⟨tailSites, tailAccepted, sitesEq⟩ := Option.bind_eq_some.mp tailBind
          have headBound := walk_atom_sites_length_le_one fuel definitions env
            atom.1 atom.2 headSites headAccepted
          have tailBound := ih fuel tailSites tailAccepted
          have sitesEq' : headSites ++ tailSites = sites := by simpa using sitesEq
          rw [← sitesEq']
          simp only [List.length_append]
          change headSites.length + tailSites.length ≤
            CMacroCopy.treeNodeCount (Node.erase (Node.atom atom.1 atom.2)) +
              nodeListNodeCount (rest.map (fun item => Node.atom item.1 item.2))
          have atomNodeCount : CMacroCopy.treeNodeCount
              (Node.erase (Node.atom atom.1 atom.2)) = 1 := by
            cases atom.1
            simp [Node.erase, CMacroCopy.treeNodeCount]
          omega

theorem nodeListNodeCount_atomList_eq_length
    (atoms : List (CMacroCopy.Atom × Nat)) :
    nodeListNodeCount (atoms.map (fun atom => Node.atom atom.1 atom.2)) =
      atoms.length := by
  induction atoms with
  | nil => rfl
  | cons atom rest ih =>
      change nodeListNodeCount
          (Node.atom atom.1 atom.2 :: rest.map (fun item => Node.atom item.1 item.2)) =
        Nat.succ rest.length
      rw [nodeListNodeCount_cons, ih]
      have atomNodeCount : CMacroCopy.treeNodeCount
          (Node.erase (Node.atom atom.1 atom.2)) = 1 := by
        cases atom.1
        simp [Node.erase, CMacroCopy.treeNodeCount]
      omega

/-- The accepted flat-atom walk therefore emits no more sites than the
number of source atoms, without requiring a separate syntax-tree measure. -/
theorem walkMany_atomList_sites_le_length
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (atoms : List (CMacroCopy.Atom × Nat)) (sites : List Site)
    (accepted : walkMany fuel definitions env
      (atoms.map (fun atom => Node.atom atom.1 atom.2)) = some sites) :
    sites.length ≤ atoms.length := by
  calc
    sites.length ≤ nodeListNodeCount
        (atoms.map (fun atom => Node.atom atom.1 atom.2)) :=
      walkMany_atomList_sites_le_nodeCount fuel definitions env atoms sites accepted
    _ = atoms.length := nodeListNodeCount_atomList_eq_length atoms

theorem annotatedNodeListCount_atomList_eq_length
    (atoms : List (CMacroCopy.Atom × Nat)) :
    annotatedNodeListCount (atoms.map (fun atom => Node.atom atom.1 atom.2)) =
      atoms.length := by
  induction atoms with
  | nil => rfl
  | cons atom rest ih =>
      change Node.nodeCount (Node.atom atom.1 atom.2) +
        annotatedNodeListCount (rest.map (fun item => Node.atom item.1 item.2)) =
        rest.length + 1
      have atomCount : Node.nodeCount (Node.atom atom.1 atom.2) = 1 := by
        simp [Node.nodeCount]
      rw [atomCount, ih]
      omega

theorem walkMany_atomList_sites_le_annotatedNodeCount
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (atoms : List (CMacroCopy.Atom × Nat)) (sites : List Site)
    (accepted : walkMany fuel definitions env
      (atoms.map (fun atom => Node.atom atom.1 atom.2)) = some sites) :
    sites.length ≤ annotatedNodeListCount
      (atoms.map (fun atom => Node.atom atom.1 atom.2)) := by
  apply walkMany_sites_le_annotatedNodeCount_of_rows fuel definitions env _ sites
  · intro subfuel _ tree member childSites childAccepted
    obtain ⟨atom, _, treeEq⟩ := List.mem_map.mp member
    subst tree
    exact walk_atom_sites_le_nodeCount subfuel definitions env atom.1 atom.2
      childSites childAccepted
  · exact accepted

/-- An ordinary application-shaped list delegates directly to `walkMany`;
its references are therefore bounded by the number of operator/operand
atoms, and hence by the source tree's node count. -/
theorem walk_ordinaryAtomList_sites_le_length
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : CMacroCopy.Atom × Nat) (rest : List (CMacroCopy.Atom × Nat))
    (sites : List Site)
    (ordinary : walkOrdinaryHead (Node.atom head.1 head.2))
    (accepted : walk (fuel + 1) definitions env
      (.list ((head :: rest).map (fun atom => Node.atom atom.1 atom.2))) = some sites) :
    sites.length ≤ (head :: rest).length := by
  have ordinaryFalse (name : String) (member : name ∈ walkSpecialHeadNames) :
      named (Node.atom head.1 head.2) name = false := ordinary name member
  have manyAccepted : walkMany fuel definitions env
      ((head :: rest).map (fun atom => Node.atom atom.1 atom.2)) = some sites := by
    simpa [walk, walkOperations, walkSpecialHeadNames, ordinaryFalse] using accepted
  exact walkMany_atomList_sites_le_length fuel definitions env (head :: rest)
    sites manyAccepted

theorem nodeCount_atomList (atoms : List (CMacroCopy.Atom × Nat)) :
    Node.nodeCount (.list (atoms.map
      (fun atom => Node.atom atom.1 atom.2))) = atoms.length + 1 := by
  induction atoms with
  | nil => simp [Node.nodeCount]
  | cons atom rest ih =>
      simp [Node.nodeCount] at ih
      simp [Node.nodeCount]
      omega

theorem walk_ordinaryAtomList_sites_le_nodeCount
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : CMacroCopy.Atom × Nat) (rest : List (CMacroCopy.Atom × Nat))
    (sites : List Site)
    (ordinary : walkOrdinaryHead (Node.atom head.1 head.2))
    (accepted : walk (fuel + 1) definitions env
      (.list ((head :: rest).map (fun atom => Node.atom atom.1 atom.2))) = some sites) :
    sites.length ≤ Node.nodeCount (.list ((head :: rest).map
      (fun atom => Node.atom atom.1 atom.2))) := by
  have ordinaryFalse (name : String) (member : name ∈ walkSpecialHeadNames) :
      named (Node.atom head.1 head.2) name = false := ordinary name member
  have manyAccepted : walkMany fuel definitions env
      ((head :: rest).map (fun atom => Node.atom atom.1 atom.2)) = some sites := by
    simpa [walk, walkOperations, walkSpecialHeadNames, ordinaryFalse] using accepted
  have sitesBound := walkMany_atomList_sites_le_annotatedNodeCount
    fuel definitions env (head :: rest) sites manyAccepted
  have rootCount : Node.nodeCount (.list
      ((head :: rest).map (fun atom => Node.atom atom.1 atom.2))) =
      annotatedNodeListCount
        ((head :: rest).map (fun atom => Node.atom atom.1 atom.2)) + 1 := by
    exact nodeCount_list_eq_annotatedNodeListCount _
  rw [rootCount]
  exact Nat.le_trans sitesBound (Nat.le_add_right _ _)

def walkDeclaration (fuel : Nat) (definitions : Definitions) (form : Node)
    (env : Environment) : Option (List Site × Environment) :=
  match functionParts form with
  | some (_, parameters, body) => do
      let inner ← bindParameters parameters env
      let sites ← walk fuel definitions inner body
      pure (sites, env)
  | none => match valueParts form with
    | some (name, value) => do
        let sites ← walk fuel definitions env value
        let binding ← entry name
        pure (sites, binding :: env)
    | none => none

def walkProgram (fuel : Nat) (definitions : Definitions) : List Node → Environment → Option (List Site)
  | [], _ => some []
  | form :: tail, env => do
      let (sites, next) ← walkDeclaration fuel definitions form env
      return sites ++ (← walkProgram fuel definitions tail next)

def references (fuel : Nat) (forms : List Node) (builtins : Environment) : Option (List Site) := do
  let env ← globals forms builtins
  walkProgram fuel (← definitionScopes forms env) forms env

/-- The sites emitted by the first declaration of a successful program walk
are members of the complete program result. -/
theorem walkProgram_head_declaration_sites_mem
    {fuel : Nat} {definitions : Definitions} {form : Node} {tail : List Node}
    {environment : Environment} {sites allSites tailSites : List Site}
    {next : Environment}
    (declarationAccepted : walkDeclaration fuel definitions form environment =
      some (sites, next))
    (tailAccepted : walkProgram fuel definitions tail next = some tailSites)
    (accepted : walkProgram fuel definitions (form :: tail) environment = some allSites) :
    ∀ site, site ∈ sites → site ∈ allSites := by
  have resultEquality : some (sites ++ tailSites) = some allSites := by
    simpa [walkProgram, declarationAccepted, tailAccepted] using accepted
  have sitesEquality : sites ++ tailSites = allSites := Option.some.inj resultEquality
  intro site siteMember
  rw [← sitesEquality]
  exact (site_mem_append_iff _ _ _).mpr (Or.inl siteMember)

/-- A declaration occurrence records the successful per-declaration walks
along the prefix before it. The list may contain repeated equal syntax nodes;
the constructor path still identifies which occurrence is meant. -/
inductive ProgramDeclarationOccurrence (fuel : Nat) (definitions : Definitions) :
    List Node → Environment → Node → Environment → List Site → Environment → Prop where
  | head {form : Node} {tail : List Node} {environment next : Environment}
      {sites tailSites : List Site}
      (declarationAccepted : walkDeclaration fuel definitions form environment =
        some (sites, next))
      (tailAccepted : walkProgram fuel definitions tail next = some tailSites) :
      ProgramDeclarationOccurrence fuel definitions (form :: tail) environment form
        environment sites next
  | tail {head : Node} {tail : List Node} {environment next : Environment}
      {headSites : List Site} {form : Node} {targetEnvironment targetNext : Environment}
      {sites : List Site}
      (declarationAccepted : walkDeclaration fuel definitions head environment =
        some (headSites, next))
      (occurrence : ProgramDeclarationOccurrence fuel definitions tail next
        form targetEnvironment sites targetNext) :
      ProgramDeclarationOccurrence fuel definitions (head :: tail) environment form
        targetEnvironment sites targetNext

/-- Sites emitted by any declaration occurrence in a successful program
walk are members of that program walk's complete result. -/
theorem walkProgram_occurrence_sites_mem
    {fuel : Nat} {definitions : Definitions} {forms : List Node}
    {environment targetEnvironment next : Environment} {form : Node}
    {declarationSites allSites : List Site}
    (occurrence : ProgramDeclarationOccurrence fuel definitions forms environment
      form targetEnvironment declarationSites next)
    (accepted : walkProgram fuel definitions forms environment = some allSites) :
    ∀ site, site ∈ declarationSites → site ∈ allSites := by
  induction occurrence generalizing allSites with
  | head declarationAccepted tailAccepted =>
      exact walkProgram_head_declaration_sites_mem declarationAccepted tailAccepted accepted
  | @tail head tail environment headSites next form targetEnvironment declarationSites targetNext
      declarationAccepted tailOccurrence ih =>
      cases tailAccepted : walkProgram fuel definitions tail headSites with
      | none => simp [walkProgram, declarationAccepted, tailAccepted] at accepted
      | some tailSites =>
          have sitesEquality : next ++ tailSites = allSites := by
            simpa [walkProgram, declarationAccepted, tailAccepted] using accepted
          intro site siteMember
          have tailMember := ih tailAccepted site siteMember
          rw [← sitesEquality]
          exact (site_mem_append_iff _ _ _).mpr (Or.inr tailMember)

theorem walkProgram_occurrence_declaration_accepted
    {fuel : Nat} {definitions : Definitions} {forms : List Node}
    {environment targetEnvironment next : Environment} {form : Node}
    {sites : List Site}
    (occurrence : ProgramDeclarationOccurrence fuel definitions forms environment
      form targetEnvironment sites next) :
    walkDeclaration fuel definitions form targetEnvironment = some (sites, next) := by
  induction occurrence with
  | head declarationAccepted _ => exact declarationAccepted
  | tail _ _ ih => exact ih

/-- Every syntax declaration in a successful program walk has a corresponding
walk occurrence and declaration-site list. This follows the exact list
position and remains unambiguous when forms are syntactically duplicated. -/
theorem walkProgram_occurrence_of_form_mem
    {fuel : Nat} {definitions : Definitions} {forms : List Node}
    {environment : Environment} {form : Node} {allSites : List Site}
    (formMember : form ∈ forms)
    (accepted : walkProgram fuel definitions forms environment = some allSites) :
    ∃ targetEnvironment declarationSites next,
      ProgramDeclarationOccurrence fuel definitions forms environment form
        targetEnvironment declarationSites next := by
  induction forms generalizing environment allSites with
  | nil => simp at formMember
  | cons head tail ih =>
      unfold walkProgram at accepted
      cases declarationAccepted : walkDeclaration fuel definitions head environment with
      | none => simp [declarationAccepted] at accepted
      | some result =>
          rcases result with ⟨headSites, next⟩
          cases tailAccepted : walkProgram fuel definitions tail next with
          | none => simp [declarationAccepted, tailAccepted] at accepted
          | some tailSites =>
              rcases List.mem_cons.mp formMember with headEq | tailMember
              · subst form
                exact ⟨environment, headSites, next,
                  .head declarationAccepted tailAccepted⟩
              · obtain ⟨targetEnvironment, declarationSites, finalEnvironment, occurrence⟩ :=
                  ih tailMember tailAccepted
                exact ⟨targetEnvironment, declarationSites, finalEnvironment,
                  .tail declarationAccepted occurrence⟩

/-- Combining occurrence construction and membership shows that every
declaration form in an accepted program walk contributes only sites in the
complete result, including declarations after state-changing value forms. -/
theorem walkProgram_form_sites_mem
    {fuel : Nat} {definitions : Definitions} {forms : List Node}
    {environment : Environment} {form : Node} {allSites : List Site}
    (formMember : form ∈ forms)
    (accepted : walkProgram fuel definitions forms environment = some allSites) :
    ∃ targetEnvironment declarationSites next,
      ProgramDeclarationOccurrence fuel definitions forms environment form targetEnvironment
        declarationSites next ∧
      ∀ site, site ∈ declarationSites → site ∈ allSites := by
  obtain ⟨targetEnvironment, declarationSites, next, occurrence⟩ :=
    walkProgram_occurrence_of_form_mem formMember accepted
  exact ⟨targetEnvironment, declarationSites, next, occurrence,
    walkProgram_occurrence_sites_mem occurrence accepted⟩

/-- A function body's complete walk result is included in the whole-program
result when the declaration occurrence records the same binder environment. -/
theorem walkProgram_occurrence_function_body_sites_mem
    {fuel : Nat} {definitions : Definitions} {forms : List Node}
    {initialEnvironment targetEnvironment next inner : Environment}
    {form : Node} {parts : Node × List Node × Node}
    {declarationSites bodySites allSites : List Site}
    (occurrence : ProgramDeclarationOccurrence fuel definitions forms initialEnvironment
      form targetEnvironment declarationSites next)
    (functionPartsAccepted : functionParts form = some parts)
    (parametersAccepted : bindParameters parts.2.1 targetEnvironment = some inner)
    (bodyAccepted : walk fuel definitions inner parts.2.2 = some bodySites)
    (programAccepted : walkProgram fuel definitions forms initialEnvironment = some allSites) :
    ∀ site, site ∈ bodySites → site ∈ allSites := by
  have bodyDeclarationAccepted :
      walkDeclaration fuel definitions form targetEnvironment =
        some (bodySites, targetEnvironment) := by
    unfold walkDeclaration
    simp [functionPartsAccepted, parametersAccepted, bodyAccepted]
  have occurrenceDeclarationAccepted :=
    walkProgram_occurrence_declaration_accepted occurrence
  have declarationEquality :
      some (bodySites, targetEnvironment) = some (declarationSites, next) := by
    calc
      some (bodySites, targetEnvironment) =
          walkDeclaration fuel definitions form targetEnvironment :=
        bodyDeclarationAccepted.symm
      _ = some (declarationSites, next) := occurrenceDeclarationAccepted
  have pairEquality : (bodySites, targetEnvironment) = (declarationSites, next) :=
    Option.some.inj declarationEquality
  have sitesEquality : bodySites = declarationSites := congrArg Prod.fst pairEquality
  rw [sitesEquality]
  exact walkProgram_occurrence_sites_mem occurrence programAccepted

/-- A successful function declaration records exactly the sites from its
parameter-extended body walk. -/
theorem walkDeclaration_function_body_sites
    {fuel : Nat} {definitions : Definitions} {form : Node}
    {environment inner next : Environment} {sites : List Site}
    {parts : Node × List Node × Node}
    (functionPartsAccepted : functionParts form = some parts)
    (parametersAccepted : bindParameters parts.2.1 environment = some inner)
    (declarationAccepted : walkDeclaration fuel definitions form environment =
      some (sites, next)) :
    ∃ bodySites, walk fuel definitions inner parts.2.2 = some bodySites ∧
      bodySites = sites ∧ next = environment := by
  unfold walkDeclaration at declarationAccepted
  cases bodyResult : walk fuel definitions inner parts.2.2 with
  | none => simp [functionPartsAccepted, parametersAccepted, bodyResult] at declarationAccepted
  | some bodySites =>
      have resultEquality : (bodySites, environment) = (sites, next) := by
        simpa [functionPartsAccepted, parametersAccepted, bodyResult] using declarationAccepted
      injection resultEquality with sitesEquality nextEquality
      exact ⟨bodySites, rfl, sitesEquality, nextEquality.symm⟩

theorem walkDeclaration_final_environment_lexical
    {fuel : Nat} {definitions : Definitions} {form : Node}
    {environment next : Environment} {sites : List Site}
    (environmentLexical : ∀ binding, binding ∈ environment →
      Lexical.identifier binding.name = true)
    (accepted : walkDeclaration fuel definitions form environment =
      some (sites, next)) :
    ∀ binding, binding ∈ next → Lexical.identifier binding.name = true := by
  unfold walkDeclaration at accepted
  cases function : functionParts form with
  | some parts =>
      cases parameters : bindParameters parts.2.1 environment with
      | none => simp [function, parameters] at accepted
      | some inner =>
          cases walked : walk fuel definitions inner parts.2.2 with
          | none => simp [function, parameters, walked] at accepted
          | some childSites =>
              have resultEq : (childSites, environment) = (sites, next) := by
                simpa [function, parameters, walked] using accepted
              injection resultEq with sitesEq nextEq
              subst next
              exact environmentLexical
  | none =>
      cases value : valueParts form with
      | some parts =>
          cases walked : walk fuel definitions environment parts.2 with
          | none => simp [function, value, walked] at accepted
          | some childSites =>
              cases parsed : entry parts.1 with
              | none => simp [function, value, walked, parsed] at accepted
              | some binding =>
                  have resultEq : (childSites, binding :: environment) =
                      (sites, next) := by
                    simpa [function, value, walked, parsed] using accepted
                  injection resultEq with sitesEq nextEq
                  subst next
                  have bindingLexical := entry_lexical parsed
                  intro item member
                  rcases List.mem_cons.mp member with same | old
                  · simpa [same] using bindingLexical
                  · exact environmentLexical item old
      | none => simp [function, value] at accepted

theorem walkProgram_final_environment_lexical
    {fuel : Nat} {definitions : Definitions} {forms : List Node}
    {environment : Environment} {sites : List Site}
    (environmentLexical : ∀ binding, binding ∈ environment →
      Lexical.identifier binding.name = true)
    (accepted : walkProgram fuel definitions forms environment = some sites) :
    ∃ final : Environment,
      walkProgram fuel definitions forms environment = some sites ∧
      (∀ binding, binding ∈ final → Lexical.identifier binding.name = true) := by
  induction forms generalizing environment sites with
  | nil =>
      simp [walkProgram] at accepted
      cases accepted
      exact ⟨environment, by simp [walkProgram], environmentLexical⟩
  | cons form tail ih =>
      unfold walkProgram at accepted
      cases declaration : walkDeclaration fuel definitions form environment with
      | none => simp [declaration] at accepted
      | some result =>
          rcases result with ⟨declarationSites, next⟩
          cases remaining : walkProgram fuel definitions tail next with
          | none => simp [declaration, remaining] at accepted
          | some remainingSites =>
              have sitesEq : declarationSites ++ remainingSites = sites := by
                simpa [declaration, remaining] using accepted
              have nextLexical := walkDeclaration_final_environment_lexical
                environmentLexical declaration
              obtain ⟨_, _, finalLexical⟩ :=
                ih nextLexical remaining
              exact ⟨_, by simp [walkProgram, declaration, remaining, sitesEq],
                finalLexical⟩

theorem walkDeclaration_sites_lexical_of_walk
    {fuel : Nat} {definitions : Definitions} {form : Node}
    {environment next : Environment} {sites : List Site}
    (environmentLexical : ∀ binding, binding ∈ environment →
      Lexical.identifier binding.name = true)
    (walkSitesLexical : ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment →
        Lexical.identifier binding.name = true) →
      ∀ tree childSites, walk fuel definitions localEnvironment tree = some childSites →
        SiteEnvironmentsLexical childSites)
    (accepted : walkDeclaration fuel definitions form environment = some (sites, next)) :
    SiteEnvironmentsLexical sites := by
  unfold walkDeclaration at accepted
  cases function : functionParts form with
  | some parts =>
      cases parameters : bindParameters parts.2.1 environment with
      | none => simp [function, parameters] at accepted
      | some inner =>
          cases walked : walk fuel definitions inner parts.2.2 with
          | none => simp [function, parameters, walked] at accepted
          | some childSites =>
              have resultEq : (childSites, environment) = (sites, next) := by
                simpa [function, parameters, walked] using accepted
              injection resultEq with sitesEq nextEq
              subst sites
              exact walkSitesLexical inner
                (bindParameters_lexical parts.2.1 environment inner
                  environmentLexical parameters)
                parts.2.2 childSites walked
  | none =>
      cases value : valueParts form with
      | some parts =>
          cases walked : walk fuel definitions environment parts.2 with
          | none => simp [function, value, walked] at accepted
          | some childSites =>
              cases parsed : entry parts.1 with
              | none => simp [function, value, walked, parsed] at accepted
              | some binding =>
                  have resultEq : (childSites, binding :: environment) =
                      (sites, next) := by
                    simpa [function, value, walked, parsed] using accepted
                  injection resultEq with sitesEq nextEq
                  subst sites
                  exact walkSitesLexical environment environmentLexical
                    parts.2 childSites walked
      | none => simp [function, value] at accepted

theorem walkProgram_sites_lexical_of_declarations
    {fuel : Nat} {definitions : Definitions} {forms : List Node}
    {environment : Environment} {sites : List Site}
    (environmentLexical : ∀ binding, binding ∈ environment →
      Lexical.identifier binding.name = true)
    (declarationSitesLexical : ∀ form localEnvironment declarationSites next,
      walkDeclaration fuel definitions form localEnvironment =
        some (declarationSites, next) →
      (∀ binding, binding ∈ localEnvironment →
        Lexical.identifier binding.name = true) →
      SiteEnvironmentsLexical declarationSites)
    (accepted : walkProgram fuel definitions forms environment = some sites) :
    SiteEnvironmentsLexical sites := by
  induction forms generalizing environment sites with
  | nil =>
      simp [walkProgram] at accepted
      cases accepted
      intro site member
      simp at member
  | cons form tail ih =>
      unfold walkProgram at accepted
      cases declaration : walkDeclaration fuel definitions form environment with
      | none => simp [declaration] at accepted
      | some result =>
          rcases result with ⟨declarationSites, next⟩
          cases remaining : walkProgram fuel definitions tail next with
          | none => simp [declaration, remaining] at accepted
          | some remainingSites =>
              have sitesEq : declarationSites ++ remainingSites = sites := by
                simpa [declaration, remaining] using accepted
              have nextLexical := walkDeclaration_final_environment_lexical
                environmentLexical declaration
              have remainingLexical := ih nextLexical remaining
              intro site member binding bindingMember
              have memberAppend : site ∈ declarationSites ++ remainingSites := by
                rw [sitesEq]
                exact member
              have memberSides := (site_mem_append_iff _ _ _).mp memberAppend
              rcases memberSides with fromDeclaration | fromTail
              · exact declarationSitesLexical form environment declarationSites next
                  declaration environmentLexical site fromDeclaration binding bindingMember
              · exact remainingLexical site fromTail binding bindingMember

theorem references_global_environment_lexical
    {fuel : Nat} {forms : List Node} {builtins : Environment} {sites : List Site}
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (accepted : references fuel forms builtins = some sites) :
    ∃ globalEnvironment, globals forms builtins = some globalEnvironment ∧
      ∀ binding, binding ∈ globalEnvironment → Lexical.identifier binding.name = true := by
  cases globalResult : globals forms builtins with
  | none => simp [references, globalResult] at accepted
  | some globalEnvironment =>
      exact ⟨globalEnvironment, rfl,
        globals_lexical forms builtins globalEnvironment builtinsLexical globalResult⟩

theorem definitionScopes_lexical (forms : List Node) (environment : Environment)
    (scopes : Definitions)
    (environmentLexical : ∀ binding, binding ∈ environment →
      Lexical.identifier binding.name = true)
    (accepted : definitionScopes forms environment = some scopes) :
    ∀ scope, scope ∈ scopes → ∀ binding, binding ∈ scope →
      Lexical.identifier binding.name = true := by
  induction forms generalizing environment scopes with
  | nil =>
      simp [definitionScopes] at accepted
      cases accepted
      intro scope member binding bindingMember
      simp at member
      subst scope
      exact environmentLexical binding bindingMember
  | cons form tail ih =>
      cases value : valueParts form with
      | some parts =>
          cases parsed : entry parts.1 with
          | none => simp [definitionScopes, value, parsed] at accepted
          | some binding =>
              cases tailResult : definitionScopes tail (binding :: environment) with
              | none => simp [definitionScopes, value, parsed, tailResult] at accepted
              | some tailScopes =>
                  have resultEq : environment :: tailScopes = scopes := by
                    simpa [definitionScopes, value, parsed, tailResult] using accepted
                  cases resultEq
                  have bindingLexical := entry_lexical parsed
                  have extendedLexical : ∀ item, item ∈ binding :: environment →
                      Lexical.identifier item.name = true := by
                    intro item member
                    rcases List.mem_cons.mp member with same | old
                    · simpa [same] using bindingLexical
                    · exact environmentLexical item old
                  intro scope member item itemMember
                  rcases List.mem_cons.mp member with isEnvironment | inTail
                  · subst scope
                    exact environmentLexical item itemMember
                  · exact ih (binding :: environment) tailScopes extendedLexical
                      tailResult scope inTail item itemMember
      | none =>
          cases function : functionParts form with
          | some _ =>
              cases tailResult : definitionScopes tail environment with
              | none => simp [definitionScopes, value, function, tailResult] at accepted
              | some tailScopes =>
                  have resultEq : environment :: tailScopes = scopes := by
                    simpa [definitionScopes, value, function, tailResult] using accepted
                  cases resultEq
                  intro scope member item itemMember
                  rcases List.mem_cons.mp member with isEnvironment | inTail
                  · subst scope
                    exact environmentLexical item itemMember
                  · exact ih environment tailScopes environmentLexical
                      tailResult scope inTail item itemMember
          | none => simp [definitionScopes, value, function] at accepted

theorem references_environments_lexical
    {fuel : Nat} {forms : List Node} {builtins : Environment} {sites : List Site}
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (accepted : references fuel forms builtins = some sites) :
    ∃ globalEnvironment definitions,
      globals forms builtins = some globalEnvironment ∧
      definitionScopes forms globalEnvironment = some definitions ∧
      (∀ binding, binding ∈ globalEnvironment → Lexical.identifier binding.name = true) ∧
      (∀ scope, scope ∈ definitions → ∀ binding, binding ∈ scope →
        Lexical.identifier binding.name = true) := by
  cases globalResult : globals forms builtins with
  | none => simp [references, globalResult] at accepted
  | some globalEnvironment =>
      cases definitionsResult : definitionScopes forms globalEnvironment with
      | none => simp [references, globalResult, definitionsResult] at accepted
      | some definitions =>
          refine ⟨globalEnvironment, definitions, rfl, definitionsResult, ?_, ?_⟩
          · exact globals_lexical forms builtins globalEnvironment builtinsLexical globalResult
          · exact definitionScopes_lexical forms globalEnvironment definitions
              (globals_lexical forms builtins globalEnvironment builtinsLexical globalResult)
              definitionsResult

/-- Walking a nonliteral atom emits exactly one site containing its spelling,
the annotated `selected` identity, and the environment chosen by the atom's
origin. This is the leaf case for transporting checked sites back to source
atoms. -/
theorem walk_atom_nonliteral_site_shape (fuel : Nat) (definitions : Definitions)
    (env : Environment) (atom : CMacroCopy.Atom) (selected : Nat)
    (sites : List Site) (notLiteral : literal atom.name = false)
    (accepted : walk (fuel + 1) definitions env (.atom atom selected) = some sites) :
    ∃ actualEnv,
      (match atom.origin with
        | none => some env
        | some index => definitions[index]?) = some actualEnv ∧
      sites = [⟨atom.name, selected, actualEnv, env⟩] := by
  cases origin : atom.origin with
  | none =>
      refine ⟨env, by simp [origin], ?_⟩
      exact (Option.some.inj (by
        simpa [walk, walkOperations, notLiteral, origin] using accepted)).symm
  | some index =>
      cases environmentFound : definitions[index]? with
      | none => simp [walk, walkOperations, notLiteral, origin, environmentFound] at accepted
      | some actualEnv =>
          refine ⟨actualEnv, by simp [origin, environmentFound], ?_⟩
          exact (Option.some.inj (by
            simpa [walk, walkOperations, notLiteral, origin, environmentFound] using accepted)).symm

private theorem getElem?_eq_get? {α : Type} (items : List α) (index : Nat) :
    items[index]? = items.get? index := by
  by_cases inRange : index < items.length
  · simp only [getElem?_def, dif_pos inRange]
    exact (List.get?_eq_some).2 ⟨inRange, rfl⟩ |>.symm
  · simp only [getElem?_def, dif_neg inRange]
    exact (List.get?_eq_none).2 (Nat.le_of_not_gt inRange) |>.symm

private theorem get?_some_mem {α : Type} (items : List α) (index : Nat) (item : α)
    (found : items.get? index = some item) : item ∈ items := by
  induction items generalizing index with
  | nil => rw [List.get?_nil] at found; contradiction
  | cons head tail ih =>
      cases index with
      | zero =>
          rw [List.get?_cons_zero] at found
          injection found with itemEq
          subst item
          exact List.mem_cons_self _ _
      | succ index =>
          have tailFound : tail.get? index = some item := by
            simpa only [List.get?_cons_succ] using found
          exact List.mem_cons_of_mem _ (ih index tailFound)

theorem walk_atom_site_environment_lexical (fuel : Nat)
    (definitions : Definitions) (env : Environment) (atom : CMacroCopy.Atom)
    (selected : Nat) (site : Site)
    (notLiteral : literal atom.name = false)
    (walked : walk (fuel + 1) definitions env (.atom atom selected) = some [site])
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (definitionsLexical : ∀ scope, scope ∈ definitions → ∀ binding,
      binding ∈ scope → Lexical.identifier binding.name = true) :
    ∀ binding, binding ∈ site.environment → Lexical.identifier binding.name = true := by
  obtain ⟨actualEnvironment, originLookup, sitesEq⟩ :=
    walk_atom_nonliteral_site_shape fuel definitions env atom selected [site]
      notLiteral walked
  have siteEquality : site = ⟨atom.name, selected, actualEnvironment, env⟩ := by
    have rowEquality := congrArg List.head? sitesEq
    exact Option.some.inj (by simpa using rowEquality)
  subst site
  cases origin : atom.origin with
  | none =>
      have sameEnvironment : actualEnvironment = env := by
        simpa [origin] using originLookup.symm
      intro binding member
      rw [sameEnvironment] at member
      exact environmentLexical binding member
  | some index =>
      have bracketFound : definitions[index]? = some actualEnvironment := by
        simpa [origin] using originLookup
      have found : definitions.get? index = some actualEnvironment := by
        rw [← getElem?_eq_get?]
        exact bracketFound
      have scopeMember := get?_some_mem definitions index actualEnvironment found
      exact definitionsLexical actualEnvironment scopeMember

/-- A nonliteral atom's successful walk result is a site whose name and
selected identity originate at that exact atom. -/
theorem walk_atom_nonliteral_sites_originate
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (atom : CMacroCopy.Atom) (selected : Nat) (sites : List Site)
    (notLiteral : literal atom.name = false)
    (accepted : walk (fuel + 1) definitions env (.atom atom selected) = some sites) :
    ∀ site, site ∈ sites → SiteOriginatesFromNode (.atom atom selected) site := by
  obtain ⟨actualEnv, _originLookup, sitesEq⟩ :=
    walk_atom_nonliteral_site_shape fuel definitions env atom selected sites
      notLiteral accepted
  intro site member
  have siteEq : site = ⟨atom.name, selected, actualEnv, env⟩ := by
    have singletonMember : site ∈ [⟨atom.name, selected, actualEnv, env⟩] := by
      simpa [sitesEq] using member
    simpa using singletonMember
  subst site
  exact ⟨atom.name, selected, .atom atom selected, rfl, rfl⟩

/-- Any site emitted by an atom walk retains that atom's spelling and
selected identity. Literal atoms emit no sites; nonliteral atoms use the
exact singleton shape above. -/
theorem walk_atom_sites_originate_from_node
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (atom : CMacroCopy.Atom) (selected : Nat) (sites : List Site)
    (accepted : walk fuel definitions env (.atom atom selected) = some sites) :
    ∀ site, site ∈ sites → SiteOriginatesFromNode (.atom atom selected) site := by
  cases fuel with
  | zero => simp [walk, walkOperations] at accepted
  | succ fuel =>
      cases literalResult : literal atom.name with
      | true =>
          by_cases selectedZero : selected == 0
          · have sitesEq : sites = [] := by
              have reduced : selected = 0 ∧ [] = sites := by
                simpa [walk, walkOperations, literalResult, selectedZero] using accepted
              exact reduced.2.symm
            subst sites
            intro site member
            simp at member
          · have reduced : selected = 0 ∧ [] = sites := by
              simpa [walk, walkOperations, literalResult, selectedZero] using accepted
            have selectedIsZero : selected == 0 := by simp [reduced.1]
            exact (selectedZero selectedIsZero).elim
      | false =>
          exact walk_atom_nonliteral_sites_originate fuel definitions env atom
            selected sites literalResult (by simpa [walk] using accepted)

theorem walkMany_atomList_sites_originate
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (atoms : List (CMacroCopy.Atom × Nat)) (sites : List Site)
    (accepted : walkMany fuel definitions env
      (atoms.map (fun atom => Node.atom atom.1 atom.2)) = some sites) :
    ∀ site, site ∈ sites →
      SiteOriginatesFromNodes (atoms.map (fun atom => Node.atom atom.1 atom.2)) site := by
  apply walkMany_sites_originate_from_nodes fuel definitions env _ sites ?_ accepted
  intro subfuel _ tree childSites treeMember childAccepted site siteMember
  obtain ⟨atom, _, treeEq⟩ := List.mem_map.mp treeMember
  subst tree
  exact walk_atom_sites_originate_from_node subfuel definitions env atom.1 atom.2
    childSites childAccepted site siteMember

/-- The ordinary-list branch of the recursive walker preserves atom
provenance at the enclosing list node, not just at its individual children. -/
theorem walk_ordinaryAtomList_sites_originate
    (fuel : Nat) (definitions : Definitions) (env : Environment)
    (head : CMacroCopy.Atom × Nat) (rest : List (CMacroCopy.Atom × Nat))
    (sites : List Site)
    (ordinary : walkOrdinaryHead (Node.atom head.1 head.2))
    (accepted : walk (fuel + 1) definitions env
      (.list ((head :: rest).map (fun atom => Node.atom atom.1 atom.2))) = some sites) :
    ∀ site, site ∈ sites →
      SiteOriginatesFromNode
        (.list ((head :: rest).map (fun atom => Node.atom atom.1 atom.2))) site := by
  have ordinaryFalse (name : String) (member : name ∈ walkSpecialHeadNames) :
      named (Node.atom head.1 head.2) name = false := ordinary name member
  have manyAccepted : walkMany fuel definitions env
      ((head :: rest).map (fun atom => Node.atom atom.1 atom.2)) = some sites := by
    simpa [walk, walkOperations, walkSpecialHeadNames, ordinaryFalse] using accepted
  have origins := walkMany_atomList_sites_originate fuel definitions env
    (head :: rest) sites manyAccepted
  intro site siteMember
  obtain ⟨tree, treeMember, origin⟩ := origins site siteMember
  obtain ⟨name, selected, contains, nameEq, selectedEq⟩ := origin
  exact ⟨name, selected, .child treeMember contains, nameEq, selectedEq⟩

def accepts (site : Site) : Bool :=
  match findName site.environment site.name with
  | none => false
  | some binding => decide (site.selected = binding.identity ∧ binding ∈ site.caller) &&
      ScopedSyntax.uniqueIds (scope (fun _ => .unit) site.environment) &&
      ScopedSyntax.uniqueIds (scope (fun _ => .unit) site.caller)

theorem accepts_selected_identity_in_caller (site : Site) (accepted : accepts site = true) :
    ∃ binding, binding ∈ site.caller ∧ binding.identity = site.selected := by
  unfold accepts at accepted
  cases found : findName site.environment site.name with
  | none => simp [found] at accepted
  | some binding =>
      simp only [found, Bool.and_eq_true] at accepted
      have facts : site.selected = binding.identity ∧ binding ∈ site.caller :=
        of_decide_eq_true accepted.1.1
      exact ⟨binding, facts.2, facts.1.symm⟩

/- Cost only the linked-environment name lookup performed by `accepts`.
Structural checks for membership and unique scope identifiers are deliberately
outside this partial cost model. -/
def acceptsWithLookupCost (site : Site) : Bool × Nat :=
  let (found, cost) := findNameWithByteCost site.environment site.name
  let accepted := match found with
    | none => false
    | some binding =>
        decide (site.selected = binding.identity ∧ binding ∈ site.caller) &&
          ScopedSyntax.uniqueIds (scope (fun _ => .unit) site.environment) &&
          ScopedSyntax.uniqueIds (scope (fun _ => .unit) site.caller)
  (accepted, 8 * cost)

theorem acceptsWithLookupCost_result (site : Site) :
    (acceptsWithLookupCost site).1 = accepts site := by
  simp [acceptsWithLookupCost, accepts, findNameWithByteCost_result]

/-- Byte-comparison budget for the single linked-environment scan used by a
reference-site check. It charges the query bytes, each candidate binding's
name bytes, and one terminating comparison per examined entry. -/
def acceptsLookupBudget (site : Site) : Nat :=
  8 * site.environment.foldr
    (fun entry rest => site.name.toUTF8.data.size + entry.name.toUTF8.data.size + 1 + rest) 0

def environmentNameBytes (environment : Environment) : Nat :=
  environment.foldr (fun entry rest => entry.name.toUTF8.data.size + rest) 0

theorem acceptsLookupBudget_expanded (site : Site) :
    acceptsLookupBudget site = 8 *
      (site.environment.length * (site.name.toUTF8.data.size + 1) +
        environmentNameBytes site.environment) := by
  have aux (environment : Environment) :
      8 * environment.foldr
        (fun entry rest => site.name.toUTF8.data.size + entry.name.toUTF8.data.size + 1 + rest) 0 =
        8 * (environment.length * (site.name.toUTF8.data.size + 1) +
          environmentNameBytes environment) := by
    induction environment with
    | nil => simp [environmentNameBytes]
    | cons entry rest ih =>
        simp only [List.foldr, environmentNameBytes]
        have ih' := ih
        simp only [environmentNameBytes] at ih'
        rw [Nat.mul_add, ih']
        simp only [List.length_cons, Nat.succ_mul]
        omega
  exact aux site.environment

theorem acceptsWithLookupCost_cost_le (site : Site) :
    (acceptsWithLookupCost site).2 ≤ acceptsLookupBudget site := by
  have lookupBound := findNameWithByteCost_le_lengths site.environment site.name
  simp only [acceptsWithLookupCost, acceptsLookupBudget]
  omega

def checkSitesWithLookupCost : List Site → Bool × Nat
  | [] => (true, 0)
  | site :: rest =>
      let (tailAccepted, tailCost) := checkSitesWithLookupCost rest
      let (siteAccepted, siteCost) := acceptsWithLookupCost site
      (siteAccepted && tailAccepted, siteCost + tailCost)

theorem checkSitesWithLookupCost_result (sites : List Site) :
    (checkSitesWithLookupCost sites).1 = sites.all accepts := by
  induction sites with
  | nil => simp [checkSitesWithLookupCost]
  | cons site rest ih =>
      simp [checkSitesWithLookupCost, acceptsWithLookupCost_result, ih]

theorem checkSitesWithLookupCost_cost_le (sites : List Site) :
    (checkSitesWithLookupCost sites).2 ≤
      sites.foldr (fun site rest => acceptsLookupBudget site + rest) 0 := by
  induction sites with
  | nil => simp [checkSitesWithLookupCost]
  | cons site rest ih =>
      have siteBound := acceptsWithLookupCost_cost_le site
      simp only [checkSitesWithLookupCost, List.foldr]
      omega

def check (fuel : Nat) (forms : List Node) (builtins : Environment) : Bool :=
  match references fuel forms builtins with
  | none => false
  | some sites => sites.all accepts

def checkWithLookupCost (fuel : Nat) (forms : List Node) (builtins : Environment) :
    Bool × Nat :=
  match references fuel forms builtins with
  | none => (false, 0)
  | some sites => checkSitesWithLookupCost sites

theorem checkWithLookupCost_result (fuel : Nat) (forms : List Node)
    (builtins : Environment) :
    (checkWithLookupCost fuel forms builtins).1 = check fuel forms builtins := by
  unfold checkWithLookupCost check
  cases references fuel forms builtins <;> simp [checkSitesWithLookupCost_result]

theorem checkWithLookupCost_lookup_budget (fuel : Nat) (forms : List Node)
    (builtins : Environment) :
    (checkWithLookupCost fuel forms builtins).2 ≤
      match references fuel forms builtins with
      | none => 0
      | some sites => sites.foldr (fun site rest => acceptsLookupBudget site + rest) 0 := by
  unfold checkWithLookupCost
  cases references fuel forms builtins with
  | none => simp
  | some sites => exact checkSitesWithLookupCost_cost_le sites

/- Extend the partial byte lookup meter with the remaining list scans in
`accepts`: caller membership and the pairwise identity checks for both scoped
environments. The equality/identity comparisons use one abstract unit each. -/
def containsEntryWithCost (target : Entry) : List Entry → Bool × Nat
  | [] => (false, 0)
  | head :: tail =>
      if target = head then (true, 1)
      else
        let (found, cost) := containsEntryWithCost target tail
        (found, cost + 1)

theorem containsEntryWithCost_result (target : Entry) (entries : List Entry) :
    (containsEntryWithCost target entries).1 = decide (target ∈ entries) := by
  induction entries with
  | nil => simp [containsEntryWithCost]
  | cons head tail ih =>
      by_cases equal : target = head
      · simp [containsEntryWithCost, equal]
      · simp [containsEntryWithCost, equal, ih]

theorem containsEntryWithCost_cost_le (target : Entry) (entries : List Entry) :
    (containsEntryWithCost target entries).2 ≤ entries.length := by
  induction entries with
  | nil => simp [containsEntryWithCost]
  | cons head tail ih =>
      by_cases equal : target = head
      · simp [containsEntryWithCost, equal]
      · simp only [containsEntryWithCost, if_neg equal, List.length_cons]
        omega

def acceptsWithFullCost (site : Site) : Bool × Nat :=
  let (found, lookupCost) := findNameWithByteCost site.environment site.name
  match found with
  | none => (false, 8 * lookupCost)
  | some binding =>
      let (member, memberCost) := containsEntryWithCost binding site.caller
      let (environmentUnique, environmentCost) :=
        ScopedSyntax.uniqueIdsWithCost (scope (fun _ => .unit) site.environment)
      let (callerUnique, callerCost) :=
        ScopedSyntax.uniqueIdsWithCost (scope (fun _ => .unit) site.caller)
      ((decide (site.selected = binding.identity) && member) &&
          environmentUnique && callerUnique,
        8 * lookupCost + memberCost + 1 + environmentCost + callerCost)

theorem acceptsWithFullCost_result (site : Site) :
    (acceptsWithFullCost site).1 = accepts site := by
  unfold accepts
  cases lookup : findNameWithByteCost site.environment site.name with
  | mk found lookupCost =>
      have foundEq : found = findName site.environment site.name := by
        calc
          found = (findNameWithByteCost site.environment site.name).1 := by rw [lookup]
          _ = findName site.environment site.name := findNameWithByteCost_result _ _
      cases found with
      | none =>
          rw [← foundEq]
          simp [acceptsWithFullCost, lookup]
      | some binding =>
          rw [← foundEq]
          simp [acceptsWithFullCost, lookup, containsEntryWithCost_result,
            ScopedSyntax.uniqueIdsWithCost_result]

def acceptsFullCostBudget (site : Site) : Nat :=
  acceptsLookupBudget site + (1 + site.caller.length +
    site.environment.length * site.environment.length +
    site.caller.length * site.caller.length)

theorem acceptsWithFullCost_cost_le (site : Site) :
    (acceptsWithFullCost site).2 ≤ acceptsFullCostBudget site := by
  cases found : findNameWithByteCost site.environment site.name with
  | mk result lookupCost =>
      have lookupCostEq : (findNameWithByteCost site.environment site.name).2 = lookupCost :=
        congrArg Prod.snd found
      have rawLookupBound := findNameWithByteCost_le_lengths site.environment site.name
      have lookupBound : 8 * lookupCost ≤ acceptsLookupBudget site := by
        have multiplied := Nat.mul_le_mul_left 8 rawLookupBound
        simpa [acceptsLookupBudget, lookupCostEq] using multiplied
      have lookupBound' := lookupBound
      unfold acceptsLookupBudget at lookupBound'
      cases result with
      | none =>
          simp only [acceptsWithFullCost, found]
          unfold acceptsFullCostBudget
          exact Nat.le_trans lookupBound (Nat.le_add_right _ _)
      | some binding =>
          have membershipBound := containsEntryWithCost_cost_le binding site.caller
          have environmentUniqueBound := ScopedSyntax.uniqueIdsWithCost_cost_le
            (scope (fun _ => .unit) site.environment)
          have callerUniqueBound := ScopedSyntax.uniqueIdsWithCost_cost_le
            (scope (fun _ => .unit) site.caller)
          have environmentScopedLength :
              (scope (fun _ => .unit) site.environment).length = site.environment.length := by
            simp [scope]
          have callerScopedLength :
              (scope (fun _ => .unit) site.caller).length = site.caller.length := by
            simp [scope]
          have environmentUniqueBudget :
              (ScopedSyntax.uniqueIdsWithCost
                (scope (fun _ => .unit) site.environment)).2 ≤
                site.environment.length * site.environment.length := by
            simpa [environmentScopedLength] using environmentUniqueBound
          have callerUniqueBudget :
              (ScopedSyntax.uniqueIdsWithCost
                (scope (fun _ => .unit) site.caller)).2 ≤
                site.caller.length * site.caller.length := by
            simpa [callerScopedLength] using callerUniqueBound
          have fullCost : (acceptsWithFullCost site).2 =
              8 * lookupCost + (containsEntryWithCost binding site.caller).2 + 1 +
                (ScopedSyntax.uniqueIdsWithCost
                  (scope (fun _ => .unit) site.environment)).2 +
                (ScopedSyntax.uniqueIdsWithCost
                  (scope (fun _ => .unit) site.caller)).2 := by
            simp [acceptsWithFullCost, found]
          rw [fullCost]
          unfold acceptsFullCostBudget acceptsLookupBudget
          omega

def checkSitesWithFullCost : List Site → Bool × Nat
  | [] => (true, 0)
  | site :: rest =>
      let (tailAccepted, tailCost) := checkSitesWithFullCost rest
      let (siteAccepted, siteCost) := acceptsWithFullCost site
      (siteAccepted && tailAccepted, siteCost + tailCost)

theorem checkSitesWithFullCost_result (sites : List Site) :
    (checkSitesWithFullCost sites).1 = sites.all accepts := by
  induction sites with
  | nil => simp [checkSitesWithFullCost]
  | cons site rest ih =>
      simp [checkSitesWithFullCost, acceptsWithFullCost_result, ih]

theorem checkSitesWithFullCost_cost_le (sites : List Site) :
    (checkSitesWithFullCost sites).2 ≤
      sites.foldr (fun site rest => acceptsFullCostBudget site + rest) 0 := by
  induction sites with
  | nil => simp [checkSitesWithFullCost]
  | cons site rest ih =>
      have siteBound := acceptsWithFullCost_cost_le site
      simp only [checkSitesWithFullCost, List.foldr]
      omega

def checkWithFullCost (fuel : Nat) (forms : List Node) (builtins : Environment) :
    Bool × Nat :=
  match references fuel forms builtins with
  | none => (false, 0)
  | some sites => checkSitesWithFullCost sites

theorem checkWithFullCost_result (fuel : Nat) (forms : List Node)
    (builtins : Environment) :
    (checkWithFullCost fuel forms builtins).1 = check fuel forms builtins := by
  unfold checkWithFullCost check
  cases references fuel forms builtins <;>
    simp [checkSitesWithFullCost_result]

theorem checkWithFullCost_cost_le (fuel : Nat) (forms : List Node)
    (builtins : Environment) :
    (checkWithFullCost fuel forms builtins).2 ≤
      match references fuel forms builtins with
      | none => 0
      | some sites => sites.foldr (fun site rest => acceptsFullCostBudget site + rest) 0 := by
  unfold checkWithFullCost
  cases references fuel forms builtins with
  | none => simp
  | some sites => exact checkSitesWithFullCost_cost_le sites

def Corresponds (site : Site) : Prop :=
  ∀ interpret : Nat → ScopedSyntax.Ty,
    ScopedSyntax.Valid (scope interpret site.environment) ∧
    ScopedSyntax.Valid (scope interpret site.caller) ∧
    ∃ (binding : Entry)
      (reference : ScopedSyntax.Var (ScopedSyntax.types (scope interpret site.environment))
        (interpret binding.typeTag))
      (callerReference : ScopedSyntax.Var (ScopedSyntax.types (scope interpret site.caller))
        (interpret binding.typeTag)),
      findName site.environment site.name = some binding ∧
      ScopedSyntax.bindingId (scope interpret site.environment) reference = site.selected ∧
      ScopedSyntax.bindingId (scope interpret site.caller) callerReference = site.selected

theorem accepts_sound (site : Site) (accepted : accepts site = true) : Corresponds site := by
  unfold accepts at accepted
  cases found : findName site.environment site.name with
  | none => simp [found] at accepted
  | some binding =>
      have both : (site.selected = binding.identity ∧ binding ∈ site.caller) ∧
          ScopedSyntax.uniqueIds (scope (fun _ => .unit) site.environment) = true ∧
          ScopedSyntax.uniqueIds (scope (fun _ => .unit) site.caller) = true := by
        simpa [found, Bool.and_eq_true, and_assoc] using accepted
      have same := both.1.1
      intro interpret
      refine ⟨?_, ?_, ?_⟩
      · unfold ScopedSyntax.Valid
        rw [scope_ids_invariant site.environment interpret (fun _ => .unit)]
        exact both.2.1
      · unfold ScopedSyntax.Valid
        rw [scope_ids_invariant site.caller interpret (fun _ => .unit)]
        exact both.2.2
      · obtain ⟨reference, identity⟩ := checked_lookup_corresponds site.environment site.name binding found interpret
        obtain ⟨callerReference, callerIdentity⟩ := member_to_scoped_variable site.caller binding both.1.2 interpret
        exact ⟨binding, reference, callerReference, found, identity.trans same.symm,
          callerIdentity.trans same.symm⟩

/-- A checked call-site record ties the walk's selected identity to the
concrete row selected by name lookup for the source atom's spelling. The
annotated `selected` field is distinct from `atom.token` in this model. -/
theorem accepts_atom_selected_entry (site : Site) (atom : CMacroCopy.Atom)
    (sameName : site.name = atom.name)
    (accepted : accepts site = true) :
    ∃ entry, findName site.environment atom.name = some entry ∧
      entry.identity = site.selected ∧ entry ∈ site.caller := by
  unfold accepts at accepted
  cases found : findName site.environment site.name with
  | none => simp [found] at accepted
  | some entry =>
      have both : (site.selected = entry.identity ∧ entry ∈ site.caller) ∧
          ScopedSyntax.uniqueIds (scope (fun _ => .unit) site.environment) = true ∧
          ScopedSyntax.uniqueIds (scope (fun _ => .unit) site.caller) = true := by
        simpa [found, Bool.and_eq_true, and_assoc] using accepted
      refine ⟨entry, ?_, ?_, both.1.2⟩
      · simpa [sameName] using found
      · calc
          entry.identity = site.selected := both.1.1.symm

theorem accepts_atom_lexical_of_environment (site : Site) (atom : CMacroCopy.Atom)
    (sameName : site.name = atom.name)
    (accepted : accepts site = true)
    (environmentLexical : ∀ entry, entry ∈ site.environment →
      Lexical.identifier entry.name = true) :
    Lexical.identifier atom.name = true := by
  obtain ⟨entry, found, _, _⟩ := accepts_atom_selected_entry site atom sameName accepted
  have entryName : entry.name = atom.name := findName_entry_name _ _ _ found
  rw [← entryName]
  exact environmentLexical entry (findName_entry_mem _ _ _ found)

theorem accepted_walked_atom_lexical (fuel : Nat) (definitions : Definitions)
    (env : Environment) (atom : CMacroCopy.Atom) (selected : Nat) (site : Site)
    (notLiteral : literal atom.name = false)
    (walked : walk (fuel + 1) definitions env (.atom atom selected) = some [site])
    (accepted : accepts site = true)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (definitionsLexical : ∀ scope, scope ∈ definitions → ∀ binding,
      binding ∈ scope → Lexical.identifier binding.name = true) :
    Lexical.identifier atom.name = true := by
  obtain ⟨actualEnvironment, _, sitesEq⟩ :=
    walk_atom_nonliteral_site_shape fuel definitions env atom selected [site]
      notLiteral walked
  have siteEquality : site = ⟨atom.name, selected, actualEnvironment, env⟩ := by
    have rowEquality := congrArg List.head? sitesEq
    exact Option.some.inj (by simpa using rowEquality)
  cases siteEquality
  exact accepts_atom_lexical_of_environment
    ⟨atom.name, selected, actualEnvironment, env⟩ atom rfl accepted
    (walk_atom_site_environment_lexical fuel definitions env atom selected
      ⟨atom.name, selected, actualEnvironment, env⟩ notLiteral walked
      environmentLexical definitionsLexical)

/-- Every site emitted by an atom walk records a lexical environment whenever
the caller and all captured definition environments are lexical.  Literal
atoms emit no sites; a nonliteral atom emits exactly one site whose recorded
environment is either the caller environment or the selected definition. -/
theorem walk_atom_sites_environments_lexical (fuel : Nat)
    (definitions : Definitions) (env : Environment)
    (atom : CMacroCopy.Atom) (selected : Nat) (sites : List Site)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (definitionsLexical : ∀ captured, captured ∈ definitions → ∀ binding,
      binding ∈ captured → Lexical.identifier binding.name = true)
    (accepted : walk fuel definitions env (.atom atom selected) = some sites) :
    SiteEnvironmentsLexical sites := by
  cases fuel with
  | zero => simp [walk, walkOperations] at accepted
  | succ fuel =>
      by_cases isLiteral : literal atom.name
      · have sitesEmpty : sites = [] := by
          simp [walk, walkOperations, isLiteral] at accepted
          exact accepted.2.symm
        subst sites
        simp [SiteEnvironmentsLexical]
      · obtain ⟨actualEnvironment, _, sitesEq⟩ :=
          have notLiteral : literal atom.name = false := Bool.eq_false_iff.mpr isLiteral
          walk_atom_nonliteral_site_shape fuel definitions env atom selected sites
            notLiteral accepted
        rw [sitesEq]
        intro site siteMember binding bindingMember
        have siteEq : site = ⟨atom.name, selected, actualEnvironment, env⟩ := by
          simpa using siteMember
        subst site
        have actualEnvironmentLexical := walk_atom_site_environment_lexical
          fuel definitions env atom selected
          ⟨atom.name, selected, actualEnvironment, env⟩
          (Bool.eq_false_iff.mpr isLiteral)
          (by simpa [sitesEq] using accepted) environmentLexical definitionsLexical
        exact actualEnvironmentLexical binding bindingMember

/-- One dispatcher step preserves lexicality of all emitted site
environments, assuming the invariant for every recursive walk at lower fuel.
This is the central composition theorem for the recursive reference walker. -/
theorem walk_sites_lexical_of_lower_walk (fuel : Nat)
    (definitions : Definitions) (env : Environment) (tree : Node)
    (sites : List Site)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (definitionsLexical : ∀ captured, captured ∈ definitions → ∀ binding,
      binding ∈ captured → Lexical.identifier binding.name = true)
    (walkLexical : ∀ subfuel, subfuel ≤ fuel → ∀ localEnvironment,
      (∀ binding, binding ∈ localEnvironment → Lexical.identifier binding.name = true) →
      ∀ subtree childSites, walk subfuel definitions localEnvironment subtree =
        some childSites → SiteEnvironmentsLexical childSites)
    (accepted : walk (fuel + 1) definitions env tree = some sites) :
    SiteEnvironmentsLexical sites := by
  have lowerWalkLexical := fun subfuel (bound : subfuel ≤ fuel) localEnvironment
      (localLexical : ∀ binding, binding ∈ localEnvironment →
        Lexical.identifier binding.name = true) subtree childSites walked =>
    walkLexical subfuel bound localEnvironment localLexical subtree childSites walked
  have manyLexical := fun trees childSites
      (walked : walkMany fuel definitions env trees = some childSites) =>
    walkMany_sites_lexical_of_rows fuel definitions env trees childSites
      (fun subfuel bound subtree grandchildSites grandchildWalked site siteMember
          binding bindingMember =>
        lowerWalkLexical subfuel (by omega) env environmentLexical subtree
          grandchildSites grandchildWalked site siteMember binding bindingMember)
      walked
  cases tree with
  | atom atom selected =>
      exact walk_atom_sites_environments_lexical (fuel + 1) definitions env atom
        selected sites environmentLexical definitionsLexical accepted
  | list items =>
      cases items with
      | nil => simp [walk, walkOperations] at accepted
      | cons head tail =>
          by_cases isLambda : named head "lambda" = true
          · cases tail with
            | nil => simp [walk, walkOperations, isLambda] at accepted
            | cons parametersNode rest =>
                cases rest with
                | nil => simp [walk, walkOperations, isLambda] at accepted
                | cons annotation rest =>
                    cases rest with
                    | nil => simp [walk, walkOperations, isLambda] at accepted
                    | cons body rest =>
                        cases rest with
                        | cons extra _ => simp [walk, walkOperations, isLambda] at accepted
                        | nil =>
                            cases parametersNode with
                            | atom parameterAtom parameterSelected =>
                                simp [walk, walkOperations, isLambda] at accepted
                            | list parameters =>
                                cases bound : bindParameters parameters env with
                                | none => simp [walk, walkOperations, isLambda, bound] at accepted
                                | some inner =>
                                    exact walk_lambda_sites_lexical_of_body fuel definitions env
                                      inner head annotation body parameters sites isLambda
                                      environmentLexical bound accepted
                                      (fun localEnvironment localLexical childSites childAccepted =>
                                        lowerWalkLexical fuel (by omega) localEnvironment
                                          localLexical body childSites childAccepted)
          · have notLambda : named head "lambda" = false :=
              Bool.eq_false_iff.mpr isLambda
            by_cases isLet : named head "let" = true
            · cases tail with
              | nil => simp [walk, walkOperations, notLambda, isLet] at accepted
              | cons bindingsNode rest =>
                  cases rest with
                  | nil => simp [walk, walkOperations, notLambda, isLet] at accepted
                  | cons body rest =>
                      cases rest with
                      | cons extra _ => simp [walk, walkOperations, notLambda, isLet] at accepted
                      | nil =>
                          cases bindingsNode with
                          | atom bindingAtom bindingSelected =>
                              simp [walk, walkOperations, notLambda, isLet] at accepted
                          | list bindings =>
                              exact walk_let_sites_lexical_of_bindings_and_body fuel
                                definitions env head (.list bindings) body bindings sites
                                isLet notLambda rfl environmentLexical accepted lowerWalkLexical
            · have notLet : named head "let" = false := Bool.eq_false_iff.mpr isLet
              by_cases isMatch : named head "match" = true
              · cases tail with
                | nil =>
                    have matchEmpty : walkMatch fuel definitions env [head] = none := by
                      induction fuel with
                      | zero => rfl
                      | succ fuel ih => simpa [walkMatch, walkOperations] using ih
                    have acceptedMatch : walkMatch fuel definitions env [head] = some sites := by
                      simpa [walk, walkOperations, notLambda, notLet, isMatch] using accepted
                    rw [matchEmpty] at acceptedMatch
                    cases acceptedMatch
                | cons scrutinee cases =>
                    cases fuel with
                    | zero => simp [walk, walkOperations, notLambda, notLet,
                        isMatch] at accepted
                    | succ matchFuel =>
                        have matchAccepted : walkMatch (matchFuel + 1) definitions env
                            (head :: scrutinee :: cases) = some sites := by
                          simpa [walk, walkOperations, walkMatch, notLambda, notLet,
                            isMatch] using accepted
                        exact walkMatch_sites_lexical_of_walk matchFuel definitions env
                          head scrutinee cases sites environmentLexical
                          (fun subfuel bound localEnvironment localLexical subtree childSites walked =>
                            lowerWalkLexical subfuel (by omega) localEnvironment
                              localLexical subtree childSites walked)
                          matchAccepted
              · have notMatch : named head "match" = false := Bool.eq_false_iff.mpr isMatch
                by_cases isTypeApp : named head "type-app" = true
                · cases tail with
                  | nil => simp [walk, walkOperations, notLambda, notLet,
                      notMatch, isTypeApp] at accepted
                  | cons function rest =>
                      exact walk_typeApp_sites_lexical_of_function fuel definitions env
                        head function rest sites isTypeApp notLambda notLet notMatch
                        environmentLexical accepted lowerWalkLexical
                · have notTypeApp : named head "type-app" = false :=
                    Bool.eq_false_iff.mpr isTypeApp
                  by_cases isNilNone : (named head "Nil" || named head "None") = true
                  · have sitesEmpty : sites = [] := by
                      by_cases isNil : named head "Nil" = true
                      · simpa [walk, walkOperations, notLambda, notLet, notMatch,
                          notTypeApp, isNil] using accepted.symm
                      · have isNone : named head "None" = true := by
                          cases hNone : named head "None" <;> simp_all
                        simpa [walk, walkOperations, notLambda, notLet, notMatch,
                          notTypeApp, isNil, isNone] using accepted.symm
                    subst sites
                    simp [SiteEnvironmentsLexical]
                  · have notNilNone : (named head "Nil" || named head "None") = false :=
                      Bool.eq_false_iff.mpr isNilNone
                    have notNil : named head "Nil" = false := by
                      cases h : named head "Nil" <;> simp_all
                    have notNone : named head "None" = false := by
                      cases h : named head "None" <;> simp_all
                    by_cases isSomeCons : (named head "Some" || named head "Cons") = true
                    · have childrenAccepted : walkMany fuel definitions env (tail.drop 1) =
                          some sites := by
                        by_cases isSome : named head "Some" = true
                        · simpa [walk, walkOperations, notLambda, notLet, notMatch,
                            notTypeApp, notNil, notNone, isSome] using accepted
                        · have notSomeHere : named head "Some" = false :=
                            Bool.eq_false_iff.mpr isSome
                          have isCons : named head "Cons" = true := by
                            cases hCons : named head "Cons" <;> simp_all
                          simpa [walk, walkOperations, notLambda, notLet, notMatch,
                            notTypeApp, notNil, notNone, notSomeHere, isCons] using accepted
                      exact manyLexical (tail.drop 1) sites childrenAccepted
                    · have notSomeCons : (named head "Some" || named head "Cons") = false :=
                        Bool.eq_false_iff.mpr isSomeCons
                      have notSome : named head "Some" = false := by
                        cases h : named head "Some" <;> simp_all
                      have notCons : named head "Cons" = false := by
                        cases h : named head "Cons" <;> simp_all
                      by_cases isSequence :
                          (named head "if" || named head "begin") = true
                      · have branchesAccepted : walkMany fuel definitions env tail =
                            some sites := by
                          by_cases isIf : named head "if" = true
                          · simpa [walk, walkOperations, notLambda, notLet, notMatch,
                              notTypeApp, notNil, notNone, notSome, notCons, isIf] using accepted
                          · have notIfHere : named head "if" = false :=
                              Bool.eq_false_iff.mpr isIf
                            have isBegin : named head "begin" = true := by
                              cases hBegin : named head "begin" <;> simp_all
                            simpa [walk, walkOperations, notLambda, notLet, notMatch,
                              notTypeApp, notNil, notNone, notSome, notCons, notIfHere,
                              isBegin] using accepted
                        have sequenceCases : named head "if" = true ∨
                            named head "begin" = true := by
                          by_cases isIf : named head "if" = true
                          · exact Or.inl isIf
                          · have notIfHere : named head "if" = false :=
                              Bool.eq_false_iff.mpr isIf
                            have isBegin : named head "begin" = true := by
                              cases hBegin : named head "begin" <;> simp_all
                            exact Or.inr isBegin
                        exact walk_if_sites_lexical_of_branches fuel definitions env head
                          tail sites sequenceCases
                          ⟨notLambda, notLet, notMatch, notTypeApp,
                            notNil, notNone, notSome, notCons⟩
                          environmentLexical accepted lowerWalkLexical
                      · have notSequence :
                          (named head "if" || named head "begin") = false :=
                          Bool.eq_false_iff.mpr isSequence
                        have notIf : named head "if" = false := by
                          cases h : named head "if" <;> simp_all
                        have notBegin : named head "begin" = false := by
                          cases h : named head "begin" <;> simp_all
                        have ordinaryHead : walkOrdinaryHead head := by
                          intro name nameMember
                          simp [walkSpecialHeadNames] at nameMember
                          rcases nameMember with rfl | rfl | rfl | rfl | rfl |
                            rfl | rfl | rfl | rfl | rfl
                          · exact notLambda
                          · exact notLet
                          · exact notMatch
                          · exact notTypeApp
                          · exact notNil
                          · exact notNone
                          · exact notSome
                          · exact notCons
                          · exact notIf
                          · exact notBegin
                        exact walk_ordinary_sites_lexical_of_nodes fuel definitions env
                          head tail sites ordinaryHead environmentLexical accepted
                          lowerWalkLexical

/-- The complete fuel-bounded expression walker preserves lexicality of
every emitted site's recorded environment, assuming lexical caller and
captured-definition environments. -/
theorem walk_sites_environments_lexical (fuel : Nat)
    (definitions : Definitions) (env : Environment) (tree : Node)
    (sites : List Site)
    (environmentLexical : ∀ binding, binding ∈ env →
      Lexical.identifier binding.name = true)
    (definitionsLexical : ∀ captured, captured ∈ definitions → ∀ binding,
      binding ∈ captured → Lexical.identifier binding.name = true)
    (accepted : walk fuel definitions env tree = some sites) :
    SiteEnvironmentsLexical sites := by
  have upto : ∀ limit subfuel, subfuel ≤ limit →
      ∀ localDefinitions localEnvironment subtree childSites,
        (∀ binding, binding ∈ localEnvironment →
          Lexical.identifier binding.name = true) →
        (∀ captured, captured ∈ localDefinitions → ∀ binding,
          binding ∈ captured → Lexical.identifier binding.name = true) →
        walk subfuel localDefinitions localEnvironment subtree = some childSites →
          SiteEnvironmentsLexical childSites := by
    intro limit
    induction limit with
    | zero =>
        intro subfuel bound localDefinitions localEnvironment subtree childSites
          localLexical capturedLexical walked
        have subfuelZero : subfuel = 0 := Nat.eq_zero_of_le_zero bound
        subst subfuel
        simp [walk, walkOperations] at walked
    | succ limit ih =>
        intro subfuel bound localDefinitions localEnvironment subtree childSites
          localLexical capturedLexical walked
        by_cases subfuel ≤ limit
        · exact ih subfuel ‹subfuel ≤ limit› localDefinitions localEnvironment subtree
            childSites localLexical capturedLexical walked
        · have subfuelEq : subfuel = limit + 1 := by omega
          subst subfuel
          exact walk_sites_lexical_of_lower_walk limit localDefinitions localEnvironment
            subtree childSites localLexical capturedLexical
            (fun lower lowerBound nestedEnvironment nestedLexical nestedTree nestedSites
                nestedWalked =>
              ih lower (by omega) localDefinitions nestedEnvironment nestedTree nestedSites
                nestedLexical capturedLexical nestedWalked)
            walked
  exact upto fuel fuel (Nat.le_refl fuel) definitions env tree sites
    environmentLexical definitionsLexical accepted

/-- A successful whole-program reference walk emits only sites whose
recorded lexical environments are built from lexical globals and lexical
definition scopes. -/
theorem references_sites_environments_lexical {fuel : Nat} {forms : List Node}
    {builtins : Environment} {sites : List Site}
    (builtinsLexical : ∀ binding, binding ∈ builtins →
      Lexical.identifier binding.name = true)
    (accepted : references fuel forms builtins = some sites) :
    SiteEnvironmentsLexical sites := by
  obtain ⟨globalEnvironment, globalsAccepted, globalLexical⟩ :=
    references_global_environment_lexical builtinsLexical accepted
  cases scopesResult : definitionScopes forms globalEnvironment with
  | none => simp [references, globalsAccepted, scopesResult] at accepted
  | some definitions =>
      have programAccepted :
          walkProgram fuel definitions forms globalEnvironment = some sites := by
        simpa [references, globalsAccepted, scopesResult] using accepted
      have capturedLexical := definitionScopes_lexical forms globalEnvironment
        definitions globalLexical scopesResult
      exact walkProgram_sites_lexical_of_declarations globalLexical
        (fun form localEnvironment declarationSites next declarationAccepted
            localEnvironmentLexical =>
          walkDeclaration_sites_lexical_of_walk localEnvironmentLexical
            (fun nestedEnvironment nestedLexical subtree childSites nestedAccepted =>
              walk_sites_environments_lexical fuel definitions nestedEnvironment
                subtree childSites nestedLexical capturedLexical nestedAccepted)
            declarationAccepted)
        programAccepted

/-- For a program beginning with a function declaration, every site emitted
by that declaration's parameter-extended body walk occurs in the accepted
whole-program reference result. -/
theorem references_head_function_body_sites_mem
    {fuel : Nat} {forms : List Node} {builtins globalEnvironment : Environment}
    {definitions : Definitions} {allSites bodySites tailSites : List Site}
    {form : Node} {tail : List Node} {parts : Node × List Node × Node}
    {inner : Environment}
    (formsEq : forms = form :: tail)
    (builtinsAccepted : globals forms builtins = some globalEnvironment)
    (definitionsAccepted : definitionScopes forms globalEnvironment = some definitions)
    (functionAccepted : functionParts form = some parts)
    (parametersAccepted : bindParameters parts.2.1 globalEnvironment = some inner)
    (bodyAccepted : walk fuel definitions inner parts.2.2 = some bodySites)
    (tailAccepted : walkProgram fuel definitions tail globalEnvironment = some tailSites)
    (referencesAccepted : references fuel forms builtins = some allSites) :
    ∀ site, site ∈ bodySites → site ∈ allSites := by
  have declarationAccepted :
      walkDeclaration fuel definitions form globalEnvironment =
        some (bodySites, globalEnvironment) := by
    unfold walkDeclaration
    simp [functionAccepted, parametersAccepted, bodyAccepted]
  have acceptedScopes : ∃ actualDefinitions,
      definitionScopes forms globalEnvironment = some actualDefinitions ∧
      walkProgram fuel actualDefinitions forms globalEnvironment = some allSites := by
    simpa [references, builtinsAccepted] using referencesAccepted
  obtain ⟨actualDefinitions, scopesFromReferences, programFromReferences⟩ := acceptedScopes
  have definitionsEquality : actualDefinitions = definitions :=
    Option.some.inj (scopesFromReferences.symm.trans definitionsAccepted)
  subst actualDefinitions
  have programAccepted :
      walkProgram fuel definitions (form :: tail) globalEnvironment = some allSites := by
    simpa [formsEq] using programFromReferences
  exact walkProgram_head_declaration_sites_mem declarationAccepted tailAccepted
    programAccepted

/-- Any function declaration selected by a position-preserving program-walk
occurrence has its body sites included in the complete accepted references
result, including declarations following value declarations. -/
theorem references_occurrence_function_body_sites_mem
    {fuel : Nat} {forms : List Node} {builtins globalEnvironment : Environment}
    {definitions : Definitions} {allSites declarationSites bodySites : List Site}
    {targetEnvironment next inner : Environment}
    {form : Node} {parts : Node × List Node × Node}
    (builtinsAccepted : globals forms builtins = some globalEnvironment)
    (definitionsAccepted : definitionScopes forms globalEnvironment = some definitions)
    (referencesAccepted : references fuel forms builtins = some allSites)
    (occurrence : ProgramDeclarationOccurrence fuel definitions forms globalEnvironment
      form targetEnvironment declarationSites next)
    (functionPartsAccepted : functionParts form = some parts)
    (parametersAccepted : bindParameters parts.2.1 targetEnvironment = some inner)
    (bodyAccepted : walk fuel definitions inner parts.2.2 = some bodySites) :
    ∀ site, site ∈ bodySites → site ∈ allSites := by
  have acceptedScopes : ∃ actualDefinitions,
      definitionScopes forms globalEnvironment = some actualDefinitions ∧
      walkProgram fuel actualDefinitions forms globalEnvironment = some allSites := by
    simpa [references, builtinsAccepted] using referencesAccepted
  obtain ⟨actualDefinitions, scopesFromReferences, programFromReferences⟩ := acceptedScopes
  have definitionsEquality : actualDefinitions = definitions :=
    Option.some.inj (scopesFromReferences.symm.trans definitionsAccepted)
  subst actualDefinitions
  exact walkProgram_occurrence_function_body_sites_mem occurrence functionPartsAccepted
    parametersAccepted bodyAccepted programFromReferences

theorem check_sound (fuel : Nat) (forms : List Node) (builtins : Environment)
    (accepted : check fuel forms builtins = true) :
    ∃ sites, references fuel forms builtins = some sites ∧ ∀ site ∈ sites, Corresponds site := by
  unfold check at accepted
  cases result : references fuel forms builtins with
  | none => simp [result] at accepted
  | some sites =>
      refine ⟨sites, rfl, ?_⟩
      have all : sites.all accepts = true := by simpa [result] using accepted
      intro site member
      exact accepts_sound site (List.all_eq_true.mp all site member)

theorem check_selected_identities_in_caller (fuel : Nat) (forms : List Node)
    (builtins : Environment) (accepted : check fuel forms builtins = true) :
    ∃ sites, references fuel forms builtins = some sites ∧
      ∀ site ∈ sites, accepts site = true ∧
        site.selected ∈ site.caller.map (fun entry => entry.identity) := by
  unfold check at accepted
  cases result : references fuel forms builtins with
  | none => simp [result] at accepted
  | some sites =>
      have allAccepted : sites.all accepts = true := by simpa [result] using accepted
      refine ⟨sites, rfl, ?_⟩
      intro site member
      have siteAccepted := List.all_eq_true.mp allAccepted site member
      obtain ⟨binding, bindingMember, selected⟩ :=
        accepts_selected_identity_in_caller site siteAccepted
      exact ⟨siteAccepted, List.mem_map.mpr ⟨binding, bindingMember, selected⟩⟩

end NLisp.CBindingWalk
