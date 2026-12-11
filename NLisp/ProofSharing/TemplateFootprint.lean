import NLisp.ProofSharing.DerivationTemplate
import NLisp.ProofSharing.Instantiation
import NLisp.ProofSharing.CheckedInterface

/-! # Abstract binding-reference footprint of a derivation template

The footprint records abstract references syntactically occurring anywhere
in a template, including rule bodies, endpoints, and list contexts. It does
not infer types or lexical visibility and therefore is not yet a complete
semantic binding interface. The executable traversal is fuel-bounded and
returns `none` when its budget is insufficient, so exhaustion cannot be
mistaken for an empty footprint.
-/

namespace NLisp.ProofSharing

mutual
  def bindingsInAbstractTreeFuel : Nat → AbstractTree → Option (List AbstractBinding)
    | 0, _ => none
    | fuel + 1, .atom atom => some [atom.binding]
    | fuel + 1, .list children => bindingsInAbstractTreesFuel fuel children

  def bindingsInAbstractTreesFuel : Nat → List AbstractTree → Option (List AbstractBinding)
    | 0, _ => none
    | fuel + 1, [] => some []
    | fuel + 1, head :: tail => do
        let headBindings ← bindingsInAbstractTreeFuel fuel head
        let tailBindings ← bindingsInAbstractTreesFuel fuel tail
        pure (headBindings ++ tailBindings)

  def bindingsInTemplateFuel : Nat → DerivationTemplate → Option (List AbstractBinding)
    | 0, _ => none
    | fuel + 1, .refl tree => bindingsInAbstractTreeFuel fuel tree
    | fuel + 1, .congList pre suffix child => do
        let preBindings ← bindingsInAbstractTreesFuel fuel pre
        let suffixBindings ← bindingsInAbstractTreesFuel fuel suffix
        let childBindings ← bindingsInTemplateFuel fuel child
        pure (preBindings ++ suffixBindings ++ childBindings)
    | fuel + 1, .macroStep _ _ _ _ rule input output => do
        let ruleBindings ← bindingsInAbstractTreeFuel fuel rule
        let inputBindings ← bindingsInAbstractTreeFuel fuel input
        let outputBindings ← bindingsInAbstractTreeFuel fuel output
        pure (ruleBindings ++ inputBindings ++ outputBindings)
    | fuel + 1, .trans first second => do
        let firstBindings ← bindingsInTemplateFuel fuel first
        let secondBindings ← bindingsInTemplateFuel fuel second
        pure (firstBindings ++ secondBindings)
end

mutual
  inductive BindingOccursTree : AbstractTree → AbstractBinding → Prop where
    | atom (value : AbstractAtom) : BindingOccursTree (.atom value) value.binding
    | list {children : List AbstractTree} {binding : AbstractBinding} :
        BindingOccursTrees children binding → BindingOccursTree (.list children) binding

  inductive BindingOccursTrees : List AbstractTree → AbstractBinding → Prop where
    | head {head : AbstractTree} {tail : List AbstractTree} {binding : AbstractBinding} :
        BindingOccursTree head binding → BindingOccursTrees (head :: tail) binding
    | tail {head : AbstractTree} {tail : List AbstractTree} {binding : AbstractBinding} :
        BindingOccursTrees tail binding → BindingOccursTrees (head :: tail) binding
end

private theorem mem_of_get?_eq_some {α : Type} (values : List α)
    (index : Nat) (value : α) (selected : values.get? index = some value) :
    value ∈ values := by
  induction values generalizing index with
  | nil => simp at selected
  | cons head tail ih =>
      cases index with
      | zero =>
          simp only [List.get?] at selected
          have equal := Option.some.inj selected
          subst value
          simp
      | succ index =>
          simp only [List.get?] at selected
          exact List.mem_cons_of_mem head (ih index selected)

private theorem BindingOccursTrees.of_mem_of_occurs {trees : List AbstractTree}
    {tree : AbstractTree} {binding : AbstractBinding}
    (member : tree ∈ trees) (occurs : BindingOccursTree tree binding) :
    BindingOccursTrees trees binding := by
  induction trees generalizing occurs with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with same | inTail
      · subst head
        exact BindingOccursTrees.head occurs
      · exact BindingOccursTrees.tail (ih inTail occurs)

/-- Selecting an abstract atom at any valid tree path witnesses that the
atom's binding role occurs in the enclosing abstract tree. -/
theorem BindingOccursTree.of_abstractTreeAtPath_atom
    (tree : AbstractTree) (path : List Nat) (atom : AbstractAtom)
    (selected : abstractTreeAtPath tree path = some (.atom atom)) :
    BindingOccursTree tree atom.binding := by
  induction path generalizing tree with
  | nil =>
      simp only [abstractTreeAtPath] at selected
      have treeEq : tree = .atom atom := Option.some.inj selected
      subst tree
      exact BindingOccursTree.atom atom
  | cons index suffix ih =>
      cases tree with
      | atom value => simp [abstractTreeAtPath] at selected
      | list children =>
          cases childResult : children.get? index with
          | none => simp [abstractTreeAtPath, childResult] at selected
          | some child =>
              have childSelected : abstractTreeAtPath child suffix = some (.atom atom) := by
                simpa [abstractTreeAtPath, childResult] using selected
              have childOccurs := ih child childSelected
              have childMember : child ∈ children :=
                mem_of_get?_eq_some children index child childResult
              exact BindingOccursTree.list
                (BindingOccursTrees.of_mem_of_occurs childMember childOccurs)

inductive BindingOccursTemplate : DerivationTemplate → AbstractBinding → Prop where
  | refl {tree : AbstractTree} {binding : AbstractBinding} :
      BindingOccursTree tree binding →
        BindingOccursTemplate (.refl tree) binding
  | congPre {pre suffix : List AbstractTree} {child : DerivationTemplate}
      {binding : AbstractBinding} :
      BindingOccursTrees pre binding →
        BindingOccursTemplate (.congList pre suffix child) binding
  | congSuffix {pre suffix : List AbstractTree} {child : DerivationTemplate}
      {binding : AbstractBinding} :
      BindingOccursTrees suffix binding →
        BindingOccursTemplate (.congList pre suffix child) binding
  | congChild {pre suffix : List AbstractTree} {child : DerivationTemplate}
      {binding : AbstractBinding} :
      BindingOccursTemplate child binding →
        BindingOccursTemplate (.congList pre suffix child) binding
  | macroRule {origin fuel fresh final : Nat} {rule input output : AbstractTree}
      {binding : AbstractBinding} :
      BindingOccursTree rule binding →
        BindingOccursTemplate (.macroStep origin fuel fresh final rule input output) binding
  | macroInput {origin fuel fresh final : Nat} {rule input output : AbstractTree}
      {binding : AbstractBinding} :
      BindingOccursTree input binding →
        BindingOccursTemplate (.macroStep origin fuel fresh final rule input output) binding
  | macroOutput {origin fuel fresh final : Nat} {rule input output : AbstractTree}
      {binding : AbstractBinding} :
      BindingOccursTree output binding →
        BindingOccursTemplate (.macroStep origin fuel fresh final rule input output) binding
  | transLeft {first second : DerivationTemplate} {binding : AbstractBinding} :
      BindingOccursTemplate first binding →
        BindingOccursTemplate (.trans first second) binding
  | transRight {first second : DerivationTemplate} {binding : AbstractBinding} :
      BindingOccursTemplate second binding →
        BindingOccursTemplate (.trans first second) binding

/-- A selected role in a macro input is part of the derivation template's
syntactic footprint. -/
theorem BindingOccursTemplate.macroInput_of_abstractTreeAtPath
    (origin fuel fresh final : Nat) (rule input output : AbstractTree)
    (path : List Nat) (atom : AbstractAtom)
    (selected : abstractTreeAtPath input path = some (.atom atom)) :
    BindingOccursTemplate (.macroStep origin fuel fresh final rule input output)
      atom.binding :=
  BindingOccursTemplate.macroInput
    (BindingOccursTree.of_abstractTreeAtPath_atom input path atom selected)

/-- A selected role in a macro output is part of the derivation template's
syntactic footprint. -/
theorem BindingOccursTemplate.macroOutput_of_abstractTreeAtPath
    (origin fuel fresh final : Nat) (rule input output : AbstractTree)
    (path : List Nat) (atom : AbstractAtom)
    (selected : abstractTreeAtPath output path = some (.atom atom)) :
    BindingOccursTemplate (.macroStep origin fuel fresh final rule input output)
      atom.binding :=
  BindingOccursTemplate.macroOutput
    (BindingOccursTree.of_abstractTreeAtPath_atom output path atom selected)

private theorem mem_append_iff {α : Type} (left right : List α) (value : α) :
    value ∈ left ++ right ↔ value ∈ left ∨ value ∈ right := by
  induction left with
  | nil => simp
  | cons head tail ih => simp [ih, or_assoc]

private theorem mem_append3_left {α : Type} (first second third : List α)
    (value : α) (member : value ∈ first) : value ∈ first ++ second ++ third := by
  apply (mem_append_iff _ _ _).2
  exact Or.inl ((mem_append_iff _ _ _).2 (Or.inl member))

private theorem mem_append3_middle {α : Type} (first second third : List α)
    (value : α) (member : value ∈ second) : value ∈ first ++ second ++ third := by
  apply (mem_append_iff _ _ _).2
  exact Or.inl ((mem_append_iff _ _ _).2 (Or.inr member))

private theorem mem_append3_right {α : Type} (first second third : List α)
    (value : α) (member : value ∈ third) : value ∈ first ++ second ++ third := by
  apply (mem_append_iff _ _ _).2
  exact Or.inr member

theorem bindingsInAbstractTreeFuel_sound (fuel : Nat) (tree : AbstractTree)
    (bindings : List AbstractBinding)
    (accepted : bindingsInAbstractTreeFuel fuel tree = some bindings)
    (binding : AbstractBinding) (occurs : BindingOccursTree tree binding) :
    binding ∈ bindings := by
  exact BindingOccursTree.rec
    (motive_1 := fun tree binding _ => ∀ fuel bindings,
      bindingsInAbstractTreeFuel fuel tree = some bindings → binding ∈ bindings)
    (motive_2 := fun trees binding _ => ∀ fuel bindings,
      bindingsInAbstractTreesFuel fuel trees = some bindings → binding ∈ bindings)
    (fun value fuel bindings accepted => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreeFuel] at accepted
      | succ fuel =>
          simp [bindingsInAbstractTreeFuel] at accepted
          subst bindings
          simp)
    (fun {children} {binding} childOccurs childSound fuel bindings accepted => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreeFuel] at accepted
      | succ fuel =>
          exact childSound fuel bindings
            (by simpa [bindingsInAbstractTreeFuel] using accepted))
    (fun {head} {tail} {binding} headOccurs headSound fuel bindings accepted => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreesFuel] at accepted
      | succ fuel =>
          cases headResult : bindingsInAbstractTreeFuel fuel head with
          | none => simp [bindingsInAbstractTreesFuel, headResult] at accepted
          | some headBindings =>
              cases tailResult : bindingsInAbstractTreesFuel fuel tail with
              | none => simp [bindingsInAbstractTreesFuel, headResult, tailResult] at accepted
              | some tailBindings =>
                  have bindingsEq : headBindings ++ tailBindings = bindings := by
                    simpa [bindingsInAbstractTreesFuel, headResult, tailResult] using accepted
                  subst bindings
                  have inHead := headSound fuel headBindings headResult
                  exact (mem_append_iff headBindings tailBindings binding).2 (Or.inl inHead))
    (fun {head} {tail} {binding} tailOccurs tailSound fuel bindings accepted => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreesFuel] at accepted
      | succ fuel =>
          cases headResult : bindingsInAbstractTreeFuel fuel head with
          | none => simp [bindingsInAbstractTreesFuel, headResult] at accepted
          | some headBindings =>
              cases tailResult : bindingsInAbstractTreesFuel fuel tail with
              | none => simp [bindingsInAbstractTreesFuel, headResult, tailResult] at accepted
              | some tailBindings =>
                  have bindingsEq : headBindings ++ tailBindings = bindings := by
                    simpa [bindingsInAbstractTreesFuel, headResult, tailResult] using accepted
                  subst bindings
                  have inTail := tailSound fuel tailBindings tailResult
                  exact (mem_append_iff headBindings tailBindings binding).2 (Or.inr inTail))
    occurs fuel bindings accepted

/-- Successful abstract-tree extraction returns no binding identities beyond
those syntactically present in the tree. -/
theorem bindingsInAbstractTreeFuel_complete (fuel : Nat) (tree : AbstractTree)
    (bindings : List AbstractBinding)
    (accepted : bindingsInAbstractTreeFuel fuel tree = some bindings)
    (binding : AbstractBinding) (member : binding ∈ bindings) :
    BindingOccursTree tree binding := by
  exact AbstractTree.rec
    (motive_1 := fun tree => ∀ fuel bindings,
      bindingsInAbstractTreeFuel fuel tree = some bindings → ∀ binding,
        binding ∈ bindings → BindingOccursTree tree binding)
    (motive_2 := fun trees => ∀ fuel bindings,
      bindingsInAbstractTreesFuel fuel trees = some bindings → ∀ binding,
        binding ∈ bindings → BindingOccursTrees trees binding)
    (fun value fuel bindings accepted binding member => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreeFuel] at accepted
      | succ fuel =>
          have bindingsEq : [value.binding] = bindings := by
            simpa [bindingsInAbstractTreeFuel] using Option.some.inj accepted
          subst bindings
          simp at member
          subst binding
          exact BindingOccursTree.atom value)
    (fun children childComplete fuel bindings accepted binding member => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreeFuel] at accepted
      | succ fuel =>
          exact BindingOccursTree.list
            (childComplete fuel bindings
              (by simpa [bindingsInAbstractTreeFuel] using accepted) binding member))
    (by
      intro fuel bindings accepted binding member
      cases fuel with
      | zero => simp [bindingsInAbstractTreesFuel] at accepted
      | succ fuel =>
          simp [bindingsInAbstractTreesFuel] at accepted
          subst bindings
          simp at member)
    (fun head tail headComplete tailComplete fuel bindings accepted binding member => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreesFuel] at accepted
      | succ fuel =>
          cases headResult : bindingsInAbstractTreeFuel fuel head with
          | none => simp [bindingsInAbstractTreesFuel, headResult] at accepted
          | some headBindings =>
              cases tailResult : bindingsInAbstractTreesFuel fuel tail with
              | none => simp [bindingsInAbstractTreesFuel, headResult, tailResult] at accepted
              | some tailBindings =>
                  have bindingsEq : headBindings ++ tailBindings = bindings := by
                    simpa [bindingsInAbstractTreesFuel, headResult, tailResult] using accepted
                  have split : binding ∈ headBindings ∨ binding ∈ tailBindings :=
                    (mem_append_iff headBindings tailBindings binding).1
                      (bindingsEq ▸ member)
                  cases split with
                  | inl headMember =>
                      exact BindingOccursTrees.head
                        (headComplete fuel headBindings headResult binding headMember)
                  | inr tailMember =>
                      exact BindingOccursTrees.tail
                        (tailComplete fuel tailBindings tailResult binding tailMember))
    tree fuel bindings accepted binding member

/-- List form of completeness for the fuel-bounded abstract syntax walker. -/
theorem bindingsInAbstractTreesFuel_complete (fuel : Nat) (trees : List AbstractTree)
    (bindings : List AbstractBinding)
    (accepted : bindingsInAbstractTreesFuel fuel trees = some bindings)
    (binding : AbstractBinding) (member : binding ∈ bindings) :
    BindingOccursTrees trees binding := by
  exact AbstractTree.rec_1
    (motive_1 := fun tree => ∀ fuel bindings,
      bindingsInAbstractTreeFuel fuel tree = some bindings → ∀ binding,
        binding ∈ bindings → BindingOccursTree tree binding)
    (motive_2 := fun trees => ∀ fuel bindings,
      bindingsInAbstractTreesFuel fuel trees = some bindings → ∀ binding,
        binding ∈ bindings → BindingOccursTrees trees binding)
    (fun value fuel bindings accepted binding member => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreeFuel] at accepted
      | succ fuel =>
          have bindingsEq : [value.binding] = bindings := by
            simpa [bindingsInAbstractTreeFuel] using Option.some.inj accepted
          subst bindings
          simp at member
          subst binding
          exact BindingOccursTree.atom value)
    (fun children childComplete fuel bindings accepted binding member => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreeFuel] at accepted
      | succ fuel =>
          exact BindingOccursTree.list
            (childComplete fuel bindings
              (by simpa [bindingsInAbstractTreeFuel] using accepted) binding member))
    (by
      intro fuel bindings accepted binding member
      cases fuel with
      | zero => simp [bindingsInAbstractTreesFuel] at accepted
      | succ fuel =>
          simp [bindingsInAbstractTreesFuel] at accepted
          subst bindings
          simp at member)
    (fun head tail headComplete tailComplete fuel bindings accepted binding member => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreesFuel] at accepted
      | succ fuel =>
          cases headResult : bindingsInAbstractTreeFuel fuel head with
          | none => simp [bindingsInAbstractTreesFuel, headResult] at accepted
          | some headBindings =>
              cases tailResult : bindingsInAbstractTreesFuel fuel tail with
              | none => simp [bindingsInAbstractTreesFuel, headResult, tailResult] at accepted
              | some tailBindings =>
                  have bindingsEq : headBindings ++ tailBindings = bindings := by
                    simpa [bindingsInAbstractTreesFuel, headResult, tailResult] using accepted
                  have split : binding ∈ headBindings ∨ binding ∈ tailBindings :=
                    (mem_append_iff headBindings tailBindings binding).1
                      (bindingsEq ▸ member)
                  cases split with
                  | inl headMember =>
                      exact BindingOccursTrees.head
                        (headComplete fuel headBindings headResult binding headMember)
                  | inr tailMember =>
                      exact BindingOccursTrees.tail
                        (tailComplete fuel tailBindings tailResult binding tailMember))
    trees fuel bindings accepted binding member

theorem bindingsInAbstractTreesFuel_sound (fuel : Nat) (trees : List AbstractTree)
    (bindings : List AbstractBinding)
    (accepted : bindingsInAbstractTreesFuel fuel trees = some bindings)
    (binding : AbstractBinding) (occurs : BindingOccursTrees trees binding) :
    binding ∈ bindings := by
  exact BindingOccursTrees.rec
    (motive_1 := fun tree binding _ => ∀ fuel bindings,
      bindingsInAbstractTreeFuel fuel tree = some bindings → binding ∈ bindings)
    (motive_2 := fun trees binding _ => ∀ fuel bindings,
      bindingsInAbstractTreesFuel fuel trees = some bindings → binding ∈ bindings)
    (fun value fuel bindings accepted => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreeFuel] at accepted
      | succ fuel =>
          simp [bindingsInAbstractTreeFuel] at accepted
          subst bindings
          simp)
    (fun {children} {binding} childOccurs childSound fuel bindings accepted => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreeFuel] at accepted
      | succ fuel =>
          exact childSound fuel bindings
            (by simpa [bindingsInAbstractTreeFuel] using accepted))
    (fun {head} {tail} {binding} headOccurs headSound fuel bindings accepted => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreesFuel] at accepted
      | succ fuel =>
          cases headResult : bindingsInAbstractTreeFuel fuel head with
          | none => simp [bindingsInAbstractTreesFuel, headResult] at accepted
          | some headBindings =>
              cases tailResult : bindingsInAbstractTreesFuel fuel tail with
              | none => simp [bindingsInAbstractTreesFuel, headResult, tailResult] at accepted
              | some tailBindings =>
                  have bindingsEq : headBindings ++ tailBindings = bindings := by
                    simpa [bindingsInAbstractTreesFuel, headResult, tailResult] using accepted
                  subst bindings
                  have inHead := headSound fuel headBindings headResult
                  exact (mem_append_iff headBindings tailBindings binding).2 (Or.inl inHead))
    (fun {head} {tail} {binding} tailOccurs tailSound fuel bindings accepted => by
      cases fuel with
      | zero => simp [bindingsInAbstractTreesFuel] at accepted
      | succ fuel =>
          cases headResult : bindingsInAbstractTreeFuel fuel head with
          | none => simp [bindingsInAbstractTreesFuel, headResult] at accepted
          | some headBindings =>
              cases tailResult : bindingsInAbstractTreesFuel fuel tail with
              | none => simp [bindingsInAbstractTreesFuel, headResult, tailResult] at accepted
              | some tailBindings =>
                  have bindingsEq : headBindings ++ tailBindings = bindings := by
                    simpa [bindingsInAbstractTreesFuel, headResult, tailResult] using accepted
                  subst bindings
                  have inTail := tailSound fuel tailBindings tailResult
                  exact (mem_append_iff headBindings tailBindings binding).2 (Or.inr inTail))
    occurs fuel bindings accepted

theorem bindingsInTemplateFuel_sound (fuel : Nat) (template : DerivationTemplate)
    (bindings : List AbstractBinding)
    (accepted : bindingsInTemplateFuel fuel template = some bindings)
    (binding : AbstractBinding) (occurs : BindingOccursTemplate template binding) :
    binding ∈ bindings := by
  cases template with
  | refl tree =>
      cases occurs with
      | refl treeOccurs =>
          cases fuel with
          | zero => simp [bindingsInTemplateFuel] at accepted
          | succ fuel =>
              exact bindingsInAbstractTreeFuel_sound fuel tree bindings
                (by simpa [bindingsInTemplateFuel] using accepted) binding treeOccurs
  | congList pre suffix child =>
      cases occurs with
      | congPre preOccurs =>
          cases fuel with
          | zero => simp [bindingsInTemplateFuel] at accepted
          | succ fuel =>
              cases preResult : bindingsInAbstractTreesFuel fuel pre with
              | none => simp [bindingsInTemplateFuel, preResult] at accepted
              | some preBindings =>
                  cases suffixResult : bindingsInAbstractTreesFuel fuel suffix with
                  | none => simp [bindingsInTemplateFuel, preResult, suffixResult] at accepted
                  | some suffixBindings =>
                      cases childResult : bindingsInTemplateFuel fuel child with
                      | none => simp [bindingsInTemplateFuel, preResult, suffixResult,
                          childResult] at accepted
                      | some childBindings =>
                          have allEq : preBindings ++ suffixBindings ++ childBindings = bindings := by
                            simpa [bindingsInTemplateFuel, preResult, suffixResult,
                              childResult] using accepted
                          subst bindings
                          have inPre := bindingsInAbstractTreesFuel_sound fuel pre
                            preBindings preResult binding preOccurs
                          exact mem_append3_left preBindings suffixBindings childBindings
                            binding inPre
      | congSuffix suffixOccurs =>
          cases fuel with
          | zero => simp [bindingsInTemplateFuel] at accepted
          | succ fuel =>
              cases preResult : bindingsInAbstractTreesFuel fuel pre with
              | none => simp [bindingsInTemplateFuel, preResult] at accepted
              | some preBindings =>
                  cases suffixResult : bindingsInAbstractTreesFuel fuel suffix with
                  | none => simp [bindingsInTemplateFuel, preResult, suffixResult] at accepted
                  | some suffixBindings =>
                      cases childResult : bindingsInTemplateFuel fuel child with
                      | none => simp [bindingsInTemplateFuel, preResult, suffixResult,
                          childResult] at accepted
                      | some childBindings =>
                          have allEq : preBindings ++ suffixBindings ++ childBindings = bindings := by
                            simpa [bindingsInTemplateFuel, preResult, suffixResult,
                              childResult] using accepted
                          subst bindings
                          have inSuffix := bindingsInAbstractTreesFuel_sound fuel suffix
                            suffixBindings suffixResult binding suffixOccurs
                          exact mem_append3_middle preBindings suffixBindings childBindings
                            binding inSuffix
      | congChild childOccurs =>
          cases fuel with
          | zero => simp [bindingsInTemplateFuel] at accepted
          | succ fuel =>
              cases preResult : bindingsInAbstractTreesFuel fuel pre with
              | none => simp [bindingsInTemplateFuel, preResult] at accepted
              | some preBindings =>
                  cases suffixResult : bindingsInAbstractTreesFuel fuel suffix with
                  | none => simp [bindingsInTemplateFuel, preResult, suffixResult] at accepted
                  | some suffixBindings =>
                      cases childResult : bindingsInTemplateFuel fuel child with
                      | none => simp [bindingsInTemplateFuel, preResult, suffixResult,
                          childResult] at accepted
                      | some childBindings =>
                          have allEq : preBindings ++ suffixBindings ++ childBindings = bindings := by
                            simpa [bindingsInTemplateFuel, preResult, suffixResult,
                              childResult] using accepted
                          subst bindings
                          have inChild := bindingsInTemplateFuel_sound fuel child
                            childBindings childResult binding childOccurs
                          exact mem_append3_right preBindings suffixBindings childBindings
                            binding inChild
  | macroStep origin fuelArg fresh final rule input output =>
      cases occurs with
      | macroRule ruleOccurs =>
          cases fuel with
          | zero => simp [bindingsInTemplateFuel] at accepted
          | succ fuel =>
              cases ruleResult : bindingsInAbstractTreeFuel fuel rule with
              | none => simp [bindingsInTemplateFuel, ruleResult] at accepted
              | some ruleBindings =>
                  cases inputResult : bindingsInAbstractTreeFuel fuel input with
                  | none => simp [bindingsInTemplateFuel, ruleResult, inputResult] at accepted
                  | some inputBindings =>
                      cases outputResult : bindingsInAbstractTreeFuel fuel output with
                      | none => simp [bindingsInTemplateFuel, ruleResult, inputResult,
                          outputResult] at accepted
                      | some outputBindings =>
                          have allEq : ruleBindings ++ inputBindings ++ outputBindings = bindings := by
                            simpa [bindingsInTemplateFuel, ruleResult, inputResult,
                              outputResult] using accepted
                          subst bindings
                          have inRule := bindingsInAbstractTreeFuel_sound fuel rule
                            ruleBindings ruleResult binding ruleOccurs
                          exact mem_append3_left ruleBindings inputBindings outputBindings
                            binding inRule
      | macroInput inputOccurs =>
          cases fuel with
          | zero => simp [bindingsInTemplateFuel] at accepted
          | succ fuel =>
              cases ruleResult : bindingsInAbstractTreeFuel fuel rule with
              | none => simp [bindingsInTemplateFuel, ruleResult] at accepted
              | some ruleBindings =>
                  cases inputResult : bindingsInAbstractTreeFuel fuel input with
                  | none => simp [bindingsInTemplateFuel, ruleResult, inputResult] at accepted
                  | some inputBindings =>
                      cases outputResult : bindingsInAbstractTreeFuel fuel output with
                      | none => simp [bindingsInTemplateFuel, ruleResult, inputResult,
                          outputResult] at accepted
                      | some outputBindings =>
                          have allEq : ruleBindings ++ inputBindings ++ outputBindings = bindings := by
                            simpa [bindingsInTemplateFuel, ruleResult, inputResult,
                              outputResult] using accepted
                          subst bindings
                          have inInput := bindingsInAbstractTreeFuel_sound fuel input
                            inputBindings inputResult binding inputOccurs
                          exact mem_append3_middle ruleBindings inputBindings outputBindings
                            binding inInput
      | macroOutput outputOccurs =>
          cases fuel with
          | zero => simp [bindingsInTemplateFuel] at accepted
          | succ fuel =>
              cases ruleResult : bindingsInAbstractTreeFuel fuel rule with
              | none => simp [bindingsInTemplateFuel, ruleResult] at accepted
              | some ruleBindings =>
                  cases inputResult : bindingsInAbstractTreeFuel fuel input with
                  | none => simp [bindingsInTemplateFuel, ruleResult, inputResult] at accepted
                  | some inputBindings =>
                      cases outputResult : bindingsInAbstractTreeFuel fuel output with
                      | none => simp [bindingsInTemplateFuel, ruleResult, inputResult,
                          outputResult] at accepted
                      | some outputBindings =>
                          have allEq : ruleBindings ++ inputBindings ++ outputBindings = bindings := by
                            simpa [bindingsInTemplateFuel, ruleResult, inputResult,
                              outputResult] using accepted
                          subst bindings
                          have inOutput := bindingsInAbstractTreeFuel_sound fuel output
                            outputBindings outputResult binding outputOccurs
                          exact mem_append3_right ruleBindings inputBindings outputBindings
                            binding inOutput
  | trans first second =>
      cases occurs with
      | transLeft firstOccurs =>
          cases fuel with
          | zero => simp [bindingsInTemplateFuel] at accepted
          | succ fuel =>
              cases firstResult : bindingsInTemplateFuel fuel first with
              | none => simp [bindingsInTemplateFuel, firstResult] at accepted
              | some firstBindings =>
                  cases secondResult : bindingsInTemplateFuel fuel second with
                  | none => simp [bindingsInTemplateFuel, firstResult, secondResult] at accepted
                  | some secondBindings =>
                      have allEq : firstBindings ++ secondBindings = bindings := by
                        simpa [bindingsInTemplateFuel, firstResult, secondResult] using accepted
                      subst bindings
                      have inFirst := bindingsInTemplateFuel_sound fuel first
                        firstBindings firstResult binding firstOccurs
                      exact (mem_append_iff firstBindings secondBindings binding).2
                        (Or.inl inFirst)
      | transRight secondOccurs =>
          cases fuel with
          | zero => simp [bindingsInTemplateFuel] at accepted
          | succ fuel =>
              cases firstResult : bindingsInTemplateFuel fuel first with
              | none => simp [bindingsInTemplateFuel, firstResult] at accepted
              | some firstBindings =>
                  cases secondResult : bindingsInTemplateFuel fuel second with
                  | none => simp [bindingsInTemplateFuel, firstResult, secondResult] at accepted
                  | some secondBindings =>
                      have allEq : firstBindings ++ secondBindings = bindings := by
                        simpa [bindingsInTemplateFuel, firstResult, secondResult] using accepted
                      subst bindings
                      have inSecond := bindingsInTemplateFuel_sound fuel second
                        secondBindings secondResult binding secondOccurs
                      exact (mem_append_iff firstBindings secondBindings binding).2
                        (Or.inr inSecond)

/-- A successful derivation-template extraction contains only identities that
actually occur in its rule, endpoints, context, or child derivations. -/
theorem bindingsInTemplateFuel_complete (fuel : Nat) (template : DerivationTemplate)
    (bindings : List AbstractBinding)
    (accepted : bindingsInTemplateFuel fuel template = some bindings)
    (binding : AbstractBinding) (member : binding ∈ bindings) :
    BindingOccursTemplate template binding := by
  induction template generalizing fuel bindings with
  | refl tree =>
      cases fuel with
      | zero => simp [bindingsInTemplateFuel] at accepted
      | succ fuel =>
          exact BindingOccursTemplate.refl
            (bindingsInAbstractTreeFuel_complete fuel tree bindings
              (by simpa [bindingsInTemplateFuel] using accepted) binding member)
  | congList pre suffix child ih =>
      cases fuel with
      | zero => simp [bindingsInTemplateFuel] at accepted
      | succ fuel =>
          cases preResult : bindingsInAbstractTreesFuel fuel pre with
          | none => simp [bindingsInTemplateFuel, preResult] at accepted
          | some preBindings =>
              cases suffixResult : bindingsInAbstractTreesFuel fuel suffix with
              | none => simp [bindingsInTemplateFuel, preResult, suffixResult] at accepted
              | some suffixBindings =>
                  cases childResult : bindingsInTemplateFuel fuel child with
                  | none => simp [bindingsInTemplateFuel, preResult, suffixResult,
                      childResult] at accepted
                  | some childBindings =>
                      have allEq : preBindings ++ suffixBindings ++ childBindings = bindings := by
                        simpa [bindingsInTemplateFuel, preResult, suffixResult,
                          childResult] using accepted
                      have allEqAssoc : preBindings ++ (suffixBindings ++ childBindings) =
                          bindings := by
                        simpa [List.append_assoc] using allEq
                      have split1 := (mem_append_iff preBindings
                        (suffixBindings ++ childBindings) binding).1 (allEqAssoc ▸ member)
                      cases split1 with
                      | inl preMember =>
                          exact BindingOccursTemplate.congPre
                            (bindingsInAbstractTreesFuel_complete fuel pre preBindings
                              preResult binding preMember)
                      | inr suffixOrChild =>
                          have split2 := (mem_append_iff suffixBindings childBindings binding).1
                            suffixOrChild
                          cases split2 with
                            | inl suffixMember =>
                                exact BindingOccursTemplate.congSuffix
                                  (bindingsInAbstractTreesFuel_complete fuel suffix suffixBindings
                                    suffixResult binding suffixMember)
                            | inr childMember =>
                                exact BindingOccursTemplate.congChild
                                  (ih fuel childBindings childResult childMember)
  | macroStep origin fuelArg fresh final rule input output =>
      cases fuel with
      | zero => simp [bindingsInTemplateFuel] at accepted
      | succ fuel =>
          cases ruleResult : bindingsInAbstractTreeFuel fuel rule with
          | none => simp [bindingsInTemplateFuel, ruleResult] at accepted
          | some ruleBindings =>
              cases inputResult : bindingsInAbstractTreeFuel fuel input with
              | none => simp [bindingsInTemplateFuel, ruleResult, inputResult] at accepted
              | some inputBindings =>
                  cases outputResult : bindingsInAbstractTreeFuel fuel output with
                  | none => simp [bindingsInTemplateFuel, ruleResult, inputResult,
                      outputResult] at accepted
                  | some outputBindings =>
                      have allEq : ruleBindings ++ inputBindings ++ outputBindings = bindings := by
                        simpa [bindingsInTemplateFuel, ruleResult, inputResult,
                          outputResult] using accepted
                      have allEqAssoc : ruleBindings ++ (inputBindings ++ outputBindings) =
                          bindings := by
                        simpa [List.append_assoc] using allEq
                      have split1 := (mem_append_iff ruleBindings
                        (inputBindings ++ outputBindings) binding).1 (allEqAssoc ▸ member)
                      cases split1 with
                      | inl ruleMember =>
                          exact BindingOccursTemplate.macroRule
                            (bindingsInAbstractTreeFuel_complete fuel rule ruleBindings
                              ruleResult binding ruleMember)
                      | inr inputOrOutput =>
                          have split2 := (mem_append_iff inputBindings outputBindings binding).1
                            inputOrOutput
                          cases split2 with
                            | inl inputMember =>
                                exact BindingOccursTemplate.macroInput
                                  (bindingsInAbstractTreeFuel_complete fuel input inputBindings
                                    inputResult binding inputMember)
                            | inr outputMember =>
                                exact BindingOccursTemplate.macroOutput
                                  (bindingsInAbstractTreeFuel_complete fuel output outputBindings
                                    outputResult binding outputMember)
  | trans first second ihFirst ihSecond =>
      cases fuel with
      | zero => simp [bindingsInTemplateFuel] at accepted
      | succ fuel =>
          cases firstResult : bindingsInTemplateFuel fuel first with
          | none => simp [bindingsInTemplateFuel, firstResult] at accepted
          | some firstBindings =>
              cases secondResult : bindingsInTemplateFuel fuel second with
              | none => simp [bindingsInTemplateFuel, firstResult, secondResult] at accepted
              | some secondBindings =>
                  have allEq : firstBindings ++ secondBindings = bindings := by
                    simpa [bindingsInTemplateFuel, firstResult, secondResult] using accepted
                  rcases (mem_append_iff firstBindings secondBindings binding).1
                      (allEq ▸ member) with firstMember | secondMember
                  · exact BindingOccursTemplate.transLeft
                      (ihFirst fuel firstBindings firstResult firstMember)
                  · exact BindingOccursTemplate.transRight
                      (ihSecond fuel secondBindings secondResult secondMember)

/-- On every successful run, membership in the extracted finite footprint is
equivalent to syntactic occurrence in the derivation template. -/
theorem bindingsInTemplateFuel_mem_iff_occurs (fuel : Nat)
    (template : DerivationTemplate) (bindings : List AbstractBinding)
    (accepted : bindingsInTemplateFuel fuel template = some bindings)
    (binding : AbstractBinding) :
    binding ∈ bindings ↔ BindingOccursTemplate template binding := by
  constructor
  · exact bindingsInTemplateFuel_complete fuel template bindings accepted binding
  · exact bindingsInTemplateFuel_sound fuel template bindings accepted binding

def filterAbstractBindings (predicate : AbstractBinding → Option Nat)
    (bindings : List AbstractBinding) : List Nat :=
  bindings.filterMap predicate

private theorem mem_filterMap_of_mem {α β : Type} (predicate : α → Option β)
    (values : List α) (value : α) (image : β)
    (member : value ∈ values) (mapsTo : predicate value = some image) :
    image ∈ values.filterMap predicate := by
  induction values with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with same | inTail
      · subst head
        simp [List.filterMap, mapsTo]
      · cases headMap : predicate head with
        | none => simpa [List.filterMap, headMap] using ih inTail
        | some headImage =>
            simp [List.filterMap, headMap, ih inTail]

def externalSlotsInTemplate (fuel : Nat) (template : DerivationTemplate) :
    Option (List Nat) :=
  (bindingsInTemplateFuel fuel template).map (filterAbstractBindings fun
    | .external slot => some slot
    | _ => none)

def rigidIdentitiesInTemplate (fuel : Nat) (template : DerivationTemplate) :
    Option (List Nat) :=
  (bindingsInTemplateFuel fuel template).map (filterAbstractBindings fun
    | .rigid identity => some identity
    | _ => none)

def generatedOffsetsInTemplate (fuel : Nat) (template : DerivationTemplate) :
    Option (List Nat) :=
  (bindingsInTemplateFuel fuel template).map (filterAbstractBindings fun
    | .generated offset => some offset
    | _ => none)

def builtinIdentitiesInTemplate (fuel : Nat) (template : DerivationTemplate) :
    Option (List Nat) :=
  (bindingsInTemplateFuel fuel template).map (filterAbstractBindings fun
    | .builtin identity => some identity
    | _ => none)

theorem external_slot_occurrence_extracted (fuel : Nat) (template : DerivationTemplate)
    (bindings : List Nat) (accepted : externalSlotsInTemplate fuel template = some bindings)
    (slot : Nat) (occurs : BindingOccursTemplate template (.external slot)) :
    slot ∈ bindings := by
  unfold externalSlotsInTemplate at accepted
  cases extracted : bindingsInTemplateFuel fuel template with
  | none => simp [extracted] at accepted
  | some fullFootprint =>
      simp [extracted, filterAbstractBindings] at accepted
      subst bindings
      exact mem_filterMap_of_mem
        (fun
          | .external found => some found
          | _ => none)
        fullFootprint (.external slot) slot
        (bindingsInTemplateFuel_sound fuel template fullFootprint extracted
          (.external slot) occurs)
        rfl

/-- Executable check that each binding role extracted from a template has a
corresponding scoped typed occurrence. -/
def checkTemplateBindingCoverage (bindings : List AbstractBinding)
    (uses : List TypedScopedBindingUse) : Bool :=
  bindings.all fun binding => decide
    (∃ occurrence, occurrence ∈ uses ∧ occurrence.use.binding = binding)

theorem checkTemplateBindingCoverage_eq_true_iff
    (bindings : List AbstractBinding) (uses : List TypedScopedBindingUse) :
    checkTemplateBindingCoverage bindings uses = true ↔
      ∀ binding, binding ∈ bindings →
        ∃ occurrence, occurrence ∈ uses ∧ occurrence.use.binding = binding := by
  simp [checkTemplateBindingCoverage, List.all_eq_true]

/-- A typed interface certificate must pass executable coverage validation
for every abstract binding role in the template footprint. -/
structure CheckedTypedTemplateFootprint (interface : BindingInterface)
    (instantiation : BindingInstantiation) (template : DerivationTemplate) where
  fuel : Nat
  bindings : List AbstractBinding
  extracted : bindingsInTemplateFuel fuel template = some bindings
  uses : List TypedScopedBindingUse
  coverageAccepted : checkTemplateBindingCoverage bindings uses = true
  accepted : checkTypedScopedBindingUses interface instantiation uses = true

/-- Construct a checked template footprint from the complete input-and-output
occurrence resolution of a certified typed C-step. The remaining coverage
premise is the semantic bridge: every abstract role in the template must be
represented by one resolved typed occurrence. Scoped-use records themselves
are derived from the resolver result, so they cannot be supplied separately. -/
structure ResolvedCTypedTemplateFootprint
    (interface : BindingInterface) (instantiation : BindingInstantiation)
    (template : DerivationTemplate)
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence)) where
  resolved : List (TypedVariableOccurrence × TypedScopedBindingUse)
  resolution : resolveCTypedStepInputOutputOccurrences step resolve = some resolved
  footprint : CheckedTypedTemplateFootprint interface instantiation template
  eachResolvedRowFromInputOrOutput : ∀ pair, pair ∈ resolved →
    pair.1 ∈ collectCTypedStepInputOutputOccurrences step

/-- A resolved typed-step footprint supplies the occurrence-checking part of
the combined interface boundary. Structural, macro-contract, and abstract
tree-coverage checks remain explicit premises for the selected payload tree. -/
theorem ResolvedCTypedTemplateFootprint.accepts_interface_boundary
    {interface : BindingInterface} {instantiation : BindingInstantiation}
    {template : DerivationTemplate}
    {ruleSet corresponds source target arguments result}
    {step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result}
    {resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence)}
    (footprint : ResolvedCTypedTemplateFootprint
      interface instantiation template step resolve)
    (contract : NLisp.TypedExpansion.MacroContract inputTypes outputType)
    (tree : AbstractTree)
    (structureAccepted : checkInterfaceStructure interface = true)
    (contractAccepted : interface.checkMacroContract contract = true)
    (treeCovered : interfaceCoversAbstractTreeBindings interface tree) :
    checkInterfaceForResolvedTypedTree interface instantiation contract
      footprint.footprint.uses tree = true := by
  simp only [checkInterfaceForResolvedTypedTree, Bool.and_eq_true]
  constructor
  · constructor
    · exact structureAccepted
    · exact contractAccepted
  · constructor
    · exact footprint.footprint.accepted
    · exact checkInterfaceTreeBindingCoverage_complete interface tree treeCovered

/-- Construct a checked template footprint from the complete occurrence
resolution of a certified typed C-step. The remaining coverage premise is the
semantic bridge: every abstract role in the template must be represented by
one resolved typed output occurrence. Scoped-use records themselves are
derived from the resolver result, so they cannot be supplied independently
from the typed output. -/
def checkedTypedTemplateFootprintOfResolvedCTypedStep
    (interface : BindingInterface) (instantiation : BindingInstantiation)
    (template : DerivationTemplate) (fuel : Nat)
    (bindings : List AbstractBinding)
    (extracted : bindingsInTemplateFuel fuel template = some bindings)
    {ruleSet corresponds source target arguments result}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence))
    (resolved : List (TypedVariableOccurrence × TypedScopedBindingUse))
    (resolvedOk : resolveCTypedStepInputOutputOccurrences step resolve = some resolved)
    (coversResolved : ∀ binding, binding ∈ bindings →
      ∃ occurrence use, (occurrence, use) ∈ resolved ∧
        use.use.binding = binding)
    (accepted : checkTypedScopedBindingUses interface instantiation
      (resolved.map Prod.snd) = true) :
    ResolvedCTypedTemplateFootprint interface instantiation template step resolve := by
  have footprint : CheckedTypedTemplateFootprint interface instantiation template := by
    refine ⟨fuel, bindings, extracted, resolved.map Prod.snd, ?_, accepted⟩
    apply (checkTemplateBindingCoverage_eq_true_iff bindings
      (resolved.map Prod.snd)).2
    intro binding member
    obtain ⟨occurrence, use, pairMember, roleEq⟩ := coversResolved binding member
    exact ⟨use, List.mem_map_of_mem
      (fun pair : TypedVariableOccurrence × TypedScopedBindingUse => pair.snd)
      pairMember, roleEq⟩
  refine ⟨resolved, resolvedOk, footprint, ?_⟩
  intro pair pairMember
  have projected := resolveTypedVariableOccurrences_first_projection resolve
    (collectCTypedStepInputOutputOccurrences step) resolved resolvedOk
  have pairFirstMember : pair.1 ∈ resolved.map Prod.fst :=
    List.mem_map_of_mem (fun row : TypedVariableOccurrence × TypedScopedBindingUse => row.fst)
      pairMember
  rw [projected] at pairFirstMember
  exact pairFirstMember

/-- Every binding occurrence in a checked template footprint is represented
by a typed scoped variable that the interface admits and whose resolved
identity/type are validated by the typed-use checker. This is the sufficiency
bridge from a complete typed-use extraction to template-wide interface
coverage; producing that extraction remains a separate obligation. -/
theorem BindingOccursTemplate.covered_by_checked_typed_occurrence
    (interface : BindingInterface) (instantiation : BindingInstantiation)
    (template : DerivationTemplate)
    (footprint : CheckedTypedTemplateFootprint interface instantiation template)
    (binding : AbstractBinding) (occurs : BindingOccursTemplate template binding) :
    ∃ occurrence, occurrence ∈ footprint.uses ∧
      occurrence.use.binding = binding ∧
      interface.AdmitsTypedBindingUse occurrence.use ∧
      (∃ role, instantiation.Valid role ∧
        instantiation.realize role =
          NLisp.ScopedSyntax.bindingId occurrence.scope occurrence.value ∧
        role = occurrence.use.binding) ∧
      (resolveScopedVariable occurrence.scope occurrence.value).type =
        occurrence.use.type := by
  have inFootprint := bindingsInTemplateFuel_sound footprint.fuel template
    footprint.bindings footprint.extracted binding occurs
  have covers := (checkTemplateBindingCoverage_eq_true_iff
    footprint.bindings footprint.uses).1 footprint.coverageAccepted
      binding inFootprint
  obtain ⟨occurrence, member, bindingEq⟩ := covers
  obtain ⟨admitted, realization, typeCorrect⟩ :=
    checkTypedScopedBindingUses_sound interface instantiation footprint.uses
      occurrence member footprint.accepted
  exact ⟨occurrence, member, bindingEq, admitted, realization, typeCorrect⟩

end NLisp.ProofSharing

namespace NLisp.ProofSharing

open NLisp.CMacroCopy

/- A footprint agreement is enough to make every template payload concrete-
   equal, even when the binding codes differ on abstract identities that do
   not occur in that template. -/
mutual
  theorem instantiateTree_eq_of_occurrenceAgreement
      (first second : BindingCode) (tree : AbstractTree)
      (same : ∀ binding, BindingOccursTree tree binding →
        first.realize binding = second.realize binding) :
      instantiateTree first tree = instantiateTree second tree := by
    cases tree with
    | atom value =>
        cases value with
        | mk name origin binding =>
            have tokenEq := same binding (BindingOccursTree.atom _)
            simp [instantiateTree, instantiateAtom, tokenEq]
    | list children =>
        apply congrArg Tree.list
        exact instantiateTrees_eq_of_occurrenceAgreement first second children
          (fun binding occurs => same binding (.list occurs))

  theorem instantiateTrees_eq_of_occurrenceAgreement
      (first second : BindingCode) (trees : List AbstractTree)
      (same : ∀ binding, BindingOccursTrees trees binding →
        first.realize binding = second.realize binding) :
      instantiateAbstractTreeList first trees = instantiateAbstractTreeList second trees := by
    cases trees with
    | nil => rfl
    | cons head tail =>
        rw [instantiateAbstractTreeList_eq_map, instantiateAbstractTreeList_eq_map]
        simp only [List.map_cons]
        congr 1
        · exact instantiateTree_eq_of_occurrenceAgreement first second head
            (fun binding occurs => same binding (.head occurs))
        · rw [← instantiateAbstractTreeList_eq_map, ← instantiateAbstractTreeList_eq_map]
          exact instantiateTrees_eq_of_occurrenceAgreement first second tail
            (fun binding occurs => same binding (.tail occurs))
end

/-- Agreement on every binding identity appearing in a derivation template
implies equality of its concrete realization. The footprint is structural:
rule, input, output, context, and child payloads are all included. -/
theorem derivationRealizationAgreement_of_footprint
    (first second : BindingCode) (template : DerivationTemplate)
    (same : ∀ binding, BindingOccursTemplate template binding →
      first.realize binding = second.realize binding) :
    DerivationRealizationAgreement first second template := by
  induction template with
  | refl tree =>
      apply DerivationRealizationAgreement.refl
      exact instantiateTree_eq_of_occurrenceAgreement first second tree
        (fun binding occurs => same binding (.refl occurs))
  | congList pre suffix child ih =>
      apply DerivationRealizationAgreement.congList
      · exact instantiateTrees_eq_of_occurrenceAgreement first second pre
          (fun binding occurs => same binding (.congPre occurs))
      · exact instantiateTrees_eq_of_occurrenceAgreement first second suffix
          (fun binding occurs => same binding (.congSuffix occurs))
      · exact ih (fun binding occurs => same binding (.congChild occurs))
  | macroStep origin fuel fresh final rule input output =>
      apply DerivationRealizationAgreement.macroStep
      · exact instantiateTree_eq_of_occurrenceAgreement first second rule
          (fun binding occurs => same binding (.macroRule occurs))
      · exact instantiateTree_eq_of_occurrenceAgreement first second input
          (fun binding occurs => same binding (.macroInput occurs))
      · exact instantiateTree_eq_of_occurrenceAgreement first second output
          (fun binding occurs => same binding (.macroOutput occurs))
  | trans firstChild secondChild ihFirst ihSecond =>
      exact DerivationRealizationAgreement.trans firstChild secondChild
        (ihFirst (fun binding occurs => same binding (.transLeft occurs)))
        (ihSecond (fun binding occurs => same binding (.transRight occurs)))

/-- The executable, fuel-bounded footprint extractor supplies all binding
occurrences needed by the realization-agreement proof. -/
theorem derivationRealizationAgreement_of_extractedFootprint
    (first second : BindingCode) (fuel : Nat) (template : DerivationTemplate)
    (bindings : List AbstractBinding)
    (extracted : bindingsInTemplateFuel fuel template = some bindings)
    (same : ∀ binding, binding ∈ bindings →
      first.realize binding = second.realize binding) :
    DerivationRealizationAgreement first second template := by
  apply derivationRealizationAgreement_of_footprint
  intro binding occurs
  exact same binding
    (bindingsInTemplateFuel_sound fuel template bindings extracted binding occurs)

/-- T1 checker transport from the extracted template footprint. Agreement of
realized rule environments remains a separate premise: the template
footprint alone does not certify rule-selection compatibility. -/
theorem checkTemplate_transport_of_extractedFootprint
    (rules : List (Nat × AbstractTree)) (first second : BindingCode)
    (fuel : Nat) (template : DerivationTemplate)
    (bindings : List AbstractBinding)
    (rulesAgree : instantiateRuleEnvironment first rules =
      instantiateRuleEnvironment second rules)
    (extracted : bindingsInTemplateFuel fuel template = some bindings)
    (same : ∀ binding, binding ∈ bindings →
      first.realize binding = second.realize binding)
    (accepted : checkTemplate rules first template = true) :
    checkTemplate rules second template = true ∧
      NLisp.CExpansion.Expands (instantiateRuleEnvironment second rules)
        (templateSource second template) (templateTarget second template) := by
  exact checkTemplate_transport rules first second template rulesAgree
    (derivationRealizationAgreement_of_extractedFootprint
      first second fuel template bindings extracted same) accepted

end NLisp.ProofSharing


namespace NLisp.ProofSharing

/- The rule environment has its own footprint. It is kept separate from the
   derivation payload footprint so rule-selection compatibility remains an
   explicit, inspectable obligation. -/
def bindingsInRuleEnvironmentFuel : Nat → List (Nat × AbstractTree) →
    Option (List AbstractBinding)
  | 0, _ => none
  | fuel + 1, [] => some []
  | fuel + 1, (_, tree) :: tail => do
      let headBindings ← bindingsInAbstractTreeFuel fuel tree
      let tailBindings ← bindingsInRuleEnvironmentFuel fuel tail
      pure (headBindings ++ tailBindings)

inductive BindingOccursRuleEnvironment : List (Nat × AbstractTree) → AbstractBinding → Prop where
  | head {origin : Nat} {tree : AbstractTree} {tail : List (Nat × AbstractTree)}
      {binding : AbstractBinding} :
      BindingOccursTree tree binding →
      BindingOccursRuleEnvironment ((origin, tree) :: tail) binding
  | tail {head : Nat × AbstractTree} {tail : List (Nat × AbstractTree)}
      {binding : AbstractBinding} :
      BindingOccursRuleEnvironment tail binding →
      BindingOccursRuleEnvironment (head :: tail) binding

/-- A successful rule-footprint extraction contains every abstract binding
occurring in every rule tree in the environment. -/
theorem bindingsInRuleEnvironmentFuel_sound (fuel : Nat)
    (rules : List (Nat × AbstractTree)) (bindings : List AbstractBinding)
    (accepted : bindingsInRuleEnvironmentFuel fuel rules = some bindings)
    (binding : AbstractBinding)
    (occurs : BindingOccursRuleEnvironment rules binding) :
    binding ∈ bindings := by
  induction rules generalizing fuel bindings with
  | nil =>
      cases fuel with
      | zero => simp [bindingsInRuleEnvironmentFuel] at accepted
      | succ fuel =>
          simp [bindingsInRuleEnvironmentFuel] at accepted
          subst bindings
          cases occurs
  | cons head tail ih =>
      rcases head with ⟨origin, tree⟩
      cases fuel with
      | zero => simp [bindingsInRuleEnvironmentFuel] at accepted
      | succ fuel =>
          cases headResult : bindingsInAbstractTreeFuel fuel tree with
          | none => simp [bindingsInRuleEnvironmentFuel, headResult] at accepted
          | some headBindings =>
              cases tailResult : bindingsInRuleEnvironmentFuel fuel tail with
              | none => simp [bindingsInRuleEnvironmentFuel, headResult, tailResult] at accepted
              | some tailBindings =>
                  have resultEq : some (headBindings ++ tailBindings) = some bindings := by
                    simpa [bindingsInRuleEnvironmentFuel, headResult, tailResult] using accepted
                  have bindingsEq := Option.some.inj resultEq
                  subst bindings
                  cases occurs with
                  | head treeOccurs =>
                      have member := bindingsInAbstractTreeFuel_sound fuel tree headBindings
                        headResult binding treeOccurs
                      exact (mem_append_iff _ _ _).2 (Or.inl member)
                  | tail tailOccurs =>
                      have member := ih fuel tailBindings tailResult tailOccurs
                      exact (mem_append_iff _ _ _).2 (Or.inr member)

/-- Successful rule-environment extraction contains only identities that
occur in one of its rule trees. -/
theorem bindingsInRuleEnvironmentFuel_complete (fuel : Nat)
    (rules : List (Nat × AbstractTree)) (bindings : List AbstractBinding)
    (accepted : bindingsInRuleEnvironmentFuel fuel rules = some bindings)
    (binding : AbstractBinding) (member : binding ∈ bindings) :
    BindingOccursRuleEnvironment rules binding := by
  induction rules generalizing fuel bindings with
  | nil =>
      cases fuel with
      | zero => simp [bindingsInRuleEnvironmentFuel] at accepted
      | succ fuel =>
          simp [bindingsInRuleEnvironmentFuel] at accepted
          subst bindings
          simp at member
  | cons head tail ih =>
      rcases head with ⟨origin, tree⟩
      cases fuel with
      | zero => simp [bindingsInRuleEnvironmentFuel] at accepted
      | succ fuel =>
          cases headResult : bindingsInAbstractTreeFuel fuel tree with
          | none => simp [bindingsInRuleEnvironmentFuel, headResult] at accepted
          | some headBindings =>
              cases tailResult : bindingsInRuleEnvironmentFuel fuel tail with
              | none => simp [bindingsInRuleEnvironmentFuel, headResult, tailResult] at accepted
              | some tailBindings =>
                  have bindingsEq : headBindings ++ tailBindings = bindings := by
                    simpa [bindingsInRuleEnvironmentFuel, headResult, tailResult] using accepted
                  have split := (mem_append_iff headBindings tailBindings binding).1
                    (bindingsEq ▸ member)
                  cases split with
                  | inl headMember =>
                      exact BindingOccursRuleEnvironment.head
                        (bindingsInAbstractTreeFuel_complete fuel tree headBindings
                          headResult binding headMember)
                  | inr tailMember =>
                      exact BindingOccursRuleEnvironment.tail
                        (ih fuel tailBindings tailResult tailMember)

/-- A successful rule-environment extraction is exact: list membership and
syntactic occurrence are equivalent. -/
theorem bindingsInRuleEnvironmentFuel_mem_iff_occurs (fuel : Nat)
    (rules : List (Nat × AbstractTree)) (bindings : List AbstractBinding)
    (accepted : bindingsInRuleEnvironmentFuel fuel rules = some bindings)
    (binding : AbstractBinding) :
    binding ∈ bindings ↔ BindingOccursRuleEnvironment rules binding := by
  constructor
  · exact bindingsInRuleEnvironmentFuel_complete fuel rules bindings accepted binding
  · exact bindingsInRuleEnvironmentFuel_sound fuel rules bindings accepted binding

/-- If two binding codes agree on every identity occurring in the rule trees,
their instantiated concrete rule environments are equal. -/
theorem instantiateRuleEnvironment_eq_of_occurrenceAgreement
    (first second : BindingCode) (rules : List (Nat × AbstractTree))
    (same : ∀ binding, BindingOccursRuleEnvironment rules binding →
      first.realize binding = second.realize binding) :
    instantiateRuleEnvironment first rules = instantiateRuleEnvironment second rules := by
  induction rules with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨origin, tree⟩
      simp only [instantiateRuleEnvironment, List.map_cons]
      congr 1
      · exact Prod.ext rfl (instantiateTree_eq_of_occurrenceAgreement first second tree
          (fun binding occurs => same binding (.head occurs)))
      · exact ih (fun binding occurs => same binding (.tail occurs))

/-- The executable rule-footprint extractor provides the occurrence agreement
needed to identify the realized rule environments. -/
theorem instantiateRuleEnvironment_eq_of_extractedFootprint
    (first second : BindingCode) (fuel : Nat)
    (rules : List (Nat × AbstractTree)) (bindings : List AbstractBinding)
    (extracted : bindingsInRuleEnvironmentFuel fuel rules = some bindings)
    (same : ∀ binding, binding ∈ bindings →
      first.realize binding = second.realize binding) :
    instantiateRuleEnvironment first rules = instantiateRuleEnvironment second rules := by
  apply instantiateRuleEnvironment_eq_of_occurrenceAgreement
  intro binding occurs
  exact same binding
    (bindingsInRuleEnvironmentFuel_sound fuel rules bindings extracted binding occurs)

/-- Exact equality of realized tree payloads forces equal realizations at
every abstract binding occurrence in that tree. -/
theorem BindingOccursTree.realization_eq_of_instantiateTree_eq
    (first second : BindingCode) (tree : AbstractTree) (binding : AbstractBinding)
    (occurs : BindingOccursTree tree binding)
    (equal : instantiateTree first tree = instantiateTree second tree) :
    first.realize binding = second.realize binding := by
  exact BindingOccursTree.rec
    (motive_1 := fun tree binding _ =>
      instantiateTree first tree = instantiateTree second tree →
        first.realize binding = second.realize binding)
    (motive_2 := fun trees binding _ =>
      instantiateAbstractTreeList first trees = instantiateAbstractTreeList second trees →
        first.realize binding = second.realize binding)
    (fun value equal => by
      simpa [instantiateTree, instantiateAtom] using equal)
    (fun {children} {binding} childOccurs childSound equal => by
      have childrenEqual : instantiateAbstractTreeList first children =
          instantiateAbstractTreeList second children := by
        have treeEqual : NLisp.CMacroCopy.Tree.list
            (instantiateAbstractTreeList first children) =
            NLisp.CMacroCopy.Tree.list
              (instantiateAbstractTreeList second children) := by
          simpa [instantiateTree] using equal
        exact NLisp.CMacroCopy.Tree.list.inj treeEqual
      exact childSound childrenEqual)
    (fun {head} {tail} {binding} headOccurs headSound equal => by
      rw [instantiateAbstractTreeList_eq_map, instantiateAbstractTreeList_eq_map] at equal
      obtain ⟨headEqual, _⟩ := List.cons.inj equal
      exact headSound headEqual)
    (fun {head} {tail} {binding} tailOccurs tailSound equal => by
      rw [instantiateAbstractTreeList_eq_map, instantiateAbstractTreeList_eq_map] at equal
      obtain ⟨_, tailEqual⟩ := List.cons.inj equal
      have abstractTailEqual : instantiateAbstractTreeList first tail =
          instantiateAbstractTreeList second tail := by
        rw [instantiateAbstractTreeList_eq_map, instantiateAbstractTreeList_eq_map]
        exact tailEqual
      exact tailSound abstractTailEqual)
    occurs equal

/-- List form of the exact-payload necessity result. -/
theorem BindingOccursTrees.realization_eq_of_instantiateAbstractTreeList_eq
    (first second : BindingCode) (trees : List AbstractTree) (binding : AbstractBinding)
    (occurs : BindingOccursTrees trees binding)
    (equal : instantiateAbstractTreeList first trees =
      instantiateAbstractTreeList second trees) :
    first.realize binding = second.realize binding := by
  have treeEqual : NLisp.CMacroCopy.Tree.list
      (instantiateAbstractTreeList first trees) =
      NLisp.CMacroCopy.Tree.list (instantiateAbstractTreeList second trees) := by
    simpa [instantiateTree] using equal
  exact BindingOccursTree.realization_eq_of_instantiateTree_eq
    first second (.list trees) binding (.list occurs) (by
      simpa [instantiateTree] using treeEqual)

/-- Exact derivation-realization agreement forces realization agreement on
every binding in the template footprint. This is the necessity direction
complementing `derivationRealizationAgreement_of_footprint`. -/
theorem BindingOccursTemplate.realization_eq_of_derivationAgreement
    (first second : BindingCode) (template : DerivationTemplate)
    (binding : AbstractBinding) (occurs : BindingOccursTemplate template binding)
    (agreement : DerivationRealizationAgreement first second template) :
    first.realize binding = second.realize binding := by
  induction agreement with
  | refl tree treeAgree =>
      cases occurs with
      | refl treeOccurs =>
          exact BindingOccursTree.realization_eq_of_instantiateTree_eq
            first second tree binding treeOccurs treeAgree
  | congList pre suffix child preAgree suffixAgree childAgree ih =>
      cases occurs with
      | congPre listOccurs =>
          exact BindingOccursTrees.realization_eq_of_instantiateAbstractTreeList_eq
            first second pre binding listOccurs preAgree
      | congSuffix listOccurs =>
          exact BindingOccursTrees.realization_eq_of_instantiateAbstractTreeList_eq
            first second suffix binding listOccurs suffixAgree
      | congChild childOccurs => exact ih childOccurs
  | macroStep origin fuel fresh final rule input output ruleAgree inputAgree
      outputAgree =>
      cases occurs with
      | macroRule treeOccurs =>
          exact BindingOccursTree.realization_eq_of_instantiateTree_eq
            first second rule binding treeOccurs ruleAgree
      | macroInput treeOccurs =>
          exact BindingOccursTree.realization_eq_of_instantiateTree_eq
            first second input binding treeOccurs inputAgree
      | macroOutput treeOccurs =>
          exact BindingOccursTree.realization_eq_of_instantiateTree_eq
            first second output binding treeOccurs outputAgree
  | trans left right leftAgree rightAgree ihLeft ihRight =>
      cases occurs with
      | transLeft childOccurs => exact ihLeft childOccurs
      | transRight childOccurs => exact ihRight childOccurs

/-- Exact realization agreement is characterized precisely by agreement on
the abstract identities that occur in the derivation template. -/
theorem derivationRealizationAgreement_iff_footprintAgreement
    (first second : BindingCode) (template : DerivationTemplate) :
    DerivationRealizationAgreement first second template ↔
      ∀ binding, BindingOccursTemplate template binding →
        first.realize binding = second.realize binding := by
  constructor
  · intro agreement binding occurs
    exact BindingOccursTemplate.realization_eq_of_derivationAgreement
      first second template binding occurs agreement
  · exact derivationRealizationAgreement_of_footprint first second template

/-- The iff can be stated directly over the executable extractor's result
once its fuel-bounded run succeeds. -/
theorem derivationRealizationAgreement_iff_extractedFootprintAgreement
    (first second : BindingCode) (fuel : Nat) (template : DerivationTemplate)
    (bindings : List AbstractBinding)
    (extracted : bindingsInTemplateFuel fuel template = some bindings) :
    DerivationRealizationAgreement first second template ↔
      ∀ binding, binding ∈ bindings →
        first.realize binding = second.realize binding := by
  rw [derivationRealizationAgreement_iff_footprintAgreement]
  constructor
  · intro same binding member
    exact same binding
      ((bindingsInTemplateFuel_mem_iff_occurs fuel template bindings extracted binding).1
        member)
  · intro same binding occurs
    exact same binding
      ((bindingsInTemplateFuel_mem_iff_occurs fuel template bindings extracted binding).2
        occurs)

/-- Equality of realized rule environments forces realization agreement on
every binding occurring in the encoded rules. -/
theorem BindingOccursRuleEnvironment.realization_eq_of_instantiateRuleEnvironment_eq
    (first second : BindingCode) (rules : List (Nat × AbstractTree))
    (binding : AbstractBinding)
    (occurs : BindingOccursRuleEnvironment rules binding)
    (equal : instantiateRuleEnvironment first rules =
      instantiateRuleEnvironment second rules) :
    first.realize binding = second.realize binding := by
  induction rules generalizing binding with
  | nil => cases occurs
  | cons head tail ih =>
      rcases head with ⟨origin, tree⟩
      cases occurs with
      | head treeOccurs =>
          simp only [instantiateRuleEnvironment, List.map_cons] at equal
          have pairEqual := (List.cons.inj equal).1
          exact BindingOccursTree.realization_eq_of_instantiateTree_eq
            first second tree binding treeOccurs (congrArg Prod.snd pairEqual)
      | tail tailOccurs =>
          simp only [instantiateRuleEnvironment, List.map_cons] at equal
          exact ih binding tailOccurs (List.cons.inj equal).2

/-- For a successful rule-footprint extraction, exact rule-environment
equality is equivalent to agreement on every identity in the extracted list. -/
theorem instantiateRuleEnvironment_eq_iff_extractedFootprintAgreement
    (first second : BindingCode) (fuel : Nat)
    (rules : List (Nat × AbstractTree)) (bindings : List AbstractBinding)
    (extracted : bindingsInRuleEnvironmentFuel fuel rules = some bindings) :
    instantiateRuleEnvironment first rules = instantiateRuleEnvironment second rules ↔
      ∀ binding, binding ∈ bindings →
        first.realize binding = second.realize binding := by
  constructor
  · intro equal binding member
    exact BindingOccursRuleEnvironment.realization_eq_of_instantiateRuleEnvironment_eq
      first second rules binding
      ((bindingsInRuleEnvironmentFuel_mem_iff_occurs fuel rules bindings extracted binding).1
        member) equal
  · exact instantiateRuleEnvironment_eq_of_extractedFootprint first second fuel rules
      bindings extracted

/-- Sufficient exact-realization transport from independently extracted rule
and template footprints. Equal realizations on both finite footprints imply
both premises of the checked-template transport theorem. -/
theorem checkTemplate_transport_of_extractedRuleAndTemplateFootprints
    (rules : List (Nat × AbstractTree)) (first second : BindingCode)
    (ruleFuel templateFuel : Nat) (template : DerivationTemplate)
    (ruleBindings templateBindings : List AbstractBinding)
    (rulesExtracted :
      bindingsInRuleEnvironmentFuel ruleFuel rules = some ruleBindings)
    (templateExtracted :
      bindingsInTemplateFuel templateFuel template = some templateBindings)
    (sameRules : ∀ binding, binding ∈ ruleBindings →
      first.realize binding = second.realize binding)
    (sameTemplate : ∀ binding, binding ∈ templateBindings →
      first.realize binding = second.realize binding)
    (accepted : checkTemplate rules first template = true) :
    checkTemplate rules second template = true ∧
      NLisp.CExpansion.Expands (instantiateRuleEnvironment second rules)
        (templateSource second template) (templateTarget second template) := by
  exact checkTemplate_transport_of_extractedFootprint rules first second
    templateFuel template templateBindings
    (instantiateRuleEnvironment_eq_of_extractedFootprint first second ruleFuel
      rules ruleBindings rulesExtracted sameRules)
    templateExtracted sameTemplate accepted

private theorem mem_append_left_of_mem {α : Type} (left right : List α)
    (value : α) (member : value ∈ left) : value ∈ left ++ right := by
  induction left with
  | nil => cases member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons] at member ⊢
      rcases member with same | inTail
      · exact Or.inl same
      · exact Or.inr (ih inTail)

private theorem mem_append_right_of_mem {α : Type} (left right : List α)
    (value : α) (member : value ∈ right) : value ∈ left ++ right := by
  induction left with
  | nil => simpa using member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons]
      exact Or.inr ih

/-- Exact necessity and sufficiency for the combined finite role footprint:
the realized rule environment and every template payload are equal precisely
when the two binding codes agree on the union of their extracted roles. -/
theorem realizedRuleAndTemplate_eq_iff_combinedExtractedFootprintAgreement
    (first second : BindingCode) (rules : List (Nat × AbstractTree))
    (ruleFuel templateFuel : Nat) (template : DerivationTemplate)
    (ruleBindings templateBindings : List AbstractBinding)
    (rulesExtracted :
      bindingsInRuleEnvironmentFuel ruleFuel rules = some ruleBindings)
    (templateExtracted :
      bindingsInTemplateFuel templateFuel template = some templateBindings) :
    (instantiateRuleEnvironment first rules = instantiateRuleEnvironment second rules ∧
      DerivationRealizationAgreement first second template) ↔
      ∀ binding, binding ∈ ruleBindings ++ templateBindings →
        first.realize binding = second.realize binding := by
  constructor
  · rintro ⟨rulesEqual, templateAgree⟩ binding member
    rcases (mem_append_iff ruleBindings templateBindings binding).mp member with
      inRules | inTemplate
    · exact (instantiateRuleEnvironment_eq_iff_extractedFootprintAgreement
        first second ruleFuel rules ruleBindings rulesExtracted).mp rulesEqual
        binding inRules
    · exact (derivationRealizationAgreement_iff_extractedFootprintAgreement
        first second templateFuel template templateBindings templateExtracted).mp
        templateAgree binding inTemplate
  · intro same
    constructor
    · apply (instantiateRuleEnvironment_eq_iff_extractedFootprintAgreement
        first second ruleFuel rules ruleBindings rulesExtracted).mpr
      intro binding member
      exact same binding (mem_append_left_of_mem ruleBindings templateBindings binding member)
    · apply (derivationRealizationAgreement_iff_extractedFootprintAgreement
        first second templateFuel template templateBindings templateExtracted).mpr
      intro binding occurs
      exact same binding (mem_append_right_of_mem ruleBindings templateBindings binding occurs)

/-- The rule and derivation payload requirements can be stated as one finite
combined footprint. Agreement on every abstract role in either extraction is
enough to instantiate the checked-template transport result. -/
theorem checkTemplate_transport_of_combinedExtractedFootprint
    (rules : List (Nat × AbstractTree)) (first second : BindingCode)
    (ruleFuel templateFuel : Nat) (template : DerivationTemplate)
    (ruleBindings templateBindings : List AbstractBinding)
    (rulesExtracted :
      bindingsInRuleEnvironmentFuel ruleFuel rules = some ruleBindings)
    (templateExtracted :
      bindingsInTemplateFuel templateFuel template = some templateBindings)
    (same : ∀ binding, binding ∈ ruleBindings ++ templateBindings →
      first.realize binding = second.realize binding)
    (accepted : checkTemplate rules first template = true) :
    checkTemplate rules second template = true ∧
      NLisp.CExpansion.Expands (instantiateRuleEnvironment second rules)
        (templateSource second template) (templateTarget second template) := by
  apply checkTemplate_transport_of_extractedRuleAndTemplateFootprints
    rules first second ruleFuel templateFuel template ruleBindings templateBindings
    rulesExtracted templateExtracted
  · intro binding member
    exact same binding (mem_append_left_of_mem ruleBindings templateBindings binding member)
  · intro binding member
    exact same binding (mem_append_right_of_mem ruleBindings templateBindings binding member)
  · exact accepted

end NLisp.ProofSharing
