import NLisp.CMacroCopy
import NLisp.CExpansion

/-! # Abstract binding identities for reusable expansion derivations

The abstraction preserves spelling and macro origin as separate fields.
Only the numeric token identity is represented by a binding class. A
`BindingCode` is an explicit, checked encoding/decoding witness; the module
does not infer that an arbitrary classification is a valid NLisp interface.
In particular, generated-offset range/freshness and external-slot visibility
are obligations of the later interface checker.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy

/-- Binding identities are abstracted by their semantic role. `rigid` keeps
definition/source identities fixed; `external` names a slot supplied by an
instantiation; `generated` is an offset from an instantiation's fresh base. -/
inductive AbstractBinding where
  | builtin (identity : Nat)
  | rigid (identity : Nat)
  | external (slot : Nat)
  | generated (offset : Nat)
  deriving DecidableEq, Repr

/-- A binding encoding used while abstracting one concrete derivation.
`realize` may be interpreted in the source environment or in an instantiation
environment. The two laws state that concrete identities are recoverable and
that distinct abstract bindings cannot collapse to one concrete identity. -/
structure BindingCode where
  classify : Nat → AbstractBinding
  realize : AbstractBinding → Nat
  realizes_classification : ∀ identity, realize (classify identity) = identity
  realize_injective : ∀ left right, realize left = realize right → left = right

def BindingCode.realize_eq_iff (code : BindingCode) (left right : AbstractBinding) :
    code.realize left = code.realize right ↔ left = right := by
  constructor
  · exact code.realize_injective left right
  · intro equal
    cases equal
    rfl

/-- A concrete atom with its spelling and definition-site origin retained
separately from the abstract binding reference. -/
structure AbstractAtom where
  name : String
  origin : Option Nat
  binding : AbstractBinding
  deriving DecidableEq, Repr

inductive AbstractTree where
  | atom (value : AbstractAtom)
  | list (children : List AbstractTree)
  deriving Repr

def abstractAtom (code : BindingCode) (atom : Atom) : AbstractAtom :=
  ⟨atom.name, atom.origin, code.classify atom.token⟩

def instantiateAtom (code : BindingCode) (atom : AbstractAtom) : Atom :=
  ⟨atom.name, atom.origin, code.realize atom.binding⟩

noncomputable def abstractTree (code : BindingCode) : Tree → AbstractTree :=
  Tree.rec
    (motive_1 := fun _ => AbstractTree)
    (motive_2 := fun _ => List AbstractTree)
    (fun atom => AbstractTree.atom (abstractAtom code atom))
    (fun _ children => AbstractTree.list children)
    []
    (fun _ _ head tail => head :: tail)

noncomputable def abstractTreeListForPath (code : BindingCode) (trees : List Tree) :
    List AbstractTree :=
  Tree.rec_1
    (motive_1 := fun _ => AbstractTree)
    (motive_2 := fun _ => List AbstractTree)
    (fun atom => AbstractTree.atom (abstractAtom code atom))
    (fun _ children => AbstractTree.list children)
    []
    (fun _ _ head tail => head :: tail)
    trees

theorem abstractTreeListForPath_eq_map (code : BindingCode) (trees : List Tree) :
    abstractTreeListForPath code trees = trees.map (abstractTree code) := by
  induction trees with
  | nil => rfl
  | cons head tail ih =>
      change abstractTree code head :: abstractTreeListForPath code tail =
        abstractTree code head :: List.map (abstractTree code) tail
      rw [ih]

theorem abstractTree_list (code : BindingCode) (trees : List Tree) :
    abstractTree code (.list trees) = .list (abstractTreeListForPath code trees) := rfl

def abstractTreeAtPath : AbstractTree → List Nat → Option AbstractTree
  | tree, [] => some tree
  | .atom _, _ :: _ => none
  | .list children, index :: path => do
      let child ← children.get? index
      abstractTreeAtPath child path

/-- Binding abstraction preserves every selected tree path. In particular,
an occurrence located in a concrete copier output keeps the same path in the
abstract tree used by derivation templates. -/
theorem treeAtPath_abstractTree (code : BindingCode) (tree : Tree)
    (path : List Nat) :
    abstractTreeAtPath (abstractTree code tree) path =
      (NLisp.CExpansion.treeAtPath tree path).map (abstractTree code) := by
  induction path generalizing tree with
  | nil => simp [abstractTreeAtPath, NLisp.CExpansion.treeAtPath]
  | cons index path ih =>
      cases tree with
      | atom atom => simp [abstractTreeAtPath, NLisp.CExpansion.treeAtPath]
      | list children =>
          rw [abstractTree_list, abstractTreeListForPath_eq_map]
          cases selected : children.get? index with
          | none => simp [abstractTreeAtPath, NLisp.CExpansion.treeAtPath,
              List.get?_map, selected]
          | some child =>
              simp [abstractTreeAtPath, NLisp.CExpansion.treeAtPath,
                List.get?_map, selected, ih]

/-- If a concrete path selects a subtree, the corresponding path in the
abstract tree selects that subtree's abstraction, including any relative
suffix. This composes copier/source path evidence directly with template
binding abstraction. -/
theorem abstractTreeAtPath_append_eq_of_selected (code : BindingCode)
    (root subtree : Tree) (initialPath suffix : List Nat)
    (selected : NLisp.CExpansion.treeAtPath root initialPath = some subtree) :
    abstractTreeAtPath (abstractTree code root) (initialPath ++ suffix) =
      (NLisp.CExpansion.treeAtPath subtree suffix).map (abstractTree code) := by
  rw [treeAtPath_abstractTree, NLisp.CExpansion.treeAtPath_append_eq_of_selected
    root subtree initialPath suffix selected]

noncomputable def instantiateTree (code : BindingCode) : AbstractTree → Tree :=
  AbstractTree.rec
    (motive_1 := fun _ => Tree)
    (motive_2 := fun _ => List Tree)
    (fun atom => Tree.atom (instantiateAtom code atom))
    (fun _ children => Tree.list children)
    []
    (fun _ _ head tail => head :: tail)

@[simp] theorem instantiateAtom_abstractAtom (code : BindingCode) (atom : Atom) :
    instantiateAtom code (abstractAtom code atom) = atom := by
  cases atom
  simp [instantiateAtom, abstractAtom, code.realizes_classification]

theorem instantiateTree_abstractTree (code : BindingCode) (tree : Tree) :
    instantiateTree code (abstractTree code tree) = tree := by
  exact Tree.rec
    (motive_1 := fun concrete =>
      instantiateTree code (abstractTree code concrete) = concrete)
    (motive_2 := fun children =>
      instantiateTree code (abstractTree code (.list children)) = .list children)
    (fun atom => by simp [abstractTree, instantiateTree, instantiateAtom_abstractAtom])
    (fun _ childProof => childProof)
    rfl
    (fun head tail headProof tailProof => by
      simp only [abstractTree, instantiateTree, Tree.list.injEq, List.cons.injEq]
      exact ⟨headProof, Tree.list.inj tailProof⟩)
    tree

theorem BindingCode.classify_realize (code : BindingCode) (binding : AbstractBinding) :
    code.classify (code.realize binding) = binding := by
  apply code.realize_injective
  rw [code.realizes_classification]

theorem abstractTree_instantiateTree (code : BindingCode) (tree : AbstractTree) :
    abstractTree code (instantiateTree code tree) = tree := by
  exact AbstractTree.rec
    (motive_1 := fun value => abstractTree code (instantiateTree code value) = value)
    (motive_2 := fun children =>
      abstractTree code (instantiateTree code (.list children)) = .list children)
    (fun atom => by
      cases atom with
      | mk name origin binding =>
          simp [abstractTree, instantiateTree, abstractAtom, instantiateAtom,
            BindingCode.classify_realize])
    (fun _ childProof => childProof)
    rfl
    (fun head tail headProof tailProof => by
      simp only [abstractTree, instantiateTree, AbstractTree.list.injEq,
        List.cons.injEq]
      exact ⟨headProof, AbstractTree.list.inj tailProof⟩)
    tree

theorem instantiateTree_injective (code : BindingCode) :
    ∀ {left right : AbstractTree}, instantiateTree code left =
      instantiateTree code right → left = right := by
  intro left right equal
  have recovered := congrArg (abstractTree code) equal
  simpa only [abstractTree_instantiateTree] using recovered

/-- Abstraction preserves the distinction between two concrete token
identities exactly when the resulting abstract references are distinct. This
is identity preservation, not name-based alpha equivalence. -/
theorem abstractAtom_binding_eq_iff_token_eq
    (code : BindingCode) (left right : Atom) :
    (abstractAtom code left).binding = (abstractAtom code right).binding ↔
      left.token = right.token := by
  constructor
  · intro abstractEqual
    have realizedEqual := congrArg code.realize abstractEqual
    simpa [abstractAtom, code.realizes_classification] using realizedEqual
  · intro tokenEqual
    have classifiedEqual : code.classify left.token = code.classify right.token :=
      congrArg code.classify tokenEqual
    simpa [abstractAtom] using classifiedEqual

/-- If a binding code realizes an abstract role to a concrete atom token,
classifying that token recovers the same role. -/
theorem abstractAtom_binding_eq_of_realizes (code : BindingCode) (atom : Atom)
    (binding : AbstractBinding)
    (realizes : code.realize binding = atom.token) :
    (abstractAtom code atom).binding = binding := by
  apply code.realize_injective
  change code.realize (code.classify atom.token) = code.realize binding
  rw [code.realizes_classification]
  exact realizes.symm

@[simp] theorem abstractAtom_name (code : BindingCode) (atom : Atom) :
    (abstractAtom code atom).name = atom.name := rfl

@[simp] theorem abstractAtom_origin (code : BindingCode) (atom : Atom) :
    (abstractAtom code atom).origin = atom.origin := rfl

end NLisp.ProofSharing
