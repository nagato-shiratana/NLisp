import NLisp.ScopedSyntax
import NLisp.CExpansion
import NLisp.MacroTermination
import NLisp.MacroReferenceModel

/-! Typed contract preservation after decoding.

This module proves preservation for the typed contract-step model. It does
not prove that every step performed by the C expander is represented by a
`TypedMacroStep`; that C-to-model simulation remains a separate result.
-/
namespace NLisp.MacroContractPreservation

open NLisp.CMacroCopy NLisp.CExpansion NLisp.MacroReferenceModel NLisp.MacroTermination

abbrev MacroTy := NLisp.TypedExpansion.Ty
abbrev MacroExpr := NLisp.TypedExpansion.Expr
abbrev MacroSub := NLisp.TypedExpansion.Sub
abbrev MacroHasType := NLisp.TypedExpansion.HasType
abbrev MacroContract := NLisp.TypedExpansion.MacroContract

structure ReadTypedExpr (Γ : List MacroTy) where
  type : MacroTy
  expr : MacroExpr Γ type

abbrev TypedHoleEnvironment (Γ : List MacroTy) :=
  List (String × (Σ type, MacroExpr Γ type))

def lookupTyped (name : String) : TypedHoleEnvironment Γ →
    Option (Σ type, MacroExpr Γ type)
  | [] => none
  | (key, value) :: tail => if name = key then some value else lookupTyped name tail

def liftTypedEnvironment (environment : TypedHoleEnvironment Γ) :
    TypedHoleEnvironment (a :: Γ) :=
  environment.map (fun entry =>
    (entry.1, ⟨entry.2.1, entry.2.2.rename (fun v => .succ v)⟩))

mutual
  def readType : Tree → Option MacroTy
    | .atom atom =>
        match atom.name with
        | "Boolean" => some .boolean
        | "Integer" => some .integer
        | "Unit" => some .unit
        | "Float" => some .floating
        | "String" => some .string
        | "Character" => some .character
        | _ => none
    | .list [.atom constructor, element] => do
        let elementType ← readType element
        if constructor.name = "List" then some (.list elementType)
        else if constructor.name = "Option" then some (.option elementType)
        else none
    | .list [.atom constructor, .list arguments, result] =>
        if constructor.name = "Function" then do
          let argumentTypes ← readTypes arguments
          let resultType ← readType result
          return argumentTypes.foldr (fun argument result => .fn argument result) resultType
        else none
    | _ => none

  def readTypes : List Tree → Option (List MacroTy)
    | [] => some []
    | head :: tail => do
        let headType ← readType head
        let tailTypes ← readTypes tail
        return headType :: tailTypes
end

/- Concrete reader for the experiment's integer subset: typed hole atoms and
   ordinary binary `+`, `-`, and `*` forms. Binder-bearing terms are handled separately
   by the ScopedSyntax embedding below, so this reader does not claim to be a
   general NLisp parser. -/
def readTyped (environment : TypedHoleEnvironment Γ) : Tree →
    Option (Σ type, MacroExpr Γ type)
  | .atom atom =>
      if atom.name = "true" then some ⟨.boolean, .bool true⟩
      else if atom.name = "false" then some ⟨.boolean, .bool false⟩
      else if atom.name = "unit" then some ⟨.unit, .unit⟩
      else if atom.name.startsWith "\"" then
        (Lexical.readStringLiteral atom.name).map
          (fun value => ⟨.string, .str value⟩)
      else if atom.name.startsWith "#\\" then
        (Lexical.readCharacterLiteral atom.name).map
          (fun value => ⟨.character, .char value⟩)
      else if Lexical.floatLiteral atom.name.toList then
        (Lexical.readFloatLiteral atom.name).map
          (fun value => ⟨.floating, .floatBits value.toUInt64⟩)
      else if Lexical.integerLiteral atom.name.toList then
        atom.name.toInt?.map (fun value => ⟨.integer, .int value⟩)
      else lookupTyped atom.name environment
  | .list [.atom head, argument] =>
      if head.name = "not" then
        match readTyped environment argument with
        | some ⟨.boolean, term⟩ => some ⟨.boolean, .app (.builtin .not) term⟩
        | _ => none
      else if head.name = "to-float" then
        match readTyped environment argument with
        | some ⟨.integer, term⟩ =>
            some ⟨.floating, .app (.builtin .toFloat) term⟩
        | _ => none
      else none
  | .list [.atom head, left, right] =>
      match head.name with
      | "+" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.integer, leftTerm⟩, some ⟨.integer, rightTerm⟩ =>
            some ⟨.integer, .app (.app (.builtin .add) leftTerm) rightTerm⟩
        | _, _ => none
      | "-" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.integer, leftTerm⟩, some ⟨.integer, rightTerm⟩ =>
            some ⟨.integer, .app (.app (.builtin .sub) leftTerm) rightTerm⟩
        | _, _ => none
      | "*" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.integer, leftTerm⟩, some ⟨.integer, rightTerm⟩ =>
            some ⟨.integer, .app (.app (.builtin .mul) leftTerm) rightTerm⟩
        | _, _ => none
      | "<" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.integer, leftTerm⟩, some ⟨.integer, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .lt) leftTerm) rightTerm⟩
        | _, _ => none
      | "<=" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.integer, leftTerm⟩, some ⟨.integer, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .le) leftTerm) rightTerm⟩
        | _, _ => none
      | ">" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.integer, leftTerm⟩, some ⟨.integer, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .gt) leftTerm) rightTerm⟩
        | _, _ => none
      | ">=" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.integer, leftTerm⟩, some ⟨.integer, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .ge) leftTerm) rightTerm⟩
        | _, _ => none
      | "integer=" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.integer, leftTerm⟩, some ⟨.integer, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .intEq) leftTerm) rightTerm⟩
        | _, _ => none
      | "boolean=" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.boolean, leftTerm⟩, some ⟨.boolean, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .boolEq) leftTerm) rightTerm⟩
        | _, _ => none
      | "string=" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.string, leftTerm⟩, some ⟨.string, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .stringEq) leftTerm) rightTerm⟩
        | _, _ => none
      | "character=" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.character, leftTerm⟩, some ⟨.character, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .charEq) leftTerm) rightTerm⟩
        | _, _ => none
      | "float=" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.floating, leftTerm⟩, some ⟨.floating, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .floatEq) leftTerm) rightTerm⟩
        | _, _ => none
      | "float<" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.floating, leftTerm⟩, some ⟨.floating, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .flt) leftTerm) rightTerm⟩
        | _, _ => none
      | "float<=" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.floating, leftTerm⟩, some ⟨.floating, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .fle) leftTerm) rightTerm⟩
        | _, _ => none
      | "float>" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.floating, leftTerm⟩, some ⟨.floating, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .fgt) leftTerm) rightTerm⟩
        | _, _ => none
      | "float>=" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.floating, leftTerm⟩, some ⟨.floating, rightTerm⟩ =>
            some ⟨.boolean, .app (.app (.builtin .fge) leftTerm) rightTerm⟩
        | _, _ => none
      | "float+" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.floating, leftTerm⟩, some ⟨.floating, rightTerm⟩ =>
            some ⟨.floating, .app (.app (.builtin .fadd) leftTerm) rightTerm⟩
        | _, _ => none
      | "float-" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.floating, leftTerm⟩, some ⟨.floating, rightTerm⟩ =>
            some ⟨.floating, .app (.app (.builtin .fsub) leftTerm) rightTerm⟩
        | _, _ => none
      | "float*" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.floating, leftTerm⟩, some ⟨.floating, rightTerm⟩ =>
            some ⟨.floating, .app (.app (.builtin .fmul) leftTerm) rightTerm⟩
        | _, _ => none
      | "float/" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.floating, leftTerm⟩, some ⟨.floating, rightTerm⟩ =>
            some ⟨.floating, .app (.app (.builtin .fdiv) leftTerm) rightTerm⟩
        | _, _ => none
      | "string-append" =>
        match readTyped environment left, readTyped environment right with
        | some ⟨.string, leftTerm⟩, some ⟨.string, rightTerm⟩ =>
            some ⟨.string, .app (.app (.builtin .append) leftTerm) rightTerm⟩
        | _, _ => none
      | _ => none
  | .list [.atom head, .list [.list [.atom name, parameterType]], resultType, body] =>
      if head.name != "lambda" then none else
      match readType parameterType, readType resultType with
      | some parameterTy, some resultTy =>
          match readTyped
              ((name.name, ⟨parameterTy, .var .zero⟩) :: liftTypedEnvironment environment) body with
          | some ⟨bodyTy, bodyExpr⟩ =>
              if equal : bodyTy = resultTy then
                by
                  subst bodyTy
                  exact some ⟨.fn parameterTy resultTy, .lam bodyExpr⟩
              else none
          | none => none
      | _, _ => none
  | _ => none

/-- Read a one-binding ordinary `let` without changing the equations of the
    core `readTyped` function. The initializer is interpreted in the incoming
    environment, while the body is interpreted under a fresh typed variable
    and lifted outer bindings. -/
def readTypedSingleLet (environment : TypedHoleEnvironment Γ) : Tree →
    Option (Σ type, MacroExpr Γ type)
  | .list [.atom head, .list [binding], body] =>
      if head.name != "let" then none else
      match binding with
      | .list [.list [.atom name, bindingType], initializer] =>
          match readType bindingType, readTyped environment initializer with
          | some bindingTy, some ⟨initializerTy, initializerExpr⟩ =>
              if equal : initializerTy = bindingTy then
                by
                  subst initializerTy
                  match readTyped
                      ((name.name, ⟨bindingTy, .var .zero⟩) ::
                        liftTypedEnvironment environment) body with
                  | some ⟨bodyTy, bodyExpr⟩ =>
                      exact some ⟨bodyTy, .app (.lam bodyExpr) initializerExpr⟩
                  | none => exact none
              else none
          | _, _ => none
      | _ => none
  | _ => none

/-- Interpret a sequence of ordinary `let` bindings by extending the typed
    environment one binding at a time. Each initializer sees earlier bindings;
    the final body sees the entire sequence. The result is expressed using
    nested lambda applications, matching the typed core's substitution model. -/
def readTypedLetBindings (environment : TypedHoleEnvironment Γ) :
    List Tree → Tree → Option (Σ type, MacroExpr Γ type)
  | [], body => readTyped environment body
  | binding :: tail, body =>
      match binding with
      | .list [.list [.atom name, bindingType], initializer] =>
          match readType bindingType, readTyped environment initializer with
          | some bindingTy, some ⟨initializerTy, initializerExpr⟩ =>
              if equal : initializerTy = bindingTy then
                by
                  subst initializerTy
                  match readTypedLetBindings
                      ((name.name, ⟨bindingTy, .var .zero⟩) ::
                        liftTypedEnvironment environment) tail body with
                  | some ⟨bodyTy, bodyExpr⟩ =>
                      exact some ⟨bodyTy, .app (.lam bodyExpr) initializerExpr⟩
                  | none => exact none
              else none
          | _, _ => none
      | _ => none
termination_by bindings _ => bindings.length
decreasing_by simp_wf

/-- Expose the one-step equation of the let-binding reader. This is the
    induction interface for recursively generating typed evidence: successful
    initialization is checked in the current context, and the recursive tail
    is checked after adding that binding. -/
theorem readTypedLetBindings_cons
    (environment : TypedHoleEnvironment Γ)
    (name : Atom) (bindingType initializer : Tree)
    (bindingTy resultTy : MacroTy)
    (initializerExpr : MacroExpr Γ bindingTy)
    (tail : List Tree) (body : Tree)
    (bodyExpr : MacroExpr (bindingTy :: Γ) resultTy)
    (typeRead : readType bindingType = some bindingTy)
    (initializerRead : readTyped environment initializer =
      some ⟨bindingTy, initializerExpr⟩)
    (bodyRead : readTypedLetBindings
      ((name.name, ⟨bindingTy, .var .zero⟩) :: liftTypedEnvironment environment)
      tail body = some ⟨resultTy, bodyExpr⟩) :
    readTypedLetBindings environment
      (.list [.list [.atom name, bindingType], initializer] :: tail) body =
        some ⟨resultTy, .app (.lam bodyExpr) initializerExpr⟩ := by
  simp [readTypedLetBindings, typeRead, initializerRead, bodyRead]

/-- Reader for an ordinary `let` form with any finite binding list. -/
def readTypedLet (environment : TypedHoleEnvironment Γ) : Tree →
    Option (Σ type, MacroExpr Γ type)
  | .list [.atom head, .list bindings, body] =>
      if head.name = "let" then readTypedLetBindings environment bindings body
      else none
  | _ => none

def typedLetCorresponds (environment : TypedHoleEnvironment Γ)
    (tree : Tree) (term : NLisp.TypedExpansion.Term) : Prop :=
  ∃ type expr, readTypedLet environment tree = some ⟨type, expr⟩ ∧
    expr.erase = term

theorem readTypedLet_corresponds (environment : TypedHoleEnvironment Γ)
    (tree : Tree) (type : MacroTy) (expr : MacroExpr Γ type)
    (read : readTypedLet environment tree = some ⟨type, expr⟩) :
    typedLetCorresponds environment tree expr.erase :=
  ⟨type, expr, read, rfl⟩

/-- Assemble a typed option match after the scrutinee and both case bodies
have been read in their respective environments. -/
def assembleTypedOptionMatch
    {Γ : List MacroTy} {elementType : MacroTy}
    (scrutineeExpr : MacroExpr Γ (.option elementType))
    (emptyRead : Option (Σ type, MacroExpr Γ type))
    (fullRead : Option (Σ type, MacroExpr (elementType :: Γ) type)) :
    Option (Σ type, MacroExpr Γ type) :=
  match emptyRead, fullRead with
  | some ⟨emptyType, emptyExpr⟩, some ⟨fullType, fullExpr⟩ =>
      if equal : fullType = emptyType then
        by
          subst fullType
          exact some ⟨emptyType, .matchOption scrutineeExpr emptyExpr fullExpr⟩
      else none
  | _, _ => none

/- Unified output reader for trace composition. Ordinary expressions use the
   core reader; ordinary let forms use the binder-aware reader. A single
   correspondence relation lets successive C steps mix both forms. -/
mutual
  def readTypedOutput (environment : TypedHoleEnvironment Γ) : Tree →
      Option (Σ type, MacroExpr Γ type)
    | .list [.atom head, condition, yesBranch, noBranch] =>
        if head.name = "lambda" then
          match condition with
          | .list [] => none
          | .list (firstParameter :: remainingParameters) =>
              readTypedOutputLambda environment
                (firstParameter :: remainingParameters) yesBranch noBranch
          | _ => none
        else if head.name = "if" then
          match readTypedOutput environment condition,
              readTypedOutput environment yesBranch,
              readTypedOutput environment noBranch with
          | some ⟨.boolean, conditionExpr⟩,
              some ⟨branchType, yesExpr⟩, some ⟨noType, noExpr⟩ =>
              if equal : noType = branchType then
                by
                  subst noType
                  exact some ⟨branchType,
                    .ite conditionExpr yesExpr noExpr⟩
              else none
          | _, _, _ => none
        else if head.name = "match" then
          match yesBranch, noBranch with
          | .list [.list [.atom nilConstructor], emptyBranch],
              .list [.list [.atom consConstructor, .atom headName,
                .atom tailName], fullBranch] =>
              if nilConstructor.name = "Nil" && consConstructor.name = "Cons" then
                match readTypedOutput environment condition with
                | some ⟨.list elementType, scrutineeExpr⟩ =>
                    let fullEnvironment : TypedHoleEnvironment
                        (elementType :: .list elementType :: Γ) :=
                      (headName.name, ⟨elementType, .var .zero⟩) ::
                      (tailName.name, ⟨.list elementType, .var (.succ .zero)⟩) ::
                      liftTypedEnvironment (liftTypedEnvironment environment)
                    match readTypedOutput environment emptyBranch,
                        readTypedOutput fullEnvironment fullBranch with
                    | some ⟨emptyType, emptyExpr⟩,
                        some ⟨fullType, fullExpr⟩ =>
                        if equal : fullType = emptyType then
                          by
                            subst fullType
                            exact some ⟨emptyType,
                              .matchList scrutineeExpr emptyExpr fullExpr⟩
                        else none
                    | _, _ => none
                | _ => none
              else none
          | .list [.list [.atom noneConstructor], emptyBranch],
              .list [.list [.atom someConstructor, .atom valueName], fullBranch] =>
              if noneConstructor.name = "None" && someConstructor.name = "Some" then
                match readTypedOutput environment condition with
                | some ⟨.option elementType, scrutineeExpr⟩ =>
                    let fullEnvironment : TypedHoleEnvironment (elementType :: Γ) :=
                      (valueName.name, ⟨elementType, .var .zero⟩) ::
                        liftTypedEnvironment environment
                    assembleTypedOptionMatch scrutineeExpr
                      (readTypedOutput environment emptyBranch)
                      (readTypedOutput fullEnvironment fullBranch)
                | _ => none
              else none
          | _, _ => none
        else if head.name = "Cons" then
          match readType condition, readTypedOutput environment yesBranch,
              readTypedOutput environment noBranch with
          | some elementType, some ⟨headType, headExpr⟩,
              some ⟨.list tailType, tailExpr⟩ =>
              if headEqual : headType = elementType then
                if tailEqual : tailType = elementType then
                  by
                    subst headType
                    subst tailType
                    exact some ⟨.list elementType,
                      .cons headExpr tailExpr⟩
                else none
              else none
          | _, _, _ => none
        else readTyped environment (.list [.atom head, condition, yesBranch, noBranch])
    | .list [.atom head, left, right] =>
        let tree : Tree := .list [.atom head, left, right]
        match readTyped environment tree with
        | some result => some result
        | none =>
            if head.name = "let" then
              match left with
              | .list bindings => readTypedOutputBindings environment bindings right
              | _ => none
            else if head.name = "+" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.integer, .app (.app (.builtin .add) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "-" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.integer, .app (.app (.builtin .sub) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "*" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.integer, .app (.app (.builtin .mul) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "<" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .lt) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "<=" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .le) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = ">" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .gt) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = ">=" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .ge) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "integer=" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .intEq) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "quotient" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.option .integer,
                    .app (.app (.builtin .quotient) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "remainder" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.integer, leftExpr⟩, some ⟨.integer, rightExpr⟩ =>
                  some ⟨.option .integer,
                    .app (.app (.builtin .remainder) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "boolean=" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.boolean, leftExpr⟩, some ⟨.boolean, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .boolEq) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "float+" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.floating, leftExpr⟩, some ⟨.floating, rightExpr⟩ =>
                  some ⟨.floating, .app (.app (.builtin .fadd) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "float-" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.floating, leftExpr⟩, some ⟨.floating, rightExpr⟩ =>
                  some ⟨.floating, .app (.app (.builtin .fsub) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "float*" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.floating, leftExpr⟩, some ⟨.floating, rightExpr⟩ =>
                  some ⟨.floating, .app (.app (.builtin .fmul) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "float/" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.floating, leftExpr⟩, some ⟨.floating, rightExpr⟩ =>
                  some ⟨.floating, .app (.app (.builtin .fdiv) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "float<" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.floating, leftExpr⟩, some ⟨.floating, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .flt) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "float<=" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.floating, leftExpr⟩, some ⟨.floating, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .fle) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "float>" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.floating, leftExpr⟩, some ⟨.floating, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .fgt) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "float>=" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.floating, leftExpr⟩, some ⟨.floating, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .fge) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "float=" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.floating, leftExpr⟩, some ⟨.floating, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .floatEq) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "string=" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.string, leftExpr⟩, some ⟨.string, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .stringEq) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "string-append" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.string, leftExpr⟩, some ⟨.string, rightExpr⟩ =>
                  some ⟨.string, .app (.app (.builtin .append) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "character=" then
              match readTypedOutput environment left, readTypedOutput environment right with
              | some ⟨.character, leftExpr⟩, some ⟨.character, rightExpr⟩ =>
                  some ⟨.boolean, .app (.app (.builtin .charEq) leftExpr) rightExpr⟩
              | _, _ => none
            else if head.name = "Some" then
              match readType left, readTypedOutput environment right with
              | some elementType, some ⟨valueType, valueExpr⟩ =>
                  if equal : valueType = elementType then
                    by
                      subst valueType
                      exact some ⟨.option elementType, .some valueExpr⟩
                  else none
              | _, _ => none
            else none
    | .list [.atom head, argument] =>
        let tree : Tree := .list [.atom head, argument]
        match readTyped environment tree with
        | some result => some result
        | none =>
            if head.name = "not" then
              match readTypedOutput environment argument with
              | some ⟨.boolean, argumentExpr⟩ =>
                  some ⟨.boolean, .app (.builtin .not) argumentExpr⟩
              | _ => none
            else if head.name = "to-float" then
              match readTypedOutput environment argument with
              | some ⟨.integer, argumentExpr⟩ =>
                  some ⟨.floating, .app (.builtin .toFloat) argumentExpr⟩
              | _ => none
            else if head.name = "float-truncate" then
              match readTypedOutput environment argument with
              | some ⟨.floating, argumentExpr⟩ =>
                  some ⟨.option .integer, .app (.builtin .truncate) argumentExpr⟩
              | _ => none
            else if head.name = "Nil" then
              match readType argument with
              | some elementType => some ⟨.list elementType, .nil⟩
              | none => none
            else if head.name = "None" then
              match readType argument with
              | some elementType => some ⟨.option elementType, .none⟩
              | none => none
            else
              match lookupTyped head.name environment,
                  readTypedOutput environment argument with
              | some ⟨.fn argumentType resultType, functionExpr⟩,
                  some ⟨actualArgumentType, argumentExpr⟩ =>
                  if equal : actualArgumentType = argumentType then
                    by
                      subst actualArgumentType
                      exact some ⟨resultType, .app functionExpr argumentExpr⟩
                  else none
              | _, _ => none
    | tree => readTyped environment tree
  termination_by tree => sizeOf tree
  decreasing_by all_goals simp_wf <;> omega

  def readTypedOutputBindings (environment : TypedHoleEnvironment Γ) :
      List Tree → Tree → Option (Σ type, MacroExpr Γ type)
    | [], body => readTypedOutput environment body
    | binding :: tail, body =>
        match binding with
        | .list [.list [.atom name, bindingType], initializer] =>
            match readType bindingType,
                readTypedOutput environment initializer with
            | some bindingTy, some ⟨initializerTy, initializerExpr⟩ =>
                if equal : initializerTy = bindingTy then
                  by
                    subst initializerTy
                    match readTypedOutputBindings
                        ((name.name, ⟨bindingTy, .var .zero⟩) ::
                          liftTypedEnvironment environment) tail body with
                    | some ⟨bodyTy, bodyExpr⟩ =>
                        exact some ⟨bodyTy, .app (.lam bodyExpr) initializerExpr⟩
                    | none => exact none
                else none
            | _, _ => none
        | _ => none
  termination_by bindings body => sizeOf (Tree.list bindings) + sizeOf body
  decreasing_by all_goals simp_wf <;> omega

  /- Parse typed lambda parameters from left to right. The environment
     extension mirrors C's rename stack: the last parameter is de Bruijn index
     zero in the body, and each successful row wraps one typed lambda. -/
  def readTypedOutputLambda (environment : TypedHoleEnvironment Γ) :
      List Tree → Tree → Tree → Option (Σ type, MacroExpr Γ type)
    | [], resultType, body =>
        match readType resultType, readTypedOutput environment body with
        | some declaredType, some ⟨bodyType, bodyExpr⟩ =>
            if equal : bodyType = declaredType then
              by
                subst bodyType
                exact some ⟨declaredType, bodyExpr⟩
            else none
        | _, _ => none
    | binding :: tail, resultType, body =>
        match binding with
        | .list [.atom name, parameterType] =>
            match readType parameterType with
            | some parameterTy =>
                match readTypedOutputLambda
                    ((name.name, ⟨parameterTy, .var .zero⟩) ::
                      liftTypedEnvironment environment) tail resultType body with
                | some ⟨bodyType, bodyExpr⟩ =>
                    some ⟨.fn parameterTy bodyType, .lam bodyExpr⟩
                | none => none
            | none => none
        | _ => none
  termination_by parameters resultType body =>
    sizeOf (Tree.list parameters) + sizeOf resultType + sizeOf body
  decreasing_by all_goals simp_wf <;> omega
end

def typedOutputCorresponds (environment : TypedHoleEnvironment Γ)
    (tree : Tree) (term : NLisp.TypedExpansion.Term) : Prop :=
  ∃ type expr, readTypedOutput environment tree = some ⟨type, expr⟩ ∧
    expr.erase = term

theorem readTypedOutput_let_corresponds (environment : TypedHoleEnvironment Γ)
    (tree : Tree) (type : MacroTy) (expr : MacroExpr Γ type)
    (letRead : readTypedOutput environment tree = some ⟨type, expr⟩) :
    typedOutputCorresponds environment tree expr.erase := by
  exact ⟨type, expr, letRead, rfl⟩

def typedSingleLetCorresponds (environment : TypedHoleEnvironment Γ)
    (tree : Tree) (term : NLisp.TypedExpansion.Term) : Prop :=
  ∃ type expr, readTypedSingleLet environment tree = some ⟨type, expr⟩ ∧
    expr.erase = term

theorem readTypedSingleLet_corresponds (environment : TypedHoleEnvironment Γ)
    (tree : Tree) (type : MacroTy) (expr : MacroExpr Γ type)
    (read : readTypedSingleLet environment tree = some ⟨type, expr⟩) :
    typedSingleLetCorresponds environment tree expr.erase :=
  ⟨type, expr, read, rfl⟩

def typedCorresponds (environment : TypedHoleEnvironment Γ)
    (tree : Tree) (term : NLisp.TypedExpansion.Term) : Prop :=
  ∃ type expr, readTyped environment tree = some ⟨type, expr⟩ ∧ expr.erase = term

theorem readTyped_corresponds (environment : TypedHoleEnvironment Γ)
    (tree : Tree) (type : MacroTy) (expr : MacroExpr Γ type)
    (read : readTyped environment tree = some ⟨type, expr⟩) :
    typedCorresponds environment tree expr.erase :=
  ⟨type, expr, read, rfl⟩

structure TypedMacroStep (Γ : List MacroTy) (arguments : List MacroTy) (result : MacroTy) where
  contract : MacroContract arguments result
  substitution : MacroSub arguments Γ

def TypedMacroStep.output (step : TypedMacroStep Γ arguments result) : MacroExpr Γ result :=
  step.contract.body.subst step.substitution

theorem TypedMacroStep.output_hasType (step : TypedMacroStep Γ arguments result) :
    MacroHasType Γ step.output.erase result :=
  by simpa [TypedMacroStep.output] using
    step.contract.instantiate_hasType step.substitution

abbrev FiniteExpansion (Γ : List MacroTy) (result : MacroTy) :=
  List (Σ arguments, TypedMacroStep Γ arguments result)

theorem finiteExpansion_outputs_haveType
    (trace : FiniteExpansion Γ result) :
    ∀ arguments step, ⟨arguments, step⟩ ∈ trace →
      MacroHasType Γ step.output.erase result := by
  intro arguments step _member
  exact step.output_hasType

structure HygienicExpansionStep (source target : NLisp.ScopedSyntax.Scope)
    (result : MacroTy) where
  embedding : NLisp.ScopedSyntax.Embedding source target
  input : NLisp.ScopedSyntax.Syntax source result

def HygienicExpansionStep.output
    (step : HygienicExpansionStep source target result) :
    NLisp.ScopedSyntax.Syntax target result :=
  NLisp.ScopedSyntax.Syntax.transport step.embedding step.input

theorem HygienicExpansionStep.output_type
    (step : HygienicExpansionStep source target result) :
    MacroHasType (NLisp.ScopedSyntax.types target)
      step.output.term.erase result :=
  step.output.term.hasType

theorem HygienicExpansionStep.binding_reference_preserved
    (step : HygienicExpansionStep source target result)
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types source) t) :
    NLisp.ScopedSyntax.bindingId target (step.embedding.rename v) =
      NLisp.ScopedSyntax.bindingId source v :=
  step.embedding.preserves v

def freshening (embedding : NLisp.ScopedSyntax.Embedding source target)
    (fresh : NLisp.ScopedSyntax.Binding)
    (valid : NLisp.ScopedSyntax.Valid (fresh :: target)) :
    NLisp.ScopedSyntax.Embedding source (fresh :: target) :=
  embedding.weaken fresh valid

theorem freshening_preserves_binding_reference
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (fresh : NLisp.ScopedSyntax.Binding)
    (valid : NLisp.ScopedSyntax.Valid (fresh :: target))
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types source) t) :
    NLisp.ScopedSyntax.bindingId (fresh :: target) ((freshening embedding fresh valid).rename v) =
      NLisp.ScopedSyntax.bindingId source v :=
  (freshening embedding fresh valid).preserves v

/-- Adding a fresh binder shifts the de Bruijn position of every old reference,
but the embedding still resolves it to the same binding identity. -/
theorem weaken_preserves_existing_reference
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (fresh : NLisp.ScopedSyntax.Binding)
    (valid : NLisp.ScopedSyntax.Valid (fresh :: target))
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types source) t) :
    NLisp.ScopedSyntax.bindingId (fresh :: target)
      ((NLisp.ScopedSyntax.Embedding.weaken embedding fresh valid).rename v) =
        NLisp.ScopedSyntax.bindingId source v :=
  (NLisp.ScopedSyntax.Embedding.weaken embedding fresh valid).preserves v

/-- Count occurrences of a captured identifier in a rule template. This is a
structural measure only: identifiers are still resolved hygienically by the
copy operation. -/
noncomputable def templateNameUses (name : String) (tree : Tree) : Nat :=
  Tree.rec
    (motive_1 := fun _ => Nat)
    (motive_2 := fun _ => Nat)
    (fun atom => if atom.name = name then 1 else 0)
    (fun _ childCount => childCount)
    0
    (fun _ _ headCount tailCount => headCount + tailCount)
    tree


/-- Evidence that one typed hole is duplicated by the C template and that its
captured syntax denotes the typed replacement selected for that hole. -/
structure TypedHoleDuplicationCondition
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (holes : Holes) (template : Tree)
    (step : TypedMacroStep Γ arguments result) where
  name : String
  captured : Tree
  typedHole : Σ ty : MacroTy, NLisp.TypedExpansion.Var arguments ty
  capturedByMatch : lookup name holes = some captured
  duplicatedInTemplate : 2 ≤ templateNameUses name template
  capturedCorresponds : corresponds captured
    ((step.substitution typedHole.2).erase)

def TypedHoleDuplicationCondition.ofEvidence
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (holes : Holes) (template : Tree)
    (step : TypedMacroStep Γ arguments result)
    (name : String) (captured : Tree)
    (typedHole : Σ ty : MacroTy, NLisp.TypedExpansion.Var arguments ty)
    (capturedByMatch : lookup name holes = some captured)
    (duplicatedInTemplate : 2 ≤ templateNameUses name template)
    (capturedCorresponds : corresponds captured
      ((step.substitution typedHole.2).erase)) :
    TypedHoleDuplicationCondition corresponds holes template step :=
  { name
    captured
    typedHole
    capturedByMatch
    duplicatedInTemplate
    capturedCorresponds }

/-- The binding part of the boundary records a base scope and a genuinely
fresh binder. `Valid (fresh :: target)` excludes identity collisions. -/
structure FreshBinderBoundary (source target : NLisp.ScopedSyntax.Scope) where
  embedding : NLisp.ScopedSyntax.Embedding source target
  fresh : NLisp.ScopedSyntax.Binding
  freshScopeValid : NLisp.ScopedSyntax.Valid (fresh :: target)

def freshBindingOfToken (token : Nat) (type : MacroTy) : NLisp.ScopedSyntax.Binding :=
  ⟨token, type⟩

theorem valid_freshBindingOfToken
    (target : NLisp.ScopedSyntax.Scope)
    (targetValid : NLisp.ScopedSyntax.Valid target)
    (token : Nat) (type : MacroTy)
    (fresh : ∀ binding ∈ target, token ≠ binding.identity) :
    NLisp.ScopedSyntax.Valid (freshBindingOfToken token type :: target) := by
  unfold NLisp.ScopedSyntax.Valid
  change (List.all target (fun binding => token != binding.identity) &&
    NLisp.ScopedSyntax.uniqueIds target) = true
  rw [Bool.and_eq_true]
  refine ⟨?_, targetValid⟩
  apply List.all_eq_true.mpr
  intro binding member
  simpa using fresh binding member

def FreshBinderBoundary.fromToken
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (token : Nat) (type : MacroTy)
    (fresh : ∀ binding ∈ target, token ≠ binding.identity) :
    FreshBinderBoundary source target :=
  { embedding := embedding
    fresh := freshBindingOfToken token type
    freshScopeValid := valid_freshBindingOfToken target embedding.target_valid
      token type fresh }

theorem FreshBinderBoundary.identity_is_fresh
    (boundary : FreshBinderBoundary source target)
    (old : NLisp.ScopedSyntax.Binding) (member : old ∈ target) :
    boundary.fresh.identity ≠ old.identity := by
  have valid : NLisp.ScopedSyntax.uniqueIds (boundary.fresh :: target) = true :=
    boundary.freshScopeValid
  simp only [NLisp.ScopedSyntax.uniqueIds, Bool.and_eq_true] at valid
  have different : (boundary.fresh.identity != old.identity) = true :=
    List.all_eq_true.mp valid.1 old member
  intro same
  rw [same] at different
  simp at different

def FreshBinderBoundary.afterFreshBinder
    (boundary : FreshBinderBoundary source target) :
    NLisp.ScopedSyntax.Embedding source (boundary.fresh :: target) :=
  boundary.embedding.weaken boundary.fresh boundary.freshScopeValid

theorem FreshBinderBoundary.old_binding_ids_unchanged
    (boundary : FreshBinderBoundary source target)
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types source) t) :
    NLisp.ScopedSyntax.bindingId (boundary.fresh :: target)
      (boundary.afterFreshBinder.rename v) = NLisp.ScopedSyntax.bindingId source v :=
  boundary.afterFreshBinder.preserves v

/- A typed scope boundary states whether macro copying introduced a binder.
   Nonbinding templates require only an embedding into the existing target
   scope; binder templates carry the stronger freshness certificate. -/
inductive CTypedScopeBoundary (source target : NLisp.ScopedSyntax.Scope) where
  | noFreshBinder (embedding : NLisp.ScopedSyntax.Embedding source target)
  | freshBinder (boundary : FreshBinderBoundary source target)

def CTypedScopeBoundary.outputScope
    (boundary : CTypedScopeBoundary source target) : NLisp.ScopedSyntax.Scope :=
  match boundary with
  | .noFreshBinder _ => target
  | .freshBinder fresh => fresh.fresh :: target

def CTypedScopeBoundary.embedding
    (boundary : CTypedScopeBoundary source target) :
    NLisp.ScopedSyntax.Embedding source boundary.outputScope :=
  match boundary with
  | .noFreshBinder embedding => embedding
  | .freshBinder fresh => fresh.afterFreshBinder

theorem CTypedScopeBoundary.preserves_binding_ids
    (boundary : CTypedScopeBoundary source target)
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types source) t) :
    NLisp.ScopedSyntax.bindingId boundary.outputScope
      (boundary.embedding.rename v) = NLisp.ScopedSyntax.bindingId source v :=
  boundary.embedding.preserves v

/- A C step whose typed interpretation has been established for the explicit
   typed-hole/duplication/fresh-binder subset. The correspondence premise is
   intentionally explicit; this is not a theorem about arbitrary C syntax. -/
structure CTypedStep (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy) where
  origin : Nat
  fuel : Nat
  fresh : Nat
  final : Nat
  rule : Tree
  input : Tree
  output : Tree
  template : Tree
  holes : Holes
  member : (origin, rule) ∈ ruleSet
  matched : matchRule rule input = some (holes, template)
  copied : copyWithMacros (macroNames ruleSet) fuel origin holes [] fresh template =
    some (output, final)
  typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result
  output_corresponds : corresponds output typed.output.erase
  duplicatedHole : Option (TypedHoleDuplicationCondition corresponds holes template typed)
  freshBinder : CTypedScopeBoundary source target

/- Construct the typed boundary from the successful C root certificate.  The
   remaining arguments are precisely the semantic obligations: the typed
   contract, output interpretation, duplication witness, and scope witness.
   The C-side fields are no longer repeated or reconstructed here. -/
def CTypedStep.ofRootWithScopeBoundaryOptional
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (output_corresponds : corresponds output typed.output.erase)
    (duplicatedHole : Option (TypedHoleDuplicationCondition corresponds
      root.holes root.template typed))
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result :=
  { origin := root.origin
    fuel := fuel
    fresh := fresh
    final := final
    rule := root.rule
    input := input
    output := output
    template := root.template
    holes := root.holes
    member := root.member
    matched := root.matched
    copied := root.copied
    typed
    output_corresponds
    duplicatedHole
    freshBinder := scopeBoundary }

def CTypedStep.ofRootWithScopeBoundary
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (output_corresponds : corresponds output typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result :=
  CTypedStep.ofRootWithScopeBoundaryOptional ruleSet corresponds source target
    arguments result fuel fresh input output final root typed output_corresponds
    (some duplicatedHole) scopeBoundary

/-- Construct root correspondence directly from a typed read of the actual C
    output tree. Binder-aware readers such as `let` can establish the read
    equation using their local rename environment, then reuse this constructor
    without rebuilding the existential correspondence witness. -/
def CTypedStep.ofRootWithTypedReader
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTyped environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target arguments result := by
  apply CTypedStep.ofRootWithScopeBoundary ruleSet (typedCorresponds environment)
    source target arguments result fuel fresh input output final root typed
  · rw [typedOutput]
    exact readTyped_corresponds environment output result outputExpr outputRead
  · exact duplicatedHole
  · exact scopeBoundary

/-- Construct a C typed step when its output is an ordinary one-binding
    `let` accepted by `readTypedSingleLet`. The caller supplies the generated
    reader equation and the contract-expression equality; copy/duplication and
    scope-boundary evidence remain explicit. -/
def CTypedStep.ofRootWithSingleLetReader
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedSingleLet environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedSingleLetCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedSingleLetCorresponds environment)
      source target arguments result := by
  apply CTypedStep.ofRootWithScopeBoundary ruleSet
    (typedSingleLetCorresponds environment) source target arguments result
    fuel fresh input output final root typed
  · rw [typedOutput]
    exact readTypedSingleLet_corresponds environment output result outputExpr outputRead
  · exact duplicatedHole
  · exact scopeBoundary

/-- Root-step constructor for arbitrary finite ordinary `let` binding lists
    accepted by `readTypedLet`. -/
def CTypedStep.ofRootWithLetReader
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedLet environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedLetCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedLetCorresponds environment)
      source target arguments result := by
  apply CTypedStep.ofRootWithScopeBoundary ruleSet
    (typedLetCorresponds environment) source target arguments result
    fuel fresh input output final root typed
  · rw [typedOutput]
    exact readTypedLet_corresponds environment output result outputExpr outputRead
  · exact duplicatedHole
  · exact scopeBoundary

/-- Root-step constructor using the unified ordinary/let output relation. This
    keeps the correspondence predicate fixed across a finite trace even when
    its successive outputs alternate between both reader forms. -/
def CTypedStep.ofRootWithOutputReader
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedOutputCorresponds environment)
      source target arguments result := by
  apply CTypedStep.ofRootWithScopeBoundary ruleSet
    (typedOutputCorresponds environment) source target arguments result
    fuel fresh input output final root typed
  · rw [typedOutput]
    exact ⟨result, outputExpr, outputRead, rfl⟩
  · exact duplicatedHole
  · exact scopeBoundary

def CTypedStep.ofRootWithOutputReaderOptional
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : Option (TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed))
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedOutputCorresponds environment)
      source target arguments result := by
  apply CTypedStep.ofRootWithScopeBoundaryOptional ruleSet
    (typedOutputCorresponds environment) source target arguments result
    fuel fresh input output final root typed
  · rw [typedOutput]
    exact ⟨result, outputExpr, outputRead, rfl⟩
  · exact duplicatedHole
  · exact scopeBoundary

def CTypedStep.ofRoot
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (output_corresponds : corresponds output typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result :=
  CTypedStep.ofRootWithScopeBoundary ruleSet corresponds source target arguments result
    fuel fresh input output final root typed output_corresponds duplicatedHole
    (.freshBinder freshBinder)

def CTypedStep.ofRootWithoutFreshBinder
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (output_corresponds : corresponds output typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (embedding : NLisp.ScopedSyntax.Embedding source target) :
    CTypedStep ruleSet corresponds source target arguments result :=
  CTypedStep.ofRootWithScopeBoundary ruleSet corresponds source target arguments result
    fuel fresh input output final root typed output_corresponds duplicatedHole
    (.noFreshBinder embedding)

noncomputable def CTypedStep.ofProgressed
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (accepted : NLisp.MacroReferenceModel.tryRoot ruleSet fuel fresh input =
      .progressed output final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (output_corresponds : corresponds output typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      ((NLisp.MacroReferenceModel.RootExpansionEvidence.ofProgressed
        ruleSet fuel fresh input output final accepted).holes)
      ((NLisp.MacroReferenceModel.RootExpansionEvidence.ofProgressed
        ruleSet fuel fresh input output final accepted).template) typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result :=
  CTypedStep.ofRoot ruleSet corresponds source target arguments result fuel fresh input
    output final
    (NLisp.MacroReferenceModel.RootExpansionEvidence.ofProgressed
      ruleSet fuel fresh input output final accepted)
    typed output_corresponds duplicatedHole freshBinder

def CTypedStep.expands
    (step : CTypedStep ruleSet corresponds source target arguments result) :
    Expands ruleSet step.input step.output :=
  .macroStep step.origin step.fuel step.fresh step.final step.rule step.input
    step.template step.output step.holes step.member step.matched step.copied

/-- A finite sequence of successful C steps in the supported typed subset.
Each edge carries its own rule-membership, match, copy, hole-duplication, and
fresh-binder evidence through `CTypedStep`. -/
inductive CTypedTrace (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy) : Tree → Tree → Prop where
  | done (tree : Tree) : CTypedTrace ruleSet corresponds source target arguments result tree tree
  | more {output : Tree}
      (step : CTypedStep ruleSet corresponds source target arguments result)
      (tail : CTypedTrace ruleSet corresponds source target arguments result step.output output) :
      CTypedTrace ruleSet corresponds source target arguments result step.input output

def CTypedTrace.moreCertified
    (step : CTypedStep ruleSet corresponds source target arguments result)
    (tail : CTypedTrace ruleSet corresponds source target arguments result
      step.output output) :
    CTypedTrace ruleSet corresponds source target arguments result step.input output :=
  .more step tail

theorem c_typed_trace_simulates_expands
    (trace : CTypedTrace rules corresponds source target arguments result input output) :
    Expands rules input output := by
  induction trace with
  | done tree => exact .refl tree
  | more step tail ih =>
      exact .trans step.expands ih

theorem c_step_simulates_typed_step
    (step : CTypedStep rules corresponds source target arguments result) :
    Expands rules step.input step.output ∧
      MacroHasType (NLisp.ScopedSyntax.types target) step.typed.output.erase result ∧
      corresponds step.output step.typed.output.erase :=
  ⟨step.expands, step.typed.output_hasType, step.output_corresponds⟩

theorem c_step_duplicated_hole_corresponds
    (step : CTypedStep rules corresponds source target arguments result) :
    step.duplicatedHole.isSome = true →
      ∃ name, ∃ captured, ∃ typedHole : Σ ty : MacroTy,
      NLisp.TypedExpansion.Var arguments ty,
      lookup name step.holes = some captured ∧
      2 ≤ templateNameUses name step.template ∧
      corresponds captured ((step.typed.substitution typedHole.2).erase) := by
  intro hasDuplicate
  cases condition : step.duplicatedHole with
  | none => simp [condition] at hasDuplicate
  | some evidence =>
      exact ⟨evidence.name, evidence.captured, evidence.typedHole,
        evidence.capturedByMatch, evidence.duplicatedInTemplate,
        evidence.capturedCorresponds⟩

theorem c_step_preserves_fresh_binding_reference
    (step : CTypedStep rules corresponds source target arguments result)
    (v : NLisp.ScopedSyntax.Var (NLisp.ScopedSyntax.types source) t) :
    NLisp.ScopedSyntax.bindingId step.freshBinder.outputScope
      (step.freshBinder.embedding.rename v) =
        NLisp.ScopedSyntax.bindingId source v :=
  step.freshBinder.preserves_binding_ids v

/-! ### Concrete copy boundary for the supported subset

The general `CTypedStep` record deliberately exposes the boundary used by the
trace theorem.  The following lemma discharges that boundary for the actual C
copy operation at a hole occurrence: it uses `hole_keeps_argument`, rather
than assuming that the copied tree is the captured tree.  The typed reader
then supplies the corresponding typed term and its type.
-/

theorem copyWithMacros_hole_corresponds
    (macros : List String) (origin fresh : Nat)
    (environment : TypedHoleEnvironment Γ) (name : String) (captured : Tree)
    (a : Atom) (same : a.name = name)
    (typed : ∃ ty expr, readTyped environment captured = some ⟨ty, expr⟩) :
    ∃ ty expr final,
      copyWithMacros macros 1 origin [(name, captured)] [] fresh (.atom a) =
        some (captured, final) ∧
      readTyped environment captured = some ⟨ty, expr⟩ ∧
      typedCorresponds environment captured expr.erase := by
  rcases typed with ⟨ty, expr, read⟩
  refine ⟨ty, expr, fresh, ?_, read, ?_⟩
  · simpa [copyWithMacros] using
      (CMacroCopy.hole_keeps_argument (origin := origin) (fresh := fresh)
        name captured a same)
  · exact ⟨ty, expr, read, rfl⟩

theorem copyWithMacros_hole_occurrence_corresponds
    (macros : List String) (origin fresh : Nat)
    (environment : TypedHoleEnvironment Γ) (name : String) (captured : Tree)
    (token : Nat) (typed : ∃ ty expr, readTyped environment captured = some ⟨ty, expr⟩) :
    ∃ ty expr final,
      copyWithMacros macros 1 origin [(name, captured)] [] fresh
        (.atom ⟨name, none, token⟩) = some (captured, final) ∧
      readTyped environment captured = some ⟨ty, expr⟩ ∧
      typedCorresponds environment captured expr.erase := by
  rcases typed with ⟨ty, expr, read⟩
  refine ⟨ty, expr, fresh, ?_, read, ?_⟩
  · simpa [copyWithMacros] using
      (CMacroCopy.hole_keeps_argument (origin := origin) (fresh := fresh)
        name captured ⟨name, none, token⟩ rfl)
  · exact ⟨ty, expr, read, rfl⟩

theorem copyWithMacros_hole_occurrence_corresponds_fuel
    (macros : List String) (fuel origin fresh : Nat)
    (environment : TypedHoleEnvironment Γ) (name : String) (captured : Tree)
    (token : Nat) (typed : ∃ ty expr, readTyped environment captured = some ⟨ty, expr⟩) :
    ∃ ty expr final,
      copyWithMacros macros (fuel + 1) origin [(name, captured)] [] fresh
        (.atom ⟨name, none, token⟩) = some (captured, final) ∧
      readTyped environment captured = some ⟨ty, expr⟩ ∧
      typedCorresponds environment captured expr.erase := by
  rcases typed with ⟨ty, expr, read⟩
  refine ⟨ty, expr, fresh, ?_, read, ?_⟩
  · simpa [copyWithMacros] using
      (CMacroCopy.hole_keeps_argument (origin := origin) (fresh := fresh)
        name captured ⟨name, none, token⟩ rfl)
  · exact ⟨ty, expr, read, rfl⟩

theorem copyWithMacros_literal_corresponds
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (fresh : Nat) (atom : Atom)
    (notHole : (lookup atom.name holes).isNone = true)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.atom atom) = some (copied, final)) :
    copied = .atom { atom with origin := some origin } ∧ final = fresh := by
  simp only [copyWithMacros, operations] at accepted
  split at accepted
  · simp [lookup] at *
  · simp only [lookup] at *
    split at accepted
    · simp_all
    · simp_all

theorem copyWithMacros_literal_fuel
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (fresh : Nat) (atom : Atom)
    (notHole : (lookup atom.name holes).isNone = true) :
    copyWithMacros macros (fuel + 1) origin holes [] fresh (.atom atom) =
      some (.atom { atom with origin := some origin }, fresh) := by
  have noHole : lookup atom.name holes = none := by
    cases found : lookup atom.name holes <;> simp_all
  simp [copyWithMacros, operations, lookup, noHole]

/-- A literal atom copies the same way under an arbitrary rename environment
    when that environment does not bind the atom's source name. -/
theorem copyWithMacros_literal_fuel_renames
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (atom : Atom)
    (notHole : (lookup atom.name holes).isNone = true)
    (notRenamed : lookup atom.name renames = none) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh (.atom atom) =
      some (.atom { atom with origin := some origin }, fresh) := by
  have noHole : lookup atom.name holes = none := by
    cases found : lookup atom.name holes <;> simp_all
  simp [copyWithMacros, operations, lookup, noHole, notRenamed]

theorem matchRule_single_typed_parameter
    (pattern parameter called : Atom) (left right template captured : Tree)
    (same : pattern.name = called.name) :
    matchRule
        (.list [.list [.atom pattern, .atom parameter], left, right, template])
        (.list [.atom called, captured]) =
      some ([(parameter.name, captured)], template) := by
  simp [matchRule, holeEntries, same]

/-- Successful lambda dispatch itself certifies that parameter names parsed
without duplicates. Expose these facts so lambda evidence generation does not
need to ask the caller to restate them. -/
theorem copyWithMacros_lambda_parameters_valid
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh final : Nat) (lambdaHead : Atom)
    (parameters : List Tree) (result body output : Tree)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom lambdaHead, .list parameters, result, body]) =
        some (output, final)) :
    ∃ names, parameterNames parameters = some names ∧
      Lexical.distinctNames names = true := by
  have macroFalse : macros.contains "lambda" = false := by
    simpa [lambdaForm] using lambdaNotMacro
  have holeNone : lookup "lambda" holes = none := by
    cases lookupLambda : lookup "lambda" holes with
    | none => rfl
    | some captured => simp [lambdaForm, lookupLambda] at lambdaNotHole
  cases namesEq : parameterNames parameters with
  | none =>
      simp [copyWithMacros, operations, named, lambdaForm, macroFalse, holeNone,
        namesEq] at accepted
  | some names =>
      cases distinct : Lexical.distinctNames names with
      | false =>
          simp [copyWithMacros, operations, named, lambdaForm, macroFalse, holeNone,
            namesEq, distinct] at accepted
      | true => exact ⟨names, rfl, distinct⟩

theorem copyWithMacros_lambda_hole_parameters_valid
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh final : Nat) (lambdaHead : Atom)
    (parameters : List Tree) (result body output : Tree)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaHeadIsHole : (lookup lambdaHead.name holes).isSome = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom lambdaHead, .list parameters, result, body]) = some (output, final)) :
    ∃ names, parameterNames parameters = some names ∧
      Lexical.distinctNames names = true := by
  cases lookupLambda : lookup lambdaHead.name holes with
  | none => simp [lookupLambda] at lambdaHeadIsHole
  | some captured =>
      have holeSome : lookup "lambda" holes = some captured := by
        simpa [lambdaForm] using lookupLambda
      cases namesEq : parameterNames parameters with
      | none =>
          simp [copyWithMacros, operations, named, lambdaForm, holeSome, namesEq] at accepted
      | some names =>
          cases distinct : Lexical.distinctNames names with
          | false =>
              simp [copyWithMacros, operations, named, lambdaForm, holeSome,
                namesEq, distinct] at accepted
          | true => exact ⟨names, rfl, distinct⟩

/-- Successful ordinary let dispatch proves the binding parser and distinct
name guard used by the C-side let decomposition. -/
theorem copyWithMacros_let_bindings_valid
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh final : Nat) (letHead : Atom)
    (bindings : List Tree) (body output : Tree)
    (letForm : letHead.name = "let")
    (letNotMacro : macros.contains letHead.name = false)
    (letNotHole : (lookup letHead.name holes).isNone = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom letHead, .list bindings, body]) = some (output, final)) :
    ∃ names, bindingNames bindings = some names ∧
      Lexical.distinctNames names = true := by
  have macroFalse : macros.contains "let" = false := by
    simpa [letForm] using letNotMacro
  have holeNone : lookup "let" holes = none := by
    cases lookupLet : lookup "let" holes with
    | none => rfl
    | some captured => simp [letForm, lookupLet] at letNotHole
  cases namesEq : bindingNames bindings with
  | none =>
      simp [copyWithMacros, operations, named, letForm, macroFalse, holeNone,
        namesEq] at accepted
  | some names =>
      cases distinct : Lexical.distinctNames names with
      | false =>
          simp [copyWithMacros, operations, named, letForm, macroFalse, holeNone,
            namesEq, distinct] at accepted
      | true => exact ⟨names, rfl, distinct⟩

theorem copyWithMacros_let_derived_decomposition
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh final : Nat) (letHead : Atom)
    (bindings : List Tree) (body output : Tree)
    (letForm : letHead.name = "let")
    (letNotMacro : macros.contains letHead.name = false)
    (letNotHole : (lookup letHead.name holes).isNone = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom letHead, .list bindings, body]) = some (output, final)) :
    ∃ names, bindingNames bindings = some names ∧
      Lexical.distinctNames names = true ∧
      ∃ bindingCopies localNames middle bodyCopy,
        copyBindingsWithMacros macros fuel origin holes renames renames fresh bindings =
          some (bindingCopies, localNames, middle) ∧
        copyWithMacros macros fuel origin holes localNames middle body =
          some (bodyCopy, final) ∧
        output = .list [.atom letHead, .list bindingCopies, bodyCopy] := by
  have namesValid := copyWithMacros_let_bindings_valid macros fuel origin holes
    renames fresh final letHead bindings body output letForm letNotMacro letNotHole accepted
  rcases namesValid with ⟨names, namesMatch, namesDistinct⟩
  have headNotHole : lookup letHead.name holes = none := by
    cases lookupLet : lookup letHead.name holes with
    | none => rfl
    | some captured => simp [lookupLet] at letNotHole
  obtain ⟨bindingCopies, localNames, middle, bodyCopy, bindingCopy, bodyCopyAccepted,
      outputShape⟩ :=
    CMacroCopy.copyWithMacros_let_decomposition macros fuel origin holes renames fresh
      final letHead bindings body output names letForm letNotMacro headNotHole
      namesMatch namesDistinct accepted
  exact ⟨names, namesMatch, namesDistinct, bindingCopies, localNames, middle, bodyCopy,
    bindingCopy, bodyCopyAccepted, outputShape⟩

theorem copyWithMacros_let_hole_bindings_valid
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh final : Nat) (letHead : Atom)
    (bindings : List Tree) (body output : Tree)
    (letForm : letHead.name = "let")
    (letHeadIsHole : (lookup letHead.name holes).isSome = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom letHead, .list bindings, body]) = some (output, final)) :
    ∃ names, bindingNames bindings = some names ∧
      Lexical.distinctNames names = true := by
  cases lookupLet : lookup letHead.name holes with
  | none => simp [lookupLet] at letHeadIsHole
  | some captured =>
      have holeSome : lookup "let" holes = some captured := by
        simpa [letForm] using lookupLet
      cases namesEq : bindingNames bindings with
      | none =>
          simp [copyWithMacros, operations, named, letForm, holeSome, namesEq] at accepted
      | some names =>
          cases distinct : Lexical.distinctNames names with
          | false =>
              simp [copyWithMacros, operations, named, letForm, holeSome,
                namesEq, distinct] at accepted
          | true => exact ⟨names, rfl, distinct⟩

theorem copyWithMacros_let_hole_derived_decomposition
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh final : Nat) (letHead : Atom)
    (bindings : List Tree) (body output : Tree)
    (letForm : letHead.name = "let")
    (letHeadIsHole : (lookup letHead.name holes).isSome = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom letHead, .list bindings, body]) = some (output, final)) :
    ∃ names, bindingNames bindings = some names ∧
      Lexical.distinctNames names = true ∧
      ∃ bindingCopies localNames middle bodyCopy,
        (operations macros fuel).copyBindings origin holes renames renames fresh bindings =
          some (bindingCopies, localNames, middle) ∧
        (operations macros fuel).copy origin holes localNames middle body =
          some (bodyCopy, final) ∧
        output = .list [.atom letHead, .list bindingCopies, bodyCopy] := by
  have namesValid := copyWithMacros_let_hole_bindings_valid macros fuel origin holes
    renames fresh final letHead bindings body output letForm letHeadIsHole accepted
  rcases namesValid with ⟨names, namesMatch, namesDistinct⟩
  cases lookupLet : lookup letHead.name holes with
  | none => simp [lookupLet] at letHeadIsHole
  | some substitutedHead =>
      obtain ⟨bindingCopies, localNames, middle, bodyCopy, bindingCopy,
          bodyCopyAccepted, outputShape⟩ :=
        copyWithMacros_let_hole_head_parts macros fuel origin fresh final holes renames
          letHead bindings body output names substitutedHead letForm lookupLet
          namesMatch namesDistinct accepted
      exact ⟨names, namesMatch, namesDistinct, bindingCopies, localNames, middle,
        bodyCopy, bindingCopy, bodyCopyAccepted, outputShape⟩

/-- A symbolic-fuel let decomposition driven by the successful root
    certificate. It handles both the ordinary `let` dispatch and the case
    where the literal head is also a captured substitution hole. -/
theorem copyWithMacros_let_root_decomposition_succ
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (letHead : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : root.template = .list [.atom letHead, .list bindings, body])
    (letForm : letHead.name = "let")
    (dedicatedDispatch : (macroNames ruleSet).contains letHead.name = false ∨
      (lookup letHead.name root.holes).isSome = true) :
    ∃ names, bindingNames bindings = some names ∧
      Lexical.distinctNames names = true ∧
      ∃ bindingCopies localNames middle bodyCopy,
        copyBindingsWithMacros (macroNames ruleSet) fuel root.origin
          root.holes [] [] fresh bindings = some (bindingCopies, localNames, middle) ∧
        copyWithMacros (macroNames ruleSet) fuel root.origin root.holes
          localNames middle body = some (bodyCopy, final) ∧
        output = .list [.atom letHead, .list bindingCopies, bodyCopy] := by
  have accepted : copyWithMacros (macroNames ruleSet) (fuel + 1) root.origin
      root.holes [] fresh (.list [.atom letHead, .list bindings, body]) =
        some (output, final) := by
    rw [← templateShape]
    exact root.copied
  cases lookupLet : lookup letHead.name root.holes with
  | none =>
      have letNotMacro : (macroNames ruleSet).contains letHead.name = false := by
        rcases dedicatedDispatch with noMacro | isHole
        · exact noMacro
        · simp [lookupLet] at isHole
      obtain ⟨names, namesMatch, namesDistinct, bindingCopies, localNames,
          middle, bodyCopy, bindingCopy, bodyCopyAccepted, outputShape⟩ :=
        copyWithMacros_let_derived_decomposition (macroNames ruleSet) fuel
          root.origin root.holes [] fresh final letHead bindings body output
          letForm letNotMacro (by simp [lookupLet]) accepted
      refine ⟨names, namesMatch, namesDistinct, bindingCopies, localNames,
        middle, bodyCopy, ?_, ?_, outputShape⟩
      · simpa [copyBindingsWithMacros] using bindingCopy
      · exact bodyCopyAccepted
  | some captured =>
      have letHeadIsHole : (lookup letHead.name root.holes).isSome = true := by
        simp [lookupLet]
      obtain ⟨names, namesMatch, namesDistinct, bindingCopies, localNames,
          middle, bodyCopy, bindingCopy, bodyCopyAccepted, outputShape⟩ :=
        copyWithMacros_let_hole_derived_decomposition (macroNames ruleSet) fuel
          root.origin root.holes [] fresh final letHead bindings body output
          letForm letHeadIsHole accepted
      refine ⟨names, namesMatch, namesDistinct, bindingCopies, localNames,
        middle, bodyCopy, ?_, ?_, outputShape⟩
      · simpa [copyBindingsWithMacros] using bindingCopy
      · exact bodyCopyAccepted

structure CTypedLetBindingsCopyEvidence
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (fresh final : Nat) (letHead : Atom) (bindings : List Tree)
    (body output : Tree) where
  childFuel : Nat
  fuelSplit : childFuel + 1 = fuel
  originalNames : List String
  bindingCopies : List Tree
  localNames : Renames
  middle : Nat
  bodyCopy : Tree
  letForm : letHead.name = "let"
  namesParsed : bindingNames bindings = some originalNames
  namesDistinct : Lexical.distinctNames originalNames = true
  sourceRows : NLisp.MacroTermination.BindingRows bindings
  copiedRows : NLisp.MacroTermination.BindingRows bindingCopies
  bindingCopy : copyBindingsWithMacros macros childFuel origin holes [] []
    fresh bindings = some (bindingCopies, localNames, middle)
  bodyCopyAccepted : copyWithMacros macros childFuel origin holes
    localNames middle body = some (bodyCopy, final)
  outputShape : output = .list [.atom letHead, .list bindingCopies, bodyCopy]

/-- Binder-token facts for the generated let binding copy. The safety premise
states that initializer copies preserve the binder counter; under it, the C
copy theorem supplies uniqueness, separation from source binder tokens, and
the exact fresh-counter interval. -/
structure CTypedLetBinderTokenEvidence
    (macros : List String) (fresh final : Nat) (bindingCopies : List Tree) where
  unique : Unique (bindingTokens bindingCopies)
  avoidsSourceClass : ∀ sourceToken, sourceToken % 3 = 1 →
    sourceToken ∉ bindingTokens bindingCopies
  withinFreshInterval : ∀ token, token ∈ bindingTokens bindingCopies →
    ∃ counter, fresh < counter ∧ counter ≤ final ∧ token = 3 * counter + 2

def CTypedLetBindingsCopyEvidence.binderTokenEvidence
    (evidence : CTypedLetBindingsCopyEvidence macros fuel origin holes
      fresh final letHead bindings body output)
    (safe : MacroCounterSafeBindingInputs macros bindings) :
    CTypedLetBinderTokenEvidence macros fresh evidence.middle evidence.bindingCopies := by
  exact {
    unique := copyBindingsWithMacros_macro_safe_tokens_unique macros evidence.childFuel
      origin holes [] [] fresh bindings evidence.bindingCopies evidence.localNames
      evidence.middle safe evidence.bindingCopy
    avoidsSourceClass := fun sourceToken sourceClass =>
      copyBindingsWithMacros_macro_safe_tokens_avoid_source macros evidence.childFuel
        origin holes [] [] fresh bindings evidence.bindingCopies evidence.localNames
        evidence.middle sourceToken safe evidence.bindingCopy sourceClass
    withinFreshInterval := fun token member =>
      copyBindingsWithMacros_macro_safe_tokens_within_interval macros evidence.childFuel
        origin holes [] [] fresh bindings evidence.bindingCopies evidence.localNames
        evidence.middle safe evidence.bindingCopy token member }

/-- Materialize the existential root decomposition as reusable named
    evidence for typed let readers and scope proofs. -/
noncomputable def CTypedLetBindingsCopyEvidence.ofRoot_succ
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (letHead : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : root.template = .list [.atom letHead, .list bindings, body])
    (letForm : letHead.name = "let")
    (dedicatedDispatch : (macroNames ruleSet).contains letHead.name = false ∨
      (lookup letHead.name root.holes).isSome = true) :
    CTypedLetBindingsCopyEvidence (macroNames ruleSet) (fuel + 1) root.origin root.holes
      fresh final letHead bindings body output := by
  let childFuel := fuel
  have fuelSplit : childFuel + 1 = fuel + 1 := rfl
  let decomposition := copyWithMacros_let_root_decomposition_succ ruleSet fuel fresh
    input output final root letHead bindings body templateShape letForm dedicatedDispatch
  let names := Classical.choose decomposition
  have namesFacts := Classical.choose_spec decomposition
  have namesParsed := namesFacts.1
  have namesRest := namesFacts.2
  have namesDistinct := namesRest.1
  let phases := namesRest.2
  let bindingCopies := Classical.choose phases
  have phaseLocal := Classical.choose_spec phases
  let localNames := Classical.choose phaseLocal
  have phaseMiddle := Classical.choose_spec phaseLocal
  let middle := Classical.choose phaseMiddle
  have phaseBody := Classical.choose_spec phaseMiddle
  let bodyCopy := Classical.choose phaseBody
  have phaseFacts := Classical.choose_spec phaseBody
  have bindingCopy := phaseFacts.1
  have bodyAndShape := phaseFacts.2
  have bodyCopyAccepted := bodyAndShape.1
  have outputShape := bodyAndShape.2
  have sourceRows := NLisp.MacroTermination.bindingNames_success_rows
    bindings names namesParsed
  have copiedRows := NLisp.MacroTermination.copyBindingsWithMacros_preserves_BindingRows
    (macroNames ruleSet) childFuel root.origin root.holes [] [] localNames
    fresh middle bindings bindingCopies sourceRows bindingCopy
  exact {
    childFuel
    fuelSplit
    originalNames := names
    bindingCopies
    localNames
    middle
    bodyCopy
    letForm
    namesParsed
    namesDistinct
    sourceRows
    copiedRows
    bindingCopy
    bodyCopyAccepted
    outputShape }

/-- Compatibility entry point for arbitrary positive root fuel. The
    decomposition and stored child fuel are produced through the successor
    theorem, with zero fuel eliminated from the root certificate. -/
noncomputable def CTypedLetBindingsCopyEvidence.ofRoot
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (letHead : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : root.template = .list [.atom letHead, .list bindings, body])
    (letForm : letHead.name = "let")
    (dedicatedDispatch : (macroNames ruleSet).contains letHead.name = false ∨
      (lookup letHead.name root.holes).isSome = true) :
    CTypedLetBindingsCopyEvidence (macroNames ruleSet) fuel root.origin root.holes
      fresh final letHead bindings body output := by
  cases fuel with
  | zero =>
      have positive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
      omega
  | succ fuel =>
      exact CTypedLetBindingsCopyEvidence.ofRoot_succ ruleSet fuel fresh input output
        final root letHead bindings body templateShape letForm dedicatedDispatch

/-- Generate the C-side let-copy certificate and its typed root step from the
same successful root copy. The reader equation and typed contract equality
remain the semantic inputs; binding parsing, distinctness, copied row shape,
fresh-counter threading, and the root output copy are derived together. -/
noncomputable def CTypedStep.withAutoLetTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (letHead : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : root.template = .list [.atom letHead, .list bindings, body])
    (letForm : letHead.name = "let")
    (dedicatedDispatch : (macroNames ruleSet).contains letHead.name = false ∨
      (lookup letHead.name root.holes).isSome = true)
    (safe : MacroCounterSafeBindingInputs (macroNames ruleSet) bindings)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedLet environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedLetCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    Σ copyEvidence : CTypedLetBindingsCopyEvidence (macroNames ruleSet) fuel root.origin
        root.holes fresh final letHead bindings body output,
      CTypedLetBinderTokenEvidence (macroNames ruleSet) fresh copyEvidence.middle
        copyEvidence.bindingCopies ×
      CTypedStep ruleSet (typedLetCorresponds environment) source target
        arguments result := by
  let copyEvidence := CTypedLetBindingsCopyEvidence.ofRoot ruleSet fuel fresh input
    output final root letHead bindings body templateShape letForm dedicatedDispatch
  let tokenEvidence := copyEvidence.binderTokenEvidence safe
  have typedStep := CTypedStep.ofRootWithLetReader ruleSet source target environment
    arguments result fuel fresh input output final root typed outputExpr outputRead
    typedOutput duplicatedHole scopeBoundary
  exact ⟨copyEvidence, tokenEvidence, typedStep⟩

structure CTypedFreshLambdaEvidence
    (macros : List String) (source target : NLisp.ScopedSyntax.Scope) where
  fuel : Nat
  origin : Nat
  fresh : Nat
  final : Nat
  holes : Holes
  renames : Renames
  lambdaHead : Atom
  parameters : List Tree
  resultTree : Tree
  bodyTree : Tree
  copiedTree : Tree
  originalNames : List String
  lambdaForm : lambdaHead.name = "lambda"
  lambdaNotMacro : macros.contains lambdaHead.name = false
  lambdaNotHole : (lookup lambdaHead.name holes).isNone = true
  parameterNamesMatch : parameterNames parameters = some originalNames
  parametersDistinct : Lexical.distinctNames originalNames = true
  accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom lambdaHead, .list parameters, resultTree, bodyTree]) =
        some (copiedTree, final)
  embedding : NLisp.ScopedSyntax.Embedding source target
  freshBinding : NLisp.ScopedSyntax.Binding
  freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target)

theorem CTypedFreshLambdaEvidence.copyParts
    (macros : List String) (source target : NLisp.ScopedSyntax.Scope)
    (evidence : CTypedFreshLambdaEvidence macros source target) :
    ∃ parameterCopies localNames middle bodyCopy,
      (operations macros evidence.fuel).copyParameters evidence.holes
        evidence.renames evidence.fresh evidence.parameters =
          some (parameterCopies, localNames, middle) ∧
      copyWithMacros macros evidence.fuel evidence.origin evidence.holes
        localNames middle evidence.bodyTree = some (bodyCopy, evidence.final) ∧
      evidence.copiedTree = .list
        [.atom evidence.lambdaHead, .list parameterCopies,
          evidence.resultTree, bodyCopy] := by
  exact copyWithMacros_lambda_parts macros evidence.fuel evidence.origin
    evidence.fresh evidence.final evidence.holes evidence.renames evidence.lambdaHead
    evidence.parameters evidence.resultTree evidence.bodyTree evidence.copiedTree
    evidence.originalNames evidence.lambdaForm evidence.lambdaNotMacro
    evidence.lambdaNotHole evidence.parameterNamesMatch evidence.parametersDistinct
    evidence.accepted

/- Root-derived evidence for the dedicated match dispatcher. The match copy
   is split into its scrutinee and case-scan phases directly from the successful
   root certificate. -/
structure CTypedMatchCasesCopyEvidence (macros : List String) (caseRows : List Tree) where
  fuel : Nat
  parentFuel : Nat
  fuelSplit : fuel + 1 = parentFuel
  origin : Nat
  fresh : Nat
  final : Nat
  holes : Holes
  matchHead : Atom
  scrutineeItems : List Tree
  output : Tree
  copiedScrutinee : Tree
  afterScrutinee : Nat
  copiedCases : List Tree
  matchForm : matchHead.name = "match"
  dedicatedDispatch : macros.contains matchHead.name = false ∨
    (lookup matchHead.name holes).isSome = true
  scrutineeCopy : (operations macros fuel).copy origin holes [] fresh
    (.list scrutineeItems) = some (copiedScrutinee, afterScrutinee)
  casesCopy : (operations macros fuel).copyCases origin holes [] afterScrutinee
    caseRows = some (copiedCases, final)
  outputShape : output = .list
    (.atom matchHead :: copiedScrutinee :: copiedCases)

/-- A root-derived match certificate carries the parser and distinct-binder
    facts for every source case row, obtained from its actual successful
    `copyCases` run. -/
theorem CTypedMatchCasesCopyEvidence.caseRowsValid
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows) :
    NLisp.MacroTermination.CaseRows caseRows := by
  apply NLisp.MacroTermination.copyCasesWithMacros_success_caseRows
    macros evidence.fuel evidence.origin evidence.holes [] evidence.afterScrutinee
    caseRows evidence.copiedCases evidence.final
  simpa [copyCasesWithMacros] using evidence.casesCopy

/-- Match scrutinees in the counter-safe initializer grammar preserve the
    starting counter. This supplies the scrutinee phase of the match boundary
    directly from its actual copy result. -/
theorem CTypedMatchCasesCopyEvidence.afterScrutinee_eq_fresh
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (safe : MacroCounterSafeInitializer macros (.list evidence.scrutineeItems)) :
    evidence.afterScrutinee = evidence.fresh := by
  have preserves := macroCounterSafeInitializer_preserving macros
    (.list evidence.scrutineeItems) safe
  exact preserves evidence.fuel evidence.origin evidence.holes [] evidence.fresh
    evidence.copiedScrutinee evidence.afterScrutinee (by
      change copyWithMacros macros evidence.fuel evidence.origin evidence.holes []
        evidence.fresh (.list evidence.scrutineeItems) =
        some (evidence.copiedScrutinee, evidence.afterScrutinee)
      exact evidence.scrutineeCopy)

/-- Fresh-token properties for all binders generated while copying match
cases. The counter-preserving case premise is what lets the existing C token
sequence theorem account exactly for the cases phase. -/
structure CTypedMatchBinderTokenEvidence (macros : List String)
    (fresh afterScrutinee final : Nat) (copiedCases : List Tree) where
  unique : Unique (counterPreservingCaseTokens copiedCases)
  avoidsSourceClass : ∀ sourceToken, sourceToken % 3 = 1 →
    sourceToken ∉ counterPreservingCaseTokens copiedCases
  withinFreshInterval : ∀ token, token ∈ counterPreservingCaseTokens copiedCases →
    ∃ counter, afterScrutinee < counter ∧ counter ≤ final ∧ token = 3 * counter + 2

def CTypedMatchCasesCopyEvidence.binderTokenEvidence
    {macros : List String}
    {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (safe : MacroCounterSafeCases macros caseRows) :
    CTypedMatchBinderTokenEvidence macros evidence.fresh evidence.afterScrutinee
      evidence.final evidence.copiedCases := by
  have preserving := macroCounterSafeCases_preserving macros caseRows safe
  exact {
    unique := copyCasesWithMacros_preserving_tokens_unique macros evidence.fuel
      evidence.origin evidence.holes [] evidence.afterScrutinee caseRows
      evidence.copiedCases evidence.final preserving evidence.casesCopy
    avoidsSourceClass := fun sourceToken sourceClass =>
      copyCasesWithMacros_preserving_tokens_avoid_source macros evidence.fuel
        evidence.origin evidence.holes [] evidence.afterScrutinee sourceToken
        caseRows evidence.copiedCases evidence.final preserving
        evidence.casesCopy sourceClass
    withinFreshInterval := fun token member =>
      copyCasesWithMacros_preserving_tokens_within_interval macros evidence.fuel
        evidence.origin evidence.holes [] evidence.afterScrutinee caseRows
        evidence.copiedCases evidence.final preserving evidence.casesCopy token member }

/-- The case-copy stage cannot move the C counter backwards. For the
    counter-safe match grammar its exact increase is the number of copied
    case binders, independently of facts about scrutinee copying. -/
theorem CTypedMatchCasesCopyEvidence.final_ge_afterScrutinee
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (safe : MacroCounterSafeCases macros caseRows) :
    evidence.afterScrutinee ≤ evidence.final := by
  have counter := copyCasesWithMacros_preserving_counter macros evidence.fuel
    evidence.origin evidence.holes [] evidence.afterScrutinee caseRows
    evidence.copiedCases evidence.final
    (macroCounterSafeCases_preserving macros caseRows safe) evidence.casesCopy
  rw [counter]
  exact Nat.le_add_right _ _

/-- A match-case binder token from the copier's fresh interval is fresh for
    the target scope whenever that scope's existing identities are bounded by
    the initial C counter. This turns the generated token interval into a
    reusable typed scope boundary. -/
noncomputable def CTypedMatchBinderTokenEvidence.freshBoundary
    {macros : List String} {source target : NLisp.ScopedSyntax.Scope}
    {fresh afterScrutinee final : Nat} {copiedCases : List Tree}
    (evidence : CTypedMatchBinderTokenEvidence macros fresh afterScrutinee final
      copiedCases)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : MacroTy) (token : Nat)
    (isCaseBinder : token ∈ counterPreservingCaseTokens copiedCases)
    (targetBelowAfterScrutinee :
      ∀ binding ∈ target, binding.identity ≤ 3 * afterScrutinee + 2) :
    FreshBinderBoundary source target := by
  have tokenAboveScrutinee : 3 * afterScrutinee + 2 < token := by
    obtain ⟨counter, counterAfterScrutinee, _counterFinal, tokenEq⟩ :=
      evidence.withinFreshInterval token isCaseBinder
    rw [tokenEq]
    omega
  have tokenAvoids : ∀ binding ∈ target, token ≠ binding.identity := by
    intro binding member same
    have bound := targetBelowAfterScrutinee binding member
    omega
  exact FreshBinderBoundary.fromToken embedding token type tokenAvoids

/-- Scope identities are encoded as `3 * counter + 2` when C generates a
    binder. This invariant is the counter-scaled form used after a transition
    that has introduced a generated binder. -/
def ScopeIdentitiesBelowEncodedCounter (scope : NLisp.ScopedSyntax.Scope)
    (counter : Nat) : Prop :=
  ∀ binding ∈ scope, binding.identity ≤ 3 * counter + 2

/-- Construct the match binder boundary from a bounded target scope and the
    exact counter reached after copying the scrutinee. Keeping the monotonic
    counter fact explicit makes the missing simulation obligation visible at
    the state-transition boundary. -/
noncomputable def CTypedMatchBinderTokenEvidence.freshBoundary_ofBoundScope
    {macros : List String} {source target : NLisp.ScopedSyntax.Scope}
    {fresh afterScrutinee final : Nat} {copiedCases : List Tree}
    (evidence : CTypedMatchBinderTokenEvidence macros fresh afterScrutinee final
      copiedCases)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (type : MacroTy) (token : Nat)
    (isCaseBinder : token ∈ counterPreservingCaseTokens copiedCases)
    (targetBelowFresh : ScopeIdentitiesBelowEncodedCounter target fresh)
    (freshMonotone : fresh ≤ afterScrutinee) :
    FreshBinderBoundary source target := by
  apply evidence.freshBoundary embedding type token isCaseBinder
  intro binding member
  have initialBound := targetBelowFresh binding member
  have counterBound : 3 * fresh + 2 ≤ 3 * afterScrutinee + 2 := by omega
  exact Nat.le_trans initialBound counterBound

noncomputable def CTypedMatchCasesCopyEvidence.ofRoot
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames ruleSet).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name root.holes).isNone = true) :
    CTypedMatchCasesCopyEvidence (macroNames ruleSet)
      (firstCase :: secondCase :: remainingCases) := by
  have accepted : copyWithMacros (macroNames ruleSet) (fuel + 1) root.origin
      root.holes [] fresh
      (.list (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: remainingCases)) =
      some (output, final) := by
    rw [← templateShape]
    exact root.copied
  let parts := copyWithMacros_match_cases_parts (macroNames ruleSet) fuel root.origin fresh
    final root.holes [] matchHead scrutineeItems firstCase secondCase remainingCases output
    matchForm matchNotMacro matchNotHole accepted
  let copiedScrutinee := Classical.choose parts
  have partsAfter := Classical.choose_spec parts
  let afterScrutinee := Classical.choose partsAfter
  have partsCases := Classical.choose_spec partsAfter
  let copiedCases := Classical.choose partsCases
  have partsFacts := Classical.choose_spec partsCases
  rcases partsFacts with ⟨scrutineeCopy, casesCopy, outputShape⟩
  exact
    { fuel := fuel
      parentFuel := fuel + 1
      fuelSplit := rfl
      origin := root.origin
      fresh
      final
      holes := root.holes
      matchHead
      scrutineeItems
      output
      copiedScrutinee
      afterScrutinee
      copiedCases
      matchForm
      dedicatedDispatch := Or.inl matchNotMacro
      scrutineeCopy
      casesCopy
      outputShape }

noncomputable def CTypedMatchCasesCopyEvidence.ofRoot_singleCase
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree) (caseBody : Tree)
    (templateShape : root.template =
      .list [.atom matchHead, .list scrutineeItems, caseBody])
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames ruleSet).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name root.holes).isNone = true) :
    CTypedMatchCasesCopyEvidence (macroNames ruleSet) [caseBody] := by
  have accepted : copyWithMacros (macroNames ruleSet) (fuel + 1) root.origin
      root.holes [] fresh (.list [.atom matchHead, .list scrutineeItems, caseBody]) =
      some (output, final) := by
    rw [← templateShape]
    exact root.copied
  let parts := copyWithMacros_match_default_parts (macroNames ruleSet) fuel root.origin
    fresh final root.holes [] matchHead scrutineeItems caseBody output matchForm
    matchNotMacro matchNotHole accepted
  let copiedScrutinee := Classical.choose parts
  have partsAfter := Classical.choose_spec parts
  let afterScrutinee := Classical.choose partsAfter
  have partsCases := Classical.choose_spec partsAfter
  let copiedCases := Classical.choose partsCases
  have partsFacts := Classical.choose_spec partsCases
  rcases partsFacts with ⟨scrutineeCopy, casesCopy, outputShape⟩
  exact
    { fuel := fuel
      parentFuel := fuel + 1
      fuelSplit := rfl
      origin := root.origin
      fresh
      final
      holes := root.holes
      matchHead
      scrutineeItems
      output
      copiedScrutinee
      afterScrutinee
      copiedCases
      matchForm
      dedicatedDispatch := Or.inl matchNotMacro
      scrutineeCopy
      casesCopy
      outputShape }

noncomputable def CTypedMatchCasesCopyEvidence.ofRoot_singleCaseHeadHole
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree) (caseBody : Tree)
    (templateShape : root.template =
      .list [.atom matchHead, .list scrutineeItems, caseBody])
    (matchForm : matchHead.name = "match")
    (matchHeadIsHole : (lookup matchHead.name root.holes).isSome = true) :
    CTypedMatchCasesCopyEvidence (macroNames ruleSet) [caseBody] := by
  cases lookupMatch : lookup matchHead.name root.holes with
  | none => simp [lookupMatch] at matchHeadIsHole
  | some substitutedHead =>
      have matchHole : lookup matchHead.name root.holes = some substitutedHead := lookupMatch
      have accepted : copyWithMacros (macroNames ruleSet) (fuel + 1) root.origin
          root.holes [] fresh (.list [.atom matchHead, .list scrutineeItems, caseBody]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      let parts := copyWithMacros_match_hole_head_default_parts
        (macroNames ruleSet) fuel root.origin fresh final root.holes [] matchHead
        scrutineeItems caseBody output substitutedHead matchForm matchHole accepted
      let copiedScrutinee := Classical.choose parts
      have partsAfter := Classical.choose_spec parts
      let afterScrutinee := Classical.choose partsAfter
      have partsCases := Classical.choose_spec partsAfter
      let copiedCases := Classical.choose partsCases
      have partsFacts := Classical.choose_spec partsCases
      rcases partsFacts with ⟨scrutineeCopy, casesCopy, outputShape⟩
      exact
        { fuel := fuel
          parentFuel := fuel + 1
          fuelSplit := rfl
          origin := root.origin
          fresh
          final
          holes := root.holes
          matchHead
          scrutineeItems
          output
          copiedScrutinee
          afterScrutinee
          copiedCases
          matchForm
          dedicatedDispatch := Or.inr (by simp [lookupMatch])
          scrutineeCopy
          casesCopy
          outputShape }

noncomputable def CTypedMatchCasesCopyEvidence.ofRoot_headHole
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (matchHeadIsHole : (lookup matchHead.name root.holes).isSome = true) :
    CTypedMatchCasesCopyEvidence (macroNames ruleSet)
      (firstCase :: secondCase :: remainingCases) := by
  cases lookupMatch : lookup matchHead.name root.holes with
  | none => simp [lookupMatch] at matchHeadIsHole
  | some substitutedHead =>
      have matchHole : lookup matchHead.name root.holes = some substitutedHead := lookupMatch
      have accepted : copyWithMacros (macroNames ruleSet) (fuel + 1) root.origin
          root.holes [] fresh
          (.list (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: remainingCases)) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      let parts := copyWithMacros_match_hole_head_cases_parts
        (macroNames ruleSet) fuel root.origin fresh final root.holes [] matchHead
        scrutineeItems firstCase secondCase remainingCases output substitutedHead
        matchForm matchHole accepted
      let copiedScrutinee := Classical.choose parts
      have partsAfter := Classical.choose_spec parts
      let afterScrutinee := Classical.choose partsAfter
      have partsCases := Classical.choose_spec partsAfter
      let copiedCases := Classical.choose partsCases
      have partsFacts := Classical.choose_spec partsCases
      rcases partsFacts with ⟨scrutineeCopy, casesCopy, outputShape⟩
      exact
        { fuel := fuel
          parentFuel := fuel + 1
          fuelSplit := rfl
          origin := root.origin
          fresh
          final
          holes := root.holes
          matchHead
          scrutineeItems
          output
          copiedScrutinee
          afterScrutinee
          copiedCases
          matchForm
          dedicatedDispatch := Or.inr (by simp [lookupMatch])
          scrutineeCopy
          casesCopy
          outputShape }

/-- Root-indexed wrapper for match-copy evidence. The equality is retained in
the package so downstream checker results can be transported before any
noncomputable choice hides the constructor's hole environment. -/
structure CTypedMatchCasesCopyEvidenceAt (macros : List String)
    (holes : Holes) (scrutineeItems caseRows : List Tree) (initialFresh : Nat) where
  evidence : CTypedMatchCasesCopyEvidence macros caseRows
  holesEq : evidence.holes = holes
  scrutineeItemsEq : evidence.scrutineeItems = scrutineeItems
  freshEq : evidence.fresh = initialFresh

/-- Build the ordinary multi-case match copy certificate while keeping the
root hole environment in the result type. -/
noncomputable def CTypedMatchCasesCopyEvidenceAt.ofRoot
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames ruleSet).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name root.holes).isNone = true) :
    CTypedMatchCasesCopyEvidenceAt (macroNames ruleSet) root.holes scrutineeItems
      (firstCase :: secondCase :: remainingCases) fresh := by
  have accepted : copyWithMacros (macroNames ruleSet) (fuel + 1) root.origin
      root.holes [] fresh
      (.list (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: remainingCases)) =
      some (output, final) := by
    rw [← templateShape]
    exact root.copied
  let parts := copyWithMacros_match_cases_parts (macroNames ruleSet) fuel root.origin fresh
    final root.holes [] matchHead scrutineeItems firstCase secondCase remainingCases output
    matchForm matchNotMacro matchNotHole accepted
  let copiedScrutinee := Classical.choose parts
  have partsAfter := Classical.choose_spec parts
  let afterScrutinee := Classical.choose partsAfter
  have partsCases := Classical.choose_spec partsAfter
  let copiedCases := Classical.choose partsCases
  have partsFacts := Classical.choose_spec partsCases
  rcases partsFacts with ⟨scrutineeCopy, casesCopy, outputShape⟩
  let evidence : CTypedMatchCasesCopyEvidence (macroNames ruleSet)
      (firstCase :: secondCase :: remainingCases) :=
    { fuel := fuel
      parentFuel := fuel + 1
      fuelSplit := rfl
      origin := root.origin
      fresh
      final
      holes := root.holes
      matchHead
      scrutineeItems
      output
      copiedScrutinee
      afterScrutinee
      copiedCases
      matchForm
      dedicatedDispatch := Or.inl matchNotMacro
      scrutineeCopy
      casesCopy
      outputShape }
  exact ⟨evidence, rfl, rfl, rfl⟩

noncomputable def CTypedMatchCasesCopyEvidenceAt.ofRoot_singleCase
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree) (caseBody : Tree)
    (templateShape : root.template = .list [.atom matchHead, .list scrutineeItems, caseBody])
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames ruleSet).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name root.holes).isNone = true) :
    CTypedMatchCasesCopyEvidenceAt (macroNames ruleSet) root.holes scrutineeItems [caseBody] fresh := by
  have accepted : copyWithMacros (macroNames ruleSet) (fuel + 1) root.origin
      root.holes [] fresh (.list [.atom matchHead, .list scrutineeItems, caseBody]) =
      some (output, final) := by
    rw [← templateShape]
    exact root.copied
  let parts := copyWithMacros_match_default_parts (macroNames ruleSet) fuel root.origin
    fresh final root.holes [] matchHead scrutineeItems caseBody output matchForm
    matchNotMacro matchNotHole accepted
  let copiedScrutinee := Classical.choose parts
  have partsAfter := Classical.choose_spec parts
  let afterScrutinee := Classical.choose partsAfter
  have partsCases := Classical.choose_spec partsAfter
  let copiedCases := Classical.choose partsCases
  have partsFacts := Classical.choose_spec partsCases
  rcases partsFacts with ⟨scrutineeCopy, casesCopy, outputShape⟩
  let evidence : CTypedMatchCasesCopyEvidence (macroNames ruleSet) [caseBody] :=
    { fuel := fuel
      parentFuel := fuel + 1
      fuelSplit := rfl
      origin := root.origin
      fresh
      final
      holes := root.holes
      matchHead
      scrutineeItems
      output
      copiedScrutinee
      afterScrutinee
      copiedCases
      matchForm
      dedicatedDispatch := Or.inl matchNotMacro
      scrutineeCopy
      casesCopy
      outputShape }
  exact ⟨evidence, rfl, rfl, rfl⟩

noncomputable def CTypedMatchCasesCopyEvidenceAt.ofRoot_singleCaseHeadHole
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree) (caseBody : Tree)
    (templateShape : root.template = .list [.atom matchHead, .list scrutineeItems, caseBody])
    (matchForm : matchHead.name = "match")
    (matchHeadIsHole : (lookup matchHead.name root.holes).isSome = true) :
    CTypedMatchCasesCopyEvidenceAt (macroNames ruleSet) root.holes scrutineeItems [caseBody] fresh := by
  cases lookupMatch : lookup matchHead.name root.holes with
  | none => simp [lookupMatch] at matchHeadIsHole
  | some substitutedHead =>
      have matchHole : lookup matchHead.name root.holes = some substitutedHead := lookupMatch
      have accepted : copyWithMacros (macroNames ruleSet) (fuel + 1) root.origin
          root.holes [] fresh (.list [.atom matchHead, .list scrutineeItems, caseBody]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      let parts := copyWithMacros_match_hole_head_default_parts
        (macroNames ruleSet) fuel root.origin fresh final root.holes [] matchHead
        scrutineeItems caseBody output substitutedHead matchForm matchHole accepted
      let copiedScrutinee := Classical.choose parts
      have partsAfter := Classical.choose_spec parts
      let afterScrutinee := Classical.choose partsAfter
      have partsCases := Classical.choose_spec partsAfter
      let copiedCases := Classical.choose partsCases
      have partsFacts := Classical.choose_spec partsCases
      rcases partsFacts with ⟨scrutineeCopy, casesCopy, outputShape⟩
      let evidence : CTypedMatchCasesCopyEvidence (macroNames ruleSet) [caseBody] :=
        { fuel := fuel
          parentFuel := fuel + 1
          fuelSplit := rfl
          origin := root.origin
          fresh
          final
          holes := root.holes
          matchHead
          scrutineeItems
          output
          copiedScrutinee
          afterScrutinee
          copiedCases
          matchForm
          dedicatedDispatch := Or.inr (by simp [lookupMatch])
          scrutineeCopy
          casesCopy
          outputShape }
      exact ⟨evidence, rfl, rfl, rfl⟩

noncomputable def CTypedMatchCasesCopyEvidenceAt.ofRoot_headHole
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (matchHeadIsHole : (lookup matchHead.name root.holes).isSome = true) :
    CTypedMatchCasesCopyEvidenceAt (macroNames ruleSet) root.holes scrutineeItems
      (firstCase :: secondCase :: remainingCases) fresh := by
  cases lookupMatch : lookup matchHead.name root.holes with
  | none => simp [lookupMatch] at matchHeadIsHole
  | some substitutedHead =>
      have matchHole : lookup matchHead.name root.holes = some substitutedHead := lookupMatch
      have accepted : copyWithMacros (macroNames ruleSet) (fuel + 1) root.origin
          root.holes [] fresh
          (.list (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: remainingCases)) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      let parts := copyWithMacros_match_hole_head_cases_parts
        (macroNames ruleSet) fuel root.origin fresh final root.holes [] matchHead
        scrutineeItems firstCase secondCase remainingCases output substitutedHead
        matchForm matchHole accepted
      let copiedScrutinee := Classical.choose parts
      have partsAfter := Classical.choose_spec parts
      let afterScrutinee := Classical.choose partsAfter
      have partsCases := Classical.choose_spec partsAfter
      let copiedCases := Classical.choose partsCases
      have partsFacts := Classical.choose_spec partsCases
      rcases partsFacts with ⟨scrutineeCopy, casesCopy, outputShape⟩
      let evidence : CTypedMatchCasesCopyEvidence (macroNames ruleSet)
          (firstCase :: secondCase :: remainingCases) :=
        { fuel := fuel
          parentFuel := fuel + 1
          fuelSplit := rfl
          origin := root.origin
          fresh
          final
          holes := root.holes
          matchHead
          scrutineeItems
          output
          copiedScrutinee
          afterScrutinee
          copiedCases
          matchForm
          dedicatedDispatch := Or.inr (by simp [lookupMatch])
          scrutineeCopy
          casesCopy
          outputShape }
      exact ⟨evidence, rfl, rfl, rfl⟩

/-- Match-copy wrappers that infer predecessor fuel from a successful root
    certificate. The one-case and multi-case dispatch paths use the same
    root-level symbolic fuel without a caller-supplied `fuel = n + 1` split. -/
noncomputable def CTypedMatchCasesCopyEvidence.ofRoot_singleCase_autoFuel
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree) (caseBody : Tree)
    (templateShape : root.template =
      .list [.atom matchHead, .list scrutineeItems, caseBody])
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames ruleSet).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name root.holes).isNone = true) :
    CTypedMatchCasesCopyEvidence (macroNames ruleSet) [caseBody] := by
  cases fuel with
  | zero => have positive :=
      NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root; omega
  | succ n =>
      exact CTypedMatchCasesCopyEvidence.ofRoot_singleCase ruleSet n fresh input
        output final root matchHead scrutineeItems caseBody templateShape matchForm
        matchNotMacro matchNotHole

noncomputable def CTypedMatchCasesCopyEvidence.ofRoot_autoFuel
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames ruleSet).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name root.holes).isNone = true) :
    CTypedMatchCasesCopyEvidence (macroNames ruleSet)
      (firstCase :: remainingCases) := by
  cases fuel with
  | zero => have positive :=
      NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root; omega
  | succ n =>
      cases remainingCases with
      | nil =>
          exact CTypedMatchCasesCopyEvidence.ofRoot_singleCase ruleSet n fresh input output
            final root matchHead scrutineeItems firstCase templateShape matchForm
            matchNotMacro matchNotHole
      | cons secondCase tail =>
          exact CTypedMatchCasesCopyEvidence.ofRoot ruleSet n fresh input output final
            root matchHead scrutineeItems firstCase secondCase tail templateShape matchForm
            matchNotMacro matchNotHole

noncomputable def CTypedMatchCasesCopyEvidence.ofRoot_singleCaseHeadHole_autoFuel
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree) (caseBody : Tree)
    (templateShape : root.template =
      .list [.atom matchHead, .list scrutineeItems, caseBody])
    (matchForm : matchHead.name = "match")
    (matchHeadIsHole : (lookup matchHead.name root.holes).isSome = true) :
    CTypedMatchCasesCopyEvidence (macroNames ruleSet) [caseBody] := by
  cases fuel with
  | zero => have positive :=
      NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root; omega
  | succ n =>
      exact CTypedMatchCasesCopyEvidence.ofRoot_singleCaseHeadHole ruleSet n fresh
        input output final root matchHead scrutineeItems caseBody templateShape
        matchForm matchHeadIsHole

noncomputable def CTypedMatchCasesCopyEvidence.ofRoot_headHole_autoFuel
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (matchHeadIsHole : (lookup matchHead.name root.holes).isSome = true) :
    CTypedMatchCasesCopyEvidence (macroNames ruleSet)
      (firstCase :: remainingCases) := by
  cases fuel with
  | zero => have positive :=
      NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root; omega
  | succ n =>
      cases remainingCases with
      | nil =>
          exact CTypedMatchCasesCopyEvidence.ofRoot_singleCaseHeadHole ruleSet n fresh
            input output final root matchHead scrutineeItems firstCase templateShape
            matchForm matchHeadIsHole
      | cons secondCase tail =>
          exact CTypedMatchCasesCopyEvidence.ofRoot_headHole ruleSet n fresh input output
            final root matchHead scrutineeItems firstCase secondCase tail templateShape
            matchForm matchHeadIsHole

/-- Generate match case-copy evidence and binder-token accounting directly
from a successful root copy, then build the corresponding typed step. Indexing
the copy evidence by its source rows keeps the safety premise aligned without
an equality cast through existential projections. -/
noncomputable def CTypedStep.withAutoMatchTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (safe : MacroCounterSafeCases (macroNames ruleSet)
      (firstCase :: remainingCases))
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    Σ copyEvidence : CTypedMatchCasesCopyEvidence (macroNames ruleSet)
        (firstCase :: remainingCases),
      CTypedMatchBinderTokenEvidence (macroNames ruleSet) copyEvidence.fresh
        copyEvidence.afterScrutinee copyEvidence.final copyEvidence.copiedCases ×
      CTypedStep ruleSet (typedOutputCorresponds environment) source target
        arguments result := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ childFuel =>
      have generated : ∃ _copyEvidence : CTypedMatchCasesCopyEvidence
          (macroNames ruleSet) (firstCase :: remainingCases), True := by
        cases lookupMatch : lookup matchHead.name root.holes with
        | none =>
            rcases dedicatedDispatch with matchNotMacro | matchIsHole
            · cases remainingCases with
              | nil =>
                  exact ⟨CTypedMatchCasesCopyEvidence.ofRoot_singleCase ruleSet childFuel
                    fresh input output final root matchHead scrutineeItems firstCase
                    templateShape matchForm matchNotMacro (by simp [lookupMatch]), trivial⟩
              | cons secondCase tail =>
                  exact ⟨CTypedMatchCasesCopyEvidence.ofRoot ruleSet childFuel fresh input
                    output final root matchHead scrutineeItems firstCase secondCase tail
                    templateShape matchForm matchNotMacro (by simp [lookupMatch]), trivial⟩
            · simp [lookupMatch] at matchIsHole
        | some _captured =>
            cases remainingCases with
            | nil =>
                exact ⟨CTypedMatchCasesCopyEvidence.ofRoot_singleCaseHeadHole ruleSet
                  childFuel fresh input output final root matchHead scrutineeItems firstCase
                  templateShape matchForm (by simp [lookupMatch]), trivial⟩
            | cons secondCase tail =>
                exact ⟨CTypedMatchCasesCopyEvidence.ofRoot_headHole ruleSet childFuel fresh
                  input output final root matchHead scrutineeItems firstCase secondCase tail
                  templateShape matchForm (by simp [lookupMatch]), trivial⟩
      let copyEvidence := Classical.choose generated
      let tokenEvidence := copyEvidence.binderTokenEvidence safe
      let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
        arguments result (childFuel + 1) fresh input output final root typed outputExpr
        outputRead typedOutput duplicatedHole scopeBoundary
      exact ⟨copyEvidence, tokenEvidence, typedStep⟩

/-- Generate the C-side lambda-copy evidence from a successful root
expansion. The caller supplies the decoded parameter-name and scope facts, but
the accepted copy result itself is taken from the root certificate. -/
noncomputable def CTypedFreshLambdaEvidence.ofRoot
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (copyFuel : Nat) (fuelEq : fuel = copyFuel + 1)
    (lambdaHead : Atom) (parameters : List Tree)
    (resultTree bodyTree : Tree)
    (templateShape : root.template = .list
      [.atom lambdaHead, .list parameters, resultTree, bodyTree])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (originalNames : List String)
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (freshBinding : NLisp.ScopedSyntax.Binding)
    (freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target)) :
    CTypedFreshLambdaEvidence (macroNames ruleSet) source target := by
  have accepted : copyWithMacros (macroNames ruleSet) (copyFuel + 1)
      root.origin root.holes [] fresh
      (.list [.atom lambdaHead, .list parameters, resultTree, bodyTree]) =
      some (output, final) := by
    rw [← fuelEq, ← templateShape]
    exact root.copied
  exact
    { fuel := copyFuel
      origin := root.origin
      fresh := fresh
      final := final
      holes := root.holes
      renames := []
      lambdaHead
      parameters
      resultTree
      bodyTree
      copiedTree := output
      originalNames
      lambdaForm
      lambdaNotMacro
      lambdaNotHole
      parameterNamesMatch
      parametersDistinct
      accepted
      embedding
      freshBinding
      freshScopeValid }

/-- Root-driven lambda certificate generation. Successful C copying supplies
the parameter parse and distinctness facts, so callers provide only the
syntactic lambda split and the typed scope embedding/fresh binder boundary. -/
noncomputable def CTypedFreshLambdaEvidence.ofRoot_derivingParameters
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (copyFuel : Nat) (fuelEq : fuel = copyFuel + 1)
    (lambdaHead : Atom) (parameters : List Tree)
    (resultTree bodyTree : Tree)
    (templateShape : root.template = .list
      [.atom lambdaHead, .list parameters, resultTree, bodyTree])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (freshBinding : NLisp.ScopedSyntax.Binding)
    (freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target)) :
    CTypedFreshLambdaEvidence (macroNames ruleSet) source target := by
  have accepted : copyWithMacros (macroNames ruleSet) (copyFuel + 1)
      root.origin root.holes [] fresh
      (.list [.atom lambdaHead, .list parameters, resultTree, bodyTree]) =
      some (output, final) := by
    rw [← fuelEq, ← templateShape]
    exact root.copied
  let validNames := copyWithMacros_lambda_parameters_valid
    (macroNames ruleSet) copyFuel root.origin root.holes [] fresh final lambdaHead
    parameters resultTree bodyTree output lambdaForm lambdaNotMacro lambdaNotHole accepted
  let originalNames := Classical.choose validNames
  have validNamesFacts := Classical.choose_spec validNames
  rcases validNamesFacts with ⟨parameterNamesMatch, parametersDistinct⟩
  exact CTypedFreshLambdaEvidence.ofRoot ruleSet source target fuel fresh input
    output final root copyFuel fuelEq lambdaHead parameters resultTree bodyTree
    templateShape lambdaForm lambdaNotMacro lambdaNotHole originalNames
    parameterNamesMatch parametersDistinct embedding freshBinding freshScopeValid

/-- Successor-indexed lambda evidence: the root has parent fuel `fuel + 1`,
    and its parameter scan is proved directly at child fuel `fuel`. -/
noncomputable def CTypedFreshLambdaEvidence.ofRoot_derivingParameters_succ
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (lambdaHead : Atom) (parameters : List Tree)
    (resultTree bodyTree : Tree)
    (templateShape : root.template = .list
      [.atom lambdaHead, .list parameters, resultTree, bodyTree])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (freshBinding : NLisp.ScopedSyntax.Binding)
    (freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target)) :
    CTypedFreshLambdaEvidence (macroNames ruleSet) source target := by
  exact CTypedFreshLambdaEvidence.ofRoot_derivingParameters ruleSet source target
    (fuel + 1) fresh input output final root fuel (by omega) lambdaHead parameters
    resultTree bodyTree templateShape lambdaForm lambdaNotMacro lambdaNotHole
    embedding freshBinding freshScopeValid

/-- Root-derived lambda evidence with no caller-selected predecessor fuel.
    Successful roots exclude fuel zero; successor elimination supplies the
    child fuel to the successor-indexed constructor. -/
noncomputable def CTypedFreshLambdaEvidence.ofRoot_derivingParameters_autoFuel
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (lambdaHead : Atom) (parameters : List Tree)
    (resultTree bodyTree : Tree)
    (templateShape : root.template = .list
      [.atom lambdaHead, .list parameters, resultTree, bodyTree])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (freshBinding : NLisp.ScopedSyntax.Binding)
    (freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target)) :
    CTypedFreshLambdaEvidence (macroNames ruleSet) source target := by
  have fuelPositive :=
    NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ childFuel =>
      exact CTypedFreshLambdaEvidence.ofRoot_derivingParameters_succ ruleSet
        source target childFuel fresh input output final root lambdaHead parameters
        resultTree bodyTree templateShape lambdaForm lambdaNotMacro lambdaNotHole
        embedding freshBinding freshScopeValid

def CTypedFreshLambdaEvidence.boundary
    (evidence : CTypedFreshLambdaEvidence macros source target) :
    FreshBinderBoundary source target :=
  { embedding := evidence.embedding
    fresh := evidence.freshBinding
    freshScopeValid := evidence.freshScopeValid }

theorem CTypedFreshLambdaEvidence.boundary_from_c_token
    (evidence : CTypedFreshLambdaEvidence macros source target)
    (token : Nat) (type : MacroTy)
    (tokenAvoids : ∀ binding ∈ target, token ≠ binding.identity)
    (freshBindingIsToken : evidence.freshBinding = freshBindingOfToken token type) :
    evidence.boundary =
      FreshBinderBoundary.fromToken evidence.embedding token type tokenAvoids := by
  cases evidence
  simp only [CTypedFreshLambdaEvidence.boundary, FreshBinderBoundary.fromToken]
  congr

theorem CTypedFreshLambdaEvidence.c_freshening
    (evidence : CTypedFreshLambdaEvidence macros source target) :
    ∃ copiedParameters names next copiedBody,
      copyParameters evidence.fuel evidence.holes evidence.renames evidence.fresh
          evidence.parameters = some (copiedParameters, names, next) ∧
      Unique (parameterTokens copiedParameters) ∧
      (∀ sourceToken, sourceToken % 3 = 1 →
        sourceToken ∉ parameterTokens copiedParameters) ∧
      (∀ token, token ∈ parameterTokens copiedParameters →
        ∃ counter, evidence.fresh < counter ∧ counter ≤ next ∧
          token = 3 * counter + 2) ∧
      (operations macros evidence.fuel).copy evidence.origin evidence.holes names next
        evidence.bodyTree = some (copiedBody, evidence.final) := by
  exact copyWithMacros_lambda_parameter_tokens_fresh
    macros evidence.fuel evidence.origin evidence.fresh evidence.final
    evidence.holes evidence.renames evidence.lambdaHead
    evidence.parameters evidence.resultTree evidence.bodyTree evidence.copiedTree
    evidence.originalNames evidence.lambdaForm evidence.lambdaNotMacro
    evidence.lambdaNotHole evidence.parameterNamesMatch
    evidence.parametersDistinct evidence.accepted

/-- Connect C's binder-freshening certificate for a copied lambda template to
the typed root-step boundary. The alignment hypotheses make the lambda
certificate refer to the same root template, counters, hole environment, and
copy result carried by `RootExpansionEvidence`. -/
def CTypedStep.ofRoot_withFreshLambdaEvidence
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (lambdaEvidence : CTypedFreshLambdaEvidence (macroNames ruleSet) source target)
    (fuelMatches : lambdaEvidence.fuel = fuel)
    (originMatches : lambdaEvidence.origin = root.origin)
    (freshMatches : lambdaEvidence.fresh = fresh)
    (holesMatch : lambdaEvidence.holes = root.holes)
    (emptyRenames : lambdaEvidence.renames = [])
    (templateMatches : root.template = .list
      [.atom lambdaEvidence.lambdaHead, .list lambdaEvidence.parameters,
        lambdaEvidence.resultTree, lambdaEvidence.bodyTree])
    (copyMatches : lambdaEvidence.copiedTree = output)
    (finalMatches : lambdaEvidence.final = final)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputCorresponds : corresponds output typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed) :
    CTypedStep ruleSet corresponds source target arguments result := by
  exact CTypedStep.ofRoot ruleSet corresponds source target arguments result
    fuel fresh input output final root typed outputCorresponds duplicatedHole
    lambdaEvidence.boundary

/-- Typed-step constructor for a fresh lambda copied by the C expander. It
derives the lambda-copy acceptance from the root certificate and packages the
resulting binder boundary before building the typed step. -/
noncomputable def CTypedStep.ofRoot_withClassifiedLambdaTemplate
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (copyFuel : Nat) (fuelEq : fuel = copyFuel + 1)
    (lambdaHead : Atom) (parameters : List Tree)
    (resultTree bodyTree : Tree)
    (templateShape : root.template = .list
      [.atom lambdaHead, .list parameters, resultTree, bodyTree])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (originalNames : List String)
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (freshBinding : NLisp.ScopedSyntax.Binding)
    (freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target))
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputCorresponds : corresponds output typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed) :
    CTypedStep ruleSet corresponds source target arguments result :=
  CTypedStep.ofRoot ruleSet corresponds source target arguments result
    fuel fresh input output final root typed outputCorresponds duplicatedHole
    (CTypedFreshLambdaEvidence.boundary
      (CTypedFreshLambdaEvidence.ofRoot ruleSet source target fuel fresh input output final
        root copyFuel fuelEq lambdaHead parameters resultTree bodyTree templateShape
        lambdaForm lambdaNotMacro lambdaNotHole originalNames parameterNamesMatch
        parametersDistinct embedding freshBinding freshScopeValid))

/-- Fully derive lambda parameter names and their C freshening evidence from
the successful root copy. Callers provide the lambda syntax split and the
typed scope boundary, but no parameter-name list, selected predecessor fuel,
or copied tree. -/
noncomputable def CTypedStep.ofRoot_withAutoLambdaTemplate
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (lambdaHead : Atom) (parameters : List Tree)
    (resultTree bodyTree : Tree)
    (templateShape : root.template = .list
      [.atom lambdaHead, .list parameters, resultTree, bodyTree])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (freshBinding : NLisp.ScopedSyntax.Binding)
    (freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target))
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputCorresponds : corresponds output typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed) :
    CTypedStep ruleSet corresponds source target arguments result := by
  let evidence := CTypedFreshLambdaEvidence.ofRoot_derivingParameters_autoFuel
    ruleSet source target fuel fresh input output final root lambdaHead parameters
    resultTree bodyTree templateShape lambdaForm lambdaNotMacro lambdaNotHole
    embedding freshBinding freshScopeValid
  exact CTypedStep.ofRoot ruleSet corresponds source target arguments result
    fuel fresh input output final root typed outputCorresponds duplicatedHole
    evidence.boundary

/-- Lambda root constructor that derives the output correspondence from the
    typed reader. Binder freshening and the scope boundary come from the root
    lambda certificate, so the caller supplies only the readable typed output,
    contract agreement, and hole-duplication condition. -/
noncomputable def CTypedStep.ofRoot_withAutoLambdaReader
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (lambdaHead : Atom) (parameters : List Tree)
    (resultTree bodyTree : Tree)
    (templateShape : root.template = .list
      [.atom lambdaHead, .list parameters, resultTree, bodyTree])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (freshBinding : NLisp.ScopedSyntax.Binding)
    (freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target))
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTyped environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed) :
    CTypedStep ruleSet (typedCorresponds environment) source target arguments result := by
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨result, outputExpr, outputRead, typedOutput.symm⟩
  let evidence := CTypedFreshLambdaEvidence.ofRoot_derivingParameters_autoFuel
    ruleSet source target fuel fresh input output final root lambdaHead parameters
    resultTree bodyTree templateShape lambdaForm lambdaNotMacro lambdaNotHole
    embedding freshBinding freshScopeValid
  exact CTypedStep.ofRoot ruleSet (typedCorresponds environment) source target
    arguments result fuel fresh input output final root typed outputCorresponds
    duplicatedHole evidence.boundary

/-- Trace-compatible lambda constructor using the unified output reader. Its
    correspondence relation is the same one used by let/match output readers,
    allowing the generated lambda step to compose in a mixed CTypedTrace. -/
noncomputable def CTypedStep.ofRoot_withAutoLambdaOutputReader
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (lambdaHead : Atom) (parameters : List Tree)
    (resultTree bodyTree : Tree)
    (templateShape : root.template = .list
      [.atom lambdaHead, .list parameters, resultTree, bodyTree])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (freshBinding : NLisp.ScopedSyntax.Binding)
    (freshScopeValid : NLisp.ScopedSyntax.Valid (freshBinding :: target))
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed) :
    CTypedStep ruleSet (typedOutputCorresponds environment) source target
      arguments result := by
  have outputCorresponds : typedOutputCorresponds environment output
      typed.output.erase :=
    ⟨result, outputExpr, outputRead, typedOutput.symm⟩
  let evidence := CTypedFreshLambdaEvidence.ofRoot_derivingParameters_autoFuel
    ruleSet source target fuel fresh input output final root lambdaHead parameters
    resultTree bodyTree templateShape lambdaForm lambdaNotMacro lambdaNotHole
    embedding freshBinding freshScopeValid
  exact CTypedStep.ofRoot ruleSet (typedOutputCorresponds environment) source target
    arguments result fuel fresh input output final root typed outputCorresponds
    duplicatedHole evidence.boundary

theorem copyWithMacros_duplicate_hole
    (captured : Tree) :
    copyWithMacros [] 5 0 [("x", captured)] [] 0
        (.list [.atom ⟨"+", none, 0⟩,
          .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]) =
      some (.list [.atom ⟨"+", some 0, 0⟩, captured, captured], 0) := by
  rfl

theorem copyWithMacros_duplicate_hole_counters
    (origin fresh : Nat) (captured : Tree) :
    copyWithMacros [] 5 origin [("x", captured)] [] fresh
        (.list [.atom ⟨"+", none, 0⟩,
          .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]) =
      some (.list [.atom ⟨"+", some origin, 0⟩, captured, captured], fresh) := by
  rfl

theorem copyWithMacros_duplicate_hole_named
    (captured : Tree) :
    copyWithMacros ["m"] 5 0 [("x", captured)] [] 0
        (.list [.atom ⟨"+", none, 0⟩,
          .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]) =
      some (.list [.atom ⟨"+", some 0, 0⟩, captured, captured], 0) := by
  rfl



theorem duplicate_hole_output_typed_corresponds
    (environment : TypedHoleEnvironment Γ) (captured : Tree)
    (read : readTyped environment captured = some ⟨.integer, expr⟩) :
    typedCorresponds environment
      (.list [.atom ⟨"+", some 0, 0⟩, captured, captured])
      ((NLisp.TypedExpansion.Expr.app
        (NLisp.TypedExpansion.Expr.app (.builtin .add) expr) expr).erase) := by
  refine ⟨.integer, .app (.app (.builtin .add) expr) expr, ?_, rfl⟩
  simp [readTyped, read]

theorem duplicate_hole_output_typed_corresponds_atOrigin
    (environment : TypedHoleEnvironment Γ) (captured : Tree) (origin : Nat)
    (read : readTyped environment captured = some ⟨.integer, expr⟩) :
    typedCorresponds environment
      (.list [.atom ⟨"+", some origin, 0⟩, captured, captured])
      ((NLisp.TypedExpansion.Expr.app
        (NLisp.TypedExpansion.Expr.app (.builtin .add) expr) expr).erase) := by
  refine ⟨.integer, .app (.app (.builtin .add) expr) expr, ?_, rfl⟩
  simp [readTyped, read]

def duplicate_hole_condition
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (typed : TypedMacroStep Γ arguments result)
    (captured : Tree)
    (typedHole : Σ ty : MacroTy, NLisp.TypedExpansion.Var arguments ty)
    (capturedCorresponds : corresponds captured
      ((typed.substitution typedHole.2).erase)) :
    TypedHoleDuplicationCondition corresponds
      [("x", captured)]
      (.list [.atom ⟨"+", none, 0⟩,
        .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]) typed := by
  refine ⟨"x", captured, typedHole, ?_, ?_, capturedCorresponds⟩
  · rfl
  · change 2 ≤ 2
    omega

def duplicateRule (head : Atom) (left right : Tree) : Tree :=
  .list [.list [.atom head, .atom ⟨"x", none, 1⟩], left, right,
    .list [.atom ⟨"+", none, 0⟩,
      .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]]

def duplicateInput (head : Atom) (captured : Tree) : Tree :=
  .list [.atom head, captured]

def duplicateOutput (captured : Tree) : Tree :=
  .list [.atom ⟨"+", some 0, 0⟩, captured, captured]

/-! The first explicit template grammar for the C/typed bridge.  It is
deliberately small: atoms are either literal syntax or one captured hole,
and lists compose already-supported templates.  `addDup` is the shape used
by the concrete C rule above; the recursive constructors provide the
induction boundary for extending the copy theorem beyond one fixed Tree. -/
inductive SupportedTemplate where
  | literal (atom : Atom)
  | hole (name : String)
  | list (items : List SupportedTemplate)
  | addDup (name : String)

mutual
  def SupportedTemplate.toTree : SupportedTemplate → Tree
    | .literal atom => .atom atom
    | .hole name => .atom ⟨name, none, 0⟩
    | .list items => .list (SupportedTemplate.toTrees items)
    | .addDup name =>
        .list [.atom ⟨"+", none, 0⟩,
          .atom ⟨name, none, 1⟩, .atom ⟨name, none, 2⟩]

  def SupportedTemplate.toTrees : List SupportedTemplate → List Tree
    | [] => []
    | head :: tail => SupportedTemplate.toTree head :: SupportedTemplate.toTrees tail
end

/- Shape relation used when connecting C templates to the typed grammar.
   Hole occurrence tokens are ignored because copying substitutes by name.
   Literal tokens are retained by copying and therefore must agree. -/
mutual
def SupportedTemplate.shapeCorresponds : SupportedTemplate → Tree → Prop
  | .literal atom, .atom candidate =>
      candidate.name = atom.name ∧ candidate.token = atom.token
  | .hole name, .atom candidate => candidate.name = name
  | .list items, .list trees =>
      SupportedTemplate.shapeCorrespondsTrees items trees
  | .addDup name, .list [.atom head, .atom left, .atom right] =>
      head.name = "+" ∧ head.token = 0 ∧
        left.name = name ∧ right.name = name
  | _, _ => False

def SupportedTemplate.shapeCorrespondsTrees : List SupportedTemplate → List Tree → Prop
  | [], [] => True
  | item :: items, tree :: trees =>
      SupportedTemplate.shapeCorresponds item tree ∧
      SupportedTemplate.shapeCorrespondsTrees items trees
  | _, _ => False
end

theorem SupportedTemplate.addDup_shapeCorresponds
    (name : String) (leftToken rightToken : Nat) :
    SupportedTemplate.shapeCorresponds (.addDup name)
      (.list [.atom ⟨"+", none, 0⟩,
        .atom ⟨name, none, leftToken⟩,
        .atom ⟨name, none, rightToken⟩]) := by
  simp [SupportedTemplate.shapeCorresponds]

def SupportedTemplate.neutral (macros : List String) : SupportedTemplate → Prop
  | .literal _ | .hole _ => True
  | .addDup _ => macros.contains "+" = false
  | .list items =>
      CMacroCopy.counterNeutralListHead macros (SupportedTemplate.toTrees items) = true ∧
        ∀ item ∈ items, SupportedTemplate.neutral macros item

theorem supportedTemplate_neutralTree (macros : List String) :
    ∀ (template : SupportedTemplate),
      SupportedTemplate.neutral macros template →
      CMacroCopy.CounterNeutralTree macros (SupportedTemplate.toTree template) := by
  intro template
  refine SupportedTemplate.rec
    (motive_1 := fun template =>
      SupportedTemplate.neutral macros template →
        CMacroCopy.CounterNeutralTree macros (SupportedTemplate.toTree template))
    (motive_2 := fun templates =>
      (∀ item ∈ templates, SupportedTemplate.neutral macros item) →
        CMacroCopy.CounterNeutralTrees macros (SupportedTemplate.toTrees templates))
    ?_ ?_ ?_ ?_ ?_ ?_ template
  · intro atom _
    simpa [SupportedTemplate.toTree] using
      (CMacroCopy.CounterNeutralTree.atom atom)
  · intro name _
    simpa [SupportedTemplate.toTree] using
      (CMacroCopy.CounterNeutralTree.atom ⟨name, none, 0⟩)
  · intro items childrenIH safe
    have safe' : CMacroCopy.counterNeutralListHead macros
          (SupportedTemplate.toTrees items) = true ∧
        ∀ item ∈ items, SupportedTemplate.neutral macros item := by
      simpa [SupportedTemplate.neutral] using safe
    rcases safe' with ⟨headSafe, allSafe⟩
    simpa [SupportedTemplate.toTree] using
      (.list _ headSafe (childrenIH (fun item member => allSafe item member)) :
        CMacroCopy.CounterNeutralTree macros
          (.list (SupportedTemplate.toTrees items)))
  · intro name safe
    have safe' : macros.contains "+" = false := by
      simpa [SupportedTemplate.neutral] using safe
    have headSafe : CMacroCopy.counterNeutralListHead macros
        [.atom ⟨"+", none, 0⟩, .atom ⟨name, none, 1⟩,
          .atom ⟨name, none, 2⟩] = true := by
      simp [CMacroCopy.counterNeutralListHead, safe'] <;> decide
    have child2 : CMacroCopy.CounterNeutralTrees macros
        [.atom ⟨name, none, 2⟩] :=
      .cons _ (.atom _) _ .nil
    have child1 : CMacroCopy.CounterNeutralTrees macros
        [.atom ⟨name, none, 1⟩, .atom ⟨name, none, 2⟩] :=
      .cons _ (.atom _) _ child2
    simpa [SupportedTemplate.toTree] using
      (.list _ headSafe (.cons _ (.atom _) _ child1) :
        CMacroCopy.CounterNeutralTree macros
          (.list [.atom ⟨"+", none, 0⟩,
            .atom ⟨name, none, 1⟩, .atom ⟨name, none, 2⟩]))
  · exact fun _ => .nil
  · intro head tail headIH tailIH allSafe
    simpa [SupportedTemplate.toTrees] using
      (.cons _ (headIH (allSafe head (by simp))) _
        (tailIH (fun item member => allSafe item (by simp [member]))) :
        CMacroCopy.CounterNeutralTrees macros
          (SupportedTemplate.toTree head :: SupportedTemplate.toTrees tail))



mutual
  def supportedCopy (holes : Holes) (origin : Nat) : SupportedTemplate → Option Tree
    | .literal atom => some (.atom { atom with origin := some origin })
    | .hole name => lookup name holes
    | .list items => (.list <$> supportedCopies holes origin items)
    | .addDup name => do
        let captured ← lookup name holes
        return .list [.atom ⟨"+", some origin, 0⟩, captured, captured]

  def supportedCopies (holes : Holes) (origin : Nat) :
      List SupportedTemplate → Option (List Tree)
    | [] => some []
    | head :: tail => do
        let head' ← supportedCopy holes origin head
        let tail' ← supportedCopies holes origin tail
        return head' :: tail'
end

theorem supportedCopy_literal (holes : Holes) (origin : Nat) (atom : Atom) :
    supportedCopy holes origin (.literal atom) =
      some (.atom { atom with origin := some origin }) := by
  simp [supportedCopy]

theorem supportedCopy_hole (holes : Holes) (origin : Nat) (name : String) :
    supportedCopy holes origin (.hole name) = lookup name holes := by
  simp [supportedCopy]

theorem supportedCopy_list (holes : Holes) (origin : Nat)
    (items : List SupportedTemplate) :
    supportedCopy holes origin (.list items) =
      (.list <$> supportedCopies holes origin items) := by
  simp [supportedCopy]

theorem supportedCopy_recursiveAddDup_x
    (holes : Holes) (origin : Nat) (captured : Tree)
    (xIsHole : lookup "x" holes = some captured) :
    supportedCopy holes origin
      (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]) =
        some (.list [.atom ⟨"+", some origin, 0⟩, captured, captured]) := by
  simp [supportedCopy, supportedCopies, xIsHole]

/- Typed output evidence for the integer-expression fragment of generated
   templates. It covers arbitrarily nested binary additions over captured
   typed holes, independent of the number of occurrences of each hole. -/
/- A captured hole can carry any runtime type, including function, list, and
   option types. Keep this small general case independent of the operation
   specific template grammars below. -/
inductive TypedHoleTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → (type : MacroTy) → MacroExpr Γ type → Type where
  | hole (name : String) (captured : Tree) (type : MacroTy)
      (expr : MacroExpr Γ type)
      (lookupHole : lookup name holes = some captured)
      (read : readTyped environment captured = some ⟨type, expr⟩) :
      TypedHoleTemplateEvidence environment holes (.hole name) type expr

noncomputable def classifyTypedHoleTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes)
    (template : SupportedTemplate) :
    Option (Σ type : MacroTy, Σ expr : MacroExpr Γ type,
      TypedHoleTemplateEvidence environment holes template type expr) :=
  match template with
  | .hole name =>
      match hlookup : lookup name holes with
      | none => none
      | some captured =>
        match hread : readTyped environment captured with
        | some ⟨type, expr⟩ =>
            some ⟨type, expr, .hole name captured type expr hlookup hread⟩
        | none => none
  | _ => none

theorem TypedHoleTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedHoleTemplateEvidence environment holes template type expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨type, expr⟩ := by
  cases evidence with
  | hole name captured type expr lookupHole read =>
      exact ⟨captured, by simp [supportedCopy, lookupHole], read⟩

inductive TypedIntegerTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → MacroExpr Γ .integer → Type where
  | hole (name : String) (captured : Tree) (expr : MacroExpr Γ .integer)
      (lookupHole : lookup name holes = some captured)
      (read : readTyped environment captured = some ⟨.integer, expr⟩) :
      TypedIntegerTemplateEvidence environment holes (.hole name) expr
  | add (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .integer)
      (headIsPlus : head.name = "+")
      (leftEvidence : TypedIntegerTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedIntegerTemplateEvidence environment holes right rightExpr) :
      TypedIntegerTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .add) leftExpr) rightExpr)
  | sub (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .integer)
      (headIsSub : head.name = "-")
      (leftEvidence : TypedIntegerTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedIntegerTemplateEvidence environment holes right rightExpr) :
      TypedIntegerTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .sub) leftExpr) rightExpr)
  | mul (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .integer)
      (headIsMul : head.name = "*")
      (leftEvidence : TypedIntegerTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedIntegerTemplateEvidence environment holes right rightExpr) :
      TypedIntegerTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .mul) leftExpr) rightExpr)

noncomputable def classifyTypedIntegerTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    (template : SupportedTemplate) →
      Option (Σ expr : MacroExpr Γ .integer,
        TypedIntegerTemplateEvidence environment holes template expr)
  | .literal _ => none
  | .hole name =>
      match hlookup : lookup name holes with
      | none => none
      | some captured =>
        match hread : readTyped environment captured with
        | some ⟨.integer, expr⟩ =>
            some ⟨expr, .hole name captured expr hlookup hread⟩
        | _ => none
  | .list [.literal head, left, right] =>
      if headIsPlus : head.name = "+" then do
        let leftResult ← classifyTypedIntegerTemplate environment holes left
        let rightResult ← classifyTypedIntegerTemplate environment holes right
        some ⟨.app (.app (.builtin .add) leftResult.1) rightResult.1,
          .add head left right leftResult.1 rightResult.1 headIsPlus
            leftResult.2 rightResult.2⟩
      else if headIsSub : head.name = "-" then do
        let leftResult ← classifyTypedIntegerTemplate environment holes left
        let rightResult ← classifyTypedIntegerTemplate environment holes right
        some ⟨.app (.app (.builtin .sub) leftResult.1) rightResult.1,
          .sub head left right leftResult.1 rightResult.1 headIsSub
            leftResult.2 rightResult.2⟩
      else if headIsMul : head.name = "*" then do
        let leftResult ← classifyTypedIntegerTemplate environment holes left
        let rightResult ← classifyTypedIntegerTemplate environment holes right
        some ⟨.app (.app (.builtin .mul) leftResult.1) rightResult.1,
          .mul head left right leftResult.1 rightResult.1 headIsMul
            leftResult.2 rightResult.2⟩
      else none
  | .list _ => none
  | .addDup _ => none
termination_by template => sizeOf template
decreasing_by all_goals simp_wf <;> omega

inductive TypedBooleanTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → MacroExpr Γ .boolean → Type where
  | hole (name : String) (captured : Tree) (expr : MacroExpr Γ .boolean)
      (lookupHole : lookup name holes = some captured)
      (read : readTyped environment captured = some ⟨.boolean, expr⟩) :
      TypedBooleanTemplateEvidence environment holes (.hole name) expr
  | lt (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .integer)
      (headIsLt : head.name = "<")
      (leftEvidence : TypedIntegerTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedIntegerTemplateEvidence environment holes right rightExpr) :
      TypedBooleanTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .lt) leftExpr) rightExpr)
  | le (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .integer)
      (headIsLe : head.name = "<=")
      (leftEvidence : TypedIntegerTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedIntegerTemplateEvidence environment holes right rightExpr) :
      TypedBooleanTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .le) leftExpr) rightExpr)
  | gt (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .integer)
      (headIsGt : head.name = ">")
      (leftEvidence : TypedIntegerTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedIntegerTemplateEvidence environment holes right rightExpr) :
      TypedBooleanTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .gt) leftExpr) rightExpr)
  | ge (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .integer)
      (headIsGe : head.name = ">=")
      (leftEvidence : TypedIntegerTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedIntegerTemplateEvidence environment holes right rightExpr) :
      TypedBooleanTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .ge) leftExpr) rightExpr)
  | intEq (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .integer)
      (headIsEq : head.name = "integer=")
      (leftEvidence : TypedIntegerTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedIntegerTemplateEvidence environment holes right rightExpr) :
      TypedBooleanTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .intEq) leftExpr) rightExpr)
  | boolEq (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .boolean)
      (headIsEq : head.name = "boolean=")
      (leftEvidence : TypedBooleanTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedBooleanTemplateEvidence environment holes right rightExpr) :
      TypedBooleanTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .boolEq) leftExpr) rightExpr)
  | not (head : Atom) (argument : SupportedTemplate)
      (argumentExpr : MacroExpr Γ .boolean)
      (headIsNot : head.name = "not")
      (argumentEvidence : TypedBooleanTemplateEvidence environment holes
        argument argumentExpr) :
      TypedBooleanTemplateEvidence environment holes
        (.list [.literal head, argument])
        (.app (.builtin .not) argumentExpr)

noncomputable def classifyTypedBooleanTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    (template : SupportedTemplate) →
      Option (Σ expr : MacroExpr Γ .boolean,
        TypedBooleanTemplateEvidence environment holes template expr)
  | .literal _ => none
  | .hole name =>
      match hlookup : lookup name holes with
      | none => none
      | some captured =>
        match hread : readTyped environment captured with
        | some ⟨.boolean, expr⟩ => some ⟨expr, .hole name captured expr hlookup hread⟩
        | _ => none
  | .list [.literal head, argument] =>
      if hnot : head.name = "not" then do
        let result ← classifyTypedBooleanTemplate environment holes argument
        some ⟨.app (.builtin .not) result.1,
          .not head argument result.1 hnot result.2⟩
      else none
  | .list [.literal head, left, right] =>
      if hlt : head.name = "<" then do
        let l ← classifyTypedIntegerTemplate environment holes left
        let r ← classifyTypedIntegerTemplate environment holes right
        some ⟨.app (.app (.builtin .lt) l.1) r.1,
          .lt head left right l.1 r.1 hlt l.2 r.2⟩
      else if hle : head.name = "<=" then do
        let l ← classifyTypedIntegerTemplate environment holes left
        let r ← classifyTypedIntegerTemplate environment holes right
        some ⟨.app (.app (.builtin .le) l.1) r.1,
          .le head left right l.1 r.1 hle l.2 r.2⟩
      else if hgt : head.name = ">" then do
        let l ← classifyTypedIntegerTemplate environment holes left
        let r ← classifyTypedIntegerTemplate environment holes right
        some ⟨.app (.app (.builtin .gt) l.1) r.1,
          .gt head left right l.1 r.1 hgt l.2 r.2⟩
      else if hge : head.name = ">=" then do
        let l ← classifyTypedIntegerTemplate environment holes left
        let r ← classifyTypedIntegerTemplate environment holes right
        some ⟨.app (.app (.builtin .ge) l.1) r.1,
          .ge head left right l.1 r.1 hge l.2 r.2⟩
      else if heq : head.name = "integer=" then do
        let l ← classifyTypedIntegerTemplate environment holes left
        let r ← classifyTypedIntegerTemplate environment holes right
        some ⟨.app (.app (.builtin .intEq) l.1) r.1,
          .intEq head left right l.1 r.1 heq l.2 r.2⟩
      else if heq : head.name = "boolean=" then do
        let l ← classifyTypedBooleanTemplate environment holes left
        let r ← classifyTypedBooleanTemplate environment holes right
        some ⟨.app (.app (.builtin .boolEq) l.1) r.1,
          .boolEq head left right l.1 r.1 heq l.2 r.2⟩
      else none
  | .list _ => none
  | .addDup _ => none
termination_by template => sizeOf template
decreasing_by all_goals simp_wf <;> omega

inductive TypedFloatingTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → MacroExpr Γ .floating → Type where
  | hole (name : String) (captured : Tree) (expr : MacroExpr Γ .floating)
      (lookupHole : lookup name holes = some captured)
      (read : readTyped environment captured = some ⟨.floating, expr⟩) :
      TypedFloatingTemplateEvidence environment holes (.hole name) expr
  | add (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .floating)
      (headIsAdd : head.name = "float+")
      (leftEvidence : TypedFloatingTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedFloatingTemplateEvidence environment holes right rightExpr) :
      TypedFloatingTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .fadd) leftExpr) rightExpr)
  | sub (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .floating)
      (headIsSub : head.name = "float-")
      (leftEvidence : TypedFloatingTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedFloatingTemplateEvidence environment holes right rightExpr) :
      TypedFloatingTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .fsub) leftExpr) rightExpr)
  | mul (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .floating)
      (headIsMul : head.name = "float*")
      (leftEvidence : TypedFloatingTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedFloatingTemplateEvidence environment holes right rightExpr) :
      TypedFloatingTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .fmul) leftExpr) rightExpr)
  | div (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .floating)
      (headIsDiv : head.name = "float/")
      (leftEvidence : TypedFloatingTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedFloatingTemplateEvidence environment holes right rightExpr) :
      TypedFloatingTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .fdiv) leftExpr) rightExpr)
  | toFloat (head : Atom) (argument : SupportedTemplate)
      (argumentExpr : MacroExpr Γ .integer)
      (headIsToFloat : head.name = "to-float")
      (argumentEvidence : TypedIntegerTemplateEvidence environment holes
        argument argumentExpr) :
      TypedFloatingTemplateEvidence environment holes
        (.list [.literal head, argument])
        (.app (.builtin .toFloat) argumentExpr)

noncomputable def classifyTypedFloatingTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    (template : SupportedTemplate) →
      Option (Σ expr : MacroExpr Γ .floating,
        TypedFloatingTemplateEvidence environment holes template expr)
  | .literal _ => none
  | .hole name =>
      match hlookup : lookup name holes with
      | none => none
      | some captured =>
        match hread : readTyped environment captured with
        | some ⟨.floating, expr⟩ => some ⟨expr, .hole name captured expr hlookup hread⟩
        | _ => none
  | .list [.literal head, argument] =>
      if htoFloat : head.name = "to-float" then do
        let result ← classifyTypedIntegerTemplate environment holes argument
        some ⟨.app (.builtin .toFloat) result.1,
          .toFloat head argument result.1 htoFloat result.2⟩
      else none
  | .list [.literal head, left, right] =>
      if hadd : head.name = "float+" then do
        let l ← classifyTypedFloatingTemplate environment holes left
        let r ← classifyTypedFloatingTemplate environment holes right
        some ⟨.app (.app (.builtin .fadd) l.1) r.1,
          .add head left right l.1 r.1 hadd l.2 r.2⟩
      else if hsub : head.name = "float-" then do
        let l ← classifyTypedFloatingTemplate environment holes left
        let r ← classifyTypedFloatingTemplate environment holes right
        some ⟨.app (.app (.builtin .fsub) l.1) r.1,
          .sub head left right l.1 r.1 hsub l.2 r.2⟩
      else if hmul : head.name = "float*" then do
        let l ← classifyTypedFloatingTemplate environment holes left
        let r ← classifyTypedFloatingTemplate environment holes right
        some ⟨.app (.app (.builtin .fmul) l.1) r.1,
          .mul head left right l.1 r.1 hmul l.2 r.2⟩
      else if hdiv : head.name = "float/" then do
        let l ← classifyTypedFloatingTemplate environment holes left
        let r ← classifyTypedFloatingTemplate environment holes right
        some ⟨.app (.app (.builtin .fdiv) l.1) r.1,
          .div head left right l.1 r.1 hdiv l.2 r.2⟩
      else none
  | .list _ => none
  | .addDup _ => none
termination_by template => sizeOf template
decreasing_by all_goals simp_wf <;> omega

inductive TypedStringTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → MacroExpr Γ .string → Type where
  | hole (name : String) (captured : Tree) (expr : MacroExpr Γ .string)
      (lookupHole : lookup name holes = some captured)
      (read : readTyped environment captured = some ⟨.string, expr⟩) :
      TypedStringTemplateEvidence environment holes (.hole name) expr
  | append (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .string)
      (headIsAppend : head.name = "string-append")
      (leftEvidence : TypedStringTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedStringTemplateEvidence environment holes right rightExpr) :
      TypedStringTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .append) leftExpr) rightExpr)

noncomputable def classifyTypedStringTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    (template : SupportedTemplate) →
      Option (Σ expr : MacroExpr Γ .string,
        TypedStringTemplateEvidence environment holes template expr)
  | .literal _ => none
  | .hole name =>
      match hlookup : lookup name holes with
      | none => none
      | some captured =>
        match hread : readTyped environment captured with
        | some ⟨.string, expr⟩ => some ⟨expr, .hole name captured expr hlookup hread⟩
        | _ => none
  | .list [.literal head, left, right] =>
      if happend : head.name = "string-append" then do
        let l ← classifyTypedStringTemplate environment holes left
        let r ← classifyTypedStringTemplate environment holes right
        some ⟨.app (.app (.builtin .append) l.1) r.1,
          .append head left right l.1 r.1 happend l.2 r.2⟩
      else none
  | .list _ => none
  | .addDup _ => none
termination_by template => sizeOf template
decreasing_by all_goals simp_wf <;> omega

inductive TypedStringEqualityTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → MacroExpr Γ .boolean → Type where
  | stringEq (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .string)
      (headIsEq : head.name = "string=")
      (leftEvidence : TypedStringTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedStringTemplateEvidence environment holes right rightExpr) :
      TypedStringEqualityTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .stringEq) leftExpr) rightExpr)

noncomputable def classifyTypedStringEqualityTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    (template : SupportedTemplate) →
      Option (Σ expr : MacroExpr Γ .boolean,
        TypedStringEqualityTemplateEvidence environment holes template expr)
  | .list [.literal head, left, right] =>
      if heq : head.name = "string=" then do
        let l ← classifyTypedStringTemplate environment holes left
        let r ← classifyTypedStringTemplate environment holes right
        some ⟨.app (.app (.builtin .stringEq) l.1) r.1,
          .stringEq head left right l.1 r.1 heq l.2 r.2⟩
      else none
  | _ => none

inductive TypedCharacterTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → MacroExpr Γ .character → Type where
  | hole (name : String) (captured : Tree) (expr : MacroExpr Γ .character)
      (lookupHole : lookup name holes = some captured)
      (read : readTyped environment captured = some ⟨.character, expr⟩) :
      TypedCharacterTemplateEvidence environment holes (.hole name) expr

noncomputable def classifyTypedCharacterTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    (template : SupportedTemplate) →
      Option (Σ expr : MacroExpr Γ .character,
        TypedCharacterTemplateEvidence environment holes template expr)
  | .literal _ => none
  | .hole name =>
      match hlookup : lookup name holes with
      | none => none
      | some captured =>
        match hread : readTyped environment captured with
        | some ⟨.character, expr⟩ => some ⟨expr, .hole name captured expr hlookup hread⟩
        | _ => none
  | .list _ => none
  | .addDup _ => none

inductive TypedCharacterEqualityTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → MacroExpr Γ .boolean → Type where
  | characterEq (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .character)
      (headIsEq : head.name = "character=")
      (leftEvidence : TypedCharacterTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedCharacterTemplateEvidence environment holes right rightExpr) :
      TypedCharacterEqualityTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .charEq) leftExpr) rightExpr)

noncomputable def classifyTypedCharacterEqualityTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    (template : SupportedTemplate) →
      Option (Σ expr : MacroExpr Γ .boolean,
        TypedCharacterEqualityTemplateEvidence environment holes template expr)
  | .list [.literal head, left, right] =>
      if heq : head.name = "character=" then do
        let l ← classifyTypedCharacterTemplate environment holes left
        let r ← classifyTypedCharacterTemplate environment holes right
        some ⟨.app (.app (.builtin .charEq) l.1) r.1,
          .characterEq head left right l.1 r.1 heq l.2 r.2⟩
      else none
  | _ => none

theorem TypedIntegerTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedIntegerTemplateEvidence environment holes template expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨.integer, expr⟩ := by
  induction evidence generalizing origin with
  | hole name captured expr lookupHole read =>
      exact ⟨captured, by simp [supportedCopy, lookupHole], read⟩
  | @add head left right leftExpr rightExpr headIsPlus
      leftEvidence rightEvidence leftIH rightIH =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftIH origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightIH origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsPlus, leftRead, rightRead]
  | @sub head left right leftExpr rightExpr headIsSub
      leftEvidence rightEvidence leftIH rightIH =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftIH origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightIH origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · have notPlus : head.name ≠ "+" := by rw [headIsSub]; decide
        simpa [readTyped, notPlus, headIsSub, leftRead, rightRead]
  | @mul head left right leftExpr rightExpr headIsMul
      leftEvidence rightEvidence leftIH rightIH =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftIH origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightIH origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · have notPlus : head.name ≠ "+" := by rw [headIsMul]; decide
        have notSub : head.name ≠ "-" := by rw [headIsMul]; decide
        simpa [readTyped, notPlus, notSub, headIsMul, leftRead, rightRead]

theorem TypedBooleanTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedBooleanTemplateEvidence environment holes template expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨.boolean, expr⟩ := by
  induction evidence generalizing origin with
  | hole name captured expr lookupHole read =>
      exact ⟨captured, by simp [supportedCopy, lookupHole], read⟩
  | lt head left right leftExpr rightExpr headIsLt leftEvidence rightEvidence =>
      have leftResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped leftEvidence
        origin
      have rightResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped rightEvidence
        origin
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftResult
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightResult
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsLt, leftRead, rightRead]
  | le head left right leftExpr rightExpr headIsLe leftEvidence rightEvidence =>
      have leftResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped leftEvidence
        origin
      have rightResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped rightEvidence
        origin
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftResult
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightResult
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsLe, leftRead, rightRead]
  | gt head left right leftExpr rightExpr headIsGt leftEvidence rightEvidence =>
      have leftResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped leftEvidence
        origin
      have rightResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped rightEvidence
        origin
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftResult
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightResult
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsGt, leftRead, rightRead]
  | ge head left right leftExpr rightExpr headIsGe leftEvidence rightEvidence =>
      have leftResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped leftEvidence
        origin
      have rightResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped rightEvidence
        origin
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftResult
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightResult
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsGe, leftRead, rightRead]
  | intEq head left right leftExpr rightExpr headIsEq leftEvidence rightEvidence =>
      have leftResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped leftEvidence
        origin
      have rightResult := TypedIntegerTemplateEvidence.supportedCopy_readTyped rightEvidence
        origin
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftResult
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightResult
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsEq, leftRead, rightRead]
  | boolEq head left right leftExpr rightExpr headIsEq leftEvidence rightEvidence
      leftIH rightIH =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftIH origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightIH origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsEq, leftRead, rightRead]
  | not head argument argumentExpr headIsNot argumentEvidence ih =>
      obtain ⟨argumentTree, argumentCopy, argumentRead⟩ := ih origin
      refine ⟨.list [.atom { head with origin := some origin }, argumentTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, argumentCopy]
      · simp [readTyped, headIsNot, argumentRead]
theorem TypedFloatingTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedFloatingTemplateEvidence environment holes template expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨.floating, expr⟩ := by
  induction evidence generalizing origin with
  | hole name captured expr lookupHole read =>
      exact ⟨captured, by simp [supportedCopy, lookupHole], read⟩
  | toFloat head argument argumentExpr headIsToFloat argumentEvidence =>
      obtain ⟨argumentTree, argumentCopy, argumentRead⟩ :=
        TypedIntegerTemplateEvidence.supportedCopy_readTyped argumentEvidence origin
      refine ⟨.list [.atom { head with origin := some origin }, argumentTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, argumentCopy]
      · simp [readTyped, headIsToFloat, argumentRead] <;> decide
  | add head left right leftExpr rightExpr headIsAdd leftEvidence rightEvidence
      leftIH rightIH =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftIH origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightIH origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsAdd, leftRead, rightRead]
  | sub head left right leftExpr rightExpr headIsSub leftEvidence rightEvidence
      leftIH rightIH =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftIH origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightIH origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsSub, leftRead, rightRead]
  | mul head left right leftExpr rightExpr headIsMul leftEvidence rightEvidence
      leftIH rightIH =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftIH origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightIH origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsMul, leftRead, rightRead]
  | div head left right leftExpr rightExpr headIsDiv leftEvidence rightEvidence
      leftIH rightIH =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftIH origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightIH origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsDiv, leftRead, rightRead]

inductive TypedFloatingEqualityTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → MacroExpr Γ .boolean → Type where
  | floatEq (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .floating)
      (headIsEq : head.name = "float=")
      (leftEvidence : TypedFloatingTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedFloatingTemplateEvidence environment holes right rightExpr) :
      TypedFloatingEqualityTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .floatEq) leftExpr) rightExpr)

noncomputable def classifyTypedFloatingEqualityTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    (template : SupportedTemplate) →
      Option (Σ expr : MacroExpr Γ .boolean,
        TypedFloatingEqualityTemplateEvidence environment holes template expr)
  | .list [.literal head, left, right] =>
      if heq : head.name = "float=" then do
        let l ← classifyTypedFloatingTemplate environment holes left
        let r ← classifyTypedFloatingTemplate environment holes right
        some ⟨.app (.app (.builtin .floatEq) l.1) r.1,
          .floatEq head left right l.1 r.1 heq l.2 r.2⟩
      else none
  | _ => none

theorem TypedFloatingEqualityTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedFloatingEqualityTemplateEvidence environment holes template expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨.boolean, expr⟩ := by
  cases evidence with
  | floatEq head left right leftExpr rightExpr headIsEq leftEvidence rightEvidence =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped leftEvidence origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped rightEvidence origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsEq, leftRead, rightRead]

inductive TypedFloatingOrderTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    SupportedTemplate → MacroExpr Γ .boolean → Type where
  | lt (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .floating)
      (headIsLt : head.name = "float<")
      (leftEvidence : TypedFloatingTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedFloatingTemplateEvidence environment holes right rightExpr) :
      TypedFloatingOrderTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .flt) leftExpr) rightExpr)
  | le (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .floating)
      (headIsLe : head.name = "float<=")
      (leftEvidence : TypedFloatingTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedFloatingTemplateEvidence environment holes right rightExpr) :
      TypedFloatingOrderTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .fle) leftExpr) rightExpr)
  | gt (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .floating)
      (headIsGt : head.name = "float>")
      (leftEvidence : TypedFloatingTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedFloatingTemplateEvidence environment holes right rightExpr) :
      TypedFloatingOrderTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .fgt) leftExpr) rightExpr)
  | ge (head : Atom) (left right : SupportedTemplate)
      (leftExpr rightExpr : MacroExpr Γ .floating)
      (headIsGe : head.name = "float>=")
      (leftEvidence : TypedFloatingTemplateEvidence environment holes left leftExpr)
      (rightEvidence : TypedFloatingTemplateEvidence environment holes right rightExpr) :
      TypedFloatingOrderTemplateEvidence environment holes
        (.list [.literal head, left, right])
        (.app (.app (.builtin .fge) leftExpr) rightExpr)

noncomputable def classifyTypedFloatingOrderTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes) :
    (template : SupportedTemplate) →
      Option (Σ expr : MacroExpr Γ .boolean,
        TypedFloatingOrderTemplateEvidence environment holes template expr)
  | .list [.literal head, left, right] =>
      if hlt : head.name = "float<" then do
        let l ← classifyTypedFloatingTemplate environment holes left
        let r ← classifyTypedFloatingTemplate environment holes right
        some ⟨.app (.app (.builtin .flt) l.1) r.1,
          .lt head left right l.1 r.1 hlt l.2 r.2⟩
      else if hle : head.name = "float<=" then do
        let l ← classifyTypedFloatingTemplate environment holes left
        let r ← classifyTypedFloatingTemplate environment holes right
        some ⟨.app (.app (.builtin .fle) l.1) r.1,
          .le head left right l.1 r.1 hle l.2 r.2⟩
      else if hgt : head.name = "float>" then do
        let l ← classifyTypedFloatingTemplate environment holes left
        let r ← classifyTypedFloatingTemplate environment holes right
        some ⟨.app (.app (.builtin .fgt) l.1) r.1,
          .gt head left right l.1 r.1 hgt l.2 r.2⟩
      else if hge : head.name = "float>=" then do
        let l ← classifyTypedFloatingTemplate environment holes left
        let r ← classifyTypedFloatingTemplate environment holes right
        some ⟨.app (.app (.builtin .fge) l.1) r.1,
          .ge head left right l.1 r.1 hge l.2 r.2⟩
      else none
  | _ => none

theorem TypedFloatingOrderTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedFloatingOrderTemplateEvidence environment holes template expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨.boolean, expr⟩ := by
  cases evidence with
  | lt head left right leftExpr rightExpr headIsLt leftEvidence rightEvidence =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped leftEvidence origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped rightEvidence origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsLt, leftRead, rightRead]
  | le head left right leftExpr rightExpr headIsLe leftEvidence rightEvidence =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped leftEvidence origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped rightEvidence origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsLe, leftRead, rightRead]
  | gt head left right leftExpr rightExpr headIsGt leftEvidence rightEvidence =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped leftEvidence origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped rightEvidence origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsGt, leftRead, rightRead]
  | ge head left right leftExpr rightExpr headIsGe leftEvidence rightEvidence =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped leftEvidence origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ :=
        TypedFloatingTemplateEvidence.supportedCopy_readTyped rightEvidence origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsGe, leftRead, rightRead]

theorem TypedStringTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedStringTemplateEvidence environment holes template expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨.string, expr⟩ := by
  induction evidence generalizing origin with
  | hole name captured expr lookupHole read =>
      exact ⟨captured, by simp [supportedCopy, lookupHole], read⟩
  | append head left right leftExpr rightExpr headIsAppend leftEvidence rightEvidence
      leftIH rightIH =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ := leftIH origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ := rightIH origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsAppend, leftRead, rightRead]

theorem TypedStringEqualityTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedStringEqualityTemplateEvidence environment holes template expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨.boolean, expr⟩ := by
  cases evidence with
  | stringEq head left right leftExpr rightExpr headIsEq leftEvidence rightEvidence =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ :=
        TypedStringTemplateEvidence.supportedCopy_readTyped leftEvidence origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ :=
        TypedStringTemplateEvidence.supportedCopy_readTyped rightEvidence origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsEq, leftRead, rightRead]

theorem TypedCharacterTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedCharacterTemplateEvidence environment holes template expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨.character, expr⟩ := by
  cases evidence with
  | hole name captured expr lookupHole read =>
      exact ⟨captured, by simp [supportedCopy, lookupHole], read⟩

theorem TypedCharacterEqualityTemplateEvidence.supportedCopy_readTyped
    (evidence : TypedCharacterEqualityTemplateEvidence environment holes template expr)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some ⟨.boolean, expr⟩ := by
  cases evidence with
  | characterEq head left right leftExpr rightExpr headIsEq leftEvidence rightEvidence =>
      obtain ⟨leftTree, leftCopy, leftRead⟩ :=
        TypedCharacterTemplateEvidence.supportedCopy_readTyped leftEvidence origin
      obtain ⟨rightTree, rightCopy, rightRead⟩ :=
        TypedCharacterTemplateEvidence.supportedCopy_readTyped rightEvidence origin
      refine ⟨.list [.atom { head with origin := some origin }, leftTree, rightTree], ?_, ?_⟩
      · simp [supportedCopy, supportedCopies, leftCopy, rightCopy]
      · simp [readTyped, headIsEq, leftRead, rightRead]

/- A single generated result type packages the typed output grammars above.
   Keeping the expression existentially indexed by its runtime type lets the
   dispatcher select a grammar without asking callers to choose one first. -/
inductive GeneratedTypedTemplateEvidence
    (environment : TypedHoleEnvironment Γ) (holes : Holes)
    (template : SupportedTemplate) : (Σ type, MacroExpr Γ type) → Type where
  | hole (type : MacroTy) (expr : MacroExpr Γ type)
      (evidence : TypedHoleTemplateEvidence environment holes template type expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨type, expr⟩
  | integer (expr : MacroExpr Γ .integer)
      (evidence : TypedIntegerTemplateEvidence environment holes template expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨.integer, expr⟩
  | boolean (expr : MacroExpr Γ .boolean)
      (evidence : TypedBooleanTemplateEvidence environment holes template expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨.boolean, expr⟩
  | floating (expr : MacroExpr Γ .floating)
      (evidence : TypedFloatingTemplateEvidence environment holes template expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨.floating, expr⟩
  | string (expr : MacroExpr Γ .string)
      (evidence : TypedStringTemplateEvidence environment holes template expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨.string, expr⟩
  | character (expr : MacroExpr Γ .character)
      (evidence : TypedCharacterTemplateEvidence environment holes template expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨.character, expr⟩
  | stringEquality (expr : MacroExpr Γ .boolean)
      (evidence : TypedStringEqualityTemplateEvidence environment holes template expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨.boolean, expr⟩
  | characterEquality (expr : MacroExpr Γ .boolean)
      (evidence : TypedCharacterEqualityTemplateEvidence environment holes template expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨.boolean, expr⟩
  | floatingEquality (expr : MacroExpr Γ .boolean)
      (evidence : TypedFloatingEqualityTemplateEvidence environment holes template expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨.boolean, expr⟩
  | floatingOrder (expr : MacroExpr Γ .boolean)
      (evidence : TypedFloatingOrderTemplateEvidence environment holes template expr) :
      GeneratedTypedTemplateEvidence environment holes template ⟨.boolean, expr⟩

/-- A typed output generated directly from `supportedCopy`, without selecting a
    hand-written typed-template grammar. Any copied template accepted by the
    general output reader can use this certificate. -/
abbrev GeneratedTypedCopyOutput (environment : TypedHoleEnvironment Γ)
    (holes : Holes) (template : SupportedTemplate) (origin : Nat) :=
  Σ outputTree : Tree, Σ type : MacroTy, MacroExpr Γ type

def classifyGeneratedTypedCopyOutput
    (environment : TypedHoleEnvironment Γ) (holes : Holes)
    (template : SupportedTemplate) (origin : Nat) :
    Option (GeneratedTypedCopyOutput environment holes template origin) := do
  let outputTree ← supportedCopy holes origin template
  let ⟨type, expr⟩ ← readTypedOutput environment outputTree
  return ⟨outputTree, type, expr⟩

theorem classifyGeneratedTypedCopyOutput_spec
    (environment : TypedHoleEnvironment Γ) (holes : Holes)
    (template : SupportedTemplate) (origin : Nat)
    (outputTree : Tree) (type : MacroTy) (expr : MacroExpr Γ type)
    (classified : classifyGeneratedTypedCopyOutput environment holes template origin =
      some ⟨outputTree, type, expr⟩) :
    supportedCopy holes origin template = some outputTree ∧
      readTypedOutput environment outputTree = some ⟨type, expr⟩ := by
  unfold classifyGeneratedTypedCopyOutput at classified
  cases copyResult : supportedCopy holes origin template with
  | none => simp [copyResult] at classified
  | some copiedTree =>
      cases readResult : readTypedOutput environment copiedTree with
      | none => simp [copyResult, readResult] at classified
      | some copiedExpr =>
          simp [copyResult, readResult] at classified
          cases classified
          exact ⟨rfl, readResult⟩

/-- Try every generated typed output grammar in a fixed order. This removes
    per-template manual dispatch from callers; failure means that the template
    lies outside the typed fragment represented by these evidence families. -/
noncomputable def classifyGeneratedTypedTemplate
    (environment : TypedHoleEnvironment Γ) (holes : Holes)
    (template : SupportedTemplate) :
    Option (Σ result : Σ type, MacroExpr Γ type,
      GeneratedTypedTemplateEvidence environment holes template result) :=
  (classifyTypedHoleTemplate environment holes template).map
      (fun result => ⟨⟨result.1, result.2.1⟩, .hole result.1 result.2.1 result.2.2⟩) <|>
  (classifyTypedIntegerTemplate environment holes template).map
      (fun result => ⟨⟨.integer, result.1⟩, .integer result.1 result.2⟩) <|>
  (classifyTypedBooleanTemplate environment holes template).map
      (fun result => ⟨⟨.boolean, result.1⟩, .boolean result.1 result.2⟩) <|>
  (classifyTypedFloatingTemplate environment holes template).map
      (fun result => ⟨⟨.floating, result.1⟩, .floating result.1 result.2⟩) <|>
  (classifyTypedStringTemplate environment holes template).map
      (fun result => ⟨⟨.string, result.1⟩, .string result.1 result.2⟩) <|>
  (classifyTypedCharacterTemplate environment holes template).map
      (fun result => ⟨⟨.character, result.1⟩, .character result.1 result.2⟩) <|>
  (classifyTypedStringEqualityTemplate environment holes template).map
      (fun result => ⟨⟨.boolean, result.1⟩, .stringEquality result.1 result.2⟩) <|>
  (classifyTypedCharacterEqualityTemplate environment holes template).map
      (fun result => ⟨⟨.boolean, result.1⟩, .characterEquality result.1 result.2⟩) <|>
  (classifyTypedFloatingEqualityTemplate environment holes template).map
      (fun result => ⟨⟨.boolean, result.1⟩, .floatingEquality result.1 result.2⟩) <|>
  (classifyTypedFloatingOrderTemplate environment holes template).map
      (fun result => ⟨⟨.boolean, result.1⟩, .floatingOrder result.1 result.2⟩)

theorem GeneratedTypedTemplateEvidence.supportedCopy_readTyped
    (evidence : GeneratedTypedTemplateEvidence environment holes template result)
    (origin : Nat) :
    ∃ outputTree,
      supportedCopy holes origin template = some outputTree ∧
      readTyped environment outputTree = some result := by
  cases evidence with
  | hole type expr evidence =>
      exact TypedHoleTemplateEvidence.supportedCopy_readTyped evidence origin
  | integer expr evidence =>
      exact TypedIntegerTemplateEvidence.supportedCopy_readTyped evidence origin
  | boolean expr evidence =>
      exact TypedBooleanTemplateEvidence.supportedCopy_readTyped evidence origin
  | floating expr evidence =>
      exact TypedFloatingTemplateEvidence.supportedCopy_readTyped evidence origin
  | string expr evidence =>
      exact TypedStringTemplateEvidence.supportedCopy_readTyped evidence origin
  | character expr evidence =>
      exact TypedCharacterTemplateEvidence.supportedCopy_readTyped evidence origin
  | stringEquality expr evidence =>
      exact TypedStringEqualityTemplateEvidence.supportedCopy_readTyped evidence origin
  | characterEquality expr evidence =>
      exact TypedCharacterEqualityTemplateEvidence.supportedCopy_readTyped evidence origin
  | floatingEquality expr evidence =>
      exact TypedFloatingEqualityTemplateEvidence.supportedCopy_readTyped evidence origin
  | floatingOrder expr evidence =>
      exact TypedFloatingOrderTemplateEvidence.supportedCopy_readTyped evidence origin

theorem supportedCopies_cons (holes : Holes) (origin : Nat)
    (head : SupportedTemplate) (tail : List SupportedTemplate) :
    supportedCopies holes origin (head :: tail) = do
      let head' ← supportedCopy holes origin head
      let tail' ← supportedCopies holes origin tail
      return head' :: tail' := by
  simp [supportedCopies]

theorem supportedCopies_append (holes : Holes) (origin : Nat)
    (left right : List SupportedTemplate) :
    supportedCopies holes origin (left ++ right) = do
      let left' ← supportedCopies holes origin left
      let right' ← supportedCopies holes origin right
      return left' ++ right' := by
  induction left with
  | nil => simp [supportedCopies]
  | cons head tail ih =>
      simp only [List.cons_append, supportedCopies]
      rw [ih]
      cases hhead : supportedCopy holes origin head <;>
        cases htail : supportedCopies holes origin tail <;>
        cases hright : supportedCopies holes origin right <;>
        simp [hhead, htail, hright]

theorem copySupportedTemplates_cons_parts_succ
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (head : SupportedTemplate)
    (tail : List SupportedTemplate) (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros (fuel + 1) origin holes renames fresh
      (SupportedTemplate.toTrees (head :: tail)) = some (copied, final)) :
    ∃ copiedHead copiedTail middle,
      copyWithMacros macros fuel origin holes renames fresh
          (SupportedTemplate.toTree head) = some (copiedHead, middle) ∧
      copyManyWithMacros macros fuel origin holes renames middle
          (SupportedTemplate.toTrees tail) = some (copiedTail, final) ∧
      copied = copiedHead :: copiedTail := by
  obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, outputEq⟩ :=
    copyManyWithMacros_cons_parts_succ macros fuel origin holes renames fresh
      (SupportedTemplate.toTree head) (SupportedTemplate.toTrees tail) copied final
      (by simpa [SupportedTemplate.toTrees] using accepted)
  refine ⟨copiedHead, copiedTail, middle, ?_, ?_, outputEq⟩
  · simpa [copyWithMacros] using headCopy
  · simpa [SupportedTemplate.toTrees] using tailCopy

def TemplateCopyCorresponds (macros : List String) (fuel origin : Nat)
    (holes : Holes) (renames : Renames) (fresh : Nat)
    (template : SupportedTemplate) : Prop :=
  ∀ (copied : Tree) (final : Nat),
    copyWithMacros macros fuel origin holes renames fresh
        (SupportedTemplate.toTree template) = some (copied, final) →
      supportedCopy holes origin template = some copied

theorem output_corresponds_of_template_copy
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (template : SupportedTemplate)
    (typed : TypedMacroStep Γ arguments result)
    (outputTree : Tree)
    (typedOutputCorresponds : corresponds outputTree typed.output.erase)
    (typedOutputTree : supportedCopy holes origin template =
      some outputTree)
    (copied : Tree) (final : Nat)
    (certificate : TemplateCopyCorresponds macros fuel origin holes renames fresh
      template)
    (accepted : copyWithMacros macros fuel origin holes renames fresh
      (SupportedTemplate.toTree template) = some (copied, final)) :
    corresponds copied typed.output.erase := by
  have copiedByCertificate := certificate copied final accepted
  rw [typedOutputTree] at copiedByCertificate
  cases copiedByCertificate
  exact typedOutputCorresponds

def CTypedStep.ofRoot_withTemplateCertificate
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (templateShape : root.template = SupportedTemplate.toTree template)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputTree : Tree)
    (typedOutputCorresponds : corresponds outputTree typed.output.erase)
    (typedOutputTree : supportedCopy root.holes root.origin template =
      some outputTree)
    (certificate : TemplateCopyCorresponds (macroNames ruleSet) fuel
      root.origin root.holes [] fresh template)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  apply CTypedStep.ofRootWithScopeBoundary ruleSet corresponds source target arguments result
    fuel fresh input output final root typed
  · apply output_corresponds_of_template_copy corresponds (macroNames ruleSet)
      fuel root.origin root.holes [] fresh template typed outputTree
      typedOutputCorresponds typedOutputTree output final certificate
    simpa [templateShape] using root.copied
  · exact duplicatedHole
  · exact (.freshBinder freshBinder)

/-- Construct a typed step directly from recursive syntactic evidence for the
    matched template. The copy certificate is generated at the root's actual
    fuel, origin, holes, and fresh counter. -/
def TemplateCopiesCorresponds (macros : List String) (fuel origin : Nat)
    (holes : Holes) (renames : Renames) (fresh : Nat)
    (templates : List SupportedTemplate) : Prop :=
  ∀ (copied : List Tree) (final : Nat),
    copyManyWithMacros macros fuel origin holes renames fresh
        (SupportedTemplate.toTrees templates) = some (copied, final) →
      supportedCopies holes origin templates = some copied

theorem templateCopyCorresponds_hole_singleton
    (macros : List String) (origin fresh : Nat) (name : String)
    (captured : Tree) :
    TemplateCopyCorresponds macros 1 origin [(name, captured)] [] fresh
      (.hole name) := by
  intro copied final accepted
  have copiedHole :
      copyWithMacros macros 1 origin [(name, captured)] [] fresh
        (.atom ⟨name, none, 0⟩) = some (captured, fresh) := by
    simpa [copyWithMacros] using
      (CMacroCopy.hole_keeps_argument (origin := origin) (fresh := fresh)
        name captured ⟨name, none, 0⟩ rfl)
  simp only [SupportedTemplate.toTree] at accepted
  change copyWithMacros macros 1 origin [(name, captured)] [] fresh
      (.atom ⟨name, none, 0⟩) = some (copied, final) at accepted
  rw [copiedHole] at accepted
  cases accepted
  simp [supportedCopy, lookup]

theorem templateCopyCorresponds_hole
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (name : String) (captured : Tree)
    (lookupHole : lookup name holes = some captured)
    (noRenames : renames = []) :
    TemplateCopyCorresponds macros (fuel + 1) origin holes renames fresh
      (.hole name) := by
  intro copied final accepted
  subst renames
  simp only [SupportedTemplate.toTree] at accepted
  simp [copyWithMacros, operations, lookupHole] at accepted
  rcases accepted with ⟨rfl, rfl⟩
  simp [supportedCopy, lookupHole]

theorem templateCopyCorresponds_literal
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (atom : Atom)
    (notHole : (lookup atom.name holes).isNone = true)
    (noRenames : renames = []) :
    TemplateCopyCorresponds macros (fuel + 1) origin holes renames fresh
      (.literal atom) := by
  intro copied final accepted
  subst renames
  simp only [SupportedTemplate.toTree] at accepted
  change copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.atom atom) = some (copied, final) at accepted
  have literal := copyWithMacros_literal_corresponds macros fuel origin
    holes fresh atom notHole copied final accepted
  rcases literal with ⟨rfl, rfl⟩
  simp [supportedCopy]

theorem templateCopyCorresponds_addDup_singleton (name : String) (captured : Tree)
    (nameIsX : name = "x") :
    TemplateCopyCorresponds [] 5 0 [(name, captured)] [] 0
      (.addDup name) := by
  intro copied final accepted
  subst name
  simp only [SupportedTemplate.toTree] at accepted
  have duplicate := copyWithMacros_duplicate_hole captured
  rw [duplicate] at accepted
  cases accepted
  simp [supportedCopy, lookup]

theorem templateCopyCorresponds_addDup_counters (origin fresh : Nat) (captured : Tree) :
    TemplateCopyCorresponds [] 5 origin [("x", captured)] [] fresh (.addDup "x") := by
  intro copied final accepted
  simp only [SupportedTemplate.toTree] at accepted
  rw [copyWithMacros_duplicate_hole_counters origin fresh captured] at accepted
  cases accepted
  simp [supportedCopy, lookup]

/-- Successor-fuel list composition threads the exact intermediate counter
    between the head and tail copy certificates. -/
theorem templateCopiesCorresponds_cons_succ
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (head : SupportedTemplate)
    (tail : List SupportedTemplate)
    (headSpec : TemplateCopyCorresponds macros fuel origin holes
      renames fresh head)
    (tailSpec : ∀ middle : Nat,
      TemplateCopiesCorresponds macros fuel origin holes renames middle tail) :
    TemplateCopiesCorresponds macros (fuel + 1) origin holes renames fresh
      (head :: tail) := by
  intro copied final accepted
  obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, outputEq⟩ :=
    copySupportedTemplates_cons_parts_succ macros fuel origin holes renames fresh
      head tail copied final accepted
  have headCorresponds := headSpec copiedHead middle headCopy
  have tailCorresponds := tailSpec middle copiedTail final tailCopy
  simp only [supportedCopies] at headCorresponds tailCorresponds ⊢
  rw [headCorresponds, tailCorresponds]
  simp [outputEq]

/- Successor-indexed certificate for generated template lists. Each level
   exposes the exact child fuel used by `copyManyWithMacros`; recursive
   siblings retain the current rename environment and receive the fresh
   counter produced by the preceding sibling. -/
def TemplateListCertificateSucc (macros : List String) (fuel origin : Nat)
    (holes : Holes) (renames : Renames) (fresh : Nat) :
    List SupportedTemplate → Prop
  | [] => True
  | head :: tail =>
      TemplateCopyCorresponds macros (fuel + tail.length) origin holes renames fresh head ∧
      ∀ middle : Nat,
        TemplateListCertificateSucc macros fuel origin holes renames middle tail

theorem templateCopiesCorresponds_of_succCertificate
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (templates : List SupportedTemplate)
    (fuelPositive : 1 ≤ fuel)
    (certificate : TemplateListCertificateSucc macros fuel origin holes renames fresh
      templates) :
    TemplateCopiesCorresponds macros (fuel + templates.length) origin holes
      renames fresh templates := by
  induction templates generalizing fuel fresh with
  | nil =>
      intro copied final accepted
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [copyManyWithMacros, operations] at accepted
          rcases accepted with ⟨rfl, rfl⟩
          simp [supportedCopies]
  | cons head tail ih =>
      rcases certificate with ⟨headCertificate, tailCertificate⟩
      intro copied final accepted
      have accepted' : copyManyWithMacros macros
          ((fuel + tail.length) + 1) origin holes renames fresh
          (SupportedTemplate.toTrees (head :: tail)) = some (copied, final) := by
        simpa [List.length, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using accepted
      obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, outputEq⟩ :=
        copySupportedTemplates_cons_parts_succ macros (fuel + tail.length) origin holes
          renames fresh head tail copied final accepted'
      have headCorresponds := headCertificate copiedHead middle headCopy
      have tailCertificate' := tailCertificate middle
      have tailCorresponds := ih (fuel := fuel) (fresh := middle)
        fuelPositive tailCertificate'
        copiedTail final (by
          simpa [List.length] using tailCopy)
      simp only [supportedCopies] at headCorresponds tailCorresponds ⊢
      rw [headCorresponds, tailCorresponds]
      simp [outputEq]

theorem templateListCertificateSucc_of_specs
    (macros : List String) (origin : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (templates : List SupportedTemplate)
    (spec : ∀ item ∈ templates, ∀ fuel fresh,
      TemplateCopyCorresponds macros fuel origin holes renames fresh item) :
    TemplateListCertificateSucc macros 1 origin holes renames fresh templates := by
  induction templates generalizing fresh with
  | nil => trivial
  | cons head tail ih =>
      refine ⟨spec head (by simp) (1 + tail.length) fresh, ?_⟩
      intro middle
      apply ih (fresh := middle)
      intro item member fuel nextFresh
      exact spec item (by simp [member]) fuel nextFresh

theorem templateListCertificateSucc_of_specs_of_fuelBound
    (macros : List String) (origin : Nat) (holes : Holes) (renames : Renames)
    (fuel fresh : Nat) (templates : List SupportedTemplate)
    (enoughFuel : 1 ≤ fuel)
    (spec : ∀ item ∈ templates, ∀ childFuel fresh,
      TemplateCopyCorresponds macros childFuel origin holes renames fresh item) :
    TemplateListCertificateSucc macros fuel origin holes renames fresh templates := by
  induction templates generalizing fuel fresh with
  | nil => trivial
  | cons head tail ih =>
      cases fuel with
      | zero => omega
      | succ childFuel =>
          refine ⟨spec head (by simp) (childFuel + 1 + tail.length) fresh, ?_⟩
          intro middle
          exact ih (fuel := childFuel + 1) (fresh := middle) (by omega)
            (by
              intro item member itemFuel nextFresh
              exact spec item (by simp [member]) itemFuel nextFresh)

/-- Successor-indexed certificate generation only needs copy specifications at
    positive child fuel. The additive base fuel is explicit, so callers do not
    need to recover it by subtracting the list length from a total budget. -/
theorem templateListCertificateSucc_of_positiveFuelSpecs
    (macros : List String) (origin : Nat) (holes : Holes) (renames : Renames)
    (baseFuel fresh : Nat) (templates : List SupportedTemplate)
    (baseFuelPositive : 1 ≤ baseFuel)
    (spec : ∀ item ∈ templates, ∀ childFuel fresh,
      1 ≤ childFuel →
        TemplateCopyCorresponds macros childFuel origin holes renames fresh item) :
    TemplateListCertificateSucc macros baseFuel origin holes renames fresh templates := by
  induction templates generalizing fresh with
  | nil => trivial
  | cons head tail ih =>
      refine ⟨spec head (by simp) (baseFuel + tail.length) fresh (by omega), ?_⟩
      intro middle
      apply ih (fresh := middle)
      intro item member childFuel nextFresh childFuelPositive
      exact spec item (by simp [member]) childFuel nextFresh childFuelPositive

def TemplateListCertificate (macros : List String) (fuel origin : Nat)
    (holes : Holes) (renames : Renames) (fresh : Nat) :
    List SupportedTemplate → Prop
  | [] => True
  | head :: tail =>
      match fuel with
      | 0 =>
          TemplateCopyCorresponds macros 0 origin holes renames fresh head ∧
          ∀ middle : Nat,
            TemplateListCertificate macros 0 origin holes renames middle tail
      | Nat.succ childFuel =>
          TemplateCopyCorresponds macros childFuel origin holes renames fresh head ∧
          ∀ middle : Nat,
            TemplateListCertificate macros childFuel origin holes renames middle tail

theorem templateListCertificate_of_succCertificate
    (macros : List String) (base origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (templates : List SupportedTemplate)
    (certificate : TemplateListCertificateSucc macros base origin holes renames fresh
      templates) :
    TemplateListCertificate macros (base + templates.length) origin holes renames fresh
      templates := by
  induction templates generalizing base fresh with
  | nil => trivial
  | cons head tail ih =>
      rcases certificate with ⟨headCertificate, tailCertificate⟩
      simp only [TemplateListCertificate, List.length_cons, Nat.add_succ]
      exact ⟨headCertificate, fun middle => ih (base := base) (fresh := middle)
        (tailCertificate middle)⟩

theorem templateCopiesCorresponds_of_certificate
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (templates : List SupportedTemplate)
    (certificate : TemplateListCertificate macros fuel origin holes renames fresh
      templates) :
    TemplateCopiesCorresponds macros fuel origin holes renames fresh templates := by
  induction templates generalizing fuel fresh with
  | nil =>
      intro copied final accepted
      cases fuel with
      | zero => simp [copyManyWithMacros, operations] at accepted
      | succ fuel =>
          simp only [copyManyWithMacros, operations] at accepted
          cases accepted
          rfl
  | cons head tail ih =>
      cases fuel with
      | zero =>
          intro copied final accepted
          simp [copyManyWithMacros, operations] at accepted
      | succ childFuel =>
          rcases certificate with ⟨headCertificate, tailCertificate⟩
          have headSpec : TemplateCopyCorresponds macros childFuel origin holes
              renames fresh head := headCertificate
          exact templateCopiesCorresponds_cons_succ macros childFuel origin holes
            renames fresh head tail headSpec (fun middle =>
              ih (fuel := childFuel) (fresh := middle) (tailCertificate middle))

theorem templateListCertificate_of_specs
    (macros : List String) (origin : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (templates : List SupportedTemplate)
    (spec : ∀ item ∈ templates, ∀ fuel : Nat,
      ∀ fresh : Nat,
        TemplateCopyCorresponds macros fuel origin holes renames fresh item) :
    TemplateListCertificate macros (templates.length + 1) origin holes renames fresh
      templates := by
  have successorCertificate := templateListCertificateSucc_of_specs
    macros origin holes renames fresh templates spec
  have converted := templateListCertificate_of_succCertificate macros 1 origin holes
    renames fresh templates successorCertificate
  simpa [Nat.add_comm] using converted

/-- Generate a list copy certificate at any fuel above the structural list
    bound. This is the symbolic-fuel form of
    `templateListCertificate_of_specs`. -/
theorem templateListCertificate_of_specs_of_fuelBound
    (macros : List String) (origin : Nat) (holes : Holes) (renames : Renames)
    (fuel fresh : Nat) (templates : List SupportedTemplate)
    (enoughFuel : templates.length + 1 ≤ fuel)
    (spec : ∀ item ∈ templates, ∀ fuel : Nat,
      ∀ fresh : Nat,
        TemplateCopyCorresponds macros fuel origin holes renames fresh item) :
    TemplateListCertificate macros fuel origin holes renames fresh templates := by
  have basePositive : 1 ≤ fuel - templates.length := by omega
  have fuelEq : fuel - templates.length + templates.length = fuel := by omega
  have successorCertificate := templateListCertificateSucc_of_specs_of_fuelBound
    macros origin holes renames (fuel - templates.length) fresh templates basePositive spec
  have converted := templateListCertificate_of_succCertificate macros
    (fuel - templates.length) origin holes renames fresh templates successorCertificate
  rw [fuelEq] at converted
  exact converted

def SupportedTemplateCopySpecEmptyRenames (macros : List String) (holes : Holes)
    (template : SupportedTemplate) : Prop :=
  ∀ (fuel origin fresh : Nat),
    TemplateCopyCorresponds macros fuel origin holes [] fresh template

theorem supportedTemplateCopySpec_literal
    (macros : List String) (holes : Holes) (atom : Atom)
    (notHole : (lookup atom.name holes).isNone = true) :
    SupportedTemplateCopySpecEmptyRenames macros holes (.literal atom) := by
  intro fuel origin fresh
  cases fuel with
  | zero =>
      intro copied final accepted
      simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      exact templateCopyCorresponds_literal macros fuel origin holes [] fresh atom
        notHole rfl

theorem supportedTemplateCopySpec_hole
    (macros : List String) (holes : Holes) (name : String) (captured : Tree)
    (lookupHole : lookup name holes = some captured) :
    SupportedTemplateCopySpecEmptyRenames macros holes (.hole name) := by
  intro fuel origin fresh
  cases fuel with
  | zero =>
      intro copied final accepted
      simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      exact templateCopyCorresponds_hole macros fuel origin holes [] fresh name
        captured lookupHole rfl

/-- Syntactic evidence from a supported template that is sufficient to
    generate its copy certificate without a caller supplied per-node proof. -/
inductive SupportedTemplateCopyEvidence (macros : List String) (holes : Holes) :
    SupportedTemplate → Prop where
  | literal (atom : Atom) (notHole : (lookup atom.name holes).isNone = true) :
      SupportedTemplateCopyEvidence macros holes (.literal atom)
  | hole (name : String) (captured : Tree)
      (lookupHole : lookup name holes = some captured) :
      SupportedTemplateCopyEvidence macros holes (.hole name)
  | list (items : List SupportedTemplate)
      (headSafe : CMacroCopy.counterNeutralListHead macros
        (SupportedTemplate.toTrees items) = true)
      (children : ∀ item ∈ items, SupportedTemplateCopyEvidence macros holes item) :
      SupportedTemplateCopyEvidence macros holes (.list items)
  | addDup (name : String) (captured : Tree)
      (plusNotMacro : macros.contains "+" = false)
      (plusNotHole : (lookup "+" holes).isNone = true)
      (lookupHole : lookup name holes = some captured) :
      SupportedTemplateCopyEvidence macros holes (.addDup name)

/- Source-side dispatch evidence mirrors the ordinary recursive C copy paths.
   It classifies each list as either counter-neutral or a recognized literal
   macro call, while leaving dedicated lambda/let/match copying to its own
   certificate families. -/
mutual
  inductive RecursiveMacroCopySource (macros : List String) (holes : Holes) :
      Tree → Type where
    | atom (value : Atom) : RecursiveMacroCopySource macros holes (.atom value)
    | neutralList (items : List Tree)
        (headSafe : CMacroCopy.counterNeutralListHead macros items = true)
        (children : RecursiveMacroCopySources macros holes items) :
        RecursiveMacroCopySource macros holes (.list items)
    | macroCall (head : Atom) (arguments : List Tree)
        (known : macros.contains head.name = true)
        (headNotHole : (lookup head.name holes).isNone = true)
        (children : RecursiveMacroCopySources macros holes arguments) :
        RecursiveMacroCopySource macros holes (.list (.atom head :: arguments))

  inductive RecursiveMacroCopySources (macros : List String) (holes : Holes) :
      List Tree → Type where
    | nil : RecursiveMacroCopySources macros holes []
    | cons (head : Tree) (tail : List Tree)
        (headEvidence : RecursiveMacroCopySource macros holes head)
        (tailEvidence : RecursiveMacroCopySources macros holes tail) :
        RecursiveMacroCopySources macros holes (head :: tail)
end

/-- Structural measures for the profile-producing classifier. These mirror the
existing recursive source classifier measures but are declared before this
new mutually recursive derivation. -/
noncomputable def recursiveMacroCopyProfileTreeMeasure : Tree → Nat :=
  Tree.rec
    (motive_1 := fun _ => Nat)
    (motive_2 := fun _ => Nat)
    (fun _ => 1)
    (fun _ children => children + 1)
    0
    (fun _ _ head tail => head + tail + 1)

noncomputable def recursiveMacroCopyProfileTreesMeasure : List Tree → Nat :=
  Tree.rec_1
    (motive_1 := fun _ => Nat)
    (motive_2 := fun _ => Nat)
    (fun _ => 1)
    (fun _ children => children + 1)
    0
    (fun _ _ head tail => head + tail + 1)

theorem recursiveMacroCopyProfileTreesMeasure_cons (head : Tree) (tail : List Tree) :
    recursiveMacroCopyProfileTreesMeasure (head :: tail) =
      recursiveMacroCopyProfileTreeMeasure head +
        recursiveMacroCopyProfileTreesMeasure tail + 1 := rfl

theorem recursiveMacroCopyProfileTreesMeasure_lt_let
    (head : Atom) (bindings : List Tree) (body : Tree) :
    recursiveMacroCopyProfileTreesMeasure bindings <
      recursiveMacroCopyProfileTreeMeasure (.list [.atom head, .list bindings, body]) := by
  simp [recursiveMacroCopyProfileTreeMeasure, recursiveMacroCopyProfileTreesMeasure,
    Tree.rec, Tree.rec_1]
  omega

/- A profile-bearing copy certificate mirrors the copier's ordinary list,
literal macro-call, and dedicated lambda dispatch. Unlike the older
counter-preserving source grammar, it records binder allocation counts and
allows recursively profiled lambda bodies. -/
mutual
  inductive RecursiveMacroCopyProfileSource (macros : List String) (holes : Holes) :
      Tree → Nat → Type where
    | atom (value : Atom) :
        RecursiveMacroCopyProfileSource macros holes (.atom value) 0
    | neutralList (items : List Tree) (advance : Nat)
        (headSafe : CMacroCopy.counterNeutralListHead macros items = true)
        (children : RecursiveMacroCopyProfileSources macros holes items advance) :
        RecursiveMacroCopyProfileSource macros holes (.list items) advance
    | macroCall (head : Atom) (arguments : List Tree) (advance : Nat)
        (known : macros.contains head.name = true)
        (headNotHole : (lookup head.name holes).isNone = true)
        (children : RecursiveMacroCopyProfileSources macros holes arguments advance) :
        RecursiveMacroCopyProfileSource macros holes (.list (.atom head :: arguments)) advance
    | lambda (head : Atom) (parameters : List Tree) (result body : Tree)
        (originalNames : List String) (bodyAdvance : Nat)
        (form : head.name = "lambda")
        (notMacro : macros.contains head.name = false)
        (notHole : (lookup head.name holes).isNone = true)
        (namesMatch : parameterNames parameters = some originalNames)
        (distinct : Lexical.distinctNames originalNames = true)
        (bodySource : RecursiveMacroCopyProfileSource macros holes body bodyAdvance) :
        RecursiveMacroCopyProfileSource macros holes
          (.list [.atom head, .list parameters, result, body])
          (parameters.length + bodyAdvance)
    | lambdaHoleHead (head : Atom) (parameters : List Tree) (result body : Tree)
        (originalNames : List String) (bodyAdvance : Nat) (capturedHead : Tree)
        (form : head.name = "lambda")
        (headHole : lookup head.name holes = some capturedHead)
        (namesMatch : parameterNames parameters = some originalNames)
        (distinct : Lexical.distinctNames originalNames = true)
        (bodySource : RecursiveMacroCopyProfileSource macros holes body bodyAdvance) :
        RecursiveMacroCopyProfileSource macros holes
          (.list [.atom head, .list parameters, result, body])
          (parameters.length + bodyAdvance)

  inductive RecursiveMacroCopyProfileSources (macros : List String) (holes : Holes) :
      List Tree → Nat → Type where
    | nil : RecursiveMacroCopyProfileSources macros holes [] 0
    | cons (head : Tree) (tail : List Tree) (headAdvance tailAdvance : Nat)
        (headSource : RecursiveMacroCopyProfileSource macros holes head headAdvance)
        (tailSource : RecursiveMacroCopyProfileSources macros holes tail tailAdvance) :
        RecursiveMacroCopyProfileSources macros holes (head :: tail)
          (headAdvance + tailAdvance)
end

mutual
  def deriveRecursiveMacroCopyProfileSource (macros : List String) (holes : Holes)
      (tree : Tree) : Option (Σ advance,
        RecursiveMacroCopyProfileSource macros holes tree advance) :=
    match tree with
    | .atom atom => some ⟨0, .atom atom⟩
    | .list (.atom head :: arguments) =>
        if known : macros.contains head.name && (lookup head.name holes).isNone then
          match deriveRecursiveMacroCopyProfileSources macros holes arguments with
          | none => none
          | some ⟨advance, children⟩ =>
              let guards := (Bool.and_eq_true_iff _ _).mp known
              some ⟨advance, .macroCall head arguments advance guards.1 guards.2 children⟩
        else if lambdaForm : head.name = "lambda" then
          match arguments with
          | [.list parameters, result, body] =>
              match holeLookup : lookup head.name holes with
              | some capturedHead =>
                  match names : parameterNames parameters with
                  | none => none
                  | some originalNames =>
                      if distinct : Lexical.distinctNames originalNames = true then
                        match deriveRecursiveMacroCopyProfileSource macros holes body with
                        | none => none
                        | some ⟨bodyAdvance, bodySource⟩ =>
                            some ⟨parameters.length + bodyAdvance,
                              .lambdaHoleHead head parameters result body originalNames
                                bodyAdvance capturedHead lambdaForm holeLookup names distinct
                                bodySource⟩
                      else none
              | none =>
                  if notMacro : macros.contains head.name = false then
                    match names : parameterNames parameters with
                    | none => none
                    | some originalNames =>
                        if distinct : Lexical.distinctNames originalNames = true then
                          match deriveRecursiveMacroCopyProfileSource macros holes body with
                          | none => none
                          | some ⟨bodyAdvance, bodySource⟩ =>
                              some ⟨parameters.length + bodyAdvance,
                                .lambda head parameters result body originalNames bodyAdvance
                                  lambdaForm notMacro (by simp [holeLookup]) names distinct
                                  bodySource⟩
                        else none
                  else none
          | _ => none
        else if headSafe : CMacroCopy.counterNeutralListHead macros (.atom head :: arguments) then
          match deriveRecursiveMacroCopyProfileSources macros holes (.atom head :: arguments) with
          | none => none
          | some ⟨advance, children⟩ =>
              some ⟨advance, .neutralList _ advance headSafe children⟩
        else none
    | .list items =>
        if headSafe : CMacroCopy.counterNeutralListHead macros items then
          match deriveRecursiveMacroCopyProfileSources macros holes items with
          | none => none
          | some ⟨advance, children⟩ =>
              some ⟨advance, .neutralList items advance headSafe children⟩
        else none
  termination_by recursiveMacroCopyProfileTreeMeasure tree
  decreasing_by
    all_goals simp_wf
    all_goals simp [recursiveMacroCopyProfileTreeMeasure,
      recursiveMacroCopyProfileTreesMeasure]
    all_goals omega

  def deriveRecursiveMacroCopyProfileSources (macros : List String) (holes : Holes)
      (trees : List Tree) : Option (Σ advance,
        RecursiveMacroCopyProfileSources macros holes trees advance) :=
    match trees with
    | [] => some ⟨0, .nil⟩
    | head :: tail =>
        match deriveRecursiveMacroCopyProfileSource macros holes head,
            deriveRecursiveMacroCopyProfileSources macros holes tail with
        | some ⟨headAdvance, headSource⟩, some ⟨tailAdvance, tailSource⟩ =>
            some ⟨headAdvance + tailAdvance,
              .cons head tail headAdvance tailAdvance headSource tailSource⟩
        | _, _ => none
  termination_by recursiveMacroCopyProfileTreesMeasure trees
  decreasing_by
    all_goals simp_wf
    all_goals rw [recursiveMacroCopyProfileTreesMeasure_cons]
    all_goals omega
end

mutual
  theorem RecursiveMacroCopyProfileSource.deriveSucceeds
      (macros : List String) (holes : Holes) (tree : Tree) (advance : Nat)
      (source : RecursiveMacroCopyProfileSource macros holes tree advance) :
      (deriveRecursiveMacroCopyProfileSource macros holes tree).isSome = true := by
    cases source with
    | atom atom => rfl
    | neutralList items advance headSafe children =>
        have childrenAccepted := RecursiveMacroCopyProfileSources.deriveSucceeds
          macros holes items advance children
        cases items with
        | nil =>
            cases childResult : deriveRecursiveMacroCopyProfileSources macros holes [] with
            | none => simp [childResult] at childrenAccepted
            | some childProfile =>
                simp [deriveRecursiveMacroCopyProfileSource, headSafe, childResult]
        | cons first tail =>
            cases first with
            | atom head =>
                have macroNot : macros.contains head.name = false := by
                  cases h : macros.contains head.name with
                  | false => rfl
                  | true => simp [CMacroCopy.counterNeutralListHead, h] at headSafe
                have notSpecial :
                    ((head.name != "match" && head.name != "let") &&
                      head.name != "lambda") = true := by
                  simpa [CMacroCopy.counterNeutralListHead, macroNot] using headSafe
                have notLambda : head.name ≠ "lambda" := by
                  intro isLambda
                  have contradiction := notSpecial
                  simp [isLambda] at contradiction
                have notMatch : head.name ≠ "match" := by
                  intro isMatch
                  have contradiction := notSpecial
                  simp [isMatch] at contradiction
                have notLet : head.name ≠ "let" := by
                  intro isLet
                  have contradiction := notSpecial
                  simp [isLet] at contradiction
                cases childResult : deriveRecursiveMacroCopyProfileSources macros holes
                    (.atom head :: tail) with
                | none => simp [childResult] at childrenAccepted
                | some childProfile =>
                    simp [deriveRecursiveMacroCopyProfileSource,
                      CMacroCopy.counterNeutralListHead, macroNot, notLambda, notMatch,
                      notLet, childResult]
            | list nested =>
                cases childResult : deriveRecursiveMacroCopyProfileSources macros holes
                    (.list nested :: tail) with
                | none => simp [childResult] at childrenAccepted
                | some childProfile =>
                    simp [deriveRecursiveMacroCopyProfileSource,
                      CMacroCopy.counterNeutralListHead, headSafe, childResult]
    | macroCall head arguments advance known headNotHole children =>
        have argumentsAccepted := RecursiveMacroCopyProfileSources.deriveSucceeds
          macros holes arguments advance children
        cases argumentsResult : deriveRecursiveMacroCopyProfileSources macros holes arguments with
        | none => simp [argumentsResult] at argumentsAccepted
        | some argumentsProfile =>
            simp [deriveRecursiveMacroCopyProfileSource, known, headNotHole, argumentsResult]
    | lambda head parameters result body originalNames bodyAdvance form notMacro notHole
        namesMatch distinct bodySource =>
        have macroNot : macros.contains "lambda" = false := by
          simpa [form] using notMacro
        have bodyAccepted := RecursiveMacroCopyProfileSource.deriveSucceeds
          macros holes body bodyAdvance bodySource
        cases bodyResult : deriveRecursiveMacroCopyProfileSource macros holes body with
        | none => simp [bodyResult] at bodyAccepted
        | some bodyProfile =>
            cases holeResult : lookup head.name holes with
            | some capturedHead => simp [holeResult] at notHole
            | none =>
                have headHoleNone : lookup head.name holes = none := by
                  simpa [form] using holeResult
                cases lookupCase : lookup head.name holes with
                | some capturedHead => rw [holeResult] at lookupCase; contradiction
                | none =>
                    simp [deriveRecursiveMacroCopyProfileSource,
                      deriveRecursiveMacroCopyProfileSources, form, macroNot,
                      holeResult, headHoleNone, lookupCase, namesMatch, distinct, bodyResult]
                    all_goals
                      repeat' split
                      all_goals simp_all [deriveRecursiveMacroCopyProfileSource,
                        deriveRecursiveMacroCopyProfileSources, form, headHoleNone,
                        namesMatch, distinct, bodyResult]
    | lambdaHoleHead head parameters result body originalNames bodyAdvance capturedHead form
        headHole namesMatch distinct bodySource =>
        have headHoleSome : lookup head.name holes = some capturedHead := by
          simpa [form] using headHole
        have bodyAccepted := RecursiveMacroCopyProfileSource.deriveSucceeds
          macros holes body bodyAdvance bodySource
        cases bodyResult : deriveRecursiveMacroCopyProfileSource macros holes body with
        | none => simp [bodyResult] at bodyAccepted
        | some bodyProfile =>
            cases lookupCase : lookup head.name holes with
            | none => rw [headHole] at lookupCase; contradiction
            | some captured =>
                have capturedEq : captured = capturedHead := by
                  rw [headHole] at lookupCase
                  exact Option.some.inj lookupCase.symm
                subst captured
                simp [deriveRecursiveMacroCopyProfileSource,
                  deriveRecursiveMacroCopyProfileSources, form, headHole, headHoleSome,
                  lookupCase,
                  namesMatch, distinct, bodyResult]
                all_goals
                  repeat' split
                  all_goals simp_all [deriveRecursiveMacroCopyProfileSource,
                    deriveRecursiveMacroCopyProfileSources, form, headHoleSome,
                    namesMatch, distinct, bodyResult]

  theorem RecursiveMacroCopyProfileSources.deriveSucceeds
      (macros : List String) (holes : Holes) (trees : List Tree) (advance : Nat)
      (sources : RecursiveMacroCopyProfileSources macros holes trees advance) :
      (deriveRecursiveMacroCopyProfileSources macros holes trees).isSome = true := by
    cases sources with
    | nil => rfl
    | cons head tail headAdvance tailAdvance headSource tailSource =>
        have headAccepted := RecursiveMacroCopyProfileSource.deriveSucceeds
          macros holes head headAdvance headSource
        have tailAccepted := RecursiveMacroCopyProfileSources.deriveSucceeds
          macros holes tail tailAdvance tailSource
        cases headResult : deriveRecursiveMacroCopyProfileSource macros holes head with
        | none => simp [headResult] at headAccepted
        | some headProfile =>
            cases tailResult : deriveRecursiveMacroCopyProfileSources macros holes tail with
            | none => simp [tailResult] at tailAccepted
            | some tailProfile =>
                simp [deriveRecursiveMacroCopyProfileSources, headResult, tailResult]
end

theorem RecursiveMacroCopyProfileSource.counterAdvancingAt
    (macros : List String) (holes : Holes) (tree : Tree) (advance : Nat)
    (source : RecursiveMacroCopyProfileSource macros holes tree advance) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance := by
  let motive1 := fun (tree : Tree) (advance : Nat) =>
      fun _ : RecursiveMacroCopyProfileSource macros holes tree advance =>
        CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance
  let motive2 := fun (trees : List Tree) (advance : Nat) =>
      fun _ : RecursiveMacroCopyProfileSources macros holes trees advance =>
        CMacroCopy.CounterAdvancingTreesAt macros holes trees advance
  let go : motive1 tree advance source :=
    RecursiveMacroCopyProfileSource.rec (motive_1 := motive1) (motive_2 := motive2)
      (fun value => by
        intro fuel origin renames fresh copied final accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ childFuel =>
            cases hRenames : lookup value.name renames with
            | some renamed =>
                cases hHoles : lookup value.name holes <;>
                  simp [copyWithMacros, operations, hRenames, hHoles] at accepted <;>
                    rcases accepted with ⟨_, hFinal⟩ <;> omega
            | none =>
                cases hHoles : lookup value.name holes <;>
                  simp [copyWithMacros, operations, hRenames, hHoles] at accepted <;>
                    rcases accepted with ⟨_, hFinal⟩ <;> omega)
      (fun items advance headSafe children childrenIH => by
        intro fuel origin renames fresh copied final accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ childFuel =>
            change (operations macros (childFuel + 1)).copy origin holes renames fresh
              (.list items) = some (copied, final) at accepted
            rw [copyNeutralList_uses_copyMany macros childFuel origin holes renames fresh
              items headSafe] at accepted
            cases hCopy : (operations macros childFuel).copyMany origin holes renames fresh items with
            | none => simp [hCopy] at accepted
            | some pair =>
                rcases pair with ⟨copiedItems, next⟩
                simp [hCopy] at accepted
                rcases accepted with ⟨outputEq, finalEq⟩
                subst copied
                subst final
                have acceptedMany' : copyManyWithMacros macros childFuel origin holes renames fresh
                    items = some (copiedItems, next) := by
                  simp [copyManyWithMacros, hCopy]
                exact copyManyWithMacros_advancingAt_counter macros childFuel origin holes
                  renames fresh items copiedItems next advance childrenIH acceptedMany')
      (fun head arguments advance known headNotHole children childrenIH => by
        intro fuel origin renames fresh copied final accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ childFuel =>
            obtain ⟨copiedArguments, argumentsAccepted, _⟩ :=
              copyWithMacros_root_macro_call_parts macros childFuel origin holes renames fresh
                final head arguments copied known headNotHole accepted
            exact copyManyWithMacros_advancingAt_counter macros childFuel origin holes renames
              fresh arguments copiedArguments final advance childrenIH argumentsAccepted)
      (fun head parameters result body originalNames bodyAdvance form notMacro notHole
          namesMatch distinct bodySource bodyIH => by
        intro fuel origin renames fresh copied final accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ childFuel =>
            exact NLisp.MacroTermination.copyWithMacros_lambda_advancingAt_body_final_counter
              macros childFuel origin fresh final holes renames head parameters result body copied
              originalNames bodyAdvance form notMacro notHole namesMatch distinct bodyIH
              accepted)
      (fun head parameters result body originalNames bodyAdvance capturedHead form headHole
          namesMatch distinct bodySource bodyIH => by
        intro fuel origin renames fresh copied final accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ childFuel =>
            obtain ⟨copiedParameters, names, next, copiedBody, parameterCopy, bodyCopy, _shape⟩ :=
              NLisp.MacroTermination.copyWithMacros_lambda_hole_head_parts macros childFuel
                origin fresh final holes renames head parameters result body copied originalNames
                capturedHead form headHole namesMatch distinct accepted
            have parameterCounter := copyParameters_counter_with_macros macros childFuel holes
              renames fresh parameters copiedParameters names next parameterCopy
            have bodyAccepted : copyWithMacros macros childFuel origin holes names next body =
                some (copiedBody, final) := by
              simpa [copyWithMacros] using bodyCopy
            have bodyCounter := bodyIH childFuel origin names next copiedBody final bodyAccepted
            omega)
      (by exact CMacroCopy.CounterAdvancingTreesAt.nil)
      (fun head tail headAdvance tailAdvance headSource tailSource headIH tailIH => by
        exact CMacroCopy.CounterAdvancingTreesAt.cons head tail headAdvance tailAdvance
          headIH tailIH)
      source
  exact go

def deriveRecursiveMacroCopyProfileCounterEvidence (macros : List String)
    (holes : Holes) (tree : Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
  match deriveRecursiveMacroCopyProfileSource macros holes tree with
  | none => none
  | some ⟨advance, source⟩ =>
      some ⟨advance, source.counterAdvancingAt macros holes tree advance⟩

/- The names in a raw copier input are the precise atoms whose rename lookups
   can change literal-copy behavior. Keep the list and tree folds explicit so
   the no-shadowing invariant can be restricted to recursive subinputs. -/
noncomputable def treeAtomNames : Tree → List String :=
  Tree.rec
    (motive_1 := fun _ => List String)
    (motive_2 := fun _ => List String)
    (fun atom => [atom.name])
    (fun _ children => children)
    []
    (fun _ _ head tail => head ++ tail)

noncomputable def treeListAtomNames : List Tree → List String :=
  Tree.rec_1
    (motive_1 := fun _ => List String)
    (motive_2 := fun _ => List String)
    (fun atom => [atom.name])
    (fun _ children => children)
    []
    (fun _ _ head tail => head ++ tail)

def NamesAvoidRenames (names : List String) (renames : Renames) : Prop :=
  ∀ name, name ∈ names → lookup name renames = none

theorem treeAtomNames_list (items : List Tree) :
    treeAtomNames (.list items) = treeListAtomNames items := rfl

theorem treeListAtomNames_cons_head (head : Tree) (tail : List Tree) :
    treeAtomNames head ++ treeListAtomNames tail =
      treeListAtomNames (head :: tail) := rfl

theorem mem_append_right_of_mem {α : Type} (left right : List α) {item : α}
    (member : item ∈ right) : item ∈ left ++ right := by
  induction left with
  | nil => simpa using member
  | cons head tail ih => exact List.mem_cons_of_mem head ih

theorem mem_append_left_of_mem {α : Type} (left right : List α) {item : α}
    (member : item ∈ left) : item ∈ left ++ right := by
  induction left with
  | nil => simp at member
  | cons head tail ih =>
      rcases (List.mem_cons.mp member) with same | rest
      · subst item
        exact List.mem_cons_self head (tail ++ right)
      · exact List.mem_cons_of_mem head (ih rest)

theorem namesAvoidRenames_treeList_head {head : Tree} {tail : List Tree}
    {renames : Renames}
    (avoid : NamesAvoidRenames (treeListAtomNames (head :: tail)) renames) :
    NamesAvoidRenames (treeAtomNames head) renames := by
  intro name member
  apply avoid name
  rw [← treeListAtomNames_cons_head]
  exact mem_append_left_of_mem _ _ member

theorem namesAvoidRenames_treeList_tail {head : Tree} {tail : List Tree}
    {renames : Renames}
    (avoid : NamesAvoidRenames (treeListAtomNames (head :: tail)) renames) :
    NamesAvoidRenames (treeListAtomNames tail) renames := by
  intro name member
  have combined : name ∈ treeAtomNames head ++ treeListAtomNames tail :=
    mem_append_right_of_mem _ _ member
  apply avoid name
  rw [← treeListAtomNames_cons_head]
  exact combined

/- Recursive evidence for trees whose copy dispatch is either neutral or a
   literal macro call. Unlike `SupportedTemplateCopyEvidence`, this grammar
   allows macro calls recursively inside the argument list. -/
mutual
  inductive RecursiveMacroCopyEvidence (macros : List String) (holes : Holes) :
      Tree → SupportedTemplate → Prop where
    | literal (atom : Atom) (notHole : (lookup atom.name holes).isNone = true) :
        RecursiveMacroCopyEvidence macros holes (.atom atom) (.literal atom)
    | hole (atom : Atom) (captured : Tree)
        (lookupHole : lookup atom.name holes = some captured) :
        RecursiveMacroCopyEvidence macros holes (.atom atom) (.hole atom.name)
    | neutralList (items : List Tree) (templates : List SupportedTemplate)
        (headSafe : CMacroCopy.counterNeutralListHead macros
          (SupportedTemplate.toTrees templates) = true)
        (shape : SupportedTemplate.shapeCorrespondsTrees templates items)
        (children : RecursiveMacroCopyListEvidence macros holes items templates) :
        RecursiveMacroCopyEvidence macros holes (.list items) (.list templates)
    | macroCall (head : Atom) (arguments : List Tree)
        (templates : List SupportedTemplate)
        (known : macros.contains head.name = true)
        (headNotHole : (lookup head.name holes).isNone = true)
        (shape : SupportedTemplate.shapeCorrespondsTrees
          (.literal head :: templates) (.atom head :: arguments))
        (argumentsEvidence : RecursiveMacroCopyListEvidence macros holes arguments templates) :
        RecursiveMacroCopyEvidence macros holes (.list (.atom head :: arguments))
          (.list (.literal head :: templates))

  inductive RecursiveMacroCopyListEvidence (macros : List String) (holes : Holes) :
      List Tree → List SupportedTemplate → Prop where
    | nil : RecursiveMacroCopyListEvidence macros holes [] []
    | cons (raw : Tree) (template : SupportedTemplate)
        (rawTail : List Tree) (templateTail : List SupportedTemplate)
        (shape : SupportedTemplate.shapeCorrespondsTrees
          (template :: templateTail) (raw :: rawTail))
        (headEvidence : RecursiveMacroCopyEvidence macros holes raw template)
        (tailEvidence : RecursiveMacroCopyListEvidence macros holes rawTail templateTail) :
        RecursiveMacroCopyListEvidence macros holes (raw :: rawTail)
          (template :: templateTail)
end

theorem RecursiveMacroCopyEvidence.shapeCorresponds
    (macros : List String) (holes : Holes) (raw : Tree) (template : SupportedTemplate)
    (evidence : RecursiveMacroCopyEvidence macros holes raw template) :
    SupportedTemplate.shapeCorresponds template raw := by
  cases evidence with
  | literal atom _ => simp [SupportedTemplate.shapeCorresponds]
  | hole atom _ _ => simp [SupportedTemplate.shapeCorresponds]
  | neutralList items templates _ shape _ =>
      simpa [SupportedTemplate.shapeCorresponds] using shape
  | macroCall head arguments templates _ _ shape _ =>
      simpa [SupportedTemplate.shapeCorresponds] using shape

theorem RecursiveMacroCopyListEvidence.shapeCorresponds
    (macros : List String) (holes : Holes) (raw : List Tree)
    (templates : List SupportedTemplate)
    (evidence : RecursiveMacroCopyListEvidence macros holes raw templates) :
    SupportedTemplate.shapeCorrespondsTrees templates raw := by
  cases evidence with
  | nil => simp [SupportedTemplate.shapeCorrespondsTrees]
  | cons raw template rawTail templateTail shape _ _ => exact shape

/- Extended executable classifier. The macro-call branch follows C dispatch
   precedence and only applies when the head is a known macro not replaced by
   a hole; other lists must have counter-neutral dispatch. -/
noncomputable def recursiveMacroTreeMeasure : Tree → Nat :=
  Tree.rec
    (motive_1 := fun _ => Nat)
    (motive_2 := fun _ => Nat)
    (fun _ => 1)
    (fun _ children => children + 1)
    0
    (fun _ _ head tail => head + tail + 1)

noncomputable def recursiveMacroTreesMeasure : List Tree → Nat :=
  Tree.rec_1
    (motive_1 := fun _ => Nat)
    (motive_2 := fun _ => Nat)
    (fun _ => 1)
    (fun _ children => children + 1)
    0
    (fun _ _ head tail => head + tail + 1)

theorem recursiveMacroTreeMeasure_list (items : List Tree) :
    recursiveMacroTreeMeasure (.list items) = recursiveMacroTreesMeasure items + 1 := rfl

theorem recursiveMacroTreesMeasure_cons (head : Tree) (tail : List Tree) :
    recursiveMacroTreesMeasure (head :: tail) =
      recursiveMacroTreeMeasure head + recursiveMacroTreesMeasure tail + 1 := rfl

/- Run the same dispatch split as `operations.copy`, producing structural
   evidence alongside the executable success/failure result. -/
mutual
  def deriveRecursiveMacroCopySource (macros : List String) (holes : Holes)
      (tree : Tree) : Option (RecursiveMacroCopySource macros holes tree) :=
    match tree with
    | .atom atom => some (.atom atom)
    | .list (.atom head :: arguments) =>
        if known : macros.contains head.name && (lookup head.name holes).isNone then
          match deriveRecursiveMacroCopySources macros holes arguments with
          | none => none
          | some children =>
              let parts := (Bool.and_eq_true_iff _ _).mp known
              some (.macroCall head arguments parts.1 parts.2 children)
        else if headSafe : CMacroCopy.counterNeutralListHead macros
            (.atom head :: arguments) then
          match deriveRecursiveMacroCopySources macros holes (.atom head :: arguments) with
          | none => none
          | some children => some (.neutralList _ headSafe children)
        else none
    | .list items =>
        if headSafe : CMacroCopy.counterNeutralListHead macros items then
          match deriveRecursiveMacroCopySources macros holes items with
          | none => none
          | some children => some (.neutralList items headSafe children)
        else none
  termination_by recursiveMacroTreeMeasure tree
  decreasing_by
    all_goals simp_wf
    all_goals simp [recursiveMacroTreeMeasure, recursiveMacroTreesMeasure]
    all_goals omega

  def deriveRecursiveMacroCopySources (macros : List String) (holes : Holes)
      (trees : List Tree) : Option (RecursiveMacroCopySources macros holes trees) :=
    match trees with
    | [] => some .nil
    | head :: tail =>
        match deriveRecursiveMacroCopySource macros holes head,
            deriveRecursiveMacroCopySources macros holes tail with
        | some headEvidence, some tailEvidence =>
            some (.cons head tail headEvidence tailEvidence)
        | _, _ => none
  termination_by recursiveMacroTreesMeasure trees
  decreasing_by
    all_goals simp_wf
    all_goals rw [recursiveMacroTreesMeasure_cons]
    all_goals omega
end

/- The recursive dispatch certificate is a counter-preservation certificate
   for its recorded hole environment. The environment is kept fixed because a
   macro-call certificate includes the fact that its head is not substituted. -/
def RecursiveMacroCopyPreserves (macros : List String) (holes : Holes)
    (tree : Tree) : Prop :=
  ∀ fuel origin renames fresh copied final,
    copyWithMacros macros fuel origin holes renames fresh tree = some (copied, final) →
      final = fresh

def RecursiveMacroCopiesPreserve (macros : List String) (holes : Holes)
    (trees : List Tree) : Prop :=
  ∀ fuel origin renames fresh copied final,
    copyManyWithMacros macros fuel origin holes renames fresh trees =
      some (copied, final) → final = fresh

theorem copyManyWithMacros_preserves_counter_of
    (macros : List String) (holes : Holes) (trees : List Tree)
    (safe : ∀ tree ∈ trees, RecursiveMacroCopyPreserves macros holes tree)
    (fuel origin : Nat) (renames : Renames) (fresh : Nat)
    (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros fuel origin holes renames fresh trees =
      some (copied, final)) : final = fresh := by
  induction trees generalizing fuel renames fresh copied final with
  | nil =>
      cases fuel with
      | zero => simp [copyManyWithMacros, operations] at accepted
      | succ fuel =>
          have finalEq : fresh = final := by
            simpa [copyManyWithMacros, operations] using
              congrArg Prod.snd (Option.some.inj accepted)
          omega
  | cons head tail ih =>
      cases fuel with
      | zero => simp [copyManyWithMacros, operations] at accepted
      | succ fuel =>
          obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, _shape⟩ :=
            CMacroCopy.copyManyWithMacros_cons_parts_succ macros fuel origin holes
              renames fresh head tail copied final accepted
          have headEq := safe head (by simp) fuel origin renames fresh copiedHead middle
            (by simpa [copyWithMacros] using headCopy)
          have tailEq := ih (fun item member => safe item (by simp [member]))
            fuel renames middle copiedTail final tailCopy
          omega

mutual
  theorem RecursiveMacroCopySource.counterPreserving
      (macros : List String) (holes : Holes) (tree : Tree)
      (source : RecursiveMacroCopySource macros holes tree) :
      RecursiveMacroCopyPreserves macros holes tree := by
    cases source with
    | atom atom =>
        intro fuel origin renames fresh copied final accepted
        exact CMacroCopy.copyWithMacros_atom_keeps_counter macros fuel origin holes
          renames fresh atom copied final accepted
    | neutralList items headSafe children =>
        have childrenSafe : ∀ child ∈ items,
            RecursiveMacroCopyPreserves macros holes child :=
          fun child member => RecursiveMacroCopySources.memberCounterPreserving
            macros holes items children child member
        intro fuel origin renames fresh copied final accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ fuel =>
            change (operations macros (fuel + 1)).copy origin holes renames
              fresh (.list items) = some (copied, final) at accepted
            rw [CMacroCopy.copyNeutralList_uses_copyMany macros fuel origin holes
              renames fresh items headSafe] at accepted
            cases copied with
            | atom atom => simp at accepted
            | list copiedItems =>
                generalize manyRun : (operations macros fuel).copyMany origin
                  holes renames fresh items = manyOption at accepted
                cases manyOption with
                | none => simp [manyRun] at accepted
                | some result =>
                    rcases result with ⟨manyCopies, middle⟩
                    have manyAccepted : copyManyWithMacros macros fuel origin holes
                        renames fresh items = some (manyCopies, middle) := by
                      change (operations macros fuel).copyMany origin holes
                        renames fresh items = _
                      exact manyRun
                    have middleEq := copyManyWithMacros_preserves_counter_of macros holes
                      items childrenSafe fuel origin renames fresh manyCopies middle manyAccepted
                    simp [manyRun] at accepted
                    omega
    | macroCall head arguments known headNotHole children =>
        have argumentsSafe : ∀ argument ∈ arguments,
            RecursiveMacroCopyPreserves macros holes argument :=
          fun argument member => RecursiveMacroCopySources.memberCounterPreserving
            macros holes arguments children argument member
        intro fuel origin renames fresh copied final accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ fuel =>
            obtain ⟨copiedArguments, argumentsAccepted, _shape⟩ :=
              CMacroCopy.copyWithMacros_root_macro_call_parts macros fuel origin holes
                renames fresh final head arguments copied known headNotHole accepted
            exact copyManyWithMacros_preserves_counter_of macros holes arguments argumentsSafe
              fuel origin renames fresh copiedArguments final argumentsAccepted

  theorem RecursiveMacroCopySources.memberCounterPreserving
      (macros : List String) (holes : Holes) (trees : List Tree)
      (sources : RecursiveMacroCopySources macros holes trees)
      (tree : Tree) (member : tree ∈ trees) :
      RecursiveMacroCopyPreserves macros holes tree := by
    cases sources with
    | nil => simp at member
    | cons head tail headSource tailSources =>
        simp only [List.mem_cons] at member
        rcases member with equal | member
        · subst tree
          exact RecursiveMacroCopySource.counterPreserving macros holes head headSource
        · exact RecursiveMacroCopySources.memberCounterPreserving macros holes tail
            tailSources tree member
end

theorem RecursiveMacroCopySources.counterPreserving
    (macros : List String) (holes : Holes) (trees : List Tree)
    (sources : RecursiveMacroCopySources macros holes trees) :
    RecursiveMacroCopiesPreserve macros holes trees := by
  intro fuel origin renames fresh copied final accepted
  exact copyManyWithMacros_preserves_counter_of macros holes trees
    (fun tree member => RecursiveMacroCopySources.memberCounterPreserving
      macros holes trees sources tree member)
    fuel origin renames fresh copied final accepted

/-- Recursive dispatch evidence also supplies the zero member of the new
delta-indexed counter-profile interface. -/
theorem RecursiveMacroCopySource.counterAdvancing_zero
    (macros : List String) (holes : Holes) (tree : Tree)
    (source : RecursiveMacroCopySource macros holes tree) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes tree 0 := by
  intro fuel origin renames fresh copied final accepted
  have preserves := RecursiveMacroCopySource.counterPreserving macros holes tree source
  simpa using preserves fuel origin renames fresh copied final accepted

/-- A recursive source certificate for a lambda body automatically yields the
parameter-count advance profile for the complete dedicated lambda copy. -/
theorem copyWithMacros_lambda_counterAdvancingAt_ofRecursiveBody
    (macros : List String) (holes : Holes) (lambdaHead : Atom)
    (parameters : List Tree) (result body : Tree) (originalNames : List String)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySource : RecursiveMacroCopySource macros holes body) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list [.atom lambdaHead, .list parameters, result, body]) parameters.length := by
  intro fuel origin renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      exact NLisp.MacroTermination.copyWithMacros_lambda_advancingAt_body_final_counter
        macros childFuel origin fresh final holes renames lambdaHead parameters result body
        copied originalNames 0 lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch
        parametersDistinct
        (RecursiveMacroCopySource.counterAdvancing_zero macros holes body bodySource)
        accepted

/-- Recursive copy certificates for let initializers provide the exact
counter-preservation premise used by the binding-token theorem.  This avoids
requiring the older, more syntactically restrictive counter-safe grammar when
the checker has already certified each initializer's recursive dispatch. -/
inductive RecursiveMacroCopyBindingSources (macros : List String) (holes : Holes) :
    List Tree → Type where
  | nil : RecursiveMacroCopyBindingSources macros holes []
  | cons (name type value : Tree) (tail : List Tree)
      (valueSource : RecursiveMacroCopySource macros holes value)
      (tailSources : RecursiveMacroCopyBindingSources macros holes tail) :
      RecursiveMacroCopyBindingSources macros holes
        (.list [.list [name, type], value] :: tail)

/-- Executable derivation of recursive-dispatch certificates for each let
initializer. Malformed binding rows or initializer dispatches outside the
certified grammar are rejected. -/
def deriveRecursiveMacroCopyBindingSources (macros : List String) (holes : Holes)
    (bindings : List Tree) :
    Option (RecursiveMacroCopyBindingSources macros holes bindings) :=
  match bindings with
  | [] => some .nil
  | .list [.list [name, type], value] :: tail =>
      match deriveRecursiveMacroCopySource macros holes value,
          deriveRecursiveMacroCopyBindingSources macros holes tail with
      | some valueSource, some tailSources =>
          some (.cons name type value tail valueSource tailSources)
      | _, _ => none
  | _ => none

abbrev RecursiveMacroCopyInitializerPreserves (macros : List String) (holes : Holes)
    (value : Tree) : Prop :=
  CMacroCopy.CounterPreservingInitializerAt macros holes value

abbrev RecursiveMacroCopyBindingPreservationsAt (macros : List String) (holes : Holes)
    (bindings : List Tree) : Prop :=
  CMacroCopy.CounterPreservingBindingsAt macros holes bindings

theorem RecursiveMacroCopyBindingSources.preservesAt
    (macros : List String) (holes : Holes) (bindings : List Tree)
    (sources : RecursiveMacroCopyBindingSources macros holes bindings) :
    RecursiveMacroCopyBindingPreservationsAt macros holes bindings := by
  induction sources with
  | nil => exact .nil
  | @cons name type value tail valueSource tailSources tailPreserves =>
      exact .cons name type value tail
        (show RecursiveMacroCopyInitializerPreserves macros holes value from
          RecursiveMacroCopySource.counterPreserving macros holes value valueSource)
        tailPreserves

theorem RecursiveMacroCopyBindingSources.advancingAt_count
    (macros : List String) (holes : Holes) (bindings : List Tree)
    (sources : RecursiveMacroCopyBindingSources macros holes bindings) :
    CMacroCopy.CounterAdvancingBindingsAt macros holes bindings bindings.length := by
  induction sources with
  | nil => exact .nil
  | @cons name type value tail valueSource tailSources ih =>
      have profile := CMacroCopy.CounterAdvancingBindingsAt.cons
        name type value tail 0 tail.length
        (RecursiveMacroCopySource.counterAdvancing_zero macros holes value valueSource) ih
      simpa [List.length_cons, Nat.add_comm] using profile

inductive RecursiveMacroCopyProfileBindingSources (macros : List String) (holes : Holes) :
    List Tree → Nat → Type where
  | nil : RecursiveMacroCopyProfileBindingSources macros holes [] 0
  | cons (name type value : Tree) (tail : List Tree) (valueAdvance tailAdvance : Nat)
      (valueProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes value valueAdvance)
      (tailSources : RecursiveMacroCopyProfileBindingSources macros holes tail tailAdvance) :
      RecursiveMacroCopyProfileBindingSources macros holes
        (.list [.list [name, type], value] :: tail) (valueAdvance + 1 + tailAdvance)

def deriveRecursiveMacroCopyProfileBindingSources (macros : List String) (holes : Holes)
    (bindings : List Tree) : Option (Σ advance,
      RecursiveMacroCopyProfileBindingSources macros holes bindings advance) :=
  match bindings with
  | [] => some ⟨0, .nil⟩
  | .list [.list [name, type], value] :: tail =>
      match deriveRecursiveMacroCopyProfileSource macros holes value,
          deriveRecursiveMacroCopyProfileBindingSources macros holes tail with
      | some ⟨valueAdvance, valueSource⟩, some ⟨tailAdvance, tailSources⟩ =>
          some ⟨valueAdvance + 1 + tailAdvance,
            .cons name type value tail valueAdvance tailAdvance
              (valueSource.counterAdvancingAt macros holes value valueAdvance) tailSources⟩
      | _, _ => none
  | _ => none
termination_by recursiveMacroCopyProfileTreesMeasure bindings
decreasing_by
  all_goals simp_wf
  all_goals rw [recursiveMacroCopyProfileTreesMeasure_cons]
  all_goals omega

theorem RecursiveMacroCopyProfileBindingSources.counterAdvancingAt
    (macros : List String) (holes : Holes) (bindings : List Tree) (advance : Nat)
    (sources : RecursiveMacroCopyProfileBindingSources macros holes bindings advance) :
    CMacroCopy.CounterAdvancingBindingsAt macros holes bindings advance := by
  induction sources with
  | nil => exact .nil
  | cons name type value tail valueAdvance tailAdvance valueProfile tailSources tailIH =>
      exact .cons name type value tail valueAdvance tailAdvance valueProfile tailIH

/- Profile-bearing binding evidence composes allocating initializers with
   let binder allocation and the recursively profiled body. -/
structure RecursiveMacroCopyProfileLetSource (macros : List String) (holes : Holes)
    (tree : Tree) where
  head : Atom
  bindings : List Tree
  body : Tree
  originalNames : List String
  bodyAdvance : Nat
  form : tree = .list [.atom head, .list bindings, body]
  letForm : head.name = "let"
  notMacro : macros.contains head.name = false
  notHole : (lookup head.name holes).isNone = true
  namesMatch : bindingNames bindings = some originalNames
  distinct : Lexical.distinctNames originalNames = true
  bindingsAdvance : Nat
  bindingSources : RecursiveMacroCopyProfileBindingSources macros holes bindings bindingsAdvance
  bodySource : RecursiveMacroCopyProfileSource macros holes body bodyAdvance

def deriveRecursiveMacroCopyProfileLetSource (macros : List String) (holes : Holes)
    (tree : Tree) : Option (RecursiveMacroCopyProfileLetSource macros holes tree) :=
  match tree with
  | .list [.atom head, .list bindings, body] =>
      if letForm : head.name = "let" then
        if notMacro : macros.contains head.name = false then
          if notHole : (lookup head.name holes).isNone = true then
            match names : bindingNames bindings with
            | none => none
            | some originalNames =>
                if distinct : Lexical.distinctNames originalNames = true then
                  match deriveRecursiveMacroCopyProfileBindingSources macros holes bindings,
                      deriveRecursiveMacroCopyProfileSource macros holes body with
                  | some ⟨bindingsAdvance, bindingSources⟩,
                      some ⟨bodyAdvance, bodySource⟩ =>
                      some {
                        head := head
                        bindings := bindings
                        body := body
                        originalNames := originalNames
                        bodyAdvance := bodyAdvance
                        form := rfl
                        letForm := letForm
                        notMacro := notMacro
                        notHole := notHole
                        namesMatch := names
                        distinct := distinct
                        bindingsAdvance := bindingsAdvance
                        bindingSources := bindingSources
                        bodySource := bodySource
                      }
                  | _, _ => none
                else none
          else none
        else none
      else none
  | _ => none

theorem RecursiveMacroCopyProfileLetSource.counterAdvancingAt
    (macros : List String) (holes : Holes) (tree : Tree)
    (source : RecursiveMacroCopyProfileLetSource macros holes tree) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes tree
      (source.bindingsAdvance + source.bodyAdvance) := by
  intro fuel origin renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      rw [source.form] at accepted
      exact NLisp.MacroTermination.copyWithMacros_let_advancingAt_body_final_counter
        macros childFuel origin fresh final holes renames source.head source.bindings source.body
        copied source.originalNames source.bindingsAdvance source.bodyAdvance source.letForm
        source.notMacro source.notHole source.namesMatch source.distinct
        (source.bindingSources.counterAdvancingAt macros holes source.bindings
          source.bindingsAdvance)
        (source.bodySource.counterAdvancingAt macros holes source.body source.bodyAdvance)
        accepted

def deriveRecursiveMacroCopyProfileLetCounterEvidence (macros : List String)
    (holes : Holes) (tree : Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
  match deriveRecursiveMacroCopyProfileLetSource macros holes tree with
  | none => none
  | some source =>
      some ⟨source.bindingsAdvance + source.bodyAdvance,
        source.counterAdvancingAt macros holes tree⟩

/-- Profile evidence for the dedicated let dispatcher when the literal `let`
    head is captured by a template hole. Its structure mirrors
    `RecursiveMacroCopyProfileLetSource`; only the dispatch premise differs. -/
structure RecursiveMacroCopyProfileLetHoleSource (macros : List String) (holes : Holes)
    (tree : Tree) where
  head : Atom
  bindings : List Tree
  body : Tree
  originalNames : List String
  capturedHead : Tree
  form : tree = .list [.atom head, .list bindings, body]
  letForm : head.name = "let"
  headHole : lookup head.name holes = some capturedHead
  namesMatch : bindingNames bindings = some originalNames
  distinct : Lexical.distinctNames originalNames = true
  bindingsAdvance : Nat
  bindingSources : RecursiveMacroCopyProfileBindingSources macros holes bindings
    bindingsAdvance
  bodyAdvance : Nat
  bodySource : RecursiveMacroCopyProfileSource macros holes body bodyAdvance

def deriveRecursiveMacroCopyProfileLetHoleSource (macros : List String) (holes : Holes)
    (tree : Tree) : Option (RecursiveMacroCopyProfileLetHoleSource macros holes tree) :=
  match tree with
  | .list [.atom head, .list bindings, body] =>
      if letForm : head.name = "let" then
        match headHole : lookup head.name holes with
        | none => none
        | some capturedHead =>
            match names : bindingNames bindings with
            | none => none
            | some originalNames =>
                if distinct : Lexical.distinctNames originalNames = true then
                  match deriveRecursiveMacroCopyProfileBindingSources macros holes bindings,
                      deriveRecursiveMacroCopyProfileSource macros holes body with
                  | some ⟨bindingsAdvance, bindingSources⟩,
                      some ⟨bodyAdvance, bodySource⟩ =>
                      some {
                        head := head
                        bindings := bindings
                        body := body
                        originalNames := originalNames
                        capturedHead := capturedHead
                        form := rfl
                        letForm := letForm
                        headHole := headHole
                        namesMatch := names
                        distinct := distinct
                        bindingsAdvance := bindingsAdvance
                        bindingSources := bindingSources
                        bodyAdvance := bodyAdvance
                        bodySource := bodySource
                      }
                  | _, _ => none
                else none
      else none
  | _ => none

theorem RecursiveMacroCopyProfileLetHoleSource.counterAdvancingAt
    (macros : List String) (holes : Holes) (tree : Tree)
    (source : RecursiveMacroCopyProfileLetHoleSource macros holes tree) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes tree
      (source.bindingsAdvance + source.bodyAdvance) := by
  intro fuel origin renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      have accepted' := accepted
      rw [source.form] at accepted'
      exact NLisp.MacroTermination.copyWithMacros_let_hole_head_advancingAt_body_final_counter
        macros childFuel origin fresh final holes renames source.head source.bindings
        source.body copied source.originalNames source.bindingsAdvance source.bodyAdvance
        source.capturedHead source.letForm source.headHole source.namesMatch source.distinct
        (source.bindingSources.counterAdvancingAt macros holes source.bindings
          source.bindingsAdvance)
        (source.bodySource.counterAdvancingAt macros holes source.body source.bodyAdvance)
        accepted'

def deriveRecursiveMacroCopyProfileLetHoleCounterEvidence (macros : List String)
    (holes : Holes) (tree : Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
  match deriveRecursiveMacroCopyProfileLetHoleSource macros holes tree with
  | none => none
  | some source =>
      some ⟨source.bindingsAdvance + source.bodyAdvance,
        source.counterAdvancingAt macros holes tree⟩

/-- Combined initializer classifier: use the mutually recursive tree profile
   first, then the dedicated-let profile when the form is a let. -/
def deriveRecursiveMacroCopyProfileInitializerCounterEvidence (macros : List String)
    (holes : Holes) (tree : Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
  match deriveRecursiveMacroCopyProfileSource macros holes tree with
  | some ⟨advance, source⟩ =>
      some ⟨advance, source.counterAdvancingAt macros holes tree advance⟩
  | none =>
      match deriveRecursiveMacroCopyProfileLetCounterEvidence macros holes tree with
      | some evidence => some evidence
      | none => deriveRecursiveMacroCopyProfileLetHoleCounterEvidence macros holes tree

/-- A structural profile witness is sufficient for the executable initializer
counter classifier to accept. This lets callers build the certificate from a
recursive source description instead of assuming classifier success. -/
theorem deriveRecursiveMacroCopyProfileInitializerCounterEvidence_accepts_ofSource
    (macros : List String) (holes : Holes) (tree : Tree) (advance : Nat)
    (source : RecursiveMacroCopyProfileSource macros holes tree advance) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes tree).isSome = true := by
  have sourceAccepted := RecursiveMacroCopyProfileSource.deriveSucceeds
    macros holes tree advance source
  cases result : deriveRecursiveMacroCopyProfileSource macros holes tree with
  | none => simp [result] at sourceAccepted
  | some profile => simp [deriveRecursiveMacroCopyProfileInitializerCounterEvidence, result]

/-- Binding-row classifier that also consults the dedicated let initializer
profile. This admits a let expression as an initializer when its own profile
classifier succeeds, while retaining the same exact per-row advance data. -/
def deriveRecursiveMacroCopyProfileBindingCounterSources (macros : List String)
    (holes : Holes) (bindings : List Tree) : Option (Σ advance,
      RecursiveMacroCopyProfileBindingSources macros holes bindings advance) :=
  match bindings with
  | [] => some ⟨0, .nil⟩
  | .list [.list [name, type], value] :: tail =>
      match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes value,
          deriveRecursiveMacroCopyProfileBindingCounterSources macros holes tail with
      | some ⟨valueAdvance, valueProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
          some ⟨valueAdvance + 1 + tailAdvance,
            .cons name type value tail valueAdvance tailAdvance valueProfile tailSources⟩
      | _, _ => none
  | _ => none
termination_by recursiveMacroCopyProfileTreesMeasure bindings
decreasing_by
  all_goals simp_wf
  all_goals rw [recursiveMacroCopyProfileTreesMeasure_cons]
  all_goals omega

theorem deriveRecursiveMacroCopyProfileBindingCounterSources_correct
    (macros : List String) (holes : Holes) (bindings : List Tree)
    (accepted : (deriveRecursiveMacroCopyProfileBindingCounterSources macros holes bindings).isSome = true) :
    Nonempty (Σ advance,
      RecursiveMacroCopyProfileBindingSources macros holes bindings advance) := by
  cases derived : deriveRecursiveMacroCopyProfileBindingCounterSources macros holes bindings with
  | none => simp [derived] at accepted
  | some sources => exact ⟨sources⟩

inductive RecursiveMacroCopyProfileCaseSources (macros : List String) (holes : Holes) :
    List Tree → Nat → Type where
  | nil : RecursiveMacroCopyProfileCaseSources macros holes [] 0
  | emptyPattern (body : Tree) (tail : List Tree) (bodyAdvance tailAdvance : Nat)
      (bodyProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes body bodyAdvance)
      (tailSources : RecursiveMacroCopyProfileCaseSources macros holes tail tailAdvance) :
      RecursiveMacroCopyProfileCaseSources macros holes (.list [.list [], body] :: tail)
        (bodyAdvance + tailAdvance)
  | boundPattern (constructor : Tree) (parameters : List Tree) (body : Tree)
      (tail : List Tree) (bodyAdvance tailAdvance : Nat)
      (bodyProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes body bodyAdvance)
      (tailSources : RecursiveMacroCopyProfileCaseSources macros holes tail tailAdvance) :
      RecursiveMacroCopyProfileCaseSources macros holes
        (.list [.list (constructor :: parameters), body] :: tail)
        (parameters.length + bodyAdvance + tailAdvance)

def deriveRecursiveMacroCopyProfileCaseSources (macros : List String) (holes : Holes)
    (cases : List Tree) : Option (Σ advance,
      RecursiveMacroCopyProfileCaseSources macros holes cases advance) :=
  match cases with
  | [] => some ⟨0, .nil⟩
  | .list [.list [], body] :: tail =>
      match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes body,
          deriveRecursiveMacroCopyProfileCaseSources macros holes tail with
      | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
          some ⟨bodyAdvance + tailAdvance,
            .emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources⟩
      | _, _ => none
  | .list [.list (constructor :: parameters), body] :: tail =>
      match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes body,
          deriveRecursiveMacroCopyProfileCaseSources macros holes tail with
      | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
          some ⟨parameters.length + bodyAdvance + tailAdvance,
            .boundPattern constructor parameters body tail bodyAdvance tailAdvance
              bodyProfile tailSources⟩
      | _, _ => none
  | _ => none
termination_by recursiveMacroCopyProfileTreesMeasure cases
decreasing_by
  all_goals simp_wf
  all_goals rw [recursiveMacroCopyProfileTreesMeasure_cons]
  all_goals omega

theorem RecursiveMacroCopyProfileCaseSources.counterAdvancingAt
    (macros : List String) (holes : Holes) (cases : List Tree) (advance : Nat)
    (sources : RecursiveMacroCopyProfileCaseSources macros holes cases advance) :
    CMacroCopy.CounterAdvancingCasesAt macros holes cases advance := by
  induction sources with
  | nil => exact .nil
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources tailIH =>
      exact .emptyPattern body tail bodyAdvance tailAdvance
        bodyProfile tailIH
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources tailIH =>
      exact .boundPattern constructor parameters body tail bodyAdvance tailAdvance
        bodyProfile tailIH

/-- Compose the exact scrutinee/case counter advances for a one-row match
    whose literal head is captured by a hole. -/
theorem copyWithMacros_match_hole_default_advancingAt
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (scrutineeItems : List Tree)
    (caseBody copied : Tree) (substitutedHead : Tree)
    (scrutineeAdvance casesAdvance : Nat)
    (form : head.name = "match")
    (headHole : lookup head.name holes = some substitutedHead)
    (scrutineeProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list scrutineeItems) scrutineeAdvance)
    (casesProfile : CMacroCopy.CounterAdvancingCasesAt macros holes [caseBody]
      casesAdvance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom head, .list scrutineeItems, caseBody]) = some (copied, final)) :
    final = fresh + (scrutineeAdvance + casesAdvance) := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopy, casesCopy, _shape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_hole_head_default_parts macros fuel origin
      fresh final holes renames head scrutineeItems caseBody copied substitutedHead form
      headHole accepted
  have scrutineeAccepted : copyWithMacros macros fuel origin holes renames fresh
      (.list scrutineeItems) = some (copiedScrutinee, afterScrutinee) := by
    simpa [copyWithMacros] using scrutineeCopy
  have scrutineeCounter := scrutineeProfile fuel origin renames fresh copiedScrutinee
    afterScrutinee scrutineeAccepted
  have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros fuel origin
    holes renames afterScrutinee [caseBody] copiedCases final casesAdvance casesProfile casesCopy
  omega

/-- Compose the exact scrutinee/case counter advances for the multiple-row
    match dispatcher when its literal head is captured by a hole. -/
theorem copyWithMacros_match_hole_cases_advancingAt
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (tail : List Tree) (copied : Tree)
    (substitutedHead : Tree) (scrutineeAdvance casesAdvance : Nat)
    (form : head.name = "match")
    (headHole : lookup head.name holes = some substitutedHead)
    (scrutineeProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list scrutineeItems) scrutineeAdvance)
    (casesProfile : CMacroCopy.CounterAdvancingCasesAt macros holes
      (firstCase :: secondCase :: tail) casesAdvance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail)) =
        some (copied, final)) :
    final = fresh + (scrutineeAdvance + casesAdvance) := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopy, casesCopy, _shape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_hole_head_cases_parts macros fuel origin
      fresh final holes renames head scrutineeItems firstCase secondCase tail copied
      substitutedHead form headHole accepted
  have scrutineeAccepted : copyWithMacros macros fuel origin holes renames fresh
      (.list scrutineeItems) = some (copiedScrutinee, afterScrutinee) := by
    simpa [copyWithMacros] using scrutineeCopy
  have scrutineeCounter := scrutineeProfile fuel origin renames fresh copiedScrutinee
    afterScrutinee scrutineeAccepted
  have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros fuel origin
    holes renames afterScrutinee (firstCase :: secondCase :: tail) copiedCases final
    casesAdvance casesProfile casesCopy
  omega

/-- Counter profile for a dedicated match initializer. It follows the actual
dispatcher decomposition, including the case where `match` is captured as a
hole, and composes scrutinee and case-row advances in order. -/
def deriveRecursiveMacroCopyProfileMatchCounterEvidence (macros : List String)
    (holes : Holes) (tree : Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
  match tree with
  | .list [.atom head, .list scrutineeItems, caseBody] =>
      if form : head.name = "match" then
        if notMacro : macros.contains head.name = false then
          if notHole : (lookup head.name holes).isNone = true then
            match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes
                    (.list scrutineeItems),
                deriveRecursiveMacroCopyProfileCaseSources macros holes [caseBody] with
            | some ⟨scrutineeAdvance, scrutineeProfile⟩, some ⟨casesAdvance, casesProfile⟩ =>
                some ⟨scrutineeAdvance + casesAdvance, by
                  intro fuel origin renames fresh copied final accepted
                  cases fuel with
                  | zero => simp [copyWithMacros, operations] at accepted
                  | succ childFuel =>
                      obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
                        scrutineeCopy, casesCopy, _shape⟩ :=
                        NLisp.MacroTermination.copyWithMacros_match_default_parts macros
                          childFuel origin fresh final holes renames head scrutineeItems caseBody
                          copied form notMacro notHole accepted
                      have scrutineeAccepted : copyWithMacros macros childFuel origin holes
                          renames fresh (.list scrutineeItems) =
                          some (copiedScrutinee, afterScrutinee) := by
                        simpa [copyWithMacros] using scrutineeCopy
                      have scrutineeCounter := scrutineeProfile childFuel origin renames fresh
                        copiedScrutinee afterScrutinee scrutineeAccepted
                      have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter
                        macros childFuel origin holes renames afterScrutinee [caseBody]
                        copiedCases final casesAdvance
                        (casesProfile.counterAdvancingAt macros holes [caseBody] casesAdvance)
                        casesCopy
                      rw [casesCounter, scrutineeCounter]
                      omega
                  ⟩
            | _, _ => none
          else
            match holeLookup : lookup head.name holes with
            | none => none
            | some substitutedHead =>
                match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes
                        (.list scrutineeItems),
                    deriveRecursiveMacroCopyProfileCaseSources macros holes [caseBody] with
                | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                    some ⟨casesAdvance, casesProfile⟩ =>
                    some ⟨scrutineeAdvance + casesAdvance, by
                      intro fuel origin renames fresh copied final accepted
                      cases fuel with
                      | zero => simp [copyWithMacros, operations] at accepted
                      | succ childFuel =>
                          have headHole : lookup head.name holes = some substitutedHead :=
                            holeLookup
                          exact copyWithMacros_match_hole_default_advancingAt macros childFuel
                            origin fresh final holes renames head scrutineeItems caseBody copied
                            substitutedHead scrutineeAdvance casesAdvance form headHole
                            scrutineeProfile
                            (casesProfile.counterAdvancingAt macros holes [caseBody]
                              casesAdvance) accepted
                    ⟩
                | _, _ => none
        else if isHole : (lookup head.name holes).isSome = true then
          match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes
                  (.list scrutineeItems),
              deriveRecursiveMacroCopyProfileCaseSources macros holes [caseBody] with
          | some ⟨scrutineeAdvance, scrutineeProfile⟩, some ⟨casesAdvance, casesProfile⟩ =>
              match holeLookup : lookup head.name holes with
              | none => none
              | some substitutedHead =>
                  some ⟨scrutineeAdvance + casesAdvance, by
                    intro fuel origin renames fresh copied final accepted
                    cases fuel with
                    | zero => simp [copyWithMacros, operations] at accepted
                    | succ childFuel =>
                        have matchHole : lookup head.name holes = some substitutedHead :=
                          holeLookup
                        obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
                          scrutineeCopy, casesCopy, _shape⟩ :=
                          NLisp.MacroTermination.copyWithMacros_match_hole_head_default_parts
                            macros childFuel origin fresh final holes renames head scrutineeItems
                            caseBody copied substitutedHead form matchHole accepted
                        have scrutineeAccepted : copyWithMacros macros childFuel origin holes
                            renames fresh (.list scrutineeItems) =
                            some (copiedScrutinee, afterScrutinee) := by
                          simpa [copyWithMacros] using scrutineeCopy
                        have scrutineeCounter := scrutineeProfile childFuel origin renames fresh
                          copiedScrutinee afterScrutinee scrutineeAccepted
                        have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter
                          macros childFuel origin holes renames afterScrutinee [caseBody]
                          copiedCases final casesAdvance
                          (casesProfile.counterAdvancingAt macros holes [caseBody] casesAdvance)
                          casesCopy
                        rw [casesCounter, scrutineeCounter]
                        omega
                    ⟩
          | _, _ => none
        else none
      else none
  | .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail) =>
      if form : head.name = "match" then
        if notMacro : macros.contains head.name = false then
          if notHole : (lookup head.name holes).isNone = true then
            match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes
                    (.list scrutineeItems),
                deriveRecursiveMacroCopyProfileCaseSources macros holes
                    (firstCase :: secondCase :: tail) with
            | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                some ⟨casesAdvance, casesProfile⟩ =>
                some ⟨scrutineeAdvance + casesAdvance, by
                  intro fuel origin renames fresh copied final accepted
                  cases fuel with
                  | zero => simp [copyWithMacros, operations] at accepted
                  | succ childFuel =>
                      obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
                        scrutineeCopy, casesCopy, _shape⟩ :=
                        NLisp.MacroTermination.copyWithMacros_match_cases_parts macros
                          childFuel origin fresh final holes renames head scrutineeItems
                          firstCase secondCase tail copied form notMacro notHole accepted
                      have scrutineeAccepted : copyWithMacros macros childFuel origin holes
                          renames fresh (.list scrutineeItems) =
                          some (copiedScrutinee, afterScrutinee) := by
                        simpa [copyWithMacros] using scrutineeCopy
                      have scrutineeCounter := scrutineeProfile childFuel origin renames fresh
                        copiedScrutinee afterScrutinee scrutineeAccepted
                      have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter
                        macros childFuel origin holes renames afterScrutinee
                        (firstCase :: secondCase :: tail) copiedCases final casesAdvance
                        (casesProfile.counterAdvancingAt macros holes
                          (firstCase :: secondCase :: tail) casesAdvance) casesCopy
                      rw [casesCounter, scrutineeCounter]
                      omega
                  ⟩
            | _, _ => none
          else
            match holeLookup : lookup head.name holes with
            | none => none
            | some substitutedHead =>
                match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes
                        (.list scrutineeItems),
                    deriveRecursiveMacroCopyProfileCaseSources macros holes
                        (firstCase :: secondCase :: tail) with
                | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                    some ⟨casesAdvance, casesProfile⟩ =>
                    some ⟨scrutineeAdvance + casesAdvance, by
                      intro fuel origin renames fresh copied final accepted
                      cases fuel with
                      | zero => simp [copyWithMacros, operations] at accepted
                      | succ childFuel =>
                          have headHole : lookup head.name holes = some substitutedHead :=
                            holeLookup
                          exact copyWithMacros_match_hole_cases_advancingAt macros childFuel
                            origin fresh final holes renames head scrutineeItems firstCase
                            secondCase tail copied substitutedHead scrutineeAdvance casesAdvance
                            form headHole scrutineeProfile
                            (casesProfile.counterAdvancingAt macros holes
                              (firstCase :: secondCase :: tail) casesAdvance) accepted
                    ⟩
                | _, _ => none
        else if isHole : (lookup head.name holes).isSome = true then
          match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes
                  (.list scrutineeItems),
              deriveRecursiveMacroCopyProfileCaseSources macros holes
                  (firstCase :: secondCase :: tail) with
          | some ⟨scrutineeAdvance, scrutineeProfile⟩,
              some ⟨casesAdvance, casesProfile⟩ =>
              match holeLookup : lookup head.name holes with
              | none => none
              | some substitutedHead =>
                  some ⟨scrutineeAdvance + casesAdvance, by
                    intro fuel origin renames fresh copied final accepted
                    cases fuel with
                    | zero => simp [copyWithMacros, operations] at accepted
                    | succ childFuel =>
                        have matchHole : lookup head.name holes = some substitutedHead :=
                          holeLookup
                        obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
                          scrutineeCopy, casesCopy, _shape⟩ :=
                          NLisp.MacroTermination.copyWithMacros_match_hole_head_cases_parts
                            macros childFuel origin fresh final holes renames head
                            scrutineeItems firstCase secondCase tail copied substitutedHead
                            form matchHole accepted
                        have scrutineeAccepted : copyWithMacros macros childFuel origin holes
                            renames fresh (.list scrutineeItems) =
                            some (copiedScrutinee, afterScrutinee) := by
                          simpa [copyWithMacros] using scrutineeCopy
                        have scrutineeCounter := scrutineeProfile childFuel origin renames fresh
                          copiedScrutinee afterScrutinee scrutineeAccepted
                        have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter
                          macros childFuel origin holes renames afterScrutinee
                          (firstCase :: secondCase :: tail) copiedCases final casesAdvance
                          (casesProfile.counterAdvancingAt macros holes
                            (firstCase :: secondCase :: tail) casesAdvance) casesCopy
                        rw [casesCounter, scrutineeCounter]
                        omega
                    ⟩
          | _, _ => none
        else none
      else none
  | _ => none

/- Extend the existing let schedule with the already-proved match-aware body
   profile. Binding initializers retain the ordinary profile, so each recursive
   component is backed by the same typed copier decomposition as `let`. -/
def deriveRecursiveMacroCopyProfileLetMatchBodyCounterEvidence
    (macros : List String) (holes : Holes) (tree : Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
  match tree with
  | .list [.atom head, .list bindings, body] =>
      if letForm : head.name = "let" then
        if notMacro : macros.contains head.name = false then
          if notHole : (lookup head.name holes).isNone = true then
            match names : bindingNames bindings with
            | none => none
            | some originalNames =>
                if distinct : Lexical.distinctNames originalNames = true then
                  match deriveRecursiveMacroCopyProfileBindingSources macros holes bindings,
                      (match deriveRecursiveMacroCopyProfileInitializerCounterEvidence
                          macros holes body with
                        | some evidence => some evidence
                        | none => deriveRecursiveMacroCopyProfileMatchCounterEvidence
                            macros holes body) with
                  | some ⟨bindingsAdvance, bindingSources⟩,
                      some ⟨bodyAdvance, bodyProfile⟩ =>
                      some ⟨bindingsAdvance + bodyAdvance, by
                        intro fuel origin renames fresh copied final accepted
                        cases fuel with
                        | zero => simp [copyWithMacros, operations] at accepted
                        | succ childFuel =>
                            exact NLisp.MacroTermination.copyWithMacros_let_advancingAt_body_final_counter
                              macros childFuel origin fresh final holes renames head bindings
                              body copied originalNames bindingsAdvance bodyAdvance letForm
                              notMacro notHole names distinct
                              (bindingSources.counterAdvancingAt macros holes bindings
                                bindingsAdvance)
                              bodyProfile accepted
                      ⟩
                  | _, _ => none
                else none
          else none
        else none
      else none
  | _ => none

def deriveRecursiveMacroCopyProfileLetHoleMatchBodyCounterEvidence
    (macros : List String) (holes : Holes) (tree : Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
  match tree with
  | .list [.atom head, .list bindings, body] =>
      if letForm : head.name = "let" then
        match headHole : lookup head.name holes with
        | none => none
        | some substitutedHead =>
            match names : bindingNames bindings with
            | none => none
            | some originalNames =>
                if distinct : Lexical.distinctNames originalNames = true then
                  match deriveRecursiveMacroCopyProfileBindingSources macros holes bindings,
                      (match deriveRecursiveMacroCopyProfileInitializerCounterEvidence
                          macros holes body with
                        | some evidence => some evidence
                        | none => deriveRecursiveMacroCopyProfileMatchCounterEvidence
                            macros holes body) with
                  | some ⟨bindingsAdvance, bindingSources⟩,
                      some ⟨bodyAdvance, bodyProfile⟩ =>
                      some ⟨bindingsAdvance + bodyAdvance, by
                        intro fuel origin renames fresh copied final accepted
                        cases fuel with
                        | zero => simp [copyWithMacros, operations] at accepted
                        | succ childFuel =>
                            exact NLisp.MacroTermination.copyWithMacros_let_hole_head_advancingAt_body_final_counter
                              macros childFuel origin fresh final holes renames head bindings
                              body copied originalNames bindingsAdvance bodyAdvance
                              substitutedHead letForm headHole names distinct
                              (bindingSources.counterAdvancingAt macros holes bindings
                                bindingsAdvance)
                              bodyProfile accepted
                      ⟩
                  | _, _ => none
                else none
      else none
  | _ => none

def deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch
    (macros : List String) (holes : Holes) (tree : Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
  match deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes tree with
  | some evidence => some evidence
  | none =>
      match deriveRecursiveMacroCopyProfileMatchCounterEvidence macros holes tree with
      | some evidence => some evidence
      | none =>
          match deriveRecursiveMacroCopyProfileLetMatchBodyCounterEvidence macros holes tree with
          | some evidence => some evidence
          | none => deriveRecursiveMacroCopyProfileLetHoleMatchBodyCounterEvidence
              macros holes tree

theorem deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch_correct
    (macros : List String) (holes : Holes) (tree : Tree)
    (accepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch macros holes tree).isSome =
        true) :
    Nonempty (Σ' advance,
      CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) := by
  cases derived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch
      macros holes tree with
  | none => simp [derived] at accepted
  | some profile => exact ⟨profile⟩

/-- A successful root macro expansion whose template is accepted by the
    executable counter-profile classifier cannot move C's fresh counter
    backwards. This turns the checker-derived copy profile into a state-level
    fact suitable for transporting encoded scope bounds along a C edge. -/
theorem RootExpansionEvidence.final_ge_fresh_ofDerivedCounterProfile
    {rules : List (Nat × Tree)} {fuel fresh final : Nat}
    {input output : Tree}
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      rules fuel fresh input output final)
    (classified :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch
        (macroNames rules) root.holes root.template).isSome = true) :
    fresh ≤ final := by
  obtain ⟨advance, profile⟩ :=
    deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch_correct
      (macroNames rules) root.holes root.template classified
  have exactAdvance := profile fuel root.origin [] fresh output final root.copied
  omega

def deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch (macros : List String)
    (holes : Holes) (bindings : List Tree) : Option (Σ advance,
      RecursiveMacroCopyProfileBindingSources macros holes bindings advance) :=
  match bindings with
  | [] => some ⟨0, .nil⟩
  | .list [.list [name, type], value] :: tail =>
      match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch macros holes value,
          deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch macros holes tail with
      | some ⟨valueAdvance, valueProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
          some ⟨valueAdvance + 1 + tailAdvance,
            .cons name type value tail valueAdvance tailAdvance valueProfile tailSources⟩
      | _, _ => none
  | _ => none
termination_by recursiveMacroCopyProfileTreesMeasure bindings
decreasing_by
  all_goals simp_wf
  all_goals rw [recursiveMacroCopyProfileTreesMeasure_cons]
  all_goals omega

theorem deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch_correct
    (macros : List String) (holes : Holes) (bindings : List Tree)
    (accepted :
      (deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch macros holes bindings).isSome =
        true) :
    Nonempty (Σ advance,
      RecursiveMacroCopyProfileBindingSources macros holes bindings advance) := by
  cases derived : deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch
      macros holes bindings with
  | none => simp [derived] at accepted
  | some sources => exact ⟨sources⟩

theorem copyWithMacros_match_default_advancingAt
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (scrutineeItems : List Tree)
    (caseBody copied : Tree) (scrutineeAdvance casesAdvance : Nat)
    (form : head.name = "match") (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (scrutineeProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list scrutineeItems) scrutineeAdvance)
    (casesProfile : CMacroCopy.CounterAdvancingCasesAt macros holes [caseBody] casesAdvance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom head, .list scrutineeItems, caseBody]) = some (copied, final)) :
    final = fresh + (scrutineeAdvance + casesAdvance) := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopy, casesCopy, _shape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_default_parts macros fuel origin fresh final
      holes renames head scrutineeItems caseBody copied form notMacro notHole accepted
  have scrutineeAccepted : copyWithMacros macros fuel origin holes renames fresh
      (.list scrutineeItems) = some (copiedScrutinee, afterScrutinee) := by
    simpa [copyWithMacros] using scrutineeCopy
  have scrutineeCounter := scrutineeProfile fuel origin renames fresh copiedScrutinee
    afterScrutinee scrutineeAccepted
  have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros fuel origin
    holes renames afterScrutinee [caseBody] copiedCases final casesAdvance casesProfile casesCopy
  omega

theorem copyWithMacros_match_cases_advancingAt
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (tail : List Tree) (copied : Tree)
    (scrutineeAdvance casesAdvance : Nat)
    (form : head.name = "match") (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (scrutineeProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list scrutineeItems) scrutineeAdvance)
    (casesProfile : CMacroCopy.CounterAdvancingCasesAt macros holes
      (firstCase :: secondCase :: tail) casesAdvance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail)) =
        some (copied, final)) :
    final = fresh + (scrutineeAdvance + casesAdvance) := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopy, casesCopy, _shape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_cases_parts macros fuel origin fresh final
      holes renames head scrutineeItems firstCase secondCase tail copied form notMacro notHole
      accepted
  have scrutineeAccepted : copyWithMacros macros fuel origin holes renames fresh
      (.list scrutineeItems) = some (copiedScrutinee, afterScrutinee) := by
    simpa [copyWithMacros] using scrutineeCopy
  have scrutineeCounter := scrutineeProfile fuel origin renames fresh copiedScrutinee
    afterScrutinee scrutineeAccepted
  have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros fuel origin
    holes renames afterScrutinee (firstCase :: secondCase :: tail) copiedCases final casesAdvance
    casesProfile casesCopy
  omega

/-- Successor-fuel counter composition for the generic multi-case match
dispatcher with any scrutinee tree, including atomic scrutinees. -/
theorem copyWithMacros_match_tree_cases_advancingAt
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (scrutinee : Tree)
    (firstCase secondCase : Tree) (tail : List Tree) (copied : Tree)
    (scrutineeAdvance casesAdvance : Nat)
    (form : head.name = "match") (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (scrutineeProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes
      scrutinee scrutineeAdvance)
    (casesProfile : CMacroCopy.CounterAdvancingCasesAt macros holes
      (firstCase :: secondCase :: tail) casesAdvance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list (.atom head :: scrutinee :: firstCase :: secondCase :: tail)) =
        some (copied, final)) :
    final = fresh + (scrutineeAdvance + casesAdvance) := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopy, casesCopy, _shape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_tree_cases_parts macros fuel origin fresh final
      holes renames head scrutinee firstCase secondCase tail copied form notMacro notHole accepted
  have scrutineeAccepted : copyWithMacros macros fuel origin holes renames fresh scrutinee =
      some (copiedScrutinee, afterScrutinee) := by
    simpa [copyWithMacros] using scrutineeCopy
  have scrutineeCounter := scrutineeProfile fuel origin renames fresh copiedScrutinee
    afterScrutinee scrutineeAccepted
  have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros fuel origin
    holes renames afterScrutinee (firstCase :: secondCase :: tail) copiedCases final casesAdvance
    casesProfile casesCopy
  omega

/-- The arbitrary-scrutinee counter composition also covers match heads
captured by the hole environment. -/
theorem copyWithMacros_match_hole_tree_cases_advancingAt
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (scrutinee : Tree)
    (firstCase secondCase : Tree) (tail : List Tree) (copied : Tree)
    (substitutedHead : Tree) (scrutineeAdvance casesAdvance : Nat)
    (form : head.name = "match")
    (headHole : lookup head.name holes = some substitutedHead)
    (scrutineeProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes
      scrutinee scrutineeAdvance)
    (casesProfile : CMacroCopy.CounterAdvancingCasesAt macros holes
      (firstCase :: secondCase :: tail) casesAdvance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list (.atom head :: scrutinee :: firstCase :: secondCase :: tail)) =
        some (copied, final)) :
    final = fresh + (scrutineeAdvance + casesAdvance) := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopy, casesCopy, _shape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_cases_parts macros fuel origin
      fresh final holes renames head scrutinee firstCase secondCase tail copied substitutedHead
      form headHole accepted
  have scrutineeAccepted : copyWithMacros macros fuel origin holes renames fresh scrutinee =
      some (copiedScrutinee, afterScrutinee) := by
    simpa [copyWithMacros] using scrutineeCopy
  have scrutineeCounter := scrutineeProfile fuel origin renames fresh copiedScrutinee
    afterScrutinee scrutineeAccepted
  have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros fuel origin
    holes renames afterScrutinee (firstCase :: secondCase :: tail) copiedCases final casesAdvance
    casesProfile casesCopy
  omega

/-- Successor-fuel counter composition for the one-case match path with any
scrutinee tree, including atomic scrutinees. -/
theorem copyWithMacros_match_tree_default_advancingAt
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (scrutinee caseBody copied : Tree)
    (scrutineeAdvance casesAdvance : Nat)
    (form : head.name = "match") (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (scrutineeProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes
      scrutinee scrutineeAdvance)
    (casesProfile : CMacroCopy.CounterAdvancingCasesAt macros holes [caseBody] casesAdvance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom head, scrutinee, caseBody]) = some (copied, final)) :
    final = fresh + (scrutineeAdvance + casesAdvance) := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopy, casesCopy, _shape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_tree_default_parts macros fuel origin fresh final
      holes renames head scrutinee caseBody copied form notMacro notHole accepted
  have scrutineeAccepted : copyWithMacros macros fuel origin holes renames fresh scrutinee =
      some (copiedScrutinee, afterScrutinee) := by
    simpa [copyWithMacros] using scrutineeCopy
  have scrutineeCounter := scrutineeProfile fuel origin renames fresh copiedScrutinee
    afterScrutinee scrutineeAccepted
  have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros fuel origin
    holes renames afterScrutinee [caseBody] copiedCases final casesAdvance casesProfile casesCopy
  omega

/-- The one-case arbitrary-scrutinee counter composition also covers a match
head captured by the hole environment. -/
theorem copyWithMacros_match_hole_tree_default_advancingAt
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (scrutinee caseBody copied : Tree)
    (substitutedHead : Tree) (scrutineeAdvance casesAdvance : Nat)
    (form : head.name = "match")
    (headHole : lookup head.name holes = some substitutedHead)
    (scrutineeProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes
      scrutinee scrutineeAdvance)
    (casesProfile : CMacroCopy.CounterAdvancingCasesAt macros holes [caseBody] casesAdvance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom head, scrutinee, caseBody]) = some (copied, final)) :
    final = fresh + (scrutineeAdvance + casesAdvance) := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopy, casesCopy, _shape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_default_parts macros fuel origin
      fresh final holes renames head scrutinee caseBody copied substitutedHead form headHole
      accepted
  have scrutineeAccepted : copyWithMacros macros fuel origin holes renames fresh scrutinee =
      some (copiedScrutinee, afterScrutinee) := by
    simpa [copyWithMacros] using scrutineeCopy
  have scrutineeCounter := scrutineeProfile fuel origin renames fresh copiedScrutinee
    afterScrutinee scrutineeAccepted
  have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros fuel origin
    holes renames afterScrutinee [caseBody] copiedCases final casesAdvance casesProfile casesCopy
  omega

/- A second-pass let classifier uses the already-built match-aware binding
   fold. Keeping it after that fold avoids duplicating its recursive proof and
   makes successful match initializers available in every let binding row. -/
mutual
  def deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeep
      (macros : List String) (holes : Holes) (tree : Tree) :
      Option (Σ' advance,
        CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
    match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch macros holes tree with
    | some evidence => some evidence
    | none =>
        match tree with
        | .list [.atom head, .list bindings, body] =>
            if letForm : head.name = "let" then
              match headHole : lookup head.name holes with
              | some substitutedHead =>
                  match names : bindingNames bindings with
                  | none => none
                  | some originalNames =>
                      if distinct : Lexical.distinctNames originalNames = true then
                        match deriveRecursiveMacroCopyProfileBindingCounterSourcesDeep
                            macros holes bindings,
                            deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeep
                              macros holes body with
                        | some ⟨bindingsAdvance, bindingSources⟩,
                            some ⟨bodyAdvance, bodyProfile⟩ =>
                            some ⟨bindingsAdvance + bodyAdvance, by
                              intro fuel origin renames fresh copied final accepted
                              cases fuel with
                              | zero => simp [copyWithMacros, operations] at accepted
                              | succ childFuel =>
                                  exact NLisp.MacroTermination.copyWithMacros_let_hole_head_advancingAt_body_final_counter
                                    macros childFuel origin fresh final holes renames head bindings
                                    body copied originalNames bindingsAdvance bodyAdvance
                                    substitutedHead letForm headHole names distinct
                                    (bindingSources.counterAdvancingAt macros holes bindings
                                      bindingsAdvance)
                                    bodyProfile accepted
                            ⟩
                        | _, _ => none
                      else none
              | none =>
                  if notMacro : macros.contains head.name = false then
                    match names : bindingNames bindings with
                    | none => none
                    | some originalNames =>
                        if distinct : Lexical.distinctNames originalNames = true then
                          match deriveRecursiveMacroCopyProfileBindingCounterSourcesDeep
                              macros holes bindings,
                              deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeep
                                macros holes body with
                          | some ⟨bindingsAdvance, bindingSources⟩,
                              some ⟨bodyAdvance, bodyProfile⟩ =>
                              some ⟨bindingsAdvance + bodyAdvance, by
                                intro fuel origin renames fresh copied final accepted
                                cases fuel with
                                | zero => simp [copyWithMacros, operations] at accepted
                                | succ childFuel =>
                                    exact NLisp.MacroTermination.copyWithMacros_let_advancingAt_body_final_counter
                                      macros childFuel origin fresh final holes renames head
                                      bindings body copied originalNames bindingsAdvance bodyAdvance
                                      letForm notMacro (by simp [headHole]) names distinct
                                      (bindingSources.counterAdvancingAt macros holes bindings
                                        bindingsAdvance)
                                      bodyProfile accepted
                              ⟩
                          | _, _ => none
                        else none
                  else none
            else none
        | _ => none
    termination_by recursiveMacroCopyProfileTreeMeasure tree
    decreasing_by
      all_goals simp_wf
      all_goals first
      | simpa [recursiveMacroCopyProfileTreeMeasure,
          recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1] using
            recursiveMacroCopyProfileTreesMeasure_lt_let head bindings body
      | simp [recursiveMacroCopyProfileTreeMeasure,
          recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1]
        omega

  def deriveRecursiveMacroCopyProfileBindingCounterSourcesDeep
      (macros : List String) (holes : Holes) (bindings : List Tree) :
      Option (Σ advance,
        RecursiveMacroCopyProfileBindingSources macros holes bindings advance) :=
    match bindings with
    | [] => some ⟨0, .nil⟩
    | .list [.list [name, type], value] :: tail =>
        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeep macros holes value,
            deriveRecursiveMacroCopyProfileBindingCounterSourcesDeep macros holes tail with
        | some ⟨valueAdvance, valueProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
            some ⟨valueAdvance + 1 + tailAdvance,
              .cons name type value tail valueAdvance tailAdvance valueProfile tailSources⟩
        | _, _ => none
    | _ => none
    termination_by recursiveMacroCopyProfileTreesMeasure bindings
    decreasing_by
      all_goals simp_wf
      all_goals first
      | simpa [recursiveMacroCopyProfileTreeMeasure,
          recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1] using
            recursiveMacroCopyProfileTreesMeasure_lt_let head bindings body
      | simp [recursiveMacroCopyProfileTreeMeasure,
          recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1]
        omega
end

mutual
  def deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
      (macros : List String) (holes : Holes) (tree : Tree) :
      Option (Σ' advance,
        CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
    match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeep macros holes tree with
    | some evidence => some evidence
    | none =>
        match tree with
        | .list [.atom head, .list scrutineeItems, caseBody] =>
            if form : head.name = "match" then
              match headHole : lookup head.name holes with
              | some substitutedHead =>
                  match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
                          macros holes (.list scrutineeItems),
                      deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMatch macros holes
                          [caseBody] with
                  | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                      some ⟨casesAdvance, casesProfile⟩ =>
                      some ⟨scrutineeAdvance + casesAdvance, by
                        intro fuel origin renames fresh copied final accepted
                        cases fuel with
                        | zero => simp [copyWithMacros, operations] at accepted
                        | succ childFuel =>
                            exact copyWithMacros_match_hole_default_advancingAt macros childFuel
                              origin fresh final holes renames head scrutineeItems caseBody copied
                              substitutedHead scrutineeAdvance casesAdvance form headHole
                              scrutineeProfile
                              (casesProfile.counterAdvancingAt macros holes [caseBody] casesAdvance)
                              accepted
                      ⟩
                  | _, _ => none
              | none =>
                  if notMacro : macros.contains head.name = false then
                    match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
                            macros holes (.list scrutineeItems),
                        deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMatch macros holes
                            [caseBody] with
                    | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                        some ⟨casesAdvance, casesProfile⟩ =>
                        some ⟨scrutineeAdvance + casesAdvance, by
                          intro fuel origin renames fresh copied final accepted
                          cases fuel with
                          | zero => simp [copyWithMacros, operations] at accepted
                          | succ childFuel =>
                              exact copyWithMacros_match_default_advancingAt macros childFuel
                                origin fresh final holes renames head scrutineeItems caseBody
                                copied scrutineeAdvance casesAdvance form notMacro
                                (by simp [headHole]) scrutineeProfile
                                (casesProfile.counterAdvancingAt macros holes [caseBody]
                                  casesAdvance) accepted
                        ⟩
                    | _, _ => none
                  else none
            else none
        | .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail) =>
            if form : head.name = "match" then
              match headHole : lookup head.name holes with
              | some substitutedHead =>
                  match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
                          macros holes (.list scrutineeItems),
                      deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMatch macros holes
                          (firstCase :: secondCase :: tail) with
                  | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                      some ⟨casesAdvance, casesProfile⟩ =>
                      some ⟨scrutineeAdvance + casesAdvance, by
                        intro fuel origin renames fresh copied final accepted
                        cases fuel with
                        | zero => simp [copyWithMacros, operations] at accepted
                        | succ childFuel =>
                            exact copyWithMacros_match_hole_cases_advancingAt macros childFuel
                              origin fresh final holes renames head scrutineeItems firstCase
                              secondCase tail copied substitutedHead scrutineeAdvance casesAdvance
                              form headHole scrutineeProfile
                              (casesProfile.counterAdvancingAt macros holes
                                (firstCase :: secondCase :: tail) casesAdvance) accepted
                      ⟩
                  | _, _ => none
              | none =>
                  if notMacro : macros.contains head.name = false then
                    match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
                            macros holes (.list scrutineeItems),
                        deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMatch macros holes
                            (firstCase :: secondCase :: tail) with
                    | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                        some ⟨casesAdvance, casesProfile⟩ =>
                        some ⟨scrutineeAdvance + casesAdvance, by
                          intro fuel origin renames fresh copied final accepted
                          cases fuel with
                          | zero => simp [copyWithMacros, operations] at accepted
                          | succ childFuel =>
                              exact copyWithMacros_match_cases_advancingAt macros childFuel
                                origin fresh final holes renames head scrutineeItems firstCase
                                secondCase tail copied scrutineeAdvance casesAdvance form notMacro
                                (by simp [headHole]) scrutineeProfile
                                (casesProfile.counterAdvancingAt macros holes
                                  (firstCase :: secondCase :: tail) casesAdvance) accepted
                        ⟩
                    | _, _ => none
                  else none
            else none
        | _ => none
    termination_by recursiveMacroCopyProfileTreeMeasure tree
    decreasing_by
      all_goals simp_wf
      all_goals simp [recursiveMacroCopyProfileTreeMeasure,
        recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1,
        recursiveMacroCopyProfileTreesMeasure_cons]
      all_goals omega

  def deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMatch
      (macros : List String) (holes : Holes) (cases : List Tree) :
      Option (Σ advance, RecursiveMacroCopyProfileCaseSources macros holes cases advance) :=
    match cases with
    | [] => some ⟨0, .nil⟩
    | .list [.list [], body] :: tail =>
        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
                macros holes body,
            deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMatch macros holes tail with
        | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
            some ⟨bodyAdvance + tailAdvance,
              .emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources⟩
        | _, _ => none
    | .list [.list (constructor :: parameters), body] :: tail =>
        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
                macros holes body,
            deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMatch macros holes tail with
        | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
            some ⟨parameters.length + bodyAdvance + tailAdvance,
              .boundPattern constructor parameters body tail bodyAdvance tailAdvance
                bodyProfile tailSources⟩
        | _, _ => none
    | _ => none
    termination_by recursiveMacroCopyProfileTreesMeasure cases
    decreasing_by
      all_goals simp_wf
      all_goals simp [recursiveMacroCopyProfileTreeMeasure,
        recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1,
        recursiveMacroCopyProfileTreesMeasure_cons]
      all_goals omega
end

theorem deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch_correct
    (macros : List String) (holes : Holes) (tree : Tree)
    (accepted : (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
      macros holes tree).isSome = true) :
    Nonempty (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) := by
  cases derived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
      macros holes tree with
  | none => simp [derived] at accepted
  | some profile => exact ⟨profile⟩

def deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithLambda
    (macros : List String) (holes : Holes) (tree : Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
  match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMatch
      macros holes tree with
  | some evidence => some evidence
  | none =>
      match tree with
      | .list [.atom head, .list parameters, result, body] =>
          if form : head.name = "lambda" then
            match names : parameterNames parameters with
            | none => none
            | some originalNames =>
                if distinct : Lexical.distinctNames originalNames = true then
                  match headHole : lookup head.name holes with
                  | some substitutedHead =>
                      match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithLambda
                          macros holes body with
                      | none => none
                      | some ⟨bodyAdvance, bodyProfile⟩ =>
                          some ⟨parameters.length + bodyAdvance, by
                            intro fuel origin renames fresh copied final accepted
                            cases fuel with
                            | zero => simp [copyWithMacros, operations] at accepted
                            | succ childFuel =>
                                obtain ⟨copiedParameters, names, next, copiedBody,
                                  parameterCopy, bodyCopy, _shape⟩ :=
                                  NLisp.MacroTermination.copyWithMacros_lambda_hole_head_parts
                                    macros childFuel origin fresh final holes renames head
                                    parameters result body copied originalNames substitutedHead
                                    form headHole names distinct accepted
                                have parameterCounter := copyParameters_counter_with_macros macros
                                  childFuel holes renames fresh parameters copiedParameters names
                                  next parameterCopy
                                have bodyAccepted : copyWithMacros macros childFuel origin holes
                                    names next body = some (copiedBody, final) := by
                                  simpa [copyWithMacros] using bodyCopy
                                have bodyCounter := bodyProfile childFuel origin names next copiedBody
                                  final bodyAccepted
                                omega
                          ⟩
                  | none =>
                      if notMacro : macros.contains head.name = false then
                        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithLambda
                            macros holes body with
                        | none => none
                        | some ⟨bodyAdvance, bodyProfile⟩ =>
                            some ⟨parameters.length + bodyAdvance, by
                              intro fuel origin renames fresh copied final accepted
                              cases fuel with
                              | zero => simp [copyWithMacros, operations] at accepted
                              | succ childFuel =>
                                  exact NLisp.MacroTermination.copyWithMacros_lambda_advancingAt_body_final_counter
                                    macros childFuel origin fresh final holes renames head parameters
                                    result body copied originalNames bodyAdvance form notMacro
                                    (by simp [headHole]) names distinct bodyProfile accepted
                            ⟩
                      else none
                else none
          else none
      | _ => none
termination_by recursiveMacroCopyProfileTreeMeasure tree
decreasing_by
  all_goals simp_wf
  all_goals simp [recursiveMacroCopyProfileTreeMeasure, Tree.rec]
  all_goals omega

def neutralListCounterEvidence (macros : List String) (holes : Holes)
    (items : List Tree) (advance : Nat)
    (headSafe : CMacroCopy.counterNeutralListHead macros items = true)
    (childrenProfile : CMacroCopy.CounterAdvancingTreesAt macros holes items advance) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes (.list items) advance := by
  intro fuel origin renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      change (operations macros (childFuel + 1)).copy origin holes renames fresh
        (.list items) = some (copied, final) at accepted
      rw [copyNeutralList_uses_copyMany macros childFuel origin holes renames fresh items headSafe]
        at accepted
      cases copyManyResult : (operations macros childFuel).copyMany origin holes renames fresh items with
      | none => simp [copyManyResult] at accepted
      | some pair =>
          rcases pair with ⟨copiedItems, next⟩
          simp [copyManyResult] at accepted
          rcases accepted with ⟨outputEq, finalEq⟩
          subst copied
          subst final
          have acceptedMany : copyManyWithMacros macros childFuel origin holes renames fresh items =
              some (copiedItems, next) := by
            simp [copyManyWithMacros, copyManyResult]
          exact copyManyWithMacros_advancingAt_counter macros childFuel origin holes renames fresh
            items copiedItems next advance childrenProfile acceptedMany

def copyManyBasedListCounterEvidence (macros : List String) (holes : Holes)
    (items : List Tree) (advance : Nat)
    (copyViaMany : ∀ (fuel origin : Nat) (renames : Renames) (fresh : Nat),
      (operations macros (fuel + 1)).copy origin holes renames fresh (.list items) = (do
        let (copies, final) ←
          (operations macros fuel).copyMany origin holes renames fresh items
        pure (.list copies, final)))
    (childrenProfile : CMacroCopy.CounterAdvancingTreesAt macros holes items advance) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes (.list items) advance := by
  intro fuel origin renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      change (operations macros (childFuel + 1)).copy origin holes renames fresh
        (.list items) = some (copied, final) at accepted
      rw [copyViaMany childFuel origin renames fresh] at accepted
      cases copyManyResult :
          (operations macros childFuel).copyMany origin holes renames fresh items with
      | none => simp [copyManyResult] at accepted
      | some pair =>
          rcases pair with ⟨copiedItems, next⟩
          simp [copyManyResult] at accepted
          rcases accepted with ⟨outputEq, finalEq⟩
          subst copied
          subst final
          have acceptedMany : copyManyWithMacros macros childFuel origin holes renames fresh items =
              some (copiedItems, next) := by
            simp [copyManyWithMacros, copyManyResult]
          exact copyManyWithMacros_advancingAt_counter macros childFuel origin holes renames fresh
            items copiedItems next advance childrenProfile acceptedMany

def shortSpecialListCounterEvidence (macros : List String) (holes : Holes)
    (head : Atom) (arguments : List Tree) (advance : Nat)
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (short : arguments.length ≤ 1)
    (childrenProfile : CMacroCopy.CounterAdvancingTreesAt macros holes arguments advance) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list (.atom head :: arguments)) advance := by
  have headProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes (.atom head) 0 :=
    RecursiveMacroCopySource.counterAdvancing_zero macros holes (.atom head) (.atom head)
  have itemsProfile : CMacroCopy.CounterAdvancingTreesAt macros holes
      (.atom head :: arguments) advance := by
    simpa using (CMacroCopy.CounterAdvancingTreesAt.cons (.atom head) arguments 0 advance
      headProfile childrenProfile)
  exact copyManyBasedListCounterEvidence macros holes (.atom head :: arguments) advance
    (by
      intro fuel origin renames fresh
      exact copyWithMacros_short_list_uses_copyMany macros fuel origin holes renames fresh head
        arguments notMacroCall short)
    itemsProfile

def lambdaTwoArgumentCounterEvidence (macros : List String) (holes : Holes)
    (head : Atom) (arguments : List Tree) (advance : Nat)
    (lambdaForm : head.name = "lambda")
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (twoArguments : arguments.length = 2)
    (childrenProfile : CMacroCopy.CounterAdvancingTreesAt macros holes arguments advance) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list (.atom head :: arguments)) advance := by
  have headProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes (.atom head) 0 :=
    RecursiveMacroCopySource.counterAdvancing_zero macros holes (.atom head) (.atom head)
  have itemsProfile : CMacroCopy.CounterAdvancingTreesAt macros holes
      (.atom head :: arguments) advance := by
    simpa using (CMacroCopy.CounterAdvancingTreesAt.cons (.atom head) arguments 0 advance
      headProfile childrenProfile)
  exact copyManyBasedListCounterEvidence macros holes (.atom head :: arguments) advance
    (by
      intro fuel origin renames fresh
      cases arguments with
      | nil => simp at twoArguments
      | cons first tail =>
          cases tail with
          | nil => simp at twoArguments
          | cons second tail =>
              cases tail with
              | nil =>
                  simpa using NLisp.MacroTermination.copyWithMacros_lambda_two_args_uses_copyMany
                    macros fuel origin holes renames fresh head first second lambdaForm notMacroCall
              | cons extra rest => simp at twoArguments)
    itemsProfile

def lambdaThreeArgumentsAtomCounterEvidence (macros : List String) (holes : Holes)
    (head first : Atom) (second third : Tree) (advance : Nat)
    (lambdaForm : head.name = "lambda")
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (childrenProfile : CMacroCopy.CounterAdvancingTreesAt macros holes
      [.atom first, second, third] advance) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list [.atom head, .atom first, second, third]) advance := by
  have headProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes (.atom head) 0 :=
    RecursiveMacroCopySource.counterAdvancing_zero macros holes (.atom head) (.atom head)
  have itemsProfile : CMacroCopy.CounterAdvancingTreesAt macros holes
      [.atom head, .atom first, second, third] advance := by
    simpa using (CMacroCopy.CounterAdvancingTreesAt.cons (.atom head)
      [.atom first, second, third] 0 advance headProfile childrenProfile)
  exact copyManyBasedListCounterEvidence macros holes
    [.atom head, .atom first, second, third] advance
    (by
      intro fuel origin renames fresh
      exact NLisp.MacroTermination.copyWithMacros_lambda_three_args_atom_uses_copyMany
        macros fuel origin holes renames fresh head first second third lambdaForm notMacroCall)
    itemsProfile

def lambdaManyArgumentsCounterEvidence (macros : List String) (holes : Holes)
    (head : Atom) (arguments : List Tree) (advance : Nat)
    (lambdaForm : head.name = "lambda")
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (long : 4 ≤ arguments.length)
    (childrenProfile : CMacroCopy.CounterAdvancingTreesAt macros holes arguments advance) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list (.atom head :: arguments)) advance := by
  have headProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes (.atom head) 0 :=
    RecursiveMacroCopySource.counterAdvancing_zero macros holes (.atom head) (.atom head)
  have itemsProfile : CMacroCopy.CounterAdvancingTreesAt macros holes
      (.atom head :: arguments) advance := by
    simpa using (CMacroCopy.CounterAdvancingTreesAt.cons (.atom head) arguments
      0 advance headProfile childrenProfile)
  exact copyManyBasedListCounterEvidence macros holes (.atom head :: arguments) advance
    (by
      intro fuel origin renames fresh
      exact NLisp.MacroTermination.copyWithMacros_lambda_many_args_uses_copyMany
        macros fuel origin holes renames fresh head arguments lambdaForm notMacroCall long)
    itemsProfile

def letTwoArgumentsAtomCounterEvidence (macros : List String) (holes : Holes)
    (head first : Atom) (second : Tree) (advance : Nat)
    (letForm : head.name = "let")
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (childrenProfile : CMacroCopy.CounterAdvancingTreesAt macros holes
      [.atom first, second] advance) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list [.atom head, .atom first, second]) advance := by
  have headProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes (.atom head) 0 :=
    RecursiveMacroCopySource.counterAdvancing_zero macros holes (.atom head) (.atom head)
  have itemsProfile : CMacroCopy.CounterAdvancingTreesAt macros holes
      [.atom head, .atom first, second] advance := by
    simpa using (CMacroCopy.CounterAdvancingTreesAt.cons (.atom head) [.atom first, second]
      0 advance headProfile childrenProfile)
  exact copyManyBasedListCounterEvidence macros holes [.atom head, .atom first, second] advance
    (by
      intro fuel origin renames fresh
      exact NLisp.MacroTermination.copyWithMacros_let_two_args_atom_uses_copyMany
        macros fuel origin holes renames fresh head first second letForm notMacroCall)
    itemsProfile

def letManyArgumentsCounterEvidence (macros : List String) (holes : Holes)
    (head : Atom) (arguments : List Tree) (advance : Nat)
    (letForm : head.name = "let")
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (long : 3 ≤ arguments.length)
    (childrenProfile : CMacroCopy.CounterAdvancingTreesAt macros holes arguments advance) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list (.atom head :: arguments)) advance := by
  have headProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes (.atom head) 0 :=
    RecursiveMacroCopySource.counterAdvancing_zero macros holes (.atom head) (.atom head)
  have itemsProfile : CMacroCopy.CounterAdvancingTreesAt macros holes
      (.atom head :: arguments) advance := by
    simpa using (CMacroCopy.CounterAdvancingTreesAt.cons (.atom head) arguments
      0 advance headProfile childrenProfile)
  exact copyManyBasedListCounterEvidence macros holes (.atom head :: arguments) advance
    (by
      intro fuel origin renames fresh
      exact NLisp.MacroTermination.copyWithMacros_let_many_args_uses_copyMany
        macros fuel origin holes renames fresh head arguments letForm notMacroCall long)
    itemsProfile

theorem copyWithMacros_let_invalid_bindings_never_succeeds
    (macros : List String) (origin : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (head : Atom) (bindings : List Tree) (body : Tree)
    (letForm : head.name = "let")
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (invalid : ¬ ∃ names, bindingNames bindings = some names ∧
      Lexical.distinctNames names = true) :
    ∀ fuel output final,
      copyWithMacros macros fuel origin holes renames fresh
        (.list [.atom head, .list bindings, body]) = some (output, final) → False := by
  intro fuel output final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      by_cases noHole : lookup head.name holes = none
      · have notMacro : macros.contains head.name = false := by
          cases known : macros.contains head.name with
          | false => rfl
          | true => exact False.elim (notMacroCall ⟨by simp [known], by simp [noHole]⟩)
        obtain ⟨names, parsed, distinct⟩ := copyWithMacros_let_bindings_valid
          macros childFuel origin holes renames fresh final head bindings body output letForm
          notMacro (by rw [noHole]; rfl) accepted
        exact invalid ⟨names, parsed, distinct⟩
      · have headIsHole : (lookup head.name holes).isSome = true := by
          cases lookupResult : lookup head.name holes with
          | none => exact False.elim (noHole lookupResult)
          | some captured => rfl
        obtain ⟨names, parsed, distinct⟩ := copyWithMacros_let_hole_bindings_valid
          macros childFuel origin holes renames fresh final head bindings body output letForm
          headIsHole accepted
        exact invalid ⟨names, parsed, distinct⟩

def invalidLetCounterEvidence (macros : List String) (holes : Holes)
    (head : Atom) (bindings : List Tree) (body : Tree)
    (letForm : head.name = "let")
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (invalid : ¬ ∃ names, bindingNames bindings = some names ∧
      Lexical.distinctNames names = true) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list [.atom head, .list bindings, body]) 0 := by
  intro fuel origin renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      exact False.elim (copyWithMacros_let_invalid_bindings_never_succeeds
        macros origin holes renames fresh head bindings body letForm notMacroCall invalid
        (childFuel + 1) copied final accepted)

theorem copyWithMacros_lambda_invalid_parameters_never_succeeds
    (macros : List String) (origin : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (head : Atom) (parameters : List Tree) (result body : Tree)
    (lambdaForm : head.name = "lambda")
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (invalid : ¬ ∃ names, parameterNames parameters = some names ∧
      Lexical.distinctNames names = true) :
    ∀ fuel output final,
      copyWithMacros macros fuel origin holes renames fresh
        (.list [.atom head, .list parameters, result, body]) = some (output, final) → False := by
  intro fuel output final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      by_cases noHole : lookup head.name holes = none
      · have notMacro : macros.contains head.name = false := by
          cases known : macros.contains head.name with
          | false => rfl
          | true => exact False.elim (notMacroCall ⟨by simp [known], by simp [noHole]⟩)
        obtain ⟨names, parsed, distinct⟩ := copyWithMacros_lambda_parameters_valid
          macros childFuel origin holes renames fresh final head parameters result body output
          lambdaForm notMacro (by rw [noHole]; rfl) accepted
        exact invalid ⟨names, parsed, distinct⟩
      · have headIsHole : (lookup head.name holes).isSome = true := by
          cases lookupResult : lookup head.name holes with
          | none => exact False.elim (noHole lookupResult)
          | some captured => rfl
        obtain ⟨names, parsed, distinct⟩ := copyWithMacros_lambda_hole_parameters_valid
          macros childFuel origin holes renames fresh final head parameters result body output
          lambdaForm headIsHole accepted
        exact invalid ⟨names, parsed, distinct⟩

def invalidLambdaCounterEvidence (macros : List String) (holes : Holes)
    (head : Atom) (parameters : List Tree) (result body : Tree)
    (lambdaForm : head.name = "lambda")
    (notMacroCall : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true))
    (invalid : ¬ ∃ names, parameterNames parameters = some names ∧
      Lexical.distinctNames names = true) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list [.atom head, .list parameters, result, body]) 0 := by
  intro fuel origin renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      exact False.elim (copyWithMacros_lambda_invalid_parameters_never_succeeds
        macros origin holes renames fresh head parameters result body lambdaForm
        notMacroCall invalid (childFuel + 1) copied final accepted)

mutual
  def deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macros : List String) (holes : Holes) (tree : Tree) :
      Option (Σ' advance,
        CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) :=
    match (deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes tree).orElse
        (fun _ => deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithLambda
          macros holes tree) with
    | some evidence => some evidence
    | none =>
        match tree with
        | .list (.atom head :: arguments) =>
            if macroCall : macros.contains head.name = true ∧
                (lookup head.name holes).isNone = true then
              match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls
                  macros holes arguments with
              | none => none
              | some ⟨advance, argumentsProfile⟩ =>
                  some ⟨advance, by
                    intro fuel origin renames fresh copied final accepted
                    cases fuel with
                    | zero => simp [copyWithMacros, operations] at accepted
                    | succ childFuel =>
                        obtain ⟨copiedArguments, argumentsAccepted, _shape⟩ :=
                          copyWithMacros_root_macro_call_parts macros childFuel origin holes
                            renames fresh final head arguments copied macroCall.1 macroCall.2
                            accepted
                        exact copyManyWithMacros_advancingAt_counter macros childFuel origin holes
                          renames fresh arguments copiedArguments final advance argumentsProfile
                          argumentsAccepted
                  ⟩
            else if letForm : head.name = "let" then
              match arguments with
              | [.list bindings, body] =>
                  match headHole : lookup head.name holes with
                  | some substitutedHead =>
                      match names : bindingNames bindings with
                      | none =>
                          some ⟨0, invalidLetCounterEvidence macros holes head bindings body
                            letForm macroCall (by
                              intro valid
                              rcases valid with ⟨candidate, parsed, _⟩
                              simp [names] at parsed)⟩
                      | some originalNames =>
                          if distinct : Lexical.distinctNames originalNames = true then
                            match deriveRecursiveMacroCopyProfileBindingSourcesDeepWithMacroCalls
                                    macros holes bindings,
                                deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                    macros holes body with
                            | some ⟨bindingsAdvance, bindingSources⟩,
                                some ⟨bodyAdvance, bodyProfile⟩ =>
                                some ⟨bindingsAdvance + bodyAdvance, by
                                  intro fuel origin renames fresh copied final accepted
                                  cases fuel with
                                  | zero => simp [copyWithMacros, operations] at accepted
                                  | succ childFuel =>
                                      exact NLisp.MacroTermination.copyWithMacros_let_hole_head_advancingAt_body_final_counter
                                        macros childFuel origin fresh final holes renames head
                                        bindings body copied originalNames bindingsAdvance
                                        bodyAdvance substitutedHead letForm headHole names distinct
                                        (bindingSources.counterAdvancingAt macros holes bindings
                                          bindingsAdvance)
                                        bodyProfile accepted
                                ⟩
                            | _, _ => none
                          else
                            some ⟨0, invalidLetCounterEvidence macros holes head bindings body
                              letForm macroCall (by
                                intro valid
                                rcases valid with ⟨candidate, parsed, candidateDistinct⟩
                                have candidateEq : candidate = originalNames :=
                                  Option.some.inj (parsed.symm.trans names)
                                subst candidate
                                exact distinct (by simpa using candidateDistinct))⟩
                  | none =>
                      if notMacro : macros.contains head.name = false then
                        match names : bindingNames bindings with
                        | none =>
                            some ⟨0, invalidLetCounterEvidence macros holes head bindings body
                              letForm macroCall (by
                                intro valid
                                rcases valid with ⟨candidate, parsed, _⟩
                                simp [names] at parsed)⟩
                        | some originalNames =>
                            if distinct : Lexical.distinctNames originalNames = true then
                              match deriveRecursiveMacroCopyProfileBindingSourcesDeepWithMacroCalls
                                      macros holes bindings,
                                  deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                      macros holes body with
                              | some ⟨bindingsAdvance, bindingSources⟩,
                                  some ⟨bodyAdvance, bodyProfile⟩ =>
                                  some ⟨bindingsAdvance + bodyAdvance, by
                                    intro fuel origin renames fresh copied final accepted
                                    cases fuel with
                                    | zero => simp [copyWithMacros, operations] at accepted
                                    | succ childFuel =>
                                        exact NLisp.MacroTermination.copyWithMacros_let_advancingAt_body_final_counter
                                          macros childFuel origin fresh final holes renames head
                                          bindings body copied originalNames bindingsAdvance
                                          bodyAdvance letForm notMacro (by simp [headHole]) names
                                          distinct
                                          (bindingSources.counterAdvancingAt macros holes bindings
                                            bindingsAdvance)
                                          bodyProfile accepted
                                  ⟩
                              | _, _ => none
                            else
                              some ⟨0, invalidLetCounterEvidence macros holes head bindings body
                                letForm macroCall (by
                                  intro valid
                                  rcases valid with ⟨candidate, parsed, candidateDistinct⟩
                                  have candidateEq : candidate = originalNames :=
                                    Option.some.inj (parsed.symm.trans names)
                                  subst candidate
                                  exact distinct (by simpa using candidateDistinct))⟩
                      else none
              | [.atom first, second] =>
                  match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                      [.atom first, second] with
                  | none => none
                  | some ⟨advance, childrenProfile⟩ =>
                      some ⟨advance, letTwoArgumentsAtomCounterEvidence macros holes head first
                        second advance letForm (by exact macroCall) childrenProfile⟩
              | other =>
                  if short : other.length ≤ 1 then
                    match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                        other with
                    | none => none
                    | some ⟨advance, childrenProfile⟩ =>
                        some ⟨advance, shortSpecialListCounterEvidence macros holes head other
                          advance (by exact macroCall) short childrenProfile⟩
                  else if long : 3 ≤ other.length then
                    match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                        other with
                    | none => none
                    | some ⟨advance, childrenProfile⟩ =>
                        some ⟨advance, letManyArgumentsCounterEvidence macros holes head other
                          advance letForm (by exact macroCall) long childrenProfile⟩
                  else none
            else if matchForm : head.name = "match" then
              match arguments with
              | [.list scrutineeItems, caseBody] =>
                  match headHole : lookup head.name holes with
                  | some substitutedHead =>
                      match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                              macros holes (.list scrutineeItems),
                          deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
                              [caseBody] with
                      | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                          some ⟨casesAdvance, caseSources⟩ =>
                          some ⟨scrutineeAdvance + casesAdvance, by
                            intro fuel origin renames fresh copied final accepted
                            cases fuel with
                            | zero => simp [copyWithMacros, operations] at accepted
                            | succ childFuel =>
                                exact copyWithMacros_match_hole_default_advancingAt macros childFuel
                                  origin fresh final holes renames head scrutineeItems caseBody
                                  copied substitutedHead scrutineeAdvance casesAdvance matchForm
                                  headHole scrutineeProfile
                                  (caseSources.counterAdvancingAt macros holes [caseBody]
                                    casesAdvance) accepted
                          ⟩
                      | _, _ => none
                  | none =>
                      if notMacro : macros.contains head.name = false then
                        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                macros holes (.list scrutineeItems),
                            deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
                                [caseBody] with
                        | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                            some ⟨casesAdvance, caseSources⟩ =>
                            some ⟨scrutineeAdvance + casesAdvance, by
                              intro fuel origin renames fresh copied final accepted
                              cases fuel with
                              | zero => simp [copyWithMacros, operations] at accepted
                              | succ childFuel =>
                                  exact copyWithMacros_match_default_advancingAt macros childFuel
                                    origin fresh final holes renames head scrutineeItems caseBody
                                    copied scrutineeAdvance casesAdvance matchForm notMacro
                                    (by simp [headHole]) scrutineeProfile
                                    (caseSources.counterAdvancingAt macros holes [caseBody]
                                      casesAdvance) accepted
                            ⟩
                        | _, _ => none
                      else none
              | [scrutinee, caseBody] =>
                  match headHole : lookup head.name holes with
                  | some substitutedHead =>
                      match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                              macros holes scrutinee,
                          deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
                              [caseBody] with
                      | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                          some ⟨casesAdvance, caseSources⟩ =>
                          some ⟨scrutineeAdvance + casesAdvance, by
                            intro fuel origin renames fresh copied final accepted
                            cases fuel with
                            | zero => simp [copyWithMacros, operations] at accepted
                            | succ childFuel =>
                                exact copyWithMacros_match_hole_tree_default_advancingAt macros
                                  childFuel origin fresh final holes renames head scrutinee caseBody
                                  copied substitutedHead scrutineeAdvance casesAdvance matchForm
                                  headHole scrutineeProfile
                                  (caseSources.counterAdvancingAt macros holes [caseBody]
                                    casesAdvance) accepted
                          ⟩
                      | _, _ => none
                  | none =>
                      if notMacro : macros.contains head.name = false then
                        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                macros holes scrutinee,
                            deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
                                [caseBody] with
                        | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                            some ⟨casesAdvance, caseSources⟩ =>
                            some ⟨scrutineeAdvance + casesAdvance, by
                              intro fuel origin renames fresh copied final accepted
                              cases fuel with
                              | zero => simp [copyWithMacros, operations] at accepted
                              | succ childFuel =>
                                  exact copyWithMacros_match_tree_default_advancingAt macros childFuel
                                    origin fresh final holes renames head scrutinee caseBody copied
                                    scrutineeAdvance casesAdvance matchForm notMacro
                                    (by simp [headHole]) scrutineeProfile
                                    (caseSources.counterAdvancingAt macros holes [caseBody]
                                      casesAdvance) accepted
                            ⟩
                        | _, _ => none
                      else none
              | .list scrutineeItems :: firstCase :: secondCase :: tail =>
                  match headHole : lookup head.name holes with
                  | some substitutedHead =>
                      match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                              macros holes (.list scrutineeItems),
                          deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
                              (firstCase :: secondCase :: tail) with
                      | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                          some ⟨casesAdvance, caseSources⟩ =>
                          some ⟨scrutineeAdvance + casesAdvance, by
                            intro fuel origin renames fresh copied final accepted
                            cases fuel with
                            | zero => simp [copyWithMacros, operations] at accepted
                            | succ childFuel =>
                                exact copyWithMacros_match_hole_cases_advancingAt macros childFuel
                                  origin fresh final holes renames head scrutineeItems firstCase
                                  secondCase tail copied substitutedHead scrutineeAdvance casesAdvance
                                  matchForm headHole scrutineeProfile
                                  (caseSources.counterAdvancingAt macros holes
                                    (firstCase :: secondCase :: tail) casesAdvance) accepted
                          ⟩
                      | _, _ => none
                  | none =>
                      if notMacro : macros.contains head.name = false then
                        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                macros holes (.list scrutineeItems),
                            deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
                                (firstCase :: secondCase :: tail) with
                        | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                            some ⟨casesAdvance, caseSources⟩ =>
                            some ⟨scrutineeAdvance + casesAdvance, by
                              intro fuel origin renames fresh copied final accepted
                              cases fuel with
                              | zero => simp [copyWithMacros, operations] at accepted
                              | succ childFuel =>
                                  exact copyWithMacros_match_cases_advancingAt macros childFuel
                                    origin fresh final holes renames head scrutineeItems firstCase
                                    secondCase tail copied scrutineeAdvance casesAdvance matchForm
                                    notMacro (by simp [headHole]) scrutineeProfile
                                    (caseSources.counterAdvancingAt macros holes
                                      (firstCase :: secondCase :: tail) casesAdvance) accepted
                            ⟩
                        | _, _ => none
                      else none
              | scrutinee :: firstCase :: secondCase :: tail =>
                  match headHole : lookup head.name holes with
                  | some substitutedHead =>
                      match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                              macros holes scrutinee,
                          deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
                              (firstCase :: secondCase :: tail) with
                      | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                          some ⟨casesAdvance, caseSources⟩ =>
                          some ⟨scrutineeAdvance + casesAdvance, by
                            intro fuel origin renames fresh copied final accepted
                            cases fuel with
                            | zero => simp [copyWithMacros, operations] at accepted
                            | succ childFuel =>
                                exact copyWithMacros_match_hole_tree_cases_advancingAt macros
                                  childFuel origin fresh final holes renames head scrutinee
                                  firstCase secondCase tail copied substitutedHead scrutineeAdvance
                                  casesAdvance matchForm headHole scrutineeProfile
                                  (caseSources.counterAdvancingAt macros holes
                                    (firstCase :: secondCase :: tail) casesAdvance) accepted
                          ⟩
                      | _, _ => none
                  | none =>
                      if notMacro : macros.contains head.name = false then
                        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                macros holes scrutinee,
                            deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
                                (firstCase :: secondCase :: tail) with
                        | some ⟨scrutineeAdvance, scrutineeProfile⟩,
                            some ⟨casesAdvance, caseSources⟩ =>
                            some ⟨scrutineeAdvance + casesAdvance, by
                              intro fuel origin renames fresh copied final accepted
                              cases fuel with
                              | zero => simp [copyWithMacros, operations] at accepted
                              | succ childFuel =>
                                  exact copyWithMacros_match_tree_cases_advancingAt macros
                                    childFuel origin fresh final holes renames head scrutinee
                                    firstCase secondCase tail copied scrutineeAdvance casesAdvance
                                    matchForm notMacro (by simp [headHole]) scrutineeProfile
                                    (caseSources.counterAdvancingAt macros holes
                                      (firstCase :: secondCase :: tail) casesAdvance) accepted
                            ⟩
                        | _, _ => none
                      else none
              | other =>
                  if short : other.length ≤ 1 then
                    match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                        other with
                    | none => none
                    | some ⟨advance, childrenProfile⟩ =>
                        some ⟨advance, shortSpecialListCounterEvidence macros holes head other
                          advance (by exact macroCall) short childrenProfile⟩
                  else none
            else if lambdaForm : head.name = "lambda" then
              match arguments with
              | [.list parameters, result, body] =>
                  match names : parameterNames parameters with
                  | none =>
                      some ⟨0, invalidLambdaCounterEvidence macros holes head parameters result
                        body lambdaForm macroCall (by
                          intro valid
                          rcases valid with ⟨candidate, parsed, _⟩
                          simp [names] at parsed)⟩
                  | some originalNames =>
                      if distinct : Lexical.distinctNames originalNames = true then
                        match headHole : lookup head.name holes with
                        | some substitutedHead =>
                            match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                macros holes body with
                            | none => none
                            | some ⟨bodyAdvance, bodyProfile⟩ =>
                                some ⟨parameters.length + bodyAdvance, by
                                  intro fuel origin renames fresh copied final accepted
                                  cases fuel with
                                  | zero => simp [copyWithMacros, operations] at accepted
                                  | succ childFuel =>
                                      obtain ⟨copiedParameters, names, next, copiedBody,
                                        parameterCopy, bodyCopy, _shape⟩ :=
                                        NLisp.MacroTermination.copyWithMacros_lambda_hole_head_parts
                                          macros childFuel origin fresh final holes renames head
                                          parameters result body copied originalNames substitutedHead
                                          lambdaForm headHole names distinct accepted
                                      have parameterCounter := copyParameters_counter_with_macros
                                        macros childFuel holes renames fresh parameters copiedParameters
                                        names next parameterCopy
                                      have bodyAccepted : copyWithMacros macros childFuel origin
                                          holes names next body = some (copiedBody, final) := by
                                        simpa [copyWithMacros] using bodyCopy
                                      have bodyCounter := bodyProfile childFuel origin names next
                                        copiedBody final bodyAccepted
                                      omega
                                ⟩
                        | none =>
                            if notMacro : macros.contains head.name = false then
                              match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                  macros holes body with
                              | none => none
                              | some ⟨bodyAdvance, bodyProfile⟩ =>
                                  some ⟨parameters.length + bodyAdvance, by
                                    intro fuel origin renames fresh copied final accepted
                                    cases fuel with
                                    | zero => simp [copyWithMacros, operations] at accepted
                                    | succ childFuel =>
                                        exact NLisp.MacroTermination.copyWithMacros_lambda_advancingAt_body_final_counter
                                          macros childFuel origin fresh final holes renames head
                                          parameters result body copied originalNames bodyAdvance
                                          lambdaForm notMacro (by simp [headHole]) names distinct
                                          bodyProfile accepted
                                  ⟩
                            else none
                      else
                        some ⟨0, invalidLambdaCounterEvidence macros holes head parameters result
                          body lambdaForm macroCall (by
                            intro valid
                            rcases valid with ⟨candidate, parsed, candidateDistinct⟩
                            have candidateEq : candidate = originalNames :=
                              Option.some.inj (parsed.symm.trans names)
                            subst candidate
                            exact distinct (by simpa using candidateDistinct))⟩
              | [.atom first, second, third] =>
                  match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                      [.atom first, second, third] with
                  | none => none
                  | some ⟨advance, childrenProfile⟩ =>
                      some ⟨advance, lambdaThreeArgumentsAtomCounterEvidence macros holes head
                        first second third advance lambdaForm (by exact macroCall)
                        childrenProfile⟩
              | first :: second :: third :: fourth :: tail =>
                  match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                      (first :: second :: third :: fourth :: tail) with
                  | none => none
                  | some ⟨advance, childrenProfile⟩ =>
                      some ⟨advance, lambdaManyArgumentsCounterEvidence macros holes head
                        (first :: second :: third :: fourth :: tail) advance lambdaForm
                        (by exact macroCall) (by simp) childrenProfile⟩
              | other =>
                  if short : other.length ≤ 1 then
                    match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                        other with
                    | none => none
                    | some ⟨advance, childrenProfile⟩ =>
                        some ⟨advance, shortSpecialListCounterEvidence macros holes head other
                          advance (by exact macroCall) short childrenProfile⟩
                  else if twoArguments : other.length = 2 then
                    match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                        other with
                    | none => none
                    | some ⟨advance, childrenProfile⟩ =>
                        some ⟨advance, lambdaTwoArgumentCounterEvidence macros holes head other
                          advance lambdaForm (by exact macroCall) twoArguments childrenProfile⟩
                  else none
            else if macroHoleHead : macros.contains head.name = true ∧
                (lookup head.name holes).isSome = true ∧
                head.name ≠ "match" ∧ head.name ≠ "let" ∧ head.name ≠ "lambda" then
              match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                  arguments with
              | none => none
              | some ⟨advance, childrenProfile⟩ =>
                  some ⟨advance, by
                    have itemsProfile : CMacroCopy.CounterAdvancingTreesAt macros holes
                        (.atom head :: arguments) advance := by
                      have addZero : 0 + advance = advance := by omega
                      rw [← addZero]
                      exact .cons (.atom head) arguments 0 advance
                        (RecursiveMacroCopySource.counterAdvancing_zero macros holes
                          (.atom head) (.atom head)) childrenProfile
                    exact copyManyBasedListCounterEvidence macros holes
                      (.atom head :: arguments) advance (by
                      intro fuel origin renames fresh
                      obtain ⟨_known, holeSome, notMatch, notLet, notLambda⟩ := macroHoleHead
                      have lookupWitness :
                          ∃ replacement, lookup head.name holes = some replacement := by
                        cases lookupResult : lookup head.name holes with
                        | none => simp [lookupResult] at holeSome
                        | some value => exact ⟨value, rfl⟩
                      obtain ⟨replacement, headHole⟩ := lookupWitness
                      exact copyWithMacros_macroHole_nonSpecial_uses_copyMany macros fuel origin
                        holes renames fresh head arguments replacement headHole notMatch notLet
                        notLambda) itemsProfile⟩
            else if headSafe : CMacroCopy.counterNeutralListHead macros
                (.atom head :: arguments) = true then
              match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
                  (.atom head :: arguments) with
              | none => none
              | some ⟨advance, childrenProfile⟩ =>
                  some ⟨advance, neutralListCounterEvidence macros holes
                    (.atom head :: arguments) advance headSafe childrenProfile⟩
            else none
        | .list items =>
            if headSafe : CMacroCopy.counterNeutralListHead macros items = true then
              match deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes items with
              | none => none
              | some ⟨advance, childrenProfile⟩ =>
                  some ⟨advance, neutralListCounterEvidence macros holes items advance headSafe
                    childrenProfile⟩
            else none
        | _ => none
    termination_by recursiveMacroCopyProfileTreeMeasure tree
    decreasing_by
      all_goals simp_wf
      all_goals simp [recursiveMacroCopyProfileTreeMeasure,
        recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1,
        recursiveMacroCopyProfileTreesMeasure_cons]
      all_goals omega

  def deriveRecursiveMacroCopyProfileBindingSourcesDeepWithMacroCalls
      (macros : List String) (holes : Holes) (bindings : List Tree) :
      Option (Σ advance,
        RecursiveMacroCopyProfileBindingSources macros holes bindings advance) :=
    match bindings with
    | [] => some ⟨0, .nil⟩
    | .list [.list [name, type], value] :: tail =>
        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                macros holes value,
            deriveRecursiveMacroCopyProfileBindingSourcesDeepWithMacroCalls macros holes tail with
        | some ⟨valueAdvance, valueProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
            some ⟨valueAdvance + 1 + tailAdvance,
              .cons name type value tail valueAdvance tailAdvance valueProfile tailSources⟩
        | _, _ => none
    | _ => none
    termination_by recursiveMacroCopyProfileTreesMeasure bindings
    decreasing_by
      all_goals simp_wf
      all_goals rw [recursiveMacroCopyProfileTreesMeasure_cons]
      all_goals simp [recursiveMacroCopyProfileTreeMeasure,
        recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1]
      all_goals omega

  def deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls
      (macros : List String) (holes : Holes) (trees : List Tree) :
      Option (Σ' advance, CMacroCopy.CounterAdvancingTreesAt macros holes trees advance) :=
    match trees with
    | [] => some ⟨0, .nil⟩
    | head :: tail =>
        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                macros holes head,
            deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes tail with
        | some ⟨headAdvance, headProfile⟩, some ⟨tailAdvance, tailProfile⟩ =>
            some ⟨headAdvance + tailAdvance,
              .cons head tail headAdvance tailAdvance headProfile tailProfile⟩
        | _, _ => none
    termination_by recursiveMacroCopyProfileTreesMeasure trees
    decreasing_by
      all_goals simp_wf
      all_goals simp [recursiveMacroCopyProfileTreeMeasure,
        recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1,
        recursiveMacroCopyProfileTreesMeasure_cons]
      all_goals omega

  def deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
      (macros : List String) (holes : Holes) (cases : List Tree) :
      Option (Σ advance,
        RecursiveMacroCopyProfileCaseSources macros holes cases advance) :=
    match cases with
    | [] => some ⟨0, .nil⟩
    | .list [.list [], body] :: tail =>
        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                macros holes body,
            deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes tail with
        | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
            some ⟨bodyAdvance + tailAdvance,
              .emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources⟩
        | _, _ => none
    | .list [.list (constructor :: parameters), body] :: tail =>
        match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                macros holes body,
            deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes tail with
        | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
            some ⟨parameters.length + bodyAdvance + tailAdvance,
              .boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
                tailSources⟩
        | _, _ => none
    | _ => none
    termination_by recursiveMacroCopyProfileTreesMeasure cases
    decreasing_by
      all_goals simp_wf
      all_goals rw [recursiveMacroCopyProfileTreesMeasure_cons]
      all_goals simp [recursiveMacroCopyProfileTreeMeasure,
        recursiveMacroCopyProfileTreesMeasure, Tree.rec, Tree.rec_1]
      all_goals omega

end



theorem deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls_correct
    (macros : List String) (holes : Holes) (cases : List Tree)
    (accepted : (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
      macros holes cases).isSome = true) :
    Nonempty (Σ advance,
      RecursiveMacroCopyProfileCaseSources macros holes cases advance) := by
  cases derived : deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
      macros holes cases with
  | none => simp [derived] at accepted
  | some sources => exact ⟨sources⟩

theorem deriveDeepCaseProfiles_singleDefault_ofBodyProfile
    (macros : List String) (holes : Holes) (body : Tree)
    (bodyAccepted : (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes body).isSome = true) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      [.list [.list [], body]]).isSome = true := by
  cases bodyResult : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes body with
  | none => simp [bodyResult] at bodyAccepted
  | some bodyProfile =>
      simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls, bodyResult]

theorem deriveDeepCaseProfiles_singlePattern_ofBodyProfile
    (macros : List String) (holes : Holes) (constructor : Tree)
    (parameters : List Tree) (body : Tree)
    (bodyAccepted : (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes body).isSome = true) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      [.list [.list (constructor :: parameters), body]]).isSome = true := by
  cases bodyResult : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes body with
  | none => simp [bodyResult] at bodyAccepted
  | some bodyProfile =>
      simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls, bodyResult]

theorem patternNames_atomList (parameters : List Atom) :
    patternNames (parameters.map Tree.atom) = some (parameters.map Atom.name) := by
  induction parameters with
  | nil => rfl
  | cons atom tail ih => simp [patternNames, ih]

theorem deriveDeepDefaultCaseRows_ofBodyProfiles
    (macros : List String) (holes : Holes) (bodies : List Tree)
    (bodyAccepted : ∀ body, body ∈ bodies →
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        macros holes body).isSome = true) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      (bodies.map (fun body => Tree.list [Tree.list [], body]))).isSome = true := by
  induction bodies with
  | nil => simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls]
  | cons body tail ih =>
      have bodyOk := bodyAccepted body (by simp)
      have tailOk : ∀ item, item ∈ tail →
          (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
            macros holes item).isSome = true := by
        intro item member
        exact bodyAccepted item (by simp [member])
      have tailAccepted := ih tailOk
      cases bodyResult : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
          macros holes body with
      | none => simp [bodyResult] at bodyOk
      | some bodyProfile =>
          cases tailResult : deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
              macros holes (tail.map (fun item => Tree.list [Tree.list [], item])) with
          | none => simp [tailResult] at tailAccepted
          | some tailProfile =>
              simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                bodyResult, tailResult]

/-- A successful `copyMany` traversal generates deep tree-list profile
    acceptance from the corresponding per-element copy/profile implication.
    The copier's successor-fuel decomposition keeps the recursive tail's
    fresh counter explicit. -/
theorem copyManyWithMacros_deepProfiles_ofElementCopyProfiles
    (macros : List String) (holes : Holes)
    (elementProfiles : ∀ (fuel origin : Nat) (renames : Renames) (fresh : Nat)
      (tree copied : Tree) (final : Nat),
      copyWithMacros macros fuel origin holes renames fresh tree = some (copied, final) →
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        macros holes tree).isSome = true)
    (fuel origin : Nat) (renames : Renames) (fresh : Nat)
    (trees copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros fuel origin holes renames fresh trees =
      some (copied, final)) :
    (deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes trees).isSome = true := by
  induction fuel generalizing trees renames fresh copied final with
  | zero =>
      cases trees with
      | nil => rfl
      | cons head tail => simp [copyManyWithMacros, operations] at accepted
  | succ childFuel ih =>
      cases trees with
      | nil => rfl
      | cons head tail =>
          obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, _shape⟩ :=
            copyManyWithMacros_cons_parts_succ macros childFuel origin holes renames fresh
              head tail copied final accepted
          have headAccepted := elementProfiles childFuel origin renames fresh head copiedHead
            middle (by simpa [copyWithMacros] using headCopy)
          have tailAccepted := ih renames middle tail copiedTail final tailCopy
          cases headDerived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
              macros holes head with
          | none => simp [headDerived] at headAccepted
          | some headProfile =>
              cases tailDerived : deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls
                  macros holes tail with
              | none => simp [tailDerived] at tailAccepted
              | some tailProfile =>
                  simp [deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls,
                    headDerived, tailDerived]

/-- Successful `copyCases` runs generate deep case-profile acceptance from a
    successful-copy-to-profile implication for each body. Pattern binders are
    read from the copier's own `CaseRows` certificate, and the recursive tail
    uses the exact fresh counter returned by the body copy. -/
theorem copyCasesWithMacros_deepProfiles_ofBodyCopyProfiles
    (macros : List String) (holes : Holes)
    (bodyProfiles : ∀ (fuel origin : Nat) (renames : Renames) (fresh : Nat)
      (body copiedBody : Tree) (afterBody : Nat),
      copyWithMacros macros fuel origin holes renames fresh body =
        some (copiedBody, afterBody) →
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        macros holes body).isSome = true)
    (fuel origin : Nat) (renames : Renames) (fresh : Nat)
    (cases copiedCases : List Tree) (final : Nat)
    (accepted : copyCasesWithMacros macros fuel origin holes renames fresh cases =
      some (copiedCases, final)) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
      macros holes cases).isSome = true := by
  have rows := copyCasesWithMacros_success_caseRows macros fuel origin holes renames
    fresh cases copiedCases final accepted
  induction rows generalizing fuel origin renames fresh copiedCases final with
  | nil => rfl
  | default body tail tailRows ih =>
      cases fuel with
      | zero => simp [copyCasesWithMacros, operations] at accepted
      | succ childFuel =>
          obtain ⟨copiedBody, afterBody, copiedTail, bodyCopy, tailCopy, _shape⟩ :=
            copyCasesWithMacros_default_parts macros childFuel origin fresh final holes
              renames body tail copiedCases accepted
          have bodyAccepted := bodyProfiles childFuel origin renames fresh body copiedBody
            afterBody (by simpa [copyWithMacros] using bodyCopy)
          have tailAccepted := ih childFuel origin renames afterBody copiedTail final tailCopy
          cases bodyDerived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
              macros holes body with
          | none => simp [bodyDerived] at bodyAccepted
          | some bodyProfile =>
              cases tailDerived : deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
                  macros holes tail with
              | none => simp [tailDerived] at tailAccepted
              | some tailProfile =>
                  simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                    bodyDerived, tailDerived]
  | pattern constructor parameters body tail names namesMatch distinct tailRows ih =>
      cases fuel with
      | zero => simp [copyCasesWithMacros, operations] at accepted
      | succ childFuel =>
          obtain ⟨copiedParameters, localNames, afterPattern, copiedBody, afterBody,
            copiedTail, _patternCopy, bodyCopy, tailCopy, _shape⟩ :=
            copyCasesWithMacros_pattern_parts macros childFuel origin fresh final holes
              renames constructor parameters body tail copiedCases names namesMatch distinct
              accepted
          have bodyAccepted := bodyProfiles childFuel origin localNames afterPattern body
            copiedBody afterBody (by simpa [copyWithMacros] using bodyCopy)
          have tailAccepted := ih childFuel origin renames afterBody copiedTail final tailCopy
          cases bodyDerived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
              macros holes body with
          | none => simp [bodyDerived] at bodyAccepted
          | some bodyProfile =>
              cases tailDerived : deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
                  macros holes tail with
              | none => simp [tailDerived] at tailAccepted
              | some tailProfile =>
                  simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                    bodyDerived, tailDerived]

/-- Successful binding copies generate deep binding-profile acceptance from
    a successful-copy-to-profile implication for each initializer. The
    `BindingRows` premise comes from the let dispatch's successful name scan;
    binder allocation and the sequential tail counter are preserved by the
    copier decomposition. -/
theorem copyBindingsWithMacros_deepProfiles_ofValueCopyProfiles
    (macros : List String) (holes : Holes)
    (valueProfiles : ∀ (fuel origin : Nat) (outside names : Renames) (fresh : Nat)
      (value copiedValue : Tree) (afterValue : Nat),
      copyWithMacros macros fuel origin holes outside fresh value =
        some (copiedValue, afterValue) →
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        macros holes value).isSome = true)
    (fuel origin : Nat) (outside names : Renames) (fresh : Nat)
    (bindings copiedBindings : List Tree) (finalNames : Renames) (final : Nat)
    (rows : BindingRows bindings)
    (accepted : copyBindingsWithMacros macros fuel origin holes outside names fresh bindings =
      some (copiedBindings, finalNames, final)) :
    (deriveRecursiveMacroCopyProfileBindingSourcesDeepWithMacroCalls
      macros holes bindings).isSome = true := by
  induction rows generalizing fuel origin outside names fresh copiedBindings finalNames final with
  | nil =>
      cases fuel with
      | zero => simp [copyBindingsWithMacros, operations] at accepted
      | succ childFuel => simp [deriveRecursiveMacroCopyProfileBindingSourcesDeepWithMacroCalls]
  | cons name typ value tail tailRows ih =>
      cases fuel with
      | zero => simp [copyBindingsWithMacros, operations] at accepted
      | succ childFuel =>
          obtain ⟨copiedName, names', next, copiedValue, afterValue, copiedTail,
            finalNames', _binderCopy, valueCopy, tailCopy, _shape, _finalNamesEq⟩ :=
            copyBindingsWithMacros_cons_parts macros childFuel origin holes outside names
              finalNames fresh final name typ value tail copiedBindings accepted
          have valueAccepted := valueProfiles childFuel origin outside names' next value copiedValue
            afterValue (by simpa [copyWithMacros] using valueCopy)
          have tailAccepted := ih childFuel origin outside names' afterValue copiedTail
            finalNames' final tailCopy
          cases valueDerived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
              macros holes value with
          | none => simp [valueDerived] at valueAccepted
          | some valueProfile =>
              cases tailDerived : deriveRecursiveMacroCopyProfileBindingSourcesDeepWithMacroCalls
                  macros holes tail with
              | none => simp [tailDerived] at tailAccepted
              | some tailProfile =>
                  simp [deriveRecursiveMacroCopyProfileBindingSourcesDeepWithMacroCalls,
                    valueDerived, tailDerived]

theorem deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_correct
    (macros : List String) (holes : Holes) (tree : Tree)
    (accepted : (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes tree).isSome = true) :
    Nonempty (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) := by
  cases derived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes tree with
  | none => simp [derived] at accepted
  | some profile => exact ⟨profile⟩

/-- Atomic initializer trees are always accepted by the deepest recursive
    counter classifier. This is the base case for completeness arguments from
    successful C copies to generated profile evidence. -/
theorem deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_atom
    (macros : List String) (holes : Holes) (atom : Atom) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.atom atom)).isSome = true := by
  rfl

theorem deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_atom_advance
    (macros : List String) (holes : Holes) (atom : Atom) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.atom atom)).map PSigma.fst = some 0 := by
  rfl

/-- A macro-shaped list whose head is also a captured hole follows the C
    copier's ordinary one-element `copyMany` path and is accepted by the deep
    profile classifier. -/
theorem deriveDeepProfile_accepts_short_macroHoleHead_regression :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      ["m"] [("m", .atom ⟨"captured", none, 0⟩)]
      (.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 0⟩])).isSome = true := by
  rfl

theorem copyWithMacros_short_macroHole_success_hasDeepProfile
    (origin fresh : Nat) :
    ∃ copied,
      copyWithMacros ["m"] 4 origin [("m", .atom ⟨"captured", none, 0⟩)] [] fresh
        (.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 0⟩]) =
          some (copied, fresh) ∧
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        ["m"] [("m", .atom ⟨"captured", none, 0⟩)]
        (.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 0⟩])).isSome = true := by
  refine ⟨.list [.atom ⟨"captured", none, 0⟩,
      .atom ⟨"x", some origin, 0⟩], ?_, deriveDeepProfile_accepts_short_macroHoleHead_regression⟩
  rfl

theorem copyWithMacros_long_macroHole_success_hasDeepProfile
    (origin fresh : Nat) :
    ∃ copied,
      copyWithMacros ["m"] 5 origin [("m", .atom ⟨"captured", none, 0⟩)] [] fresh
        (.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 0⟩,
          .atom ⟨"y", none, 0⟩]) = some (copied, fresh) ∧
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        ["m"] [("m", .atom ⟨"captured", none, 0⟩)]
        (.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 0⟩,
          .atom ⟨"y", none, 0⟩])).isSome = true := by
  refine ⟨.list [.atom ⟨"captured", none, 0⟩, .atom ⟨"x", some origin, 0⟩,
      .atom ⟨"y", some origin, 0⟩], ?_, ?_⟩
  · rfl
  · rfl

/-- A literal macro call with an atomic argument has a successful copy and is
    accepted by the deep classifier. This locks the non-hole macro dispatch
    alongside the separate captured-head regressions above. -/
theorem copyWithMacros_literalMacroCall_atom_success_hasDeepProfile
    (origin fresh : Nat) :
    copyWithMacros ["m"] 3 origin [] [] fresh
      (.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 0⟩]) =
        some (.list [.atom ⟨"m", some origin, 0⟩,
          .atom ⟨"x", some origin, 0⟩], fresh) ∧
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      ["m"] [] (.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 0⟩])).isSome = true := by
  constructor
  · simp [copyWithMacros, operations, lookup]
  · rfl

/-- For the literal one-atom macro-call shape, successful copying at any
    symbolic fuel directly implies deep classifier acceptance. No profile
    source or copied output is supplied to the classifier. -/
theorem copyWithMacros_literalMacroCall_atom_success_implies_deepProfile
    (fuel origin fresh final : Nat) (copied : Tree)
    (accepted : copyWithMacros ["m"] fuel origin [] [] fresh
      (.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 0⟩]) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      ["m"] [] (.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 0⟩])).isSome = true := by
  rfl

/-- Any initializer accepted by the structural profile source classifier is
    also accepted by the deepest counter-profile classifier. The deep
    classifier tries the source-derived profile first; this lemma exposes that
    implication across its well-founded mutual-recursion wrapper. -/
theorem deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
    (macros : List String) (holes : Holes) (tree : Tree) (advance : Nat)
    (source : RecursiveMacroCopyProfileSource macros holes tree advance) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes tree).isSome = true := by
  have base := deriveRecursiveMacroCopyProfileInitializerCounterEvidence_accepts_ofSource
    macros holes tree advance source
  cases result : deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros holes tree with
  | none => simp [result] at base
  | some evidence =>
      delta deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      rw [deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls._mutual.eq_1]
      rw [WellFounded.fix_eq]
      simp only [PSum.casesOn]
      rw [result]
      rfl

/-- Literal macro calls with any number of atomic arguments are accepted by
    the deep profile classifier. The successful-copy premise is retained so
    this can be used directly as a copy-to-profile callback; the structural
    source proof shows that argument arity does not require caller evidence. -/
theorem copyWithMacros_literalMacroCall_namedAtomArgs_success_implies_deepProfile
    (macros : List String) (holes : Holes) (macroHead : Atom)
    (known : macros.contains macroHead.name = true)
    (headNotHole : (lookup macroHead.name holes).isNone = true)
    (fuel origin fresh final : Nat) (atoms : List Atom) (copied : Tree)
    (accepted : copyWithMacros macros fuel origin holes [] fresh
      (.list (.atom macroHead :: atoms.map Tree.atom)) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list (.atom macroHead :: atoms.map Tree.atom))).isSome = true := by
  have atomSources : ∀ (atoms : List Atom),
      RecursiveMacroCopyProfileSources macros holes (atoms.map Tree.atom) 0 := by
    intro atoms
    induction atoms with
    | nil => exact .nil
    | cons atom tail ih =>
        exact .cons (.atom atom) (tail.map Tree.atom) 0 0 (.atom atom) ih
  have source : RecursiveMacroCopyProfileSource macros holes
      (.list (.atom macroHead :: atoms.map Tree.atom)) 0 := by
    exact .macroCall macroHead (atoms.map Tree.atom) 0 known headNotHole
      (atomSources atoms)
  exact deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
    macros holes (.list (.atom macroHead :: atoms.map Tree.atom)) 0 source

theorem copyWithMacros_literalMacroCall_namedAtomArgs_underRenames_success_implies_deepProfile
    (macros : List String) (holes : Holes) (macroHead : Atom)
    (known : macros.contains macroHead.name = true)
    (headNotHole : (lookup macroHead.name holes).isNone = true)
    (fuel origin fresh final : Nat) (renames : Renames) (atoms : List Atom) (copied : Tree)
    (accepted : copyWithMacros macros fuel origin holes renames fresh
      (.list (.atom macroHead :: atoms.map Tree.atom)) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list (.atom macroHead :: atoms.map Tree.atom))).isSome = true := by
  have atomSources : ∀ (atoms : List Atom),
      RecursiveMacroCopyProfileSources macros holes (atoms.map Tree.atom) 0 := by
    intro atoms
    induction atoms with
    | nil => exact .nil
    | cons atom tail ih => exact .cons (.atom atom) (tail.map Tree.atom) 0 0 (.atom atom) ih
  exact deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
    macros holes (.list (.atom macroHead :: atoms.map Tree.atom)) 0
    (.macroCall macroHead (atoms.map Tree.atom) 0 known headNotHole (atomSources atoms))

/- A syntactic grammar for recursively nested counter-neutral trees and
   literal macro calls. Unlike the profile source it records no advances or
   copier evidence; it only states which dispatch shapes occur in the syntax. -/
mutual
  inductive CounterNeutralMacroTree (macros : List String) (holes : Holes) :
      Tree → Type where
    | atom (value : Atom) : CounterNeutralMacroTree macros holes (.atom value)
    | neutralList (items : List Tree)
        (headSafe : CMacroCopy.counterNeutralListHead macros items = true)
        (children : CounterNeutralMacroTrees macros holes items) :
        CounterNeutralMacroTree macros holes (.list items)
    | macroCall (head : Atom) (arguments : List Tree)
        (known : macros.contains head.name = true)
        (headNotHole : (lookup head.name holes).isNone = true)
        (children : CounterNeutralMacroTrees macros holes arguments) :
        CounterNeutralMacroTree macros holes (.list (.atom head :: arguments))

  inductive CounterNeutralMacroTrees (macros : List String) (holes : Holes) :
      List Tree → Type where
    | nil : CounterNeutralMacroTrees macros holes []
    | cons (head : Tree) (tail : List Tree)
        (headSafe : CounterNeutralMacroTree macros holes head)
        (tailSafe : CounterNeutralMacroTrees macros holes tail) :
        CounterNeutralMacroTrees macros holes (head :: tail)
end

mutual
  def CounterNeutralMacroTree.toProfileSource
      (macros : List String) (holes : Holes) (tree : Tree)
      (safe : CounterNeutralMacroTree macros holes tree) :
      RecursiveMacroCopyProfileSource macros holes tree 0 := by
    cases safe with
    | atom value => exact .atom value
    | neutralList items headSafe children =>
        exact .neutralList items 0 headSafe
          (CounterNeutralMacroTrees.toProfileSources macros holes items children)
    | macroCall head arguments known headNotHole children =>
        exact .macroCall head arguments 0 known headNotHole
          (CounterNeutralMacroTrees.toProfileSources macros holes arguments children)

  def CounterNeutralMacroTrees.toProfileSources
      (macros : List String) (holes : Holes) (trees : List Tree)
      (safe : CounterNeutralMacroTrees macros holes trees) :
      RecursiveMacroCopyProfileSources macros holes trees 0 := by
    cases safe with
    | nil => exact .nil
    | cons head tail headSafe tailSafe =>
        exact .cons head tail 0 0
          (CounterNeutralMacroTree.toProfileSource macros holes head headSafe)
          (CounterNeutralMacroTrees.toProfileSources macros holes tail tailSafe)
end

/-- A literal macro call with recursively nested neutral syntax in each
    argument is accepted without a caller-supplied profile source. The syntax
    grammar is recursively checked, then translated into the existing profile
    source and deep classifier. -/
theorem deriveDeepProfile_literalMacroCall_recursiveNeutralArguments
    (macros : List String) (holes : Holes) (macroHead : Atom) (arguments : List Tree)
    (known : macros.contains macroHead.name = true)
    (headNotHole : (lookup macroHead.name holes).isNone = true)
    (argumentsSafe : CounterNeutralMacroTrees macros holes arguments) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list (.atom macroHead :: arguments))).isSome = true := by
  exact deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
    macros holes (.list (.atom macroHead :: arguments)) 0
    (.macroCall macroHead arguments 0 known headNotHole
      (CounterNeutralMacroTrees.toProfileSources macros holes arguments argumentsSafe))

/-- Successful copying of two constructor-pattern rows whose bodies are
    literal macro calls over atoms derives the case-profile acceptance. The
    first row has no pattern binders; the second row's binder names and
    distinctness are recovered from the successful case scan itself. -/
theorem copyCasesWithMacros_twoPatternLiteralMacroAtomArgs_success_profiles
    (macros : List String) (holes : Holes) (macroHead firstConstructor secondConstructor : Atom)
    (macroKnown : macros.contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name holes).isNone = true)
    (fuel origin fresh final : Nat) (parameters firstArgs secondArgs : List Atom)
    (copiedCases : List Tree)
    (accepted : copyCasesWithMacros macros (fuel + 1) origin holes [] fresh
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondArgs.map Tree.atom)]] =
      some (copiedCases, final)) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondArgs.map Tree.atom)]]).isSome = true := by
  have rows := copyCasesWithMacros_success_caseRows macros (fuel + 1) origin holes [] fresh
    ([.list [.list [.atom firstConstructor],
        .list (.atom macroHead :: firstArgs.map Tree.atom)],
      .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
        .list (.atom macroHead :: secondArgs.map Tree.atom)]]) copiedCases final accepted
  cases rows with
  | pattern firstCtor firstParams firstBody tail _ firstNamesMatch firstDistinct tailRows =>
      cases tailRows with
      | pattern secondCtor secondParams secondBody endRows secondNames secondNamesMatch secondDistinct endRowsProof =>
          cases endRowsProof with
          | nil =>
              cases fuel with
              | zero => simp [copyCasesWithMacros, operations] at accepted
              | succ caseFuel =>
                  obtain ⟨_firstCopiedParams, _firstNames, afterFirstPattern,
                    copiedFirstBody, afterFirstBody, copiedTail, _firstPatternCopy,
                    firstBodyCopy, tailCopy, _firstShape⟩ :=
                    copyCasesWithMacros_pattern_parts macros (caseFuel + 1) origin fresh final
                      holes [] (.atom firstConstructor) []
                      (.list (.atom macroHead :: firstArgs.map Tree.atom)) [
                        .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                          .list (.atom macroHead :: secondArgs.map Tree.atom)]] copiedCases
                      [] (by rfl) (by decide) accepted
                  have firstBodyProfile :=
                    copyWithMacros_literalMacroCall_namedAtomArgs_underRenames_success_implies_deepProfile
                      macros holes macroHead macroKnown macroHeadNotHole (caseFuel + 1) origin
                      afterFirstPattern afterFirstBody _firstNames firstArgs copiedFirstBody
                      (by simpa [copyWithMacros] using firstBodyCopy)
                  cases caseFuel with
                  | zero => simp [copyCasesWithMacros, operations] at tailCopy
                  | succ bodyFuel =>
                      have namesEq : secondNames = parameters.map Atom.name :=
                        Option.some.inj (secondNamesMatch.symm.trans
                          (patternNames_atomList parameters))
                      have parametersDistinct :
                          Lexical.distinctNames (parameters.map Atom.name) = true := by
                        rw [← namesEq]
                        exact secondDistinct
                      obtain ⟨_secondCopiedParams, _secondNames, afterSecondPattern,
                        copiedSecondBody, afterSecondBody, _emptyTail, _secondPatternCopy,
                        secondBodyCopy, _emptyTailCopy, _secondShape⟩ :=
                        copyCasesWithMacros_pattern_parts macros (bodyFuel + 1) origin afterFirstBody
                          final holes [] (.atom secondConstructor) (parameters.map Tree.atom)
                          (.list (.atom macroHead :: secondArgs.map Tree.atom)) [] copiedTail
                          (parameters.map Atom.name)
                          (patternNames_atomList parameters) parametersDistinct
                          tailCopy
                      have secondBodyProfile :=
                        copyWithMacros_literalMacroCall_namedAtomArgs_underRenames_success_implies_deepProfile
                          macros holes macroHead macroKnown macroHeadNotHole (bodyFuel + 1) origin
                          afterSecondPattern afterSecondBody _secondNames secondArgs copiedSecondBody
                          (by simpa [copyWithMacros] using secondBodyCopy)
                      have secondCaseProfile :=
                        deriveDeepCaseProfiles_singlePattern_ofBodyProfile macros holes
                          (.atom secondConstructor) (parameters.map Tree.atom)
                          (.list (.atom macroHead :: secondArgs.map Tree.atom)) secondBodyProfile
                      cases firstBodyResult :
                          deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                            macros holes (.list (.atom macroHead :: firstArgs.map Tree.atom)) with
                      | none => simp [firstBodyResult] at firstBodyProfile
                      | some firstBodyEvidence =>
                          cases tailResult :
                              deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros
                                holes [.list [.list
                                  (.atom secondConstructor :: parameters.map Tree.atom),
                                  .list (.atom macroHead :: secondArgs.map Tree.atom)]] with
                          | none => simp [tailResult] at secondCaseProfile
                          | some tailEvidence =>
                              simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                                firstBodyResult, tailResult]

/-- Generate a deep profile for a literal macro call whose arguments are any
    finite sequence of counter-neutral atom lists. Both the argument list and
    its recursive source evidence are built from syntax and head-safety facts. -/
theorem deriveDeepProfile_literalMacroCall_atomListArguments
    (macros : List String) (holes : Holes) (macroHead : Atom)
    (atomLists : List (List Atom))
    (known : macros.contains macroHead.name = true)
    (headNotHole : (lookup macroHead.name holes).isNone = true)
    (argumentsHeadSafe : ∀ atoms, atoms ∈ atomLists →
      CMacroCopy.counterNeutralListHead macros (atoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list (.atom macroHead :: atomLists.map
        (fun atoms => Tree.list (atoms.map Tree.atom))))).isSome = true := by
  have atomSources : ∀ (atoms : List Atom),
      RecursiveMacroCopyProfileSources macros holes (atoms.map Tree.atom) 0 := by
    intro atoms
    induction atoms with
    | nil => exact .nil
    | cons atom tail ih => exact .cons (.atom atom) (tail.map Tree.atom) 0 0 (.atom atom) ih
  have argumentSources : ∀ (atomLists : List (List Atom)),
      (∀ atoms, atoms ∈ atomLists →
        CMacroCopy.counterNeutralListHead macros (atoms.map Tree.atom) = true) →
      RecursiveMacroCopyProfileSources macros holes
        (atomLists.map (fun atoms => Tree.list (atoms.map Tree.atom))) 0 := by
    intro atomLists
    induction atomLists with
    | nil => intro _; exact .nil
    | cons atoms tail ih =>
        intro safe
        have atomsSafe := safe atoms (by simp)
        have tailSafe : ∀ candidate, candidate ∈ tail →
            CMacroCopy.counterNeutralListHead macros (candidate.map Tree.atom) = true := by
          intro candidate member
          exact safe candidate (by simp [member])
        exact .cons (.list (atoms.map Tree.atom))
          (tail.map (fun xs => Tree.list (xs.map Tree.atom))) 0 0
          (.neutralList (atoms.map Tree.atom) 0 atomsSafe (atomSources atoms))
          (ih tailSafe)
  let callSource : RecursiveMacroCopyProfileSource macros holes
      (.list (.atom macroHead :: atomLists.map
        (fun atoms => Tree.list (atoms.map Tree.atom)))) 0 :=
    .macroCall macroHead (atomLists.map (fun atoms => Tree.list (atoms.map Tree.atom)))
      0 known headNotHole (argumentSources atomLists argumentsHeadSafe)
  exact deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
    macros holes (.list (.atom macroHead :: atomLists.map
      (fun atoms => Tree.list (atoms.map Tree.atom)))) 0 callSource

/-- Single-list-argument specialization of
    `deriveDeepProfile_literalMacroCall_atomListArguments`. -/
theorem deriveDeepProfile_literalMacroCall_atomListArgument
    (macros : List String) (holes : Holes) (macroHead : Atom) (atoms : List Atom)
    (known : macros.contains macroHead.name = true)
    (headNotHole : (lookup macroHead.name holes).isNone = true)
    (argumentHeadSafe : CMacroCopy.counterNeutralListHead macros
      (atoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list [.atom macroHead, .list (atoms.map Tree.atom)])).isSome = true := by
  exact deriveDeepProfile_literalMacroCall_atomListArguments macros holes macroHead [atoms]
    known headNotHole (by
      intro candidate member
      have candidateEq : candidate = atoms := by simpa using member
      subst candidate
      exact argumentHeadSafe)

/-- Two pattern rows whose literal macro-call bodies each take a
    counter-neutral atom-list argument generate their deep case profile from
    the successful sequential scan. -/
theorem copyCasesWithMacros_twoPatternLiteralMacroAtomListArgs_success_profiles
    (macros : List String) (holes : Holes) (macroHead firstConstructor secondConstructor : Atom)
    (macroKnown : macros.contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name holes).isNone = true)
    (fuel origin fresh final : Nat) (parameters firstAtoms secondAtoms : List Atom)
    (firstArgumentSafe : CMacroCopy.counterNeutralListHead macros
      (firstAtoms.map Tree.atom) = true)
    (secondArgumentSafe : CMacroCopy.counterNeutralListHead macros
      (secondAtoms.map Tree.atom) = true)
    (copiedCases : List Tree)
    (accepted : copyCasesWithMacros macros (fuel + 1) origin holes [] fresh
      [.list [.list [.atom firstConstructor],
          .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]] =
      some (copiedCases, final)) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      [.list [.list [.atom firstConstructor],
          .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]]).isSome = true := by
  have firstBodyProfile := deriveDeepProfile_literalMacroCall_atomListArgument
    macros holes macroHead firstAtoms macroKnown macroHeadNotHole firstArgumentSafe
  have secondBodyProfile := deriveDeepProfile_literalMacroCall_atomListArgument
    macros holes macroHead secondAtoms macroKnown macroHeadNotHole secondArgumentSafe
  have rows := copyCasesWithMacros_success_caseRows macros (fuel + 1) origin holes [] fresh
    ([.list [.list [.atom firstConstructor],
        .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
      .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
        .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]]) copiedCases final
    accepted
  cases rows with
  | pattern firstCtor firstParams firstBody tail _ firstNamesMatch firstDistinct tailRows =>
      cases tailRows with
      | pattern secondCtor secondParams secondBody endRows secondNames secondNamesMatch
          secondDistinct endRowsProof =>
          cases endRowsProof with
          | nil =>
              have secondCaseProfile := deriveDeepCaseProfiles_singlePattern_ofBodyProfile
                macros holes (.atom secondConstructor) (parameters.map Tree.atom)
                (.list [.atom macroHead, .list (secondAtoms.map Tree.atom)])
                secondBodyProfile
              cases firstBodyResult :
                  deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                    macros holes (.list [.atom macroHead, .list (firstAtoms.map Tree.atom)]) with
              | none => simp [firstBodyResult] at firstBodyProfile
              | some firstBodyEvidence =>
                  cases tailResult : deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
                      macros holes [.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                        .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]] with
                  | none => simp [tailResult] at secondCaseProfile
                  | some tailEvidence =>
                      simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                        firstBodyResult, tailResult]

/-- Generalize the nested-argument case family to any finite number of
    counter-neutral atom-list arguments in each literal macro call. -/
theorem copyCasesWithMacros_twoPatternLiteralMacroAtomListArgsRows_success_profiles
    (macros : List String) (holes : Holes) (macroHead firstConstructor secondConstructor : Atom)
    (macroKnown : macros.contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name holes).isNone = true)
    (fuel origin fresh final : Nat) (parameters : List Atom)
    (firstAtomLists secondAtomLists : List (List Atom))
    (firstArgumentsSafe : ∀ atoms, atoms ∈ firstAtomLists →
      CMacroCopy.counterNeutralListHead macros (atoms.map Tree.atom) = true)
    (secondArgumentsSafe : ∀ atoms, atoms ∈ secondAtomLists →
      CMacroCopy.counterNeutralListHead macros (atoms.map Tree.atom) = true)
    (copiedCases : List Tree)
    (accepted : copyCasesWithMacros macros (fuel + 1) origin holes [] fresh
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))]] =
      some (copiedCases, final)) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))]]).isSome = true := by
  have firstBody := deriveDeepProfile_literalMacroCall_atomListArguments macros holes macroHead
    firstAtomLists macroKnown macroHeadNotHole firstArgumentsSafe
  have secondBody := deriveDeepProfile_literalMacroCall_atomListArguments macros holes macroHead
    secondAtomLists macroKnown macroHeadNotHole secondArgumentsSafe
  have rows := copyCasesWithMacros_success_caseRows macros (fuel + 1) origin holes [] fresh
    [.list [.list [.atom firstConstructor],
        .list (.atom macroHead :: firstAtomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom)))],
      .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
        .list (.atom macroHead :: secondAtomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom)))]] copiedCases final accepted
  cases rows with
  | pattern firstCtor firstParams firstTemplateBody tail _ firstNamesMatch firstDistinct tailRows =>
      cases tailRows with
      | pattern secondCtor secondParams secondTemplateBody endRows secondNames secondNamesMatch
          secondDistinct endRowsProof =>
          cases endRowsProof with
          | nil =>
              have secondCase := deriveDeepCaseProfiles_singlePattern_ofBodyProfile
                macros holes (.atom secondConstructor) (parameters.map Tree.atom)
                (.list (.atom macroHead :: secondAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))) secondBody
              cases firstResult :
                  deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                    macros holes (.list (.atom macroHead :: firstAtomLists.map
                      (fun atoms => Tree.list (atoms.map Tree.atom)))) with
              | none => simp [firstResult] at firstBody
              | some firstEvidence =>
                  cases tailResult : deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
                      macros holes [.list [.list
                        (.atom secondConstructor :: parameters.map Tree.atom),
                        .list (.atom macroHead :: secondAtomLists.map
                          (fun atoms => Tree.list (atoms.map Tree.atom)))]] with
                  | none => simp [tailResult] at secondCase
                  | some tailEvidence =>
                      simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                        firstResult, tailResult]

/-- A successful sequential case scan generates deep profiles for every
    default row whose body is a literal macro call over atomic arguments.
    The induction follows the copier's per-row fuel decrement and fresh
    counter threading. -/
theorem copyCases_defaultLiteralMacroAtomArgs_success_profiles
    (macros : List String) (holes : Holes) (macroHead : Atom)
    (macroKnown : macros.contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name holes).isNone = true)
    (fuel origin fresh final : Nat) (argumentLists : List (List Atom))
    (copiedCases : List Tree)
    (accepted : copyCasesWithMacros macros fuel origin holes [] fresh
      (argumentLists.map (fun atoms =>
        Tree.list [Tree.list [], Tree.list (.atom macroHead :: atoms.map Tree.atom)])) =
        some (copiedCases, final)) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      (argumentLists.map (fun atoms =>
        Tree.list [Tree.list [], Tree.list (.atom macroHead :: atoms.map Tree.atom)]))).isSome =
      true := by
  induction argumentLists generalizing fuel origin fresh final copiedCases with
  | nil => simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls]
  | cons atoms tail ih =>
      cases fuel with
      | zero => simp [copyCasesWithMacros, operations] at accepted
      | succ childFuel =>
          have accepted' : copyCasesWithMacros macros (childFuel + 1) origin holes [] fresh
              (.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)] ::
                tail.map (fun rest =>
                  Tree.list [Tree.list [], Tree.list (.atom macroHead :: rest.map Tree.atom)])) =
                some (copiedCases, final) := accepted
          obtain ⟨copiedBody, afterBody, copiedTail, bodyCopy, tailCopy, _shape⟩ :=
            NLisp.MacroTermination.copyCasesWithMacros_default_parts macros childFuel origin
              fresh final holes [] (.list (.atom macroHead :: atoms.map Tree.atom))
              (tail.map (fun rest =>
                Tree.list [Tree.list [], Tree.list (.atom macroHead :: rest.map Tree.atom)]))
              copiedCases accepted'
          have bodyAccepted : copyWithMacros macros childFuel origin holes [] fresh
              (.list (.atom macroHead :: atoms.map Tree.atom)) =
                some (copiedBody, afterBody) := by
            simpa [copyWithMacros] using bodyCopy
          have bodyProfile :=
            copyWithMacros_literalMacroCall_namedAtomArgs_success_implies_deepProfile
              macros holes macroHead macroKnown macroHeadNotHole childFuel origin fresh afterBody
              atoms copiedBody bodyAccepted
          have tailAccepted : copyCasesWithMacros macros childFuel origin holes [] afterBody
              (tail.map (fun rest =>
                Tree.list [Tree.list [], Tree.list (.atom macroHead :: rest.map Tree.atom)])) =
                some (copiedTail, final) := by
            simpa [copyCasesWithMacros] using tailCopy
          have tailProfiles := ih childFuel origin afterBody final copiedTail tailAccepted
          cases bodyResult : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
              macros holes (.list (.atom macroHead :: atoms.map Tree.atom)) with
          | none => simp [bodyResult] at bodyProfile
          | some bodyEvidence =>
              cases tailResult : deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls
                  macros holes (tail.map (fun rest =>
                    Tree.list [Tree.list [], Tree.list (.atom macroHead :: rest.map Tree.atom)])) with
              | none => simp [tailResult] at tailProfiles
              | some tailEvidence =>
                  simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                    bodyResult, tailResult]

theorem copyWithMacros_literalMacroCall_atomArgs_success_implies_deepProfile
    (macros : List String) (known : macros.contains "m" = true)
    (fuel origin fresh final : Nat) (atoms : List Atom) (copied : Tree)
    (accepted : copyWithMacros macros fuel origin [] [] fresh
      (.list (.atom ⟨"m", none, 0⟩ :: atoms.map Tree.atom)) =
        some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros [] (.list (.atom ⟨"m", none, 0⟩ :: atoms.map Tree.atom))).isSome = true := by
  exact copyWithMacros_literalMacroCall_namedAtomArgs_success_implies_deepProfile
    macros [] ⟨"m", none, 0⟩ known (by simp [lookup]) fuel origin fresh final atoms copied accepted

noncomputable def recursiveMacroCopyProfileSources_atomList
    (macros : List String) (holes : Holes) (atoms : List Atom) :
    RecursiveMacroCopyProfileSources macros holes (atoms.map Tree.atom) 0 := by
  induction atoms with
  | nil => exact .nil
  | cons atom tail ih =>
      exact .cons (.atom atom) (tail.map Tree.atom) 0 0 (.atom atom) ih

theorem deriveDeepProfile_atomList_ofCounterNeutral
    (macros : List String) (holes : Holes) (atoms : List Atom)
    (safe : CMacroCopy.counterNeutralListHead macros (atoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list (atoms.map Tree.atom))).isSome = true := by
  exact deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
    macros holes (.list (atoms.map Tree.atom)) 0
    (.neutralList (atoms.map Tree.atom) 0 safe
      (recursiveMacroCopyProfileSources_atomList macros holes atoms))

/-- A successful lambda copy with an atomic body produces its own deep
    classifier acceptance and exact fresh-counter equation. Parameter syntax
    and distinctness are recovered from copier success, and the binder advance
    is the length of the parameter list. -/
theorem copyWithMacros_lambda_atomicBody_success_deepProfile_and_counter
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (lambdaHead : Atom) (parameters : List Tree)
    (result : Tree) (bodyAtom : Atom) (copied : Tree)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom lambdaHead, .list parameters, result, .atom bodyAtom]) =
        some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list [.atom lambdaHead, .list parameters, result, .atom bodyAtom])).isSome = true ∧
      final = fresh + parameters.length := by
  obtain ⟨originalNames, parameterNamesMatch, parametersDistinct⟩ :=
    copyWithMacros_lambda_parameters_valid macros fuel origin holes renames fresh final
      lambdaHead parameters result (.atom bodyAtom) copied lambdaForm lambdaNotMacro
      lambdaNotHole accepted
  have source : RecursiveMacroCopyProfileSource macros holes
      (.list [.atom lambdaHead, .list parameters, result, .atom bodyAtom])
      (parameters.length + 0) := by
    exact .lambda lambdaHead parameters result (.atom bodyAtom) originalNames 0
      lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch parametersDistinct
      (.atom bodyAtom)
  have classifierAccepted :=
    deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
      macros holes (.list [.atom lambdaHead, .list parameters, result, .atom bodyAtom])
      (parameters.length + 0) source
  have counter := NLisp.MacroTermination.copyWithMacros_lambda_atomic_body_final_counter
    macros fuel origin fresh final holes renames lambdaHead parameters result bodyAtom copied
    originalNames lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch
    parametersDistinct accepted
  exact ⟨classifierAccepted, counter⟩

/-- The lambda result extends from an atomic body to an arbitrary flat list of
    atoms. The generated list profile proves that body copying preserves the
    counter, while copier success supplies the lambda parameter certificate. -/
theorem copyWithMacros_lambda_atomListBody_success_deepProfile_and_counter
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (lambdaHead : Atom) (parameters : List Tree)
    (result : Tree) (bodyAtoms : List Atom) (copied : Tree)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
    (bodySafe : CMacroCopy.counterNeutralListHead macros (bodyAtoms.map Tree.atom) = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom lambdaHead, .list parameters, result,
        .list (bodyAtoms.map Tree.atom)]) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list [.atom lambdaHead, .list parameters, result,
        .list (bodyAtoms.map Tree.atom)])).isSome = true ∧
      final = fresh + parameters.length := by
  obtain ⟨originalNames, parameterNamesMatch, parametersDistinct⟩ :=
    copyWithMacros_lambda_parameters_valid macros fuel origin holes renames fresh final
      lambdaHead parameters result (.list (bodyAtoms.map Tree.atom)) copied lambdaForm
      lambdaNotMacro lambdaNotHole accepted
  have bodySources := recursiveMacroCopyProfileSources_atomList macros holes bodyAtoms
  have bodySource : RecursiveMacroCopyProfileSource macros holes
      (.list (bodyAtoms.map Tree.atom)) 0 :=
    .neutralList (bodyAtoms.map Tree.atom) 0 bodySafe bodySources
  have source : RecursiveMacroCopyProfileSource macros holes
      (.list [.atom lambdaHead, .list parameters, result,
        .list (bodyAtoms.map Tree.atom)]) (parameters.length + 0) :=
    .lambda lambdaHead parameters result (.list (bodyAtoms.map Tree.atom)) originalNames 0
      lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch parametersDistinct bodySource
  have classifierAccepted :=
    deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
      macros holes (.list [.atom lambdaHead, .list parameters, result,
        .list (bodyAtoms.map Tree.atom)]) (parameters.length + 0) source
  have bodyPreserving := RecursiveMacroCopyProfileSource.counterAdvancingAt
    macros holes (.list (bodyAtoms.map Tree.atom)) 0 bodySource
  have counter := NLisp.MacroTermination.copyWithMacros_lambda_preservingAt_body_final_counter
    macros fuel origin fresh final holes renames lambdaHead parameters result
    (.list (bodyAtoms.map Tree.atom)) copied originalNames lambdaForm lambdaNotMacro
    lambdaNotHole parameterNamesMatch parametersDistinct bodyPreserving accepted
  exact ⟨classifierAccepted, counter⟩

/-- A lambda whose body is a literal macro call over a finite sequence of
    counter-neutral atom lists gets its recursive profile from that body
    classifier. The successful lambda copy supplies parameter parsing and
    distinctness, while the existing lambda counter theorem composes the
    generated body advance with binder allocation. -/
theorem copyWithMacros_lambda_literalMacroAtomLists_success_deepProfile_and_counter
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (lambdaHead macroHead : Atom) (parameters : List Tree)
    (result : Tree) (atomLists : List (List Atom)) (copied : Tree)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
    (macroKnown : macros.contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name holes).isNone = true)
    (argumentsHeadSafe : ∀ atoms, atoms ∈ atomLists →
      CMacroCopy.counterNeutralListHead macros (atoms.map Tree.atom) = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom lambdaHead, .list parameters, result,
        .list (.atom macroHead :: atomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom)))]) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list [.atom lambdaHead, .list parameters, result,
        .list (.atom macroHead :: atomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom)))])).isSome = true ∧
      ∃ bodyAdvance,
        final = fresh + parameters.length + bodyAdvance := by
  obtain ⟨originalNames, parameterNamesMatch, parametersDistinct⟩ :=
    copyWithMacros_lambda_parameters_valid macros fuel origin holes renames fresh final
      lambdaHead parameters result
      (.list (.atom macroHead :: atomLists.map
        (fun atoms => Tree.list (atoms.map Tree.atom)))) copied lambdaForm
      lambdaNotMacro lambdaNotHole accepted
  have bodySource : RecursiveMacroCopyProfileSource macros holes
      (.list (.atom macroHead :: atomLists.map
        (fun atoms => Tree.list (atoms.map Tree.atom)))) 0 := by
    have atomSources : ∀ (atoms : List Atom),
        RecursiveMacroCopyProfileSources macros holes (atoms.map Tree.atom) 0 := by
      intro atoms
      induction atoms with
      | nil => exact .nil
      | cons atom tail ih =>
          exact .cons (.atom atom) (tail.map Tree.atom) 0 0 (.atom atom) ih
    have argumentSources : ∀ (lists : List (List Atom)),
        (∀ atoms, atoms ∈ lists →
          CMacroCopy.counterNeutralListHead macros (atoms.map Tree.atom) = true) →
        RecursiveMacroCopyProfileSources macros holes
          (lists.map (fun atoms => Tree.list (atoms.map Tree.atom))) 0 := by
      intro lists
      induction lists with
      | nil => intro _; exact .nil
      | cons atoms tail ih =>
          intro safe
          have atomsSafe := safe atoms (by simp)
          have tailSafe : ∀ candidate, candidate ∈ tail →
              CMacroCopy.counterNeutralListHead macros (candidate.map Tree.atom) = true := by
            intro candidate member
            exact safe candidate (by simp [member])
          exact .cons (.list (atoms.map Tree.atom))
            (tail.map (fun xs => Tree.list (xs.map Tree.atom))) 0 0
            (.neutralList (atoms.map Tree.atom) 0 atomsSafe (atomSources atoms))
            (ih tailSafe)
    exact .macroCall macroHead
      (atomLists.map (fun atoms => Tree.list (atoms.map Tree.atom)))
      0 macroKnown macroHeadNotHole (argumentSources atomLists argumentsHeadSafe)
  have lambdaSource : RecursiveMacroCopyProfileSource macros holes
      (.list [.atom lambdaHead, .list parameters, result,
        .list (.atom macroHead :: atomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom)))]) parameters.length :=
    .lambda lambdaHead parameters result
      (.list (.atom macroHead :: atomLists.map
        (fun atoms => Tree.list (atoms.map Tree.atom))))
      originalNames 0 lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch
      parametersDistinct bodySource
  have classifierAccepted :=
    deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
      macros holes
      (.list [.atom lambdaHead, .list parameters, result,
        .list (.atom macroHead :: atomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom)))]) parameters.length lambdaSource
  have bodyAccepted := deriveDeepProfile_literalMacroCall_atomListArguments macros holes
    macroHead atomLists macroKnown macroHeadNotHole argumentsHeadSafe
  obtain ⟨bodyAdvance, bodyProfile⟩ := Classical.choice
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_correct
      macros holes
      (.list (.atom macroHead :: atomLists.map
        (fun atoms => Tree.list (atoms.map Tree.atom)))) bodyAccepted)
  have counter := NLisp.MacroTermination.copyWithMacros_lambda_advancingAt_body_final_counter
    macros fuel origin fresh final holes renames lambdaHead parameters result
    (.list (.atom macroHead :: atomLists.map
      (fun atoms => Tree.list (atoms.map Tree.atom)))) copied originalNames
    bodyAdvance lambdaForm lambdaNotMacro lambdaNotHole
    parameterNamesMatch parametersDistinct bodyProfile accepted
  exact ⟨classifierAccepted, ⟨bodyAdvance, by simpa [Nat.add_assoc] using counter⟩⟩

/-- The lambda/call success-to-profile theorem with recursively nested neutral
    argument trees. The body argument profile source is generated from the
    recursive syntax grammar, while parameter names and the exact counter are
    recovered from the successful lambda copy. -/
theorem copyWithMacros_lambda_literalMacroRecursiveNeutralArgs_success_deepProfile_and_counter
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (lambdaHead macroHead : Atom) (parameters : List Tree)
    (result : Tree) (arguments : List Tree) (copied : Tree)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
    (macroKnown : macros.contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name holes).isNone = true)
    (argumentsSafe : CounterNeutralMacroTrees macros holes arguments)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom lambdaHead, .list parameters, result,
        .list (.atom macroHead :: arguments)]) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.list [.atom lambdaHead, .list parameters, result,
        .list (.atom macroHead :: arguments)])).isSome = true ∧
      final = fresh + parameters.length := by
  obtain ⟨originalNames, parameterNamesMatch, parametersDistinct⟩ :=
    copyWithMacros_lambda_parameters_valid macros fuel origin holes renames fresh final
      lambdaHead parameters result (.list (.atom macroHead :: arguments)) copied
      lambdaForm lambdaNotMacro lambdaNotHole accepted
  have bodySource : RecursiveMacroCopyProfileSource macros holes
      (.list (.atom macroHead :: arguments)) 0 :=
    .macroCall macroHead arguments 0 macroKnown macroHeadNotHole
      (CounterNeutralMacroTrees.toProfileSources macros holes arguments argumentsSafe)
  have lambdaSource : RecursiveMacroCopyProfileSource macros holes
      (.list [.atom lambdaHead, .list parameters, result,
        .list (.atom macroHead :: arguments)]) parameters.length :=
    .lambda lambdaHead parameters result (.list (.atom macroHead :: arguments))
      originalNames 0 lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch
      parametersDistinct bodySource
  have classifierAccepted :=
    deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
      macros holes (.list [.atom lambdaHead, .list parameters, result,
        .list (.atom macroHead :: arguments)]) parameters.length lambdaSource
  have bodyAdvances := bodySource.counterAdvancingAt macros holes
    (.list (.atom macroHead :: arguments)) 0
  have counter := NLisp.MacroTermination.copyWithMacros_lambda_advancingAt_body_final_counter
    macros fuel origin fresh final holes renames lambdaHead parameters result
    (.list (.atom macroHead :: arguments)) copied originalNames 0 lambdaForm lambdaNotMacro
    lambdaNotHole parameterNamesMatch parametersDistinct bodyAdvances accepted
  exact ⟨classifierAccepted, by simpa using counter⟩

set_option maxHeartbeats 2000000 in
/-- Successful copying of two constructor rows derives case profiles when
    each body is a lambda around a literal macro call. Both lambda profiles
    are generated from syntax; the case scan supplies the sequential fuel,
    fresh-counter, and pattern-binder facts. -/
theorem copyCasesWithMacros_twoPatternLambdaLiteralMacroAtomLists_success_profiles
    (macros : List String) (holes : Holes)
    (firstConstructor secondConstructor lambdaHead macroHead : Atom)
    (caseParameters lambdaParameters : List Atom) (resultTree : Tree)
    (firstAtomLists secondAtomLists : List (List Atom))
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
    (macroKnown : macros.contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name holes).isNone = true)
    (firstArgumentsSafe : ∀ atoms, atoms ∈ firstAtomLists →
      CMacroCopy.counterNeutralListHead macros (atoms.map Tree.atom) = true)
    (secondArgumentsSafe : ∀ atoms, atoms ∈ secondAtomLists →
      CMacroCopy.counterNeutralListHead macros (atoms.map Tree.atom) = true)
    (fuel origin fresh final : Nat) (copiedCases : List Tree)
    (accepted : copyCasesWithMacros macros (fuel + 1) origin holes [] fresh
      [.list [.list [.atom firstConstructor],
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: firstAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom)))]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: secondAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom)))]]] = some (copiedCases, final)) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      [.list [.list [.atom firstConstructor],
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: firstAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom)))]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: secondAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom)))]]]).isSome = true := by
  have rows := copyCasesWithMacros_success_caseRows macros (fuel + 1) origin holes [] fresh
    ([.list [.list [.atom firstConstructor],
        .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
          .list (.atom macroHead :: firstAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))]],
     .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
        .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
          .list (.atom macroHead :: secondAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))]]]) copiedCases final accepted
  cases rows with
  | pattern _ _ _ tail _ _ _ tailRows =>
      cases tailRows with
      | pattern _ _ _ endRows rowNames secondNamesMatch secondDistinct endRowsProof =>
          cases endRowsProof with
          | nil =>
              cases fuel with
              | zero => simp [copyCasesWithMacros, operations] at accepted
              | succ caseFuel =>
                  obtain ⟨_copiedParameters, firstNames, afterFirstPattern,
                    copiedFirstBody, afterFirstBody, copiedTail, _patternCopy,
                    firstBodyCopy, tailCopy, _firstShape⟩ :=
                    copyCasesWithMacros_pattern_parts macros (caseFuel + 1) origin fresh final
                      holes [] (.atom firstConstructor) []
                      (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                        .list (.atom macroHead :: firstAtomLists.map
                          (fun atoms => Tree.list (atoms.map Tree.atom)))])
                      [.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                        .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                          .list (.atom macroHead :: secondAtomLists.map
                            (fun atoms => Tree.list (atoms.map Tree.atom)))]]]
                      copiedCases [] (by rfl) (by decide) accepted
                  have firstBodyAccepted :
                      copyWithMacros macros (caseFuel + 1) origin holes firstNames
                        afterFirstPattern
                        (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                          resultTree, .list (.atom macroHead :: firstAtomLists.map
                            (fun atoms => Tree.list (atoms.map Tree.atom)))]) =
                          some (copiedFirstBody, afterFirstBody) := by
                    simpa [copyWithMacros] using firstBodyCopy
                  have firstLambdaProfile :=
                    copyWithMacros_lambda_literalMacroAtomLists_success_deepProfile_and_counter
                      macros caseFuel origin afterFirstPattern afterFirstBody holes firstNames
                      lambdaHead macroHead (lambdaParameters.map Tree.atom) resultTree
                      firstAtomLists copiedFirstBody lambdaForm lambdaNotMacro lambdaNotHole
                      macroKnown macroHeadNotHole firstArgumentsSafe firstBodyAccepted
                  have firstCaseProfile := deriveDeepCaseProfiles_singlePattern_ofBodyProfile
                    macros holes (.atom firstConstructor) []
                    (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                      .list (.atom macroHead :: firstAtomLists.map
                        (fun atoms => Tree.list (atoms.map Tree.atom)))]) firstLambdaProfile.1
                  cases caseFuel with
                  | zero => simp [copyCasesWithMacros, operations] at tailCopy
                  | succ bodyFuel =>
                      have secondNamesEq :
                          rowNames = caseParameters.map Atom.name :=
                        Option.some.inj (secondNamesMatch.symm.trans
                          (patternNames_atomList caseParameters))
                      have distinctCaseParameters :
                          Lexical.distinctNames (caseParameters.map Atom.name) = true := by
                        rw [← secondNamesEq]
                        exact secondDistinct
                      have tailAccepted : copyCasesWithMacros macros (bodyFuel + 1 + 1)
                          origin holes [] afterFirstBody
                          [.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                            .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                              resultTree, .list (.atom macroHead :: secondAtomLists.map
                                (fun atoms => Tree.list (atoms.map Tree.atom)))]]]
                          = some (copiedTail, final) := by
                        simpa [copyCasesWithMacros] using tailCopy
                      obtain ⟨_copiedParameters, freshenedNames, afterSecondPattern,
                        copiedSecondBody, afterSecondBody, _emptyTail, _patternCopy,
                        secondBodyCopy, _emptyTailCopy, _secondShape⟩ :=
                        copyCasesWithMacros_pattern_parts macros (bodyFuel + 1) origin afterFirstBody
                          final holes [] (.atom secondConstructor) (caseParameters.map Tree.atom)
                          (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                            resultTree, .list (.atom macroHead :: secondAtomLists.map
                              (fun atoms => Tree.list (atoms.map Tree.atom)))]) [] copiedTail
                          (caseParameters.map Atom.name) (patternNames_atomList caseParameters)
                          distinctCaseParameters tailAccepted
                      have secondBodyAccepted :
                          copyWithMacros macros (bodyFuel + 1) origin holes freshenedNames
                            afterSecondPattern
                            (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                              resultTree, .list (.atom macroHead :: secondAtomLists.map
                                (fun atoms => Tree.list (atoms.map Tree.atom)))]) =
                            some (copiedSecondBody, afterSecondBody) := by
                        simpa [copyWithMacros] using secondBodyCopy
                      have secondLambdaProfile :=
                        copyWithMacros_lambda_literalMacroAtomLists_success_deepProfile_and_counter
                          macros bodyFuel origin afterSecondPattern afterSecondBody holes freshenedNames
                          lambdaHead macroHead (lambdaParameters.map Tree.atom) resultTree
                          secondAtomLists copiedSecondBody lambdaForm lambdaNotMacro lambdaNotHole
                          macroKnown macroHeadNotHole secondArgumentsSafe secondBodyAccepted
                      have secondCaseProfile := deriveDeepCaseProfiles_singlePattern_ofBodyProfile
                        macros holes (.atom secondConstructor) (caseParameters.map Tree.atom)
                        (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                          .list (.atom macroHead :: secondAtomLists.map
                            (fun atoms => Tree.list (atoms.map Tree.atom)))]) secondLambdaProfile.1
                      cases firstResult :
                          deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                            macros holes
                            (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                              resultTree, .list (.atom macroHead :: firstAtomLists.map
                                (fun atoms => Tree.list (atoms.map Tree.atom)))]) with
                      | none =>
                          have impossible : False := by
                            simpa [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                              firstResult] using firstCaseProfile
                          exact False.elim impossible
                      | some firstEvidence =>
                          cases secondResult :
                              deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                macros holes
                                (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                                  resultTree, .list (.atom macroHead :: secondAtomLists.map
                                    (fun atoms => Tree.list (atoms.map Tree.atom)))]) with
                          | none =>
                              have impossible : False := by
                                simpa [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                                  secondResult] using secondCaseProfile
                              exact False.elim impossible
                          | some secondEvidence =>
                              simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                                firstResult, secondResult]


set_option maxHeartbeats 2000000 in
/-- Successful copying of two constructor rows derives case profiles when
    each body is a lambda around a literal macro call with recursively
    neutral arguments. The syntax grammar generates profiles; the sequential
    case scan supplies fuel and pattern-binder facts. -/
theorem copyCasesWithMacros_twoPatternLambdaRecursiveNeutralArgs_success_profiles
    (macros : List String) (holes : Holes)
    (firstConstructor secondConstructor lambdaHead macroHead : Atom)
    (caseParameters lambdaParameters : List Atom) (resultTree : Tree)
    (firstArguments secondArguments : List Tree)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
    (macroKnown : macros.contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name holes).isNone = true)
    (firstArgumentsSafe : CounterNeutralMacroTrees macros holes firstArguments)
    (secondArgumentsSafe : CounterNeutralMacroTrees macros holes secondArguments)
    (fuel origin fresh final : Nat) (copiedCases : List Tree)
    (accepted : copyCasesWithMacros macros (fuel + 1) origin holes [] fresh
      [.list [.list [.atom firstConstructor],
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: firstArguments)]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: secondArguments)]]] = some (copiedCases, final)) :
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls macros holes
      [.list [.list [.atom firstConstructor],
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: firstArguments)]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: secondArguments)]]]).isSome = true := by
  have rows := copyCasesWithMacros_success_caseRows macros (fuel + 1) origin holes [] fresh
    ([.list [.list [.atom firstConstructor],
        .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
          .list (.atom macroHead :: firstArguments)]],
     .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
        .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
          .list (.atom macroHead :: secondArguments)]]]) copiedCases final accepted
  cases rows with
  | pattern _ _ _ tail _ _ _ tailRows =>
      cases tailRows with
      | pattern _ _ _ endRows rowNames secondNamesMatch secondDistinct endRowsProof =>
          cases endRowsProof with
          | nil =>
              cases fuel with
              | zero => simp [copyCasesWithMacros, operations] at accepted
              | succ caseFuel =>
                  obtain ⟨_copiedParameters, firstNames, afterFirstPattern,
                    copiedFirstBody, afterFirstBody, copiedTail, _patternCopy,
                    firstBodyCopy, tailCopy, _firstShape⟩ :=
                    copyCasesWithMacros_pattern_parts macros (caseFuel + 1) origin fresh final
                      holes [] (.atom firstConstructor) []
                      (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                        .list (.atom macroHead :: firstArguments)])
                      [.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                        .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                          .list (.atom macroHead :: secondArguments)]]]
                      copiedCases [] (by rfl) (by decide) accepted
                  have firstBodyAccepted :
                      copyWithMacros macros (caseFuel + 1) origin holes firstNames
                        afterFirstPattern
                        (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                          resultTree, .list (.atom macroHead :: firstArguments)]) =
                          some (copiedFirstBody, afterFirstBody) := by
                    simpa [copyWithMacros] using firstBodyCopy
                  have firstLambdaProfile :=
                    copyWithMacros_lambda_literalMacroRecursiveNeutralArgs_success_deepProfile_and_counter
                      macros caseFuel origin afterFirstPattern afterFirstBody holes firstNames
                      lambdaHead macroHead (lambdaParameters.map Tree.atom) resultTree
                      firstArguments copiedFirstBody lambdaForm lambdaNotMacro lambdaNotHole
                      macroKnown macroHeadNotHole firstArgumentsSafe firstBodyAccepted
                  have firstCaseProfile := deriveDeepCaseProfiles_singlePattern_ofBodyProfile
                    macros holes (.atom firstConstructor) []
                    (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                      .list (.atom macroHead :: firstArguments)]) firstLambdaProfile.1
                  cases caseFuel with
                  | zero => simp [copyCasesWithMacros, operations] at tailCopy
                  | succ bodyFuel =>
                      have secondNamesEq :
                          rowNames = caseParameters.map Atom.name :=
                        Option.some.inj (secondNamesMatch.symm.trans
                          (patternNames_atomList caseParameters))
                      have distinctCaseParameters :
                          Lexical.distinctNames (caseParameters.map Atom.name) = true := by
                        rw [← secondNamesEq]
                        exact secondDistinct
                      have tailAccepted : copyCasesWithMacros macros (bodyFuel + 1 + 1)
                          origin holes [] afterFirstBody
                          [.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                            .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                              resultTree, .list (.atom macroHead :: secondArguments)]]]
                          = some (copiedTail, final) := by
                        simpa [copyCasesWithMacros] using tailCopy
                      obtain ⟨_copiedParameters, freshenedNames, afterSecondPattern,
                        copiedSecondBody, afterSecondBody, _emptyTail, _patternCopy,
                        secondBodyCopy, _emptyTailCopy, _secondShape⟩ :=
                        copyCasesWithMacros_pattern_parts macros (bodyFuel + 1) origin afterFirstBody
                          final holes [] (.atom secondConstructor) (caseParameters.map Tree.atom)
                          (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                            resultTree, .list (.atom macroHead :: secondArguments)]) [] copiedTail
                          (caseParameters.map Atom.name) (patternNames_atomList caseParameters)
                          distinctCaseParameters tailAccepted
                      have secondBodyAccepted :
                          copyWithMacros macros (bodyFuel + 1) origin holes freshenedNames
                            afterSecondPattern
                            (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                              resultTree, .list (.atom macroHead :: secondArguments)]) =
                            some (copiedSecondBody, afterSecondBody) := by
                        simpa [copyWithMacros] using secondBodyCopy
                      have secondLambdaProfile :=
                        copyWithMacros_lambda_literalMacroRecursiveNeutralArgs_success_deepProfile_and_counter
                          macros bodyFuel origin afterSecondPattern afterSecondBody holes freshenedNames
                          lambdaHead macroHead (lambdaParameters.map Tree.atom) resultTree
                          secondArguments copiedSecondBody lambdaForm lambdaNotMacro lambdaNotHole
                          macroKnown macroHeadNotHole secondArgumentsSafe secondBodyAccepted
                      have secondCaseProfile := deriveDeepCaseProfiles_singlePattern_ofBodyProfile
                        macros holes (.atom secondConstructor) (caseParameters.map Tree.atom)
                        (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                          .list (.atom macroHead :: secondArguments)]) secondLambdaProfile.1
                      cases firstResult :
                          deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                            macros holes
                            (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                              resultTree, .list (.atom macroHead :: firstArguments)]) with
                      | none =>
                          have impossible : False := by
                            simpa [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                              firstResult] using firstCaseProfile
                          exact False.elim impossible
                      | some firstEvidence =>
                          cases secondResult :
                              deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                                macros holes
                                (.list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom),
                                  resultTree, .list (.atom macroHead :: secondArguments)]) with
                          | none =>
                              have impossible : False := by
                                simpa [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                                  secondResult] using secondCaseProfile
                              exact False.elim impossible
                          | some secondEvidence =>
                              simp [deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls,
                                firstResult, secondResult]


/-- A successful atomic copy supplies its own zero-advance deep profile. This
    is the base case for deriving match profiles from the successful root
    copy, with the copy's symbolic fuel, origin, renames, and fresh counter. -/
theorem copyWithMacros_atom_hasDeepProfile
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (atom : Atom) (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros fuel origin holes renames fresh
      (.atom atom) = some (copied, final)) :
    ∃ profile : CMacroCopy.CounterAdvancingInitializerAt macros holes
        (.atom atom) 0,
      deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        macros holes (.atom atom) = some ⟨0, profile⟩ ∧
      final = fresh := by
  have finalEq := copyWithMacros_atom_keeps_counter macros fuel origin holes renames
    fresh atom copied final accepted
  have profileResult :=
    deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_atom_advance
      macros holes atom
  cases derived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes (.atom atom) with
  | none => simp [derived] at profileResult
  | some profile =>
      rcases profile with ⟨advance, evidence⟩
      have advanceZero : advance = 0 := by simpa [derived] using profileResult
      subst advance
      exact ⟨evidence, derived, finalEq⟩

/-- A successful `copyMany` of a flat atom list yields deep tree-list
    classifier acceptance. The proof follows the copier's symbolic fuel
    recursion and derives each head's zero-advance profile from its actual
    atomic copy success. -/
theorem copyManyWithMacros_atomList_deepProfiles_ofSuccess
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (atoms : List Atom) (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros fuel origin holes renames fresh
      (atoms.map Tree.atom) = some (copied, final)) :
    (deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
      (atoms.map Tree.atom)).isSome = true := by
  induction fuel generalizing atoms origin renames fresh copied final with
  | zero =>
      cases atoms with
      | nil => rfl
      | cons atom tail => simp [copyManyWithMacros, operations] at accepted
  | succ childFuel ih =>
      cases atoms with
      | nil => rfl
      | cons atom tail =>
          obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, _shape⟩ :=
            copyManyWithMacros_cons_parts_succ macros childFuel origin holes renames fresh
              (.atom atom) (tail.map Tree.atom) copied final accepted
          obtain ⟨headProfile, headEquation, _headCounter⟩ :=
            copyWithMacros_atom_hasDeepProfile macros childFuel origin fresh holes renames atom
              copiedHead middle (by simpa [copyWithMacros] using headCopy)
          have headAccepted :
              (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
                macros holes (.atom atom)).isSome = true := by
            simp [headEquation]
          have tailAccepted := ih origin middle renames tail copiedTail final tailCopy
          cases headDerived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
              macros holes (.atom atom) with
          | none => simp [headDerived] at headAccepted
          | some headEvidence =>
              cases tailDerived : deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls
                  macros holes (tail.map Tree.atom) with
              | none => simp [tailDerived] at tailAccepted
              | some tailEvidence =>
                  simp [deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls,
                    headDerived, tailDerived]

/-- The deepest tree-list classifier accepts any list whose elements have
    accepted initializer profiles. This packages the head/tail profile
    composition used by macro arguments, scrutinees, and ordinary fallbacks. -/
theorem deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls_accepts_children
    (macros : List String) (holes : Holes) (trees : List Tree)
    (childrenAccepted : ∀ tree, tree ∈ trees →
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        macros holes tree).isSome = true) :
    (deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes trees).isSome = true := by
  induction trees with
  | nil => rfl
  | cons head tail ih =>
      have headAccepted := childrenAccepted head (by simp)
      have tailAccepted : ∀ tree, tree ∈ tail →
          (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
            macros holes tree).isSome = true := by
        intro tree member
        exact childrenAccepted tree (by simp [member])
      have tailResult := ih tailAccepted
      cases headProfile : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
          macros holes head with
      | none => simp [headProfile] at headAccepted
      | some headEvidence =>
          cases tailProfile : deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls
              macros holes tail with
          | none => simp [tailProfile] at tailResult
          | some tailEvidence => simp [deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls,
              headProfile, tailProfile]

theorem deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls_atomList_advance
    (macros : List String) (holes : Holes) (atoms : List Atom) :
    (deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
      (atoms.map Tree.atom)).map PSigma.fst = some 0 := by
  induction atoms with
  | nil => rfl
  | cons atom tail ih =>
      have headMap :=
        deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_atom_advance
          macros holes atom
      have headParts : ∃ profile,
          deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
            macros holes (.atom atom) = some ⟨0, profile⟩ := by
        cases headResult : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
            macros holes (.atom atom) with
        | none => simp [headResult] at headMap
        | some pair =>
            rcases pair with ⟨advance, profile⟩
            have advanceZero : advance = 0 := by simpa [headResult] using headMap
            subst advance
            exact ⟨profile, rfl⟩
      have tailParts : ∃ profile,
          deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls macros holes
            (tail.map Tree.atom) = some ⟨0, profile⟩ := by
        cases tailResult : deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls
            macros holes (tail.map Tree.atom) with
        | none => simp [tailResult] at ih
        | some pair =>
            rcases pair with ⟨advance, profile⟩
            have advanceZero : advance = 0 := by simpa [tailResult] using ih
            subst advance
            exact ⟨profile, rfl⟩
      obtain ⟨headProfile, headEq⟩ := headParts
      obtain ⟨tailProfile, tailEq⟩ := tailParts
      simp [deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls, headEq, tailEq]

/-- Every successful copy of a flat atom list preserves the fresh counter,
    with the proof profile generated by the deep classifier rather than
    supplied by the caller. -/
theorem copyManyWithMacros_atomList_preserves_counter_ofDeepProfile
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (atoms : List Atom) (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros fuel origin holes renames fresh
      (atoms.map Tree.atom) = some (copied, final)) :
    final = fresh := by
  have profileAdvance :=
    deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls_atomList_advance
      macros holes atoms
  cases profileResult : deriveRecursiveMacroCopyProfileTreesDeepWithMacroCalls
      macros holes (atoms.map Tree.atom) with
  | none => simp [profileResult] at profileAdvance
  | some pair =>
      rcases pair with ⟨advance, profile⟩
      have advanceZero : advance = 0 := by
        simpa [profileResult] using profileAdvance
      subst advance
      exact copyManyWithMacros_advancingAt_counter macros fuel origin holes renames fresh
        (atoms.map Tree.atom) copied final 0 profile accepted

theorem deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeep_correct
    (macros : List String) (holes : Holes) (tree : Tree)
    (accepted : (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeep
      macros holes tree).isSome = true) :
    Nonempty (Σ' advance, CMacroCopy.CounterAdvancingInitializerAt macros holes tree advance) := by
  cases derived : deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeep
      macros holes tree with
  | none => simp [derived] at accepted
  | some profile => exact ⟨profile⟩



theorem RootExpansionEvidence.final_ge_fresh_ofDeepCounterProfile
    {rules : List (Nat × Tree)} {fuel fresh final : Nat} {input output : Tree}
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      rules fuel fresh input output final)
    (classified : (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames rules) root.holes root.template).isSome = true) :
    fresh ≤ final := by
  obtain ⟨advance, profile⟩ :=
    deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_correct
      (macroNames rules) root.holes root.template classified
  have exactAdvance := profile fuel root.origin [] fresh output final root.copied
  omega

def deriveRecursiveMacroCopyProfileCaseSourcesWithMatch (macros : List String)
    (holes : Holes) (cases : List Tree) : Option (Σ advance,
      RecursiveMacroCopyProfileCaseSources macros holes cases advance) :=
  match cases with
  | [] => some ⟨0, .nil⟩
  | .list [.list [], body] :: tail =>
      match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch macros holes body,
          deriveRecursiveMacroCopyProfileCaseSourcesWithMatch macros holes tail with
      | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
          some ⟨bodyAdvance + tailAdvance,
            .emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources⟩
      | _, _ => none
  | .list [.list (constructor :: parameters), body] :: tail =>
      match deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch macros holes body,
          deriveRecursiveMacroCopyProfileCaseSourcesWithMatch macros holes tail with
      | some ⟨bodyAdvance, bodyProfile⟩, some ⟨tailAdvance, tailSources⟩ =>
          some ⟨parameters.length + bodyAdvance + tailAdvance,
            .boundPattern constructor parameters body tail bodyAdvance tailAdvance
              bodyProfile tailSources⟩
      | _, _ => none
  | _ => none
termination_by recursiveMacroCopyProfileTreesMeasure cases
decreasing_by
  all_goals simp_wf
  all_goals rw [recursiveMacroCopyProfileTreesMeasure_cons]
  all_goals omega

theorem deriveRecursiveMacroCopyProfileCaseSourcesWithMatch_correct
    (macros : List String) (holes : Holes) (cases : List Tree)
    (accepted :
      (deriveRecursiveMacroCopyProfileCaseSourcesWithMatch macros holes cases).isSome = true) :
    Nonempty (Σ advance, RecursiveMacroCopyProfileCaseSources macros holes cases advance) := by
  cases derived : deriveRecursiveMacroCopyProfileCaseSourcesWithMatch macros holes cases with
  | none => simp [derived] at accepted
  | some sources => exact ⟨sources⟩

def RecursiveMacroCopyProfileCaseSources.tokenSchedule
    {macros : List String} {holes : Holes} {cases : List Tree} {advance : Nat}
    (sources : RecursiveMacroCopyProfileCaseSources macros holes cases advance)
    (fresh : Nat) : List Nat :=
  match sources with
  | .nil => []
  | .emptyPattern _ _ bodyAdvance _ _ tailSources =>
      tailSources.tokenSchedule (fresh + bodyAdvance)
  | .boundPattern _ parameters _ _ bodyAdvance _ _ tailSources =>
      CMacroCopy.counterTokens fresh parameters.length ++
        tailSources.tokenSchedule (fresh + parameters.length + bodyAdvance)

theorem copyCasesWithMacros_profile_tokenSchedule
    (macros : List String) (fuel origin : Nat) (holes : Holes) (names : Renames)
    (fresh : Nat) (cases outputs : List Tree) (final advance : Nat)
    (sources : RecursiveMacroCopyProfileCaseSources macros holes cases advance)
    (accepted : copyCasesWithMacros macros fuel origin holes names fresh cases =
      some (outputs, final)) :
    CMacroCopy.counterPreservingCaseTokens outputs = sources.tokenSchedule fresh := by
  induction sources generalizing fuel origin names fresh outputs final with
  | nil =>
      cases fuel with
      | zero => simp [copyCasesWithMacros, operations] at accepted
      | succ fuel =>
          simp only [copyCasesWithMacros, operations] at accepted
          have tupleEq := Option.some.inj accepted
          have copiedEmpty : outputs = [] := by
            simpa using (congrArg Prod.fst tupleEq).symm
          subst outputs
          rfl
  | @emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      cases fuel with
      | zero => simp [copyCasesWithMacros, operations] at accepted
      | succ fuel =>
          simp only [copyCasesWithMacros, operations] at accepted
          generalize bodyResult : (operations macros fuel).copy origin holes names fresh body =
            bodyOption at accepted
          cases bodyOption with
          | none => simp [bodyResult] at accepted
          | some bodyOutput =>
              rcases bodyOutput with ⟨bodyCopy, afterBody⟩
              generalize tailResult : (operations macros fuel).copyCases origin holes names
                afterBody tail = tailOption at accepted
              cases tailOption with
              | none => simp [bodyResult, tailResult] at accepted
              | some tailOutput =>
                  rcases tailOutput with ⟨tailCopies, endCounter⟩
                  have acceptedParts := accepted
                  simp [bodyResult, tailResult] at acceptedParts
                  have copiedShape : outputs =
                      .list [.list [], bodyCopy] :: tailCopies := acceptedParts.1.symm
                  have bodyCounter := bodyProfile fuel origin names fresh bodyCopy afterBody
                    bodyResult
                  have tailSequence := ih fuel origin names afterBody tailCopies endCounter
                    (by
                      change (operations macros fuel).copyCases origin holes names afterBody tail =
                        some (tailCopies, endCounter)
                      exact tailResult)
                  subst outputs
                  simp [CMacroCopy.counterPreservingCaseTokens,
                    RecursiveMacroCopyProfileCaseSources.tokenSchedule,
                    bodyCounter, tailSequence]
  | @boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      cases fuel with
      | zero => simp [copyCasesWithMacros, operations] at accepted
      | succ fuel =>
          simp only [copyCasesWithMacros, operations] at accepted
          generalize namesResult : patternNames parameters = namesOption at accepted
          cases namesOption with
          | none => simp [namesResult] at accepted
          | some originals =>
              generalize distinctResult : Lexical.distinctNames originals = distinct at accepted
              cases distinct <;> simp [namesResult, distinctResult] at accepted
              generalize patternResult : (operations macros fuel).copyPattern holes names fresh
                parameters = patternOption at accepted
              cases patternOption with
              | none => simp [namesResult, distinctResult, patternResult] at accepted
              | some patternOutput =>
                  rcases patternOutput with ⟨parameterCopies, localNames, afterPattern⟩
                  generalize bodyResult : (operations macros fuel).copy origin holes localNames
                    afterPattern body = bodyOption at accepted
                  cases bodyOption with
                  | none => simp [namesResult, distinctResult, patternResult, bodyResult] at accepted
                  | some bodyOutput =>
                      rcases bodyOutput with ⟨bodyCopy, afterBody⟩
                      generalize tailResult : (operations macros fuel).copyCases origin holes names
                        afterBody tail = tailOption at accepted
                      cases tailOption with
                      | none => simp [namesResult, distinctResult, patternResult, bodyResult,
                          tailResult] at accepted
                      | some tailOutput =>
                          rcases tailOutput with ⟨tailCopies, endCounter⟩
                          have acceptedParts := accepted
                          simp [namesResult, distinctResult, patternResult, bodyResult, tailResult]
                            at acceptedParts
                          have copiedShape : outputs = .list
                              [.list (constructor :: parameterCopies), bodyCopy] :: tailCopies :=
                            acceptedParts.1.symm
                          have patternSequence := copyPatternWithMacros_token_sequence macros fuel
                            holes names fresh parameters parameterCopies localNames afterPattern (by
                              change (operations macros fuel).copyPattern holes names fresh parameters =
                                some (parameterCopies, localNames, afterPattern)
                              exact patternResult)
                          have patternCounter := copyPatternWithMacros_counter macros fuel holes names
                            fresh parameters parameterCopies localNames afterPattern (by
                              change (operations macros fuel).copyPattern holes names fresh parameters =
                                some (parameterCopies, localNames, afterPattern)
                              exact patternResult)
                          have bodyCounter := bodyProfile fuel origin localNames afterPattern
                            bodyCopy afterBody bodyResult
                          have tailSequence := ih fuel origin names afterBody tailCopies endCounter
                            (by
                              change (operations macros fuel).copyCases origin holes names afterBody tail =
                                some (tailCopies, endCounter)
                              exact tailResult)
                          have afterBodyEq : afterBody =
                              fresh + parameters.length + bodyAdvance := by
                            rw [bodyCounter, patternCounter]
                          subst outputs
                          rw [afterBodyEq] at tailSequence
                          simp [CMacroCopy.counterPreservingCaseTokens,
                            RecursiveMacroCopyProfileCaseSources.tokenSchedule,
                            patternSequence, tailSequence]

theorem list_mem_append_iff {α : Type} (value : α) (left right : List α) :
    value ∈ left ++ right ↔ value ∈ left ∨ value ∈ right := by
  induction left with
  | nil => simp
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons, ih, or_assoc]

theorem RecursiveMacroCopyProfileCaseSources.tokenSchedule_within_interval
    {macros : List String} {holes : Holes} {cases : List Tree} {advance : Nat}
    (sources : RecursiveMacroCopyProfileCaseSources macros holes cases advance)
    (fresh token : Nat) (member : token ∈ sources.tokenSchedule fresh) :
    ∃ counter, fresh < counter ∧ counter ≤ fresh + advance ∧ token = 3 * counter + 2 := by
  induction sources generalizing fresh token with
  | nil => simp [RecursiveMacroCopyProfileCaseSources.tokenSchedule] at member
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      have tailMember : token ∈ tailSources.tokenSchedule (fresh + bodyAdvance) := member
      obtain ⟨counter, lower, upper, tokenEq⟩ :=
        ih (fresh + bodyAdvance) token tailMember
      refine ⟨counter, ?_, ?_, tokenEq⟩ <;> omega
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      simp only [RecursiveMacroCopyProfileCaseSources.tokenSchedule] at member
      have memberCases := (list_mem_append_iff token
        (CMacroCopy.counterTokens fresh parameters.length)
        (tailSources.tokenSchedule (fresh + parameters.length + bodyAdvance))).mp member
      rcases memberCases with prefixMember | tailMember
      · obtain ⟨counter, lower, upper, tokenEq⟩ :=
          CMacroCopy.counterTokens_within_interval fresh parameters.length token prefixMember
        refine ⟨counter, lower, ?_, tokenEq⟩ <;> omega
      · obtain ⟨counter, lower, upper, tokenEq⟩ :=
          ih (fresh + parameters.length + bodyAdvance) token tailMember
        refine ⟨counter, ?_, ?_, tokenEq⟩ <;> omega

theorem unique_append_of_disjoint {left right : List Nat}
    (leftUnique : CMacroCopy.Unique left) (rightUnique : CMacroCopy.Unique right)
    (disjoint : ∀ token, token ∈ left → token ∉ right) :
    CMacroCopy.Unique (left ++ right) := by
  induction left generalizing right rightUnique with
  | nil => simpa using rightUnique
  | cons head tail ih =>
      simp only [CMacroCopy.Unique] at leftUnique
      rcases leftUnique with ⟨headNotTail, tailUnique⟩
      simp only [List.cons_append, CMacroCopy.Unique]
      constructor
      · intro member
        have memberCases := (list_mem_append_iff head tail right).mp member
        rcases memberCases with fromTail | fromRight
        · exact headNotTail fromTail
        · exact disjoint head (by simp) fromRight
      · exact ih tailUnique rightUnique (by
          intro token member
          exact disjoint token (by simp [member]))

theorem RecursiveMacroCopyProfileCaseSources.tokenSchedule_unique
    {macros : List String} {holes : Holes} {cases : List Tree} {advance : Nat}
    (sources : RecursiveMacroCopyProfileCaseSources macros holes cases advance)
    (fresh : Nat) : CMacroCopy.Unique (sources.tokenSchedule fresh) := by
  induction sources generalizing fresh with
  | nil => simp [tokenSchedule, CMacroCopy.Unique]
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      exact ih (fresh + bodyAdvance)
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance bodyProfile
      tailSources ih =>
      have prefixUnique := CMacroCopy.counterTokens_distinct fresh parameters.length
      let prefixTokens := CMacroCopy.counterTokens fresh parameters.length
      let tailTokens := tailSources.tokenSchedule (fresh + parameters.length + bodyAdvance)
      have tailUnique := ih (fresh + parameters.length + bodyAdvance)
      have disjoint : ∀ token, token ∈ prefixTokens → token ∉ tailTokens := by
        intro token prefixMember tailMember
        obtain ⟨prefixCounter, prefixLower, prefixUpper, prefixEq⟩ :=
          CMacroCopy.counterTokens_within_interval fresh parameters.length token prefixMember
        obtain ⟨tailCounter, tailLower, tailUpper, tailEq⟩ :=
          tailSources.tokenSchedule_within_interval
            (fresh + parameters.length + bodyAdvance) token tailMember
        have countersEq : prefixCounter = tailCounter := by
          rw [prefixEq] at tailEq
          omega
        omega
      have appendUnique := unique_append_of_disjoint prefixUnique tailUnique disjoint
      simpa [RecursiveMacroCopyProfileCaseSources.tokenSchedule, prefixTokens, tailTokens]
        using appendUnique

theorem RecursiveMacroCopyProfileCaseSources.tokenSchedule_reservedClass
    {macros : List String} {holes : Holes} {cases : List Tree} {advance : Nat}
    (sources : RecursiveMacroCopyProfileCaseSources macros holes cases advance)
    (fresh token : Nat) (member : token ∈ sources.tokenSchedule fresh) : token % 3 = 2 := by
  obtain ⟨counter, _lower, _upper, tokenEq⟩ :=
    sources.tokenSchedule_within_interval fresh token member
  omega

def CTypedMatchCasesCopyEvidence.binderTokenEvidence_ofProfileSources
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (advance : Nat)
    (sources : RecursiveMacroCopyProfileCaseSources macros evidence.holes caseRows advance) :
    CTypedMatchBinderTokenEvidence macros evidence.fresh evidence.afterScrutinee
      evidence.final evidence.copiedCases := by
  have tokenSchedule := copyCasesWithMacros_profile_tokenSchedule macros evidence.fuel
    evidence.origin evidence.holes [] evidence.afterScrutinee caseRows evidence.copiedCases
    evidence.final advance sources evidence.casesCopy
  have finalCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros evidence.fuel
    evidence.origin evidence.holes [] evidence.afterScrutinee caseRows evidence.copiedCases
    evidence.final advance (sources.counterAdvancingAt macros evidence.holes caseRows advance)
    evidence.casesCopy
  refine ⟨?_, ?_, ?_⟩
  · rw [tokenSchedule]
    exact sources.tokenSchedule_unique evidence.afterScrutinee
  · intro sourceToken sourceClass
    rw [tokenSchedule]
    intro member
    have generatedClass := sources.tokenSchedule_reservedClass
      evidence.afterScrutinee sourceToken member
    omega
  · intro token member
    rw [tokenSchedule] at member
    obtain ⟨counter, lower, upper, tokenEq⟩ :=
      sources.tokenSchedule_within_interval evidence.afterScrutinee token member
    exact ⟨counter, lower, by rw [finalCounter]; omega, tokenEq⟩

noncomputable def CTypedMatchCasesCopyEvidence.binderTokenEvidence_ofDerivedProfileSources
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (classified : (deriveRecursiveMacroCopyProfileCaseSources macros evidence.holes
      caseRows).isSome = true) :
    CTypedMatchBinderTokenEvidence macros evidence.fresh evidence.afterScrutinee
      evidence.final evidence.copiedCases := by
  cases derived : deriveRecursiveMacroCopyProfileCaseSources macros evidence.holes caseRows with
  | none => simp [derived] at classified
  | some profile =>
      rcases profile with ⟨advance, sources⟩
      exact evidence.binderTokenEvidence_ofProfileSources advance sources

def deriveRecursiveMacroCopyProfileCaseCounterEvidence (macros : List String)
    (holes : Holes) (cases : List Tree) :
    Option (Σ' advance, CMacroCopy.CounterAdvancingCasesAt macros holes cases advance) :=
  match deriveRecursiveMacroCopyProfileCaseSources macros holes cases with
  | none => none
  | some ⟨advance, sources⟩ =>
      some ⟨advance, sources.counterAdvancingAt macros holes cases advance⟩

/-- Recursive certificates for every let initializer and the body generate the
complete let counter profile: initializer advances, allocated let binders, and
body advance are composed by the dedicated-copy theorem. -/
theorem copyWithMacros_let_counterAdvancingAt_ofRecursiveSources
    (macros : List String) (holes : Holes) (letHead : Atom)
    (bindings : List Tree) (body : Tree) (originalNames : List String)
    (letForm : letHead.name = "let")
    (letNotMacro : macros.contains letHead.name = false)
    (letNotHole : (lookup letHead.name holes).isNone = true)
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bindingSources : RecursiveMacroCopyBindingSources macros holes bindings)
    (bodySource : RecursiveMacroCopySource macros holes body) :
    CMacroCopy.CounterAdvancingInitializerAt macros holes
      (.list [.atom letHead, .list bindings, body]) bindings.length := by
  intro fuel origin renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ childFuel =>
      exact NLisp.MacroTermination.copyWithMacros_let_advancingAt_body_final_counter
        macros childFuel origin fresh final holes renames letHead bindings body copied originalNames
        bindings.length 0 letForm letNotMacro letNotHole bindingNamesMatch bindingsDistinct
        (bindingSources.advancingAt_count macros holes bindings)
        (RecursiveMacroCopySource.counterAdvancing_zero macros holes body bodySource)
        accepted

theorem CTypedLetBindingsCopyEvidence.middle_eq_fresh_add_bindings_length
    {macros : List String} {fuel origin : Nat} {holes : Holes}
    {fresh final : Nat} {letHead : Atom} {bindings : List Tree}
    {body output : Tree}
    (evidence : CTypedLetBindingsCopyEvidence macros fuel origin holes
      fresh final letHead bindings body output)
    (sources : RecursiveMacroCopyBindingSources macros holes bindings) :
    evidence.middle = fresh + bindings.length :=
  CMacroCopy.copyBindingsWithMacros_advancingAt_counter macros evidence.childFuel origin
    holes [] [] fresh bindings evidence.bindingCopies evidence.localNames evidence.middle
    bindings.length (sources.advancingAt_count macros holes bindings)
    evidence.bindingCopy

/-- Generate let binder-token facts from recursive copy certificates at the
binding copy's actual hole environment. -/
def CTypedLetBindingsCopyEvidence.binderTokenEvidence_ofRecursiveSources
    (evidence : CTypedLetBindingsCopyEvidence macros fuel origin holes
      fresh final letHead bindings body output)
    (sources : RecursiveMacroCopyBindingSources macros holes bindings) :
    CTypedLetBinderTokenEvidence macros fresh evidence.middle evidence.bindingCopies := by
  let safe := sources.preservesAt macros holes bindings
  obtain ⟨sequence, _oldCounterEquation⟩ :=
    CMacroCopy.copyBindingsWithMacros_preservingAt_token_sequence_and_counter
      macros evidence.childFuel origin holes [] [] fresh bindings evidence.bindingCopies
      evidence.localNames evidence.middle safe evidence.bindingCopy
  have finalCounter := evidence.middle_eq_fresh_add_bindings_length sources
  refine ⟨?_, ?_, ?_⟩
  · rw [sequence]
    exact CMacroCopy.counterTokens_distinct fresh bindings.length
  · intro sourceToken sourceClass
    rw [sequence]
    intro member
    have generatedClass := CMacroCopy.counterTokens_reserved_class
      fresh bindings.length sourceToken member
    omega
  · intro token member
    rw [sequence] at member
    obtain ⟨counter, lower, upper, tokenEq⟩ :=
      CMacroCopy.counterTokens_within_interval fresh bindings.length token member
    exact ⟨counter, lower, by rw [finalCounter]; omega, tokenEq⟩

/-- Binder token facts for initializers that may allocate fresh names. The
profile records each initializer's exact counter advance, so generated token
positions follow the same sequential schedule as the C copy. -/
noncomputable def CTypedLetBindingsCopyEvidence.binderTokenEvidence_ofProfileSources
    (evidence : CTypedLetBindingsCopyEvidence macros fuel origin holes
      fresh final letHead bindings body output)
    {advance : Nat}
    (sources : RecursiveMacroCopyProfileBindingSources macros holes bindings advance) :
    CTypedLetBinderTokenEvidence macros fresh evidence.middle evidence.bindingCopies := by
  let tokenFacts := CMacroCopy.copyBindingsWithMacros_advancingAt_token_sequence macros evidence.childFuel
      origin holes [] [] fresh bindings evidence.bindingCopies evidence.localNames
      evidence.middle advance (sources.counterAdvancingAt macros holes bindings advance)
      evidence.bindingCopy
  let schedule := Classical.choose tokenFacts
  have scheduleFacts := Classical.choose_spec tokenFacts
  rcases scheduleFacts with ⟨_scheduleProof, tokenSequence, total⟩
  have finalCounter : evidence.middle = fresh + advance :=
    CMacroCopy.copyBindingsWithMacros_advancingAt_counter macros evidence.childFuel origin
      holes [] [] fresh bindings evidence.bindingCopies evidence.localNames evidence.middle
      advance (sources.counterAdvancingAt macros holes bindings advance) evidence.bindingCopy
  refine ⟨?_, ?_, ?_⟩
  · rw [tokenSequence]
    exact CMacroCopy.advancingBindingTokens_unique fresh schedule
  · intro sourceToken sourceClass
    rw [tokenSequence]
    intro member
    obtain ⟨counter, _lower, _upper, tokenEq⟩ :=
      CMacroCopy.advancingBindingTokens_within fresh schedule sourceToken member
    omega
  · intro token member
    rw [tokenSequence] at member
    obtain ⟨counter, lower, upper, tokenEq⟩ :=
      CMacroCopy.advancingBindingTokens_within fresh schedule token member
    rw [total] at upper
    exact ⟨counter, lower, by rw [finalCounter]; omega, tokenEq⟩

/-- Exact let counter propagation from generated initializer profiles. The
    binding profile accounts for every initializer allocation and binder
    allocation before `middle`; the body profile then starts at that exact
    counter and determines the final counter. -/
theorem CTypedLetBindingsCopyEvidence.counterEquations_ofProfileSources
    {macros : List String} {fuel origin : Nat} {holes : Holes}
    {fresh final : Nat} {letHead : Atom} {bindings : List Tree}
    {body output : Tree}
    (evidence : CTypedLetBindingsCopyEvidence macros fuel origin holes
      fresh final letHead bindings body output)
    {bindingAdvance bodyAdvance : Nat}
    (bindingSources : RecursiveMacroCopyProfileBindingSources macros holes
      bindings bindingAdvance)
    (bodyProfile : CMacroCopy.CounterAdvancingInitializerAt macros holes body bodyAdvance) :
    evidence.middle = fresh + bindingAdvance ∧
      final = evidence.middle + bodyAdvance ∧
      final = fresh + (bindingAdvance + bodyAdvance) := by
  have bindingCounter := CMacroCopy.copyBindingsWithMacros_advancingAt_counter
    macros evidence.childFuel origin holes [] [] fresh bindings evidence.bindingCopies
    evidence.localNames evidence.middle bindingAdvance
    (bindingSources.counterAdvancingAt macros holes bindings bindingAdvance)
    evidence.bindingCopy
  have bodyCounter := bodyProfile evidence.childFuel origin evidence.localNames
    evidence.middle evidence.bodyCopy final evidence.bodyCopyAccepted
  exact ⟨bindingCounter, bodyCounter, by omega⟩

/-- Checker-driven form of the let counter equations. Successful binding and
    body profile classifiers generate both witnesses, so callers receive the
    exact initializer/binder/body schedule directly from root copy evidence. -/
theorem CTypedLetBindingsCopyEvidence.counterEquations_ofDerivedProfiles
    {macros : List String} {fuel origin : Nat} {holes : Holes}
    {fresh final : Nat} {letHead : Atom} {bindings : List Tree}
    {body output : Tree}
    (evidence : CTypedLetBindingsCopyEvidence macros fuel origin holes
      fresh final letHead bindings body output)
    (bindingsAccepted :
      (deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch macros holes
        bindings).isSome = true)
    (bodyAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch macros holes
        body).isSome = true) :
    ∃ bindingAdvance bodyAdvance,
      evidence.middle = fresh + bindingAdvance ∧
      final = evidence.middle + bodyAdvance ∧
      final = fresh + (bindingAdvance + bodyAdvance) := by
  obtain ⟨bindingAdvance, bindingSources⟩ :=
    deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch_correct
      macros holes bindings bindingsAccepted
  obtain ⟨bodyAdvance, bodyProfile⟩ :=
    deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch_correct
      macros holes body bodyAccepted
  obtain ⟨middleCounter, finalCounter, combinedCounter⟩ :=
    evidence.counterEquations_ofProfileSources bindingSources bodyProfile
  exact ⟨bindingAdvance, bodyAdvance, middleCounter, finalCounter, combinedCounter⟩

theorem deriveRecursiveMacroCopyProfileBindingSources_correct
    (macros : List String) (holes : Holes) (bindings : List Tree)
    (accepted : (deriveRecursiveMacroCopyProfileBindingSources macros holes bindings).isSome = true) :
    Nonempty (Σ advance, RecursiveMacroCopyProfileBindingSources macros holes bindings advance) := by
  cases derived : deriveRecursiveMacroCopyProfileBindingSources macros holes bindings with
  | none => simp [derived] at accepted
  | some evidence => exact ⟨evidence⟩

/-- Checker-facing let constructor: derive binding-token evidence from
recursive initializer certificates, then build the typed step from the same
root copy. -/
noncomputable def CTypedStep.withAutoLetTemplateOfRecursiveSources
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (letHead : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : root.template = .list [.atom letHead, .list bindings, body])
    (letForm : letHead.name = "let")
    (dedicatedDispatch : (macroNames ruleSet).contains letHead.name = false ∨
      (lookup letHead.name root.holes).isSome = true)
    (sources : RecursiveMacroCopyBindingSources (macroNames ruleSet) root.holes bindings)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedLet environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedLetCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    Σ copyEvidence : CTypedLetBindingsCopyEvidence (macroNames ruleSet) fuel root.origin
        root.holes fresh final letHead bindings body output,
      CTypedLetBinderTokenEvidence (macroNames ruleSet) fresh copyEvidence.middle
        copyEvidence.bindingCopies ×
      CTypedStep ruleSet (typedLetCorresponds environment) source target
        arguments result := by
  let copyEvidence := CTypedLetBindingsCopyEvidence.ofRoot ruleSet fuel fresh input
    output final root letHead bindings body templateShape letForm dedicatedDispatch
  let tokenEvidence := copyEvidence.binderTokenEvidence_ofRecursiveSources sources
  have typedStep := CTypedStep.ofRootWithLetReader ruleSet source target environment
    arguments result fuel fresh input output final root typed outputExpr outputRead
    typedOutput duplicatedHole scopeBoundary
  exact ⟨copyEvidence, tokenEvidence, typedStep⟩

/-- Checker-driven let composition for binding initializers that may themselves
    allocate fresh names. The extended profile classifier also admits nested
    let/match initializers and lambda profiles; it constructs the exact
    sequential counter advance from the source rows, and binder-token evidence
    is generated from the actual successful C copy. -/
structure CTypedLetProfileDispatchResult
    (ruleSet : List (Nat × Tree)) (fuel origin : Nat) (holes : Holes)
    (fresh final : Nat) (letHead : Atom) (bindings : List Tree)
    (body output : Tree) (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy) where
  copyEvidence : CTypedLetBindingsCopyEvidence (macroNames ruleSet) fuel origin holes
    fresh final letHead bindings body output
  bindingAdvance : Nat
  bodyAdvance : Nat
  binderTokens : CTypedLetBinderTokenEvidence (macroNames ruleSet) fresh
    copyEvidence.middle copyEvidence.bindingCopies
  middleCounter : copyEvidence.middle = fresh + bindingAdvance
  bodyCounter : final = copyEvidence.middle + bodyAdvance
  combinedCounter : final = fresh + (bindingAdvance + bodyAdvance)
  typedStep : CTypedStep ruleSet (typedLetCorresponds environment) source target
    arguments result

theorem CTypedLetProfileDispatchResult.binderTokens_withinFinalInterval
    {ruleSet : List (Nat × Tree)} {fuel origin : Nat} {holes : Holes}
    {fresh final : Nat} {letHead : Atom} {bindings : List Tree}
    {body output : Tree} {source target : NLisp.ScopedSyntax.Scope}
    {environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target)}
    {arguments : List MacroTy} {result : MacroTy}
    (dispatch : CTypedLetProfileDispatchResult ruleSet fuel origin holes fresh final
      letHead bindings body output source target environment arguments result)
    (token : Nat) (member : token ∈ bindingTokens dispatch.copyEvidence.bindingCopies) :
    ∃ counter, fresh < counter ∧ counter ≤ final ∧ token = 3 * counter + 2 := by
  obtain ⟨counter, lower, upper, tokenEq⟩ :=
    dispatch.binderTokens.withinFreshInterval token member
  have middleLEFinal : dispatch.copyEvidence.middle ≤ final := calc
    dispatch.copyEvidence.middle ≤ dispatch.copyEvidence.middle + dispatch.bodyAdvance :=
      Nat.le_add_right _ _
    _ = final := dispatch.bodyCounter.symm
  exact ⟨counter, lower, Nat.le_trans upper middleLEFinal, tokenEq⟩

/-- A checker-generated let binder token yields a fresh scope boundary when
    the target scope's identities are bounded by the initial C counter. Every
    generated token lies strictly above that counter; the embedding supplies
    the target-scope validity. -/
def CTypedLetProfileDispatchResult.freshBoundary_ofBoundScope
    {ruleSet : List (Nat × Tree)} {fuel origin : Nat} {holes : Holes}
    {fresh final : Nat} {letHead : Atom} {bindings : List Tree}
    {body output : Tree} {source target : NLisp.ScopedSyntax.Scope}
    {environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target)}
    {arguments : List MacroTy} {result : MacroTy}
    (dispatch : CTypedLetProfileDispatchResult ruleSet fuel origin holes fresh final
      letHead bindings body output source target environment arguments result)
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (token : Nat) (type : MacroTy)
    (member : token ∈ bindingTokens dispatch.copyEvidence.bindingCopies)
    (targetBelowFresh : ScopeIdentitiesBelowEncodedCounter target fresh) :
    FreshBinderBoundary source target := by
  have tokenAboveFresh : 3 * fresh + 2 < token := by
    obtain ⟨counter, _lower, _upper, tokenEq⟩ :=
      dispatch.binderTokens_withinFinalInterval token member
    omega
  apply FreshBinderBoundary.fromToken embedding token type
  intro binding inTarget same
  have identityBound := targetBelowFresh binding inTarget
  omega

/-- The scope produced by adding a checker-derived let binder remains below
    the encoded final C counter. The factor `3` matches the identity encoding
    used by `binder`; a raw `identity ≤ counter` bound would be too strong for
    generated identities. -/
theorem CTypedLetProfileDispatchResult.scopeBelowEncodedFinalCounter_ofBindingToken
    {ruleSet : List (Nat × Tree)} {fuel origin : Nat} {holes : Holes}
    {fresh final : Nat} {letHead : Atom} {bindings : List Tree}
    {body output : Tree} {source target : NLisp.ScopedSyntax.Scope}
    {environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target)}
    {arguments : List MacroTy} {result : MacroTy}
    (dispatch : CTypedLetProfileDispatchResult ruleSet fuel origin holes fresh final
      letHead bindings body output source target environment arguments result)
    (boundary : FreshBinderBoundary source target)
    (token : Nat)
    (member : token ∈ bindingTokens dispatch.copyEvidence.bindingCopies)
    (identityEq : boundary.fresh.identity = token)
    (targetBelowFresh : ScopeIdentitiesBelowEncodedCounter target fresh) :
    ScopeIdentitiesBelowEncodedCounter (boundary.fresh :: target) final := by
  intro binding bindingMember
  simp only [List.mem_cons] at bindingMember
  rcases bindingMember with bindingEq | bindingInTarget
  · subst binding
    obtain ⟨counter, _lower, upper, tokenEq⟩ :=
      dispatch.binderTokens_withinFinalInterval token member
    rw [identityEq, tokenEq]
    omega
  · have oldBound := targetBelowFresh binding bindingInTarget
    have freshLEFinal : fresh ≤ final := by
      rw [dispatch.combinedCounter]
      omega
    omega

noncomputable def CTypedStep.withAutoLetTemplateOfDerivedProfiles
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (letHead : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : root.template = .list [.atom letHead, .list bindings, body])
    (letForm : letHead.name = "let")
    (dedicatedDispatch : (macroNames ruleSet).contains letHead.name = false ∨
      (lookup letHead.name root.holes).isSome = true)
    (classified : (deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch
      (macroNames ruleSet) root.holes bindings).isSome = true)
    (bodyClassified : (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch
      (macroNames ruleSet) root.holes body).isSome = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedLet environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedLetCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedLetProfileDispatchResult ruleSet fuel root.origin root.holes fresh final
      letHead bindings body output source target environment arguments result := by
  let copyEvidence := CTypedLetBindingsCopyEvidence.ofRoot ruleSet fuel fresh input
    output final root letHead bindings body templateShape letForm dedicatedDispatch
  let profile := Classical.choice
    (deriveRecursiveMacroCopyProfileBindingCounterSourcesWithMatch_correct
    (macroNames ruleSet) root.holes bindings classified)
  rcases profile with ⟨advance, sources⟩
  let bodyProfile := Classical.choice
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceWithMatch_correct
      (macroNames ruleSet) root.holes body bodyClassified)
  rcases bodyProfile with ⟨bodyAdvance, bodySource⟩
  let tokenEvidence := copyEvidence.binderTokenEvidence_ofProfileSources sources
  obtain ⟨middleCounter, finalCounter, combinedCounter⟩ :=
    copyEvidence.counterEquations_ofProfileSources sources bodySource
  have typedStep := CTypedStep.ofRootWithLetReader ruleSet source target environment
    arguments result fuel fresh input output final root typed outputExpr outputRead
    typedOutput duplicatedHole scopeBoundary
  exact {
    copyEvidence := copyEvidence
    bindingAdvance := advance
    bodyAdvance := bodyAdvance
    binderTokens := tokenEvidence
    middleCounter := middleCounter
    bodyCounter := finalCounter
    combinedCounter := combinedCounter
    typedStep := typedStep
  }

/-- A match copy with a recursively certified scrutinee and counter-safe case
    rows cannot decrease the starting fresh counter. The scrutinee phase
    preserves it exactly; the existing case-copy equation accounts for binder
    increments. -/
theorem CTypedMatchCasesCopyEvidence.final_ge_fresh_ofRecursiveScrutinee
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (source : RecursiveMacroCopySource macros evidence.holes
      (.list evidence.scrutineeItems))
    (safeCases : MacroCounterSafeCases macros caseRows) :
    evidence.fresh ≤ evidence.final := by
  have scrutineePreserving := RecursiveMacroCopySource.counterPreserving
    macros evidence.holes (.list evidence.scrutineeItems) source
  have afterEq : evidence.afterScrutinee = evidence.fresh :=
    scrutineePreserving evidence.fuel evidence.origin [] evidence.fresh
      evidence.copiedScrutinee evidence.afterScrutinee (by
        change copyWithMacros macros evidence.fuel evidence.origin evidence.holes []
          evidence.fresh (.list evidence.scrutineeItems) =
          some (evidence.copiedScrutinee, evidence.afterScrutinee)
        exact evidence.scrutineeCopy)
  have casesBound := evidence.final_ge_afterScrutinee safeCases
  simpa [afterEq] using casesBound

mutual
  theorem RecursiveMacroCopySource.deriveSucceeds
      (macros : List String) (holes : Holes) (tree : Tree)
      (source : RecursiveMacroCopySource macros holes tree) :
      (deriveRecursiveMacroCopySource macros holes tree).isSome = true := by
    cases source with
    | atom atom => simp [deriveRecursiveMacroCopySource]
    | neutralList items headSafe children =>
        have childrenSucceeds := RecursiveMacroCopySources.deriveSucceeds
          macros holes items children
        cases derived : deriveRecursiveMacroCopySources macros holes items with
        | none => simp [derived] at childrenSucceeds
        | some evidence =>
            cases items with
            | nil => simp [deriveRecursiveMacroCopySource, headSafe, derived]
            | cons head tail =>
                cases head with
                | atom atom =>
                    have macroNot : macros.contains atom.name = false := by
                      cases h : macros.contains atom.name with
                      | false => rfl
                      | true => simp [CMacroCopy.counterNeutralListHead, h] at headSafe
                    have notSpecial :
                        ((atom.name != "match" && atom.name != "let") &&
                          atom.name != "lambda") = true := by
                      simpa [CMacroCopy.counterNeutralListHead, macroNot] using headSafe
                    simp [deriveRecursiveMacroCopySource,
                      CMacroCopy.counterNeutralListHead, macroNot, derived, notSpecial]
                | list nested =>
                    simp [deriveRecursiveMacroCopySource, headSafe, derived]
    | macroCall head arguments known headNotHole children =>
        have argumentsSucceeds := RecursiveMacroCopySources.deriveSucceeds
          macros holes arguments children
        cases derived : deriveRecursiveMacroCopySources macros holes arguments with
        | none => simp [derived] at argumentsSucceeds
        | some evidence =>
            simp [deriveRecursiveMacroCopySource, known, headNotHole, derived]

  theorem RecursiveMacroCopySources.deriveSucceeds
      (macros : List String) (holes : Holes) (trees : List Tree)
      (sources : RecursiveMacroCopySources macros holes trees) :
      (deriveRecursiveMacroCopySources macros holes trees).isSome = true := by
    cases sources with
    | nil => simp [deriveRecursiveMacroCopySources]
    | cons head tail headSource tailSources =>
        have headSucceeds := RecursiveMacroCopySource.deriveSucceeds
          macros holes head headSource
        have tailSucceeds := RecursiveMacroCopySources.deriveSucceeds
          macros holes tail tailSources
        cases headDerived : deriveRecursiveMacroCopySource macros holes head with
        | none => simp [headDerived] at headSucceeds
        | some headEvidence =>
            cases tailDerived : deriveRecursiveMacroCopySources macros holes tail with
            | none => simp [tailDerived] at tailSucceeds
            | some tailEvidence =>
                simp [deriveRecursiveMacroCopySources, headDerived, tailDerived]
end

theorem RecursiveMacroCopyBindingSources.deriveSucceeds
    (macros : List String) (holes : Holes) (bindings : List Tree)
    (sources : RecursiveMacroCopyBindingSources macros holes bindings) :
    (deriveRecursiveMacroCopyBindingSources macros holes bindings).isSome = true := by
  induction sources with
  | nil => simp [deriveRecursiveMacroCopyBindingSources]
  | @cons name type value tail valueSource tailSources ih =>
      cases valueDerived : deriveRecursiveMacroCopySource macros holes value with
      | none =>
          have valueSucceeds := RecursiveMacroCopySource.deriveSucceeds
            macros holes value valueSource
          simp [valueDerived] at valueSucceeds
      | some valueEvidence =>
          cases tailDerived : deriveRecursiveMacroCopyBindingSources macros holes tail with
          | none => simp [tailDerived] at ih
          | some tailEvidence =>
              simp [deriveRecursiveMacroCopyBindingSources, valueDerived, tailDerived]

theorem deriveRecursiveMacroCopyBindingSources_correct
    (macros : List String) (holes : Holes) (bindings : List Tree)
    (accepted : (deriveRecursiveMacroCopyBindingSources macros holes bindings).isSome = true) :
    Nonempty (RecursiveMacroCopyBindingSources macros holes bindings) := by
  cases derived : deriveRecursiveMacroCopyBindingSources macros holes bindings with
  | none => simp [derived] at accepted
  | some sources => exact ⟨sources⟩

inductive RecursiveMacroCopyCaseSources (macros : List String) (holes : Holes) :
    List Tree → Type where
  | nil : RecursiveMacroCopyCaseSources macros holes []
  | emptyPattern (body : Tree) (tail : List Tree)
      (bodySource : RecursiveMacroCopySource macros holes body)
      (tailSources : RecursiveMacroCopyCaseSources macros holes tail) :
      RecursiveMacroCopyCaseSources macros holes (.list [.list [], body] :: tail)
  | boundPattern (constructor : Tree) (parameters : List Tree) (body : Tree)
      (tail : List Tree) (bodySource : RecursiveMacroCopySource macros holes body)
      (tailSources : RecursiveMacroCopyCaseSources macros holes tail) :
      RecursiveMacroCopyCaseSources macros holes
        (.list [.list (constructor :: parameters), body] :: tail)

def deriveRecursiveMacroCopyCaseSources (macros : List String) (holes : Holes)
    (cases : List Tree) : Option (RecursiveMacroCopyCaseSources macros holes cases) :=
  match cases with
  | [] => some .nil
  | .list [.list [], body] :: tail =>
      match deriveRecursiveMacroCopySource macros holes body,
          deriveRecursiveMacroCopyCaseSources macros holes tail with
      | some bodySource, some tailSources =>
          some (.emptyPattern body tail bodySource tailSources)
      | _, _ => none
  | .list [.list (constructor :: parameters), body] :: tail =>
      match deriveRecursiveMacroCopySource macros holes body,
          deriveRecursiveMacroCopyCaseSources macros holes tail with
      | some bodySource, some tailSources =>
          some (.boundPattern constructor parameters body tail bodySource tailSources)
      | _, _ => none
  | _ => none

theorem RecursiveMacroCopyCaseSources.preservesAt
    (macros : List String) (holes : Holes) (cases : List Tree)
    (sources : RecursiveMacroCopyCaseSources macros holes cases) :
    CMacroCopy.CounterPreservingCasesAt macros holes cases := by
  induction sources with
  | nil => exact .nil
  | @emptyPattern body tail bodySource tailSources ih =>
      exact .emptyPattern body (RecursiveMacroCopySource.counterPreserving
        macros holes body bodySource) tail ih
  | @boundPattern constructor parameters body tail bodySource tailSources ih =>
      exact .boundPattern constructor parameters body
        (RecursiveMacroCopySource.counterPreserving macros holes body bodySource) tail ih

theorem RecursiveMacroCopyCaseSources.advancingAt_count
    (macros : List String) (holes : Holes) (cases : List Tree)
    (sources : RecursiveMacroCopyCaseSources macros holes cases) :
    CMacroCopy.CounterAdvancingCasesAt macros holes cases
      (CMacroCopy.counterPreservingCaseCount cases) := by
  induction sources with
  | nil => exact .nil
  | @emptyPattern body tail bodySource tailSources ih =>
      have profile := CMacroCopy.CounterAdvancingCasesAt.emptyPattern body tail 0
        (CMacroCopy.counterPreservingCaseCount tail)
        (RecursiveMacroCopySource.counterAdvancing_zero macros holes body bodySource) ih
      simpa [CMacroCopy.counterPreservingCaseCount] using profile
  | @boundPattern constructor parameters body tail bodySource tailSources ih =>
      have profile := CMacroCopy.CounterAdvancingCasesAt.boundPattern constructor parameters body
        tail 0 (CMacroCopy.counterPreservingCaseCount tail)
        (RecursiveMacroCopySource.counterAdvancing_zero macros holes body bodySource) ih
      simpa [CMacroCopy.counterPreservingCaseCount, Nat.add_assoc] using profile

/-- Exact match fresh-counter accounting from recursive source certificates.
The scrutinee preserves its starting counter, and each successfully checked
case body preserves the counter between pattern binder allocations. -/
theorem CTypedMatchCasesCopyEvidence.final_eq_fresh_add_caseCount_ofRecursiveSources
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (scrutineeSource : RecursiveMacroCopySource macros evidence.holes
      (.list evidence.scrutineeItems))
    (caseSources : RecursiveMacroCopyCaseSources macros evidence.holes caseRows) :
    evidence.final = evidence.fresh + CMacroCopy.counterPreservingCaseCount caseRows := by
  have scrutineePreserving := RecursiveMacroCopySource.counterPreserving
    macros evidence.holes (.list evidence.scrutineeItems) scrutineeSource
  have afterEq : evidence.afterScrutinee = evidence.fresh :=
    scrutineePreserving evidence.fuel evidence.origin [] evidence.fresh
      evidence.copiedScrutinee evidence.afterScrutinee (by
        change copyWithMacros macros evidence.fuel evidence.origin evidence.holes []
          evidence.fresh (.list evidence.scrutineeItems) =
          some (evidence.copiedScrutinee, evidence.afterScrutinee)
        exact evidence.scrutineeCopy)
  have caseFacts := CMacroCopy.copyCasesWithMacros_preservingAt_token_sequence_and_counter
    macros evidence.fuel evidence.origin evidence.holes [] evidence.afterScrutinee
    caseRows evidence.copiedCases evidence.final
    (caseSources.preservesAt macros evidence.holes caseRows) (by
      change copyCasesWithMacros macros evidence.fuel evidence.origin evidence.holes []
        evidence.afterScrutinee caseRows = some (evidence.copiedCases, evidence.final)
      exact evidence.casesCopy)
  rw [caseFacts.2, afterEq]

theorem RecursiveMacroCopyCaseSources.deriveSucceeds
    (macros : List String) (holes : Holes) (cases : List Tree)
    (sources : RecursiveMacroCopyCaseSources macros holes cases) :
    (deriveRecursiveMacroCopyCaseSources macros holes cases).isSome = true := by
  induction sources with
  | nil => simp [deriveRecursiveMacroCopyCaseSources]
  | @emptyPattern body tail bodySource tailSources ih =>
      cases bodyDerived : deriveRecursiveMacroCopySource macros holes body with
      | none =>
          have h := RecursiveMacroCopySource.deriveSucceeds macros holes body bodySource
          simp [bodyDerived] at h
      | some bodyEvidence =>
          cases tailDerived : deriveRecursiveMacroCopyCaseSources macros holes tail with
          | none => simp [tailDerived] at ih
          | some tailEvidence =>
              simp [deriveRecursiveMacroCopyCaseSources, bodyDerived, tailDerived]
  | @boundPattern constructor parameters body tail bodySource tailSources ih =>
      cases bodyDerived : deriveRecursiveMacroCopySource macros holes body with
      | none =>
          have h := RecursiveMacroCopySource.deriveSucceeds macros holes body bodySource
          simp [bodyDerived] at h
      | some bodyEvidence =>
          cases tailDerived : deriveRecursiveMacroCopyCaseSources macros holes tail with
          | none => simp [tailDerived] at ih
          | some tailEvidence =>
              simp [deriveRecursiveMacroCopyCaseSources, bodyDerived, tailDerived]

mutual
  def RecursiveMacroCopySource.toProfileSource
      (macros : List String) (holes : Holes) (tree : Tree)
      (source : RecursiveMacroCopySource macros holes tree) :
      RecursiveMacroCopyProfileSource macros holes tree 0 := by
    cases source with
    | atom value => exact .atom value
    | neutralList items headSafe children =>
        exact .neutralList items 0 headSafe
          (RecursiveMacroCopySources.toProfileSources macros holes items children)
    | macroCall head arguments known headNotHole children =>
        exact .macroCall head arguments 0 known headNotHole
          (RecursiveMacroCopySources.toProfileSources macros holes arguments children)

  def RecursiveMacroCopySources.toProfileSources
      (macros : List String) (holes : Holes) (trees : List Tree)
      (sources : RecursiveMacroCopySources macros holes trees) :
      RecursiveMacroCopyProfileSources macros holes trees 0 := by
    cases sources with
    | nil => exact .nil
    | cons head tail headEvidence tailEvidence =>
        exact .cons head tail 0 0
          (RecursiveMacroCopySource.toProfileSource macros holes head headEvidence)
          (RecursiveMacroCopySources.toProfileSources macros holes tail tailEvidence)
end

/-- Existing counter-neutral recursive-copy sources are zero-advance
    structural profile sources, and the deepest initializer classifier accepts
    them without an additional profile argument. -/
theorem deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofRecursiveSource
    (macros : List String) (holes : Holes) (tree : Tree)
    (source : RecursiveMacroCopySource macros holes tree) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      macros holes tree).isSome = true :=
  deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_accepts_ofSource
    macros holes tree 0
      (RecursiveMacroCopySource.toProfileSource macros holes tree source)

theorem RecursiveMacroCopyCaseSources.profileClassifierAccepts
    (macros : List String) (holes : Holes) (cases : List Tree)
    (sources : RecursiveMacroCopyCaseSources macros holes cases) :
    (deriveRecursiveMacroCopyProfileCaseSources macros holes cases).isSome = true := by
  induction sources with
  | nil => simp [deriveRecursiveMacroCopyProfileCaseSources]
  | @emptyPattern body tail bodySource tailSources ih =>
      have bodyAccepted := deriveRecursiveMacroCopyProfileInitializerCounterEvidence_accepts_ofSource
        macros holes body 0
        (RecursiveMacroCopySource.toProfileSource macros holes body bodySource)
      cases bodyResult : deriveRecursiveMacroCopyProfileInitializerCounterEvidence
          macros holes body with
      | none => simp [bodyResult] at bodyAccepted
      | some bodyProfile =>
          cases tailResult : deriveRecursiveMacroCopyProfileCaseSources macros holes tail with
          | none => simp [tailResult] at ih
          | some tailProfile =>
              simp [deriveRecursiveMacroCopyProfileCaseSources, bodyResult, tailResult]
  | @boundPattern constructor parameters body tail bodySource tailSources ih =>
      have bodyAccepted := deriveRecursiveMacroCopyProfileInitializerCounterEvidence_accepts_ofSource
        macros holes body 0
        (RecursiveMacroCopySource.toProfileSource macros holes body bodySource)
      cases bodyResult : deriveRecursiveMacroCopyProfileInitializerCounterEvidence
          macros holes body with
      | none => simp [bodyResult] at bodyAccepted
      | some bodyProfile =>
          cases tailResult : deriveRecursiveMacroCopyProfileCaseSources macros holes tail with
          | none => simp [tailResult] at ih
          | some tailProfile =>
              simp [deriveRecursiveMacroCopyProfileCaseSources, bodyResult, tailResult]

theorem deriveRecursiveMacroCopyCaseSources_correct
    (macros : List String) (holes : Holes) (cases : List Tree)
    (accepted : (deriveRecursiveMacroCopyCaseSources macros holes cases).isSome = true) :
    Nonempty (RecursiveMacroCopyCaseSources macros holes cases) := by
  cases derived : deriveRecursiveMacroCopyCaseSources macros holes cases with
  | none => simp [derived] at accepted
  | some sources => exact ⟨sources⟩

/-- Executable checker results for the scrutinee and case rows fully determine
the exact fresh-counter endpoint of this successful match copy. -/
theorem CTypedMatchCasesCopyEvidence.final_eq_fresh_add_caseCount_ofDerivedSources
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (scrutineeAccepted : (deriveRecursiveMacroCopySource macros evidence.holes
      (.list evidence.scrutineeItems)).isSome = true)
    (casesAccepted : (deriveRecursiveMacroCopyCaseSources macros evidence.holes
      caseRows).isSome = true) :
    evidence.final = evidence.fresh + CMacroCopy.counterPreservingCaseCount caseRows := by
  have scrutineeSource : RecursiveMacroCopySource macros evidence.holes
      (.list evidence.scrutineeItems) := by
    cases derived : deriveRecursiveMacroCopySource macros evidence.holes
        (.list evidence.scrutineeItems) with
    | none => simp [derived] at scrutineeAccepted
    | some source => exact source
  have caseSources := Classical.choice (deriveRecursiveMacroCopyCaseSources_correct
    macros evidence.holes caseRows casesAccepted)
  exact evidence.final_eq_fresh_add_caseCount_ofRecursiveSources scrutineeSource caseSources

/-- Root-indexed match certificates consume checker results at the root hole
environment directly and expose the complete match counter equation. -/
theorem CTypedMatchCasesCopyEvidenceAt.final_eq_fresh_add_caseCount_ofDerivedSources
    {macros : List String} {rootHoles : Holes} {scrutineeItems caseRows : List Tree}
    {initialFresh : Nat}
    (indexed : CTypedMatchCasesCopyEvidenceAt macros rootHoles scrutineeItems caseRows
      initialFresh)
    (scrutineeAccepted : (deriveRecursiveMacroCopySource macros rootHoles
      (.list scrutineeItems)).isSome = true)
    (casesAccepted : (deriveRecursiveMacroCopyCaseSources macros rootHoles
      caseRows).isSome = true) :
    indexed.evidence.final = indexed.evidence.fresh +
      CMacroCopy.counterPreservingCaseCount caseRows := by
  have scrutineeCopy : (deriveRecursiveMacroCopySource macros indexed.evidence.holes
      (.list indexed.evidence.scrutineeItems)).isSome = true := by
    rw [indexed.holesEq]
    rw [indexed.scrutineeItemsEq]
    exact scrutineeAccepted
  have casesCopy : (deriveRecursiveMacroCopyCaseSources macros indexed.evidence.holes
      caseRows).isSome = true := by
    rw [indexed.holesEq]
    exact casesAccepted
  exact indexed.evidence.final_eq_fresh_add_caseCount_ofDerivedSources
    scrutineeCopy casesCopy

/-- General match counter equation for scrutinees and case bodies that may
allocate. The root evidence's actual phase equations compose the scrutinee
advance with the sequential pattern/body/tail advances of all case rows. -/
theorem CTypedMatchCasesCopyEvidence.final_eq_fresh_add_advances
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (scrutineeAdvance casesAdvance : Nat)
    (scrutineeProfile : CMacroCopy.CounterAdvancingInitializerAt macros evidence.holes
      (.list evidence.scrutineeItems) scrutineeAdvance)
    (casesProfile : CMacroCopy.CounterAdvancingCasesAt macros evidence.holes
      caseRows casesAdvance) :
    evidence.final = evidence.fresh + (scrutineeAdvance + casesAdvance) := by
  have scrutineeCounter := scrutineeProfile evidence.fuel evidence.origin [] evidence.fresh
    evidence.copiedScrutinee evidence.afterScrutinee (by
      change copyWithMacros macros evidence.fuel evidence.origin evidence.holes []
        evidence.fresh (.list evidence.scrutineeItems) =
        some (evidence.copiedScrutinee, evidence.afterScrutinee)
      exact evidence.scrutineeCopy)
  have casesCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter
    macros evidence.fuel evidence.origin evidence.holes [] evidence.afterScrutinee caseRows
    evidence.copiedCases evidence.final casesAdvance casesProfile (by
      change copyCasesWithMacros macros evidence.fuel evidence.origin evidence.holes []
        evidence.afterScrutinee caseRows = some (evidence.copiedCases, evidence.final)
      exact evidence.casesCopy)
  omega

/-- The executable profile classifiers provide the full fresh-counter
accounting for accepted match copies, including allocating scrutinees and
allocating case bodies. -/
theorem CTypedMatchCasesCopyEvidence.final_eq_fresh_add_advances_ofProfileClassifiers
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (scrutineeAdvance casesAdvance : Nat)
    (scrutineeProfileSource : RecursiveMacroCopyProfileSource macros evidence.holes
      (.list evidence.scrutineeItems) scrutineeAdvance)
    (scrutineeSource : deriveRecursiveMacroCopyProfileSource macros evidence.holes
      (.list evidence.scrutineeItems) = some ⟨scrutineeAdvance,
        scrutineeProfileSource⟩)
    (casesProfileSource : RecursiveMacroCopyProfileCaseSources macros evidence.holes
      caseRows casesAdvance)
    (casesSource : deriveRecursiveMacroCopyProfileCaseSources macros evidence.holes
      caseRows = some ⟨casesAdvance, casesProfileSource⟩) :
    evidence.final = evidence.fresh + (scrutineeAdvance + casesAdvance) := by
  have scrutineeProfile := scrutineeProfileSource.counterAdvancingAt
    macros evidence.holes (.list evidence.scrutineeItems) scrutineeAdvance
  have casesProfile := RecursiveMacroCopyProfileCaseSources.counterAdvancingAt
    macros evidence.holes caseRows casesAdvance casesProfileSource
  exact evidence.final_eq_fresh_add_advances scrutineeAdvance casesAdvance
    scrutineeProfile casesProfile

/-- Direct checker-style interface for the generated profile classifiers: a
successful scrutinee and case profile classification suffices to determine
the final counter of the accepted match copy. -/
theorem CTypedMatchCasesCopyEvidence.final_eq_fresh_add_advances_ofDerivedProfiles
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (scrutineeAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros evidence.holes
        (.list evidence.scrutineeItems)).isSome = true)
    (casesAccepted :
      (deriveRecursiveMacroCopyProfileCaseCounterEvidence macros evidence.holes
        caseRows).isSome = true) :
    ∃ scrutineeAdvance casesAdvance,
      evidence.final = evidence.fresh + (scrutineeAdvance + casesAdvance) := by
  cases scrutineeProfile : deriveRecursiveMacroCopyProfileInitializerCounterEvidence
      macros evidence.holes (.list evidence.scrutineeItems) with
  | none => simp [scrutineeProfile] at scrutineeAccepted
  | some scrutineeEvidence =>
      cases caseProfile : deriveRecursiveMacroCopyProfileCaseCounterEvidence
          macros evidence.holes caseRows with
      | none => simp [caseProfile] at casesAccepted
      | some caseEvidence =>
          rcases scrutineeEvidence with ⟨scrutineeAdvance, scrutineeProof⟩
          rcases caseEvidence with ⟨casesAdvance, casesProof⟩
          exact ⟨scrutineeAdvance, casesAdvance,
            evidence.final_eq_fresh_add_advances scrutineeAdvance casesAdvance
              scrutineeProof casesProof⟩

noncomputable def CTypedMatchCasesCopyEvidence.finalCounterAndBinderTokens_ofDerivedProfiles
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (scrutineeAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidence macros evidence.holes
        (.list evidence.scrutineeItems)).isSome = true)
    (casesAccepted : (deriveRecursiveMacroCopyProfileCaseSources macros evidence.holes
      caseRows).isSome = true) :
    Σ scrutineeAdvance, Σ casesAdvance,
      Σ' _endpoint : evidence.final = evidence.fresh + (scrutineeAdvance + casesAdvance),
        CTypedMatchBinderTokenEvidence macros evidence.fresh evidence.afterScrutinee
          evidence.final evidence.copiedCases := by
  have casesCounterAccepted :
      (deriveRecursiveMacroCopyProfileCaseCounterEvidence macros evidence.holes caseRows).isSome =
        true := by
    cases derived : deriveRecursiveMacroCopyProfileCaseSources macros evidence.holes caseRows with
    | none => simp [derived] at casesAccepted
    | some profile => simp [deriveRecursiveMacroCopyProfileCaseCounterEvidence, derived]
  cases scrutineeProfile : deriveRecursiveMacroCopyProfileInitializerCounterEvidence
      macros evidence.holes (.list evidence.scrutineeItems) with
  | none => simp [scrutineeProfile] at scrutineeAccepted
  | some scrutineeEvidence =>
      cases caseProfile : deriveRecursiveMacroCopyProfileCaseCounterEvidence
          macros evidence.holes caseRows with
      | none => simp [caseProfile] at casesCounterAccepted
      | some caseEvidence =>
          rcases scrutineeEvidence with ⟨scrutineeAdvance, scrutineeProof⟩
          rcases caseEvidence with ⟨casesAdvance, casesProof⟩
          exact ⟨scrutineeAdvance, casesAdvance,
            ⟨evidence.final_eq_fresh_add_advances scrutineeAdvance casesAdvance
                scrutineeProof casesProof,
              evidence.binderTokenEvidence_ofDerivedProfileSources casesAccepted⟩⟩

/-- Existing recursive copier sources now feed the profile-based match
counter path directly. A scrutinee source supplies its zero-advance profile;
case sources establish profile-case classifier acceptance, after which the
classifier constructs allocating case advances and binder-token evidence. -/
noncomputable def CTypedMatchCasesCopyEvidence.finalCounterAndBinderTokens_ofRecursiveSources
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (scrutineeSource : RecursiveMacroCopySource macros evidence.holes
      (.list evidence.scrutineeItems))
    (caseSources : RecursiveMacroCopyCaseSources macros evidence.holes caseRows) :
    Σ scrutineeAdvance, Σ casesAdvance,
      Σ' _endpoint : evidence.final = evidence.fresh +
        (scrutineeAdvance + casesAdvance),
        CTypedMatchBinderTokenEvidence macros evidence.fresh evidence.afterScrutinee
          evidence.final evidence.copiedCases := by
  have scrutineeProfile := RecursiveMacroCopySource.toProfileSource
    macros evidence.holes (.list evidence.scrutineeItems) scrutineeSource
  have scrutineeAccepted := deriveRecursiveMacroCopyProfileInitializerCounterEvidence_accepts_ofSource
    macros evidence.holes (.list evidence.scrutineeItems) 0 scrutineeProfile
  have casesAccepted := caseSources.profileClassifierAccepts macros evidence.holes caseRows
  exact evidence.finalCounterAndBinderTokens_ofDerivedProfiles
    scrutineeAccepted casesAccepted

/-- Root-indexed form of the source-to-profile bridge. Once the successful root
match copy has been decomposed into `CTypedMatchCasesCopyEvidenceAt`, callers
provide the legacy structural sources and receive both exact counter advances
and binder-token evidence for that root copy. -/
noncomputable def CTypedMatchCasesCopyEvidenceAt.finalCounterAndBinderTokens_ofRecursiveSources
    {macros : List String} {holes : Holes} {scrutineeItems caseRows : List Tree}
    {initialFresh : Nat}
    (indexed : CTypedMatchCasesCopyEvidenceAt macros holes scrutineeItems caseRows initialFresh)
    (scrutineeSource : RecursiveMacroCopySource macros holes (.list scrutineeItems))
    (caseSources : RecursiveMacroCopyCaseSources macros holes caseRows) :
    Σ scrutineeAdvance, Σ casesAdvance,
      Σ' _endpoint : indexed.evidence.final = initialFresh +
        (scrutineeAdvance + casesAdvance),
        CTypedMatchBinderTokenEvidence macros initialFresh
          indexed.evidence.afterScrutinee indexed.evidence.final
          indexed.evidence.copiedCases := by
  have scrutineeSource' : RecursiveMacroCopySource macros indexed.evidence.holes
      (.list indexed.evidence.scrutineeItems) := by
    rw [indexed.holesEq, indexed.scrutineeItemsEq]
    exact scrutineeSource
  have caseSources' : RecursiveMacroCopyCaseSources macros indexed.evidence.holes caseRows := by
    rw [indexed.holesEq]
    exact caseSources
  have generated := indexed.evidence.finalCounterAndBinderTokens_ofRecursiveSources
    scrutineeSource' caseSources'
  rcases generated with ⟨scrutineeAdvance, casesAdvance, endpoint, tokens⟩
  have freshEq : initialFresh = indexed.evidence.fresh := indexed.freshEq.symm
  exact ⟨scrutineeAdvance, casesAdvance, by simpa [freshEq] using endpoint,
    by simpa [freshEq] using tokens⟩

def CTypedMatchCasesCopyEvidence.binderTokenEvidence_ofRecursiveSources
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (sources : RecursiveMacroCopyCaseSources macros evidence.holes caseRows) :
    CTypedMatchBinderTokenEvidence macros evidence.fresh evidence.afterScrutinee
      evidence.final evidence.copiedCases := by
  let safe := sources.preservesAt macros evidence.holes caseRows
  obtain ⟨sequence, finalCounter⟩ :=
    CMacroCopy.copyCasesWithMacros_preservingAt_token_sequence_and_counter
      macros evidence.fuel evidence.origin evidence.holes [] evidence.afterScrutinee
      caseRows evidence.copiedCases evidence.final safe evidence.casesCopy
  refine ⟨?_, ?_, ?_⟩
  · rw [sequence]
    exact CMacroCopy.counterTokens_distinct evidence.afterScrutinee
      (CMacroCopy.counterPreservingCaseCount caseRows)
  · intro sourceToken sourceClass
    rw [sequence]
    intro member
    have generatedClass := CMacroCopy.counterTokens_reserved_class
      evidence.afterScrutinee (CMacroCopy.counterPreservingCaseCount caseRows)
      sourceToken member
    omega
  · intro token member
    rw [sequence] at member
    obtain ⟨counter, lower, upper, tokenEq⟩ := CMacroCopy.counterTokens_within_interval
      evidence.afterScrutinee (CMacroCopy.counterPreservingCaseCount caseRows) token member
    exact ⟨counter, lower, by rw [finalCounter]; exact upper, tokenEq⟩

/-- Fully checker-derived binder-token evidence for a root-derived match-copy
certificate. The checker runs against the exact hole environment stored in the
copy evidence, avoiding a caller-built recursive source tree. -/
noncomputable def CTypedMatchCasesCopyEvidence.binderTokenEvidence_ofDerivedSources
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedMatchCasesCopyEvidence macros caseRows)
    (classified : (deriveRecursiveMacroCopyCaseSources macros evidence.holes caseRows).isSome =
      true) :
    CTypedMatchBinderTokenEvidence macros evidence.fresh evidence.afterScrutinee
      evidence.final evidence.copiedCases := by
  let sources := Classical.choice (deriveRecursiveMacroCopyCaseSources_correct
    macros evidence.holes caseRows classified)
  exact evidence.binderTokenEvidence_ofRecursiveSources sources

/-- Checker-driven root-to-typed-step match composition for the ordinary
multi-case dispatch. The root-indexed package transports the case checker
certificate to the copy evidence's exact hole environment. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedCaseSources
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames ruleSet).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name root.holes).isNone = true)
    (classified : (deriveRecursiveMacroCopyCaseSources (macroNames ruleSet) root.holes
      (firstCase :: secondCase :: remainingCases)).isSome = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    Σ copyEvidence : CTypedMatchCasesCopyEvidence (macroNames ruleSet)
        (firstCase :: secondCase :: remainingCases),
      CTypedMatchBinderTokenEvidence (macroNames ruleSet) copyEvidence.fresh
        copyEvidence.afterScrutinee copyEvidence.final copyEvidence.copiedCases ×
      CTypedStep ruleSet (typedOutputCorresponds environment) source target
        arguments result := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ childFuel =>
      let indexed := CTypedMatchCasesCopyEvidenceAt.ofRoot ruleSet childFuel fresh input
        output final root matchHead scrutineeItems firstCase secondCase remainingCases
        templateShape matchForm matchNotMacro matchNotHole
      let copyEvidence := indexed.evidence
      have sourcesRoot : RecursiveMacroCopyCaseSources (macroNames ruleSet) root.holes
          (firstCase :: secondCase :: remainingCases) :=
        Classical.choice (deriveRecursiveMacroCopyCaseSources_correct (macroNames ruleSet)
          root.holes (firstCase :: secondCase :: remainingCases) classified)
      have sourcesCopy : RecursiveMacroCopyCaseSources (macroNames ruleSet)
          copyEvidence.holes (firstCase :: secondCase :: remainingCases) := by
        rw [indexed.holesEq]
        exact sourcesRoot
      let tokenEvidence := copyEvidence.binderTokenEvidence_ofRecursiveSources sourcesCopy
      let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
        arguments result (childFuel + 1) fresh input output final root typed outputExpr
        outputRead typedOutput duplicatedHole scopeBoundary
      exact ⟨copyEvidence, tokenEvidence, typedStep⟩

structure CTypedMatchDispatchResult
    (ruleSet : List (Nat × Tree)) (scrutineeItems caseRows : List Tree)
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy) where
  copyEvidence : CTypedMatchCasesCopyEvidence (macroNames ruleSet) caseRows
  tokenEvidence : CTypedMatchBinderTokenEvidence (macroNames ruleSet)
    copyEvidence.fresh copyEvidence.afterScrutinee copyEvidence.final
    copyEvidence.copiedCases
  counterEquation : copyEvidence.final = copyEvidence.fresh +
    CMacroCopy.counterPreservingCaseCount caseRows
  typedStep : CTypedStep ruleSet (typedOutputCorresponds environment) source target
    arguments result

/-- Checker-driven match composition for both one-case and multi-case rows,
including the C dispatch where the match head is a captured macro hole. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedCaseSources_dispatch
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (scrutineeClassified : (deriveRecursiveMacroCopySource (macroNames ruleSet)
      root.holes (.list scrutineeItems)).isSome = true)
    (classified : (deriveRecursiveMacroCopyCaseSources (macroNames ruleSet) root.holes
      (firstCase :: remainingCases)).isSome = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedMatchDispatchResult ruleSet scrutineeItems (firstCase :: remainingCases)
      source target environment arguments result := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ childFuel =>
      have generated : ∃ indexed : CTypedMatchCasesCopyEvidenceAt
          (macroNames ruleSet) root.holes scrutineeItems (firstCase :: remainingCases) fresh,
          True := by
        cases lookupMatch : lookup matchHead.name root.holes with
        | none =>
            rcases dedicatedDispatch with matchNotMacro | matchIsHole
            · cases remainingCases with
              | nil =>
                  exact ⟨CTypedMatchCasesCopyEvidenceAt.ofRoot_singleCase ruleSet childFuel
                    fresh input output final root matchHead scrutineeItems firstCase
                    templateShape matchForm matchNotMacro (by simp [lookupMatch]), trivial⟩
              | cons secondCase tail =>
                  exact ⟨CTypedMatchCasesCopyEvidenceAt.ofRoot ruleSet childFuel fresh input
                    output final root matchHead scrutineeItems firstCase secondCase tail
                    templateShape matchForm matchNotMacro (by simp [lookupMatch]), trivial⟩
            · simp [lookupMatch] at matchIsHole
        | some _captured =>
            cases remainingCases with
            | nil =>
                exact ⟨CTypedMatchCasesCopyEvidenceAt.ofRoot_singleCaseHeadHole ruleSet
                  childFuel fresh input output final root matchHead scrutineeItems firstCase
                  templateShape matchForm (by simp [lookupMatch]), trivial⟩
            | cons secondCase tail =>
                exact ⟨CTypedMatchCasesCopyEvidenceAt.ofRoot_headHole ruleSet childFuel fresh
                  input output final root matchHead scrutineeItems firstCase secondCase tail
                  templateShape matchForm (by simp [lookupMatch]), trivial⟩
      let indexed := Classical.choose generated
      let copyEvidence := indexed.evidence
      have sourcesRoot : RecursiveMacroCopyCaseSources (macroNames ruleSet) root.holes
          (firstCase :: remainingCases) :=
        Classical.choice (deriveRecursiveMacroCopyCaseSources_correct (macroNames ruleSet)
          root.holes (firstCase :: remainingCases) classified)
      have sourcesCopy : RecursiveMacroCopyCaseSources (macroNames ruleSet)
          copyEvidence.holes (firstCase :: remainingCases) := by
        rw [indexed.holesEq]
        exact sourcesRoot
      have scrutineeSourceRoot : RecursiveMacroCopySource (macroNames ruleSet) root.holes
          (.list scrutineeItems) := by
        cases derived : deriveRecursiveMacroCopySource (macroNames ruleSet) root.holes
            (.list scrutineeItems) with
        | none => simp [derived] at scrutineeClassified
        | some source => exact source
      have scrutineeSource : RecursiveMacroCopySource (macroNames ruleSet)
          copyEvidence.holes (.list copyEvidence.scrutineeItems) := by
        rw [indexed.holesEq, indexed.scrutineeItemsEq]
        exact scrutineeSourceRoot
      have scrutineeProfile := RecursiveMacroCopySource.counterAdvancing_zero
        (macroNames ruleSet) copyEvidence.holes (.list copyEvidence.scrutineeItems)
        scrutineeSource
      have caseProfile := RecursiveMacroCopyCaseSources.advancingAt_count
        (macroNames ruleSet) copyEvidence.holes (firstCase :: remainingCases) sourcesCopy
      let tokenEvidence := copyEvidence.binderTokenEvidence_ofRecursiveSources sourcesCopy
      let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
        arguments result (childFuel + 1) fresh input output final root typed outputExpr
        outputRead typedOutput duplicatedHole scopeBoundary
      have counterEquationRaw := copyEvidence.final_eq_fresh_add_advances
        0 (CMacroCopy.counterPreservingCaseCount (firstCase :: remainingCases))
        scrutineeProfile caseProfile
      have counterEquation : copyEvidence.final = copyEvidence.fresh +
          CMacroCopy.counterPreservingCaseCount (firstCase :: remainingCases) := by
        simpa using counterEquationRaw
      exact ⟨copyEvidence, tokenEvidence, counterEquation, typedStep⟩

/-- Match dispatch variant driven by the successor/profile classifiers. The
    scrutinee and case bodies may allocate fresh names, and a case body may
    itself be a profiled match or let. Both the binder-token interval and the
    final fresh counter are derived from the actual root copy certificate. -/
structure CTypedProfileMatchDispatchResult
    (ruleSet : List (Nat × Tree)) (scrutineeItems caseRows : List Tree)
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy) where
  copyEvidence : CTypedMatchCasesCopyEvidence (macroNames ruleSet) caseRows
  caseRowsValid : NLisp.MacroTermination.CaseRows caseRows
  scrutineeAdvance : Nat
  caseAdvance : Nat
  tokenEvidence : CTypedMatchBinderTokenEvidence (macroNames ruleSet)
    copyEvidence.fresh copyEvidence.afterScrutinee copyEvidence.final
    copyEvidence.copiedCases
  counterEquation : copyEvidence.final = copyEvidence.fresh +
    (scrutineeAdvance + caseAdvance)
  typedStep : CTypedStep ruleSet (typedOutputCorresponds environment) source target
    arguments result

/-- Any root-derived typed match dispatch result yields a one-edge finite
    typed trace, and therefore the corresponding `Expands` proof. -/
theorem CTypedProfileMatchDispatchResult.singleStepExpands
    (dispatch : CTypedProfileMatchDispatchResult ruleSet scrutineeItems caseRows
      source target environment arguments result) :
    Expands ruleSet dispatch.typedStep.input dispatch.typedStep.output := by
  exact c_typed_trace_simulates_expands
    (.more dispatch.typedStep (.done dispatch.typedStep.output))

/- Atomic match scrutinees need their own copy package: the older match
   package stores a list scrutinee and therefore represents only `.list items`. -/
structure CTypedAtomScrutineeMatchCopyEvidence (macros : List String)
    (caseRows : List Tree) where
  fuel : Nat
  origin : Nat
  fresh : Nat
  final : Nat
  holes : Holes
  scrutineeAtom : Atom
  copiedScrutinee : Tree
  afterScrutinee : Nat
  copiedCases : List Tree
  scrutineeCopy : (operations macros fuel).copy origin holes [] fresh
    (.atom scrutineeAtom) = some (copiedScrutinee, afterScrutinee)
  casesCopy : (operations macros fuel).copyCases origin holes [] afterScrutinee
    caseRows = some (copiedCases, final)

theorem CTypedAtomScrutineeMatchCopyEvidence.caseRowsValid
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedAtomScrutineeMatchCopyEvidence macros caseRows) :
    NLisp.MacroTermination.CaseRows caseRows := by
  apply NLisp.MacroTermination.copyCasesWithMacros_success_caseRows
    macros evidence.fuel evidence.origin evidence.holes [] evidence.afterScrutinee
    caseRows evidence.copiedCases evidence.final
  simpa [copyCasesWithMacros] using evidence.casesCopy

theorem CTypedAtomScrutineeMatchCopyEvidence.final_eq_fresh_add_advance
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedAtomScrutineeMatchCopyEvidence macros caseRows)
    (advance : Nat)
    (sources : RecursiveMacroCopyProfileCaseSources macros evidence.holes caseRows advance) :
    evidence.final = evidence.fresh + advance := by
  have scrutineeCounter := copyWithMacros_atom_keeps_counter macros evidence.fuel
    evidence.origin evidence.holes [] evidence.fresh evidence.scrutineeAtom
    evidence.copiedScrutinee evidence.afterScrutinee (by
      change copyWithMacros macros evidence.fuel evidence.origin evidence.holes []
        evidence.fresh (.atom evidence.scrutineeAtom) =
        some (evidence.copiedScrutinee, evidence.afterScrutinee)
      exact evidence.scrutineeCopy)
  have caseCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros
    evidence.fuel evidence.origin evidence.holes [] evidence.afterScrutinee caseRows
    evidence.copiedCases evidence.final advance
    (sources.counterAdvancingAt macros evidence.holes caseRows advance)
    (by simpa [copyCasesWithMacros] using evidence.casesCopy)
  omega

noncomputable def CTypedAtomScrutineeMatchCopyEvidence.binderTokenEvidence_ofProfileSources
    {macros : List String} {caseRows : List Tree}
    (evidence : CTypedAtomScrutineeMatchCopyEvidence macros caseRows)
    (advance : Nat)
    (sources : RecursiveMacroCopyProfileCaseSources macros evidence.holes caseRows advance) :
    CTypedMatchBinderTokenEvidence macros evidence.fresh evidence.afterScrutinee
      evidence.final evidence.copiedCases := by
  have tokenSchedule := copyCasesWithMacros_profile_tokenSchedule macros evidence.fuel
    evidence.origin evidence.holes [] evidence.afterScrutinee caseRows evidence.copiedCases
    evidence.final advance sources (by simpa [copyCasesWithMacros] using evidence.casesCopy)
  have finalCounter := CMacroCopy.copyCasesWithMacros_advancingAt_counter macros evidence.fuel
    evidence.origin evidence.holes [] evidence.afterScrutinee caseRows evidence.copiedCases
    evidence.final advance (sources.counterAdvancingAt macros evidence.holes caseRows advance)
    (by simpa [copyCasesWithMacros] using evidence.casesCopy)
  refine ⟨?_, ?_, ?_⟩
  · rw [tokenSchedule]
    exact sources.tokenSchedule_unique evidence.afterScrutinee
  · intro sourceToken sourceClass
    rw [tokenSchedule]
    intro member
    have generatedClass := sources.tokenSchedule_reservedClass
      evidence.afterScrutinee sourceToken member
    omega
  · intro token member
    rw [tokenSchedule] at member
    obtain ⟨counter, lower, upper, tokenEq⟩ :=
      sources.tokenSchedule_within_interval evidence.afterScrutinee token member
    exact ⟨counter, lower, by rw [finalCounter]; omega, tokenEq⟩

structure CTypedAtomScrutineeMatchDispatchResult
    (ruleSet : List (Nat × Tree)) (caseRows : List Tree)
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy) where
  copyEvidence : CTypedAtomScrutineeMatchCopyEvidence (macroNames ruleSet) caseRows
  caseRowsValid : NLisp.MacroTermination.CaseRows caseRows
  caseAdvance : Nat
  tokenEvidence : CTypedMatchBinderTokenEvidence (macroNames ruleSet)
    copyEvidence.fresh copyEvidence.afterScrutinee copyEvidence.final
    copyEvidence.copiedCases
  counterEquation : copyEvidence.final = copyEvidence.fresh + caseAdvance
  typedStep : CTypedStep ruleSet (typedOutputCorresponds environment) source target
    arguments result

noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase : Tree) (remainingCases : List Tree)
    (templateShape : root.template = .list
      (.atom matchHead :: .list scrutineeItems :: firstCase :: remainingCases))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (scrutineeProfileAccepted :
      (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
        (macroNames ruleSet) root.holes (.list scrutineeItems)).isSome = true)
    (caseProfilesAccepted :
      (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
        root.holes (firstCase :: remainingCases)).isSome = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet scrutineeItems (firstCase :: remainingCases)
      source target environment arguments result := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ childFuel =>
      have generated : ∃ indexed : CTypedMatchCasesCopyEvidenceAt
          (macroNames ruleSet) root.holes scrutineeItems (firstCase :: remainingCases) fresh,
          True := by
        cases lookupMatch : lookup matchHead.name root.holes with
        | none =>
            rcases dedicatedDispatch with matchNotMacro | matchIsHole
            · cases remainingCases with
              | nil =>
                  exact ⟨CTypedMatchCasesCopyEvidenceAt.ofRoot_singleCase ruleSet childFuel
                    fresh input output final root matchHead scrutineeItems firstCase
                    templateShape matchForm matchNotMacro (by simp [lookupMatch]), trivial⟩
              | cons secondCase tail =>
                  exact ⟨CTypedMatchCasesCopyEvidenceAt.ofRoot ruleSet childFuel fresh input
                    output final root matchHead scrutineeItems firstCase secondCase tail
                    templateShape matchForm matchNotMacro (by simp [lookupMatch]), trivial⟩
            · simp [lookupMatch] at matchIsHole
        | some _captured =>
            cases remainingCases with
            | nil =>
                exact ⟨CTypedMatchCasesCopyEvidenceAt.ofRoot_singleCaseHeadHole ruleSet
                  childFuel fresh input output final root matchHead scrutineeItems firstCase
                  templateShape matchForm (by simp [lookupMatch]), trivial⟩
            | cons secondCase tail =>
                exact ⟨CTypedMatchCasesCopyEvidenceAt.ofRoot_headHole ruleSet childFuel fresh
                  input output final root matchHead scrutineeItems firstCase secondCase tail
                  templateShape matchForm (by simp [lookupMatch]), trivial⟩
      let indexed := Classical.choose generated
      let copyEvidence := indexed.evidence
      have scrutineeRoot := Classical.choice
        (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_correct
          (macroNames ruleSet) root.holes (.list scrutineeItems) scrutineeProfileAccepted)
      rcases scrutineeRoot with ⟨scrutineeAdvance, scrutineeProfile⟩
      have scrutineeProfileCopy :
          CMacroCopy.CounterAdvancingInitializerAt (macroNames ruleSet) copyEvidence.holes
            (.list copyEvidence.scrutineeItems) scrutineeAdvance := by
        rw [indexed.holesEq, indexed.scrutineeItemsEq]
        exact scrutineeProfile
      have caseSourcesRoot := Classical.choice
        (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls_correct
          (macroNames ruleSet) root.holes (firstCase :: remainingCases)
          caseProfilesAccepted)
      rcases caseSourcesRoot with ⟨casesAdvance, caseSourcesRoot⟩
      have caseSources : RecursiveMacroCopyProfileCaseSources (macroNames ruleSet)
          copyEvidence.holes (firstCase :: remainingCases) casesAdvance := by
        rw [indexed.holesEq]
        exact caseSourcesRoot
      let tokenEvidence := copyEvidence.binderTokenEvidence_ofProfileSources
        casesAdvance caseSources
      have scrutineeProof := scrutineeProfileCopy
      have casesProof := caseSources.counterAdvancingAt (macroNames ruleSet)
        copyEvidence.holes (firstCase :: remainingCases) casesAdvance
      have counterEquation := copyEvidence.final_eq_fresh_add_advances
        scrutineeAdvance casesAdvance scrutineeProof casesProof
      let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
        arguments result (childFuel + 1) fresh input output final root typed outputExpr
        outputRead typedOutput duplicatedHole scopeBoundary
      exact ⟨copyEvidence, copyEvidence.caseRowsValid, scrutineeAdvance, casesAdvance, tokenEvidence,
        counterEquation, typedStep⟩

/-- Profile flags are inferred for a singleton default match whose scrutinee
    is the empty list and whose case body is atomic. This gives a root-driven
    dispatch entry point for a small concrete template family without asking
    the caller to restate either classifier acceptance result. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_emptyScrutinee_defaultAtom
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead bodyAtom : Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .list [], .list [.list [], .atom bodyAtom]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet [] [.list [.list [], .atom bodyAtom]]
      source target environment arguments result := by
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
    environment arguments result fuel fresh input output final root matchHead []
    (.list [.list [], .atom bodyAtom]) []
    (by simpa using templateShape) matchForm dedicatedDispatch (by rfl) (by rfl)
    typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

/-- From a successful root match copy, derive the profile flags for an empty
    scrutinee and a singleton default case whose body is a lambda over a flat
    atom list. This uses the match and case copier decompositions followed by
    the lambda success theorem; no intermediate copy result or profile flag is
    an input. -/
theorem RootExpansionEvidence.emptyScrutinee_defaultLambdaAtomListProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead lambdaHead : Atom) (parameters : List Tree) (resultTree : Tree)
    (bodyAtoms : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .list [],
        .list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
          .list (bodyAtoms.map Tree.atom)]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (bodySafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (bodyAtoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.list [])).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
        .list (bodyAtoms.map Tree.atom)]]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .list [],
            .list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
              .list (bodyAtoms.map Tree.atom)]]]) = some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.list []) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
              .list (bodyAtoms.map Tree.atom)]]] = some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_default_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead []
              (.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
                .list (bodyAtoms.map Tree.atom)]]) output substitutedHead matchForm matchHole
              rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_default_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead []
              (.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
                .list (bodyAtoms.map Tree.atom)]]) output matchForm matchNotMacro
              (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          obtain ⟨copiedBody, afterBody, _copiedTail, bodyCopy, _tailCopy, _caseShape⟩ :=
            copyCasesWithMacros_default_parts (macroNames ruleSet) caseFuel root.origin
              afterScrutinee final root.holes []
              (.list [.atom lambdaHead, .list parameters, resultTree,
                .list (bodyAtoms.map Tree.atom)]) [] copiedCases casesCopy
          cases caseFuel with
          | zero => simp [copyWithMacros, operations] at bodyCopy
          | succ lambdaFuel =>
              have lambdaCopy : copyWithMacros (macroNames ruleSet) (lambdaFuel + 1)
                  root.origin root.holes [] afterScrutinee
                  (.list [.atom lambdaHead, .list parameters, resultTree,
                    .list (bodyAtoms.map Tree.atom)]) = some (copiedBody, afterBody) := by
                simpa [copyWithMacros] using bodyCopy
              have lambdaProfile := copyWithMacros_lambda_atomListBody_success_deepProfile_and_counter
                (macroNames ruleSet) lambdaFuel root.origin afterScrutinee afterBody root.holes []
                lambdaHead parameters resultTree bodyAtoms copiedBody lambdaForm lambdaNotMacro
                lambdaNotHole bodySafe lambdaCopy
              exact ⟨by rfl,
                deriveDeepCaseProfiles_singleDefault_ofBodyProfile (macroNames ruleSet)
                  root.holes (.list [.atom lambdaHead, .list parameters, resultTree,
                    .list (bodyAtoms.map Tree.atom)]) lambdaProfile.1⟩

/-- Root-derived profiles for a singleton default match whose body is a
    lambda around a literal macro call. The root copy is decomposed using the
    existing match and case-row lemmas; the lambda theorem builds its profile
    from the nested call syntax and composes binder allocation with the call's
    symbolic counter advance. -/
theorem RootExpansionEvidence.emptyScrutinee_defaultLambdaLiteralMacroAtomListsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead lambdaHead macroHead : Atom) (parameters : List Tree)
    (resultTree : Tree) (atomLists : List (List Atom))
    (templateShape : root.template = .list
      [.atom matchHead, .list [],
        .list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
          .list (.atom macroHead :: atomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (argumentsHeadSafe : ∀ atoms, atoms ∈ atomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet) (atoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.list [])).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
        .list (.atom macroHead :: atomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom)))]]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .list [],
            .list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
              .list (.atom macroHead :: atomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))]]]) = some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.list []) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
              .list (.atom macroHead :: atomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))]]] = some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_default_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead []
              (.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
                .list (.atom macroHead :: atomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom))) ]]) output substitutedHead
              matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_default_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead []
              (.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
                .list (.atom macroHead :: atomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom))) ]]) output matchForm matchNotMacro
              (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          have casesAccepted : copyCasesWithMacros (macroNames ruleSet) (caseFuel + 1)
              root.origin root.holes [] afterScrutinee
              [.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
                .list (.atom macroHead :: atomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))]]]
              = some (copiedCases, final) := by
            simpa [copyCasesWithMacros] using casesCopy
          obtain ⟨copiedBody, afterBody, _copiedTail, bodyCopy, _tailCopy, _caseShape⟩ :=
            copyCasesWithMacros_default_parts (macroNames ruleSet) caseFuel root.origin
              afterScrutinee final root.holes []
              (.list [.atom lambdaHead, .list parameters, resultTree,
                .list (.atom macroHead :: atomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))]) [] copiedCases casesAccepted
          cases caseFuel with
          | zero => simp [copyWithMacros, operations] at bodyCopy
          | succ lambdaFuel =>
              have lambdaCopy : copyWithMacros (macroNames ruleSet) (lambdaFuel + 1)
                  root.origin root.holes [] afterScrutinee
                  (.list [.atom lambdaHead, .list parameters, resultTree,
                    .list (.atom macroHead :: atomLists.map
                      (fun atoms => Tree.list (atoms.map Tree.atom)))]) =
                    some (copiedBody, afterBody) := by
                simpa [copyWithMacros] using bodyCopy
              have lambdaProfile :=
                copyWithMacros_lambda_literalMacroAtomLists_success_deepProfile_and_counter
                  (macroNames ruleSet) lambdaFuel root.origin afterScrutinee afterBody root.holes []
                  lambdaHead macroHead parameters resultTree atomLists copiedBody lambdaForm
                  lambdaNotMacro lambdaNotHole macroKnown macroHeadNotHole argumentsHeadSafe
                  lambdaCopy
              exact ⟨by rfl,
                deriveDeepCaseProfiles_singleDefault_ofBodyProfile (macroNames ruleSet)
                  root.holes
                  (.list [.atom lambdaHead, .list parameters, resultTree,
                    .list (.atom macroHead :: atomLists.map
                      (fun atoms => Tree.list (atoms.map Tree.atom)))]) lambdaProfile.1⟩

/-- Root-driven typed dispatch for the same recursively profiled singleton
    match family. It removes both classifier acceptance flags from the caller;
    the remaining typed-output, duplicate-hole, and scope premises identify the
    typed interpretation of this selected root step. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_emptyScrutinee_defaultLambdaAtomList
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead lambdaHead : Atom) (parameters : List Tree) (resultTree : Tree)
    (bodyAtoms : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .list [],
        .list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
          .list (bodyAtoms.map Tree.atom)]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (bodySafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (bodyAtoms.map Tree.atom) = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet []
      [.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
        .list (bodyAtoms.map Tree.atom)]]]
      source target environment arguments result := by
  obtain ⟨scrutineeAccepted, caseProfilesAccepted⟩ :=
    RootExpansionEvidence.emptyScrutinee_defaultLambdaAtomListProfiles ruleSet fuel fresh
      input output final root matchHead lambdaHead parameters resultTree bodyAtoms templateShape
      matchForm dedicatedDispatch lambdaForm lambdaNotMacro lambdaNotHole bodySafe
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
    environment arguments result fuel fresh input output final root matchHead []
    (.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
      .list (bodyAtoms.map Tree.atom)]]) []
    (by simpa using templateShape) matchForm dedicatedDispatch scrutineeAccepted
    caseProfilesAccepted typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

/-- Typed root-driven match dispatch for a singleton default case whose body
    is a lambda containing a literal macro call over atom lists. Both profile
    acceptance flags are obtained from the successful root copy; only the
    typed output, duplication, and scope boundary obligations remain explicit. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_emptyScrutinee_defaultLambdaLiteralMacroAtomLists
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead lambdaHead macroHead : Atom) (parameters : List Tree)
    (resultTree : Tree) (atomLists : List (List Atom))
    (templateShape : root.template = .list
      [.atom matchHead, .list [],
        .list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
          .list (.atom macroHead :: atomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (argumentsHeadSafe : ∀ atoms, atoms ∈ atomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet) (atoms.map Tree.atom) = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet []
      [.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
        .list (.atom macroHead :: atomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom)))]]]
      source target environment arguments result := by
  obtain ⟨scrutineeAccepted, caseProfilesAccepted⟩ :=
    RootExpansionEvidence.emptyScrutinee_defaultLambdaLiteralMacroAtomListsProfiles ruleSet fuel
      fresh input output final root matchHead lambdaHead macroHead parameters resultTree atomLists
      templateShape matchForm dedicatedDispatch lambdaForm lambdaNotMacro lambdaNotHole
      macroKnown macroHeadNotHole argumentsHeadSafe
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
    environment arguments result fuel fresh input output final root matchHead []
    (.list [.list [], .list [.atom lambdaHead, .list parameters, resultTree,
      .list (.atom macroHead :: atomLists.map
        (fun atoms => Tree.list (atoms.map Tree.atom))) ]]) []
    (by simpa using templateShape) matchForm dedicatedDispatch scrutineeAccepted
    caseProfilesAccepted typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

/-- Root-driven profile derivation for a default match case whose body is a
    literal macro call with a flat list of atomic arguments. The root success
    supplies the actual case-copy success; the named literal-call profile
    theorem then constructs the recursive profile without caller copy output. -/
theorem RootExpansionEvidence.atomListScrutinee_defaultLiteralMacroAtomArgsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead : Atom) (scrutineeAtoms atoms : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
        .list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.list (scrutineeAtoms.map Tree.atom))).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
            .list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.list (scrutineeAtoms.map Tree.atom)) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_default_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]) output
              substitutedHead matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_default_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]) output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          obtain ⟨copiedBody, afterBody, _copiedTail, bodyCopy, _tailCopy, _caseShape⟩ :=
            copyCasesWithMacros_default_parts (macroNames ruleSet) caseFuel root.origin
              afterScrutinee final root.holes []
              (.list (.atom macroHead :: atoms.map Tree.atom)) [] copiedCases casesCopy
          have bodyProfile :=
            copyWithMacros_literalMacroCall_namedAtomArgs_success_implies_deepProfile
              (macroNames ruleSet) root.holes macroHead macroKnown macroHeadNotHole
              caseFuel root.origin afterScrutinee afterBody atoms copiedBody bodyCopy
          exact ⟨deriveDeepProfile_atomList_ofCounterNeutral (macroNames ruleSet)
              root.holes scrutineeAtoms scrutineeSafe,
            deriveDeepCaseProfiles_singleDefault_ofBodyProfile (macroNames ruleSet)
              root.holes (.list (.atom macroHead :: atoms.map Tree.atom)) bodyProfile⟩

/-- Root-driven profile derivation for a real two-constructor match shape.
    The successful case scan supplies pattern parser/distinctness evidence;
    sequential pattern freshening and body copies supply the case profiles. -/
theorem RootExpansionEvidence.atomListScrutinee_twoPatternLiteralMacroAtomArgsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead firstConstructor secondConstructor : Atom)
    (scrutineeAtoms parameters firstArgs secondArgs : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
       .list [.list [.atom firstConstructor],
         .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         .list (.atom macroHead :: secondArgs.map Tree.atom)]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.list (scrutineeAtoms.map Tree.atom))).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondArgs.map Tree.atom)]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
            .list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstArgs.map Tree.atom)],
            .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondArgs.map Tree.atom)]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.list (scrutineeAtoms.map Tree.atom)) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstArgs.map Tree.atom)],
             .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondArgs.map Tree.atom)]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondArgs.map Tree.atom)]) [] output substitutedHead
              matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondArgs.map Tree.atom)]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          have casesAccepted : copyCasesWithMacros (macroNames ruleSet) (caseFuel + 1)
              root.origin root.holes [] afterScrutinee
              [.list [.list [.atom firstConstructor],
                  .list (.atom macroHead :: firstArgs.map Tree.atom)],
               .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                  .list (.atom macroHead :: secondArgs.map Tree.atom)]] =
                some (copiedCases, final) := by
            simpa [copyCasesWithMacros, operations] using casesCopy
          exact ⟨deriveDeepProfile_atomList_ofCounterNeutral (macroNames ruleSet)
              root.holes scrutineeAtoms scrutineeSafe,
            copyCasesWithMacros_twoPatternLiteralMacroAtomArgs_success_profiles
              (macroNames ruleSet) root.holes macroHead firstConstructor secondConstructor
              macroKnown macroHeadNotHole caseFuel root.origin afterScrutinee final parameters
              firstArgs secondArgs copiedCases casesAccepted⟩

set_option maxHeartbeats 2000000 in
/-- A successful root copy derives both match profiles when each constructor
    row contains a lambda whose body is a literal macro call over safe atom
    lists. The root copy is decomposed into its scrutinee and sequential case
    scan; the latter supplies the exact freshened counter and binder evidence
    consumed by `copyCasesWithMacros_twoPatternLambdaLiteralMacroAtomLists_success_profiles`. -/
theorem RootExpansionEvidence.atomListScrutinee_twoPatternLambdaLiteralMacroAtomListsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead lambdaHead macroHead firstConstructor secondConstructor : Atom)
    (scrutineeAtoms caseParameters lambdaParameters : List Atom)
    (resultTree : Tree) (firstAtomLists secondAtomLists : List (List Atom))
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
       .list [.list [.atom firstConstructor],
         .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
           .list (.atom macroHead :: firstAtomLists.map
             (fun atoms => Tree.list (atoms.map Tree.atom))) ]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
         .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
           .list (.atom macroHead :: secondAtomLists.map
             (fun atoms => Tree.list (atoms.map Tree.atom)))]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true)
    (firstArgumentsSafe : ∀ atoms, atoms ∈ firstAtomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet)
        (atoms.map Tree.atom) = true)
    (secondArgumentsSafe : ∀ atoms, atoms ∈ secondAtomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet)
        (atoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.list (scrutineeAtoms.map Tree.atom))).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [.atom firstConstructor],
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: firstAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom))) ]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: secondAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom)))]]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
            .list [.list [.atom firstConstructor],
              .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                .list (.atom macroHead :: firstAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom))) ]],
            .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
              .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                .list (.atom macroHead :: secondAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))]]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.list (scrutineeAtoms.map Tree.atom)) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor],
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: firstAtomLists.map
                    (fun atoms => Tree.list (atoms.map Tree.atom))) ]],
             .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: secondAtomLists.map
                    (fun atoms => Tree.list (atoms.map Tree.atom)))]]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [.atom firstConstructor],
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: firstAtomLists.map
                    (fun atoms => Tree.list (atoms.map Tree.atom))) ]])
              (.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: secondAtomLists.map
                    (fun atoms => Tree.list (atoms.map Tree.atom))) ]]) [] output substitutedHead
              matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [.atom firstConstructor],
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: firstAtomLists.map
                    (fun atoms => Tree.list (atoms.map Tree.atom))) ]])
              (.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: secondAtomLists.map
                    (fun atoms => Tree.list (atoms.map Tree.atom))) ]]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          have casesAccepted : copyCasesWithMacros (macroNames ruleSet) (caseFuel + 1)
              root.origin root.holes [] afterScrutinee
              [.list [.list [.atom firstConstructor],
                  .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                    .list (.atom macroHead :: firstAtomLists.map
                      (fun atoms => Tree.list (atoms.map Tree.atom))) ]],
               .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                  .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                    .list (.atom macroHead :: secondAtomLists.map
                      (fun atoms => Tree.list (atoms.map Tree.atom)))]]] =
                some (copiedCases, final) := by
            simpa [copyCasesWithMacros, operations] using casesCopy
          exact ⟨deriveDeepProfile_atomList_ofCounterNeutral (macroNames ruleSet)
              root.holes scrutineeAtoms scrutineeSafe,
            copyCasesWithMacros_twoPatternLambdaLiteralMacroAtomLists_success_profiles
              (macroNames ruleSet) root.holes firstConstructor secondConstructor lambdaHead
              macroHead caseParameters lambdaParameters resultTree firstAtomLists secondAtomLists
              lambdaForm lambdaNotMacro lambdaNotHole macroKnown macroHeadNotHole
              firstArgumentsSafe secondArgumentsSafe caseFuel root.origin afterScrutinee final
              copiedCases casesAccepted⟩

set_option maxHeartbeats 2000000 in
/-- A successful root copy derives both match profiles when each constructor
    row contains a lambda whose body is a literal macro call over recursively
    neutral argument trees. The root copy decomposition supplies the sequential
    case scan, freshened counters, and binder facts. -/
theorem RootExpansionEvidence.atomListScrutinee_twoPatternLambdaRecursiveNeutralArgsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead lambdaHead macroHead firstConstructor secondConstructor : Atom)
    (scrutineeAtoms caseParameters lambdaParameters : List Atom)
    (resultTree : Tree) (firstArguments secondArguments : List Tree)
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
       .list [.list [.atom firstConstructor],
         .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
           .list (.atom macroHead :: firstArguments) ]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
         .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
           .list (.atom macroHead :: secondArguments)]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true)
    (firstArgumentsSafe : CounterNeutralMacroTrees (macroNames ruleSet) root.holes firstArguments)
    (secondArgumentsSafe : CounterNeutralMacroTrees (macroNames ruleSet) root.holes secondArguments) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.list (scrutineeAtoms.map Tree.atom))).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [.atom firstConstructor],
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: firstArguments) ]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: secondArguments)]]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
            .list [.list [.atom firstConstructor],
              .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                .list (.atom macroHead :: firstArguments) ]],
            .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
              .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                .list (.atom macroHead :: secondArguments)]]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.list (scrutineeAtoms.map Tree.atom)) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor],
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: firstArguments) ]],
             .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: secondArguments)]]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [.atom firstConstructor],
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: firstArguments) ]])
              (.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: secondArguments) ]]) [] output substitutedHead
              matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [.atom firstConstructor],
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: firstArguments) ]])
              (.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                  .list (.atom macroHead :: secondArguments) ]]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          have casesAccepted : copyCasesWithMacros (macroNames ruleSet) (caseFuel + 1)
              root.origin root.holes [] afterScrutinee
              [.list [.list [.atom firstConstructor],
                  .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                    .list (.atom macroHead :: firstArguments) ]],
               .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
                  .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
                    .list (.atom macroHead :: secondArguments)]]] =
                some (copiedCases, final) := by
            simpa [copyCasesWithMacros, operations] using casesCopy
          exact ⟨deriveDeepProfile_atomList_ofCounterNeutral (macroNames ruleSet)
              root.holes scrutineeAtoms scrutineeSafe,
            copyCasesWithMacros_twoPatternLambdaRecursiveNeutralArgs_success_profiles
              (macroNames ruleSet) root.holes firstConstructor secondConstructor lambdaHead
              macroHead caseParameters lambdaParameters resultTree firstArguments secondArguments
              lambdaForm lambdaNotMacro lambdaNotHole macroKnown macroHeadNotHole
              firstArgumentsSafe secondArgumentsSafe caseFuel root.origin afterScrutinee final
              copiedCases casesAccepted⟩

/-- The same derivation for an atomic match scrutinee, which covers the C
    fixture's `match items` form directly. -/
theorem RootExpansionEvidence.atomScrutinee_twoPatternLiteralMacroAtomArgsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead firstConstructor secondConstructor scrutineeAtom : Atom)
    (parameters firstArgs secondArgs : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutineeAtom,
       .list [.list [.atom firstConstructor],
         .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         .list (.atom macroHead :: secondArgs.map Tree.atom)]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.atom scrutineeAtom)).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondArgs.map Tree.atom)]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .atom scrutineeAtom,
            .list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstArgs.map Tree.atom)],
            .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondArgs.map Tree.atom)]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.atom scrutineeAtom) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstArgs.map Tree.atom)],
             .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondArgs.map Tree.atom)]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondArgs.map Tree.atom)]) [] output substitutedHead
              matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondArgs.map Tree.atom)]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          have casesAccepted : copyCasesWithMacros (macroNames ruleSet) (caseFuel + 1)
              root.origin root.holes [] afterScrutinee
              [.list [.list [.atom firstConstructor],
                  .list (.atom macroHead :: firstArgs.map Tree.atom)],
               .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                  .list (.atom macroHead :: secondArgs.map Tree.atom)]] =
                some (copiedCases, final) := by
            simpa [copyCasesWithMacros, operations] using casesCopy
          exact ⟨deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_atom
              (macroNames ruleSet) root.holes scrutineeAtom,
            copyCasesWithMacros_twoPatternLiteralMacroAtomArgs_success_profiles
              (macroNames ruleSet) root.holes macroHead firstConstructor secondConstructor
              macroKnown macroHeadNotHole caseFuel root.origin afterScrutinee final parameters
              firstArgs secondArgs copiedCases casesAccepted⟩

/-- Root-derived counterpart for case bodies that contain one nested,
    counter-neutral atom-list argument to the literal macro call. -/
theorem RootExpansionEvidence.atomScrutinee_twoPatternLiteralMacroAtomListArgsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead firstConstructor secondConstructor scrutineeAtom : Atom)
    (parameters firstAtoms secondAtoms : List Atom)
    (firstArgumentSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (firstAtoms.map Tree.atom) = true)
    (secondArgumentSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (secondAtoms.map Tree.atom) = true)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutineeAtom,
       .list [.list [.atom firstConstructor],
         .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.atom scrutineeAtom)).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [.atom firstConstructor],
          .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .atom scrutineeAtom,
            .list [.list [.atom firstConstructor],
              .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
            .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.atom scrutineeAtom) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor],
              .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
             .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]) [] output
              substitutedHead matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          have casesAccepted : copyCasesWithMacros (macroNames ruleSet) (caseFuel + 1)
              root.origin root.holes [] afterScrutinee
              [.list [.list [.atom firstConstructor],
                  .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
               .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                  .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]] =
                some (copiedCases, final) := by
            simpa [copyCasesWithMacros, operations] using casesCopy
          exact ⟨deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_atom
              (macroNames ruleSet) root.holes scrutineeAtom,
            copyCasesWithMacros_twoPatternLiteralMacroAtomListArgs_success_profiles
              (macroNames ruleSet) root.holes macroHead firstConstructor secondConstructor
              macroKnown macroHeadNotHole caseFuel root.origin afterScrutinee final parameters
              firstAtoms secondAtoms firstArgumentSafe secondArgumentSafe copiedCases casesAccepted⟩

/-- Root-derived two-pattern dispatch for any finite sequence of
    counter-neutral atom-list arguments in each literal macro-call body. -/
theorem RootExpansionEvidence.atomScrutinee_twoPatternLiteralMacroAtomListArgsRowsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead firstConstructor secondConstructor scrutineeAtom : Atom)
    (parameters : List Atom) (firstAtomLists secondAtomLists : List (List Atom))
    (firstArgumentsSafe : ∀ atoms, atoms ∈ firstAtomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet) (atoms.map Tree.atom) = true)
    (secondArgumentsSafe : ∀ atoms, atoms ∈ secondAtomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet) (atoms.map Tree.atom) = true)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutineeAtom,
       .list [.list [.atom firstConstructor],
         .list (.atom macroHead :: firstAtomLists.map
           (fun atoms => Tree.list (atoms.map Tree.atom)))],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         .list (.atom macroHead :: secondAtomLists.map
           (fun atoms => Tree.list (atoms.map Tree.atom)))]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.atom scrutineeAtom)).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .atom scrutineeAtom,
            .list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstAtomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))],
            .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondAtomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.atom scrutineeAtom) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstAtomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))],
             .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondAtomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))]) [] output
              substitutedHead matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          have casesAccepted : copyCasesWithMacros (macroNames ruleSet) (caseFuel + 1)
              root.origin root.holes [] afterScrutinee
              [.list [.list [.atom firstConstructor],
                  .list (.atom macroHead :: firstAtomLists.map
                    (fun atoms => Tree.list (atoms.map Tree.atom)))],
               .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                  .list (.atom macroHead :: secondAtomLists.map
                    (fun atoms => Tree.list (atoms.map Tree.atom)))]] =
                some (copiedCases, final) := by
            simpa [copyCasesWithMacros, operations] using casesCopy
          exact ⟨deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls_atom
              (macroNames ruleSet) root.holes scrutineeAtom,
            copyCasesWithMacros_twoPatternLiteralMacroAtomListArgsRows_success_profiles
              (macroNames ruleSet) root.holes macroHead firstConstructor secondConstructor
              macroKnown macroHeadNotHole caseFuel root.origin afterScrutinee final parameters
              firstAtomLists secondAtomLists firstArgumentsSafe secondArgumentsSafe copiedCases
              casesAccepted⟩

/-- Typed dispatch for an atomic match scrutinee and two constructor-pattern
    rows. The root copy generates both profiles, case binder-token evidence,
    and the final counter equation. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomScrutinee_twoPatternLiteralMacroAtomArgs
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead firstConstructor secondConstructor scrutineeAtom : Atom)
    (parameters firstArgs secondArgs : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutineeAtom,
       .list [.list [.atom firstConstructor],
         .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         .list (.atom macroHead :: secondArgs.map Tree.atom)]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedAtomScrutineeMatchDispatchResult ruleSet
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondArgs.map Tree.atom)]]
      source target environment arguments result := by
  have rootProfiles :=
    RootExpansionEvidence.atomScrutinee_twoPatternLiteralMacroAtomArgsProfiles ruleSet
      fuel fresh input output final root matchHead macroHead firstConstructor secondConstructor
      scrutineeAtom parameters firstArgs secondArgs templateShape matchForm dedicatedDispatch
      macroKnown macroHeadNotHole
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .atom scrutineeAtom,
            .list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstArgs.map Tree.atom)],
            .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondArgs.map Tree.atom)]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.atom scrutineeAtom) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstArgs.map Tree.atom)],
             .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondArgs.map Tree.atom)]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondArgs.map Tree.atom)]) [] output substitutedHead
              matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondArgs.map Tree.atom)]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      let copiedScrutinee := Classical.choose matchParts
      have matchPartsAfter := Classical.choose_spec matchParts
      let afterScrutinee := Classical.choose matchPartsAfter
      have matchPartsCases := Classical.choose_spec matchPartsAfter
      let copiedCases := Classical.choose matchPartsCases
      have matchPartsProofs := Classical.choose_spec matchPartsCases
      rcases matchPartsProofs with ⟨scrutineeCopy, casesAndOutput⟩
      rcases casesAndOutput with ⟨casesCopy, _outputShape⟩
      let caseRows : List Tree :=
        [.list [.list [.atom firstConstructor],
            .list (.atom macroHead :: firstArgs.map Tree.atom)],
         .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
            .list (.atom macroHead :: secondArgs.map Tree.atom)]]
      have packagedCasesCopy : (operations (macroNames ruleSet) matchFuel).copyCases
          root.origin root.holes [] afterScrutinee caseRows = some (copiedCases, final) := by
        simpa [caseRows, afterScrutinee, copiedCases] using casesCopy
      let copyEvidence : CTypedAtomScrutineeMatchCopyEvidence (macroNames ruleSet) caseRows :=
        ⟨matchFuel, root.origin, fresh, final, root.holes, scrutineeAtom, copiedScrutinee,
          afterScrutinee, copiedCases, scrutineeCopy, packagedCasesCopy⟩
      have caseSourcesRoot := Classical.choice
        (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls_correct
          (macroNames ruleSet) root.holes caseRows rootProfiles.2)
      rcases caseSourcesRoot with ⟨caseAdvance, caseSources⟩
      let tokenEvidence := copyEvidence.binderTokenEvidence_ofProfileSources
        caseAdvance caseSources
      let counterEquation := copyEvidence.final_eq_fresh_add_advance caseAdvance caseSources
      let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
        arguments result (matchFuel + 1) fresh input output final root typed outputExpr outputRead
        typedOutput duplicatedHole scopeBoundary
      exact ⟨copyEvidence, copyEvidence.caseRowsValid, caseAdvance, tokenEvidence,
        counterEquation, typedStep⟩

/-- Typed dispatcher for atomic-scrutinee matches whose literal macro-call
    case bodies each contain one counter-neutral atom-list argument. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomScrutinee_twoPatternLiteralMacroAtomListArgs
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead firstConstructor secondConstructor scrutineeAtom : Atom)
    (parameters firstAtoms secondAtoms : List Atom)
    (firstArgumentSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (firstAtoms.map Tree.atom) = true)
    (secondArgumentSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (secondAtoms.map Tree.atom) = true)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutineeAtom,
       .list [.list [.atom firstConstructor],
         .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedAtomScrutineeMatchDispatchResult ruleSet
      [.list [.list [.atom firstConstructor],
          .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]]
      source target environment arguments result := by
  have rootProfiles :=
    RootExpansionEvidence.atomScrutinee_twoPatternLiteralMacroAtomListArgsProfiles ruleSet
      fuel fresh input output final root matchHead macroHead firstConstructor secondConstructor
      scrutineeAtom parameters firstAtoms secondAtoms firstArgumentSafe secondArgumentSafe
      templateShape matchForm dedicatedDispatch macroKnown macroHeadNotHole
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .atom scrutineeAtom,
            .list [.list [.atom firstConstructor],
              .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
            .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.atom scrutineeAtom) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor],
              .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
             .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]) [] output
              substitutedHead matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      let copiedScrutinee := Classical.choose matchParts
      have matchPartsAfter := Classical.choose_spec matchParts
      let afterScrutinee := Classical.choose matchPartsAfter
      have matchPartsCases := Classical.choose_spec matchPartsAfter
      let copiedCases := Classical.choose matchPartsCases
      have matchPartsProofs := Classical.choose_spec matchPartsCases
      rcases matchPartsProofs with ⟨scrutineeCopy, casesAndOutput⟩
      rcases casesAndOutput with ⟨casesCopy, _outputShape⟩
      let caseRows : List Tree :=
        [.list [.list [.atom firstConstructor],
            .list [.atom macroHead, .list (firstAtoms.map Tree.atom)]],
         .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
            .list [.atom macroHead, .list (secondAtoms.map Tree.atom)]]]
      have packagedCasesCopy : (operations (macroNames ruleSet) matchFuel).copyCases
          root.origin root.holes [] afterScrutinee caseRows = some (copiedCases, final) := by
        simpa [caseRows, afterScrutinee, copiedCases] using casesCopy
      let copyEvidence : CTypedAtomScrutineeMatchCopyEvidence (macroNames ruleSet) caseRows :=
        ⟨matchFuel, root.origin, fresh, final, root.holes, scrutineeAtom, copiedScrutinee,
          afterScrutinee, copiedCases, scrutineeCopy, packagedCasesCopy⟩
      have caseSourcesRoot := Classical.choice
        (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls_correct
          (macroNames ruleSet) root.holes caseRows rootProfiles.2)
      rcases caseSourcesRoot with ⟨caseAdvance, caseSources⟩
      let tokenEvidence := copyEvidence.binderTokenEvidence_ofProfileSources
        caseAdvance caseSources
      let counterEquation := copyEvidence.final_eq_fresh_add_advance caseAdvance caseSources
      let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
        arguments result (matchFuel + 1) fresh input output final root typed outputExpr outputRead
        typedOutput duplicatedHole scopeBoundary
      exact ⟨copyEvidence, copyEvidence.caseRowsValid, caseAdvance, tokenEvidence,
        counterEquation, typedStep⟩

/-- Typed dispatch for two pattern rows with any finite sequence of
    counter-neutral atom-list arguments in each literal macro call. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomScrutinee_twoPatternLiteralMacroAtomListArgsRows
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead firstConstructor secondConstructor scrutineeAtom : Atom)
    (parameters : List Atom) (firstAtomLists secondAtomLists : List (List Atom))
    (firstArgumentsSafe : ∀ atoms, atoms ∈ firstAtomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet) (atoms.map Tree.atom) = true)
    (secondArgumentsSafe : ∀ atoms, atoms ∈ secondAtomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet) (atoms.map Tree.atom) = true)
    (templateShape : root.template = .list
      [.atom matchHead, .atom scrutineeAtom,
       .list [.list [.atom firstConstructor],
         .list (.atom macroHead :: firstAtomLists.map
           (fun atoms => Tree.list (atoms.map Tree.atom)))],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         .list (.atom macroHead :: secondAtomLists.map
           (fun atoms => Tree.list (atoms.map Tree.atom)))]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedAtomScrutineeMatchDispatchResult ruleSet
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondAtomLists.map
            (fun atoms => Tree.list (atoms.map Tree.atom)))]]
      source target environment arguments result := by
  have rootProfiles :=
    RootExpansionEvidence.atomScrutinee_twoPatternLiteralMacroAtomListArgsRowsProfiles ruleSet
      fuel fresh input output final root matchHead macroHead firstConstructor secondConstructor
      scrutineeAtom parameters firstAtomLists secondAtomLists firstArgumentsSafe secondArgumentsSafe
      templateShape matchForm dedicatedDispatch macroKnown macroHeadNotHole
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .atom scrutineeAtom,
            .list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstAtomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))],
            .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondAtomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.atom scrutineeAtom) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [.atom firstConstructor],
              .list (.atom macroHead :: firstAtomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))],
             .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
              .list (.atom macroHead :: secondAtomLists.map
                (fun atoms => Tree.list (atoms.map Tree.atom)))]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))]) [] output
              substitutedHead matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_tree_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (.atom scrutineeAtom)
              (.list [.list [.atom firstConstructor],
                .list (.atom macroHead :: firstAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))])
              (.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
                .list (.atom macroHead :: secondAtomLists.map
                  (fun atoms => Tree.list (atoms.map Tree.atom)))]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      let copiedScrutinee := Classical.choose matchParts
      have matchPartsAfter := Classical.choose_spec matchParts
      let afterScrutinee := Classical.choose matchPartsAfter
      have matchPartsCases := Classical.choose_spec matchPartsAfter
      let copiedCases := Classical.choose matchPartsCases
      have matchPartsProofs := Classical.choose_spec matchPartsCases
      rcases matchPartsProofs with ⟨scrutineeCopy, casesAndOutput⟩
      rcases casesAndOutput with ⟨casesCopy, _outputShape⟩
      let caseRows : List Tree :=
        [.list [.list [.atom firstConstructor],
            .list (.atom macroHead :: firstAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom)))],
         .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
            .list (.atom macroHead :: secondAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom)))]]
      have packagedCasesCopy : (operations (macroNames ruleSet) matchFuel).copyCases
          root.origin root.holes [] afterScrutinee caseRows = some (copiedCases, final) := by
        simpa [caseRows, afterScrutinee, copiedCases] using casesCopy
      let copyEvidence : CTypedAtomScrutineeMatchCopyEvidence (macroNames ruleSet) caseRows :=
        ⟨matchFuel, root.origin, fresh, final, root.holes, scrutineeAtom, copiedScrutinee,
          afterScrutinee, copiedCases, scrutineeCopy, packagedCasesCopy⟩
      have caseSourcesRoot := Classical.choice
        (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls_correct
          (macroNames ruleSet) root.holes caseRows rootProfiles.2)
      rcases caseSourcesRoot with ⟨caseAdvance, caseSources⟩
      let tokenEvidence := copyEvidence.binderTokenEvidence_ofProfileSources
        caseAdvance caseSources
      let counterEquation := copyEvidence.final_eq_fresh_add_advance caseAdvance caseSources
      let typedStep := CTypedStep.ofRootWithOutputReader ruleSet source target environment
        arguments result (matchFuel + 1) fresh input output final root typed outputExpr outputRead
        typedOutput duplicatedHole scopeBoundary
      exact ⟨copyEvidence, copyEvidence.caseRowsValid, caseAdvance, tokenEvidence,
        counterEquation, typedStep⟩

/- Typed match dispatch using root-derived profiles when both constructor
   rows contain lambda bodies around literal macro calls. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_twoPatternLambdaLiteralMacroAtomLists
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead lambdaHead macroHead firstConstructor secondConstructor : Atom)
    (scrutineeAtoms caseParameters lambdaParameters : List Atom)
    (resultTree : Tree) (firstAtomLists secondAtomLists : List (List Atom))
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
       .list [.list [.atom firstConstructor],
         .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
           .list (.atom macroHead :: firstAtomLists.map
             (fun atoms => Tree.list (atoms.map Tree.atom))) ]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
         .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
           .list (.atom macroHead :: secondAtomLists.map
             (fun atoms => Tree.list (atoms.map Tree.atom)))]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true)
    (firstArgumentsSafe : ∀ atoms, atoms ∈ firstAtomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet) (atoms.map Tree.atom) = true)
    (secondArgumentsSafe : ∀ atoms, atoms ∈ secondAtomLists →
      CMacroCopy.counterNeutralListHead (macroNames ruleSet) (atoms.map Tree.atom) = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet (scrutineeAtoms.map Tree.atom)
      [.list [.list [.atom firstConstructor],
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: firstAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom))) ]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: secondAtomLists.map
              (fun atoms => Tree.list (atoms.map Tree.atom)))]]]
      source target environment arguments result := by
  obtain ⟨scrutineeAccepted, caseProfilesAccepted⟩ :=
    RootExpansionEvidence.atomListScrutinee_twoPatternLambdaLiteralMacroAtomListsProfiles
      ruleSet fuel fresh input output final root matchHead lambdaHead macroHead
      firstConstructor secondConstructor scrutineeAtoms caseParameters lambdaParameters resultTree
      firstAtomLists secondAtomLists templateShape matchForm dedicatedDispatch lambdaForm
      lambdaNotMacro lambdaNotHole macroKnown macroHeadNotHole scrutineeSafe
      firstArgumentsSafe secondArgumentsSafe
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
    environment arguments result fuel fresh input output final root matchHead
    (scrutineeAtoms.map Tree.atom)
    (.list [.list [.atom firstConstructor],
      .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
        .list (.atom macroHead :: firstAtomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom))) ]])
    [.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
      .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
        .list (.atom macroHead :: secondAtomLists.map
          (fun atoms => Tree.list (atoms.map Tree.atom)))]]]
    (by simpa using templateShape) matchForm dedicatedDispatch scrutineeAccepted
    caseProfilesAccepted typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

/- Typed match dispatch using root-derived profiles when both constructor
   rows contain lambda bodies around literal macro calls. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_twoPatternLambdaRecursiveNeutralArgs
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead lambdaHead macroHead firstConstructor secondConstructor : Atom)
    (scrutineeAtoms caseParameters lambdaParameters : List Atom)
    (resultTree : Tree) (firstArguments secondArguments : List Tree)
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
       .list [.list [.atom firstConstructor],
         .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
           .list (.atom macroHead :: firstArguments) ]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
         .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
           .list (.atom macroHead :: secondArguments)]]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames ruleSet).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name root.holes).isNone = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true)
    (firstArgumentsSafe : CounterNeutralMacroTrees (macroNames ruleSet) root.holes firstArguments)
    (secondArgumentsSafe : CounterNeutralMacroTrees (macroNames ruleSet) root.holes secondArguments)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet (scrutineeAtoms.map Tree.atom)
      [.list [.list [.atom firstConstructor],
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: firstArguments) ]],
       .list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
          .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
            .list (.atom macroHead :: secondArguments)]]]
      source target environment arguments result := by
  obtain ⟨scrutineeAccepted, caseProfilesAccepted⟩ :=
    RootExpansionEvidence.atomListScrutinee_twoPatternLambdaRecursiveNeutralArgsProfiles
      ruleSet fuel fresh input output final root matchHead lambdaHead macroHead
      firstConstructor secondConstructor scrutineeAtoms caseParameters lambdaParameters resultTree
      firstArguments secondArguments templateShape matchForm dedicatedDispatch lambdaForm
      lambdaNotMacro lambdaNotHole macroKnown macroHeadNotHole scrutineeSafe
      firstArgumentsSafe secondArgumentsSafe
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
    environment arguments result fuel fresh input output final root matchHead
    (scrutineeAtoms.map Tree.atom)
    (.list [.list [.atom firstConstructor],
      .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
        .list (.atom macroHead :: firstArguments) ]])
    [.list [.list (.atom secondConstructor :: caseParameters.map Tree.atom),
      .list [.atom lambdaHead, .list (lambdaParameters.map Tree.atom), resultTree,
        .list (.atom macroHead :: secondArguments)]]]
    (by simpa using templateShape) matchForm dedicatedDispatch scrutineeAccepted
    caseProfilesAccepted typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

/- Typed match dispatch using root-derived profiles for a two-constructor
    pattern match. Only the semantic typed-output, duplication, and scope
    boundary obligations remain explicit premises. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_twoPatternLiteralMacroAtomArgs
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead firstConstructor secondConstructor : Atom)
    (scrutineeAtoms parameters firstArgs secondArgs : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
       .list [.list [.atom firstConstructor],
         .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
         .list (.atom macroHead :: secondArgs.map Tree.atom)]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet (scrutineeAtoms.map Tree.atom)
      [.list [.list [.atom firstConstructor],
          .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list (.atom secondConstructor :: parameters.map Tree.atom),
          .list (.atom macroHead :: secondArgs.map Tree.atom)]]
      source target environment arguments result := by
  obtain ⟨scrutineeAccepted, caseProfilesAccepted⟩ :=
    RootExpansionEvidence.atomListScrutinee_twoPatternLiteralMacroAtomArgsProfiles ruleSet
      fuel fresh input output final root matchHead macroHead firstConstructor secondConstructor
      scrutineeAtoms parameters firstArgs secondArgs templateShape matchForm dedicatedDispatch
      macroKnown macroHeadNotHole scrutineeSafe
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
    environment arguments result fuel fresh input output final root matchHead
    (scrutineeAtoms.map Tree.atom)
    (.list [.list [.atom firstConstructor],
      .list (.atom macroHead :: firstArgs.map Tree.atom)])
    [.list [.list (.atom secondConstructor :: parameters.map Tree.atom),
      .list (.atom macroHead :: secondArgs.map Tree.atom)]]
    (by simpa using templateShape) matchForm dedicatedDispatch scrutineeAccepted
    caseProfilesAccepted typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

/-- Typed dispatch for the literal macro-call case family. The profile
    acceptance flags are generated from the root copy; typed output,
    duplication, and scope evidence remain the semantic edge obligations. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_defaultLiteralMacroAtomArgs
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead : Atom) (scrutineeAtoms atoms : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
        .list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet (scrutineeAtoms.map Tree.atom)
      [.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]]
      source target environment arguments result := by
  obtain ⟨scrutineeAccepted, caseProfilesAccepted⟩ :=
    RootExpansionEvidence.atomListScrutinee_defaultLiteralMacroAtomArgsProfiles ruleSet
      fuel fresh input output final root matchHead macroHead scrutineeAtoms atoms templateShape
      matchForm dedicatedDispatch macroKnown macroHeadNotHole scrutineeSafe
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
    environment arguments result fuel fresh input output final root matchHead
    (scrutineeAtoms.map Tree.atom)
    (.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]) []
    (by simpa using templateShape) matchForm dedicatedDispatch scrutineeAccepted
    caseProfilesAccepted typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

/-- The same root-derived profile construction supports two default case rows.
    Each body is a literal macro call over atomic arguments, and the scrutinee
    is a counter-neutral flat atom list. The second case is split at the next
    symbolic fuel layer, preserving the copier's sequential counter schedule. -/
theorem RootExpansionEvidence.atomListScrutinee_twoDefaultLiteralMacroAtomArgsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead : Atom) (scrutineeAtoms firstArgs secondArgs : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
        .list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)],
        .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.list (scrutineeAtoms.map Tree.atom))).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      [.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)]]).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
            .list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)],
            .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)]]) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.list (scrutineeAtoms.map Tree.atom)) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            [.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)],
             .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)]] =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)])
              [] output substitutedHead
              matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)]) [] output
              matchForm matchNotMacro (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      cases matchFuel with
      | zero => simp [copyCasesWithMacros, operations] at casesCopy
      | succ caseFuel =>
          obtain ⟨copiedFirstBody, afterFirstBody, copiedTail, firstBodyCopy,
            tailCopy, _firstShape⟩ :=
            copyCasesWithMacros_default_parts (macroNames ruleSet) caseFuel root.origin
              afterScrutinee final root.holes []
              (.list (.atom macroHead :: firstArgs.map Tree.atom))
              [.list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)]]
              copiedCases casesCopy
          cases caseFuel with
          | zero => simp [copyCasesWithMacros, operations] at tailCopy
          | succ bodyFuel =>
              obtain ⟨copiedSecondBody, afterSecondBody, _copiedLast, secondBodyCopy,
                _lastCopy, _secondShape⟩ :=
                copyCasesWithMacros_default_parts (macroNames ruleSet) bodyFuel root.origin
                  afterFirstBody final root.holes []
                  (.list (.atom macroHead :: secondArgs.map Tree.atom)) [] copiedTail tailCopy
              have firstBodyProfile :=
                copyWithMacros_literalMacroCall_namedAtomArgs_success_implies_deepProfile
                  (macroNames ruleSet) root.holes macroHead macroKnown macroHeadNotHole
                  (bodyFuel + 1) root.origin afterScrutinee afterFirstBody firstArgs copiedFirstBody
                  firstBodyCopy
              have secondBodyProfile :=
                copyWithMacros_literalMacroCall_namedAtomArgs_success_implies_deepProfile
                  (macroNames ruleSet) root.holes macroHead macroKnown macroHeadNotHole
                  bodyFuel root.origin afterFirstBody afterSecondBody secondArgs copiedSecondBody
                  secondBodyCopy
              have casesProfile := deriveDeepDefaultCaseRows_ofBodyProfiles
                (macroNames ruleSet) root.holes
                [.list (.atom macroHead :: firstArgs.map Tree.atom),
                 .list (.atom macroHead :: secondArgs.map Tree.atom)] (by
                  intro body member
                  have bodyEq : body = .list (.atom macroHead :: firstArgs.map Tree.atom) ∨
                      body = .list (.atom macroHead :: secondArgs.map Tree.atom) := by
                    simpa using member
                  rcases bodyEq with rfl | rfl
                  · exact firstBodyProfile
                  · exact secondBodyProfile)
              exact ⟨deriveDeepProfile_atomList_ofCounterNeutral (macroNames ruleSet)
                  root.holes scrutineeAtoms scrutineeSafe,
                casesProfile⟩

/-- Typed dispatch for the two-default-case macro-call family. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_twoDefaultLiteralMacroAtomArgs
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead : Atom) (scrutineeAtoms firstArgs secondArgs : List Atom)
    (templateShape : root.template = .list
      [.atom matchHead, .list (scrutineeAtoms.map Tree.atom),
        .list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)],
        .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)]])
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet (scrutineeAtoms.map Tree.atom)
      [.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)],
       .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)]]
      source target environment arguments result := by
  obtain ⟨scrutineeAccepted, caseProfilesAccepted⟩ :=
    RootExpansionEvidence.atomListScrutinee_twoDefaultLiteralMacroAtomArgsProfiles ruleSet
      fuel fresh input output final root matchHead macroHead scrutineeAtoms firstArgs secondArgs
      templateShape matchForm dedicatedDispatch macroKnown macroHeadNotHole scrutineeSafe
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
    environment arguments result fuel fresh input output final root matchHead
    (scrutineeAtoms.map Tree.atom)
    (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)])
    [.list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)]]
    (by simpa using templateShape) matchForm dedicatedDispatch scrutineeAccepted
    caseProfilesAccepted typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

/-- Arbitrary-length default-case version of the preceding family. Every
    case body is a literal macro call with a flat atomic argument list; the
    root copy itself supplies the sequential case-scan successes. -/
theorem RootExpansionEvidence.atomListScrutinee_defaultLiteralMacroAtomArgsRowsProfiles
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead : Atom) (scrutineeAtoms firstArgs secondArgs : List Atom)
    (tailArgs : List (List Atom))
    (templateShape : root.template = .list
      (.atom matchHead :: .list (scrutineeAtoms.map Tree.atom) ::
        (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)] ::
          .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)] ::
          tailArgs.map (fun atoms =>
            Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]))))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true) :
    (deriveRecursiveMacroCopyProfileInitializerCounterEvidenceDeepWithMacroCalls
      (macroNames ruleSet) root.holes (.list (scrutineeAtoms.map Tree.atom))).isSome = true ∧
    (deriveRecursiveMacroCopyProfileCaseSourcesDeepWithMacroCalls (macroNames ruleSet)
      root.holes
      (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)] ::
        .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)] ::
        tailArgs.map (fun atoms =>
          Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]))).isSome = true := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ matchFuel =>
      have rootCopy : copyWithMacros (macroNames ruleSet) (matchFuel + 1)
          root.origin root.holes [] fresh
          (.list (.atom matchHead :: .list (scrutineeAtoms.map Tree.atom) ::
            (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)] ::
              .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)] ::
              tailArgs.map (fun atoms =>
                Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)])))) =
          some (output, final) := by
        rw [← templateShape]
        exact root.copied
      have matchParts : ∃ copiedScrutinee afterScrutinee copiedCases,
          (operations (macroNames ruleSet) matchFuel).copy root.origin root.holes [] fresh
            (.list (scrutineeAtoms.map Tree.atom)) = some (copiedScrutinee, afterScrutinee) ∧
          (operations (macroNames ruleSet) matchFuel).copyCases root.origin root.holes []
            afterScrutinee
            (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)] ::
              .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)] ::
              tailArgs.map (fun atoms =>
                Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)])) =
              some (copiedCases, final) ∧
          output = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
        cases matchHole : lookup matchHead.name root.holes with
        | some substitutedHead =>
            exact NLisp.MacroTermination.copyWithMacros_match_hole_head_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)])
              (tailArgs.map (fun atoms =>
                Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]))
              output substitutedHead matchForm matchHole rootCopy
        | none =>
            have matchNotMacro : (macroNames ruleSet).contains matchHead.name = false := by
              rcases dedicatedDispatch with notMacro | matchIsHole
              · exact notMacro
              · simp [matchHole] at matchIsHole
            exact NLisp.MacroTermination.copyWithMacros_match_cases_parts
              (macroNames ruleSet) matchFuel root.origin fresh final root.holes [] matchHead
              (scrutineeAtoms.map Tree.atom)
              (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)])
              (.list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)])
              (tailArgs.map (fun atoms =>
                Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]))
              output matchForm matchNotMacro (by simp [matchHole]) rootCopy
      rcases matchParts with ⟨_copiedScrutinee, afterScrutinee, copiedCases,
        _scrutineeCopy, casesCopy, _outputShape⟩
      have casesAccepted : copyCasesWithMacros (macroNames ruleSet) matchFuel root.origin
          root.holes [] afterScrutinee
          (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)] ::
            .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)] ::
            tailArgs.map (fun atoms =>
              Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)])) =
            some (copiedCases, final) := by
        simpa [copyCasesWithMacros] using casesCopy
      exact ⟨deriveDeepProfile_atomList_ofCounterNeutral (macroNames ruleSet)
          root.holes scrutineeAtoms scrutineeSafe,
        copyCases_defaultLiteralMacroAtomArgs_success_profiles (macroNames ruleSet) root.holes
          macroHead macroKnown macroHeadNotHole matchFuel root.origin afterScrutinee final
          (firstArgs :: secondArgs :: tailArgs) copiedCases casesAccepted⟩

/-- Typed dispatch generated for any number (at least two) of default
literal-macro-call cases in the supported atom-list family. -/
noncomputable def CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch_atomListScrutinee_defaultLiteralMacroAtomArgsRows
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead macroHead : Atom) (scrutineeAtoms firstArgs secondArgs : List Atom)
    (tailArgs : List (List Atom))
    (templateShape : root.template = .list
      (.atom matchHead :: .list (scrutineeAtoms.map Tree.atom) ::
        (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)] ::
          .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)] ::
          tailArgs.map (fun atoms =>
            Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]))))
    (matchForm : matchHead.name = "match")
    (dedicatedDispatch : (macroNames ruleSet).contains matchHead.name = false ∨
      (lookup matchHead.name root.holes).isSome = true)
    (macroKnown : (macroNames ruleSet).contains macroHead.name = true)
    (macroHeadNotHole : (lookup macroHead.name root.holes).isNone = true)
    (scrutineeSafe : CMacroCopy.counterNeutralListHead (macroNames ruleSet)
      (scrutineeAtoms.map Tree.atom) = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedProfileMatchDispatchResult ruleSet (scrutineeAtoms.map Tree.atom)
      (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)] ::
        .list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)] ::
        tailArgs.map (fun atoms =>
          Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]))
      source target environment arguments result := by
  obtain ⟨scrutineeAccepted, caseProfilesAccepted⟩ :=
    RootExpansionEvidence.atomListScrutinee_defaultLiteralMacroAtomArgsRowsProfiles ruleSet
      fuel fresh input output final root matchHead macroHead scrutineeAtoms firstArgs secondArgs
      tailArgs templateShape matchForm dedicatedDispatch macroKnown macroHeadNotHole scrutineeSafe
  exact CTypedStep.withAutoMatchTemplateOfDerivedProfiles_dispatch ruleSet source target
    environment arguments result fuel fresh input output final root matchHead
    (scrutineeAtoms.map Tree.atom)
    (.list [.list [], .list (.atom macroHead :: firstArgs.map Tree.atom)])
    (.list [.list [], .list (.atom macroHead :: secondArgs.map Tree.atom)] ::
      tailArgs.map (fun atoms =>
        Tree.list [.list [], .list (.atom macroHead :: atoms.map Tree.atom)]))
    (by simpa using templateShape) matchForm dedicatedDispatch scrutineeAccepted
    caseProfilesAccepted typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

mutual
  def classifyRecursiveMacroCopy (macros : List String) (holes : Holes)
      (tree : Tree) : Option SupportedTemplate :=
    match tree with
    | .atom atom =>
        match lookup atom.name holes with
        | some _ => some (.hole atom.name)
        | none => some (.literal atom)
    | .list (.atom head :: arguments) =>
        if macros.contains head.name && (lookup head.name holes).isNone then
          (classifyRecursiveMacroCopies macros holes arguments).map
            (fun templates => .list (.literal head :: templates))
        else do
          let templates ← classifyRecursiveMacroCopies macros holes (.atom head :: arguments)
          if CMacroCopy.counterNeutralListHead macros
              (SupportedTemplate.toTrees templates) then
            some (.list templates)
          else none
    | .list items => do
        let templates ← classifyRecursiveMacroCopies macros holes items
        if CMacroCopy.counterNeutralListHead macros (SupportedTemplate.toTrees templates) then
          some (.list templates)
        else none
  termination_by recursiveMacroTreeMeasure tree
  decreasing_by
    all_goals simp_wf
    all_goals simp [recursiveMacroTreeMeasure, recursiveMacroTreesMeasure]
    all_goals omega
  def classifyRecursiveMacroCopies (macros : List String) (holes : Holes)
      (trees : List Tree) : Option (List SupportedTemplate) :=
    match trees with
    | [] => some []
    | head :: tail => do
        let headTemplate ← classifyRecursiveMacroCopy macros holes head
        let tailTemplates ← classifyRecursiveMacroCopies macros holes tail
        some (headTemplate :: tailTemplates)
  termination_by recursiveMacroTreesMeasure trees
  decreasing_by
    all_goals simp_wf
    · rw [recursiveMacroTreesMeasure_cons]
      omega
    · rw [recursiveMacroTreesMeasure_cons]
      omega
end

theorem classifyRecursiveMacroCopy_of_macroCall
    (macros : List String) (holes : Holes) (head : Atom)
    (arguments : List Tree) (templates : List SupportedTemplate)
    (known : macros.contains head.name = true)
    (headNotHole : (lookup head.name holes).isNone = true)
    (argumentsClassified :
      classifyRecursiveMacroCopies macros holes arguments = some templates) :
    classifyRecursiveMacroCopy macros holes (.list (.atom head :: arguments)) =
      some (.list (.literal head :: templates)) := by
  simp [classifyRecursiveMacroCopy, known, headNotHole, argumentsClassified]

theorem classifyRecursiveMacroCopy_addDup
    (macros : List String) (holes : Holes) (captured : Tree)
    (plusNotMacro : macros.contains "+" = false)
    (plusNotHole : lookup "+" holes = none)
    (xIsHole : lookup "x" holes = some captured) :
    classifyRecursiveMacroCopy macros holes (SupportedTemplate.toTree (.addDup "x")) =
      some (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]) := by
  simp [classifyRecursiveMacroCopy, classifyRecursiveMacroCopies,
    SupportedTemplate.toTree, SupportedTemplate.toTrees, CMacroCopy.counterNeutralListHead,
    CMacroCopy.lookup, lookup, plusNotMacro, plusNotHole, xIsHole] <;> decide

theorem counterNeutralListHead_false_of_macroHead
    (macros : List String) (head : Atom) (tail : List Tree)
    (known : macros.contains head.name = true) :
    CMacroCopy.counterNeutralListHead macros (.atom head :: tail) = false := by
  simp [CMacroCopy.counterNeutralListHead, known]

theorem classifyRecursiveMacroCopy_macroCall_guard
    (macros : List String) (holes : Holes) (head : Atom)
    (known : macros.contains head.name = true)
    (headNotHole : (lookup head.name holes).isNone = true) :
    (macros.contains head.name && (lookup head.name holes).isNone) = true := by
  simp [known, headNotHole]

/- Executable structural classifier for raw templates. Atoms that resolve in
    the matched hole environment become holes; other atoms are copied literally.
    Lists are accepted only when their C dispatch is counter-neutral. -/
mutual
def classifySupportedTemplate (macros : List String) (holes : Holes)
    (tree : Tree) : Option SupportedTemplate :=
  match tree with
  | .atom atom =>
      match lookup atom.name holes with
      | some _ => some (.hole atom.name)
      | none => some (.literal atom)
  | .list items => do
      let templates ← classifySupportedTemplates macros holes items
      if CMacroCopy.counterNeutralListHead macros (SupportedTemplate.toTrees templates) then
        some (.list templates)
      else none
termination_by sizeOf tree
decreasing_by all_goals simp_wf; omega

def classifySupportedTemplates (macros : List String) (holes : Holes)
    (trees : List Tree) : Option (List SupportedTemplate) :=
  match trees with
  | [] => some []
  | head :: tail => do
      let headTemplate ← classifySupportedTemplate macros holes head
      let tailTemplates ← classifySupportedTemplates macros holes tail
      some (headTemplate :: tailTemplates)
termination_by sizeOf trees
decreasing_by all_goals simp_wf; omega
end

theorem classifySupportedTemplate_sound (macros : List String) (holes : Holes)
    (raw : Tree) (template : SupportedTemplate)
    (accepted : classifySupportedTemplate macros holes raw = some template) :
    SupportedTemplate.shapeCorresponds template raw ∧
      SupportedTemplateCopyEvidence macros holes template := by
  refine Tree.rec
    (motive_1 := fun raw => ∀ template,
      classifySupportedTemplate macros holes raw = some template →
        SupportedTemplate.shapeCorresponds template raw ∧
          SupportedTemplateCopyEvidence macros holes template)
    (motive_2 := fun rawTrees => ∀ templates,
      classifySupportedTemplates macros holes rawTrees = some templates →
        SupportedTemplate.shapeCorrespondsTrees templates rawTrees ∧
          ∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item)
    (fun atom template accepted => by
      cases lookupEvidence : lookup atom.name holes with
      | some captured =>
          have templateEq : .hole atom.name = template := by
            simpa [classifySupportedTemplate, lookupEvidence] using accepted
          subst template
          exact ⟨by simp [SupportedTemplate.shapeCorresponds],
            .hole atom.name captured lookupEvidence⟩
      | none =>
          have templateEq : .literal atom = template := by
            simpa [classifySupportedTemplate, lookupEvidence] using accepted
          subst template
          exact ⟨by simp [SupportedTemplate.shapeCorresponds],
            .literal atom (by simp [lookupEvidence])⟩)
    (fun items childrenIH template accepted => by
      cases classified : classifySupportedTemplates macros holes items with
      | none => simp [classifySupportedTemplate, classified] at accepted
      | some templates =>
          cases safe : CMacroCopy.counterNeutralListHead macros
              (SupportedTemplate.toTrees templates) with
          | false => simp [classifySupportedTemplate, classified, safe] at accepted
          | true =>
              have templateEq : .list templates = template := by
                simpa [classifySupportedTemplate, classified, safe] using accepted
              subst template
              obtain ⟨childrenShape, childrenEvidence⟩ := childrenIH templates classified
              exact ⟨by simpa [SupportedTemplate.shapeCorresponds] using childrenShape,
                .list templates safe childrenEvidence⟩)
    (by
      intro templates accepted
      simp [classifySupportedTemplates] at accepted
      cases accepted
      exact ⟨by simp [SupportedTemplate.shapeCorrespondsTrees],
        by intro item member; simp at member⟩)
    (fun head tail headIH tailIH templates accepted => by
      cases headResult : classifySupportedTemplate macros holes head with
      | none => simp [classifySupportedTemplates, headResult] at accepted
      | some headTemplate =>
          cases tailResult : classifySupportedTemplates macros holes tail with
          | none => simp [classifySupportedTemplates, headResult, tailResult] at accepted
          | some tailTemplates =>
              have templatesEq : headTemplate :: tailTemplates = templates := by
                simpa [classifySupportedTemplates, headResult, tailResult] using accepted
              subst templates
              obtain ⟨headShape, headEvidence⟩ := headIH headTemplate headResult
              obtain ⟨tailShape, tailEvidence⟩ := tailIH tailTemplates tailResult
              rw [SupportedTemplate.shapeCorrespondsTrees.eq_2]
              refine ⟨⟨headShape, tailShape⟩, ?_⟩
              intro item member
              simp only [List.mem_cons] at member
              rcases member with same | member
              · cases same
                exact headEvidence
              · exact tailEvidence item member)
    raw template accepted

theorem classifySupportedTemplate_addDup
    (macros : List String) (captured : Tree)
    (plusNotMacro : macros.contains "+" = false)
    (plusNotHole : (lookup "+" [("x", captured)]).isNone = true) :
    classifySupportedTemplate macros [("x", captured)]
      (SupportedTemplate.toTree (.addDup "x")) =
      some (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]) := by
  have plusLookup : lookup "+" [("x", captured)] = none := by
    cases h : lookup "+" [("x", captured)] with
    | none => exact h
    | some value => simp [h] at plusNotHole
  have plusNeX : "+" ≠ "x" := by decide
  simp [classifySupportedTemplate, classifySupportedTemplates, SupportedTemplate.toTree,
    SupportedTemplate.toTrees, CMacroCopy.counterNeutralListHead, lookup,
    plusNotMacro, plusLookup, plusNeX] <;> decide

/-- Raw-tree conditions that let a matcher result be classified without a
    caller choosing a supported template by hand. -/
theorem supportedTemplateCopySpec_literal_of_evidence
    (macros : List String) (holes : Holes) (atom : Atom)
    (evidence : SupportedTemplateCopyEvidence macros holes (.literal atom)) :
    SupportedTemplateCopySpecEmptyRenames macros holes (.literal atom) := by
  cases evidence with
  | literal _ notHole =>
      exact supportedTemplateCopySpec_literal macros holes atom notHole

theorem supportedTemplateCopySpec_hole_of_evidence
    (macros : List String) (holes : Holes) (name : String)
    (evidence : SupportedTemplateCopyEvidence macros holes (.hole name)) :
    SupportedTemplateCopySpecEmptyRenames macros holes (.hole name) := by
  cases evidence with
  | hole _ captured lookupHole =>
      exact supportedTemplateCopySpec_hole macros holes name captured lookupHole

theorem copyWithMacros_literal_shapeCorresponds
    (macros : List String) (fuel origin : Nat) (holes : Holes) (fresh : Nat)
    (atom candidate : Atom)
    (shape : SupportedTemplate.shapeCorresponds (.literal atom) (.atom candidate))
    (notHole : (lookup candidate.name holes).isNone = true) :
    copyWithMacros macros (fuel + 1) origin holes [] fresh (.atom candidate) =
      some (.atom { atom with origin := some origin }, fresh) := by
  simp only [SupportedTemplate.shapeCorresponds] at shape
  rcases shape with ⟨sameName, sameToken⟩
  have copied := copyWithMacros_literal_fuel macros fuel origin holes fresh candidate
    notHole
  rw [copied]
  cases atom with
  | mk name atomOrigin token =>
      cases candidate with
      | mk candidateName candidateOrigin candidateToken =>
          simp_all

theorem copyWithMacros_hole_shapeCorresponds
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (name : String) (candidate : Atom) (captured : Tree)
    (shape : SupportedTemplate.shapeCorresponds (.hole name) (.atom candidate))
    (lookupHole : lookup name holes = some captured) :
    copyWithMacros macros (fuel + 1) origin holes [] fresh (.atom candidate) =
      some (captured, fresh) := by
  simp only [SupportedTemplate.shapeCorresponds] at shape
  simp [copyWithMacros, operations, lookup, shape, lookupHole]

theorem copyWithMacros_hole_shapeCorresponds_renames
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (name : String) (candidate : Atom) (captured : Tree)
    (shape : SupportedTemplate.shapeCorresponds (.hole name) (.atom candidate))
    (lookupHole : lookup name holes = some captured)
    (notRenamed : lookup candidate.name renames = none) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh (.atom candidate) =
      some (captured, fresh) := by
  simp only [SupportedTemplate.shapeCorresponds] at shape
  rcases shape with sameName
  subst name
  simp [copyWithMacros, operations, lookup, lookupHole, notRenamed]

theorem copyManyWithMacros_leafShape_corresponds
    (macros : List String) (origin : Nat) (holes : Holes) (fresh : Nat)
    (templates : List SupportedTemplate) (rawTrees : List Tree)
    (fuel : Nat) (enoughFuel : templates.length + 1 ≤ fuel)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates rawTrees)
    (leafEvidence : ∀ item ∈ templates,
      (∃ atom, item = .literal atom ∧ macros.contains atom.name = false ∧
        (lookup atom.name holes).isNone = true) ∨
      (∃ name, item = .hole name ∧ ∃ captured, lookup name holes = some captured)) :
    ∀ copied final,
      copyManyWithMacros macros fuel origin holes [] fresh rawTrees =
        some (copied, final) → supportedCopies holes origin templates = some copied := by
  induction templates generalizing rawTrees fresh fuel with
  | nil =>
      intro copied final accepted
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases rawTrees with
          | nil =>
              simp [copyManyWithMacros, operations] at accepted
              rcases accepted with ⟨rfl, rfl⟩
              rfl
          | cons head tail =>
              simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
  | cons head rest ih =>
      cases rawTrees with
      | nil => simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
      | cons rawHead rawTail =>
          simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
          rcases shape with ⟨headShape, tailShape⟩
          intro copied final accepted
          cases fuel with
          | zero => omega
          | succ fuel =>
              have enoughFuel' : rest.length + 2 ≤ fuel + 1 := by
                simpa [List.length] using enoughFuel
              have tailBound : rest.length + 1 ≤ fuel := by omega
              obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, outputShape⟩ :=
                copyManyWithMacros_cons_parts_succ macros fuel origin holes [] fresh
                  rawHead rawTail copied final (by simpa using accepted)
              cases fuel with
              | zero => omega
              | succ childFuel =>
                  have headCopy' : copyWithMacros macros (childFuel + 1) origin holes [] fresh
                      rawHead = some (copiedHead, middle) := by
                    simpa [copyWithMacros] using headCopy
                  have tailCopy' : copyManyWithMacros macros (childFuel + 1) origin holes []
                      middle rawTail = some (copiedTail, final) := by
                    simpa [copyManyWithMacros] using tailCopy
                  have headSupported : supportedCopy holes origin head = some copiedHead := by
                    rcases leafEvidence head (by simp) with
                      ⟨atom, headEq, notMacro, notHole⟩ |
                        ⟨name, headEq, captured, lookupHole⟩
                    · cases headEq
                      cases rawHead with
                      | atom candidate =>
                          simp only [SupportedTemplate.shapeCorresponds] at headShape
                          have rawShape : SupportedTemplate.shapeCorresponds
                              (.literal atom) (.atom candidate) := by
                            simpa [SupportedTemplate.shapeCorresponds] using headShape
                          have copiedRaw := copyWithMacros_literal_shapeCorresponds macros
                            childFuel origin holes fresh atom candidate rawShape
                            (by simpa [headShape.1] using notHole)
                          rw [copiedRaw] at headCopy'
                          cases headCopy'
                          simp [supportedCopy, headShape.1, headShape.2]
                      | list items => simp [SupportedTemplate.shapeCorresponds] at headShape
                    · cases headEq
                      cases rawHead with
                      | atom candidate =>
                          simp only [SupportedTemplate.shapeCorresponds] at headShape
                          have rawShape : SupportedTemplate.shapeCorresponds
                              (.hole name) (.atom candidate) := by
                            simpa [SupportedTemplate.shapeCorresponds] using headShape
                          have copiedRaw := copyWithMacros_hole_shapeCorresponds macros
                            childFuel origin fresh holes name candidate captured rawShape
                            lookupHole
                          rw [copiedRaw] at headCopy'
                          cases headCopy'
                          simp [supportedCopy, lookupHole]
                      | list items => simp [SupportedTemplate.shapeCorresponds] at headShape
                  have tailSupported := ih (rawTrees := rawTail) (fresh := middle)
                    (fuel := childFuel + 1) (by omega) tailShape
                    (fun item member => leafEvidence item (by simp [member]))
                    copiedTail final tailCopy'
                  rw [outputShape]
                  simp [supportedCopies, headSupported, tailSupported]

theorem templateListCertificateSucc_of_leafEvidence
    (macros : List String) (origin : Nat) (holes : Holes) (fresh : Nat)
    (templates : List SupportedTemplate)
    (leafOnly : ∀ item ∈ templates,
      (∃ atom, item = .literal atom ∧ macros.contains atom.name = false ∧
        (lookup atom.name holes).isNone = true) ∨
      (∃ name, item = .hole name ∧ ∃ captured, lookup name holes = some captured)) :
    TemplateListCertificateSucc macros 1 origin holes [] fresh templates := by
  apply templateListCertificateSucc_of_specs
  intro item member fuel nextFresh
  rcases leafOnly item member with
    ⟨atom, rfl, notMacro, notHole⟩ | ⟨name, rfl, captured, lookupHole⟩
  · exact supportedTemplateCopySpec_literal macros holes atom notHole
      fuel origin nextFresh
  · exact supportedTemplateCopySpec_hole macros holes name captured lookupHole
      fuel origin nextFresh

theorem templateListCertificate_of_leafEvidence
    (macros : List String) (origin : Nat) (holes : Holes) (fresh : Nat)
    (templates : List SupportedTemplate)
    (leafOnly : ∀ item ∈ templates,
      (∃ atom, item = .literal atom ∧ macros.contains atom.name = false ∧
        (lookup atom.name holes).isNone = true) ∨
      (∃ name, item = .hole name ∧ ∃ captured, lookup name holes = some captured)) :
    TemplateListCertificate macros (templates.length + 1) origin holes [] fresh templates := by
  have certificate := templateListCertificateSucc_of_leafEvidence
    macros origin holes fresh templates leafOnly
  have converted := templateListCertificate_of_succCertificate macros 1 origin holes []
    fresh templates certificate
  simpa [Nat.add_comm] using converted

theorem templateListCertificate_of_literalEvidence
    (macros : List String) (origin : Nat) (holes : Holes) (fresh : Nat)
    (templates : List SupportedTemplate)
    (allLiteral : ∀ item ∈ templates, ∃ atom, item = .literal atom ∧
      macros.contains atom.name = false ∧ (lookup atom.name holes).isNone = true) :
    TemplateListCertificate macros (templates.length + 1) origin holes [] fresh templates := by
  apply templateListCertificate_of_leafEvidence
  intro item member
  rcases allLiteral item member with ⟨atom, rfl, notMacro, notHole⟩
  exact Or.inl ⟨atom, rfl, notMacro, notHole⟩

theorem matchRule_to_leafTemplateCertificateSucc
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (macros : List String) (origin fresh : Nat)
    (templates : List SupportedTemplate)
    (shape : SupportedTemplate.shapeCorresponds (.list templates) template)
    (leafEvidence : ∀ item ∈ templates,
      (∃ atom, item = .literal atom ∧ macros.contains atom.name = false ∧
        (lookup atom.name holes).isNone = true) ∨
      (∃ name, item = .hole name ∧ ∃ captured, lookup name holes = some captured)) :
    TemplateListCertificateSucc macros 1 origin holes [] fresh templates := by
  exact templateListCertificateSucc_of_leafEvidence macros origin holes fresh templates
    leafEvidence

theorem matchRule_to_leafTemplateCertificate
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (macros : List String) (origin fresh : Nat)
    (templates : List SupportedTemplate)
    (shape : SupportedTemplate.shapeCorresponds (.list templates) template)
    (leafEvidence : ∀ item ∈ templates,
      (∃ atom, item = .literal atom ∧ macros.contains atom.name = false ∧
        (lookup atom.name holes).isNone = true) ∨
      (∃ name, item = .hole name ∧ ∃ captured, lookup name holes = some captured)) :
    TemplateListCertificate macros (templates.length + 1) origin holes [] fresh templates := by
  have successorCertificate := matchRule_to_leafTemplateCertificateSucc rule input holes
    template matched macros origin fresh templates shape leafEvidence
  have converted := templateListCertificate_of_succCertificate macros 1 origin holes []
    fresh templates successorCertificate
  simpa [Nat.add_comm] using converted

theorem templateCopyCorresponds_list_of_copyMany_decomposition
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (items : List SupportedTemplate)
    (decompose : ∀ (copied : Tree) (final : Nat),
      copyWithMacros macros (fuel + 1) origin holes renames fresh
          (.list (SupportedTemplate.toTrees items)) = some (copied, final) →
      ∃ trees,
        copyManyWithMacros macros fuel origin holes renames fresh
            (SupportedTemplate.toTrees items) = some (trees, final) ∧
        copied = .list trees)
    (itemsSpec : TemplateCopiesCorresponds macros fuel origin holes renames
      fresh items) :
    TemplateCopyCorresponds macros (fuel + 1) origin holes renames fresh
      (.list items) := by
  intro copied final accepted
  simp only [SupportedTemplate.toTree] at accepted
  obtain ⟨trees, copyAccepted, outputShape⟩ := decompose copied final accepted
  have corresponds := itemsSpec trees final copyAccepted
  rw [outputShape]
  simpa [supportedCopy] using corresponds

theorem copyWithMacros_neutral_list_decomposition
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (items : List Tree)
    (headSafe : CMacroCopy.counterNeutralListHead macros items = true)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list items) = some (copied, final)) :
    ∃ copiedItems,
      copyManyWithMacros macros fuel origin holes renames fresh items =
        some (copiedItems, final) ∧ copied = .list copiedItems := by
  change (operations macros (fuel + 1)).copy origin holes renames fresh
      (.list items) = some (copied, final) at accepted
  rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh items headSafe]
    at accepted
  generalize manyRun : (operations macros fuel).copyMany origin holes renames fresh items =
    manyOption at accepted
  cases manyOption with
  | none => simp [manyRun] at accepted
  | some result =>
      rcases result with ⟨copiedItems, copiedFinal⟩
      have acceptedMany :
          copyManyWithMacros macros fuel origin holes renames fresh items =
            some (copiedItems, copiedFinal) := by
        change (operations macros fuel).copyMany origin holes renames fresh items = _
        exact manyRun
      simp [manyRun] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      exact ⟨copiedItems, acceptedMany, rfl⟩

theorem counterNeutralListHead_of_shapeCorresponds
    (macros : List String) (templates : List SupportedTemplate) (rawTrees : List Tree)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates rawTrees)
    (safe : CMacroCopy.counterNeutralListHead macros (SupportedTemplate.toTrees templates) = true) :
    CMacroCopy.counterNeutralListHead macros rawTrees = true := by
  cases templates with
  | nil =>
      cases rawTrees with
      | nil => simp [CMacroCopy.counterNeutralListHead]
      | cons head tail => simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
  | cons head tail =>
      cases rawTrees with
      | nil => simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
      | cons rawHead rawTail =>
          simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
          have headShape := shape.1
          cases head with
          | literal atom =>
              cases rawHead with
              | atom candidate =>
                  simp only [SupportedTemplate.shapeCorresponds] at headShape
                  simpa [SupportedTemplate.toTrees, SupportedTemplate.toTree,
                    CMacroCopy.counterNeutralListHead,
                    headShape.1] using safe
              | list items => simp [SupportedTemplate.shapeCorresponds] at headShape
          | hole name =>
              cases rawHead with
              | atom candidate =>
                  simp only [SupportedTemplate.shapeCorresponds] at headShape
                  simpa [SupportedTemplate.toTrees, SupportedTemplate.toTree,
                    CMacroCopy.counterNeutralListHead,
                    headShape] using safe
              | list items => simp [SupportedTemplate.shapeCorresponds] at headShape
          | list items =>
              cases rawHead with
              | atom candidate => simp [SupportedTemplate.shapeCorresponds] at headShape
              | list items => simp [CMacroCopy.counterNeutralListHead]
          | addDup name =>
              cases rawHead with
              | atom candidate => simp [SupportedTemplate.shapeCorresponds] at headShape
              | list items => simp [CMacroCopy.counterNeutralListHead]

theorem counterNeutralListHead_macroGuard_false_of_evidence
    (macros : List String) (holes : Holes) (items : List Tree)
    (templates : List SupportedTemplate)
    (headSafe : CMacroCopy.counterNeutralListHead macros
      (SupportedTemplate.toTrees templates) = true)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates items)
    :
    ∀ head tail,
      items = .atom head :: tail →
      macros.contains head.name = false := by
  intro head tail rawEq
  have rawSafe := counterNeutralListHead_of_shapeCorresponds macros templates items shape headSafe
  rw [rawEq] at rawSafe
  simp [CMacroCopy.counterNeutralListHead] at rawSafe
  exact rawSafe.1.1.1

theorem counterNeutralListHead_dispatchGuard_false_of_evidence
    (macros : List String) (holes : Holes) (items : List Tree)
    (templates : List SupportedTemplate)
    (headSafe : CMacroCopy.counterNeutralListHead macros
      (SupportedTemplate.toTrees templates) = true)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates items)
    (head : Atom) (tail : List Tree) (rawEq : items = .atom head :: tail) :
    (macros.contains head.name && (lookup head.name holes).isNone) = false := by
  have knownFalse := counterNeutralListHead_macroGuard_false_of_evidence
    macros holes items templates headSafe shape head (tail := tail) rawEq
  simp [knownFalse]

theorem classifyRecursiveMacroCopy_neutralList_of_children
    (macros : List String) (holes : Holes) (items : List Tree)
    (templates : List SupportedTemplate)
    (childrenClassified :
      classifyRecursiveMacroCopies macros holes items = some templates)
    (childrenEvidence : RecursiveMacroCopyListEvidence macros holes items templates)
    (headSafe : CMacroCopy.counterNeutralListHead macros
      (SupportedTemplate.toTrees templates) = true) :
    classifyRecursiveMacroCopy macros holes (.list items) = some (.list templates) ∧
      RecursiveMacroCopyEvidence macros holes (.list items) (.list templates) := by
  have shape := RecursiveMacroCopyListEvidence.shapeCorresponds
    macros holes items templates childrenEvidence
  cases items with
  | nil =>
      cases templates with
      | nil =>
          constructor
          · simpa [classifyRecursiveMacroCopy, classifyRecursiveMacroCopies,
              SupportedTemplate.toTrees, CMacroCopy.counterNeutralListHead] using headSafe
          · exact .neutralList [] [] headSafe (by trivial) childrenEvidence
      | cons head tail => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
  | cons head tail =>
      cases head with
      | atom atom =>
          have guardFalse := counterNeutralListHead_dispatchGuard_false_of_evidence
            macros holes (.atom atom :: tail) templates headSafe shape atom tail rfl
          constructor
          · simpa [classifyRecursiveMacroCopy, guardFalse, childrenClassified] using headSafe
          · exact .neutralList _ _ headSafe shape childrenEvidence
      | list nested =>
          constructor
          · simpa [classifyRecursiveMacroCopy, childrenClassified] using headSafe
          · exact .neutralList _ _ headSafe shape childrenEvidence

theorem classifyRecursiveMacroCopy_macroCall_of_children
    (macros : List String) (holes : Holes) (head : Atom)
    (arguments : List Tree) (templates : List SupportedTemplate)
    (known : macros.contains head.name = true)
    (headNotHole : (lookup head.name holes).isNone = true)
    (argumentsClassified :
      classifyRecursiveMacroCopies macros holes arguments = some templates)
    (argumentsEvidence :
      RecursiveMacroCopyListEvidence macros holes arguments templates) :
    classifyRecursiveMacroCopy macros holes (.list (.atom head :: arguments)) =
        some (.list (.literal head :: templates)) ∧
      RecursiveMacroCopyEvidence macros holes
        (.list (.atom head :: arguments)) (.list (.literal head :: templates)) := by
  constructor
  · exact classifyRecursiveMacroCopy_of_macroCall macros holes head arguments templates
      known headNotHole argumentsClassified
  · have shape : SupportedTemplate.shapeCorrespondsTrees
        (.literal head :: templates) (.atom head :: arguments) := by
      simp only [SupportedTemplate.shapeCorrespondsTrees]
      exact ⟨by simp [SupportedTemplate.shapeCorresponds],
        RecursiveMacroCopyListEvidence.shapeCorresponds
          macros holes arguments templates argumentsEvidence⟩
    exact .macroCall head arguments templates known headNotHole shape argumentsEvidence

theorem classifyRecursiveMacroCopy_atom_sound
    (macros : List String) (holes : Holes) (atom : Atom)
    (template : SupportedTemplate)
    (accepted : classifyRecursiveMacroCopy macros holes (.atom atom) = some template) :
    SupportedTemplate.shapeCorresponds template (.atom atom) ∧
      RecursiveMacroCopyEvidence macros holes (.atom atom) template := by
  cases lookupEvidence : lookup atom.name holes with
  | none =>
    have templateEq : .literal atom = template := by
      simpa [classifyRecursiveMacroCopy, lookupEvidence] using accepted
    subst template
    exact ⟨by simp [SupportedTemplate.shapeCorresponds],
      .literal atom (by simp [lookupEvidence])⟩
  | some captured =>
    have templateEq : .hole atom.name = template := by
      simpa [classifyRecursiveMacroCopy, lookupEvidence] using accepted
    subst template
    exact ⟨by simp [SupportedTemplate.shapeCorresponds],
      .hole atom captured lookupEvidence⟩

mutual
  theorem classifyRecursiveMacroCopy_recursiveEvidence
      (macros : List String) (holes : Holes) (raw : Tree)
      (template : SupportedTemplate)
      (accepted : classifyRecursiveMacroCopy macros holes raw = some template) :
      RecursiveMacroCopyEvidence macros holes raw template := by
    cases raw with
    | atom atom =>
        exact (classifyRecursiveMacroCopy_atom_sound macros holes atom template accepted).2
    | list items =>
        cases items with
        | nil =>
            cases safe : CMacroCopy.counterNeutralListHead macros [] with
            | false => simp [CMacroCopy.counterNeutralListHead] at safe
            | true =>
                cases template with
                | literal atom => simp [classifyRecursiveMacroCopy, safe] at accepted
                | hole name => simp [classifyRecursiveMacroCopy, safe] at accepted
                | addDup name => simp [classifyRecursiveMacroCopy, safe] at accepted
                | list templates =>
                    simp [classifyRecursiveMacroCopy, safe] at accepted
                    rcases accepted with ⟨childrenAccepted, _safeAccepted⟩
                    simp [classifyRecursiveMacroCopies] at childrenAccepted
                    cases childrenAccepted
                    exact .neutralList [] [] safe
                      (by simp [SupportedTemplate.shapeCorrespondsTrees]) .nil
        | cons head tail =>
            cases head with
            | atom atom =>
                cases macroGuard :
                    (macros.contains atom.name &&
                      (lookup atom.name holes).isNone) with
                | true =>
                    have known : macros.contains atom.name = true := by
                      cases hm : macros.contains atom.name <;>
                        cases hl : (lookup atom.name holes).isNone <;>
                        simp_all [macroGuard]
                    have headNotHole : (lookup atom.name holes).isNone = true := by
                      cases hm : macros.contains atom.name <;>
                        cases hl : (lookup atom.name holes).isNone <;>
                        simp_all [macroGuard]
                    cases argsClassified : classifyRecursiveMacroCopies macros holes tail with
                    | none => simp [classifyRecursiveMacroCopy, macroGuard,
                        argsClassified] at accepted
                    | some templates =>
                        cases template with
                        | literal atom' => simp [classifyRecursiveMacroCopy,
                            macroGuard, argsClassified] at accepted
                        | hole name => simp [classifyRecursiveMacroCopy,
                            macroGuard, argsClassified] at accepted
                        | addDup name => simp [classifyRecursiveMacroCopy,
                            macroGuard, argsClassified] at accepted
                        | list actual =>
                            have templatesEq : .literal atom :: templates = actual := by
                              simpa [classifyRecursiveMacroCopy, macroGuard,
                                argsClassified] using accepted
                            cases templatesEq
                            have argsEvidence := classifyRecursiveMacroCopies_recursiveEvidence
                              macros holes tail templates argsClassified
                            have shape : SupportedTemplate.shapeCorrespondsTrees
                                (.literal atom :: templates) (.atom atom :: tail) := by
                              simp only [SupportedTemplate.shapeCorrespondsTrees]
                              exact ⟨by simp [SupportedTemplate.shapeCorresponds],
                                RecursiveMacroCopyListEvidence.shapeCorresponds
                                  macros holes tail templates argsEvidence⟩
                            exact .macroCall atom tail templates known headNotHole
                              shape argsEvidence
                | false =>
                    cases childrenClassified : classifyRecursiveMacroCopies macros holes
                        (.atom atom :: tail) with
                    | none => simp [classifyRecursiveMacroCopy, macroGuard,
                        childrenClassified] at accepted
                    | some templates =>
                        cases safe : CMacroCopy.counterNeutralListHead macros
                            (SupportedTemplate.toTrees templates) with
                        | false => simp [classifyRecursiveMacroCopy, macroGuard,
                            childrenClassified, safe] at accepted
                        | true =>
                            cases template with
                            | literal atom' => simp [classifyRecursiveMacroCopy,
                                macroGuard, childrenClassified, safe] at accepted
                            | hole name => simp [classifyRecursiveMacroCopy,
                                macroGuard, childrenClassified, safe] at accepted
                            | addDup name => simp [classifyRecursiveMacroCopy,
                                macroGuard, childrenClassified, safe] at accepted
                            | list actual =>
                                have templatesEq : templates = actual := by
                                  simpa [classifyRecursiveMacroCopy, macroGuard,
                                    childrenClassified, safe] using accepted
                                cases templatesEq
                                have childrenEvidence :=
                                  classifyRecursiveMacroCopies_recursiveEvidence macros holes
                                    (.atom atom :: tail) templates childrenClassified
                                have shape := RecursiveMacroCopyListEvidence.shapeCorresponds
                                  macros holes (.atom atom :: tail) templates childrenEvidence
                                exact .neutralList _ _ safe shape childrenEvidence
            | list nested =>
                cases childrenClassified : classifyRecursiveMacroCopies macros holes
                    (.list nested :: tail) with
                | none => simp [classifyRecursiveMacroCopy, childrenClassified] at accepted
                | some templates =>
                    cases safe : CMacroCopy.counterNeutralListHead macros
                        (SupportedTemplate.toTrees templates) with
                    | false => simp [classifyRecursiveMacroCopy, childrenClassified,
                        safe] at accepted
                    | true =>
                        cases template with
                        | literal atom => simp [classifyRecursiveMacroCopy,
                            childrenClassified, safe] at accepted
                        | hole name => simp [classifyRecursiveMacroCopy,
                            childrenClassified, safe] at accepted
                        | addDup name => simp [classifyRecursiveMacroCopy,
                            childrenClassified, safe] at accepted
                        | list actual =>
                            have templatesEq : templates = actual := by
                              simpa [classifyRecursiveMacroCopy, childrenClassified,
                                safe] using accepted
                            cases templatesEq
                            have childrenEvidence :=
                              classifyRecursiveMacroCopies_recursiveEvidence macros holes
                                (.list nested :: tail) templates childrenClassified
                            have shape := RecursiveMacroCopyListEvidence.shapeCorresponds
                              macros holes (.list nested :: tail) templates childrenEvidence
                            exact .neutralList _ _ safe shape childrenEvidence
  termination_by recursiveMacroTreeMeasure raw
  decreasing_by
    all_goals simp_wf
    all_goals subst_vars
    all_goals simp only [recursiveMacroTreeMeasure_list,
      recursiveMacroTreesMeasure_cons]
    all_goals omega

  theorem classifyRecursiveMacroCopies_recursiveEvidence
      (macros : List String) (holes : Holes) (raw : List Tree)
      (templates : List SupportedTemplate)
      (accepted : classifyRecursiveMacroCopies macros holes raw = some templates) :
      RecursiveMacroCopyListEvidence macros holes raw templates := by
    cases raw with
    | nil =>
        cases templates with
        | nil => exact .nil
        | cons head tail => simp [classifyRecursiveMacroCopies] at accepted
    | cons head tail =>
        simp only [classifyRecursiveMacroCopies] at accepted
        cases headClassified : classifyRecursiveMacroCopy macros holes head with
        | none => simp [headClassified] at accepted
        | some headTemplate =>
            cases tailClassified : classifyRecursiveMacroCopies macros holes tail with
            | none => simp [headClassified, tailClassified] at accepted
            | some tailTemplates =>
                cases templates with
                | nil => simp [headClassified, tailClassified] at accepted
                | cons templateHead templateTail =>
                    have acceptedParts : headTemplate = templateHead ∧
                        tailTemplates = templateTail := by
                      simpa [headClassified, tailClassified] using accepted
                    rcases acceptedParts with ⟨rfl, rfl⟩
                    have headEvidence := classifyRecursiveMacroCopy_recursiveEvidence
                      macros holes head headTemplate headClassified
                    have tailEvidence := classifyRecursiveMacroCopies_recursiveEvidence
                      macros holes tail tailTemplates tailClassified
                    have shape : SupportedTemplate.shapeCorrespondsTrees
                        (headTemplate :: tailTemplates) (head :: tail) := by
                      simp only [SupportedTemplate.shapeCorrespondsTrees]
                      exact ⟨RecursiveMacroCopyEvidence.shapeCorresponds macros holes head
                        headTemplate headEvidence, RecursiveMacroCopyListEvidence.shapeCorresponds
                        macros holes tail tailTemplates tailEvidence⟩
                    exact .cons head headTemplate tail tailTemplates shape
                      headEvidence tailEvidence
  termination_by recursiveMacroTreesMeasure raw
  decreasing_by
    all_goals simp_wf
    all_goals subst_vars
    all_goals simp only [recursiveMacroTreeMeasure_list,
      recursiveMacroTreesMeasure_cons]
    all_goals omega
end


mutual
  theorem RecursiveMacroCopyEvidence.classifies
      (macros : List String) (holes : Holes) (raw : Tree)
      (template : SupportedTemplate)
      (evidence : RecursiveMacroCopyEvidence macros holes raw template) :
      classifyRecursiveMacroCopy macros holes raw = some template := by
    cases evidence with
    | literal atom notHole =>
        cases lookupEvidence : lookup atom.name holes with
        | some captured => simp [lookupEvidence] at notHole
        | none => simp [classifyRecursiveMacroCopy, lookupEvidence]
    | hole atom captured lookupHole =>
        simp [classifyRecursiveMacroCopy, lookupHole]
    | neutralList items templates headSafe shape children =>
        have childrenClassifies := RecursiveMacroCopyListEvidence.classifies
          macros holes items templates children
        cases items with
        | nil =>
            simpa [classifyRecursiveMacroCopy, classifyRecursiveMacroCopies,
              childrenClassifies, CMacroCopy.counterNeutralListHead] using headSafe
        | cons head tail =>
            cases head with
            | atom atom =>
                have guardFalse := counterNeutralListHead_dispatchGuard_false_of_evidence
                  macros holes (.atom atom :: tail) templates headSafe shape atom tail rfl
                simpa [classifyRecursiveMacroCopy, guardFalse, childrenClassifies,
                  CMacroCopy.counterNeutralListHead] using headSafe
            | list nested =>
                simpa [classifyRecursiveMacroCopy, childrenClassifies,
                  CMacroCopy.counterNeutralListHead] using headSafe
    | macroCall head arguments templates known headNotHole shape argumentsEvidence =>
        exact classifyRecursiveMacroCopy_of_macroCall macros holes head arguments templates
          known headNotHole
          (RecursiveMacroCopyListEvidence.classifies macros holes arguments templates
            argumentsEvidence)

  theorem RecursiveMacroCopyListEvidence.classifies
      (macros : List String) (holes : Holes) (raw : List Tree)
      (templates : List SupportedTemplate)
      (evidence : RecursiveMacroCopyListEvidence macros holes raw templates) :
      classifyRecursiveMacroCopies macros holes raw = some templates := by
    cases evidence with
    | nil => rfl
    | cons raw template rawTail templateTail shape headEvidence tailEvidence =>
        simp [classifyRecursiveMacroCopies,
          RecursiveMacroCopyEvidence.classifies macros holes raw template headEvidence,
          RecursiveMacroCopyListEvidence.classifies macros holes rawTail templateTail tailEvidence]
end

theorem classifyRecursiveMacroCopy_iff_evidence
    (macros : List String) (holes : Holes) (raw : Tree)
    (template : SupportedTemplate) :
    classifyRecursiveMacroCopy macros holes raw = some template ↔
      RecursiveMacroCopyEvidence macros holes raw template := by
  constructor
  · exact classifyRecursiveMacroCopy_recursiveEvidence macros holes raw template
  · exact RecursiveMacroCopyEvidence.classifies macros holes raw template

theorem classifyRecursiveMacroCopies_iff_evidence
    (macros : List String) (holes : Holes) (raw : List Tree)
    (templates : List SupportedTemplate) :
    classifyRecursiveMacroCopies macros holes raw = some templates ↔
      RecursiveMacroCopyListEvidence macros holes raw templates := by
  constructor
  · exact classifyRecursiveMacroCopies_recursiveEvidence macros holes raw templates
  · exact RecursiveMacroCopyListEvidence.classifies macros holes raw templates

/- Every recursively classified template has a source-side dispatch witness.
   The existential stays in Prop so the proof can eliminate the classifier's
   Prop-valued evidence while constructing the Type-valued source certificate. -/
mutual
  theorem RecursiveMacroCopyEvidence.sourceNonempty
      (macros : List String) (holes : Holes) (tree : Tree)
      (template : SupportedTemplate)
      (evidence : RecursiveMacroCopyEvidence macros holes tree template) :
      Nonempty (RecursiveMacroCopySource macros holes tree) := by
    cases evidence with
    | literal atom notHole => exact ⟨.atom atom⟩
    | hole atom captured lookupHole => exact ⟨.atom atom⟩
    | neutralList items templates headSafe shape children =>
        have rawSafe := counterNeutralListHead_of_shapeCorresponds
          macros templates items shape headSafe
        exact ⟨.neutralList items rawSafe
          (Classical.choice (RecursiveMacroCopyListEvidence.sourceNonempty
            macros holes items templates children))⟩
    | macroCall head arguments templates known headNotHole shape argumentsEvidence =>
        exact ⟨.macroCall head arguments known headNotHole
          (Classical.choice (RecursiveMacroCopyListEvidence.sourceNonempty
            macros holes arguments templates argumentsEvidence))⟩

  theorem RecursiveMacroCopyListEvidence.sourceNonempty
      (macros : List String) (holes : Holes) (trees : List Tree)
      (templates : List SupportedTemplate)
      (evidence : RecursiveMacroCopyListEvidence macros holes trees templates) :
      Nonempty (RecursiveMacroCopySources macros holes trees) := by
    cases evidence with
    | nil => exact ⟨.nil⟩
    | cons head template tail templateTail shape headEvidence tailEvidence =>
        exact ⟨.cons head tail
          (Classical.choice (RecursiveMacroCopyEvidence.sourceNonempty
            macros holes head template headEvidence))
          (Classical.choice (RecursiveMacroCopyListEvidence.sourceNonempty
            macros holes tail templateTail tailEvidence))⟩
end

theorem classifyRecursiveMacroCopy_checker_complete
    (macros : List String) (holes : Holes) (tree : Tree)
    (template : SupportedTemplate)
    (accepted : classifyRecursiveMacroCopy macros holes tree = some template) :
    (deriveRecursiveMacroCopySource macros holes tree).isSome = true := by
  have evidence := classifyRecursiveMacroCopy_recursiveEvidence macros holes tree template accepted
  exact RecursiveMacroCopySource.deriveSucceeds macros holes tree
    (Classical.choice
      (RecursiveMacroCopyEvidence.sourceNonempty macros holes tree template evidence))

theorem classifyRecursiveMacroCopies_checker_complete
    (macros : List String) (holes : Holes) (trees : List Tree)
    (templates : List SupportedTemplate)
    (accepted : classifyRecursiveMacroCopies macros holes trees = some templates) :
    (deriveRecursiveMacroCopySources macros holes trees).isSome = true := by
  have evidence := classifyRecursiveMacroCopies_recursiveEvidence
    macros holes trees templates accepted
  exact RecursiveMacroCopySources.deriveSucceeds macros holes trees
    (Classical.choice (RecursiveMacroCopyListEvidence.sourceNonempty
      macros holes trees templates evidence))

/-- Recursive evidence is generated for every counter-neutral C tree. This
    makes classifier success automatic throughout the neutral copy fragment,
    including arbitrary nested lists and hole/literal atoms. -/
theorem classifyRecursiveMacroCopy_of_counterNeutralTree
    (macros : List String) (holes : Holes) (tree : Tree)
    (safe : CMacroCopy.CounterNeutralTree macros tree) :
    ∃ template,
      classifyRecursiveMacroCopy macros holes tree = some template ∧
      RecursiveMacroCopyEvidence macros holes tree template := by
  let motive1 := fun tree : Tree => fun _ : CMacroCopy.CounterNeutralTree macros tree =>
      ∃ template, classifyRecursiveMacroCopy macros holes tree = some template ∧
        RecursiveMacroCopyEvidence macros holes tree template
  let motive2 := fun trees : List Tree => fun _ : CMacroCopy.CounterNeutralTrees macros trees =>
      ∃ templates, classifyRecursiveMacroCopies macros holes trees = some templates ∧
        RecursiveMacroCopyListEvidence macros holes trees templates
  let go : motive1 tree safe :=
    CMacroCopy.CounterNeutralTree.rec (motive_1 := motive1) (motive_2 := motive2)
      (fun atom => by
        cases found : lookup atom.name holes with
        | some captured =>
            exact ⟨.hole atom.name, by simp [classifyRecursiveMacroCopy, found],
              .hole atom captured found⟩
        | none =>
            exact ⟨.literal atom, by simp [classifyRecursiveMacroCopy, found],
              .literal atom (by simp [found])⟩)
      (fun items rawHeadSafe _children childrenIH => by
        obtain ⟨templates, childrenClassified, childrenEvidence⟩ := childrenIH
        have shape := RecursiveMacroCopyListEvidence.shapeCorresponds
          macros holes items templates childrenEvidence
        have generatedSafe : CMacroCopy.counterNeutralListHead macros
            (SupportedTemplate.toTrees templates) = true := by
          cases templates with
          | nil =>
              cases items with
              | nil => exact rawHeadSafe
              | cons head tail => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
          | cons template tail =>
              cases items with
              | nil => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
              | cons rawHead rawTail =>
                  simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
                  have headShape := shape.1
                  cases template <;> cases rawHead <;>
                    simp_all [SupportedTemplate.shapeCorresponds, SupportedTemplate.toTrees,
                      SupportedTemplate.toTree, CMacroCopy.counterNeutralListHead]
        have resultEvidence :
            RecursiveMacroCopyEvidence macros holes (.list items) (.list templates) :=
          .neutralList items templates generatedSafe shape childrenEvidence
        have classified : classifyRecursiveMacroCopy macros holes (.list items) =
            some (.list templates) := by
          cases items with
          | nil => simpa [classifyRecursiveMacroCopy, childrenClassified] using generatedSafe
          | cons head tail =>
              cases head with
              | atom atom =>
                  have guardFalse := counterNeutralListHead_dispatchGuard_false_of_evidence
                    macros holes (.atom atom :: tail) templates generatedSafe shape atom tail rfl
                  simp [classifyRecursiveMacroCopy, guardFalse, childrenClassified,
                    generatedSafe]
              | list nested =>
                  simp [classifyRecursiveMacroCopy, childrenClassified, generatedSafe]
        exact ⟨.list templates, classified, resultEvidence⟩)
      (by exact ⟨[], by rfl, .nil⟩)
      (fun head _headSafe tail _tailSafe headIH tailIH => by
        obtain ⟨headTemplate, headClassified, headEvidence⟩ := headIH
        obtain ⟨tailTemplates, tailClassified, tailEvidence⟩ := tailIH
        have shape : SupportedTemplate.shapeCorrespondsTrees
            (headTemplate :: tailTemplates) (head :: tail) := by
          simp only [SupportedTemplate.shapeCorrespondsTrees]
          exact ⟨RecursiveMacroCopyEvidence.shapeCorresponds macros holes head
              headTemplate headEvidence,
            RecursiveMacroCopyListEvidence.shapeCorresponds macros holes tail
              tailTemplates tailEvidence⟩
        refine ⟨headTemplate :: tailTemplates, ?_,
          .cons head headTemplate tail tailTemplates shape headEvidence tailEvidence⟩
        · simp [classifyRecursiveMacroCopies, headClassified, tailClassified]
        ) safe
  exact go

mutual
  theorem RecursiveMacroCopyEvidence.copyCorresponds_renames
      (macros : List String) (holes : Holes) (raw : Tree)
      (template : SupportedTemplate)
      (evidence : RecursiveMacroCopyEvidence macros holes raw template) :
      ∀ fuel origin renames fresh copied final,
        NamesAvoidRenames (treeAtomNames raw) renames →
        copyWithMacros macros fuel origin holes renames fresh raw = some (copied, final) →
        supportedCopy holes origin template = some copied := by
    cases evidence with
    | literal atom notHole =>
        intro fuel origin renames fresh copied final avoid accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ fuel =>
            have notRenamed : lookup atom.name renames = none :=
              avoid atom.name (by simp [treeAtomNames])
            have copiedRaw := copyWithMacros_literal_fuel_renames macros fuel
              origin holes renames fresh atom notHole notRenamed
            rw [copiedRaw] at accepted
            cases accepted
            simp [supportedCopy]
    | hole atom captured lookupHole =>
        intro fuel origin renames fresh copied final avoid accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ fuel =>
            have notRenamed : lookup atom.name renames = none :=
              avoid atom.name (by simp [treeAtomNames])
            have copiedRaw := copyWithMacros_hole_shapeCorresponds_renames macros fuel
              origin fresh holes renames atom.name atom captured
              (by simp [SupportedTemplate.shapeCorresponds]) lookupHole notRenamed
            rw [copiedRaw] at accepted
            cases accepted
            simp [supportedCopy, lookupHole]
    | neutralList items templates headSafe shape children =>
        intro fuel origin renames fresh copied final avoid accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ fuel =>
            have avoidItems : NamesAvoidRenames (treeListAtomNames items) renames := by
              simpa [treeAtomNames_list] using avoid
            have rawSafe := counterNeutralListHead_of_shapeCorresponds macros templates
              items shape headSafe
            obtain ⟨copiedItems, itemsAccepted, outputShape⟩ :=
              copyWithMacros_neutral_list_decomposition macros fuel origin holes renames fresh
                items rawSafe copied final accepted
            have itemsCorrespond := RecursiveMacroCopyListEvidence.copyCorresponds_renames
              macros holes items templates children fuel origin renames fresh copiedItems final
              avoidItems itemsAccepted
            rw [outputShape]
            simp [supportedCopy, itemsCorrespond]
    | macroCall head arguments templates known headNotHole shape argumentsEvidence =>
        intro fuel origin renames fresh copied final avoid accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ fuel =>
            have avoidAll : NamesAvoidRenames
                (treeListAtomNames (.atom head :: arguments)) renames := by
              simpa [treeAtomNames_list] using avoid
            have avoidArguments := namesAvoidRenames_treeList_tail avoidAll
            obtain ⟨copiedArguments, argumentsAccepted, outputShape⟩ :=
              CMacroCopy.copyWithMacros_root_macro_call_parts macros fuel origin holes renames fresh
                final head arguments copied known headNotHole accepted
            have argumentsCorrespond := RecursiveMacroCopyListEvidence.copyCorresponds_renames
              macros holes arguments templates argumentsEvidence fuel origin renames fresh
              copiedArguments final avoidArguments argumentsAccepted
            rw [outputShape]
            simp [supportedCopy, supportedCopies, supportedCopy_literal, argumentsCorrespond]

  theorem RecursiveMacroCopyListEvidence.copyCorresponds_renames
      (macros : List String) (holes : Holes) (raw : List Tree)
      (templates : List SupportedTemplate)
      (evidence : RecursiveMacroCopyListEvidence macros holes raw templates) :
      ∀ fuel origin renames fresh copied final,
        NamesAvoidRenames (treeListAtomNames raw) renames →
        copyManyWithMacros macros fuel origin holes renames fresh raw = some (copied, final) →
        supportedCopies holes origin templates = some copied := by
    cases evidence with
    | nil =>
        intro fuel origin renames fresh copied final avoid accepted
        cases fuel with
        | zero => simp [copyManyWithMacros, operations] at accepted
        | succ fuel =>
            simp [copyManyWithMacros, operations] at accepted
            rcases accepted with ⟨rfl, rfl⟩
            rfl
    | cons raw template rawTail templateTail shape headEvidence tailEvidence =>
        intro fuel origin renames fresh copied final avoid accepted
        have avoidHead := namesAvoidRenames_treeList_head avoid
        have avoidTail := namesAvoidRenames_treeList_tail avoid
        cases raw with
        | atom atom =>
            cases fuel with
            | zero => simp [copyManyWithMacros, operations] at accepted
            | succ fuel =>
                obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, outputShape⟩ :=
                  copyManyWithMacros_cons_parts_succ macros fuel origin holes renames fresh
                    (.atom atom) rawTail copied final accepted
                have headCorresponds := RecursiveMacroCopyEvidence.copyCorresponds_renames
                  macros holes (.atom atom) template headEvidence fuel origin renames fresh
                  copiedHead middle avoidHead (by simpa [copyWithMacros] using headCopy)
                have tailCorresponds := RecursiveMacroCopyListEvidence.copyCorresponds_renames
                  macros holes rawTail templateTail tailEvidence fuel origin renames middle
                  copiedTail final avoidTail tailCopy
                rw [outputShape]
                simp [supportedCopies, headCorresponds, tailCorresponds]
        | list items =>
            cases fuel with
            | zero => simp [copyManyWithMacros, operations] at accepted
            | succ fuel =>
                obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, outputShape⟩ :=
                  copyManyWithMacros_cons_parts_succ macros fuel origin holes renames fresh
                    (.list items) rawTail copied final accepted
                have headCorresponds := RecursiveMacroCopyEvidence.copyCorresponds_renames
                  macros holes (.list items) template headEvidence fuel origin renames fresh
                  copiedHead middle avoidHead (by simpa [copyWithMacros] using headCopy)
                have tailCorresponds := RecursiveMacroCopyListEvidence.copyCorresponds_renames
                  macros holes rawTail templateTail tailEvidence fuel origin renames middle
                  copiedTail final avoidTail tailCopy
                rw [outputShape]
                simp [supportedCopies, headCorresponds, tailCorresponds]
end

theorem RecursiveMacroCopyEvidence.copyCorresponds
    (macros : List String) (holes : Holes) (raw : Tree)
    (template : SupportedTemplate)
    (evidence : RecursiveMacroCopyEvidence macros holes raw template) :
    ∀ fuel origin fresh copied final,
      copyWithMacros macros fuel origin holes [] fresh raw = some (copied, final) →
      supportedCopy holes origin template = some copied := by
  intro fuel origin fresh copied final accepted
  exact RecursiveMacroCopyEvidence.copyCorresponds_renames macros holes raw template
    evidence fuel origin [] fresh copied final (by intro name _; rfl) accepted

theorem RecursiveMacroCopyListEvidence.copyCorresponds
    (macros : List String) (holes : Holes) (raw : List Tree)
    (templates : List SupportedTemplate)
    (evidence : RecursiveMacroCopyListEvidence macros holes raw templates) :
    ∀ fuel origin fresh copied final,
      copyManyWithMacros macros fuel origin holes [] fresh raw = some (copied, final) →
      supportedCopies holes origin templates = some copied := by
  intro fuel origin fresh copied final accepted
  exact RecursiveMacroCopyListEvidence.copyCorresponds_renames macros holes raw templates
    evidence fuel origin [] fresh copied final (by intro name _; rfl) accepted

/-- A macro-name head replaced by a hole bypasses C's macro-call branch. For
    non-special-form names the implementation copies the whole list through
    `copyMany`; recursively evidenced arguments therefore give the same
    supported output, with the substituted head represented as a hole. -/
theorem copyWithMacros_substitutedMacroHead_corresponds
    (macros : List String) (fuel origin : Nat) (holes : Holes) (fresh : Nat)
    (head : Atom) (arguments : List Tree) (templates : List SupportedTemplate)
    (replacement : Tree) (headHole : lookup head.name holes = some replacement)
    (ordinaryHead : head.name ≠ "lambda" ∧ head.name ≠ "let" ∧ head.name ≠ "match")
    (argumentsEvidence : RecursiveMacroCopyListEvidence macros holes arguments templates)
    (copiedItems : List Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.list (.atom head :: arguments)) = some (.list copiedItems, final)) :
    supportedCopy holes origin (.list (.hole head.name :: templates)) =
      some (.list copiedItems) := by
  have childrenShape := RecursiveMacroCopyListEvidence.shapeCorresponds
    macros holes arguments templates argumentsEvidence
  let headEvidence : RecursiveMacroCopyEvidence macros holes
      (.atom head) (.hole head.name) := .hole head replacement headHole
  let listEvidence : RecursiveMacroCopyListEvidence macros holes
      (.atom head :: arguments) (.hole head.name :: templates) :=
    .cons (.atom head) (.hole head.name) arguments templates (by
      simp [SupportedTemplate.shapeCorrespondsTrees, SupportedTemplate.shapeCorresponds,
        childrenShape]) headEvidence argumentsEvidence
  have headNotSubstituted : (lookup head.name holes).isNone = false := by
    rw [headHole]
    rfl
  have manyAccepted : copyManyWithMacros macros fuel origin holes [] fresh
      (.atom head :: arguments) = some (copiedItems, final) := by
    cases fuel with
    | zero =>
        have impossible := CMacroCopy.copyWithMacros_substituted_head_uses_copyMany
          macros 0 origin holes [] fresh head arguments copiedItems final
          (by rw [headHole]; rfl) ordinaryHead accepted
        simp [copyManyWithMacros, operations] at impossible
    | succ childFuel =>
        have accepted' : copyWithMacros macros (childFuel + 1 + 1) origin holes [] fresh
            (.list (.atom head :: arguments)) = some (.list copiedItems, final) := by
          simpa [Nat.add_assoc] using accepted
        have many := CMacroCopy.copyWithMacros_substituted_head_uses_copyMany
          macros (childFuel + 1) origin holes [] fresh head arguments copiedItems final
          (by rw [headHole]; rfl) ordinaryHead accepted'
        simpa [copyManyWithMacros] using many
  have manyCorresponds := RecursiveMacroCopyListEvidence.copyCorresponds
    macros holes (.atom head :: arguments) (.hole head.name :: templates)
    listEvidence fuel origin fresh copiedItems final manyAccepted
  simpa [supportedCopy] using manyCorresponds

/-- Assemble the substituted-macro-head copy proof into a typed C root step.
    The output's list shape is explicit; its contents and exact copy result are
    obtained from the root certificate and the C copy decomposition. -/
noncomputable def CTypedStep.ofRoot_withSubstitutedMacroHead
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (head : Atom) (rawArguments : List Tree)
    (rootTemplate : root.template = .list (.atom head :: rawArguments))
    (replacement : Tree) (headHole : lookup head.name root.holes = some replacement)
    (ordinaryHead : head.name ≠ "lambda" ∧ head.name ≠ "let" ∧ head.name ≠ "match")
    (templates : List SupportedTemplate)
    (argumentsEvidence : RecursiveMacroCopyListEvidence
      (macroNames ruleSet) root.holes rawArguments templates)
    (outputItems : List Tree) (outputIsList : output = .list outputItems)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ outputTree,
      supportedCopy root.holes root.origin
        (.list (.hole head.name :: templates)) = some outputTree →
      corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  have copiedCorresponds :
      supportedCopy root.holes root.origin
        (.list (.hole head.name :: templates)) = some (.list outputItems) := by
    cases fuel with
    | zero =>
        have positive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
        omega
    | succ childFuel =>
        have accepted : copyWithMacros (macroNames ruleSet) (childFuel + 1)
            root.origin root.holes [] fresh (.list (.atom head :: rawArguments)) =
            some (.list outputItems, final) := by
          simpa [rootTemplate, outputIsList] using root.copied
        exact copyWithMacros_substitutedMacroHead_corresponds
          (macroNames ruleSet) childFuel root.origin root.holes fresh head rawArguments
          templates replacement headHole ordinaryHead argumentsEvidence outputItems final
          accepted
  have copiedCorresponds' :
      supportedCopy root.holes root.origin
        (.list (.hole head.name :: templates)) = some output := by
    simpa [outputIsList] using copiedCorresponds
  exact CTypedStep.ofRoot ruleSet corresponds source target arguments result
    fuel fresh input output final root typed
    (typedOutputCorresponds output copiedCorresponds') duplicatedHole freshBinder

mutual
  theorem RecursiveMacroCopyEvidence.preservesCounter_renames
      (macros : List String) (holes : Holes) (raw : Tree)
      (template : SupportedTemplate)
      (evidence : RecursiveMacroCopyEvidence macros holes raw template) :
      ∀ fuel origin renames fresh copied final,
        NamesAvoidRenames (treeAtomNames raw) renames →
        copyWithMacros macros fuel origin holes renames fresh raw = some (copied, final) →
        final = fresh := by
    cases evidence with
    | literal atom _ =>
        intro fuel origin renames fresh copied final _avoid accepted
        exact copyWithMacros_atom_keeps_counter macros fuel origin holes renames fresh atom
          copied final accepted
    | hole atom _ _ =>
        intro fuel origin renames fresh copied final _avoid accepted
        exact copyWithMacros_atom_keeps_counter macros fuel origin holes renames fresh atom
          copied final accepted
    | neutralList items templates headSafe shape children =>
        intro fuel origin renames fresh copied final avoid accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ fuel =>
            have avoidItems : NamesAvoidRenames (treeListAtomNames items) renames := by
              simpa [treeAtomNames_list] using avoid
            have rawSafe := counterNeutralListHead_of_shapeCorresponds
              macros templates items shape headSafe
            obtain ⟨copiedItems, itemsAccepted, _outputShape⟩ :=
              copyWithMacros_neutral_list_decomposition macros fuel origin
                holes renames fresh items rawSafe copied final accepted
            exact RecursiveMacroCopyListEvidence.preservesCounter_renames macros holes items
              templates children fuel origin renames fresh copiedItems final avoidItems
              itemsAccepted
    | macroCall head arguments templates known headNotHole _shape argumentsEvidence =>
        intro fuel origin renames fresh copied final avoid accepted
        cases fuel with
        | zero => simp [copyWithMacros, operations] at accepted
        | succ fuel =>
            have avoidAll : NamesAvoidRenames
                (treeListAtomNames (.atom head :: arguments)) renames := by
              simpa [treeAtomNames_list] using avoid
            have avoidArguments := namesAvoidRenames_treeList_tail avoidAll
            obtain ⟨copiedArguments, argumentsAccepted, _outputShape⟩ :=
              CMacroCopy.copyWithMacros_root_macro_call_parts macros fuel origin holes renames
                fresh final head arguments copied known headNotHole accepted
            exact RecursiveMacroCopyListEvidence.preservesCounter_renames macros holes arguments
              templates argumentsEvidence fuel origin renames fresh copiedArguments final
              avoidArguments argumentsAccepted

  theorem RecursiveMacroCopyListEvidence.preservesCounter_renames
      (macros : List String) (holes : Holes) (raw : List Tree)
      (templates : List SupportedTemplate)
      (evidence : RecursiveMacroCopyListEvidence macros holes raw templates) :
      ∀ fuel origin renames fresh copied final,
        NamesAvoidRenames (treeListAtomNames raw) renames →
        copyManyWithMacros macros fuel origin holes renames fresh raw =
          some (copied, final) → final = fresh := by
    cases evidence with
    | nil =>
        intro fuel origin renames fresh copied final _avoid accepted
        cases fuel with
        | zero => simp [copyManyWithMacros, operations] at accepted
        | succ fuel =>
            simp [copyManyWithMacros, operations] at accepted
            rcases accepted with ⟨rfl, rfl⟩
            rfl
    | cons rawHead template rawTail templateTail _shape headEvidence tailEvidence =>
        intro fuel origin renames fresh copied final avoid accepted
        have avoidHead := namesAvoidRenames_treeList_head avoid
        have avoidTail := namesAvoidRenames_treeList_tail avoid
        cases rawHead with
        | atom atom =>
            cases fuel with
            | zero => simp [copyManyWithMacros, operations] at accepted
            | succ fuel =>
                obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, _outputShape⟩ :=
                  copyManyWithMacros_cons_parts_succ macros fuel origin holes renames fresh
                    (.atom atom) rawTail copied final accepted
                have headCounter := RecursiveMacroCopyEvidence.preservesCounter_renames
                  macros holes (.atom atom) template headEvidence fuel origin renames fresh
                  copiedHead middle avoidHead
                  (by simpa [copyWithMacros] using headCopy)
                have tailCounter := RecursiveMacroCopyListEvidence.preservesCounter_renames
                  macros holes rawTail templateTail tailEvidence fuel origin renames middle
                  copiedTail final avoidTail tailCopy
                omega
        | list items =>
            cases fuel with
            | zero => simp [copyManyWithMacros, operations] at accepted
            | succ fuel =>
                obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, _outputShape⟩ :=
                  copyManyWithMacros_cons_parts_succ macros fuel origin holes renames fresh
                    (.list items) rawTail copied final accepted
                have headCounter := RecursiveMacroCopyEvidence.preservesCounter_renames
                  macros holes (.list items) template headEvidence fuel origin renames fresh
                  copiedHead middle avoidHead
                  (by simpa [copyWithMacros] using headCopy)
                have tailCounter := RecursiveMacroCopyListEvidence.preservesCounter_renames
                  macros holes rawTail templateTail tailEvidence fuel origin renames middle
                  copiedTail final avoidTail tailCopy
                omega
end

theorem RecursiveMacroCopyEvidence.preservesCounter
    (macros : List String) (holes : Holes) (raw : Tree)
    (template : SupportedTemplate)
    (evidence : RecursiveMacroCopyEvidence macros holes raw template) :
    ∀ fuel origin fresh copied final,
      copyWithMacros macros fuel origin holes [] fresh raw = some (copied, final) →
      final = fresh := by
  intro fuel origin fresh copied final accepted
  exact RecursiveMacroCopyEvidence.preservesCounter_renames macros holes raw template
    evidence fuel origin [] fresh copied final (by intro name _; rfl) accepted

theorem RecursiveMacroCopyListEvidence.preservesCounter
    (macros : List String) (holes : Holes) (raw : List Tree)
    (templates : List SupportedTemplate)
    (evidence : RecursiveMacroCopyListEvidence macros holes raw templates) :
    ∀ fuel origin fresh copied final,
      copyManyWithMacros macros fuel origin holes [] fresh raw =
        some (copied, final) → final = fresh := by
  intro fuel origin fresh copied final accepted
  exact RecursiveMacroCopyListEvidence.preservesCounter_renames macros holes raw templates
    evidence fuel origin [] fresh copied final (by intro name _; rfl) accepted

/- Pair the two invariants of recursive copying at the same symbolic fuel.
   This is the reusable general result consumed by root certificates: a
   successful copy agrees with the generated supported tree and does not
   allocate fresh identifiers. -/
theorem RecursiveMacroCopyEvidence.copyResult
    (macros : List String) (holes : Holes) (raw : Tree)
    (template : SupportedTemplate)
    (evidence : RecursiveMacroCopyEvidence macros holes raw template)
    (fuel origin fresh : Nat) (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros fuel origin holes [] fresh raw =
      some (copied, final)) :
    supportedCopy holes origin template = some copied ∧ final = fresh := by
  exact ⟨RecursiveMacroCopyEvidence.copyCorresponds macros holes raw template
    evidence fuel origin fresh copied final accepted,
    RecursiveMacroCopyEvidence.preservesCounter macros holes raw template
      evidence fuel origin fresh copied final accepted⟩

theorem RecursiveMacroCopyEvidence.copyResult_renames
    (macros : List String) (holes : Holes) (raw : Tree)
    (template : SupportedTemplate)
    (evidence : RecursiveMacroCopyEvidence macros holes raw template)
    (fuel origin : Nat) (renames : Renames) (fresh : Nat)
    (copied : Tree) (final : Nat)
    (noShadow : NamesAvoidRenames (treeAtomNames raw) renames)
    (accepted : copyWithMacros macros fuel origin holes renames fresh raw =
      some (copied, final)) :
    supportedCopy holes origin template = some copied ∧ final = fresh := by
  exact ⟨RecursiveMacroCopyEvidence.copyCorresponds_renames macros holes raw template
    evidence fuel origin renames fresh copied final noShadow accepted,
    RecursiveMacroCopyEvidence.preservesCounter_renames macros holes raw template
      evidence fuel origin renames fresh copied final noShadow accepted⟩

theorem RecursiveMacroCopyListEvidence.copyResult
    (macros : List String) (holes : Holes) (raw : List Tree)
    (templates : List SupportedTemplate)
    (evidence : RecursiveMacroCopyListEvidence macros holes raw templates)
    (fuel origin fresh : Nat) (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros fuel origin holes [] fresh raw =
      some (copied, final)) :
    supportedCopies holes origin templates = some copied ∧ final = fresh := by
  exact ⟨RecursiveMacroCopyListEvidence.copyCorresponds macros holes raw templates
    evidence fuel origin fresh copied final accepted,
    RecursiveMacroCopyListEvidence.preservesCounter macros holes raw templates
      evidence fuel origin fresh copied final accepted⟩

/-- A successful recursive list classification generates both output
    correspondence and exact fresh-counter preservation for every symbolic
    fuel at which the C list copy succeeds. -/
theorem classifyRecursiveMacroCopies_copyResult
    (macros : List String) (holes : Holes) (raw : List Tree)
    (templates : List SupportedTemplate)
    (classified : classifyRecursiveMacroCopies macros holes raw = some templates)
    (fuel origin fresh : Nat) (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros fuel origin holes [] fresh raw =
      some (copied, final)) :
    supportedCopies holes origin templates = some copied ∧ final = fresh := by
  let evidence := classifyRecursiveMacroCopies_recursiveEvidence
    macros holes raw templates classified
  exact RecursiveMacroCopyListEvidence.copyResult macros holes raw templates evidence
    fuel origin fresh copied final accepted

/-- Checker-driven copy result for every successful list-shaped `matchRule`
    result accepted by the recursive list classifier. No per-template copy
    assumptions are supplied; the classifier generates the recursive proof. -/
theorem matchRule_to_classifiedRecursiveListCopyResult
    (rule input : Tree) (holes : Holes) (rawItems : List Tree)
    (matched : matchRule rule input = some (holes, .list rawItems))
    (macros : List String) (templates : List SupportedTemplate)
    (classified : classifyRecursiveMacroCopies macros holes rawItems =
      some templates)
    (fuel origin fresh : Nat) (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros fuel origin holes [] fresh rawItems =
      some (copied, final)) :
    matchRule rule input = some (holes, .list rawItems) ∧
      supportedCopies holes origin templates = some copied ∧ final = fresh := by
  exact ⟨matched, classifyRecursiveMacroCopies_copyResult macros holes rawItems
    templates classified fuel origin fresh copied final accepted⟩

/-- Root-level symbolic copy theorem for every successful recursive
    classification. This composes classifier-generated evidence with the
    actual root certificate, preserving its arbitrary fuel, origin, and fresh
    counter. -/
theorem RootExpansionEvidence.classifiedRecursiveTemplate_copyResult
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template) :
    supportedCopy root.holes root.origin template = some output ∧ final = fresh := by
  let evidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  exact RecursiveMacroCopyEvidence.copyResult (macroNames ruleSet) root.holes
    root.template template evidence fuel root.origin fresh output final root.copied

theorem SupportedTemplate.addDup_recursiveCopySpec
    (macros : List String) (holes : Holes) (captured : Tree)
    (plusNotMacro : macros.contains "+" = false)
    (plusNotHole : lookup "+" holes = none)
    (xIsHole : lookup "x" holes = some captured)
    (fuel origin fresh : Nat) (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros fuel origin holes [] fresh
      (SupportedTemplate.toTree (.addDup "x")) = some (copied, final)) :
    supportedCopy holes origin (.list [.literal ⟨"+", none, 0⟩,
      .hole "x", .hole "x"]) = some copied ∧ final = fresh := by
  have classified := classifyRecursiveMacroCopy_addDup macros holes captured
    plusNotMacro plusNotHole xIsHole
  have evidence := classifyRecursiveMacroCopy_recursiveEvidence macros holes
    (SupportedTemplate.toTree (.addDup "x"))
    (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]) classified
  exact ⟨
    RecursiveMacroCopyEvidence.copyCorresponds macros holes
      (SupportedTemplate.toTree (.addDup "x"))
      (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"])
      evidence fuel origin fresh copied final accepted,
    RecursiveMacroCopyEvidence.preservesCounter macros holes
      (SupportedTemplate.toTree (.addDup "x"))
      (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"])
      evidence fuel origin fresh copied final accepted⟩

theorem matchRule_to_recursiveAddDupEvidence
    (rule input : Tree) (holes : Holes) (rawTemplate : Tree)
    (matched : matchRule rule input = some (holes, rawTemplate))
    (macros : List String) (captured : Tree)
    (templateShape : rawTemplate = SupportedTemplate.toTree (.addDup "x"))
    (plusNotMacro : macros.contains "+" = false)
    (plusNotHole : lookup "+" holes = none)
    (xIsHole : lookup "x" holes = some captured) :
    ∃ generated,
      matchRule rule input = some (holes, rawTemplate) ∧
      classifyRecursiveMacroCopy macros holes rawTemplate = some generated ∧
      RecursiveMacroCopyEvidence macros holes rawTemplate generated := by
  let generated : SupportedTemplate :=
    .list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]
  have classified : classifyRecursiveMacroCopy macros holes rawTemplate =
      some generated := by
    rw [templateShape]
    exact classifyRecursiveMacroCopy_addDup macros holes captured
      plusNotMacro plusNotHole xIsHole
  exact ⟨generated, matched, classified,
    classifyRecursiveMacroCopy_recursiveEvidence macros holes rawTemplate
      generated classified⟩

theorem RootExpansionEvidence.classifiedRecursiveTemplate_preservesFresh
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template) :
    final = fresh := by
  exact (RootExpansionEvidence.classifiedRecursiveTemplate_copyResult
    ruleSet fuel fresh input output final root template classified).2

theorem RootExpansionEvidence.classifiedRecursiveTemplate_cStep
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template) :
    NLisp.MacroReferenceModel.CStep ruleSet
      ⟨fuel + 1, fresh, input⟩ ⟨fuel, fresh, output⟩ := by
  have finalEq := RootExpansionEvidence.classifiedRecursiveTemplate_preservesFresh
    ruleSet (fuel + 1) fresh input output final root template classified
  simpa [finalEq] using root.cStep_succ

theorem RootExpansionEvidence.addDupTemplate_preservesFresh
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (templateShape : root.template = SupportedTemplate.toTree (.addDup "x"))
    (captured : Tree)
    (plusNotMacro : (macroNames ruleSet).contains "+" = false)
    (plusNotHole : lookup "+" root.holes = none)
    (xIsHole : lookup "x" root.holes = some captured) :
    final = fresh := by
  have classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]) := by
    rw [templateShape]
    exact classifyRecursiveMacroCopy_addDup (macroNames ruleSet) root.holes captured
      plusNotMacro plusNotHole xIsHole
  exact RootExpansionEvidence.classifiedRecursiveTemplate_preservesFresh
    ruleSet fuel fresh input output final root _ classified

theorem RootExpansionEvidence.addDupTemplate_cStep
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet (fuel + 1) fresh input output final)
    (templateShape : root.template = SupportedTemplate.toTree (.addDup "x"))
    (captured : Tree)
    (plusNotMacro : (macroNames ruleSet).contains "+" = false)
    (plusNotHole : lookup "+" root.holes = none)
    (xIsHole : lookup "x" root.holes = some captured) :
    NLisp.MacroReferenceModel.CStep ruleSet
      ⟨fuel + 1, fresh, input⟩ ⟨fuel, fresh, output⟩ := by
  have finalEq := RootExpansionEvidence.addDupTemplate_preservesFresh
    ruleSet (fuel + 1) fresh input output final root templateShape captured
    plusNotMacro plusNotHole xIsHole
  simpa [finalEq] using root.cStep_succ

theorem counterNeutralListHead_supported_of_raw_shapeCorresponds
    (macros : List String) (templates : List SupportedTemplate) (rawTrees : List Tree)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates rawTrees)
    (safe : CMacroCopy.counterNeutralListHead macros rawTrees = true) :
    CMacroCopy.counterNeutralListHead macros (SupportedTemplate.toTrees templates) = true := by
  cases templates with
  | nil =>
      cases rawTrees with
      | nil => rfl
      | cons head tail => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
  | cons head tail =>
      cases rawTrees with
      | nil => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
      | cons rawHead rawTail =>
          simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
          have headShape := shape.1
          cases head with
          | literal atom =>
              cases rawHead with
              | atom candidate =>
                  simp only [SupportedTemplate.shapeCorresponds] at headShape
                  simpa [SupportedTemplate.toTrees, SupportedTemplate.toTree,
                    CMacroCopy.counterNeutralListHead, headShape.1] using safe
              | list items => simp [SupportedTemplate.shapeCorresponds] at headShape
          | hole name =>
              cases rawHead with
              | atom candidate =>
                  simp only [SupportedTemplate.shapeCorresponds] at headShape
                  simpa [SupportedTemplate.toTrees, SupportedTemplate.toTree,
                    CMacroCopy.counterNeutralListHead, headShape] using safe
              | list items => simp [SupportedTemplate.shapeCorresponds] at headShape
          | list items =>
              cases rawHead with
              | atom candidate => simp [SupportedTemplate.shapeCorresponds] at headShape
              | list nested =>
                  simp [SupportedTemplate.toTrees, SupportedTemplate.toTree,
                    CMacroCopy.counterNeutralListHead]
          | addDup name =>
              cases rawHead with
              | atom candidate => simp [SupportedTemplate.shapeCorresponds] at headShape
              | list nested =>
                  simp [SupportedTemplate.toTrees, SupportedTemplate.toTree,
                    CMacroCopy.counterNeutralListHead]

/-- Generate recursive template-copy evidence from source-side C dispatch
    evidence. Nested literal macro calls compose with neutral lists, so callers
    need not supply the output template or its recursive evidence. -/
theorem classifyRecursiveMacroCopy_of_source
    (macros : List String) (holes : Holes) (tree : Tree)
    (source : RecursiveMacroCopySource macros holes tree) :
    ∃ template,
      classifyRecursiveMacroCopy macros holes tree = some template ∧
      RecursiveMacroCopyEvidence macros holes tree template := by
  let motive1 := fun tree : Tree => fun _ : RecursiveMacroCopySource macros holes tree =>
      ∃ template, classifyRecursiveMacroCopy macros holes tree = some template ∧
        RecursiveMacroCopyEvidence macros holes tree template
  let motive2 := fun trees : List Tree => fun _ : RecursiveMacroCopySources macros holes trees =>
      ∃ templates, classifyRecursiveMacroCopies macros holes trees = some templates ∧
        RecursiveMacroCopyListEvidence macros holes trees templates
  let go : motive1 tree source :=
    RecursiveMacroCopySource.rec (motive_1 := motive1) (motive_2 := motive2)
      (fun atom => by
        cases found : lookup atom.name holes with
        | some captured =>
            exact ⟨.hole atom.name, by simp [classifyRecursiveMacroCopy, found],
              .hole atom captured found⟩
        | none =>
            exact ⟨.literal atom, by simp [classifyRecursiveMacroCopy, found],
              .literal atom (by simp [found])⟩)
      (fun items rawHeadSafe children childrenIH => by
        obtain ⟨templates, childrenClassified, childrenEvidence⟩ := childrenIH
        have shape := RecursiveMacroCopyListEvidence.shapeCorresponds
          macros holes items templates childrenEvidence
        have generatedSafe := counterNeutralListHead_supported_of_raw_shapeCorresponds
          macros templates items shape rawHeadSafe
        have classified : classifyRecursiveMacroCopy macros holes (.list items) =
            some (.list templates) := by
          cases items with
          | nil => simp [classifyRecursiveMacroCopy, childrenClassified, generatedSafe]
          | cons head tail =>
              cases head with
              | atom atom =>
                  have guardFalse := counterNeutralListHead_dispatchGuard_false_of_evidence
                    macros holes (.atom atom :: tail) templates generatedSafe shape atom tail rfl
                  simpa [classifyRecursiveMacroCopy, guardFalse, childrenClassified] using
                    generatedSafe
              | list nested =>
                  simpa [classifyRecursiveMacroCopy, childrenClassified] using generatedSafe
        exact ⟨.list templates, classified,
          .neutralList items templates generatedSafe shape childrenEvidence⟩)
      (fun head arguments known headNotHole children childrenIH => by
        obtain ⟨templates, argumentsClassified, argumentsEvidence⟩ := childrenIH
        have shape : SupportedTemplate.shapeCorrespondsTrees
            (.literal head :: templates) (.atom head :: arguments) := by
          simp only [SupportedTemplate.shapeCorrespondsTrees]
          exact ⟨by simp [SupportedTemplate.shapeCorresponds],
            RecursiveMacroCopyListEvidence.shapeCorresponds
              macros holes arguments templates argumentsEvidence⟩
        exact ⟨.list (.literal head :: templates),
          classifyRecursiveMacroCopy_of_macroCall macros holes head arguments templates
            known headNotHole argumentsClassified,
          .macroCall head arguments templates known headNotHole shape argumentsEvidence⟩)
      (by exact ⟨[], by rfl, .nil⟩)
      (fun head tail headEvidence tailEvidence headIH tailIH => by
        obtain ⟨headTemplate, headClassified, headEvidence'⟩ := headIH
        obtain ⟨tailTemplates, tailClassified, tailEvidence'⟩ := tailIH
        have shape : SupportedTemplate.shapeCorrespondsTrees
            (headTemplate :: tailTemplates) (head :: tail) := by
          simp only [SupportedTemplate.shapeCorrespondsTrees]
          exact ⟨RecursiveMacroCopyEvidence.shapeCorresponds
              macros holes head headTemplate headEvidence',
            RecursiveMacroCopyListEvidence.shapeCorresponds
              macros holes tail tailTemplates tailEvidence'⟩
        exact ⟨headTemplate :: tailTemplates,
          by simp [classifyRecursiveMacroCopies, headClassified, tailClassified],
          .cons head headTemplate tail tailTemplates shape headEvidence' tailEvidence'⟩)
      source
  exact go

theorem classifyRecursiveMacroCopies_of_sources
    (macros : List String) (holes : Holes) (trees : List Tree)
    (sources : RecursiveMacroCopySources macros holes trees) :
    ∃ templates,
      classifyRecursiveMacroCopies macros holes trees = some templates ∧
      RecursiveMacroCopyListEvidence macros holes trees templates := by
  let motive1 := fun tree : Tree => fun _ : RecursiveMacroCopySource macros holes tree => True
  let motive2 := fun trees : List Tree => fun _ : RecursiveMacroCopySources macros holes trees =>
      ∃ templates,
        classifyRecursiveMacroCopies macros holes trees = some templates ∧
        RecursiveMacroCopyListEvidence macros holes trees templates
  let go : motive2 trees sources :=
    RecursiveMacroCopySources.rec (motive_1 := motive1) (motive_2 := motive2)
      (fun _ => trivial)
      (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial)
      (by exact ⟨[], rfl, .nil⟩)
      (fun head tail headEvidence tailEvidence _ tailIH => by
        obtain ⟨headTemplate, headClassified, headEvidence'⟩ :=
          classifyRecursiveMacroCopy_of_source macros holes head headEvidence
        obtain ⟨tailTemplates, tailClassified, tailEvidence'⟩ := tailIH
        have shape : SupportedTemplate.shapeCorrespondsTrees
            (headTemplate :: tailTemplates) (head :: tail) := by
          simp only [SupportedTemplate.shapeCorrespondsTrees]
          exact ⟨RecursiveMacroCopyEvidence.shapeCorresponds
              macros holes head headTemplate headEvidence',
            RecursiveMacroCopyListEvidence.shapeCorresponds
              macros holes tail tailTemplates tailEvidence'⟩
        exact ⟨headTemplate :: tailTemplates,
          by simp [classifyRecursiveMacroCopies, headClassified, tailClassified],
          .cons head headTemplate tail tailTemplates shape headEvidence' tailEvidence'⟩)
      sources
  exact go

/-- Automatically classify every C counter-neutral tree. This is the
    classifier completeness result for the copy-safe structural fragment and
    supplies recursive evidence without a per-template annotation. -/
theorem classifySupportedTemplate_of_counterNeutralTree
    (macros : List String) (holes : Holes) (tree : Tree)
    (safe : CMacroCopy.CounterNeutralTree macros tree) :
    ∃ template, classifySupportedTemplate macros holes tree = some template ∧
      SupportedTemplate.shapeCorresponds template tree ∧
      SupportedTemplateCopyEvidence macros holes template := by
  let motive1 := fun tree : Tree => fun _ : CMacroCopy.CounterNeutralTree macros tree =>
      ∃ template, classifySupportedTemplate macros holes tree = some template ∧
        SupportedTemplate.shapeCorresponds template tree ∧
        SupportedTemplateCopyEvidence macros holes template
  let motive2 := fun trees : List Tree => fun _ : CMacroCopy.CounterNeutralTrees macros trees =>
      ∃ templates, classifySupportedTemplates macros holes trees = some templates ∧
        SupportedTemplate.shapeCorrespondsTrees templates trees ∧
        ∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item
  let go : motive1 tree safe :=
    CMacroCopy.CounterNeutralTree.rec (motive_1 := motive1) (motive_2 := motive2)
    (fun atom => by
      cases found : lookup atom.name holes with
      | some captured =>
          exact ⟨.hole atom.name, by simp [classifySupportedTemplate, found],
            by simp [SupportedTemplate.shapeCorresponds],
            .hole atom.name captured found⟩
      | none =>
          exact ⟨.literal atom, by simp [classifySupportedTemplate, found],
            by simp [SupportedTemplate.shapeCorresponds],
            .literal atom (by simp [found])⟩)
    (fun items rawHeadSafe rawChildren childrenIH => by
      obtain ⟨templates, classified, shape, evidence⟩ := childrenIH
      have generatedSafe := counterNeutralListHead_supported_of_raw_shapeCorresponds
        macros templates items shape rawHeadSafe
      exact ⟨.list templates,
        by simp [classifySupportedTemplate, classified, generatedSafe],
        by simpa [SupportedTemplate.shapeCorresponds] using shape,
        .list templates generatedSafe evidence⟩)
    (by exact ⟨[], by simp [classifySupportedTemplates],
      by simp [SupportedTemplate.shapeCorrespondsTrees], by simp⟩)
    (fun head headSafe tail tailSafe headIH tailIH => by
      obtain ⟨headTemplate, headClassified, headShape, headEvidence⟩ := headIH
      obtain ⟨tailTemplates, tailClassified, tailShape, tailEvidence⟩ := tailIH
      refine ⟨headTemplate :: tailTemplates, ?_, ?_, ?_⟩
      · simp [classifySupportedTemplates, headClassified, tailClassified]
      · rw [SupportedTemplate.shapeCorrespondsTrees.eq_2]
        exact ⟨headShape, tailShape⟩
      · intro item member
        simp only [List.mem_cons] at member
        rcases member with same | member
        · cases same
          exact headEvidence
        · exact tailEvidence item member) safe
  exact go

/-- List form of the neutral-tree classifier, used to generate evidence for
    every argument of a literal macro call. -/
theorem classifySupportedTemplates_of_counterNeutralTrees
    (macros : List String) (holes : Holes) (trees : List Tree)
    (safe : CMacroCopy.CounterNeutralTrees macros trees) :
    ∃ templates, classifySupportedTemplates macros holes trees = some templates ∧
      SupportedTemplate.shapeCorrespondsTrees templates trees ∧
      ∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item := by
  let motive1 := fun tree : Tree => fun _ : CMacroCopy.CounterNeutralTree macros tree =>
    True
  let motive2 := fun trees : List Tree => fun _ : CMacroCopy.CounterNeutralTrees macros trees =>
      ∃ templates, classifySupportedTemplates macros holes trees = some templates ∧
        SupportedTemplate.shapeCorrespondsTrees templates trees ∧
        ∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item
  let go : motive2 trees safe :=
    CMacroCopy.CounterNeutralTrees.rec (motive_1 := motive1) (motive_2 := motive2)
      (fun _ => trivial)
      (fun _ _ _ _ => trivial)
      (by
        exact ⟨[], by simp [classifySupportedTemplates],
          by simp [SupportedTemplate.shapeCorrespondsTrees], by simp⟩)
      (fun head headSafe tail tailSafe _headIH tailIH => by
        obtain ⟨headTemplate, headClassified, headShape, headEvidence⟩ :=
          classifySupportedTemplate_of_counterNeutralTree macros holes head headSafe
        obtain ⟨tailTemplates, tailClassified, tailShape, tailEvidence⟩ := tailIH
        refine ⟨headTemplate :: tailTemplates, ?_, ?_, ?_⟩
        · simp [classifySupportedTemplates, headClassified, tailClassified]
        · rw [SupportedTemplate.shapeCorrespondsTrees.eq_2]
          exact ⟨headShape, tailShape⟩
        · intro item member
          simp only [List.mem_cons] at member
          rcases member with same | member
          · cases same
            exact headEvidence
          · exact tailEvidence item member) safe
  exact go


/-- Every raw tree already described by recursive copy evidence can be
    recognized by the executable classifier, modulo hole occurrence tokens. -/
theorem classifySupportedTemplate_complete
    (macros : List String) (holes : Holes) (template : SupportedTemplate)
    (evidence : SupportedTemplateCopyEvidence macros holes template) :
    ∀ raw, SupportedTemplate.shapeCorresponds template raw →
      ∃ generated, classifySupportedTemplate macros holes raw = some generated ∧
        SupportedTemplate.shapeCorresponds generated raw := by
  let motive1 := fun template : SupportedTemplate =>
    SupportedTemplateCopyEvidence macros holes template →
      ∀ raw, SupportedTemplate.shapeCorresponds template raw →
        ∃ generated, classifySupportedTemplate macros holes raw = some generated ∧
          SupportedTemplate.shapeCorresponds generated raw
  let motive2 := fun templates : List SupportedTemplate =>
    (∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item) →
      ∀ rawTrees, SupportedTemplate.shapeCorrespondsTrees templates rawTrees →
        ∃ generated, classifySupportedTemplates macros holes rawTrees = some generated ∧
          SupportedTemplate.shapeCorrespondsTrees generated rawTrees
  let go : SupportedTemplateCopyEvidence macros holes template →
      ∀ raw, SupportedTemplate.shapeCorresponds template raw →
        ∃ generated, classifySupportedTemplate macros holes raw = some generated ∧
          SupportedTemplate.shapeCorresponds generated raw :=
    SupportedTemplate.rec (motive_1 := motive1) (motive_2 := motive2)
    (fun atom ev => by
      cases ev with
      | literal _ notHole =>
          intro raw shape
          cases raw with
          | list items => simp [SupportedTemplate.shapeCorresponds] at shape
          | atom candidate =>
              simp only [SupportedTemplate.shapeCorresponds] at shape
              have notHole' : (lookup candidate.name holes).isNone = true := by
                simpa [shape.1] using notHole
              have lookupNone : lookup candidate.name holes = none := by
                cases h : lookup candidate.name holes with
                | none => rfl
                | some found => simp [h] at notHole'
              refine ⟨.literal candidate, ?_, by simp [SupportedTemplate.shapeCorresponds]⟩
              simp [classifySupportedTemplate, lookupNone])
    (fun name ev => by
      cases ev with
      | hole _ captured lookupHole =>
          intro raw shape
          cases raw with
          | list items => simp [SupportedTemplate.shapeCorresponds] at shape
          | atom candidate =>
              simp only [SupportedTemplate.shapeCorresponds] at shape
              have lookupHole' : lookup candidate.name holes = some captured := by
                rw [shape]
                exact lookupHole
              refine ⟨.hole candidate.name, ?_, by simp [SupportedTemplate.shapeCorresponds]⟩
              simp [classifySupportedTemplate, lookupHole'])
    (fun items childrenIH ev => by
      cases ev with
      | list _ canonicalSafe allEvidence =>
          intro raw shape
          cases raw with
          | atom atom => simp [SupportedTemplate.shapeCorresponds] at shape
          | list rawTrees =>
              simp only [SupportedTemplate.shapeCorresponds] at shape
              obtain ⟨generated, classified, generatedShape⟩ :=
                childrenIH allEvidence rawTrees shape
              have rawSafe := counterNeutralListHead_of_shapeCorresponds
                macros items rawTrees shape canonicalSafe
              have generatedSafe := counterNeutralListHead_supported_of_raw_shapeCorresponds
                macros generated rawTrees generatedShape rawSafe
              refine ⟨.list generated, ?_, by
                simpa [SupportedTemplate.shapeCorresponds] using generatedShape⟩
              simp [classifySupportedTemplate, classified, generatedSafe])
    (fun name ev => by
      cases ev with
      | addDup _ captured plusNotMacro plusNotHole lookupHole =>
          intro raw shape
          cases raw with
          | atom atom => simp [SupportedTemplate.shapeCorresponds] at shape
          | list rawItems =>
              cases rawItems with
              | nil => simp [SupportedTemplate.shapeCorresponds] at shape
              | cons head tail =>
                  cases tail with
                  | nil => simp [SupportedTemplate.shapeCorresponds] at shape
                  | cons left tail =>
                      cases tail with
                      | nil => simp [SupportedTemplate.shapeCorresponds] at shape
                      | cons right extra =>
                          cases extra with
                          | cons _ _ => simp [SupportedTemplate.shapeCorresponds] at shape
                          | nil =>
                              cases head with
                              | list nested => simp [SupportedTemplate.shapeCorresponds] at shape
                              | atom head =>
                                  cases left with
                                  | list nested => simp [SupportedTemplate.shapeCorresponds] at shape
                                  | atom left =>
                                      cases right with
                                      | list nested => simp [SupportedTemplate.shapeCorresponds] at shape
                                      | atom right =>
                                          simp only [SupportedTemplate.shapeCorresponds] at shape
                                          rcases shape with ⟨headName, headToken, leftName, rightName⟩
                                          have plusLookup : lookup "+" holes = none := by
                                            cases h : lookup "+" holes with
                                            | none => rfl
                                            | some found => simp [h] at plusNotHole
                                          let generated : SupportedTemplate :=
                                            .list [.literal head, .hole name, .hole name]
                                          have classified : classifySupportedTemplate macros holes
                                              (.list [.atom head, .atom left, .atom right]) =
                                              some generated := by
                                            simp [classifySupportedTemplate, classifySupportedTemplates,
                                              generated, headName, headToken, leftName, rightName,
                                              lookupHole, plusLookup, plusNotMacro,
                                              CMacroCopy.counterNeutralListHead,
                                              SupportedTemplate.toTrees, SupportedTemplate.toTree] <;>
                                              decide
                                          refine ⟨generated, classified, ?_⟩
                                          simp [generated, SupportedTemplate.shapeCorrespondsTrees,
                                            SupportedTemplate.shapeCorresponds, headName,
                                            headToken, leftName, rightName])
    (fun nilEvidence => by
      intro rawTrees shape
      cases rawTrees with
      | nil => exact ⟨[], by simp [classifySupportedTemplates], by
          simp [SupportedTemplate.shapeCorrespondsTrees]⟩
      | cons head tail => simp [SupportedTemplate.shapeCorrespondsTrees] at shape)
    (fun head tail headIH tailIH allEvidence => by
      intro rawTrees shape
      cases rawTrees with
      | nil => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
      | cons rawHead rawTail =>
          simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
          obtain ⟨generatedHead, headClassified, headShape⟩ :=
            headIH (allEvidence head (by simp)) rawHead shape.1
          have tailEvidence : ∀ item ∈ tail,
              SupportedTemplateCopyEvidence macros holes item := by
            intro item member
            exact allEvidence item (by simp [member])
          obtain ⟨generatedTail, tailClassified, tailShape⟩ :=
            tailIH tailEvidence rawTail shape.2
          refine ⟨generatedHead :: generatedTail, ?_, ?_⟩
          · simp [classifySupportedTemplates, headClassified, tailClassified]
          · rw [SupportedTemplate.shapeCorrespondsTrees.eq_2]
            exact ⟨headShape, tailShape⟩)
    template
  exact go evidence

theorem copyWithMacros_neutral_leafList_shape_corresponds_succ
    (macros : List String) (origin : Nat) (holes : Holes) (fresh : Nat)
    (templates : List SupportedTemplate) (rawTrees : List Tree) (fuel : Nat)
    (enoughFuel : templates.length + 1 ≤ fuel)
    (headSafe : CMacroCopy.counterNeutralListHead macros rawTrees = true)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates rawTrees)
    (leafEvidence : ∀ item ∈ templates,
      (∃ atom, item = .literal atom ∧ macros.contains atom.name = false ∧
        (lookup atom.name holes).isNone = true) ∨
      (∃ name, item = .hole name ∧ ∃ captured, lookup name holes = some captured))
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.list rawTrees) = some (copied, final)) :
    supportedCopy holes origin (.list templates) = some copied := by
  obtain ⟨copiedItems, manyAccepted, copiedShape⟩ :=
    copyWithMacros_neutral_list_decomposition macros fuel origin holes
      [] fresh rawTrees headSafe copied final accepted
  have itemsCorrespond := copyManyWithMacros_leafShape_corresponds macros origin holes
    fresh templates rawTrees fuel (by omega) shape leafEvidence
    copiedItems final manyAccepted
  rw [copiedShape]
  simp [supportedCopy, itemsCorrespond]

/-- Compatibility form of the neutral leaf-list result. The proof is routed
    through the successor-indexed theorem, so recursive reasoning uses the
    exact child fuel instead of subtraction. -/
theorem copyWithMacros_neutral_leafList_shape_corresponds
    (macros : List String) (origin : Nat) (holes : Holes) (fresh : Nat)
    (templates : List SupportedTemplate) (rawTrees : List Tree) (fuel : Nat)
    (enoughFuel : templates.length + 2 ≤ fuel)
    (headSafe : CMacroCopy.counterNeutralListHead macros rawTrees = true)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates rawTrees)
    (leafEvidence : ∀ item ∈ templates,
      (∃ atom, item = .literal atom ∧ macros.contains atom.name = false ∧
        (lookup atom.name holes).isNone = true) ∨
      (∃ name, item = .hole name ∧ ∃ captured, lookup name holes = some captured))
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros fuel origin holes [] fresh
      (.list rawTrees) = some (copied, final)) :
    supportedCopy holes origin (.list templates) = some copied := by
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      apply copyWithMacros_neutral_leafList_shape_corresponds_succ
        macros origin holes fresh templates rawTrees fuel (by omega)
        headSafe shape leafEvidence copied final ?_
      simpa using accepted

theorem copyManyWithMacros_requires_fuel
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (trees copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros fuel origin holes renames fresh trees =
      some (copied, final)) :
    trees.length + 1 ≤ fuel := by
  induction fuel generalizing origin fresh trees copied final with
  | zero => simp [copyManyWithMacros, operations] at accepted
  | succ fuel ih =>
      cases trees with
      | nil => simp
      | cons head tail =>
          obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, outputEq⟩ :=
            copyManyWithMacros_cons_parts_succ macros fuel origin holes renames
              fresh head tail copied final accepted
          have tailBound := ih (origin := origin) (fresh := middle)
            (trees := tail) (copied := copiedTail) (final := final) tailCopy
          simp only [List.length_cons]
          omega

theorem templateCopyCorresponds_addDup_symbolicFuel
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (name : String) (captured : Tree)
    (plusNotMacro : macros.contains "+" = false)
    (plusNotHole : (lookup "+" holes).isNone = true)
    (lookupHole : lookup name holes = some captured)
    (enoughFuel : 5 ≤ fuel) :
    TemplateCopyCorresponds macros fuel origin holes [] fresh
      (.addDup name) := by
  intro copied final accepted
  have acceptedRaw :
      copyWithMacros macros fuel origin holes [] fresh
        (.list [.atom ⟨"+", none, 0⟩, .atom ⟨name, none, 1⟩,
          .atom ⟨name, none, 2⟩]) = some (copied, final) := by
    simpa [SupportedTemplate.toTree] using accepted
  have listCopy := copyWithMacros_neutral_leafList_shape_corresponds macros origin
    holes fresh
    [.literal ⟨"+", none, 0⟩, .hole name, .hole name]
    [.atom ⟨"+", none, 0⟩, .atom ⟨name, none, 1⟩, .atom ⟨name, none, 2⟩]
    fuel (by simpa using enoughFuel)
    (by simp [CMacroCopy.counterNeutralListHead, plusNotMacro] <;> decide)
    (by simp [SupportedTemplate.shapeCorresponds,
      SupportedTemplate.shapeCorrespondsTrees, SupportedTemplate.toTrees,
      SupportedTemplate.toTree])
    (by
      intro item member
      have member' : item = .literal ⟨"+", none, 0⟩ ∨ item = .hole name := by
        simpa using member
      rcases member' with isPlus | isHole
      · cases isPlus
        exact Or.inl ⟨⟨"+", none, 0⟩, rfl, plusNotMacro,
          plusNotHole⟩
      · cases isHole
        exact Or.inr ⟨name, rfl, captured, lookupHole⟩)
    copied final acceptedRaw
  simpa [supportedCopy, supportedCopies, lookup, lookupHole,
    SupportedTemplate.toTree] using listCopy

theorem copyWithMacros_addDup_to_copyMany
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (name : String)
    (headSafe : CMacroCopy.counterNeutralListHead macros
      [.atom ⟨"+", none, 0⟩, .atom ⟨name, none, 1⟩,
        .atom ⟨name, none, 2⟩] = true)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom ⟨"+", none, 0⟩,
        .atom ⟨name, none, 1⟩, .atom ⟨name, none, 2⟩]) =
      some (copied, final)) :
    ∃ copiedItems,
      copyManyWithMacros macros fuel origin holes renames fresh
        [.atom ⟨"+", none, 0⟩, .atom ⟨name, none, 1⟩,
          .atom ⟨name, none, 2⟩] = some (copiedItems, final) ∧
      copied = .list copiedItems := by
  exact copyWithMacros_neutral_list_decomposition macros fuel origin holes
    renames fresh _ headSafe copied final accepted

theorem copyManyWithMacros_three_parts_succ
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat)
    (first second third : Tree) (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros (fuel + 1) origin holes renames fresh
      [first, second, third] = some (copied, final)) :
    ∃ firstCopy tailCopy middle,
      copyWithMacros macros fuel origin holes renames fresh first =
        some (firstCopy, middle) ∧
      copyManyWithMacros macros fuel origin holes renames middle
        [second, third] = some (tailCopy, final) ∧
      copied = firstCopy :: tailCopy := by
  obtain ⟨firstCopy, tailCopy, middle, firstAccepted, tailAccepted, shape⟩ :=
    copyManyWithMacros_cons_parts_succ macros fuel origin holes renames fresh first
      [second, third] copied final (by simpa using accepted)
  exact ⟨firstCopy, tailCopy, middle, firstAccepted, tailAccepted, shape⟩

theorem copyManyWithMacros_three_parts
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat)
    (first second third : Tree) (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros (fuel + 1) origin holes renames fresh
      [first, second, third] = some (copied, final)) :
    ∃ firstCopy tailCopy middle,
      copyWithMacros macros fuel origin holes renames fresh first =
        some (firstCopy, middle) ∧
      copyManyWithMacros macros fuel origin holes renames middle
        [second, third] = some (tailCopy, final) ∧
      copied = firstCopy :: tailCopy := by
  exact copyManyWithMacros_three_parts_succ macros fuel origin holes renames fresh first
    second third copied final accepted

theorem templateCopyCorresponds_neutral_list
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (items : List SupportedTemplate)
    (headSafe : CMacroCopy.counterNeutralListHead macros
      (SupportedTemplate.toTrees items) = true)
    (childrenSafe : CMacroCopy.CounterNeutralTrees macros
      (SupportedTemplate.toTrees items))
    (itemsSpec : TemplateCopiesCorresponds macros fuel origin holes renames
      fresh items) :
    TemplateCopyCorresponds macros (fuel + 1) origin holes renames fresh
      (.list items) := by
  apply templateCopyCorresponds_list_of_copyMany_decomposition macros fuel origin
    holes renames fresh items
  · intro copied final accepted
    exact copyWithMacros_neutral_list_decomposition macros fuel origin holes renames
      fresh (SupportedTemplate.toTrees items) headSafe copied final accepted
  · exact itemsSpec

theorem supportedTemplates_neutralTrees (macros : List String)
    (templates : List SupportedTemplate)
    (allSafe : ∀ item ∈ templates, SupportedTemplate.neutral macros item) :
    CMacroCopy.CounterNeutralTrees macros (SupportedTemplate.toTrees templates) := by
  induction templates with
  | nil => exact .nil
  | cons head tail ih =>
      simp only [SupportedTemplate.toTrees]
      exact .cons _
        (supportedTemplate_neutralTree macros head (allSafe head (by simp))) _
        (ih (fun item member => allSafe item (by simp [member])))

theorem templateCopyCorresponds_supported_neutral_list
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (items : List SupportedTemplate)
    (neutral : SupportedTemplate.neutral macros (.list items))
    (itemsSpec : TemplateCopiesCorresponds macros fuel origin holes renames
      fresh items) :
    TemplateCopyCorresponds macros (fuel + 1) origin holes renames fresh
      (.list items) := by
  have neutralFacts :
      CMacroCopy.counterNeutralListHead macros (SupportedTemplate.toTrees items) = true ∧
        ∀ item ∈ items, SupportedTemplate.neutral macros item := by
    simpa [SupportedTemplate.neutral] using neutral
  exact templateCopyCorresponds_neutral_list macros fuel origin holes renames fresh
    items neutralFacts.1
    (supportedTemplates_neutralTrees macros items neutralFacts.2) itemsSpec

/-- A reusable nested-list constructor: once the child list certificates and
    the dispatch-neutrality evidence are available, the outer copy certificate
    is generated directly. -/
theorem templateCopyCorresponds_nested_list
    (macros : List String) (fuel origin : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (items : List SupportedTemplate)
    (neutral : SupportedTemplate.neutral macros (.list items))
    (children : TemplateCopiesCorresponds macros fuel origin holes renames fresh items) :
    TemplateCopyCorresponds macros (fuel + 1) origin holes renames fresh
      (.list items) :=
  templateCopyCorresponds_supported_neutral_list macros fuel origin holes renames
    fresh items neutral children

/-- Recursively turn structural evidence into copy certificates for every
    literal, hole, and neutral nested list in the supported grammar. -/
theorem supportedTemplateCopyBundle_of_evidence
    (macros : List String) (holes : Holes) (template : SupportedTemplate)
    (evidence : SupportedTemplateCopyEvidence macros holes template) :
    SupportedTemplateCopySpecEmptyRenames macros holes template ∧
      SupportedTemplate.neutral macros template := by
  let motive1 := fun template : SupportedTemplate =>
      SupportedTemplateCopyEvidence macros holes template →
        (SupportedTemplateCopySpecEmptyRenames macros holes template ∧
          SupportedTemplate.neutral macros template)
  let motive2 := fun templates : List SupportedTemplate =>
      (∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item) →
        ((∀ item ∈ templates, SupportedTemplate.neutral macros item) ∧
          ∀ fuel origin fresh,
            TemplateCopiesCorresponds macros fuel origin holes [] fresh templates)
  let go : SupportedTemplateCopyEvidence macros holes template →
      (SupportedTemplateCopySpecEmptyRenames macros holes template ∧
        SupportedTemplate.neutral macros template) :=
    SupportedTemplate.rec (motive_1 := motive1) (motive_2 := motive2)
    (fun atom => fun ev =>
      ⟨supportedTemplateCopySpec_literal_of_evidence macros holes atom ev,
        by simp [SupportedTemplate.neutral]⟩)
    (fun name => fun ev =>
      ⟨supportedTemplateCopySpec_hole_of_evidence macros holes name ev,
        by simp [SupportedTemplate.neutral]⟩)
    (fun items => fun childrenIH => fun ev => by
      cases ev with
      | list _ headSafe allEvidence =>
          obtain ⟨allNeutral, allCopies⟩ := childrenIH allEvidence
          have neutral : SupportedTemplate.neutral macros (.list items) := by
            simp only [SupportedTemplate.neutral]
            exact ⟨headSafe, allNeutral⟩
          constructor
          · intro fuel origin fresh
            cases fuel with
            | zero =>
                intro copied final accepted
                simp [copyWithMacros, operations] at accepted
            | succ fuel =>
                exact templateCopyCorresponds_nested_list macros fuel origin holes [] fresh
                  items neutral (allCopies fuel origin fresh)
          · exact neutral)
    (fun name => fun ev => by
      cases ev with
      | addDup _ captured plusNotMacro plusNotHole lookupHole =>
          constructor
          · intro fuel origin fresh copied final accepted
            by_cases enough : 5 ≤ fuel
            · exact templateCopyCorresponds_addDup_symbolicFuel macros fuel origin
                fresh holes name captured plusNotMacro plusNotHole lookupHole enough
                copied final accepted
            · have acceptedRaw :
                  copyWithMacros macros fuel origin holes [] fresh
                    (.list [.atom ⟨"+", none, 0⟩,
                      .atom ⟨name, none, 1⟩, .atom ⟨name, none, 2⟩]) =
                    some (copied, final) := by
                  simpa [SupportedTemplate.toTree] using accepted
              cases fuel with
              | zero => simp [copyWithMacros, operations] at acceptedRaw
              | succ childFuel =>
                  have rootHeadSafe : CMacroCopy.counterNeutralListHead macros
                      [.atom ⟨"+", none, 0⟩, .atom ⟨name, none, 1⟩,
                        .atom ⟨name, none, 2⟩] = true := by
                    simp [CMacroCopy.counterNeutralListHead, plusNotMacro] <;> decide
                  obtain ⟨copiedItems, manyAccepted, _⟩ :=
                    copyWithMacros_addDup_to_copyMany macros childFuel origin holes
                      [] fresh name rootHeadSafe copied final acceptedRaw
                  have minimum := copyManyWithMacros_requires_fuel macros childFuel
                    origin holes [] fresh
                    [.atom ⟨"+", none, 0⟩,
                      .atom ⟨name, none, 1⟩, .atom ⟨name, none, 2⟩]
                    copiedItems final manyAccepted
                  have childTooSmall : childFuel < 4 := by omega
                  simp at minimum
                  omega
          · simpa [SupportedTemplate.neutral] using plusNotMacro)
    (fun nilEvidence => by
      change ((∀ item ∈ ([] : List SupportedTemplate),
            SupportedTemplate.neutral macros item) ∧
          ∀ fuel origin fresh,
            TemplateCopiesCorresponds macros fuel origin holes [] fresh [])
      constructor
      · intro item member
        simp at member
      · intro fuel origin fresh copied final accepted
        cases fuel with
        | zero => simp [copyManyWithMacros, operations] at accepted
        | succ fuel =>
            simp [copyManyWithMacros, operations] at accepted
            rcases accepted with ⟨rfl, rfl⟩
            rfl)
    (fun head => fun tail => fun headIH => fun tailIH => fun allEvidence => by
      have headResult := headIH (allEvidence head (by simp))
      have tailResult := tailIH
        (fun item member => allEvidence item (by simp [member]))
      constructor
      · intro item member
        simp only [List.mem_cons] at member
        rcases member with same | member
        · cases same
          exact headResult.2
        · exact tailResult.1 item member
      · intro fuel origin fresh
        cases fuel with
        | zero =>
            intro copied final accepted
            simp [copyManyWithMacros, operations] at accepted
        | succ fuel =>
            exact templateCopiesCorresponds_cons_succ macros fuel origin holes [] fresh
              head tail (headResult.1 fuel origin fresh)
              (fun middle => tailResult.2 fuel origin middle))
    template
  exact go evidence

theorem supportedTemplateCopySpec_of_evidence
    (macros : List String) (holes : Holes) (template : SupportedTemplate)
    (evidence : SupportedTemplateCopyEvidence macros holes template) :
    SupportedTemplateCopySpecEmptyRenames macros holes template := by
  exact (supportedTemplateCopyBundle_of_evidence macros holes template evidence).1

theorem templateListCertificateSucc_of_recursiveEvidence
    (macros : List String) (origin : Nat) (holes : Holes) (fresh : Nat)
    (templates : List SupportedTemplate)
    (evidence : ∀ item ∈ templates,
      SupportedTemplateCopyEvidence macros holes item) :
    TemplateListCertificateSucc macros 1 origin holes [] fresh templates := by
  apply templateListCertificateSucc_of_specs
  intro item member fuel nextFresh
  exact supportedTemplateCopySpec_of_evidence macros holes item (evidence item member)
    fuel origin nextFresh

theorem classifySupportedTemplate_addDup_copySpec
    (macros : List String) (captured : Tree)
    (plusNotMacro : macros.contains "+" = false)
    (plusNotHole : (lookup "+" [("x", captured)]).isNone = true) :
    SupportedTemplateCopySpecEmptyRenames macros [("x", captured)]
      (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]) := by
  have classified := classifySupportedTemplate_addDup macros captured plusNotMacro plusNotHole
  exact supportedTemplateCopySpec_of_evidence macros [("x", captured)]
    (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"])
    (by
      have generated := classifySupportedTemplate_sound macros [("x", captured)]
        (SupportedTemplate.toTree (.addDup "x"))
        (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]) classified
      exact generated.2)

theorem matchRule_to_classifiedTemplateCertificate
    (rule input : Tree) (holes : Holes) (rawTemplate : Tree)
    (matched : matchRule rule input = some (holes, rawTemplate))
    (macros : List String) (origin fresh : Nat)
    (classified : classifySupportedTemplate macros holes rawTemplate = some template) :
    SupportedTemplate.shapeCorresponds template rawTemplate ∧
      SupportedTemplateCopySpecEmptyRenames macros holes template := by
  obtain ⟨shape, evidence⟩ := classifySupportedTemplate_sound macros holes
    rawTemplate template classified
  exact ⟨shape, supportedTemplateCopySpec_of_evidence macros holes template evidence⟩

/-- If a successful match returns a template in the recursive supported
    grammar, the classifier can generate its copy evidence from the raw
    template directly. The shape premise permits token-distinct hole uses. -/
theorem matchRule_to_classifiedTemplate_of_evidence
    (rule input : Tree) (holes : Holes) (rawTemplate : Tree)
    (matched : matchRule rule input = some (holes, rawTemplate))
    (macros : List String) (template : SupportedTemplate)
    (evidence : SupportedTemplateCopyEvidence macros holes template)
    (shape : SupportedTemplate.shapeCorresponds template rawTemplate) :
    ∃ generated,
      matchRule rule input = some (holes, rawTemplate) ∧
      classifySupportedTemplate macros holes rawTemplate = some generated ∧
      SupportedTemplate.shapeCorresponds generated rawTemplate ∧
      SupportedTemplateCopyEvidence macros holes generated := by
  obtain ⟨generated, classified, generatedShape⟩ :=
    classifySupportedTemplate_complete macros holes template evidence rawTemplate shape
  obtain ⟨_, generatedEvidence⟩ :=
    classifySupportedTemplate_sound macros holes rawTemplate generated classified
  exact ⟨generated, matched, classified, generatedShape, generatedEvidence⟩

/-- A successful matcher result whose C copier dispatch is counter-neutral is
    classified and supplied with recursive copy evidence automatically. -/
theorem matchRule_to_classifiedTemplate_of_counterNeutralTree
    (rule input : Tree) (holes : Holes) (rawTemplate : Tree)
    (matched : matchRule rule input = some (holes, rawTemplate))
    (macros : List String)
    (safe : CMacroCopy.CounterNeutralTree macros rawTemplate) :
    ∃ generated,
      matchRule rule input = some (holes, rawTemplate) ∧
      classifySupportedTemplate macros holes rawTemplate = some generated ∧
      SupportedTemplate.shapeCorresponds generated rawTemplate ∧
      SupportedTemplateCopyEvidence macros holes generated := by
  obtain ⟨generated, classified, shape, evidence⟩ :=
    classifySupportedTemplate_of_counterNeutralTree macros holes rawTemplate safe
  exact ⟨generated, matched, classified, shape, evidence⟩

/-- Lift the automatic classifier to an all-fuel copy specification for every
    counter-neutral successful match template. -/
theorem matchRule_to_counterNeutralTemplateCopySpec
    (rule input : Tree) (holes : Holes) (rawTemplate : Tree)
    (matched : matchRule rule input = some (holes, rawTemplate))
    (macros : List String) (safe : CMacroCopy.CounterNeutralTree macros rawTemplate) :
    ∃ template,
      classifySupportedTemplate macros holes rawTemplate = some template ∧
      SupportedTemplate.shapeCorresponds template rawTemplate ∧
      SupportedTemplateCopySpecEmptyRenames macros holes template := by
  obtain ⟨template, _, classified, shape, evidence⟩ :=
    matchRule_to_classifiedTemplate_of_counterNeutralTree rule input holes rawTemplate
      matched macros safe
  exact ⟨template, classified, shape,
    supportedTemplateCopySpec_of_evidence macros holes template evidence⟩

/-- Construct a typed step directly from recursive syntactic evidence for the
    matched template. The copy certificate is generated at the root's actual
    fuel, origin, holes, and fresh counter. -/
def CTypedStep.ofRoot_withTemplateEvidence
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (templateShape : root.template = SupportedTemplate.toTree template)
    (evidence : SupportedTemplateCopyEvidence (macroNames ruleSet)
      root.holes template)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputTree : Tree)
    (typedOutputCorresponds : corresponds outputTree typed.output.erase)
    (typedOutputTree : supportedCopy root.holes root.origin template =
      some outputTree)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  apply CTypedStep.ofRoot_withTemplateCertificate ruleSet corresponds source target
    arguments result fuel fresh input output final root template templateShape typed
    outputTree typedOutputCorresponds typedOutputTree
    (supportedTemplateCopySpec_of_evidence (macroNames ruleSet) root.holes template
      evidence fuel root.origin fresh)
    duplicatedHole freshBinder

theorem copyWithMacros_shapeCorresponds_of_evidence
    (macros : List String) (holes : Holes) (template : SupportedTemplate)
    (raw : Tree) (evidence : SupportedTemplateCopyEvidence macros holes template)
    (neutral : SupportedTemplate.neutral macros template)
    (shape : SupportedTemplate.shapeCorresponds template raw) :
    ∀ fuel origin fresh copied final,
      copyWithMacros macros fuel origin holes [] fresh raw = some (copied, final) →
      supportedCopy holes origin template = some copied := by
  let motive1 := fun template : SupportedTemplate =>
      ∀ raw, SupportedTemplateCopyEvidence macros holes template →
        SupportedTemplate.neutral macros template →
        SupportedTemplate.shapeCorresponds template raw →
        ∀ fuel origin fresh copied final,
          copyWithMacros macros fuel origin holes [] fresh raw = some (copied, final) →
          supportedCopy holes origin template = some copied
  let motive2 := fun templates : List SupportedTemplate =>
      ∀ rawTrees,
        (∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item) →
        (∀ item ∈ templates, SupportedTemplate.neutral macros item) →
        SupportedTemplate.shapeCorrespondsTrees templates rawTrees →
        ∀ fuel origin fresh copied final,
          copyManyWithMacros macros fuel origin holes [] fresh rawTrees =
            some (copied, final) →
          supportedCopies holes origin templates = some copied
  let go := SupportedTemplate.rec (motive_1 := motive1) (motive_2 := motive2)
    (fun atom => fun raw => fun ev => fun neutral shape => by
      cases ev with
      | literal _ notHole =>
          intro fuel origin fresh copied final accepted
          cases fuel with
          | zero => simp [copyWithMacros, operations] at accepted
          | succ fuel =>
              cases raw with
              | atom candidate =>
                  simp only [SupportedTemplate.shapeCorresponds] at shape
                  have rawShape : SupportedTemplate.shapeCorresponds
                      (.literal atom) (.atom candidate) := by
                    simpa [SupportedTemplate.shapeCorresponds] using shape
                  have copiedRaw := copyWithMacros_literal_shapeCorresponds macros fuel
                    origin holes fresh atom candidate rawShape
                    (by simpa [shape.1] using notHole)
                  rw [copiedRaw] at accepted
                  cases accepted
                  simp [supportedCopy]
              | list items => simp [SupportedTemplate.shapeCorresponds] at shape)
    (fun name => fun raw => fun ev => fun neutral shape => by
      cases ev with
      | hole _ captured lookupHole =>
          intro fuel origin fresh copied final accepted
          cases fuel with
          | zero => simp [copyWithMacros, operations] at accepted
          | succ fuel =>
              cases raw with
              | atom candidate =>
                  simp only [SupportedTemplate.shapeCorresponds] at shape
                  have rawShape : SupportedTemplate.shapeCorresponds
                      (.hole name) (.atom candidate) := by
                    simpa [SupportedTemplate.shapeCorresponds] using shape
                  have copiedRaw := copyWithMacros_hole_shapeCorresponds macros fuel
                    origin fresh holes name candidate captured rawShape lookupHole
                  rw [copiedRaw] at accepted
                  cases accepted
                  simp [supportedCopy, lookupHole]
              | list items => simp [SupportedTemplate.shapeCorresponds] at shape)
    (fun items => fun childrenIH => fun raw => fun ev => fun neutral shape => by
      cases ev with
      | list _ canonicalSafe childEvidence =>
          have neutralFacts :
              CMacroCopy.counterNeutralListHead macros (SupportedTemplate.toTrees items) = true ∧
                ∀ item ∈ items, SupportedTemplate.neutral macros item := by
            simpa [SupportedTemplate.neutral] using neutral
          have rawSafe := counterNeutralListHead_of_shapeCorresponds macros items
            (match raw with | .list children => children | _ => []) (by
              cases raw with
              | list children => simpa [SupportedTemplate.shapeCorresponds] using shape
              | atom atom => simp [SupportedTemplate.shapeCorresponds] at shape)
            (by exact neutralFacts.1)
          intro fuel origin fresh copied final accepted
          cases fuel with
          | zero => simp [copyWithMacros, operations] at accepted
          | succ fuel =>
              cases raw with
              | atom atom => simp [SupportedTemplate.shapeCorresponds] at shape
              | list children =>
                  obtain ⟨copiedChildren, childrenAccepted, outputShape⟩ :=
                    copyWithMacros_neutral_list_decomposition macros fuel origin holes []
                      fresh children rawSafe copied final accepted
                  have childrenCorrespond := childrenIH children childEvidence
                    neutralFacts.2 (by simpa [SupportedTemplate.shapeCorresponds] using shape)
                    fuel origin fresh copiedChildren final childrenAccepted
                  rw [outputShape]
                  simp [supportedCopy, childrenCorrespond])
    (fun name => fun raw => fun ev => fun neutral shape => by
      cases ev with
      | addDup _ captured plusNotMacro plusNotHole lookupHole =>
          cases raw with
          | atom atom => simp [SupportedTemplate.shapeCorresponds] at shape
          | list rawItems =>
              have shape' := shape
              simp only [SupportedTemplate.shapeCorresponds] at shape'
              cases rawItems with
              | nil => simp [SupportedTemplate.shapeCorresponds] at shape'
              | cons head tail =>
                  cases tail with
                  | nil => simp [SupportedTemplate.shapeCorresponds] at shape'
                  | cons left tail =>
                      cases tail with
                      | nil => simp [SupportedTemplate.shapeCorresponds] at shape'
                      | cons right extra =>
                          cases extra with
                          | nil =>
                            cases head with
                            | list nested => simp [SupportedTemplate.shapeCorresponds] at shape'
                            | atom head =>
                              cases left with
                              | list nested => simp [SupportedTemplate.shapeCorresponds] at shape'
                              | atom left =>
                                cases right with
                                | list nested => simp [SupportedTemplate.shapeCorresponds] at shape'
                                | atom right =>
                                  simp [SupportedTemplate.shapeCorresponds] at shape'
                                  rcases shape' with ⟨headName, headToken, leftName, rightName⟩
                                  intro fuel origin fresh copied final accepted
                                  by_cases enough : 5 ≤ fuel
                                  · have result := copyWithMacros_neutral_leafList_shape_corresponds
                                      macros origin holes fresh
                                      [.literal ⟨"+", none, 0⟩, .hole name, .hole name]
                                      [.atom head, .atom left, .atom right] fuel
                                      (by simpa using enough)
                                      (by
                                        have neutralPlus : macros.contains "+" = false := by
                                          simpa [SupportedTemplate.neutral] using neutral
                                        simp [CMacroCopy.counterNeutralListHead, headName,
                                          headToken, neutralPlus] <;> decide)
                                      (by simp [SupportedTemplate.shapeCorrespondsTrees,
                                        SupportedTemplate.shapeCorresponds, headName,
                                        headToken, leftName, rightName])
                                      (by
                                        intro item member
                                        have member' : item = .literal ⟨"+", none, 0⟩ ∨
                                            item = .hole name := by simpa using member
                                        rcases member' with plus | hole
                                        · cases plus
                                          exact Or.inl ⟨_, rfl, plusNotMacro, plusNotHole⟩
                                        · cases hole
                                          exact Or.inr ⟨name, rfl, captured, lookupHole⟩)
                                      copied final (by simpa [SupportedTemplate.toTree] using accepted)
                                    simpa [supportedCopy, supportedCopies, lookupHole] using result
                                  · have acceptedRaw : copyWithMacros macros fuel origin holes [] fresh
                                      (.list [.atom head, .atom left, .atom right]) =
                                        some (copied, final) := by
                                      simpa [SupportedTemplate.toTree] using accepted
                                    cases fuel with
                                    | zero => simp [copyWithMacros, operations] at acceptedRaw
                                    | succ childFuel =>
                                        have safe : CMacroCopy.counterNeutralListHead macros
                                            [.atom head, .atom left, .atom right] = true := by
                                          have neutralPlus : macros.contains "+" = false := by
                                            simpa [SupportedTemplate.neutral] using neutral
                                          simp [CMacroCopy.counterNeutralListHead, headName,
                                            headToken, neutralPlus] <;> decide
                                        obtain ⟨items, manyAccepted, _⟩ :=
                                          copyWithMacros_neutral_list_decomposition macros childFuel
                                            origin holes [] fresh _ safe copied final acceptedRaw
                                        have minimum := copyManyWithMacros_requires_fuel macros
                                          childFuel origin holes [] fresh
                                          [.atom head, .atom left, .atom right] items final manyAccepted
                                        have small : childFuel < 4 := by omega
                                        simp at minimum
                                        omega
                          | cons _ _ => simp [SupportedTemplate.shapeCorresponds] at shape'
      )
    (fun rawTrees => fun evidence => fun neutral => fun shape => by
      intro fuel origin fresh copied final accepted
      cases rawTrees with
      | nil =>
          cases fuel with
          | zero => simp [copyManyWithMacros, operations] at accepted
          | succ fuel =>
              simp [copyManyWithMacros, operations] at accepted
              rcases accepted with ⟨rfl, rfl⟩
              rfl
      | cons head tail => simp [SupportedTemplate.shapeCorrespondsTrees] at shape)
    (fun head => fun tail => fun headIH => fun tailIH => fun rawTrees =>
      fun evidence => fun neutral => fun shape => by
        cases rawTrees with
        | nil => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
        | cons rawHead rawTail =>
            simp only [SupportedTemplate.shapeCorrespondsTrees] at shape
            rcases shape with ⟨headShape, tailShape⟩
            intro fuel origin fresh copied final accepted
            cases fuel with
            | zero => simp [copyManyWithMacros, operations] at accepted
            | succ fuel =>
                obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, outputShape⟩ :=
                  copyManyWithMacros_cons_parts_succ macros fuel origin holes [] fresh
                    rawHead rawTail copied final accepted
                have headCorresponds := headIH rawHead (evidence head (by simp))
                  (neutral head (by simp)) headShape fuel origin fresh copiedHead middle
                  (by simpa [copyWithMacros] using headCopy)
                have tailCorresponds := tailIH rawTail
                  (fun item member => evidence item (by simp [member]))
                  (fun item member => neutral item (by simp [member])) tailShape
                  fuel origin middle copiedTail final tailCopy
                rw [outputShape]
                simp [supportedCopies, headCorresponds, tailCorresponds])
    template
  exact go raw evidence neutral shape

theorem copyWithMacros_shapeCorresponds_from_evidence
    (macros : List String) (holes : Holes) (template : SupportedTemplate)
    (raw : Tree) (evidence : SupportedTemplateCopyEvidence macros holes template)
    (shape : SupportedTemplate.shapeCorresponds template raw) :
    ∀ fuel origin fresh copied final,
      copyWithMacros macros fuel origin holes [] fresh raw = some (copied, final) →
      supportedCopy holes origin template = some copied := by
  have bundle := supportedTemplateCopyBundle_of_evidence macros holes template evidence
  exact copyWithMacros_shapeCorresponds_of_evidence macros holes template raw evidence
    bundle.2 shape

/-- Lift recursive template evidence from one tree to a whole successful
    list copy. The theorem preserves the exact symbolic fuel and fresh-counter
    threading used by `copyManyWithMacros`. -/
theorem copyManyWithMacros_shapeCorresponds_of_evidence
    (macros : List String) (holes : Holes) (templates : List SupportedTemplate)
    (rawTrees : List Tree)
    (evidence : ∀ item ∈ templates,
      SupportedTemplateCopyEvidence macros holes item)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates rawTrees) :
    ∀ fuel origin fresh copied final,
      copyManyWithMacros macros fuel origin holes [] fresh rawTrees =
        some (copied, final) →
      supportedCopies holes origin templates = some copied := by
  induction templates generalizing rawTrees with
  | nil =>
      intro fuel origin fresh copied final accepted
      cases rawTrees with
      | nil =>
          cases fuel with
          | zero => simp [copyManyWithMacros, operations] at accepted
          | succ fuel =>
              simp [copyManyWithMacros, operations] at accepted
              rcases accepted with ⟨rfl, rfl⟩
              rfl
      | cons head tail => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
  | cons template templates ih =>
      cases rawTrees with
      | nil => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
      | cons rawHead rawTail =>
          rw [SupportedTemplate.shapeCorrespondsTrees.eq_2] at shape
          intro fuel origin fresh copied final accepted
          cases fuel with
          | zero => simp [copyManyWithMacros, operations] at accepted
          | succ fuel =>
              obtain ⟨copiedHead, copiedTail, middle, headCopy, tailCopy, outputShape⟩ :=
                copyManyWithMacros_cons_parts_succ macros fuel origin holes [] fresh rawHead
                  rawTail copied final accepted
              have headCorresponds := copyWithMacros_shapeCorresponds_from_evidence
                macros holes template rawHead (evidence template (by simp)) shape.1
                fuel origin fresh copiedHead middle (by
                  simpa [copyWithMacros] using headCopy)
              have tailEvidence : ∀ item ∈ templates,
                  SupportedTemplateCopyEvidence macros holes item := by
                intro item member
                exact evidence item (by simp [member])
              have tailCorresponds := ih rawTail tailEvidence shape.2
                fuel origin middle copiedTail final tailCopy
              rw [outputShape]
              simp [supportedCopies, headCorresponds, tailCorresponds]

/-- Empty-case `match` syntax is copied as an ordinary two-item list. Its
reserved head is therefore handled through the list copier directly, without
pretending the list satisfies the counter-neutral-head predicate. -/
theorem copyWithMacros_emptyMatch_shapeCorresponds
    (macros : List String) (origin : Nat) (holes : Holes) (fresh fuel : Nat)
    (matchHead : Atom) (scrutineeTemplate : SupportedTemplate)
    (rawScrutinee : Tree)
    (matchForm : matchHead.name = "match")
    (matchNotMacro : macros.contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name holes).isNone = true)
    (scrutineeEvidence : SupportedTemplateCopyEvidence macros holes scrutineeTemplate)
    (scrutineeShape : SupportedTemplate.shapeCorresponds scrutineeTemplate rawScrutinee)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.list [.atom matchHead, rawScrutinee]) = some (copied, final)) :
    supportedCopy holes origin (.list [.literal matchHead, scrutineeTemplate]) =
      some copied := by
  have listEvidence : ∀ item ∈ [.literal matchHead, scrutineeTemplate],
      SupportedTemplateCopyEvidence macros holes item := by
    intro item member
    simp at member
    rcases member with rfl | rfl
    · exact .literal matchHead (by simpa [matchForm] using matchNotHole)
    · exact scrutineeEvidence
  have listShape : SupportedTemplate.shapeCorrespondsTrees
      [.literal matchHead, scrutineeTemplate] [.atom matchHead, rawScrutinee] := by
    simp [SupportedTemplate.shapeCorrespondsTrees, SupportedTemplate.shapeCorresponds,
      scrutineeShape]
  have acceptedMany : ∃ copiedItems,
      copyManyWithMacros macros fuel origin holes [] fresh
        [.atom matchHead, rawScrutinee] = some (copiedItems, final) ∧
      copied = .list copiedItems := by
    have expanded := accepted
    change (operations macros (fuel + 1)).copy origin holes [] fresh
      (.list [.atom matchHead, rawScrutinee]) = some (copied, final) at expanded
    rw [copyWithMacros_empty_match_uses_copyMany macros fuel origin holes [] fresh
      matchHead rawScrutinee matchForm matchNotMacro matchNotHole] at expanded
    cases manyResult : (operations macros fuel).copyMany origin holes [] fresh
        [.atom matchHead, rawScrutinee] with
    | none => simp [manyResult] at expanded
    | some pair =>
        rcases pair with ⟨copiedItems, copiedFinal⟩
        rw [manyResult] at expanded
        simp only [Option.bind_some] at expanded
        have outputEq' : (.list copiedItems, copiedFinal) = (copied, final) := by
          simpa using expanded
        rcases Prod.mk.inj outputEq' with ⟨copiedEq, finalEq⟩
        subst copied
        subst final
        have manyAccepted : copyManyWithMacros macros fuel origin holes [] fresh
            [.atom matchHead, rawScrutinee] = some (copiedItems, copiedFinal) := by
          simpa [copyManyWithMacros] using manyResult
        exact ⟨copiedItems, manyAccepted, rfl⟩
  obtain ⟨copiedItems, manyAccepted, outputShape⟩ := acceptedMany
  have copiedCorresponds := copyManyWithMacros_shapeCorresponds_of_evidence
    macros holes [.literal matchHead, scrutineeTemplate]
    [.atom matchHead, rawScrutinee] listEvidence listShape fuel origin fresh
    copiedItems final manyAccepted
  simpa [supportedCopy, copiedCorresponds, outputShape]

/-- The hole-headed empty-case path uses the same general list-copy theorem,
but its head is represented by a hole template rather than a literal. -/
theorem copyWithMacros_emptyMatch_hole_shapeCorresponds
    (macros : List String) (origin : Nat) (holes : Holes) (fresh fuel : Nat)
    (matchHead : Atom) (scrutineeTemplate : SupportedTemplate)
    (rawScrutinee replacement : Tree)
    (matchForm : matchHead.name = "match")
    (matchHole : lookup matchHead.name holes = some replacement)
    (scrutineeEvidence : SupportedTemplateCopyEvidence macros holes scrutineeTemplate)
    (scrutineeShape : SupportedTemplate.shapeCorresponds scrutineeTemplate rawScrutinee)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.list [.atom matchHead, rawScrutinee]) = some (copied, final)) :
    supportedCopy holes origin (.list [.hole matchHead.name, scrutineeTemplate]) =
      some copied := by
  have listEvidence : ∀ item ∈ [.hole matchHead.name, scrutineeTemplate],
      SupportedTemplateCopyEvidence macros holes item := by
    intro item member
    simp at member
    rcases member with rfl | rfl
    · exact .hole matchHead.name replacement matchHole
    · exact scrutineeEvidence
  have listShape : SupportedTemplate.shapeCorrespondsTrees
      [.hole matchHead.name, scrutineeTemplate] [.atom matchHead, rawScrutinee] := by
    simp [SupportedTemplate.shapeCorrespondsTrees, SupportedTemplate.shapeCorresponds,
      scrutineeShape]
  have acceptedMany : ∃ copiedItems,
      copyManyWithMacros macros fuel origin holes [] fresh
        [.atom matchHead, rawScrutinee] = some (copiedItems, final) ∧
      copied = .list copiedItems := by
    have expanded := accepted
    change (operations macros (fuel + 1)).copy origin holes [] fresh
      (.list [.atom matchHead, rawScrutinee]) = some (copied, final) at expanded
    rw [copyWithMacros_substituted_empty_match_uses_copyMany macros fuel origin holes []
      fresh matchHead rawScrutinee replacement matchForm matchHole] at expanded
    cases manyResult : (operations macros fuel).copyMany origin holes [] fresh
        [.atom matchHead, rawScrutinee] with
    | none => simp [manyResult] at expanded
    | some pair =>
        rcases pair with ⟨copiedItems, copiedFinal⟩
        rw [manyResult] at expanded
        simp only [Option.bind_some] at expanded
        have outputEq' : (.list copiedItems, copiedFinal) = (copied, final) := by
          simpa using expanded
        rcases Prod.mk.inj outputEq' with ⟨copiedEq, finalEq⟩
        subst copied
        subst final
        have manyAccepted : copyManyWithMacros macros fuel origin holes [] fresh
            [.atom matchHead, rawScrutinee] = some (copiedItems, copiedFinal) := by
          simpa [copyManyWithMacros] using manyResult
        exact ⟨copiedItems, manyAccepted, rfl⟩
  obtain ⟨copiedItems, manyAccepted, outputShape⟩ := acceptedMany
  have copiedCorresponds := copyManyWithMacros_shapeCorresponds_of_evidence
    macros holes [.hole matchHead.name, scrutineeTemplate]
    [.atom matchHead, rawScrutinee] listEvidence listShape fuel origin fresh
    copiedItems final manyAccepted
  simpa [supportedCopy, copiedCorresponds, outputShape]

/-- When `match` is itself a macro name, the two-item form follows the macro
root-call path: the literal head is stamped with the current origin and the
scrutinee is copied as an argument. The same recursive evidence therefore
proves correspondence with a literal-headed supported list. -/
theorem copyWithMacros_emptyMatch_macro_shapeCorresponds
    (macros : List String) (origin : Nat) (holes : Holes) (fresh fuel : Nat)
    (matchHead : Atom) (scrutineeTemplate : SupportedTemplate)
    (rawScrutinee : Tree)
    (matchForm : matchHead.name = "match")
    (matchIsMacro : macros.contains matchHead.name = true)
    (matchNotHole : (lookup matchHead.name holes).isNone = true)
    (scrutineeEvidence : SupportedTemplateCopyEvidence macros holes scrutineeTemplate)
    (scrutineeShape : SupportedTemplate.shapeCorresponds scrutineeTemplate rawScrutinee)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.list [.atom matchHead, rawScrutinee]) = some (copied, final)) :
    supportedCopy holes origin (.list [.literal matchHead, scrutineeTemplate]) =
      some copied := by
  obtain ⟨copiedArguments, argumentsAccepted, outputShape⟩ :=
    copyWithMacros_root_macro_call_parts macros fuel origin holes [] fresh final matchHead
      [rawScrutinee] copied matchIsMacro matchNotHole accepted
  have argumentsShape : SupportedTemplate.shapeCorrespondsTrees
      [scrutineeTemplate] [rawScrutinee] := by
    simpa [SupportedTemplate.shapeCorrespondsTrees] using scrutineeShape
  have argumentsEvidence : ∀ item ∈ [scrutineeTemplate],
      SupportedTemplateCopyEvidence macros holes item := by
    intro item member
    simp at member
    subst item
    exact scrutineeEvidence
  have argumentsCorrespond := copyManyWithMacros_shapeCorresponds_of_evidence
    macros holes [scrutineeTemplate] [rawScrutinee] argumentsEvidence argumentsShape
    fuel origin fresh copiedArguments final argumentsAccepted
  simpa [supportedCopy, supportedCopies, argumentsCorrespond, outputShape]

/-- Resolve all three C dispatch paths for an empty-case `match` from the
    actual macro and hole environments. The resulting supported output uses a
    hole head exactly when lookup substitutes the head; otherwise it uses a
    literal head (whether C copies it in the macro-call or ordinary-list
    branch). -/
theorem copyWithMacros_emptyMatch_dispatch_shapeCorresponds
    (macros : List String) (origin : Nat) (holes : Holes) (fresh fuel : Nat)
    (matchHead : Atom) (scrutineeTemplate : SupportedTemplate)
    (rawScrutinee : Tree)
    (matchForm : matchHead.name = "match")
    (scrutineeEvidence : SupportedTemplateCopyEvidence macros holes scrutineeTemplate)
    (scrutineeShape : SupportedTemplate.shapeCorresponds scrutineeTemplate rawScrutinee)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.list [.atom matchHead, rawScrutinee]) = some (copied, final)) :
    (∃ replacement, lookup matchHead.name holes = some replacement ∧
      supportedCopy holes origin (.list [.hole matchHead.name, scrutineeTemplate]) =
        some copied) ∨
    (lookup matchHead.name holes = none ∧
      supportedCopy holes origin (.list [.literal matchHead, scrutineeTemplate]) =
        some copied) := by
  cases lookupHead : lookup matchHead.name holes with
  | some replacement =>
      exact Or.inl ⟨replacement, rfl,
        copyWithMacros_emptyMatch_hole_shapeCorresponds macros origin holes fresh fuel
          matchHead scrutineeTemplate rawScrutinee replacement matchForm lookupHead
          scrutineeEvidence scrutineeShape copied final accepted⟩
  | none =>
      right
      have notHole : (lookup matchHead.name holes).isNone = true := by
        simp [lookupHead]
      have copiedCorresponds :
          supportedCopy holes origin (.list [.literal matchHead, scrutineeTemplate]) =
            some copied := by
        by_cases macroHead : macros.contains matchHead.name = true
        · exact copyWithMacros_emptyMatch_macro_shapeCorresponds macros origin holes
            fresh fuel matchHead scrutineeTemplate rawScrutinee matchForm macroHead
            notHole scrutineeEvidence scrutineeShape copied final accepted
        · have notMacro : macros.contains matchHead.name = false := by
            cases h : macros.contains matchHead.name <;> simp_all
          exact copyWithMacros_emptyMatch_shapeCorresponds macros origin holes fresh fuel
            matchHead scrutineeTemplate rawScrutinee matchForm notMacro notHole
            scrutineeEvidence scrutineeShape copied final accepted
      exact ⟨rfl, copiedCorresponds⟩

/-- Build a typed root step for the zero-case-row `match` form directly from
    the successful root copy. This uses the dispatch theorem above to derive
    the actual output relation; only the typed interpretation of that output,
    hole-duplication contract, and scope boundary remain semantic inputs. -/
noncomputable def CTypedStep.withAutoEmptyMatchTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (matchHead : Atom) (rawScrutinee : Tree)
    (templateShape : root.template = .list [.atom matchHead, rawScrutinee])
    (matchForm : matchHead.name = "match")
    (scrutineeTemplate : SupportedTemplate)
    (scrutineeEvidence : SupportedTemplateCopyEvidence
      (macroNames ruleSet) root.holes scrutineeTemplate)
    (scrutineeShape : SupportedTemplate.shapeCorresponds scrutineeTemplate
      rawScrutinee)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputRelationOfRoute : ∀ tree,
      ((∃ replacement, lookup matchHead.name root.holes = some replacement ∧
          supportedCopy root.holes root.origin
            (.list [.hole matchHead.name, scrutineeTemplate]) = some tree) ∨
        (lookup matchHead.name root.holes = none ∧
          supportedCopy root.holes root.origin
            (.list [.literal matchHead, scrutineeTemplate]) = some tree)) →
      typedOutputCorresponds environment tree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedOutputCorresponds environment) source target
      arguments result := by
  have fuelPositive := NLisp.MacroReferenceModel.RootExpansionEvidence.fuel_positive root
  cases fuel with
  | zero => omega
  | succ childFuel =>
      have accepted : copyWithMacros (macroNames ruleSet) (childFuel + 1)
          root.origin root.holes [] fresh (.list [.atom matchHead, rawScrutinee]) =
          some (output, final) := by
        simpa [templateShape] using root.copied
      have outputRoute := copyWithMacros_emptyMatch_dispatch_shapeCorresponds
        (macroNames ruleSet) root.origin root.holes fresh childFuel matchHead
        scrutineeTemplate rawScrutinee matchForm scrutineeEvidence scrutineeShape
        output final accepted
      exact CTypedStep.ofRootWithScopeBoundary ruleSet
        (typedOutputCorresponds environment) source target arguments result
        (childFuel + 1) fresh input output final root typed
        (outputRelationOfRoute output outputRoute) duplicatedHole scopeBoundary

def CTypedStep.ofRoot_withClassifiedTemplate
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifySupportedTemplate (macroNames ruleSet) root.holes
      root.template = some template)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputTree : Tree)
    (typedOutputCorresponds : corresponds outputTree typed.output.erase)
    (typedOutputTree : supportedCopy root.holes root.origin template = some outputTree)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  obtain ⟨shape, evidence⟩ := classifySupportedTemplate_sound
    (macroNames ruleSet) root.holes root.template template classified
  have rawCopyCorresponds := copyWithMacros_shapeCorresponds_from_evidence
    (macroNames ruleSet) root.holes template root.template evidence shape fuel
    root.origin fresh output final root.copied
  have outputsEqual : output = outputTree := by
    have optionEq : some outputTree = some output :=
      typedOutputTree.symm.trans rawCopyCorresponds
    exact (Option.some.inj optionEq).symm
  apply CTypedStep.ofRoot ruleSet corresponds source target arguments result
    fuel fresh input output final root typed
  · simpa [outputsEqual] using typedOutputCorresponds
  · exact duplicatedHole
  · exact freshBinder

/-- Construct a typed C step for a counter-neutral matched template without
    asking the caller to supply the supported template, its recursive copy
    evidence, or the supported-copy output tree. The remaining semantic
    relation premise is stated against the classifier's generated result. -/
noncomputable def CTypedStep.ofRoot_withCounterNeutralTemplate
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (copySafe : CMacroCopy.CounterNeutralTree (macroNames ruleSet) root.template)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ template,
      classifySupportedTemplate (macroNames ruleSet) root.holes root.template =
        some template →
      ∀ outputTree, supportedCopy root.holes root.origin template = some outputTree →
        corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  let classified := classifySupportedTemplate_of_counterNeutralTree
    (macroNames ruleSet) root.holes root.template copySafe
  let template := Classical.choose classified
  have classifiedFacts := Classical.choose_spec classified
  rcases classifiedFacts with ⟨classified, shape, evidence⟩
  have copied := copyWithMacros_shapeCorresponds_from_evidence
    (macroNames ruleSet) root.holes template root.template evidence shape fuel
    root.origin fresh output final root.copied
  exact CTypedStep.ofRoot_withClassifiedTemplate ruleSet corresponds source target
    arguments result fuel fresh input output final root template classified typed output
    (typedOutputCorresponds template classified output copied) copied duplicatedHole freshBinder

/-- Build the root classification internally from recursive template evidence
    and a raw-shape witness, then discharge the copy correspondence at the
    root's symbolic fuel and counters. -/
noncomputable def CTypedStep.ofRoot_withEvidenceAndShape
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (evidence : SupportedTemplateCopyEvidence (macroNames ruleSet)
      root.holes template)
    (shape : SupportedTemplate.shapeCorresponds template root.template)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputTree : Tree)
    (typedOutputCorresponds : corresponds outputTree typed.output.erase)
    (typedOutputTree : supportedCopy root.holes root.origin template =
      some outputTree)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  let generated := Classical.choose
    (matchRule_to_classifiedTemplate_of_evidence root.rule input root.holes
      root.template root.matched (macroNames ruleSet) template evidence shape)
  have generatedFacts := Classical.choose_spec
    (matchRule_to_classifiedTemplate_of_evidence root.rule input root.holes
      root.template root.matched (macroNames ruleSet) template evidence shape)
  rcases generatedFacts with ⟨_matched, classified, generatedShape, generatedEvidence⟩
  have originalCopy := copyWithMacros_shapeCorresponds_from_evidence
    (macroNames ruleSet) root.holes template root.template evidence shape fuel
    root.origin fresh output final root.copied
  have generatedCopy := copyWithMacros_shapeCorresponds_from_evidence
    (macroNames ruleSet) root.holes generated root.template generatedEvidence
    generatedShape fuel root.origin fresh output final root.copied
  have outputTreeEq : outputTree = output :=
    Option.some.inj (typedOutputTree.symm.trans originalCopy)
  have generatedOutputTree : supportedCopy root.holes root.origin generated =
      some outputTree := by
    exact generatedCopy.trans (congrArg some outputTreeEq.symm)
  exact CTypedStep.ofRoot_withClassifiedTemplate ruleSet corresponds source target
    arguments result fuel fresh input output final root generated classified typed
    outputTree typedOutputCorresponds generatedOutputTree duplicatedHole freshBinder

/-- Recursive evidence also generates certificates at any symbolic fuel that
    satisfies the list's structural lower bound. -/
theorem templateListCertificateSucc_of_recursiveEvidence_of_fuelBound
    (macros : List String) (origin : Nat) (holes : Holes)
    (fuel fresh : Nat) (templates : List SupportedTemplate)
    (enoughFuel : templates.length + 1 ≤ fuel)
    (evidence : ∀ item ∈ templates,
      SupportedTemplateCopyEvidence macros holes item) :
    TemplateListCertificateSucc macros (fuel - templates.length) origin holes [] fresh
      templates := by
  apply templateListCertificateSucc_of_specs_of_fuelBound macros origin holes []
    (fuel - templates.length) fresh templates (by omega)
  intro item member copyFuel nextFresh
  exact supportedTemplateCopySpec_of_evidence macros holes item (evidence item member)
    copyFuel origin nextFresh

theorem templateListCertificate_of_recursiveEvidence
    (macros : List String) (origin : Nat) (holes : Holes) (fresh : Nat)
    (templates : List SupportedTemplate)
    (evidence : ∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item) :
    TemplateListCertificate macros (templates.length + 1) origin holes [] fresh templates := by
  have successor := templateListCertificateSucc_of_recursiveEvidence macros origin holes fresh
    templates evidence
  simpa [Nat.add_comm] using templateListCertificate_of_succCertificate macros 1 origin holes
    [] fresh templates successor

theorem templateListCertificate_of_recursiveEvidence_of_fuelBound
    (macros : List String) (origin : Nat) (holes : Holes)
    (fuel fresh : Nat) (templates : List SupportedTemplate)
    (enoughFuel : templates.length + 1 ≤ fuel)
    (evidence : ∀ item ∈ templates,
      SupportedTemplateCopyEvidence macros holes item) :
    TemplateListCertificate macros fuel origin holes [] fresh templates := by
  have successor := templateListCertificateSucc_of_recursiveEvidence_of_fuelBound
    macros origin holes fuel fresh templates enoughFuel evidence
  have converted := templateListCertificate_of_succCertificate macros
    (fuel - templates.length) origin holes [] fresh templates successor
  have fuelEq : fuel - templates.length + templates.length = fuel := by omega
  rw [fuelEq] at converted
  exact converted

theorem shapeCorrespondsTrees_length (templates : List SupportedTemplate)
    (trees : List Tree)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates trees) :
    templates.length = trees.length := by
  induction templates generalizing trees with
  | nil =>
      cases trees with
      | nil => rfl
      | cons head tail => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
  | cons head tail ih =>
      cases trees with
      | nil => simp [SupportedTemplate.shapeCorrespondsTrees] at shape
      | cons rawHead rawTail =>
          rw [SupportedTemplate.shapeCorrespondsTrees.eq_2] at shape
          simp [ih rawTail shape.2]

/-- A macro-headed C call copies its argument list through the macro dispatch
    branch. Given recursive evidence for those arguments, a successful copy at
    symbolic fuel agrees with the supported output. The fuel bound is derived
    from the successful C argument copy, using shape length preservation. -/
theorem copyWithMacros_root_macro_call_corresponds
    (macros : List String) (fuel origin : Nat) (holes : Holes) (fresh : Nat)
    (head : Atom) (arguments : List Tree) (templates : List SupportedTemplate)
    (known : macros.contains head.name = true)
    (headNotHole : (lookup head.name holes).isNone = true)
    (shape : SupportedTemplate.shapeCorrespondsTrees templates arguments)
    (evidence : ∀ item ∈ templates,
      SupportedTemplateCopyEvidence macros holes item)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.list (.atom head :: arguments)) = some (copied, final)) :
    supportedCopy holes origin (.list (.literal head :: templates)) = some copied := by
  obtain ⟨copiedArguments, argumentsAccepted, outputShape⟩ :=
    CMacroCopy.copyWithMacros_root_macro_call_parts macros fuel origin holes [] fresh final
      head arguments copied known headNotHole accepted
  have argumentsCorrespond := copyManyWithMacros_shapeCorresponds_of_evidence
    macros holes templates arguments evidence shape fuel origin fresh copiedArguments final
    argumentsAccepted
  rw [outputShape]
  simp [supportedCopy, supportedCopies, supportedCopy_literal, argumentsCorrespond]

/-- Fully automatic argument evidence for a macro-headed call whose argument
    trees are recursively counter-neutral. -/
theorem copyWithMacros_root_macro_call_of_counterNeutralArguments
    (macros : List String) (fuel origin : Nat) (holes : Holes) (fresh : Nat)
    (head : Atom) (arguments : List Tree)
    (known : macros.contains head.name = true)
    (headNotHole : (lookup head.name holes).isNone = true)
    (argumentsSafe : CMacroCopy.CounterNeutralTrees macros arguments)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.list (.atom head :: arguments)) = some (copied, final)) :
    ∃ templates,
      classifySupportedTemplates macros holes arguments = some templates ∧
      SupportedTemplate.shapeCorrespondsTrees templates arguments ∧
      (∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item) ∧
      supportedCopy holes origin (.list (.literal head :: templates)) = some copied := by
  obtain ⟨templates, classified, shape, evidence⟩ :=
    classifySupportedTemplates_of_counterNeutralTrees macros holes arguments argumentsSafe
  exact ⟨templates, classified, shape, evidence,
    copyWithMacros_root_macro_call_corresponds macros fuel origin holes fresh head
      arguments templates known headNotHole shape evidence copied final accepted⟩

/-- End-to-end `matchRule` result for macro-headed templates: neutral
    arguments are classified recursively, and every successful macro-copy at
    symbolic fuel is related to that generated supported output. -/
theorem matchRule_to_macroCallCopyEvidence
    (rule input : Tree) (holes : Holes) (head : Atom) (arguments : List Tree)
    (matched : matchRule rule input = some (holes, .list (.atom head :: arguments)))
    (macros : List String) (fuel origin fresh : Nat)
    (known : macros.contains head.name = true)
    (headNotHole : (lookup head.name holes).isNone = true)
    (argumentsSafe : CMacroCopy.CounterNeutralTrees macros arguments) :
    ∃ templates,
      classifySupportedTemplates macros holes arguments = some templates ∧
      SupportedTemplate.shapeCorrespondsTrees templates arguments ∧
      (∀ item ∈ templates, SupportedTemplateCopyEvidence macros holes item) ∧
      ∀ copied final,
        copyWithMacros macros (fuel + 1) origin holes [] fresh
          (.list (.atom head :: arguments)) = some (copied, final) →
        supportedCopy holes origin (.list (.literal head :: templates)) = some copied := by
  obtain ⟨templates, classified, shape, evidence⟩ :=
    classifySupportedTemplates_of_counterNeutralTrees macros holes arguments argumentsSafe
  refine ⟨templates, classified, shape, evidence, ?_⟩
  intro copied final accepted
  exact copyWithMacros_root_macro_call_corresponds macros fuel origin holes fresh head
    arguments templates known headNotHole shape evidence copied final accepted

theorem matchRule_to_recursiveMacroCallCopyEvidence
    (rule input : Tree) (holes : Holes) (head : Atom) (arguments : List Tree)
    (matched : matchRule rule input = some (holes, .list (.atom head :: arguments)))
    (macros : List String) (fuel origin fresh : Nat)
    (known : macros.contains head.name = true)
    (headNotHole : (lookup head.name holes).isNone = true)
    (templates : List SupportedTemplate)
    (argumentsEvidence :
      RecursiveMacroCopyListEvidence macros holes arguments templates) :
    classifyRecursiveMacroCopies macros holes arguments = some templates ∧
      SupportedTemplate.shapeCorrespondsTrees templates arguments ∧
      ∀ copied final,
        copyWithMacros macros (fuel + 1) origin holes [] fresh
          (.list (.atom head :: arguments)) = some (copied, final) →
        supportedCopy holes origin (.list (.literal head :: templates)) = some copied := by
  have argumentsClassified := RecursiveMacroCopyListEvidence.classifies
    macros holes arguments templates argumentsEvidence
  have argumentsShape := RecursiveMacroCopyListEvidence.shapeCorresponds
    macros holes arguments templates argumentsEvidence
  have callShape : SupportedTemplate.shapeCorrespondsTrees
      (.literal head :: templates) (.atom head :: arguments) := by
    simp only [SupportedTemplate.shapeCorrespondsTrees]
    exact ⟨by simp [SupportedTemplate.shapeCorresponds], argumentsShape⟩
  have callEvidence : RecursiveMacroCopyEvidence macros holes
      (.list (.atom head :: arguments)) (.list (.literal head :: templates)) :=
    .macroCall head arguments templates known headNotHole callShape argumentsEvidence
  refine ⟨argumentsClassified, argumentsShape, ?_⟩
  intro copied final accepted
  exact RecursiveMacroCopyEvidence.copyCorresponds macros holes
    (.list (.atom head :: arguments)) (.list (.literal head :: templates)) callEvidence
    (fuel + 1) origin fresh copied final accepted

/-- The successful recursive macro-call simulation also preserves the fresh
    counter. Package output correspondence and counter preservation together
    for the symbolic-fuel copy result. -/
theorem matchRule_to_recursiveMacroCallCopyResult
    (rule input : Tree) (holes : Holes) (head : Atom) (arguments : List Tree)
    (matched : matchRule rule input = some (holes, .list (.atom head :: arguments)))
    (macros : List String) (fuel origin fresh : Nat)
    (known : macros.contains head.name = true)
    (headNotHole : (lookup head.name holes).isNone = true)
    (templates : List SupportedTemplate)
    (argumentsEvidence :
      RecursiveMacroCopyListEvidence macros holes arguments templates)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) origin holes [] fresh
      (.list (.atom head :: arguments)) = some (copied, final)) :
    classifyRecursiveMacroCopies macros holes arguments = some templates ∧
      SupportedTemplate.shapeCorrespondsTrees templates arguments ∧
      supportedCopy holes origin (.list (.literal head :: templates)) = some copied ∧
      final = fresh := by
  have argumentsClassified := RecursiveMacroCopyListEvidence.classifies
    macros holes arguments templates argumentsEvidence
  have argumentsShape := RecursiveMacroCopyListEvidence.shapeCorresponds
    macros holes arguments templates argumentsEvidence
  have callShape : SupportedTemplate.shapeCorrespondsTrees
      (.literal head :: templates) (.atom head :: arguments) := by
    simp only [SupportedTemplate.shapeCorrespondsTrees]
    exact ⟨by simp [SupportedTemplate.shapeCorresponds], argumentsShape⟩
  have callEvidence : RecursiveMacroCopyEvidence macros holes
      (.list (.atom head :: arguments)) (.list (.literal head :: templates)) :=
    .macroCall head arguments templates known headNotHole callShape argumentsEvidence
  have result := RecursiveMacroCopyEvidence.copyResult macros holes
    (.list (.atom head :: arguments)) (.list (.literal head :: templates)) callEvidence
    (fuel + 1) origin fresh copied final accepted
  exact ⟨argumentsClassified, argumentsShape, result.1, result.2⟩

/-- For any successful `matchRule` result accepted by the recursive template
    classifier, generate its template and recursive copy evidence directly.
    The resulting correspondence covers arbitrary symbolic fuel and every
    initial rename environment that does not shadow a source atom name. -/
theorem matchRule_to_classifiedRecursiveCopyEvidence
    (rule input : Tree) (holes : Holes) (rawTemplate : Tree)
    (matched : matchRule rule input = some (holes, rawTemplate))
    (macros : List String)
    (classificationSucceeds :
      (classifyRecursiveMacroCopy macros holes rawTemplate).isSome = true) :
    ∃ template,
      matchRule rule input = some (holes, rawTemplate) ∧
      classifyRecursiveMacroCopy macros holes rawTemplate = some template ∧
      RecursiveMacroCopyEvidence macros holes rawTemplate template ∧
      ∀ fuel origin renames fresh copied final,
        NamesAvoidRenames (treeAtomNames rawTemplate) renames →
        copyWithMacros macros fuel origin holes renames fresh rawTemplate =
          some (copied, final) →
        supportedCopy holes origin template = some copied ∧ final = fresh := by
  cases classified : classifyRecursiveMacroCopy macros holes rawTemplate with
  | none => simp [classified] at classificationSucceeds
  | some template =>
      let evidence := classifyRecursiveMacroCopy_recursiveEvidence
        macros holes rawTemplate template classified
      refine ⟨template, ?_⟩
      constructor
      · exact matched
      constructor
      · rfl
      constructor
      · exact evidence
      intro fuel origin renames fresh copied final noShadow accepted
      exact RecursiveMacroCopyEvidence.copyResult_renames macros holes rawTemplate
        template evidence fuel origin renames fresh copied final noShadow accepted

/-- If a successful `matchRule` returns a counter-neutral template, recursive
    classification and the full symbolic copy result are generated without a
    separate classifier-success premise. -/
theorem matchRule_to_counterNeutralRecursiveCopyEvidence
    (rule input : Tree) (holes : Holes) (rawTemplate : Tree)
    (matched : matchRule rule input = some (holes, rawTemplate))
    (macros : List String)
    (templateSafe : CMacroCopy.CounterNeutralTree macros rawTemplate) :
    ∃ template,
      matchRule rule input = some (holes, rawTemplate) ∧
      classifyRecursiveMacroCopy macros holes rawTemplate = some template ∧
      RecursiveMacroCopyEvidence macros holes rawTemplate template ∧
      ∀ fuel origin renames fresh copied final,
        NamesAvoidRenames (treeAtomNames rawTemplate) renames →
        copyWithMacros macros fuel origin holes renames fresh rawTemplate =
          some (copied, final) →
        supportedCopy holes origin template = some copied ∧ final = fresh := by
  obtain ⟨template, classified, evidence⟩ :=
    classifyRecursiveMacroCopy_of_counterNeutralTree macros holes rawTemplate templateSafe
  have classificationSucceeds :
      (classifyRecursiveMacroCopy macros holes rawTemplate).isSome = true := by
    simp [classified]
  exact matchRule_to_classifiedRecursiveCopyEvidence rule input holes rawTemplate matched
    macros classificationSucceeds

/-- Match-rule evidence is fully generated for any raw template whose C
    recursive dispatch is certified by `RecursiveMacroCopySource`, including
    arbitrarily nested literal macro calls and neutral subtrees. -/
theorem matchRule_to_recursiveCopySourceEvidence
    (rule input : Tree) (holes : Holes) (rawTemplate : Tree)
    (matched : matchRule rule input = some (holes, rawTemplate))
    (macros : List String)
    (source : RecursiveMacroCopySource macros holes rawTemplate) :
    ∃ template,
      matchRule rule input = some (holes, rawTemplate) ∧
      classifyRecursiveMacroCopy macros holes rawTemplate = some template ∧
      RecursiveMacroCopyEvidence macros holes rawTemplate template ∧
      ∀ fuel origin renames fresh copied final,
        NamesAvoidRenames (treeAtomNames rawTemplate) renames →
        copyWithMacros macros fuel origin holes renames fresh rawTemplate =
          some (copied, final) →
        supportedCopy holes origin template = some copied ∧ final = fresh := by
  obtain ⟨template, classified, evidence⟩ :=
    classifyRecursiveMacroCopy_of_source macros holes rawTemplate source
  have classificationSucceeds :
      (classifyRecursiveMacroCopy macros holes rawTemplate).isSome = true := by
    simp [classified]
  exact matchRule_to_classifiedRecursiveCopyEvidence rule input holes rawTemplate matched
    macros classificationSucceeds

/-- Run the dispatch checker on a successful match result and obtain its
    template/copy evidence without a manually built source relation. -/
theorem matchRule_to_derivedRecursiveCopyEvidence
    (rule input : Tree) (holes : Holes) (rawTemplate : Tree)
    (matched : matchRule rule input = some (holes, rawTemplate))
    (macros : List String)
    (dispatchAccepted :
      (deriveRecursiveMacroCopySource macros holes rawTemplate).isSome = true) :
    ∃ template,
      matchRule rule input = some (holes, rawTemplate) ∧
      classifyRecursiveMacroCopy macros holes rawTemplate = some template ∧
      RecursiveMacroCopyEvidence macros holes rawTemplate template ∧
      ∀ fuel origin renames fresh copied final,
        NamesAvoidRenames (treeAtomNames rawTemplate) renames →
        copyWithMacros macros fuel origin holes renames fresh rawTemplate =
          some (copied, final) →
        supportedCopy holes origin template = some copied ∧ final = fresh := by
  cases derived : deriveRecursiveMacroCopySource macros holes rawTemplate with
  | none => simp [derived] at dispatchAccepted
  | some source =>
      exact matchRule_to_recursiveCopySourceEvidence rule input holes rawTemplate
        matched macros source

/-- For any successful root `matchRule` whose output is accepted by the
    executable recursive-dispatch checker, generate its supported template,
    recursive copy evidence, and root output/fresh-counter correspondence in
    one step. Fuel remains symbolic and is inherited from the root C copy. -/
theorem RootExpansionEvidence.matchRule_derivedRecursiveTemplate_copyResult
    (ruleSet : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (dispatchAccepted :
      (deriveRecursiveMacroCopySource (macroNames ruleSet) root.holes
        root.template).isSome = true) :
    ∃ template,
      classifyRecursiveMacroCopy (macroNames ruleSet) root.holes root.template =
        some template ∧
      RecursiveMacroCopyEvidence (macroNames ruleSet) root.holes root.template template ∧
      supportedCopy root.holes root.origin template = some output ∧ final = fresh := by
  obtain ⟨template, _matched, classified, evidence, _copySpec⟩ :=
    matchRule_to_derivedRecursiveCopyEvidence root.rule input root.holes root.template
      root.matched (macroNames ruleSet) dispatchAccepted
  exact ⟨template, classified, evidence,
    RecursiveMacroCopyEvidence.copyResult (macroNames ruleSet) root.holes root.template
      template evidence fuel root.origin fresh output final root.copied⟩

/-- Construct a typed C step for a matched literal macro call. Its argument
    templates and copy evidence are generated from `CounterNeutralTrees`, and
    the C root-copy result is connected to the generated supported output. -/
noncomputable def CTypedStep.ofRoot_withMacroCallTemplate
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (head : Atom) (rawArguments : List Tree)
    (rootTemplate : root.template = .list (.atom head :: rawArguments))
    (known : (macroNames ruleSet).contains head.name = true)
    (headNotHole : (lookup head.name root.holes).isNone = true)
    (argumentsSafe : CMacroCopy.CounterNeutralTrees (macroNames ruleSet) rawArguments)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ templates,
      classifySupportedTemplates (macroNames ruleSet) root.holes rawArguments =
        some templates →
      ∀ outputTree,
        supportedCopy root.holes root.origin (.list (.literal head :: templates)) =
          some outputTree → corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  let generated := classifySupportedTemplates_of_counterNeutralTrees (macroNames ruleSet)
    root.holes rawArguments argumentsSafe
  let templates := Classical.choose generated
  have generatedFacts := Classical.choose_spec generated
  rcases generatedFacts with ⟨classified, shape, evidence⟩
  have accepted : copyWithMacros (macroNames ruleSet) fuel root.origin root.holes [] fresh
      (.list (.atom head :: rawArguments)) = some (output, final) := by
    simpa [rootTemplate] using root.copied
  have copied : supportedCopy root.holes root.origin
      (.list (.literal head :: templates)) = some output := by
    cases fuel with
    | zero => simp [copyWithMacros, operations] at accepted
    | succ childFuel =>
        exact copyWithMacros_root_macro_call_corresponds
          (macroNames ruleSet) childFuel root.origin root.holes fresh head rawArguments
          templates known headNotHole shape evidence output final (by simpa using accepted)
  apply CTypedStep.ofRoot ruleSet corresponds source target arguments result
    fuel fresh input output final root typed
  · exact typedOutputCorresponds templates classified output copied
  · exact duplicatedHole
  · exact freshBinder

/-- Construct a typed C step for a literal macro call with recursively
    evidenced arguments, including nested macro calls. -/
noncomputable def CTypedStep.ofRoot_withRecursiveMacroCallEvidence
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (head : Atom) (rawArguments : List Tree)
    (rootTemplate : root.template = .list (.atom head :: rawArguments))
    (known : (macroNames ruleSet).contains head.name = true)
    (headNotHole : (lookup head.name root.holes).isNone = true)
    (templates : List SupportedTemplate)
    (argumentsEvidence : RecursiveMacroCopyListEvidence
      (macroNames ruleSet) root.holes rawArguments templates)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ outputTree,
      supportedCopy root.holes root.origin (.list (.literal head :: templates)) =
        some outputTree → corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  have callShape : SupportedTemplate.shapeCorrespondsTrees
      (.literal head :: templates) (.atom head :: rawArguments) := by
    simp only [SupportedTemplate.shapeCorrespondsTrees]
    exact ⟨by simp [SupportedTemplate.shapeCorresponds],
      RecursiveMacroCopyListEvidence.shapeCorresponds
        (macroNames ruleSet) root.holes rawArguments templates argumentsEvidence⟩
  let callEvidence : RecursiveMacroCopyEvidence (macroNames ruleSet) root.holes
      (.list (.atom head :: rawArguments)) (.list (.literal head :: templates)) :=
    .macroCall head rawArguments templates known headNotHole callShape argumentsEvidence
  have copied := RecursiveMacroCopyEvidence.copyCorresponds
    (macroNames ruleSet) root.holes (.list (.atom head :: rawArguments))
    (.list (.literal head :: templates)) callEvidence fuel root.origin fresh output final
    (by simpa [rootTemplate] using root.copied)
  apply CTypedStep.ofRoot ruleSet corresponds source target arguments result
    fuel fresh input output final root typed
  · exact typedOutputCorresponds output copied
  · exact duplicatedHole
  · exact freshBinder

/-- Generate the recursive argument templates and their copy evidence from
    source-side dispatch proofs. This accepts nested literal macro calls and
    neutral subtrees without asking the caller to choose the output template. -/
noncomputable def CTypedStep.ofRoot_withRecursiveMacroCallSources
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (head : Atom) (rawArguments : List Tree)
    (rootTemplate : root.template = .list (.atom head :: rawArguments))
    (known : (macroNames ruleSet).contains head.name = true)
    (headNotHole : (lookup head.name root.holes).isNone = true)
    (sources : RecursiveMacroCopySources (macroNames ruleSet) root.holes rawArguments)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ templates,
      classifyRecursiveMacroCopies (macroNames ruleSet) root.holes rawArguments =
        some templates →
      ∀ outputTree,
        supportedCopy root.holes root.origin (.list (.literal head :: templates)) =
          some outputTree → corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  let generated := classifyRecursiveMacroCopies_of_sources
    (macroNames ruleSet) root.holes rawArguments sources
  let templates := Classical.choose generated
  have generatedFacts := Classical.choose_spec generated
  rcases generatedFacts with ⟨classified, evidence⟩
  exact CTypedStep.ofRoot_withRecursiveMacroCallEvidence ruleSet corresponds source target
    arguments result fuel fresh input output final root head rawArguments rootTemplate
    known headNotHole templates evidence typed
    (typedOutputCorresponds templates classified) duplicatedHole freshBinder

/-- Fully derive recursive macro-call argument evidence from the executable
    source-dispatch checker. The root certificate supplies the actual copy
    result; callers provide no copied tree or generated template. -/
noncomputable def CTypedStep.ofRoot_withDerivedRecursiveMacroCall
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (head : Atom) (rawArguments : List Tree)
    (rootTemplate : root.template = .list (.atom head :: rawArguments))
    (known : (macroNames ruleSet).contains head.name = true)
    (headNotHole : (lookup head.name root.holes).isNone = true)
    (dispatchAccepted :
      (deriveRecursiveMacroCopySources (macroNames ruleSet) root.holes
        rawArguments).isSome = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ templates,
      classifyRecursiveMacroCopies (macroNames ruleSet) root.holes rawArguments =
        some templates →
      ∀ outputTree,
        supportedCopy root.holes root.origin (.list (.literal head :: templates)) =
          some outputTree → corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  cases derived : deriveRecursiveMacroCopySources (macroNames ruleSet) root.holes
      rawArguments with
  | none => simp [derived] at dispatchAccepted
  | some sources =>
      exact CTypedStep.ofRoot_withRecursiveMacroCallSources ruleSet corresponds source
        target arguments result fuel fresh input output final root head rawArguments
        rootTemplate known headNotHole sources typed typedOutputCorresponds
        duplicatedHole freshBinder

/-- Generate recursive argument templates and copy evidence when a macro-name
    head is substituted by a hole. The executable source checker selects the
    supported template; the root certificate supplies the successful copy. -/
noncomputable def CTypedStep.ofRoot_withDerivedSubstitutedMacroHead
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (head : Atom) (rawArguments : List Tree)
    (rootTemplate : root.template = .list (.atom head :: rawArguments))
    (replacement : Tree) (headHole : lookup head.name root.holes = some replacement)
    (ordinaryHead : head.name ≠ "lambda" ∧ head.name ≠ "let" ∧ head.name ≠ "match")
    (dispatchAccepted :
      (deriveRecursiveMacroCopySources (macroNames ruleSet) root.holes
        rawArguments).isSome = true)
    (outputItems : List Tree) (outputIsList : output = .list outputItems)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ templates,
      classifyRecursiveMacroCopies (macroNames ruleSet) root.holes rawArguments =
        some templates →
      ∀ outputTree,
        supportedCopy root.holes root.origin (.list (.hole head.name :: templates)) =
          some outputTree → corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  cases derived : deriveRecursiveMacroCopySources (macroNames ruleSet) root.holes
      rawArguments with
  | none => simp [derived] at dispatchAccepted
  | some sources =>
      let generated := classifyRecursiveMacroCopies_of_sources
        (macroNames ruleSet) root.holes rawArguments sources
      let templates := Classical.choose generated
      have generatedFacts := Classical.choose_spec generated
      rcases generatedFacts with ⟨classified, evidence⟩
      exact CTypedStep.ofRoot_withSubstitutedMacroHead ruleSet corresponds source target
        arguments result fuel fresh input output final root head rawArguments rootTemplate
        replacement headHole ordinaryHead templates evidence outputItems outputIsList typed
        (fun outputTree copied => typedOutputCorresponds templates classified outputTree copied)
        duplicatedHole freshBinder

/-- Build a typed root step from a successful recursive classification of the
literal macro call's arguments. The classifier's converse theorem constructs
the nested copy evidence internally, so callers need not supply a recursive
evidence derivation by hand. -/
noncomputable def CTypedStep.ofRoot_withClassifiedRecursiveMacroCall
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (head : Atom) (rawArguments : List Tree)
    (rootTemplate : root.template = .list (.atom head :: rawArguments))
    (known : (macroNames ruleSet).contains head.name = true)
    (headNotHole : (lookup head.name root.holes).isNone = true)
    (templates : List SupportedTemplate)
    (argumentsClassified : classifyRecursiveMacroCopies (macroNames ruleSet)
      root.holes rawArguments = some templates)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ outputTree,
      supportedCopy root.holes root.origin (.list (.literal head :: templates)) =
        some outputTree → corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result :=
  CTypedStep.ofRoot_withRecursiveMacroCallEvidence ruleSet corresponds source target
    arguments result fuel fresh input output final root head rawArguments rootTemplate
    known headNotHole templates
    (classifyRecursiveMacroCopies_recursiveEvidence (macroNames ruleSet) root.holes
      rawArguments templates argumentsClassified)
    typed typedOutputCorresponds duplicatedHole freshBinder

/-- General root-step constructor for every template accepted by the recursive
classifier. It generates the recursive evidence, proves exact copy
correspondence at the root's symbolic fuel, and then constructs the typed
boundary. This subsumes the neutral-list and literal macro-call root cases. -/
noncomputable def CTypedStep.ofRoot_withClassifiedRecursiveTemplate
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ outputTree,
      supportedCopy root.holes root.origin template = some outputTree →
        corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  let evidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template evidence fuel root.origin
    fresh output final root.copied
  have copied := copyResult.1
  have _counterNeutral : final = fresh := copyResult.2
  apply CTypedStep.ofRootWithScopeBoundary ruleSet corresponds source target arguments result
    fuel fresh input output final root typed
  · exact typedOutputCorresponds output copied
  · exact duplicatedHole
  · exact scopeBoundary

/-- Build a typed step from recursive C dispatch evidence and a successful
    read of the actual copied output. The source classifier creates the
    template/evidence internally, and copy correctness connects its supported
    output to the root certificate before typed correspondence is established. -/
noncomputable def CTypedStep.ofRoot_withSourceReadableOutput
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (sourceEvidence : RecursiveMacroCopySource (macroNames ruleSet)
      root.holes root.template)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedOutputCorresponds environment) source target
      arguments result := by
  let generated := Classical.choose
    (classifyRecursiveMacroCopy_of_source (macroNames ruleSet) root.holes
      root.template sourceEvidence)
  have generatedFacts := Classical.choose_spec
    (classifyRecursiveMacroCopy_of_source (macroNames ruleSet) root.holes
      root.template sourceEvidence)
  rcases generatedFacts with ⟨classified, evidence⟩
  let template := generated
  have rootCopy := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template evidence fuel root.origin
    fresh output final root.copied
  have outputCorresponds : ∀ outputTree,
      supportedCopy root.holes root.origin template = some outputTree →
      typedOutputCorresponds environment outputTree typed.output.erase := by
    intro outputTree copied
    have sameOutput : outputTree = output :=
      (Option.some.inj (rootCopy.1.symm.trans copied)).symm
    subst outputTree
    exact ⟨result, outputExpr, outputRead, typedOutput.symm⟩
  exact CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedOutputCorresponds environment) source target arguments result
    fuel fresh input output final root template classified typed outputCorresponds
    duplicatedHole scopeBoundary

/-- Run the recursive dispatch evidence generator at the C root and build a
    typed step whenever it accepts the source tree. This removes the need for
    callers to construct `RecursiveMacroCopySource` by hand. -/
noncomputable def CTypedStep.ofRoot_withDerivedSourceReadableOutput
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (sourceDerivationSucceeds :
      (deriveRecursiveMacroCopySource (macroNames ruleSet) root.holes
        root.template).isSome = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (outputExpr : MacroExpr (NLisp.ScopedSyntax.types target) result)
    (outputRead : readTypedOutput environment output = some ⟨result, outputExpr⟩)
    (typedOutput : typed.output.erase = outputExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedOutputCorresponds environment) source target
      arguments result := by
  cases derived : deriveRecursiveMacroCopySource (macroNames ruleSet) root.holes
      root.template with
  | none => simp [derived] at sourceDerivationSucceeds
  | some sourceEvidence =>
      exact CTypedStep.ofRoot_withSourceReadableOutput ruleSet source target
        environment arguments result fuel fresh input output final root sourceEvidence
        typed outputExpr outputRead typedOutput duplicatedHole scopeBoundary

/-- Generate typed output evidence by running the general reader over the
    supported copy result, then connect that result to the actual root copy
    using recursive copy evidence. This removes the per-template typed grammar
    choice for every supported output the reader accepts. -/
noncomputable def CTypedStep.ofRoot_withClassifiedTypedCopyOutput
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (recursiveClassification : classifyRecursiveMacroCopy (macroNames ruleSet)
      root.holes root.template = some template)
    (generated : GeneratedTypedCopyOutput environment root.holes template root.origin)
    (outputClassification : classifyGeneratedTypedCopyOutput environment root.holes
      template root.origin = some generated)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments generated.2.1)
    (typedOutput : typed.output.erase = generated.2.2.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedOutputCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedOutputCorresponds environment) source target
      arguments generated.2.1 := by
  have generatedFacts := classifyGeneratedTypedCopyOutput_spec environment
    root.holes template root.origin generated.1 generated.2.1 generated.2.2
    outputClassification
  have generatedCopy := generatedFacts.1
  have outputRead := generatedFacts.2
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedOutputCorresponds environment) source target arguments generated.2.1
    fuel fresh input output final root template recursiveClassification typed
  · intro outputTree copied
    have sameTree : outputTree = generated.1 := Option.some.inj
      (copied.symm.trans generatedCopy)
    cases sameTree
    exact ⟨generated.2.1, generated.2.2, outputRead, typedOutput.symm⟩
  · exact duplicatedHole
  · exact scopeBoundary

/-- Build a typed root step using automatic typed-template dispatch. The only
    output equation supplied by the caller connects the generated expression
    to the contract result; copied-tree correspondence follows from the
    generated evidence and the symbolic-fuel root copy theorem. -/
noncomputable def CTypedStep.ofRoot_withGeneratedTypedTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (recursiveClassification : classifyRecursiveMacroCopy (macroNames ruleSet)
      root.holes root.template = some template)
    (generated : Σ result : Σ type, MacroExpr (NLisp.ScopedSyntax.types target) type,
      GeneratedTypedTemplateEvidence environment root.holes template result)
    (_typedClassification : classifyGeneratedTypedTemplate environment root.holes
      template = some generated)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments
      generated.1.1)
    (typedOutput : typed.output.erase = generated.1.2.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments generated.1.1 := by
  let generatedCopy := generated.2.supportedCopy_readTyped root.origin
  let outputTree := Classical.choose generatedCopy
  have outputFacts := Classical.choose_spec generatedCopy
  have outputCopy := outputFacts.1
  have outputRead := outputFacts.2
  have outputCorresponds : typedCorresponds environment outputTree
      generated.1.2.erase :=
    readTyped_corresponds environment outputTree generated.1.1 generated.1.2 outputRead
  have recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template recursiveClassification
  have copied := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  have outputTreeEq : outputTree = output :=
    Option.some.inj (outputCopy.symm.trans copied.1)
  rw [outputTreeEq] at outputCorresponds
  apply CTypedStep.ofRootWithScopeBoundary ruleSet (typedCorresponds environment)
    source target arguments generated.1.1 fuel fresh input output final root typed
  · rw [typedOutput]
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

/- A macro that returns one captured argument is type agnostic: the generated
   hole evidence and successful C copy determine its output correspondence. -/
noncomputable def CTypedStep.ofRoot_withClassifiedTypedHoleTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typedClassification : Σ type : MacroTy, Σ expr : MacroExpr
      (NLisp.ScopedSyntax.types target) type,
      TypedHoleTemplateEvidence environment root.holes template type expr)
    (classifiedTyped : classifyTypedHoleTemplate environment root.holes template =
      some typedClassification)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments
      typedClassification.1)
    (typedOutput : typed.output.erase = typedClassification.2.1.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments typedClassification.1 := by
  let recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  let interpreted := Classical.choose
    (typedClassification.2.2.supportedCopy_readTyped root.origin)
  have interpretedFacts := Classical.choose_spec
    (typedClassification.2.2.supportedCopy_readTyped root.origin)
  rcases interpretedFacts with ⟨interpretedCopy, interpretedRead⟩
  have outputEq : output = interpreted :=
    Option.some.inj (copyResult.1.symm.trans interpretedCopy)
  have outputRead : readTyped environment output =
      some ⟨typedClassification.1, typedClassification.2.1⟩ := by
    simpa only [outputEq] using interpretedRead
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨typedClassification.1, typedClassification.2.1, outputRead, typedOutput.symm⟩
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments typedClassification.1
    fuel fresh input output final root template classified typed
  · intro outputTree copied
    have sameOutput : outputTree = output :=
      (Option.some.inj (copyResult.1.symm.trans copied)).symm
    subst outputTree
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

/- Derive output correspondence for any recursively generated integer
   expression template, including nested additions, directly from typed-hole
   reads. Only the macro contract's equation for its typed output remains. -/
noncomputable def CTypedStep.ofRoot_withTypedIntegerTemplateEvidence
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (integerExpr : MacroExpr (NLisp.ScopedSyntax.types target) .integer)
    (integerEvidence : TypedIntegerTemplateEvidence environment root.holes
      template integerExpr)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .integer)
    (typedOutput : typed.output.erase = integerExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .integer := by
  let recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  let interpreted := Classical.choose
    (integerEvidence.supportedCopy_readTyped root.origin)
  let interpretedTree : Tree := interpreted
  have interpretedFacts := Classical.choose_spec
    (integerEvidence.supportedCopy_readTyped root.origin)
  rcases interpretedFacts with ⟨interpretedCopy, interpretedRead⟩
  have outputEq : output = interpretedTree :=
    Option.some.inj (copyResult.1.symm.trans interpretedCopy)
  have outputRead : readTyped environment output = some ⟨.integer, integerExpr⟩ := by
    rw [outputEq]
    exact interpretedRead
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨.integer, integerExpr, outputRead, typedOutput.symm⟩
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments .integer
    fuel fresh input output final root template classified typed
  · intro outputTree copied
    have sameOutput : outputTree = output :=
    (Option.some.inj (copyResult.1.symm.trans copied)).symm
    subst outputTree
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

noncomputable def CTypedStep.ofRoot_withTypedBooleanTemplateEvidence
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (booleanExpr : MacroExpr (NLisp.ScopedSyntax.types target) .boolean)
    (booleanEvidence : TypedBooleanTemplateEvidence environment root.holes
      template booleanExpr)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = booleanExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean := by
  let recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  let interpreted := Classical.choose
    (booleanEvidence.supportedCopy_readTyped root.origin)
  let interpretedTree : Tree := interpreted
  have interpretedFacts := Classical.choose_spec
    (booleanEvidence.supportedCopy_readTyped root.origin)
  rcases interpretedFacts with ⟨interpretedCopy, interpretedRead⟩
  have outputEq : output = interpretedTree :=
    Option.some.inj (copyResult.1.symm.trans interpretedCopy)
  have outputRead : readTyped environment output = some ⟨.boolean, booleanExpr⟩ := by
    rw [outputEq]
    exact interpretedRead
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨.boolean, booleanExpr, outputRead, typedOutput.symm⟩
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments .boolean
    fuel fresh input output final root template classified typed
  · intro outputTree copied
    have sameOutput : outputTree = output :=
      (Option.some.inj (copyResult.1.symm.trans copied)).symm
    subst outputTree
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

noncomputable def CTypedStep.ofRoot_withClassifiedTypedBooleanTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typedClassification : Σ expr : MacroExpr (NLisp.ScopedSyntax.types target) .boolean,
      TypedBooleanTemplateEvidence environment root.holes template expr)
    (classifiedTyped : classifyTypedBooleanTemplate environment root.holes template =
      some typedClassification)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = typedClassification.1.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean :=
  CTypedStep.ofRoot_withTypedBooleanTemplateEvidence ruleSet source target
    environment arguments fuel fresh input output final root template classified
    typedClassification.1 typedClassification.2 typed typedOutput duplicatedHole scopeBoundary

noncomputable def CTypedStep.ofRoot_withTypedFloatingTemplateEvidence
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (floatingExpr : MacroExpr (NLisp.ScopedSyntax.types target) .floating)
    (floatingEvidence : TypedFloatingTemplateEvidence environment root.holes
      template floatingExpr)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .floating)
    (typedOutput : typed.output.erase = floatingExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .floating := by
  let recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  let interpreted := Classical.choose
    (floatingEvidence.supportedCopy_readTyped root.origin)
  let interpretedTree : Tree := interpreted
  have interpretedFacts := Classical.choose_spec
    (floatingEvidence.supportedCopy_readTyped root.origin)
  rcases interpretedFacts with ⟨interpretedCopy, interpretedRead⟩
  have outputEq : output = interpretedTree :=
    Option.some.inj (copyResult.1.symm.trans interpretedCopy)
  have outputRead : readTyped environment output = some ⟨.floating, floatingExpr⟩ := by
    rw [outputEq]
    exact interpretedRead
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨.floating, floatingExpr, outputRead, typedOutput.symm⟩
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments .floating
    fuel fresh input output final root template classified typed
  · intro outputTree copied
    have sameOutput : outputTree = output :=
      (Option.some.inj (copyResult.1.symm.trans copied)).symm
    subst outputTree
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

noncomputable def CTypedStep.ofRoot_withClassifiedTypedFloatingTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typedClassification : Σ expr : MacroExpr (NLisp.ScopedSyntax.types target) .floating,
      TypedFloatingTemplateEvidence environment root.holes template expr)
    (classifiedTyped : classifyTypedFloatingTemplate environment root.holes template =
      some typedClassification)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .floating)
    (typedOutput : typed.output.erase = typedClassification.1.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .floating :=
  CTypedStep.ofRoot_withTypedFloatingTemplateEvidence ruleSet source target
    environment arguments fuel fresh input output final root template classified
    typedClassification.1 typedClassification.2 typed typedOutput duplicatedHole scopeBoundary

noncomputable def CTypedStep.ofRoot_withTypedStringTemplateEvidence
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (stringExpr : MacroExpr (NLisp.ScopedSyntax.types target) .string)
    (stringEvidence : TypedStringTemplateEvidence environment root.holes
      template stringExpr)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .string)
    (typedOutput : typed.output.erase = stringExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .string := by
  let recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  let interpreted := Classical.choose
    (stringEvidence.supportedCopy_readTyped root.origin)
  let interpretedTree : Tree := interpreted
  have interpretedFacts := Classical.choose_spec
    (stringEvidence.supportedCopy_readTyped root.origin)
  rcases interpretedFacts with ⟨interpretedCopy, interpretedRead⟩
  have outputEq : output = interpretedTree :=
    Option.some.inj (copyResult.1.symm.trans interpretedCopy)
  have outputRead : readTyped environment output = some ⟨.string, stringExpr⟩ := by
    rw [outputEq]
    exact interpretedRead
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨.string, stringExpr, outputRead, typedOutput.symm⟩
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments .string
    fuel fresh input output final root template classified typed
  · intro outputTree copied
    have sameOutput : outputTree = output :=
      (Option.some.inj (copyResult.1.symm.trans copied)).symm
    subst outputTree
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

noncomputable def CTypedStep.ofRoot_withClassifiedTypedStringTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typedClassification : Σ expr : MacroExpr (NLisp.ScopedSyntax.types target) .string,
      TypedStringTemplateEvidence environment root.holes template expr)
    (classifiedTyped : classifyTypedStringTemplate environment root.holes template =
      some typedClassification)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .string)
    (typedOutput : typed.output.erase = typedClassification.1.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .string :=
  CTypedStep.ofRoot_withTypedStringTemplateEvidence ruleSet source target
    environment arguments fuel fresh input output final root template classified
    typedClassification.1 typedClassification.2 typed typedOutput duplicatedHole scopeBoundary

noncomputable def CTypedStep.ofRoot_withTypedStringEqualityTemplateEvidence
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (booleanExpr : MacroExpr (NLisp.ScopedSyntax.types target) .boolean)
    (evidence : TypedStringEqualityTemplateEvidence environment root.holes
      template booleanExpr)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = booleanExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean := by
  let recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  let interpreted := Classical.choose
    (evidence.supportedCopy_readTyped root.origin)
  let interpretedTree : Tree := interpreted
  have interpretedFacts := Classical.choose_spec
    (evidence.supportedCopy_readTyped root.origin)
  rcases interpretedFacts with ⟨interpretedCopy, interpretedRead⟩
  have outputEq : output = interpretedTree :=
    Option.some.inj (copyResult.1.symm.trans interpretedCopy)
  have outputRead : readTyped environment output = some ⟨.boolean, booleanExpr⟩ := by
    rw [outputEq]
    exact interpretedRead
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨.boolean, booleanExpr, outputRead, typedOutput.symm⟩
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments .boolean
    fuel fresh input output final root template classified typed
  · intro outputTree copied
    have sameOutput : outputTree = output :=
      (Option.some.inj (copyResult.1.symm.trans copied)).symm
    subst outputTree
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

noncomputable def CTypedStep.ofRoot_withClassifiedTypedStringEqualityTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typedClassification : Σ expr : MacroExpr (NLisp.ScopedSyntax.types target) .boolean,
      TypedStringEqualityTemplateEvidence environment root.holes template expr)
    (classifiedTyped : classifyTypedStringEqualityTemplate environment root.holes template =
      some typedClassification)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = typedClassification.1.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean :=
  CTypedStep.ofRoot_withTypedStringEqualityTemplateEvidence ruleSet source target
    environment arguments fuel fresh input output final root template classified
    typedClassification.1 typedClassification.2 typed typedOutput duplicatedHole scopeBoundary

noncomputable def CTypedStep.ofRoot_withTypedFloatingEqualityTemplateEvidence
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (booleanExpr : MacroExpr (NLisp.ScopedSyntax.types target) .boolean)
    (evidence : TypedFloatingEqualityTemplateEvidence environment root.holes
      template booleanExpr)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = booleanExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean := by
  let recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  let interpreted := Classical.choose
    (evidence.supportedCopy_readTyped root.origin)
  have interpretedFacts := Classical.choose_spec
    (evidence.supportedCopy_readTyped root.origin)
  rcases interpretedFacts with ⟨interpretedCopy, interpretedRead⟩
  have outputEq : output = interpreted :=
    Option.some.inj (copyResult.1.symm.trans interpretedCopy)
  have outputRead : readTyped environment output = some ⟨.boolean, booleanExpr⟩ := by
    rw [outputEq]
    exact interpretedRead
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨.boolean, booleanExpr, outputRead, typedOutput.symm⟩
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments .boolean
    fuel fresh input output final root template classified typed
  · intro outputTree copied
    have sameOutput : outputTree = output :=
      (Option.some.inj (copyResult.1.symm.trans copied)).symm
    subst outputTree
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

noncomputable def CTypedStep.ofRoot_withClassifiedTypedFloatingEqualityTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typedClassification : Σ expr : MacroExpr
      (NLisp.ScopedSyntax.types target) .boolean,
      TypedFloatingEqualityTemplateEvidence environment root.holes template expr)
    (classifiedTyped : classifyTypedFloatingEqualityTemplate environment root.holes template =
      some typedClassification)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = typedClassification.1.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean :=
  CTypedStep.ofRoot_withTypedFloatingEqualityTemplateEvidence ruleSet source target
    environment arguments fuel fresh input output final root template classified
    typedClassification.1 typedClassification.2 typed typedOutput duplicatedHole scopeBoundary

noncomputable def CTypedStep.ofRoot_withTypedFloatingOrderTemplateEvidence
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (booleanExpr : MacroExpr (NLisp.ScopedSyntax.types target) .boolean)
    (evidence : TypedFloatingOrderTemplateEvidence environment root.holes
      template booleanExpr)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = booleanExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean := by
  let recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  let interpreted := Classical.choose
    (evidence.supportedCopy_readTyped root.origin)
  have interpretedFacts := Classical.choose_spec
    (evidence.supportedCopy_readTyped root.origin)
  rcases interpretedFacts with ⟨interpretedCopy, interpretedRead⟩
  have outputEq : output = interpreted :=
    Option.some.inj (copyResult.1.symm.trans interpretedCopy)
  have outputRead : readTyped environment output = some ⟨.boolean, booleanExpr⟩ := by
    rw [outputEq]
    exact interpretedRead
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨.boolean, booleanExpr, outputRead, typedOutput.symm⟩
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments .boolean
    fuel fresh input output final root template classified typed
  · intro outputTree copied
    have sameOutput : outputTree = output :=
      (Option.some.inj (copyResult.1.symm.trans copied)).symm
    subst outputTree
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

noncomputable def CTypedStep.ofRoot_withClassifiedTypedFloatingOrderTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typedClassification : Σ expr : MacroExpr
      (NLisp.ScopedSyntax.types target) .boolean,
      TypedFloatingOrderTemplateEvidence environment root.holes template expr)
    (classifiedTyped : classifyTypedFloatingOrderTemplate environment root.holes template =
      some typedClassification)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = typedClassification.1.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean :=
  CTypedStep.ofRoot_withTypedFloatingOrderTemplateEvidence ruleSet source target
    environment arguments fuel fresh input output final root template classified
    typedClassification.1 typedClassification.2 typed typedOutput duplicatedHole scopeBoundary

noncomputable def CTypedStep.ofRoot_withTypedCharacterEqualityTemplateEvidence
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (booleanExpr : MacroExpr (NLisp.ScopedSyntax.types target) .boolean)
    (evidence : TypedCharacterEqualityTemplateEvidence environment root.holes
      template booleanExpr)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = booleanExpr.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean := by
  let recursiveEvidence := classifyRecursiveMacroCopy_recursiveEvidence
    (macroNames ruleSet) root.holes root.template template classified
  have copyResult := RecursiveMacroCopyEvidence.copyResult
    (macroNames ruleSet) root.holes root.template template recursiveEvidence
    fuel root.origin fresh output final root.copied
  let interpreted := Classical.choose
    (evidence.supportedCopy_readTyped root.origin)
  have interpretedFacts := Classical.choose_spec
    (evidence.supportedCopy_readTyped root.origin)
  rcases interpretedFacts with ⟨interpretedCopy, interpretedRead⟩
  have outputEq : output = interpreted :=
    Option.some.inj (copyResult.1.symm.trans interpretedCopy)
  have outputRead : readTyped environment output = some ⟨.boolean, booleanExpr⟩ := by
    rw [outputEq]
    exact interpretedRead
  have outputCorresponds : typedCorresponds environment output typed.output.erase :=
    ⟨.boolean, booleanExpr, outputRead, typedOutput.symm⟩
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments .boolean
    fuel fresh input output final root template classified typed
  · intro outputTree copied
    have sameOutput : outputTree = output :=
      (Option.some.inj (copyResult.1.symm.trans copied)).symm
    subst outputTree
    exact outputCorresponds
  · exact duplicatedHole
  · exact scopeBoundary

noncomputable def CTypedStep.ofRoot_withClassifiedTypedCharacterEqualityTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typedClassification : Σ expr : MacroExpr (NLisp.ScopedSyntax.types target) .boolean,
      TypedCharacterEqualityTemplateEvidence environment root.holes template expr)
    (classifiedTyped : classifyTypedCharacterEqualityTemplate environment root.holes template =
      some typedClassification)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .boolean)
    (typedOutput : typed.output.erase = typedClassification.1.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .boolean :=
  CTypedStep.ofRoot_withTypedCharacterEqualityTemplateEvidence ruleSet source target
    environment arguments fuel fresh input output final root template classified
    typedClassification.1 typedClassification.2 typed typedOutput duplicatedHole scopeBoundary

/- Variant consuming the checker result itself. The recursive typed evidence
   is generated by `classifyTypedIntegerTemplate`; only its output equation
   with the macro contract is supplied. -/
noncomputable def CTypedStep.ofRoot_withClassifiedTypedIntegerTemplate
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (template : SupportedTemplate)
    (classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some template)
    (typedClassification : Σ expr : MacroExpr (NLisp.ScopedSyntax.types target) .integer,
      TypedIntegerTemplateEvidence environment root.holes template expr)
    (classifiedTyped : classifyTypedIntegerTemplate environment root.holes template =
      some typedClassification)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .integer)
    (typedOutput : typed.output.erase = typedClassification.1.erase)
    (duplicatedHole : TypedHoleDuplicationCondition
      (typedCorresponds environment) root.holes root.template typed)
    (scopeBoundary : CTypedScopeBoundary source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .integer :=
  CTypedStep.ofRoot_withTypedIntegerTemplateEvidence ruleSet source target
    environment arguments fuel fresh input output final root template classified
    typedClassification.1 typedClassification.2 typed typedOutput duplicatedHole scopeBoundary

/- Variant driven by the executable classifier's success bit. The generated
   template and its proof are obtained from the classifier result itself, so a
   caller does not choose or restate the generated grammar node. -/
noncomputable def CTypedStep.ofRoot_withSuccessfulRecursiveClassification
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (classificationSucceeds :
      (classifyRecursiveMacroCopy (macroNames ruleSet) root.holes root.template).isSome = true)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ template,
      classifyRecursiveMacroCopy (macroNames ruleSet) root.holes root.template =
        some template →
      ∀ outputTree, supportedCopy root.holes root.origin template = some outputTree →
        corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  cases classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template with
  | none => simp [classified] at classificationSucceeds
  | some template =>
      exact CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet corresponds
        source target arguments result fuel fresh input output final root template
        classified typed (typedOutputCorresponds template classified)
        duplicatedHole (.freshBinder freshBinder)

/-- Typed constructor for the guarded duplicate-hole template. It derives the
    recursive classification from the root template and hole environment, then
    reuses the symbolic-fuel recursive copy proof. -/
noncomputable def CTypedStep.ofRoot_withClassifiedAddDup
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (templateShape : root.template = SupportedTemplate.toTree (.addDup "x"))
    (captured : Tree)
    (plusNotMacro : (macroNames ruleSet).contains "+" = false)
    (plusNotHole : lookup "+" root.holes = none)
    (xIsHole : lookup "x" root.holes = some captured)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ outputTree,
      supportedCopy root.holes root.origin
        (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]) =
          some outputTree → corresponds outputTree typed.output.erase)
    (duplicatedHole : TypedHoleDuplicationCondition corresponds
      root.holes root.template typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  have classified : classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
      root.template = some (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"]) := by
    rw [templateShape]
    exact classifyRecursiveMacroCopy_addDup (macroNames ruleSet) root.holes captured
      plusNotMacro plusNotHole xIsHole
  exact CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet corresponds source target
    arguments result fuel fresh input output final root
    (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"])
    classified typed typedOutputCorresponds duplicatedHole (.freshBinder freshBinder)

/- Integer-add specialization deriving the generated output interpretation
   and duplicate-hole condition from the typed hole and reader evidence. -/
noncomputable def CTypedStep.ofRoot_withTypedIntegerAddDup
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (root : NLisp.MacroReferenceModel.RootExpansionEvidence
      ruleSet fuel fresh input output final)
    (templateShape : root.template = SupportedTemplate.toTree (.addDup "x"))
    (captured : Tree)
    (plusNotMacro : (macroNames ruleSet).contains "+" = false)
    (plusNotHole : lookup "+" root.holes = none)
    (xIsHole : lookup "x" root.holes = some captured)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (expr : MacroExpr (NLisp.ScopedSyntax.types target) .integer)
    (read : readTyped environment captured = some ⟨.integer, expr⟩)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments .integer)
    (typedOutput : typed.output.erase =
      (NLisp.TypedExpansion.Expr.app
        (NLisp.TypedExpansion.Expr.app (.builtin .add) expr) expr).erase)
    (typedHole : Σ ty : MacroTy, NLisp.TypedExpansion.Var arguments ty)
    (capturedCorresponds : typedCorresponds environment captured
      ((typed.substitution typedHole.2).erase))
    (embedding : NLisp.ScopedSyntax.Embedding source target) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      arguments .integer := by
  let duplicatedHole := TypedHoleDuplicationCondition.ofEvidence
    (typedCorresponds environment) root.holes root.template typed "x" captured
    typedHole xIsHole (by
      rw [templateShape]
      simp [SupportedTemplate.toTree, templateNameUses]) capturedCorresponds
  apply CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet
    (typedCorresponds environment) source target arguments .integer
    fuel fresh input output final root
    (.list [.literal ⟨"+", none, 0⟩, .hole "x", .hole "x"])
    (by
      rw [templateShape]
      exact classifyRecursiveMacroCopy_addDup (macroNames ruleSet) root.holes captured
        plusNotMacro plusNotHole xIsHole)
    typed
  · intro outputTree copied
    have outputEq := supportedCopy_recursiveAddDup_x root.holes root.origin
      captured xIsHole
    rw [outputEq] at copied
    cases copied
    rw [typedOutput]
    exact duplicate_hole_output_typed_corresponds_atOrigin environment captured
      root.origin read
  · exact duplicatedHole
  · exact .noFreshBinder embedding

/-- Variant of the recursive-template constructor that derives the root
match/copy certificate directly from the successful `tryRoot` result. -/
noncomputable def CTypedStep.ofProgressed_withClassifiedRecursiveTemplate
    (ruleSet : List (Nat × Tree))
    (corresponds : Tree → NLisp.TypedExpansion.Term → Prop)
    (source target : NLisp.ScopedSyntax.Scope)
    (arguments : List MacroTy) (result : MacroTy)
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (accepted : tryRoot ruleSet fuel fresh input = .progressed output final)
    (template : SupportedTemplate)
    (classified : ∀ (root : NLisp.MacroReferenceModel.RootExpansionEvidence
        ruleSet fuel fresh input output final),
      root.accepted = accepted →
      classifyRecursiveMacroCopy (macroNames ruleSet) root.holes
        root.template = some template)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) arguments result)
    (typedOutputCorresponds : ∀ holes origin outputTree,
      supportedCopy holes origin template = some outputTree →
        corresponds outputTree typed.output.erase)
    (duplicatedHole : ∀ holes templateTree,
      TypedHoleDuplicationCondition corresponds holes templateTree typed)
    (freshBinder : FreshBinderBoundary source target) :
    CTypedStep ruleSet corresponds source target arguments result := by
  let root := NLisp.MacroReferenceModel.RootExpansionEvidence.ofProgressed
    ruleSet fuel fresh input output final accepted
  have rootAccepted : root.accepted = accepted := rfl
  exact CTypedStep.ofRoot_withClassifiedRecursiveTemplate ruleSet corresponds
    source target arguments result fuel fresh input output final root template
    (classified root rootAccepted) typed
    (fun outputTree copied => typedOutputCorresponds root.holes root.origin outputTree copied)
    (duplicatedHole root.holes root.template) (.freshBinder freshBinder)

/- The successor-indexed generator is the primary interface. The `matched`
   proof records that this evidence is for the output of a successful rule
   application; the copy evidence itself is checked independently of fuel. -/
theorem matchRule_to_recursiveTemplateSuccCertificate
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (macros : List String) (origin fresh : Nat)
    (templates : List SupportedTemplate)
    (shape : SupportedTemplate.shapeCorresponds (.list templates) template)
    (evidence : ∀ item ∈ templates,
      SupportedTemplateCopyEvidence macros holes item) :
    TemplateListCertificateSucc macros 1 origin holes [] fresh templates := by
  apply templateListCertificateSucc_of_specs macros origin holes [] fresh templates
  intro item member fuel nextFresh
  exact supportedTemplateCopySpec_of_evidence macros holes item (evidence item member)
    fuel origin nextFresh

/-- Build a recursive-template certificate at an explicit positive base fuel.
    This is the additive successor form used when a caller already knows its
    total budget as `baseFuel + templates.length`. -/
theorem matchRule_to_recursiveTemplateSuccCertificate_of_baseFuel
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (macros : List String) (baseFuel origin fresh : Nat)
    (baseFuelPositive : 1 ≤ baseFuel)
    (templates : List SupportedTemplate)
    (shape : SupportedTemplate.shapeCorresponds (.list templates) template)
    (evidence : ∀ item ∈ templates,
      SupportedTemplateCopyEvidence macros holes item) :
    TemplateListCertificateSucc macros baseFuel origin holes [] fresh templates := by
  apply templateListCertificateSucc_of_positiveFuelSpecs macros origin holes []
    baseFuel fresh templates baseFuelPositive
  intro item member childFuel nextFresh childFuelPositive
  exact supportedTemplateCopySpec_of_evidence macros holes item (evidence item member)
    childFuel origin nextFresh

/-- A successful matchRule with recursively evidenced templates has the
    supported output at any additive successor-fuel budget, with no fuel
    subtraction in the theorem interface. -/
theorem matchRule_to_recursiveTemplateCopiesCorresponds_of_succFuel
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (macros : List String) (baseFuel origin fresh : Nat)
    (baseFuelPositive : 1 ≤ baseFuel)
    (templates : List SupportedTemplate)
    (shape : SupportedTemplate.shapeCorresponds (.list templates) template)
    (evidence : ∀ item ∈ templates,
      SupportedTemplateCopyEvidence macros holes item)
    (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros (baseFuel + templates.length)
      origin holes [] fresh (SupportedTemplate.toTrees templates) =
        some (copied, final)) :
    supportedCopies holes origin templates = some copied := by
  have certificate := matchRule_to_recursiveTemplateSuccCertificate_of_baseFuel
    rule input holes template matched macros baseFuel origin fresh baseFuelPositive
    templates shape evidence
  exact (templateCopiesCorresponds_of_succCertificate macros baseFuel origin holes [] fresh
    templates baseFuelPositive certificate) copied final accepted

theorem matchRule_to_recursiveTemplateCertificate
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (macros : List String) (origin fresh : Nat)
    (templates : List SupportedTemplate)
    (shape : SupportedTemplate.shapeCorresponds (.list templates) template)
    (evidence : ∀ item ∈ templates,
      SupportedTemplateCopyEvidence macros holes item) :
    TemplateListCertificate macros (templates.length + 1) origin holes [] fresh templates := by
  simpa [Nat.add_comm] using
    (templateListCertificate_of_succCertificate macros 1 origin holes [] fresh
      templates (matchRule_to_recursiveTemplateSuccCertificate rule input holes template
        matched macros origin fresh templates shape evidence))

/-- General `addDup` simulation under the precise neutrality side condition
    required by the C copier's special-form dispatch. -/
theorem duplicate_match_to_template_certificate
    (head : Atom) (left right captured : Tree) (sameHead : head.name = "m") :
    matchRule
        (.list [.list [.atom head,
          .atom ⟨"x", none, 1⟩], left, right,
          .list [.atom ⟨"+", none, 0⟩,
            .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]])
        (.list [.atom head, captured]) =
      some ([("x", captured)],
        .list [.atom ⟨"+", none, 0⟩,
          .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]) ∧
    TemplateCopyCorresponds [] 5 0 [("x", captured)] [] 0
      (.addDup "x") := by
  constructor
  · simpa [sameHead] using
      (matchRule_single_typed_parameter head ⟨"x", none, 1⟩ head left right
        (.list [.atom ⟨"+", none, 0⟩,
          .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]) captured rfl)
  · exact templateCopyCorresponds_addDup_singleton "x" captured rfl

theorem duplicate_match_shape_certificate
    (head : Atom) (left right captured : Tree) (sameHead : head.name = "m") :
    ∃ holes template,
      matchRule (duplicateRule head left right) (duplicateInput head captured) =
        some (holes, template) ∧
      SupportedTemplate.shapeCorresponds (.addDup "x") template := by
  refine ⟨[("x", captured)],
    .list [.atom ⟨"+", none, 0⟩,
      .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩], ?_, ?_⟩
  · simpa [duplicateRule, duplicateInput, sameHead] using
      (matchRule_single_typed_parameter head ⟨"x", none, 1⟩ head left right
        (.list [.atom ⟨"+", none, 0⟩,
          .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]) captured rfl)
  · exact SupportedTemplate.addDup_shapeCorresponds "x" 1 2

theorem matchRule_to_templateCopiesCorresponds
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (macros : List String) (fuel origin : Nat) (renames : Renames) (fresh : Nat)
    (templates : List SupportedTemplate)
    (templateShape : template = .list (SupportedTemplate.toTrees templates))
    (certificate : TemplateListCertificate macros fuel origin holes renames fresh
      templates)
    (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros fuel origin holes renames fresh
      (SupportedTemplate.toTrees templates) = some (copied, final)) :
    supportedCopies holes origin templates = some copied := by
  exact (templateCopiesCorresponds_of_certificate macros fuel origin holes renames
    fresh templates certificate) copied final accepted

theorem matchRule_to_leafSupportedCopies
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (macros : List String) (origin fresh : Nat)
    (templates : List SupportedTemplate)
    (shape : SupportedTemplate.shapeCorresponds (.list templates) template)
    (leafEvidence : ∀ item ∈ templates,
      (∃ atom, item = .literal atom ∧ macros.contains atom.name = false ∧
        (lookup atom.name holes).isNone = true) ∨
      (∃ name, item = .hole name ∧ ∃ captured, lookup name holes = some captured))
    (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros (templates.length + 1) origin holes [] fresh
      (SupportedTemplate.toTrees templates) = some (copied, final)) :
    supportedCopies holes origin templates = some copied := by
  have certificate := matchRule_to_leafTemplateCertificateSucc rule input holes template
    matched macros origin fresh templates shape leafEvidence
  have accepted' : copyManyWithMacros macros (1 + templates.length) origin holes [] fresh
      (SupportedTemplate.toTrees templates) = some (copied, final) := by
    simpa [Nat.add_comm] using accepted
  exact (templateCopiesCorresponds_of_succCertificate macros 1 origin holes [] fresh
    templates (by omega) certificate) copied final accepted'

/-- Automatic output correspondence for leaf-only templates at any additive
    successor-fuel budget. The explicit positive base fuel avoids subtracting
    the list length from a total fuel. -/
theorem matchRule_to_leafSupportedCopies_of_succFuel
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (macros : List String) (baseFuel origin fresh : Nat)
    (baseFuelPositive : 1 ≤ baseFuel)
    (templates : List SupportedTemplate)
    (shape : SupportedTemplate.shapeCorresponds (.list templates) template)
    (leafEvidence : ∀ item ∈ templates,
      (∃ atom, item = .literal atom ∧ macros.contains atom.name = false ∧
        (lookup atom.name holes).isNone = true) ∨
      (∃ name, item = .hole name ∧ ∃ captured, lookup name holes = some captured))
    (copied : List Tree) (final : Nat)
    (accepted : copyManyWithMacros macros (baseFuel + templates.length)
      origin holes [] fresh (SupportedTemplate.toTrees templates) =
        some (copied, final)) :
    supportedCopies holes origin templates = some copied := by
  have spec : ∀ item ∈ templates, ∀ childFuel nextFresh,
      1 ≤ childFuel →
        TemplateCopyCorresponds macros childFuel origin holes [] nextFresh item := by
    intro item member childFuel nextFresh positive
    rcases leafEvidence item member with literal | hole
    · rcases literal with ⟨atom, rfl, _notMacro, notHole⟩
      cases childFuel with
      | zero => omega
      | succ childFuel =>
          exact templateCopyCorresponds_literal macros childFuel origin holes [] nextFresh
            atom notHole rfl
    · rcases hole with ⟨name, rfl, captured, lookupHole⟩
      cases childFuel with
      | zero => omega
      | succ childFuel =>
          exact templateCopyCorresponds_hole macros childFuel origin holes [] nextFresh
            name captured lookupHole rfl
  have certificate := templateListCertificateSucc_of_positiveFuelSpecs
    macros origin holes [] baseFuel fresh templates baseFuelPositive spec
  exact (templateCopiesCorresponds_of_succCertificate macros baseFuel origin holes [] fresh
    templates baseFuelPositive certificate) copied final accepted

theorem SupportedTemplate.addDup_toTree (name : String) :
    SupportedTemplate.toTree (.addDup name) =
    .list [.atom ⟨"+", none, 0⟩,
        .atom ⟨name, none, 1⟩, .atom ⟨name, none, 2⟩] := by
  simp [SupportedTemplate.toTree]

theorem supportedCopy_addDup_x (captured : Tree) :
    copyWithMacros [] 5 0 [("x", captured)] [] 0
      (SupportedTemplate.toTree (.addDup "x")) =
      some (.list [.atom ⟨"+", some 0, 0⟩, captured, captured], 0) := by
  rw [SupportedTemplate.addDup_toTree]
  exact copyWithMacros_duplicate_hole captured

def concreteDuplicateCTypedStep
    (ruleSet : List (Nat × Tree))
    (source target : NLisp.ScopedSyntax.Scope)
    (head : Atom) (left right captured : Tree)
    (environment : TypedHoleEnvironment (NLisp.ScopedSyntax.types target))
    (expr : MacroExpr (NLisp.ScopedSyntax.types target) .integer)
    (read : readTyped environment captured = some ⟨.integer, expr⟩)
    (typed : TypedMacroStep (NLisp.ScopedSyntax.types target) [.integer] .integer)
    (typedOutput : typed.output.erase =
      (NLisp.TypedExpansion.Expr.add expr expr).erase)
    (typedHole : Σ ty : MacroTy,
      NLisp.TypedExpansion.Var [.integer] ty)
    (capturedCorresponds : typedCorresponds environment captured
      ((typed.substitution typedHole.2).erase))
    (member : (0, duplicateRule head left right) ∈ ruleSet)
    (macroNamesMatch : macroNames ruleSet = ["m"])
    (sameHead : head.name = "m")
    (embedding : NLisp.ScopedSyntax.Embedding source target)
    (freshToken : Nat) (freshType : MacroTy)
    (freshTokenAvoids : ∀ binding ∈ target, freshToken ≠ binding.identity) :
    CTypedStep ruleSet (typedCorresponds environment) source target
      [.integer] .integer := by
  let freshBoundary : FreshBinderBoundary source target :=
    FreshBinderBoundary.fromToken embedding freshToken freshType freshTokenAvoids
  refine ⟨0, 5, 0, 0, duplicateRule head left right,
    duplicateInput head captured, duplicateOutput captured,
    .list [.atom ⟨"+", none, 0⟩,
      .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩],
    [("x", captured)], member, ?_, ?_, typed, ?_, ?_, .freshBinder freshBoundary⟩
  · simpa [duplicateRule, duplicateInput, sameHead] using
      (matchRule_single_typed_parameter head ⟨"x", none, 1⟩ head left right
        (.list [.atom ⟨"+", none, 0⟩,
          .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]) captured rfl)
  · rw [macroNamesMatch]
    exact copyWithMacros_duplicate_hole_named captured
  · rw [typedOutput]
    exact duplicate_hole_output_typed_corresponds environment captured read
  · exact some (TypedHoleDuplicationCondition.ofEvidence
      (typedCorresponds environment) [("x", captured)]
      (.list [.atom ⟨"+", none, 0⟩,
        .atom ⟨"x", none, 1⟩, .atom ⟨"x", none, 2⟩]) typed
      "x" captured typedHole rfl (by change 2 ≤ 2; omega)
      capturedCorresponds)

end NLisp.MacroContractPreservation
