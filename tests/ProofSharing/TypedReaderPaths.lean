import NLisp.ProofSharing.TypedReaderPaths

open NLisp.CMacroCopy NLisp.MacroContractPreservation
open NLisp.ProofSharing NLisp.TypedExpansion

private def notHead : Atom := ⟨"not", none, 0⟩
private def trueAtom : Atom := ⟨"true", none, 0⟩
private def addHead : Atom := ⟨"+", none, 0⟩
private def toFloatHead : Atom := ⟨"to-float", none, 0⟩
private def xAtom : Atom := ⟨"x", none, 0⟩
private def twoAtom : Atom := ⟨"2", none, 0⟩

example : readTyped ([] : TypedHoleEnvironment [])
    (.list [.atom notHead, .atom trueAtom]) =
    some ⟨.boolean, .app (.builtin .not) (.bool true)⟩ := by
  simp [readTyped, notHead, trueAtom]

private def nestedAdditionSource : Tree :=
  .list [.atom toFloatHead,
    .list [.atom addHead, .atom xAtom, .atom twoAtom]]

private def nestedAdditionExpr : Expr [.integer] .floating :=
  .app (.builtin .toFloat)
    (.app (.app (.builtin .add) (.var .zero)) (.int 2))

example : ∃ suffix,
    ({ context := [.integer], type := .integer, path := [1, 0, 1],
        value := (.zero : Var [.integer] .integer) } : TypedVariableOccurrence) ∈
      collectTypedVariableOccurrences [] nestedAdditionExpr ∧
    NLisp.CExpansion.treeAtPath nestedAdditionSource ([1, 1] ++ suffix) =
      NLisp.CExpansion.treeAtPath (.atom xAtom) suffix := by
  refine ⟨[], ?_, ?_⟩
  · simp [nestedAdditionExpr, collectTypedVariableOccurrences]
  · simp [nestedAdditionSource, xAtom, NLisp.CExpansion.treeAtPath]

private def nestedConditionalSource : Tree :=
  .list [.atom ⟨"if", none, 0⟩, .atom trueAtom, .atom xAtom, .atom twoAtom]

private def nestedConditionalExpr : Expr [.integer] .integer :=
  .ite (.bool true) (.var .zero) (.int 2)

private def outerConditionalSource : Tree :=
  .list [.atom ⟨"outer", none, 0⟩, nestedConditionalSource]

example : ∃ suffix,
    ({ context := [.integer], type := .integer, path := [4, 1],
        value := (.zero : Var [.integer] .integer) } : TypedVariableOccurrence) ∈
      collectTypedVariableOccurrences [4] nestedConditionalExpr ∧
    NLisp.CExpansion.treeAtPath nestedConditionalSource ([2] ++ suffix) =
      NLisp.CExpansion.treeAtPath (.atom xAtom) suffix := by
  have aligned := collectTypedConditional_occurrence_paths_align_source
    nestedConditionalSource (.atom trueAtom) (.atom xAtom) (.atom twoAtom)
    (by simp [nestedConditionalSource, NLisp.CExpansion.treeAtPath])
    (by simp [nestedConditionalSource, NLisp.CExpansion.treeAtPath])
    (by simp [nestedConditionalSource, NLisp.CExpansion.treeAtPath])
    (.bool true : Expr [.integer] .boolean) (.var .zero : Expr [.integer] .integer)
    (.int 2 : Expr [.integer] .integer) [4]
    ⟨[.integer], .integer, [4, 1], (.zero : Var [.integer] .integer)⟩
    (by simp [nestedConditionalExpr, collectTypedVariableOccurrences])
  rcases aligned with condition | rest
  · exact False.elim (by simp [collectTypedVariableOccurrences] at condition)
  · rcases rest with yes | no
    · exact ⟨yes.choose, yes.choose_spec.1, yes.choose_spec.2.2⟩
    · exact False.elim (by simp [collectTypedVariableOccurrences] at no)

example : ∃ suffix,
    ({ context := [.integer], type := .integer, path := [4, 1],
        value := (.zero : Var [.integer] .integer) } : TypedVariableOccurrence) ∈
      collectTypedVariableOccurrences [4] nestedConditionalExpr ∧
    NLisp.CExpansion.treeAtPath outerConditionalSource ([1, 2] ++ suffix) =
      NLisp.CExpansion.treeAtPath (.atom xAtom) suffix := by
  have aligned := collectTypedConditional_occurrence_paths_align_source_at
    outerConditionalSource nestedConditionalSource (.atom trueAtom) (.atom xAtom)
    (.atom twoAtom) [1]
    (by simp [outerConditionalSource, NLisp.CExpansion.treeAtPath])
    (by simp [nestedConditionalSource, NLisp.CExpansion.treeAtPath])
    (by simp [nestedConditionalSource, NLisp.CExpansion.treeAtPath])
    (by simp [nestedConditionalSource, NLisp.CExpansion.treeAtPath])
    (.bool true : Expr [.integer] .boolean) (.var .zero : Expr [.integer] .integer)
    (.int 2 : Expr [.integer] .integer) [4]
    ⟨[.integer], .integer, [4, 1], (.zero : Var [.integer] .integer)⟩
    (by simp [nestedConditionalExpr, collectTypedVariableOccurrences])
  rcases aligned with condition | rest
  · exact False.elim (by simp [collectTypedVariableOccurrences] at condition)
  · rcases rest with yes | no
    · exact ⟨yes.choose, yes.choose_spec.1, yes.choose_spec.2.2⟩
    · exact False.elim (by simp [collectTypedVariableOccurrences] at no)

example : readTyped ([] : TypedHoleEnvironment []) (.atom trueAtom) =
    some ⟨.boolean, .bool true⟩ := by
  have accepted : readTyped ([] : TypedHoleEnvironment [])
      (.list [.atom notHead, .atom trueAtom]) =
      some ⟨.boolean, .app (.builtin .not) (.bool true)⟩ := by
    simp [readTyped, notHead, trueAtom]
  exact (readTyped_not_success_inv [] notHead (.atom trueAtom) (.bool true)
    accepted).2

example (environment : TypedHoleEnvironment context)
    (head : Atom) (argument : Tree) (term : Expr context .integer)
    (headIsToFloat : head.name = "to-float")
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.floating, .app (.builtin .toFloat) term⟩) :
    readTyped environment argument = some ⟨.integer, term⟩ :=
  readTyped_toFloat_success_inv_of_head environment head argument term
    headIsToFloat accepted

example (environment : TypedHoleEnvironment context)
    (head : Atom) (argument : Tree) (term : Expr context .integer)
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.floating, .app (.builtin .toFloat) term⟩) :
    head.name = "to-float" ∧
      readTyped environment argument = some ⟨.integer, term⟩ :=
  readTyped_toFloat_success_inv environment head argument term accepted

example (environment : TypedHoleEnvironment context)
    (head : Atom) (argument : Tree) (term : Expr context .boolean)
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.boolean, .app (.builtin .not) term⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.builtin .not) term)) :
    readTyped environment argument = some ⟨.boolean, term⟩ ∧
      ∃ suffix, occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath (.list [.atom head, argument])
          ([1] ++ suffix) = NLisp.CExpansion.treeAtPath argument suffix :=
  readTyped_not_occurrence_paths_align_source environment head argument term
    accepted occurrence member

example (environment : TypedHoleEnvironment context)
    (head : Atom) (argument : Tree) (term : Expr context .integer)
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.floating, .app (.builtin .toFloat) term⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.builtin .toFloat) term)) :
    readTyped environment argument = some ⟨.integer, term⟩ ∧
      ∃ suffix, occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath (.list [.atom head, argument])
          ([1] ++ suffix) = NLisp.CExpansion.treeAtPath argument suffix :=
  readTyped_toFloat_occurrence_paths_align_source environment head argument term
    accepted occurrence member

example (environment : TypedHoleEnvironment context)
    (head : Atom) (left right : Tree)
    (leftTerm rightTerm : Expr context .integer)
    (headIsAdd : head.name = "+")
    (accepted : readTyped environment (.list [.atom head, left, right]) =
      some ⟨.integer,
        .app (.app (.builtin .add) leftTerm) rightTerm⟩) :
    readTyped environment left = some ⟨.integer, leftTerm⟩ ∧
      readTyped environment right = some ⟨.integer, rightTerm⟩ :=
  readTyped_add_success_inv environment head left right leftTerm rightTerm
    headIsAdd accepted

example (environment : TypedHoleEnvironment context)
    (head : Atom) (left right : Tree)
    (leftTerm rightTerm : Expr context .integer)
    (headIsAdd : head.name = "+")
    (accepted : readTyped environment (.list [.atom head, left, right]) =
      some ⟨.integer,
        .app (.app (.builtin .add) leftTerm) rightTerm⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.app (.builtin .add) leftTerm) rightTerm)) :
    readTyped environment left = some ⟨.integer, leftTerm⟩ ∧
      readTyped environment right = some ⟨.integer, rightTerm⟩ ∧
      ((∃ suffix, occurrence.path = [0, 1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath (.list [.atom head, left, right])
          ([1] ++ suffix) = NLisp.CExpansion.treeAtPath left suffix) ∨
       (∃ suffix, occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath (.list [.atom head, left, right])
          ([2] ++ suffix) = NLisp.CExpansion.treeAtPath right suffix)) :=
  readTyped_add_occurrence_paths_align_source environment head left right
    leftTerm rightTerm headIsAdd accepted occurrence member

example (environment : TypedHoleEnvironment context)
    (floatHead addHead : Atom) (left right : Tree)
    (leftTerm rightTerm : Expr context .integer)
    (floatHeadIsToFloat : floatHead.name = "to-float")
    (addHeadIsAdd : addHead.name = "+")
    (accepted : readTyped environment
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) =
        some ⟨.floating,
          .app (.builtin .toFloat)
            (.app (.app (.builtin .add) leftTerm) rightTerm)⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.builtin .toFloat)
        (.app (.app (.builtin .add) leftTerm) rightTerm))) :
    readTyped environment left = some ⟨.integer, leftTerm⟩ ∧
      readTyped environment right = some ⟨.integer, rightTerm⟩ ∧
      ((∃ suffix, occurrence.path = [1, 0, 1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath
          (.list [.atom floatHead, .list [.atom addHead, left, right]])
          ([1, 1] ++ suffix) = NLisp.CExpansion.treeAtPath left suffix) ∨
       (∃ suffix, occurrence.path = [1, 1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath
          (.list [.atom floatHead, .list [.atom addHead, left, right]])
          ([1, 2] ++ suffix) = NLisp.CExpansion.treeAtPath right suffix)) :=
  readTyped_toFloat_add_occurrence_paths_align_source environment floatHead
    addHead left right leftTerm rightTerm floatHeadIsToFloat addHeadIsAdd
    accepted occurrence member

example (entries : List NLisp.CNameResolution.Entry)
    (head atom : Atom) (left right : Tree)
    (value : Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (rightTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry)
    (leftShape : left = .atom atom)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (headIsAdd : head.name = "+")
    (accepted : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom head, left, right]) =
        some ⟨.integer, .app (.app (.builtin .add) (.var value)) rightTerm⟩) :
    NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value =
          entry.identity ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath (.list [.atom head, left, right]) [1] =
        some (.atom atom) :=
  readTyped_add_left_variable_selects_nameEntry entries head atom right value
    rightTerm entry left leftShape selected notTrue notFalse notUnit notString
    notCharacter notFloat notInteger headIsAdd accepted

example (entries : List NLisp.CNameResolution.Entry)
    (head atom : Atom) (left right : Tree)
    (leftTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (value : Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry)
    (rightShape : right = .atom atom)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (headIsAdd : head.name = "+")
    (accepted : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom head, left, right]) =
        some ⟨.integer, .app (.app (.builtin .add) leftTerm) (.var value)⟩) :
    NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value =
          entry.identity ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath (.list [.atom head, left, right]) [2] =
        some (.atom atom) :=
  readTyped_add_right_variable_selects_nameEntry entries head atom left leftTerm
    value entry right rightShape selected notTrue notFalse notUnit notString
    notCharacter notFloat notInteger headIsAdd accepted

example (entries : List NLisp.CNameResolution.Entry)
    (floatHead addHead atom : Atom) (left right : Tree)
    (value : Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (rightTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry)
    (leftShape : left = .atom atom)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (floatHeadIsToFloat : floatHead.name = "to-float")
    (addHeadIsAdd : addHead.name = "+")
    (accepted : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) =
        some ⟨.floating,
          .app (.builtin .toFloat)
            (.app (.app (.builtin .add) (.var value)) rightTerm)⟩) :
    NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value =
          entry.identity ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath
        (.list [.atom floatHead, .list [.atom addHead, left, right]]) [1, 1] =
          some (.atom atom) :=
  readTyped_toFloat_add_left_variable_selects_nameEntry entries floatHead
    addHead atom left right value rightTerm entry leftShape selected notTrue
    notFalse notUnit notString notCharacter notFloat notInteger
    floatHeadIsToFloat addHeadIsAdd accepted

example (entries : List NLisp.CNameResolution.Entry)
    (floatHead addHead atom : Atom) (left right : Tree)
    (leftTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (value : Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry)
    (rightShape : right = .atom atom)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (floatHeadIsToFloat : floatHead.name = "to-float")
    (addHeadIsAdd : addHead.name = "+")
    (accepted : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) =
        some ⟨.floating,
          .app (.builtin .toFloat)
            (.app (.app (.builtin .add) leftTerm) (.var value))⟩) :
    NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value =
          entry.identity ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath
        (.list [.atom floatHead, .list [.atom addHead, left, right]]) [1, 2] =
          some (.atom atom) :=
  readTyped_toFloat_add_right_variable_selects_nameEntry entries floatHead
    addHead atom left right leftTerm value entry rightShape selected notTrue
    notFalse notUnit notString notCharacter notFloat notInteger
    floatHeadIsToFloat addHeadIsAdd accepted

#print axioms readTyped_not_success_inv_of_head
#print axioms readTyped_not_success_inv
#print axioms readTyped_toFloat_success_inv_of_head
#print axioms readTyped_toFloat_success_inv
#print axioms readTyped_not_occurrence_paths_align_source
#print axioms readTyped_toFloat_occurrence_paths_align_source
#print axioms readTyped_add_success_inv
#print axioms readTyped_add_occurrence_paths_align_source
#print axioms collectTypedAddition_occurrence_paths_align_source_at
#print axioms readTyped_toFloat_add_occurrence_paths_align_source
#print axioms readTyped_add_left_variable_selects_nameEntry
#print axioms readTyped_add_right_variable_selects_nameEntry
#print axioms readTyped_toFloat_add_left_variable_selects_nameEntry
#print axioms readTyped_toFloat_add_right_variable_selects_nameEntry
#print axioms TypedArgumentReads.directVariableArgument_has_abstract_role
#print axioms readTyped_not_variable_has_abstract_role
#print axioms readTyped_add_left_variable_has_abstract_role
#print axioms readTyped_add_right_variable_has_abstract_role
#print axioms readTyped_toFloat_add_left_variable_has_abstract_role
#print axioms readTyped_toFloat_add_right_variable_has_abstract_role
#print axioms collectTypedConditional_occurrence_paths_align_source
#print axioms collectTypedConditional_occurrence_paths_align_source_at
#print axioms readTypedOutput_if_success_inv
#print axioms readTypedOutput_if_occurrence_paths_align_source
#print axioms readTypedOutput_if_occurrence_paths_align_source_at
#print axioms readTypedOutput_nestedIf_occurrence_paths_align_source
#print axioms collectTypedVariableOccurrences_prefix
#print axioms readTypedOutput_wrapIfThenFrames
#print axioms collectTypedVariableOccurrences_wrapIfThenFrames
#print axioms treeAtPath_wrapIfThenFrames
#print axioms readTypedOutput_wrapIfThenFrames_transports_occurrence
#print axioms readTypedOutput_wrapIfBranchFrames
#print axioms collectTypedVariableOccurrences_wrapIfBranchFrames
#print axioms treeAtPath_wrapIfBranchFrames
#print axioms readTypedOutput_wrapIfBranchFrames_transports_occurrence
