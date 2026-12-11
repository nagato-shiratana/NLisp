import NLisp.ExpansionLowering

open NLisp NLisp.ExpansionLowering

private def a (n : String) (token : Nat := 4) (selected : Nat := 0) : CBindingWalk.Node :=
  .atom ⟨n, none, token⟩ selected

private def signature : Surface.Signature := ⟨0, [.integer, .integer], .integer⟩
private def form : CBindingWalk.Node := .list [a "defun", a "choose" 10,
  .list [.list [a "x" 13, a "Integer"], .list [a "x" 16, a "Integer"]],
  a "Integer", a "x" 19 16]

private def globalOne : CBindingWalk.Node :=
  .list [a "define", .list [a "first" 31, a "Integer"], a "40"]
private def globalTwo : CBindingWalk.Node :=
  .list [a "define", .list [a "second" 37, a "Boolean"], a "true"]

example {fuel : Nat} {head identifier quantifier : CBindingWalk.Node}
    {variables parameters : List CBindingWalk.Node} {result body : CBindingWalk.Node}
    {header : Header}
    (parsed : readHeader fuel
      (.list [head, identifier, .list [quantifier, .list variables,
        .list parameters, result], body]) = some header) :
    header.body = body :=
  readHeader_poly_body parsed

#print axioms readHeader_poly_body

example {fuel : Nat} {head identifier : CBindingWalk.Node}
    {parameters : List CBindingWalk.Node} {result body : CBindingWalk.Node}
    {header : Header}
    (parsed : readHeader fuel
      (.list [head, identifier, .list parameters, result, body]) = some header) :
    header.body = body :=
  readHeader_plain_body parsed

#print axioms readHeader_plain_body

example {fuel start : Nat} {form : CBindingWalk.Node}
    {tail : List CBindingWalk.Node} {header : Header} {program : ProgramHeaders}
    (headRead : readHeader fuel form = some header)
    (parsed : readProgramHeaders fuel start (form :: tail) = some program) :
    ∃ rest, readProgramHeaders fuel (start + 1) tail = some rest ∧
      program.functions = {header with order := start} :: rest.functions ∧
      program.globals = rest.globals :=
  readProgramHeaders_cons_function_inv fuel start form tail header program headRead parsed

#print axioms readProgramHeaders_cons_function_inv

example {fuel start : Nat} {forms : List CBindingWalk.Node} {headers : List Header}
    (parsed : forms.mapM (readHeader fuel) = some headers) :
    readProgramHeaders fuel start forms = some (functionProgramHeaders start headers) :=
  readProgramHeaders_of_readHeaders fuel start forms headers parsed

#print axioms readProgramHeaders_of_readHeaders

private def checkedAtom : CMacroCopy.Atom := ⟨"v", none, 501⟩
private def checkedAtomEntry : CNameResolution.Entry := ⟨"v", 103, 0⟩
private def checkedAtomSite : CBindingWalk.Site :=
  ⟨"v", 103, [checkedAtomEntry], [checkedAtomEntry]⟩

example : ∃ entry,
    CNameResolution.findName checkedAtomSite.environment checkedAtom.name = some entry ∧
    entry.identity = checkedAtomSite.selected ∧ entry ∈ checkedAtomSite.caller := by
  exact CBindingWalk.accepts_atom_selected_entry checkedAtomSite checkedAtom
    rfl (by decide)

#print axioms CBindingWalk.accepts_atom_selected_entry
#print axioms CBindingWalk.walk_atom_nonliteral_site_shape
#print axioms CBindingWalk.walkMany_sites_originate_from_nodes
#print axioms CBindingWalk.walk_atom_sites_originate_from_node
#print axioms CBindingWalk.walkMany_atomList_sites_originate
#print axioms CBindingWalk.walk_ordinaryAtomList_sites_originate
#print axioms CBindingWalk.walk_lambda_sites_originate_from_body
#print axioms CBindingWalk.walk_if_sites_originate_from_branches
#print axioms CBindingWalk.walk_let_sites_originate_from_bindings_and_body
#print axioms CBindingWalk.walkBindings_sites_originate_from_source
#print axioms CBindingWalk.walkCases_sites_originate_from_source
#print axioms CBindingWalk.walk_match_sites_originate_from_scrutinee_and_cases

example : CBindingWalk.SiteOriginatesFromNodes
    [.atom checkedAtom checkedAtomSite.selected] checkedAtomSite := by
  have walkOrigin : ∀ subfuel, subfuel ≤ 2 → ∀ tree childSites,
      tree ∈ [.atom checkedAtom checkedAtomSite.selected] →
      CBindingWalk.walk subfuel [[checkedAtomEntry]] [checkedAtomEntry] tree =
        some childSites →
      ∀ site, site ∈ childSites → CBindingWalk.SiteOriginatesFromNode tree site := by
    intro subfuel _ tree childSites treeMember childAccepted site siteMember
    have treeEq : tree = .atom checkedAtom checkedAtomSite.selected := by
      simpa using treeMember
    subst tree
    cases subfuel with
    | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
    | succ subfuel =>
        exact CBindingWalk.walk_atom_nonliteral_sites_originate subfuel
          [[checkedAtomEntry]] [checkedAtomEntry] checkedAtom
          checkedAtomSite.selected childSites (by decide) childAccepted site siteMember
  exact CBindingWalk.walkMany_sites_originate_from_nodes 2
    [[checkedAtomEntry]] [checkedAtomEntry]
    [.atom checkedAtom checkedAtomSite.selected] [checkedAtomSite]
    walkOrigin (by rfl) checkedAtomSite (by simp)

example : CBindingWalk.SiteOriginatesFromNodes
    [.atom checkedAtom checkedAtomSite.selected]
    checkedAtomSite := by
  have allSites := CBindingWalk.walkMany_atomList_sites_originate 2
    [[checkedAtomEntry]] [checkedAtomEntry]
    [(checkedAtom, checkedAtomSite.selected)] [checkedAtomSite] (by rfl)
  exact allSites checkedAtomSite (by simp)

private def checkedLambdaHead : CBindingWalk.Node :=
  .atom ⟨"lambda", none, 0⟩ 0
private def checkedLambdaAnnotation : CBindingWalk.Node :=
  .atom ⟨"Integer", none, 0⟩ 0
private def checkedLambdaBody : CBindingWalk.Node :=
  .list [.atom checkedAtom checkedAtomSite.selected]
private def checkedLambdaTree : CBindingWalk.Node :=
  .list [checkedLambdaHead, .list [], checkedLambdaAnnotation, checkedLambdaBody]

example : CBindingWalk.SiteOriginatesFromNode checkedLambdaTree checkedAtomSite := by
  have bodyOrigin : ∀ childSites,
      CBindingWalk.walk 3 [[checkedAtomEntry]] [checkedAtomEntry] checkedLambdaBody =
        some childSites →
      ∀ site, site ∈ childSites →
        CBindingWalk.SiteOriginatesFromNode checkedLambdaBody site := by
    intro childSites bodyAccepted site siteMember
    have ordinary : CBindingWalk.walkOrdinaryHead
        (.atom checkedAtom checkedAtomSite.selected) := by
      intro name member
      have nameNe : name ≠ "v" := by
        intro same
        subst name
        exact (by decide : "v" ∉ CBindingWalk.walkSpecialHeadNames) member
      change ("v" == name) = false
      exact (beq_eq_false_iff_ne _ _).mpr nameNe.symm
    exact CBindingWalk.walk_ordinaryAtomList_sites_originate 2
      [[checkedAtomEntry]] [checkedAtomEntry]
      (checkedAtom, checkedAtomSite.selected) [] childSites ordinary bodyAccepted
      site siteMember
  have lambdaAccepted : CBindingWalk.walk 4 [[checkedAtomEntry]]
      [checkedAtomEntry] checkedLambdaTree = some [checkedAtomSite] := by
    rfl
  exact CBindingWalk.walk_lambda_sites_originate_from_body 3
    [[checkedAtomEntry]] [checkedAtomEntry] [checkedAtomEntry]
    checkedLambdaHead checkedLambdaAnnotation checkedLambdaBody []
    [checkedAtomSite] rfl rfl lambdaAccepted bodyOrigin checkedAtomSite (by simp)

private def checkedIfHead : CBindingWalk.Node :=
  .atom ⟨"if", none, 0⟩ 0
private def checkedIfTree : CBindingWalk.Node :=
  .list [checkedIfHead, .atom checkedAtom checkedAtomSite.selected]

example : CBindingWalk.SiteOriginatesFromNode checkedIfTree checkedAtomSite := by
  have branchesOrigin : ∀ childSites,
      CBindingWalk.walkMany 2 [[checkedAtomEntry]] [checkedAtomEntry]
        [.atom checkedAtom checkedAtomSite.selected] = some childSites →
      ∀ site, site ∈ childSites →
        CBindingWalk.SiteOriginatesFromNodes
          [.atom checkedAtom checkedAtomSite.selected] site := by
    intro childSites childrenAccepted site siteMember
    have origins := CBindingWalk.walkMany_atomList_sites_originate 2
      [[checkedAtomEntry]] [checkedAtomEntry]
      [(checkedAtom, checkedAtomSite.selected)] childSites childrenAccepted
    exact origins site siteMember
  have ifAccepted : CBindingWalk.walk 3 [[checkedAtomEntry]]
      [checkedAtomEntry] checkedIfTree = some [checkedAtomSite] := by
    rfl
  exact CBindingWalk.walk_if_sites_originate_from_branches 2
    [[checkedAtomEntry]] [checkedAtomEntry] checkedIfHead
    [.atom checkedAtom checkedAtomSite.selected] [checkedAtomSite]
    (Or.inl rfl)
    (by decide)
    ifAccepted branchesOrigin checkedAtomSite (by simp)

private def checkedLetHead : CBindingWalk.Node :=
  .atom ⟨"let", none, 0⟩ 0
private def checkedLetTree : CBindingWalk.Node :=
  .list [checkedLetHead, .list [], .atom checkedAtom checkedAtomSite.selected]

example : CBindingWalk.SiteOriginatesFromNode checkedLetTree checkedAtomSite := by
  have letAccepted : CBindingWalk.walk 3 [[checkedAtomEntry]]
      [checkedAtomEntry] checkedLetTree = some [checkedAtomSite] := by
    rfl
  have bindingsWalkOrigin : ∀ subfuel, subfuel ≤ 2 →
      ∀ currentEnv tree childSites,
        tree ∈ CBindingWalk.bindingValueNodes ([] : List CBindingWalk.Node) →
        CBindingWalk.walk subfuel [[checkedAtomEntry]] currentEnv tree = some childSites →
          ∀ site, site ∈ childSites →
            CBindingWalk.SiteOriginatesFromNode tree site := by
    intro _ _ _ _ _ treeMember
    simp [CBindingWalk.bindingValueNodes] at treeMember
  have bodyOrigin : ∀ final childSites,
      CBindingWalk.walk 2 [[checkedAtomEntry]] final
        (.atom checkedAtom checkedAtomSite.selected) = some childSites →
      ∀ site, site ∈ childSites →
        CBindingWalk.SiteOriginatesFromNode
          (.atom checkedAtom checkedAtomSite.selected) site := by
    intro final childSites accepted site member
    exact CBindingWalk.walk_atom_nonliteral_sites_originate 1
      [[checkedAtomEntry]] final checkedAtom checkedAtomSite.selected childSites
      (by decide) accepted site member
  exact CBindingWalk.walk_let_sites_originate_from_bindings_and_body 2
    [[checkedAtomEntry]] [checkedAtomEntry] checkedLetHead (.list [])
    (.atom checkedAtom checkedAtomSite.selected) [] [checkedAtomSite]
    rfl rfl rfl letAccepted bindingsWalkOrigin bodyOrigin checkedAtomSite (by simp)

private def checkedLetName : CBindingWalk.Node := .atom ⟨"x", none, 701⟩ 0
private def checkedLetBinding : CBindingWalk.Node := .list
  [.list [checkedLetName, checkedLambdaAnnotation],
    .atom checkedAtom checkedAtomSite.selected]
private def checkedLetValueTree : CBindingWalk.Node :=
  .list [checkedLetHead, .list [checkedLetBinding], a "0"]

example : CBindingWalk.SiteOriginatesFromNode checkedLetValueTree checkedAtomSite := by
  have letAccepted : CBindingWalk.walk 3 [[checkedAtomEntry]]
      [checkedAtomEntry] checkedLetValueTree = some [checkedAtomSite] := by
    rfl
  have bindingsWalkOrigin : ∀ subfuel, subfuel ≤ 2 →
      ∀ currentEnv tree childSites,
        tree ∈ CBindingWalk.bindingValueNodes [checkedLetBinding] →
        CBindingWalk.walk subfuel [[checkedAtomEntry]] currentEnv tree = some childSites →
          ∀ site, site ∈ childSites → CBindingWalk.SiteOriginatesFromNode tree site := by
    intro subfuel subfuelBound currentEnv tree childSites treeMember childAccepted site siteMember
    have treeEq : tree = .atom checkedAtom checkedAtomSite.selected := by
      simpa [CBindingWalk.bindingValueNodes, checkedLetBinding] using treeMember
    subst tree
    cases subfuel with
    | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
    | succ childFuel =>
        exact CBindingWalk.walk_atom_nonliteral_sites_originate childFuel
          [[checkedAtomEntry]] currentEnv checkedAtom checkedAtomSite.selected childSites
          (by decide) childAccepted site siteMember
  have bodyOrigin : ∀ final childSites,
      CBindingWalk.walk 2 [[checkedAtomEntry]] final (a "0") = some childSites →
      ∀ site, site ∈ childSites → CBindingWalk.SiteOriginatesFromNode (a "0") site := by
    intro final childSites childAccepted site siteMember
    have literalZero : Lexical.literal "0" = true := by decide
    have emptyWalk : CBindingWalk.walk 2 [[checkedAtomEntry]] final (a "0") = some [] := by
      simp [a, CBindingWalk.walk, CBindingWalk.walkOperations,
        CBindingWalk.literal, literalZero]
    rw [emptyWalk] at childAccepted
    cases childAccepted
    simp at siteMember
  exact CBindingWalk.walk_let_sites_originate_from_bindings_and_body 2
    [[checkedAtomEntry]] [checkedAtomEntry] checkedLetHead (.list [checkedLetBinding]) (a "0")
    [checkedLetBinding] [checkedAtomSite] rfl rfl rfl letAccepted
    bindingsWalkOrigin bodyOrigin checkedAtomSite (by simp)

private def checkedMatchHead : CBindingWalk.Node := .atom ⟨"match", none, 0⟩ 0
private def checkedMatchCase : CBindingWalk.Node := .list
  [.list [a "Some" 707], .atom checkedAtom checkedAtomSite.selected]
private def checkedMatchTree : CBindingWalk.Node :=
  .list [checkedMatchHead, a "0", checkedMatchCase]

example : CBindingWalk.SiteOriginatesFromNode checkedMatchTree checkedAtomSite := by
  have matchAccepted : CBindingWalk.walk 4 [[checkedAtomEntry]]
      [checkedAtomEntry] checkedMatchTree = some [checkedAtomSite] := by
    rfl
  have scrutineeOrigin : ∀ childSites,
      CBindingWalk.walk 2 [[checkedAtomEntry]] [checkedAtomEntry] (a "0") =
        some childSites →
      ∀ site, site ∈ childSites → CBindingWalk.SiteOriginatesFromNode (a "0") site := by
    intro childSites accepted site member
    have literalZero : Lexical.literal "0" = true := by decide
    have emptyWalk : CBindingWalk.walk 2 [[checkedAtomEntry]]
        [checkedAtomEntry] (a "0") = some [] := by
      simp [a, CBindingWalk.walk, CBindingWalk.walkOperations,
        CBindingWalk.literal, literalZero]
    rw [emptyWalk] at accepted
    cases accepted
    simp at member
  have caseWalkOrigin : ∀ subfuel, subfuel ≤ 2 →
      ∀ currentEnv tree childSites,
        tree ∈ CBindingWalk.matchCaseBodyNodes [checkedMatchCase] →
        CBindingWalk.walk subfuel [[checkedAtomEntry]] currentEnv tree = some childSites →
          ∀ site, site ∈ childSites → CBindingWalk.SiteOriginatesFromNode tree site := by
    intro subfuel subfuelBound currentEnv tree childSites treeMember childAccepted site member
    have treeEq : tree = .atom checkedAtom checkedAtomSite.selected := by
      simpa [CBindingWalk.matchCaseBodyNodes, checkedMatchCase] using treeMember
    subst tree
    cases subfuel with
    | zero => simp [CBindingWalk.walk, CBindingWalk.walkOperations] at childAccepted
    | succ childFuel =>
        exact CBindingWalk.walk_atom_nonliteral_sites_originate childFuel
          [[checkedAtomEntry]] currentEnv checkedAtom checkedAtomSite.selected childSites
          (by decide) childAccepted site member
  exact CBindingWalk.walk_match_sites_originate_from_scrutinee_and_cases 2
    [[checkedAtomEntry]] [checkedAtomEntry] checkedMatchHead (a "0")
    [checkedMatchCase] [checkedAtomSite] rfl rfl rfl matchAccepted
    scrutineeOrigin caseWalkOrigin checkedAtomSite (by simp)

example : ∃ actualEnv,
    (match checkedAtom.origin with
      | none => some [checkedAtomEntry]
      | some index => ([[checkedAtomEntry]][index]?) ) = some actualEnv ∧
    [checkedAtomSite] = [⟨checkedAtom.name, checkedAtomSite.selected,
      actualEnv, [checkedAtomEntry]⟩] := by
  exact CBindingWalk.walk_atom_nonliteral_site_shape 0 [[checkedAtomEntry]]
    [checkedAtomEntry] checkedAtom checkedAtomSite.selected [checkedAtomSite]
    (by decide) (by rfl)

example : (readGlobalHeader 8 2 globalOne).map
    (fun value => (value.identity, value.type, value.order)) = some (31, .integer, 2) := by
  decide

example : (readGlobalHeaders 8 0 [globalOne, form, globalTwo]).map
    (List.map fun value => (value.identity, value.type, value.order)) =
      some [(31, .integer, 0), (37, .boolean, 2)] := by
  decide

-- Even same-named, same-typed binders remain distinct by identity.
example : checkProgram 60 [form] [signature] [.var 1] = true := by decide
example : checkProgram 60 [form] [signature] [.var 0] = false := by decide
example : checkProgram 60 [form] [signature] [.int 42] = false := by decide

private theorem formHeaderOk : (readHeader 60 form).isSome = true := by native_decide
private def parsedFormHeader : Header := (readHeader 60 form).get formHeaderOk

example : checkExpr 60 [parsedFormHeader] parsedFormHeader.variables
    (parsedFormHeader.parameters.map Prod.fst) false parsedFormHeader.body (.var 1) = true := by
  have headerRead : readHeader 60 form = some parsedFormHeader :=
    (Option.some_get formHeaderOk).symm
  have parsed : [form].mapM (readHeader 60) = some [parsedFormHeader] := by
    simp only [List.mapM_cons, List.mapM_nil]
    simp [headerRead]
  have accepted : checkProgram 60 [form] [signature] [.var 1] = true := by decide
  obtain ⟨headers, parsedHeaders, checkedBodies⟩ :=
    checkProgram_bodies_checked 60 [form] [signature] [.var 1] accepted
  have headersEq : headers = [parsedFormHeader] := by
    apply Option.some.inj
    exact parsedHeaders.symm.trans parsed
  subst headers
  exact FunctionBodiesChecked.body_at (index := 0) checkedBodies
    (by rfl) (by rfl) (by rfl)

#print axioms FunctionBodiesChecked.body_at

-- Annotation and evaluation-order changes cannot be hidden by equal types.
private def addition : CBindingWalk.Node :=
  .list [a "+" 22 3, a "1", a "2"]
private def addPrimitive : Surface.Expr :=
  .lam [.integer, .integer] .integer (.add (.var 0) (.var 1))
example : checkExpr 50 [] [] [] false addition
    (.app addPrimitive [.int 1, .int 2]) = true := by decide
example : checkExpr 50 [] [] [] false addition
    (.app addPrimitive [.int 2, .int 1]) = false := by decide
example : checkExpr 50 [] [] [] false addition
    (.app (.lam [.integer, .integer] .integer (.sub (.var 0) (.var 1)))
      [.int 1, .int 2]) = false := by decide

example : checkExpr 2 [] [] [] false (a "1") (.int 1) = true ∧
    checkExprs 2 [] [] [] [a "2"] [.int 2] = true := by
  exact checkExprs_cons_inv (fuel := 2) (headers := []) (variables := [])
    (locals := []) (node := a "1") (nodes := [a "2"])
    (expression := .int 1) (expressions := [.int 2]) (by decide)

-- Parallel RHSs retain the original environment.
private def parallelLet : CBindingWalk.Node := .list [a "let",
  .list [.list [.list [a "y" 25, a "Integer"], a "x" 28 13]], a "y" 31 25]
example : checkExpr 50 [] [] [13] false parallelLet
    (.letMany [.integer] [.var 0] (.var 0)) = true := by decide

private def pathWitnessAtom : CMacroCopy.Atom := ⟨"v", none, 501⟩
private def pathWitnessTree : CBindingWalk.Node := .list
  [.atom ⟨"other", none, 502⟩ 104, .list [.atom pathWitnessAtom 103]]

private theorem pathWitnessProvenance :
    CBindingWalk.ContainsAtomSelection pathWitnessTree "v" 103 := by
  change CBindingWalk.ContainsAtomSelection
    (.list [.atom ⟨"other", none, 502⟩ 104,
      .list [.atom pathWitnessAtom 103]]) "v" 103
  refine @CBindingWalk.ContainsAtomSelection.child
    [.atom ⟨"other", none, 502⟩ 104, .list [.atom pathWitnessAtom 103]]
    (.list [.atom pathWitnessAtom 103]) "v" 103 ?_ ?_
  · simp
  · refine @CBindingWalk.ContainsAtomSelection.child
      [.atom pathWitnessAtom 103] (.atom pathWitnessAtom 103) "v" 103 ?_ ?_
    · simp
    · exact CBindingWalk.ContainsAtomSelection.atom pathWitnessAtom 103

example : ∃ path atom,
    CBindingWalk.nodeAtPath pathWitnessTree path = some (.atom atom 103) ∧
      atom.name = "v" :=
  CBindingWalk.containsAtomSelection_has_path pathWitnessProvenance

example : CBindingWalk.nodeAtPath pathWitnessTree [1, 0] =
    some (.atom pathWitnessAtom 103) := rfl

private def pathWitnessSite : CBindingWalk.Site := ⟨"v", 103, [], []⟩

example : ∃ path atom,
    CBindingWalk.nodeAtPath pathWitnessTree path =
      some (.atom atom pathWitnessSite.selected) ∧ atom.name = pathWitnessSite.name :=
  CBindingWalk.siteOriginatesFromNode_has_path
    ⟨"v", 103, pathWitnessProvenance, rfl, rfl⟩

example {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool} {head : CBindingWalk.Node}
    {tail : List CBindingWalk.Node} {function : Surface.Expr}
    {arguments : List Surface.Expr}
    (classified : classifyExprListHead head = .application)
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      (.list (head :: tail)) (.app function arguments) = true) :
    checkExpr fuel headers variables locals true head function = true ∧
      checkExprs fuel headers variables locals tail arguments = true :=
  checkExpr_list_application_inv classified accepted

example {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Int}
    (accepted : checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.int value) = true) :
    selected = 0 ∧ Lexical.integerLiteral atom.name.toList = true ∧
      atom.name.toInt? = some value :=
  checkExpr_atom_int_inv accepted

example {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {atom : CMacroCopy.Atom} {selected : Nat} {value : Float}
    (accepted : checkExpr (fuel + 1) headers variables locals false
      (.atom atom selected) (.float value) = true) :
    selected = 0 ∧ (Lexical.readFloatLiteral atom.name == some value) = true :=
  checkExpr_atom_float_inv accepted

example {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool} {node : CBindingWalk.Node}
    {value : Float}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.float value) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.float value) = true :=
  checkExpr_float_shape accepted

example {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool} {node : CBindingWalk.Node}
    {value : String}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.string value) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.string value) = true :=
  checkExpr_string_shape accepted

example {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool} {node : CBindingWalk.Node}
    {value : Char}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.character value) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.character value) = true :=
  checkExpr_character_shape accepted

example {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool} {node : CBindingWalk.Node}
    {value : Bool}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference
      node (.bool value) = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) (.bool value) = true :=
  checkExpr_bool_shape accepted

example {fuel : Nat} {headers : List Header} {variables : List String}
    {locals : List Nat} {allowInference : Bool} {node : CBindingWalk.Node}
    (accepted : checkExpr (fuel + 1) headers variables locals allowInference node .unit = true) :
    ∃ atom selected,
      node = .atom atom selected ∧
      checkExpr (fuel + 1) headers variables locals allowInference
        (.atom atom selected) .unit = true :=
  checkExpr_unit_shape accepted

example {characters : List Char}
    (integer : Lexical.integerLiteral characters = true) :
    Lexical.floatLiteral characters = false :=
  Lexical.integerLiteral_not_floatLiteral characters integer

#print axioms local_reference_preserved
#print axioms checkExprs_cons_inv
#print axioms checkExpr_list_application
#print axioms checkExpr_list_application_inv
#print axioms checkExpr_atom_int_inv
#print axioms checkExpr_int_shape
#print axioms checkExpr_atom_float_inv
#print axioms checkExpr_float_shape
#print axioms checkExpr_string_shape
#print axioms checkExpr_character_shape
#print axioms checkExpr_bool_shape
#print axioms checkExpr_unit_shape
#print axioms Lexical.integerLiteral_not_floatLiteral
#print axioms signatures_preserved
#print axioms CBindingWalk.containsAtomSelection_has_path
#print axioms CBindingWalk.siteOriginatesFromNode_has_path

example : ∃ atom selectedIdentity,
    (CBindingWalk.Node.atom ⟨"x", none, 17⟩ 0) =
      .atom atom selectedIdentity ∧ 17 = atom.token ∧ Lexical.identifier atom.name = true := by
  exact binder_success_identity_lexical
    (node := .atom ⟨"x", none, 17⟩ 0) (identity := 17) (by decide)

#print axioms binder_success_identity_lexical

example : ∃ atom selectedIdentity,
    (CBindingWalk.Node.atom ⟨"x", none, 17⟩ 0) =
      .atom atom selectedIdentity ∧
    CBindingWalk.entry (.atom ⟨"x", none, 17⟩ 0) =
      some ⟨atom.name, 17, 17⟩ ∧ Lexical.identifier atom.name = true := by
  exact binder_success_entry_agreement
    (node := .atom ⟨"x", none, 17⟩ 0) (identity := 17) (by decide)

#print axioms binder_success_entry_agreement

example : ExpansionLowering.classifyExprListHead (.atom ⟨"Some", none, 0⟩ 0) = .some := by
  apply ExpansionLowering.checkExpr_list_some_classified
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (allowInference := false) (head := .atom ⟨"Some", none, 0⟩ 0)
    (typeNode := .atom ⟨"Integer", none, 0⟩ 0)
    (valueNode := .atom ⟨"0", none, 0⟩ 0)
    (ty := .integer) (value := .int 0)
  decide

example : ∃ head typeNode valueNode,
    CBindingWalk.Node.list [.atom ⟨"Some", none, 0⟩ 0,
      .atom ⟨"Integer", none, 0⟩ 0, .atom ⟨"0", none, 0⟩ 0] =
      .list [head, typeNode, valueNode] ∧
    ExpansionLowering.classifyExprListHead head = .some ∧
    ExpansionLowering.readType 1 [] typeNode = some .integer ∧
    ExpansionLowering.checkExpr 1 [] [] [] false valueNode (.int 0) = true := by
  apply ExpansionLowering.checkExpr_some_shape
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (allowInference := false)
    (node := .list [.atom ⟨"Some", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0,
      .atom ⟨"0", none, 0⟩ 0]) (ty := .integer) (value := .int 0)
  decide

example : ∃ head conditionNode yesNode noNode,
    CBindingWalk.Node.list [.atom ⟨"if", none, 0⟩ 0,
      .atom ⟨"true", none, 0⟩ 0, .atom ⟨"false", none, 0⟩ 0,
      .atom ⟨"true", none, 0⟩ 0] =
      .list [head, conditionNode, yesNode, noNode] ∧
    ExpansionLowering.classifyExprListHead head = .ifThenElse ∧
    ExpansionLowering.checkExpr 1 [] [] [] false conditionNode (.bool true) = true ∧
    ExpansionLowering.checkExpr 1 [] [] [] false yesNode (.bool false) = true ∧
    ExpansionLowering.checkExpr 1 [] [] [] false noNode (.bool true) = true := by
  apply ExpansionLowering.checkExpr_ifThenElse_shape
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (allowInference := false)
    (node := .list [.atom ⟨"if", none, 0⟩ 0, .atom ⟨"true", none, 0⟩ 0,
      .atom ⟨"false", none, 0⟩ 0, .atom ⟨"true", none, 0⟩ 0])
    (condition := .bool true) (yes := .bool false) (no := .bool true)
  decide

example : ∃ head tail,
    CBindingWalk.Node.list [.atom ⟨"true", none, 0⟩ 0] = .list (head :: tail) ∧
    ExpansionLowering.classifyExprListHead head = .application ∧
    ExpansionLowering.checkExpr 1 [] [] [] true head (.bool true) = true ∧
    ExpansionLowering.checkExprs 1 [] [] [] tail [] = true := by
  apply ExpansionLowering.checkExpr_application_shape
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (allowInference := false)
    (node := .list [.atom ⟨"true", none, 0⟩ 0])
    (function := .bool true) (arguments := [])
  decide

example : ∃ head typeNode headNode tailNode,
    CBindingWalk.Node.list [.atom ⟨"Cons", none, 0⟩ 0,
      .atom ⟨"Integer", none, 0⟩ 0, .atom ⟨"1", none, 0⟩ 0,
      .list [.atom ⟨"Nil", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0]] =
      .list [head, typeNode, headNode, tailNode] ∧
    ExpansionLowering.classifyExprListHead head = .cons ∧
    ExpansionLowering.readType 2 [] typeNode = some .integer ∧
    ExpansionLowering.checkExpr 2 [] [] [] false headNode (.int 1) = true ∧
    ExpansionLowering.checkExpr 2 [] [] [] false tailNode (.nil .integer) = true := by
  apply ExpansionLowering.checkExpr_cons_shape
    (fuel := 2) (headers := []) (variables := []) (locals := [])
    (allowInference := false)
    (node := .list [.atom ⟨"Cons", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0,
      .atom ⟨"1", none, 0⟩ 0,
      .list [.atom ⟨"Nil", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0]])
    (ty := .integer) (headValue := .int 1) (tailValue := .nil .integer)
  decide

example : ∃ head firstNode restNodes,
    CBindingWalk.Node.list [.atom ⟨"begin", none, 0⟩ 0,
      .atom ⟨"true", none, 0⟩ 0, .atom ⟨"false", none, 0⟩ 0] =
      .list (head :: firstNode :: restNodes) ∧
    ExpansionLowering.classifyExprListHead head = .begin ∧
    ExpansionLowering.checkExpr 2 [] [] [] false firstNode (.bool true) = true ∧
    ExpansionLowering.checkExprs 2 [] [] [] restNodes [.bool false] = true := by
  apply ExpansionLowering.checkExpr_begin_shape
    (fuel := 2) (headers := []) (variables := []) (locals := [])
    (allowInference := false)
    (node := .list [.atom ⟨"begin", none, 0⟩ 0,
      .atom ⟨"true", none, 0⟩ 0, .atom ⟨"false", none, 0⟩ 0])
    (first := .bool true) (rest := [.bool false])
  decide

example : ∃ head typeNode,
    CBindingWalk.Node.list [.atom ⟨"Nil", none, 0⟩ 0,
      .atom ⟨"Integer", none, 0⟩ 0] = .list [head, typeNode] ∧
    ExpansionLowering.classifyExprListHead head = .nil ∧
    ExpansionLowering.readType 1 [] typeNode = some .integer := by
  apply ExpansionLowering.checkExpr_nil_shape
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (allowInference := false)
    (node := .list [.atom ⟨"Nil", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0])
    (ty := .integer)
  decide

example : ∃ head typeNode,
    CBindingWalk.Node.list [.atom ⟨"None", none, 0⟩ 0,
      .atom ⟨"Integer", none, 0⟩ 0] = .list [head, typeNode] ∧
    ExpansionLowering.classifyExprListHead head = .none ∧
    ExpansionLowering.readType 1 [] typeNode = some .integer := by
  apply ExpansionLowering.checkExpr_none_shape
    (fuel := 1) (headers := []) (variables := []) (locals := [])
    (allowInference := false)
    (node := .list [.atom ⟨"None", none, 0⟩ 0, .atom ⟨"Integer", none, 0⟩ 0])
    (ty := .integer)
  decide

example :
    (∃ atom selected, CBindingWalk.Node.list
      [a "lambda", .list [], a "Integer", a "42"] = .atom atom selected ∧
      ExpansionLowering.checkPrimitive selected
        (.lam [] .integer (.int 42)) = true) ∨
    (∃ head params resultNode bodyNode parsed,
      CBindingWalk.Node.list [a "lambda", .list [], a "Integer", a "42"] =
        .list (head :: [.list params, resultNode, bodyNode]) ∧
      ExpansionLowering.classifyExprListHead head = .lambda ∧
      ExpansionLowering.readParameters 2 [] params = Option.some parsed ∧
      ExpansionLowering.readType 2 [] resultNode = some .integer ∧
      parsed.map Prod.snd = [] ∧
      ExpansionLowering.checkExpr 2 [] [] (parsed.map Prod.fst ++ []) false bodyNode (.int 42) = true) := by
  apply ExpansionLowering.checkExpr_lambda_shape
    (fuel := 2) (headers := []) (variables := []) (locals := [])
    (allowInference := false)
    (node := .list [a "lambda", .list [], a "Integer", a "42"])
    (types := []) (result := .integer) (body := .int 42)
  decide

#print axioms ExpansionLowering.checkExpr_list_some_classified
#print axioms ExpansionLowering.checkExpr_some_shape
#print axioms ExpansionLowering.checkExpr_ifThenElse_shape
#print axioms ExpansionLowering.checkExpr_application_shape
#print axioms ExpansionLowering.checkExpr_cons_shape
#print axioms ExpansionLowering.checkExpr_begin_shape
#print axioms ExpansionLowering.checkExpr_nil_shape
#print axioms ExpansionLowering.checkExpr_none_shape
#print axioms ExpansionLowering.checkExpr_lambda_shape
#print axioms ExpansionLowering.checkPrimitive_selected_ids
#print axioms ExpansionLowering.checkPrimitive_eq_primitive
#print axioms ExpansionLowering.checkExpr_list_application_classified
#print axioms ExpansionLowering.checkExpr_list_ifThenElse_classified
#print axioms ExpansionLowering.checkExpr_list_cons_classified
#print axioms ExpansionLowering.checkExpr_list_begin_classified
#print axioms ExpansionLowering.checkExpr_list_lambda_classified
#print axioms ExpansionLowering.checkExpr_list_letMany_classified
#print axioms ExpansionLowering.checkExpr_list_match_classified
#print axioms ExpansionLowering.checkExpr_optionMatch_classified
#print axioms ExpansionLowering.checkExpr_list_nil_classified
#print axioms ExpansionLowering.checkExpr_list_none_classified
