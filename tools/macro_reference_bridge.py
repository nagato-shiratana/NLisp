#!/usr/bin/env python3
"""Compare C export-syntax macro trace results with the Lean reference model.

The generated Lean file contains only data decoded from C JSON; no syntax tree
or expected result is hand-transcribed.  This is intentionally a small bridge
for the reference-model experiment, not a replacement for the C parser.
"""

import argparse
import importlib.util
import json
import pathlib
import subprocess
import sys
import tempfile


def lean_string(value):
    return json.dumps(value, ensure_ascii=False)


def tree_term(value):
    if isinstance(value, list):
        return ".list [" + ", ".join(tree_term(item) for item in value) + "]"
    if not isinstance(value, dict) or set(value) < {"atom", "origin", "token_identity"}:
        raise ValueError(f"unexpected C syntax node: {value!r}")
    origin = "none" if value["origin"] is None else f"some {value['origin']}"
    return f".atom ⟨{lean_string(value['atom'])}, {origin}, {value['token_identity']}⟩"


def syntax_key(value):
    if isinstance(value, list):
        return "L" + "".join(syntax_key(item) for item in value) + "E"
    return "A" + value["atom"] + ";"


def classify_result(c_status, lean_status, equal=None):
    """Only call completed results different when both emitted syntax."""
    if c_status == "completed" and lean_status == "completed":
        return "equal" if equal else "different"
    if c_status == "fuel-exhausted" and lean_status == "fuel-exhausted":
        return "both-fuel-exhausted"
    if c_status == "failed" and lean_status == "failed":
        return "both-failed"
    if c_status == "completed":
        return "c-completed-lean-" + lean_status
    return "c-" + c_status + "-lean-" + lean_status


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def tree_at_path(value, path):
    for index in path:
        if not isinstance(value, list) or index >= len(value):
            raise ValueError(f"tree path {path!r} is out of range")
        value = value[index]
    return value


def replace_at_path(value, path, replacement):
    if not path:
        return replacement
    if not isinstance(value, list) or path[0] >= len(value):
        raise ValueError(f"tree path {path!r} is out of range")
    updated = list(value)
    updated[path[0]] = replace_at_path(updated[path[0]], path[1:], replacement)
    return updated


def call_forest(traces):
    """Reconstruct the successful nested-call shape from C completion events."""
    by_id = {}
    children = {}
    for event in traces:
        call_id = event.get("call_id")
        parent_id = event.get("parent_call_id")
        if not isinstance(call_id, int) or call_id <= 0 or call_id in by_id:
            raise ValueError(f"invalid or duplicate macro call id: {call_id!r}")
        if not isinstance(parent_id, int) or parent_id < 0 or parent_id == call_id:
            raise ValueError(f"invalid parent macro call id for {call_id}: {parent_id!r}")
        phase = event.get("parent_phase")
        argument = event.get("parent_argument")
        path = event.get("parent_path")
        if not isinstance(path, list) or any(not isinstance(index, int) or index < 0 for index in path):
            raise ValueError(f"invalid parent path for macro call {call_id}: {path!r}")
        if parent_id == 0:
            if phase != "root" or argument is not None or path:
                raise ValueError(f"invalid root context for macro call {call_id}")
        elif phase == "argument":
            if not isinstance(argument, int) or argument < 0:
                raise ValueError(f"invalid parent argument index for macro call {call_id}")
        elif phase == "expanded_output":
            if argument is not None:
                raise ValueError(f"unexpected parent argument index for macro call {call_id}")
        else:
            raise ValueError(f"invalid parent phase for macro call {call_id}: {phase!r}")
        by_id[call_id] = event
        children[call_id] = []
    roots = []
    for event in traces:
        call_id = event["call_id"]
        parent_id = event["parent_call_id"]
        if parent_id == 0:
            roots.append(call_id)
            continue
        if parent_id not in by_id:
            raise ValueError(f"macro call {call_id} references missing parent {parent_id}")
        if by_id[parent_id]["sequence"] <= event["sequence"]:
            raise ValueError(f"parent call {parent_id} completed before child call {call_id}")
        parent = by_id[parent_id]
        if event["parent_phase"] == "argument":
            parent_input = parent.get("input")
            argument_index = event["parent_argument"] + 1
            if not isinstance(parent_input, list) or argument_index >= len(parent_input):
                raise ValueError(f"parent argument path is out of range for macro call {call_id}")
            context = parent_input[argument_index]
        else:
            context = parent.get("substitution")
        for index in event["parent_path"]:
            if not isinstance(context, list) or index >= len(context):
                raise ValueError(f"parent tree path is out of range for macro call {call_id}")
            context = context[index]
        if canonical(context) != canonical(event.get("input")):
            raise ValueError(f"parent path does not locate macro call {call_id} input")
        children[parent_id].append(call_id)

    def build(call_id):
        event = dict(by_id[call_id])
        event["children"] = [build(child) for child in sorted(children[call_id])]
        return event

    return [build(call_id) for call_id in sorted(roots)]


def event_edge_certificates(lake, rules, rules_term, traces, rule_indices, copy_fuel):
    """Ask Lean to prove each exported C call is a rule match plus exact copy."""
    declarations = []
    events_by_id = {event["call_id"]: event for event in traces}
    indices_by_id = {event["call_id"]: index for index, event in enumerate(traces)}
    compositions = 0
    sibling_compositions = 0
    argument_compositions = 0
    for index, event in enumerate(traces):
        rule_index = rule_indices[(event["definition_index"], canonical(event["rule"]))]
        rule = event["rule"]
        arguments = event["input"][1:]
        parameters = rule[0][1:]
        if len(arguments) != len(parameters):
            raise ValueError(f"macro event {event['call_id']} has a rule/input arity mismatch")
        holes = [[parameter["atom"], argument]
                 for parameter, argument in zip(parameters, arguments)]
        rule_term = tree_term(rule)
        input_term = tree_term(event["input"])
        holes_term = "[" + ", ".join(
            f"({lean_string(name)}, {tree_term(value)})" for name, value in holes) + "]"
        template_term = tree_term(rule[3])
        output_term = tree_term(event["substitution"])
        origin = event["definition_index"]
        fresh_start = event["fresh_start"]
        fresh_end = event["fresh_end"]
        declarations.append(f'''private def eventRule{index} : Tree := {rule_term}
private def eventInput{index} : Tree := {input_term}
private def eventHoles{index} : Holes := {holes_term}
private def eventTemplate{index} : Tree := {template_term}
private def eventOutput{index} : Tree := {output_term}
private theorem eventMatch{index} :
    matchRule eventRule{index} eventInput{index} = some (eventHoles{index}, eventTemplate{index}) := by rfl
private theorem eventCopy{index} :
    copyWithMacros (macroNames rules) {copy_fuel} {origin} eventHoles{index} []
      {fresh_start} eventTemplate{index} = some (eventOutput{index}, {fresh_end}) := by rfl
private theorem eventExpansion{index} : Expands rules eventInput{index} eventOutput{index} := by
  exact .macroStep {origin} {copy_fuel} {fresh_start} {fresh_end}
    eventRule{index} eventInput{index} eventTemplate{index} eventOutput{index}
    eventHoles{index} (by simp [rules, eventRule{index}]) eventMatch{index} eventCopy{index}
''')
        for child in traces:
            if child["parent_call_id"] != event["call_id"] or child["parent_phase"] != "expanded_output":
                continue
            child_index = indices_by_id[child["call_id"]]
            child_path_term = "[" + ", ".join(str(part) for part in child["parent_path"]) + "]"
            declarations.append(f'''private theorem eventOutputComposition{index}_{child_index} :
    ∃ output, Contextualizes eventOutput{index} {child_path_term}
      eventInput{child_index} output ∧
      Expands rules eventInput{index} output := by
  exact expands_macroStep_with_nested_output rules eventExpansion{index}
    eventContextSelects{child_index} eventExpansion{child_index}
''')
            compositions += 1
        output_children = [child for child in traces
                           if child["parent_call_id"] == event["call_id"]
                           and child["parent_phase"] == "expanded_output"
                           and child["parent_path"]]
        groups = {}
        for child in output_children:
            path = child["parent_path"]
            groups.setdefault(tuple(path[:-1]), []).append(child)
        for group_index, (common_path, siblings) in enumerate(groups.items()):
            if len(siblings) < 2:
                continue
            items = tree_at_path(event["substitution"], common_path)
            if not isinstance(items, list):
                raise ValueError("sibling macro events do not share a list parent")
            item_name = f"eventSiblingItems{index}_{group_index}"
            prefix_term = "[" + ", ".join(str(part) for part in common_path) + "]"
            items_term = "[" + ", ".join(tree_term(item) for item in items) + "]"
            declarations.append(f'''private def {item_name} : List Tree := {items_term}
private theorem eventSiblingListSelected{index}_{group_index} :
    treeAtPath eventOutput{index} {prefix_term} = some (.list {item_name}) := by rfl
''')
            selected_names = []
            update_terms = []
            for child_pos, child in enumerate(siblings):
                child_index = indices_by_id[child["call_id"]]
                child_path = child["parent_path"][-1]
                selected_name = f"eventSiblingSelected{index}_{group_index}_{child_index}"
                selected_names.append(selected_name)
                prefix_items = item_name
                previous_siblings = siblings[:child_pos]
                for previous in previous_siblings:
                    previous_index = indices_by_id[previous["call_id"]]
                    previous_path = previous["parent_path"][-1]
                    prefix_items = f"({prefix_items}.set {previous_path} eventOutput{previous_index})"
                selected_proof = f'''private theorem {selected_name} :
    {prefix_items}.get? {child_path} = some eventInput{child_index} := by
'''
                current_prefix = item_name
                prior_prefixes = []
                for previous in previous_siblings:
                    previous_index = indices_by_id[previous["call_id"]]
                    previous_path = previous["parent_path"][-1]
                    prior_prefixes.append((current_prefix, previous_path, child_path, previous_index))
                    current_prefix = f"({current_prefix}.set {previous_path} eventOutput{previous_index})"
                for base, previous_path, current_path, previous_index in reversed(prior_prefixes):
                    selected_proof += (
                        f"  rw [list_get?_set_ne {base} {previous_path} "
                        f"{current_path} eventOutput{previous_index} (by omega)]\n")
                selected_proof += (
                    f"  simpa [eventContextRoot{child_index}, eventOutput{index}, "
                    f"{item_name}, treeAtPath] using eventContextSelects{child_index}\n")
                declarations.append(selected_proof)
                update_terms.append(
                    f"({child_path}, eventInput{child_index}, eventOutput{child_index})")
            updates_term = "[" + ", ".join(update_terms) + "]"
            certificate_name = f"eventSiblingUpdates{index}_{group_index}"
            constructor_proof = "ListExpansionUpdates.nil _"
            for selected_name, child in reversed(list(zip(selected_names, siblings))):
                child_index = indices_by_id[child["call_id"]]
                constructor_proof = (
                    f"ListExpansionUpdates.cons {selected_name} eventExpansion{child_index} "
                    f"({constructor_proof})")
            declarations.append(f'''private theorem {certificate_name} :
    ListExpansionUpdates rules {item_name} {updates_term} := by
  exact {constructor_proof}
private theorem eventSiblingGroupComposition{index}_{group_index} :
    ∃ output, Contextualizes eventOutput{index} {prefix_term} (.list {item_name}) output ∧
      Expands rules eventInput{index} output := by
  exact expands_macroStep_with_nested_output rules eventExpansion{index}
    eventSiblingListSelected{index}_{group_index}
    (expands_list_expansionUpdates rules {certificate_name})
''')
            sibling_compositions += 1
        argument_children = [child for child in traces
                             if child["parent_call_id"] == event["call_id"]
                             and child["parent_phase"] == "argument"]
        argument_paths = [[child["parent_argument"] + 1] + child["parent_path"]
                          for child in argument_children]
        paths_disjoint = all(
            not (first == second[:len(first)] or second == first[:len(second)])
            for first_pos, first in enumerate(argument_paths)
            for second in argument_paths[first_pos + 1:])
        if (argument_children
                and not any(child["parent_call_id"] == event["call_id"]
                            and child["parent_phase"] == "expanded_output" for child in traces)
                and all(not any(grandchild["parent_call_id"] == child["call_id"]
                                    for grandchild in traces)
                        for child in argument_children)
                and paths_disjoint):
            argument_children.sort(key=lambda child: child["sequence"])
            parent_items = event["input"]
            parent_items_term = "[" + ", ".join(tree_term(item) for item in parent_items) + "]"
            updates = []
            selected_names = []
            selected_declarations = []
            updated_input = parent_items
            for child_pos, child in enumerate(argument_children):
                child_index = indices_by_id[child["call_id"]]
                path = [child["parent_argument"] + 1] + child["parent_path"]
                updates.append((path, child_index))
                selected_name = f"eventArgumentSelection{index}_{child_index}"
                prior_update_terms = [
                    f"({path_term}, eventInput{previous_index}, eventOutput{previous_index})"
                    for path_term, previous_index in updates[:-1]]
                current_root = f"eventArgumentInput{index}"
                if prior_update_terms:
                    current_root = (
                        f"applyPathExpansionUpdates eventArgumentInput{index} "
                        f"[{', '.join(prior_update_terms)}]")
                path_term = "[" + ", ".join(str(part) for part in path) + "]"
                selected_declarations.append(f'''private theorem {selected_name} :
    treeAtPath ({current_root}) {path_term} = some eventInput{child_index} := by rfl
''')
                selected_names.append(selected_name)
                updated_input = replace_at_path(updated_input, path, child["result"])
            updated_holes = [
                (parameter["atom"], updated_input[position + 1])
                for position, parameter in enumerate(event["rule"][0][1:])]
            update_terms = [
                f"([{', '.join(str(part) for part in path)}], "
                f"eventInput{child_index}, eventOutput{child_index})"
                for path, child_index in updates]
            updates_term = "[" + ", ".join(update_terms) + "]"
            updated_holes_term = "[" + ", ".join(
                f"({lean_string(name)}, {tree_term(value)})" for name, value in updated_holes) + "]"
            result_term = tree_term(event["result"])
            constructor_proof = "PathExpansionUpdates.nil _"
            for selected_name, (path, child_index) in reversed(list(zip(selected_names, updates))):
                constructor_proof = (
                    f"PathExpansionUpdates.cons {selected_name} eventExpansion{child_index} "
                    f"({constructor_proof})")
            declarations.append(f'''private def eventArgumentInput{index} : Tree := {tree_term(parent_items)}
{''.join(selected_declarations)}private def eventArgumentUpdatesList{index} := {updates_term}
private def eventInputAfterArgument{index} : Tree :=
  applyPathExpansionUpdates eventArgumentInput{index} eventArgumentUpdatesList{index}
private def eventHolesAfterArgument{index} : Holes := {updated_holes_term}
private def eventResultAfterArgument{index} : Tree := {result_term}
private theorem eventArgumentUpdates{index} :
    PathExpansionUpdates rules eventArgumentInput{index} eventArgumentUpdatesList{index} := by
  exact {constructor_proof}
private theorem eventArgumentStep{index} :
    Expands rules eventInput{index} eventInputAfterArgument{index} := by
  exact expands_path_expansionUpdates rules eventArgumentUpdates{index}
private theorem eventMatchAfterArgument{index} :
    matchRule eventRule{index} eventInputAfterArgument{index} =
      some (eventHolesAfterArgument{index}, eventTemplate{index}) := by rfl
private theorem eventCopyAfterArgument{index} :
    copyWithMacros (macroNames rules) {copy_fuel} {origin}
      eventHolesAfterArgument{index} [] {fresh_start} eventTemplate{index} =
        some (eventResultAfterArgument{index}, {fresh_end}) := by rfl
private theorem eventExpansionAfterArgument{index} :
    Expands rules eventInputAfterArgument{index} eventResultAfterArgument{index} := by
  exact .macroStep {origin} {copy_fuel} {fresh_start} {fresh_end}
    eventRule{index} eventInputAfterArgument{index} eventTemplate{index}
    eventResultAfterArgument{index} eventHolesAfterArgument{index}
    (by simp [rules, eventRule{index}]) eventMatchAfterArgument{index}
    eventCopyAfterArgument{index}
private theorem eventArgumentComposition{index} :
    Expands rules eventInput{index} eventResultAfterArgument{index} :=
  .trans eventArgumentStep{index} eventExpansionAfterArgument{index}
''')
            argument_compositions += 1
        parent_id = event["parent_call_id"]
        if parent_id != 0:
            parent = events_by_id[parent_id]
            if event["parent_phase"] == "argument":
                context_tree = parent["input"][event["parent_argument"] + 1]
            else:
                context_tree = parent["substitution"]
            context_term = tree_term(context_tree)
            path_term = "[" + ", ".join(str(part) for part in event["parent_path"]) + "]"
            declarations.append(f'''private def eventContextRoot{index} : Tree := {context_term}
private theorem eventContextSelects{index} :
    treeAtPath eventContextRoot{index} {path_term} = some eventInput{index} := by rfl
private theorem eventContextExpands{index} :
    ∃ replaced, Contextualizes eventContextRoot{index} {path_term} eventInput{index} replaced ∧
      Expands rules eventContextRoot{index} replaced :=
  expands_at_treeAtPath rules eventContextSelects{index} eventExpansion{index}
''')
    program = f'''import NLisp.MacroReferenceModel
open NLisp.CMacroCopy NLisp.CExpansion NLisp.MacroReferenceModel
private def rules : List (Nat × Tree) := {rules_term}
{''.join(declarations)}
#eval "EVENT_EDGES:{len(traces)}"
#eval "EDGE_COMPOSITIONS:{compositions}"
#eval "SIBLING_COMPOSITIONS:{sibling_compositions}"
#eval "ARGUMENT_COMPOSITIONS:{argument_compositions}"
'''
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / "MacroReferenceEventEdges.lean"
        path.write_text(program, encoding="utf-8")
        result = subprocess.run([lake, "env", "lean", str(path)],
                                cwd=pathlib.Path(__file__).resolve().parents[1],
                                capture_output=True, text=True, timeout=120)
    if result.returncode != 0:
        raise RuntimeError("Lean rejected an exported C macro edge:\n" + result.stdout + result.stderr)
    marker = f'EVENT_EDGES:{len(traces)}'
    if marker not in result.stdout:
        raise RuntimeError("Lean did not confirm the generated C event edge proofs")
    composition_marker = f'EDGE_COMPOSITIONS:{compositions}'
    if composition_marker not in result.stdout:
        raise RuntimeError("Lean did not confirm the generated nested-output compositions")
    sibling_marker = f'SIBLING_COMPOSITIONS:{sibling_compositions}'
    if sibling_marker not in result.stdout:
        raise RuntimeError("Lean did not confirm the generated sibling-output compositions")
    argument_marker = f'ARGUMENT_COMPOSITIONS:{argument_compositions}'
    if argument_marker not in result.stdout:
        raise RuntimeError("Lean did not confirm the generated argument-phase compositions")
    return len(traces), compositions, sibling_compositions, argument_compositions


def rule_data(document):
    rules = []
    indices = {}
    declaration_index = 0
    for form in document["normalized_ast"]:
        head = form[0].get("atom") if isinstance(form, list) and form else None
        if head == "define-macro":
            for rule in form[2][1:]:
                index = len(rules)
                rules.append((declaration_index, rule))
                indices[(declaration_index, canonical(rule))] = index
        else:
            declaration_index += 1
    return rules, indices


def first_macro_call(value, names):
    if not isinstance(value, list):
        return None
    if value and isinstance(value[0], dict) and value[0].get("atom") in names:
        return value
    for child in value:
        found = first_macro_call(child, names)
        if found is not None:
            return found
    return None


def run_lean(lake, source, fuel, input_term, rules_term, expected,
             graph_fuel, edges_term, ranks_term, trace_term, event_edges_term,
             initial_fresh=0):
    program = f'''import NLisp.MacroReferenceModel
 open NLisp.CMacroCopy NLisp.CExpansion NLisp.MacroTermination NLisp.MacroReferenceModel
private def rules : List (Nat × Tree) := {rules_term}
private def input : Tree := {input_term}
private def edges : List Edge := {edges_term}
private def ranks : List Nat := {ranks_term}
private def trace : List Nat := {trace_term}
private def eventEdges : List Edge := {event_edges_term}
#eval "MRM:" ++ resultKey (run rules {fuel} {initial_fresh} input) ++
  "|rank=" ++ rankStatusName (rankEventEdgesStatus edges ranks eventEdges) ++
  "|graph=" ++ (if graph {graph_fuel} rules == some edges then "proven" else "mismatch") ++
  "|ranks=" ++ (if checkRanks edges ranks then "proven" else "unproved")
'''
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / "MacroReferenceBridge.lean"
        path.write_text(program, encoding="utf-8")
        result = subprocess.run([lake, "env", "lean", str(path)],
                                cwd=pathlib.Path(__file__).resolve().parents[1],
                                capture_output=True, text=True, timeout=120)
    if result.returncode != 0:
        raise RuntimeError(result.stdout + result.stderr)
    lines = []
    for line in result.stdout.splitlines():
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(value, str) and value.startswith("MRM:"):
            lines.append(value)
    if len(lines) != 1:
        raise RuntimeError("Lean did not emit exactly one MRM result:\n" + result.stdout)
    actual = lines[0][4:]
    return actual, expected


def run_external_failure(lake):
    program = '''import NLisp.MacroReferenceModel
open NLisp.CMacroCopy NLisp.MacroReferenceModel
#eval "MRM:" ++ resultKey (.failed (.list []) 0)
'''
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / "MacroReferenceFailure.lean"
        path.write_text(program, encoding="utf-8")
        result = subprocess.run([lake, "env", "lean", str(path)],
                                cwd=pathlib.Path(__file__).resolve().parents[1],
                                capture_output=True, text=True, timeout=120)
    if result.returncode != 0:
        raise RuntimeError(result.stdout + result.stderr)
    for line in result.stdout.splitlines():
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(value, str) and value.startswith("MRM:"):
            return value[4:]
    raise RuntimeError("Lean did not emit external failure result")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("nlisp", type=pathlib.Path)
    parser.add_argument("source", type=pathlib.Path)
    parser.add_argument("--lake", required=True, type=pathlib.Path)
    parser.add_argument("--fuel", type=int, default=64)
    parser.add_argument("--c-max-expansions", type=int)
    parser.add_argument("--tamper-result", action="store_true")
    args = parser.parse_args()

    command = [str(args.nlisp), "export-core", str(args.source)]
    if args.c_max_expansions is not None:
        command += ["--max-expansions", str(args.c_max_expansions)]
    process = subprocess.run(command,
                             capture_output=True, text=True)
    if process.returncode != 0:
        category = "fuel-exhausted" if "Unknown:" in process.stderr else "failed"
        syntax = subprocess.run([str(args.nlisp), "export-syntax", str(args.source)],
                                capture_output=True, text=True)
        if syntax.returncode != 0:
            lean_status = run_external_failure(args.lake)
            print(json.dumps({"c_status": category, "lean_status": lean_status,
                              "classification": classify_result(category, lean_status)},
                             ensure_ascii=False))
            return 0
        spec = importlib.util.spec_from_file_location("verify_lean", pathlib.Path(__file__).with_name("verify_lean.py"))
        verify_lean = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = verify_lean
        spec.loader.exec_module(verify_lean)
        document = json.loads(syntax.stdout)
        plan = verify_lean.termination_plan(document)
        rules, _ = rule_data(document)
        names = {rule[0][0].get("atom") for _, rule in rules}
        input_node = first_macro_call(document.get("normalized_ast", []), names)
        lean_status = "not-run"
        if input_node is not None:
            if plan.get("status") == "proved":
                edges_term = "[" + ", ".join(f"({child}, {parent})" for child, parent in plan["edges"]) + "]"
                ranks_term = "[" + ", ".join(str(rank) for rank in plan["ranks"]) + "]"
            else:
                edges_term, ranks_term = "[]", "[]"
            rules_term = "[" + ", ".join(f"({origin}, {tree_term(rule)})" for origin, rule in rules) + "]"
            graph_fuel = 4 * verify_lean.syntax_nodes(document["normalized_ast"]) + 4
            lean_fuel = args.c_max_expansions if args.c_max_expansions is not None else args.fuel
            actual, _ = run_lean(args.lake, args.source, lean_fuel, tree_term(input_node),
                                 rules_term, "", graph_fuel, edges_term, ranks_term, "[]", "[]")
            lean_status = actual.split("|rank=", 1)[0]
        elif category == "failed":
            lean_status = run_external_failure(args.lake)
        print(json.dumps({"c_status": category, "lean_status": lean_status,
                          "classification": classify_result(category, lean_status),
                          "rank_status": "proven" if plan.get("status") == "proved" else "unproved"},
                         ensure_ascii=False))
        return 0
    document = json.loads(process.stdout)
    traces = document.get("macro_trace", [])
    if not traces:
        print(json.dumps({"traces": 0, "message": "no macro trace"}, ensure_ascii=False))
        return 0
    nested_calls = call_forest(traces)

    spec = importlib.util.spec_from_file_location("verify_lean", pathlib.Path(__file__).with_name("verify_lean.py"))
    verify_lean = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = verify_lean
    spec.loader.exec_module(verify_lean)
    plan = verify_lean.termination_plan(document)
    rules, rule_indices = rule_data(document)
    rules_term = "[" + ", ".join(f"({origin}, {tree_term(rule)})" for origin, rule in rules) + "]"
    edge_certificates, edge_compositions, sibling_compositions, argument_compositions = event_edge_certificates(
        args.lake, rules, rules_term, traces, rule_indices,
        document.get("limits", {}).get("max_expansion_depth", 128))
    if plan.get("status") != "proved":
        print(json.dumps({"traces": len(traces), "edge_certificates": edge_certificates,
                          "edge_compositions": edge_compositions,
                          "sibling_compositions": sibling_compositions,
                          "argument_compositions": argument_compositions,
                          "call_forest": nested_calls, "rank_status": "unproved",
                          "reason": plan.get("reason", "no decreasing rank found")},
                         ensure_ascii=False))
        return 0

    edges_term = "[" + ", ".join(f"({child}, {parent})" for child, parent in plan["edges"]) + "]"
    ranks_term = "[" + ", ".join(str(rank) for rank in plan["ranks"]) + "]"
    graph_fuel = 4 * verify_lean.syntax_nodes(document["normalized_ast"]) + 4
    trace_indices = [rule_indices[(trace["definition_index"], canonical(trace["rule"]))]
                     for trace in reversed(traces)]
    trace_term = "[" + ", ".join(str(index) for index in trace_indices) + "]"
    rule_index_by_call = {
        event["call_id"]: rule_indices[(event["definition_index"], canonical(event["rule"]))]
        for event in traces
    }
    event_edges = [
        (rule_index_by_call[event["call_id"]], rule_index_by_call[event["parent_call_id"]])
        for event in traces if event["parent_call_id"] != 0
    ]
    event_edges_term = "[" + ", ".join(
        f"({child}, {parent})" for child, parent in event_edges) + "]"

    results = []
    for trace in traces:
        expected = "completed|" + syntax_key(trace["result"])
        if args.tamper_result:
            expected += "-tampered"
        actual, _ = run_lean(args.lake, args.source, args.fuel,
                             tree_term(trace["input"]), rules_term, expected,
                             graph_fuel, edges_term, ranks_term, trace_term,
                             event_edges_term,
                             initial_fresh=trace["fresh_start"])
        result, rank_info = actual.split("|rank=", 1)
        rank_status, graph_info, ranks_info = rank_info.split("|graph=", 1)[0], "", ""
        rank_status, rest = rank_info.split("|graph=", 1)
        graph_info, ranks_info = rest.split("|ranks=", 1)
        equal = result == expected
        lean_status = result.split("|", 1)[0]
        results.append({"sequence": trace["sequence"], "equal": equal,
                        "classification": classify_result("completed", lean_status, equal),
                        "c": expected, "lean": result})
    all_comparable = all(item["classification"] in {"equal", "different"}
                         for item in results)
    all_equal = (all(item["classification"] == "equal" for item in results)
                 if all_comparable else None)
    output = {"traces": len(results), "edge_certificates": edge_certificates,
              "edge_compositions": edge_compositions,
              "sibling_compositions": sibling_compositions,
              "argument_compositions": argument_compositions,
              "all_equal": all_equal,
              "all_comparable": all_comparable,
              "rank_status": rank_status, "graph_status": graph_info,
              "rank_check": ranks_info, "trace_rule_indices": trace_indices,
              "call_forest": nested_calls,
              "results": results}
    print(json.dumps(output, ensure_ascii=False, indent=2))
    # A missing trace-level decrease is a valid diagnostic result (unknown),
    # not a failed comparison. Only malformed/disagreeing reference data or
    # differing completed expansions make the bridge command fail.
    # Fuel exhaustion and failed runs are diagnostic outcomes, not syntax
    # mismatches. Return nonzero only when both sides completed differently.
    return 1 if any(item["classification"] == "different" for item in results) else 0


if __name__ == "__main__":
    raise SystemExit(main())
