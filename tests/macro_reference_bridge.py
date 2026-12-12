import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
NLISP = pathlib.Path(sys.argv.pop(1)).resolve()
LAKE = pathlib.Path(sys.argv.pop(1)).resolve()
BRIDGE = ROOT / "tools" / "macro_reference_bridge.py"


class MacroReferenceBridge(unittest.TestCase):
    def run_bridge(self, source, *extra):
        return subprocess.run(
            [sys.executable, str(BRIDGE), str(NLISP), str(source), "--lake", str(LAKE), *extra],
            cwd=ROOT, capture_output=True, text=True, timeout=120)

    def test_equal_and_rank_proven(self):
        result = self.run_bridge(ROOT / "examples" / "recursive_expansion.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_status"], "proven")
        self.assertEqual(data["graph_status"], "proven")

    def test_equal_with_sibling_calls_ranked_by_call_tree_edges(self):
        result = self.run_bridge(ROOT / "examples" / "math_macros.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_status"], "proven")

    def test_real_match_rows_replay_and_rank(self):
        result = self.run_bridge(ROOT / "examples" / "match_macro_rows.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_status"], "proven")
        self.assertEqual(data["graph_status"], "proven")
        self.assertEqual(data["edge_compositions"], 2)

    def test_match_let_bodies_replay_and_rank(self):
        result = self.run_bridge(ROOT / "examples" / "match_let_macro_body.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_status"], "proven")
        self.assertEqual(data["graph_status"], "proven")
        self.assertEqual(data["edge_compositions"], 4)

    def test_literal_macro_scrutinee_with_let_rows_replays_and_ranks(self):
        result = self.run_bridge(ROOT / "examples" / "match_macro_scrutinee_let_rows.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_status"], "proven")
        self.assertEqual(data["graph_status"], "proven")
        self.assertEqual(data["edge_compositions"], 5)

    def test_literal_macro_scrutinee_with_lambda_rows_replays_and_ranks(self):
        result = self.run_bridge(ROOT / "examples" / "match_macro_scrutinee_lambda_rows.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_status"], "proven")
        self.assertEqual(data["graph_status"], "proven")
        self.assertEqual(data["edge_compositions"], 3)

    def test_literal_macro_scrutinee_with_mixed_rows_replays(self):
        result = self.run_bridge(ROOT / "examples" / "match_macro_scrutinee_mixed_rows.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_check"], "proven")
        self.assertEqual(data["graph_status"], "proven")
        self.assertEqual(data["traces"], 6)
        self.assertEqual(data["edge_compositions"], 4)

    def test_nested_match_with_recursive_macro_calls_replays(self):
        result = self.run_bridge(ROOT / "examples" / "match_nested_macro_calls.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])

    def test_nested_match_macro_and_lambda_fixtures_replay(self):
        fixtures = [
            "match_lambda_macro_body.nlisp",
            "match_lambda_recursive_args.nlisp",
            "match_macro_nested_args.nlisp",
            "match_macro_multi_nested_args.nlisp",
        ]
        for fixture in fixtures:
            with self.subTest(fixture=fixture):
                result = self.run_bridge(ROOT / "examples" / fixture)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                data = json.loads(result.stdout)
                self.assertTrue(data["all_equal"])
                self.assertEqual(data["rank_check"], "proven")
                self.assertEqual(data["graph_status"], "proven")

    def test_typed_nested_rows_with_literal_macro_calls_replay(self):
        result = self.run_bridge(ROOT / "examples" / "match_typed_nested_rows.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_check"], "proven")
        self.assertEqual(data["graph_status"], "proven")

    def test_typed_nested_let_rows_with_literal_macro_calls_replay(self):
        result = self.run_bridge(ROOT / "examples" / "match_typed_nested_let_rows.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_status"], "proven")
        self.assertEqual(data["rank_check"], "proven")
        self.assertEqual(data["graph_status"], "proven")
        self.assertEqual(data["traces"], 5)

    def test_typed_lambda_rows_with_literal_macro_calls_replay(self):
        result = self.run_bridge(ROOT / "examples" / "match_typed_lambda_rows.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_check"], "proven")
        self.assertEqual(data["graph_status"], "proven")
        self.assertEqual(data["traces"], 3)

    def test_typed_nested_match_rows_with_literal_macro_calls_replay(self):
        result = self.run_bridge(ROOT / "examples" / "match_typed_nested_match_rows.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_check"], "proven")
        self.assertEqual(data["graph_status"], "proven")
        self.assertEqual(data["traces"], 4)

    def test_intentional_syntax_mismatch_is_detected(self):
        result = self.run_bridge(ROOT / "examples" / "recursive_expansion.nlisp", "--tamper-result")
        self.assertNotEqual(result.returncode, 0)
        data = json.loads(result.stdout)
        self.assertFalse(data["all_equal"])
        self.assertTrue(all(item["classification"] == "different"
                            for item in data["results"]))

    def test_unknown_and_lean_fuel_are_reported_together(self):
        result = self.run_bridge(ROOT / "examples" / "recursive_expansion.nlisp",
                                 "--c-max-expansions", "0", "--fuel", "0")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertEqual(data["c_status"], "fuel-exhausted")
        self.assertEqual(data["lean_status"], "fuel-exhausted")
        self.assertEqual(data["classification"], "both-fuel-exhausted")

    def test_c_completed_lean_fuel_exhausted_is_diagnostic_not_mismatch(self):
        result = self.run_bridge(ROOT / "examples" / "recursive_expansion.nlisp",
                                 "--fuel", "0")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(all(item["classification"] ==
                            "c-completed-lean-fuel-exhausted"
                            for item in data["results"]))
        self.assertIsNone(data["all_equal"])
        self.assertFalse(data["all_comparable"])

    def test_rank_unknown_is_diagnostic(self):
        with tempfile.TemporaryDirectory() as directory:
            source = pathlib.Path(directory) / "cycle.nlisp"
            source.write_text(
                "(define-macro loop (syntax-rules/typed "
                "((loop) () (Syntax Integer) (loop))))\n"
                "(defun main () Integer (loop))\n")
            result = self.run_bridge(source, "--c-max-expansions", "0", "--fuel", "0")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(json.loads(result.stdout)["rank_status"], "unproved")

    def test_decode_failure_still_runs_lean_failure_classification(self):
        with tempfile.TemporaryDirectory() as directory:
            source = pathlib.Path(directory) / "invalid.nlisp"
            source.write_text("(")
            result = self.run_bridge(source)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertEqual(data["c_status"], "failed")
        self.assertEqual(data["lean_status"], "failed")
        self.assertEqual(data["classification"], "both-failed")


if __name__ == "__main__":
    unittest.main()
