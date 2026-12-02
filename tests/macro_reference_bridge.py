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

    def test_equal_with_unproved_trace_rank_is_still_successful_comparison(self):
        result = self.run_bridge(ROOT / "examples" / "math_macros.nlisp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertTrue(data["all_equal"])
        self.assertEqual(data["rank_status"], "unproved")

    def test_intentional_syntax_mismatch_is_detected(self):
        result = self.run_bridge(ROOT / "examples" / "recursive_expansion.nlisp", "--tamper-result")
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(json.loads(result.stdout)["all_equal"])

    def test_unknown_and_lean_fuel_are_reported_together(self):
        result = self.run_bridge(ROOT / "examples" / "recursive_expansion.nlisp",
                                 "--c-max-expansions", "0", "--fuel", "0")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = json.loads(result.stdout)
        self.assertEqual(data["c_status"], "fuel-exhausted")
        self.assertEqual(data["lean_status"], "fuel-exhausted")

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


if __name__ == "__main__":
    unittest.main()
