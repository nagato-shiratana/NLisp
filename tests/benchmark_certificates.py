#!/usr/bin/env python3
"""Regression tests for certificate benchmark metrics."""

import pathlib
import csv
import hashlib
import os
import sys
import subprocess
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import benchmark_certificates
from tools import verify_lean


class BenchmarkCertificateMetrics(unittest.TestCase):
    def test_file_sha256(self):
        with tempfile.TemporaryDirectory() as directory:
            path = pathlib.Path(directory) / "input.nlisp"
            path.write_bytes(b"(define x 1)\n")
            self.assertEqual(
                benchmark_certificates.file_sha256(path),
                hashlib.sha256(b"(define x 1)\n").hexdigest())

    def test_shared_rule_footprint_metrics(self):
        proof = (
            "-- shared-dag-entry-count: 1\n"
            "-- shared-dag-model-bits: 43\n"
            "-- shared-rule-dependency-count: 1\n"
            "theorem certificate_rule_footprint_fresh_checked :=\n"
            "  checkSharedDAGWithExtractedRuleFootprintFresh rules certificate\n"
        )
        document = {
            "format": "nlisp-scoped-expansion-v2",
            "source_ast": [],
            "normalized_ast": [],
            "declarations": [],
            "macro_trace": [],
        }
        bundle = verify_lean.pack_bundle(
            b"source", document, [], proof, "core", {}, "shared-dag-v1")
        with tempfile.TemporaryDirectory() as directory:
            path = pathlib.Path(directory) / "certificate.lean"
            path.write_text(bundle, encoding="utf-8")
            metrics = benchmark_certificates.certificate_metrics(path)

        self.assertEqual(metrics["shared_rule_dependency_count"], 1)
        self.assertEqual(metrics["shared_rule_dependency_source_bits"], 0)
        self.assertEqual(metrics["shared_dag_model_bits"], 43)
        self.assertEqual(metrics["checker_steps"], 1)

    def test_shared_dag_structural_bit_model_matches_lean_regression(self):
        entries = [
            {"tag": "refl", "tree": [{"atom": "λ", "origin": None,
                                           "token_identity": 7}]},
            {"tag": "macroStep", "origin": 2, "fuel": 4, "fresh": 0,
             "final": 1, "rule": [{"atom": "m", "origin": 0,
                                      "token_identity": 3}],
             "input": [{"atom": "λ", "origin": None, "token_identity": 7}],
             "output": [{"atom": "z", "origin": 1, "token_identity": 10}]},
            {"tag": "congList", "pre": [[{"atom": "λ", "origin": None,
                                             "token_identity": 7}]],
             "suffix": [], "child": 1},
            {"tag": "trans", "first": 1, "second": 2},
        ]
        measured = verify_lean.shared_dag_model_bits(entries)
        self.assertEqual(measured, 198)

    def test_tree_checker_steps_count_certificate_nodes(self):
        proof = (
            "def certificateNode0 : Certificate := .refl (.atom atom)\n"
            "def certificateNode1 : Certificate := .trans certificateNode0 certificateNode0\n"
        )
        document = {
            "format": "nlisp-scoped-expansion-v2",
            "source_ast": [],
            "normalized_ast": [],
            "declarations": [],
            "macro_trace": [],
        }
        bundle = verify_lean.pack_bundle(b"source", document, [], proof, "core", {})
        with tempfile.TemporaryDirectory() as directory:
            path = pathlib.Path(directory) / "certificate.lean"
            path.write_text(bundle, encoding="utf-8")
            metrics = benchmark_certificates.certificate_metrics(path)

        self.assertEqual(metrics["tree_certificate_nodes"], 2)
        self.assertEqual(metrics["checker_steps"], 2)

    def test_partial_results_preserve_success_and_resource_failure(self):
        rows = [
            {"mode": "certificate_generation", "status": "ok", "exit_code": 0,
             "seconds": "12.5", "peak_rss_bytes_sampled": 1000, "error": ""},
            {"mode": "independent_verification", "status": "failed", "exit_code": 137,
             "seconds": "20.0", "peak_rss_bytes_sampled": 2000,
             "error": "Lean process terminated abnormally (status 137)"},
        ]
        with tempfile.TemporaryDirectory() as directory:
            result = benchmark_certificates.write_results(pathlib.Path(directory), rows)
            with result.open(encoding="utf-8", newline="") as stream:
                recorded = list(csv.DictReader(stream))

        self.assertEqual([row["status"] for row in recorded], ["ok", "failed"])
        self.assertEqual(recorded[1]["exit_code"], "137")
        self.assertEqual(recorded[1]["seconds"], "20.0")

    def test_checkpoint_replaces_csv_with_all_completed_rows(self):
        with tempfile.TemporaryDirectory() as directory:
            output_dir = pathlib.Path(directory)
            first = {"mode": "certificate_generation", "status": "ok",
                     "exit_code": 0, "seconds": "12.5"}
            second = {"mode": "independent_verification", "status": "ok",
                      "exit_code": 0, "seconds": "8.0"}
            result = benchmark_certificates.write_results(output_dir, [first])
            self.assertEqual(result.read_text(encoding="utf-8").count("\n"), 2)

            result = benchmark_certificates.write_results(output_dir, [first, second])
            with result.open(encoding="utf-8", newline="") as stream:
                recorded = list(csv.DictReader(stream))

            self.assertEqual([row["mode"] for row in recorded],
                             ["certificate_generation", "independent_verification"])
            self.assertEqual(list(output_dir.glob(".benchmark-results-*.tmp")), [])

    def test_failed_atomic_replace_keeps_previous_checkpoint(self):
        with tempfile.TemporaryDirectory() as directory:
            output_dir = pathlib.Path(directory)
            result = benchmark_certificates.write_results(
                output_dir, [{"mode": "first", "status": "ok"}])
            previous = result.read_bytes()
            with mock.patch.object(os, "replace", side_effect=OSError("simulated")):
                with self.assertRaises(OSError):
                    benchmark_certificates.write_results(
                        output_dir, [{"mode": "second", "status": "ok"}])

            self.assertEqual(result.read_bytes(), previous)
            self.assertEqual(list(output_dir.glob(".benchmark-results-*.tmp")), [])

    def test_measure_stops_descendants_that_keep_pipes_open(self):
        child_code = "import time; time.sleep(30)"
        parent_code = (
            "import subprocess,sys; "
            f"subprocess.Popen([sys.executable, '-c', {child_code!r}])"
        )
        with self.assertRaises(benchmark_certificates.CommandFailure) as failure:
            benchmark_certificates.measure(
                [sys.executable, "-c", parent_code], os.environ.copy(),
                timeout_seconds=5, completion_grace_seconds=0.1)

        self.assertEqual(failure.exception.returncode, 124)
        self.assertIn("kept output pipes open", str(failure.exception))
        self.assertLess(failure.exception.seconds, 5)


if __name__ == "__main__":
    unittest.main()
