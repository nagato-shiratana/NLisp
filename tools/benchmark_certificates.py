"""Compare NLisp execution and certificate verification paths.

The harness records raw per-run timings and sampled peak resident memory.
It is an experiment, not a proof of an asymptotic complexity bound.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import pathlib
import platform
import re
import signal
import subprocess
import sys
import tempfile
import time

try:
    import psutil
except ImportError:  # Memory sampling is optional on machines without psutil.
    psutil = None


ROOT = pathlib.Path(__file__).resolve().parents[1]
BRIDGE = ROOT / "tools" / "verify_lean.py"
DEFAULT_EXAMPLES = ("factorial", "macros", "polymorphism")
CERTIFICATE_METRIC_FIELDS = (
    "certificate_bytes", "proof_bits", "proof_body_bits", "tree_certificate_nodes",
    "shared_dag_entries", "shared_syntax_tree_definitions", "shared_syntax_tree_bits",
    "shared_dag_payload_bits", "shared_dag_model_bits", "shared_rule_dependency_count",
    "shared_rule_dependency_source_bits",
    "macro_trace_steps",
    "conversion_events", "environment_sha256", "checker_steps",
)


class CommandFailure(RuntimeError):
    def __init__(self, command: list[str], returncode: int, stdout: bytes,
                 stderr: bytes, seconds: float, peak_rss: int | None,
                 reason: str | None = None):
        self.returncode = returncode
        self.seconds = seconds
        self.peak_rss = peak_rss
        details = (f"{reason + ': ' if reason else ''}command failed "
                   f"({returncode}) after {seconds:.3f}s: "
                   f"{' '.join(command)}\n"
                   f"{stdout.decode(errors='replace')}\n"
                   f"{stderr.decode(errors='replace')}")
        super().__init__(details[:12000])
sys.path.insert(0, str(ROOT))
from tools import verify_lean as bridge


def sampled_memory(process: subprocess.Popen[bytes]) -> int | None:
    if psutil is None:
        return None
    try:
        root = psutil.Process(process.pid)
        total = root.memory_info().rss
        for child in root.children(recursive=True):
            try:
                total += child.memory_info().rss
            except psutil.Error:
                pass
        return total
    except psutil.Error:
        return None


def stop_process_group(process: subprocess.Popen[bytes], grace_seconds: float = 2.0
                       ) -> tuple[bytes, bytes]:
    """Stop a benchmark command and descendants that inherited its pipes."""
    if os.name == "nt":
        try:
            subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                           check=False, timeout=grace_seconds)
        except (OSError, subprocess.TimeoutExpired):
            if process.poll() is None:
                process.terminate()
    else:
        try:
            os.killpg(process.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
    try:
        return process.communicate(timeout=grace_seconds)
    except subprocess.TimeoutExpired:
        if os.name == "nt":
            try:
                subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                               check=False, timeout=grace_seconds)
            except (OSError, subprocess.TimeoutExpired):
                if process.poll() is None:
                    process.kill()
        else:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        return process.communicate()


def measure(command: list[str], env: dict[str, str], timeout_seconds: float = 300.0,
            completion_grace_seconds: float = 2.0) -> tuple[float, int | None]:
    process = subprocess.Popen(command, cwd=ROOT, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               start_new_session=(os.name != "nt"))
    started = time.perf_counter()
    peak = sampled_memory(process)
    while process.poll() is None:
        elapsed = time.perf_counter() - started
        if elapsed >= timeout_seconds:
            stdout, stderr = stop_process_group(process, completion_grace_seconds)
            raise CommandFailure(command, 124, stdout, stderr,
                                 time.perf_counter() - started, peak,
                                 f"timed out after {timeout_seconds:.1f}s")
        current = sampled_memory(process)
        if current is not None:
            peak = current if peak is None else max(peak, current)
        time.sleep(0.01)
    try:
        stdout, stderr = process.communicate(timeout=completion_grace_seconds)
    except subprocess.TimeoutExpired:
        stdout, stderr = stop_process_group(process, completion_grace_seconds)
        raise CommandFailure(command, 124, stdout, stderr,
                             time.perf_counter() - started, peak,
                             "descendant processes kept output pipes open")
    elapsed = time.perf_counter() - started
    if process.returncode != 0:
        raise CommandFailure(command, process.returncode, stdout, stderr,
                             elapsed, peak)
    return elapsed, peak


def output(command: list[str], env: dict[str, str]) -> str:
    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True,
                            text=True, check=True)
    return result.stdout.strip()


def file_sha256(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def certificate_metrics(path: pathlib.Path) -> dict[str, object]:
    text = path.read_text(encoding="utf-8")
    manifest, proof = bridge.unpack_bundle(text)
    document = manifest["expansion"]["document"]
    dag_payload = re.search(
        r"^def certificate : SharedDAGCertificate := ⟨(.*?)\n(?:theorem|def) ",
        proof, re.MULTILINE | re.DOTALL)
    shared_tree_definitions = re.findall(
        r"^def sharedTree[0-9]+ : Tree := (.*)$", proof, re.MULTILINE)
    rule_footprint = re.search(
        r"^def ruleFootprint : List RuleDependency := (.*)$", proof, re.MULTILINE)
    tree_certificate_nodes = len(re.findall(
        r"^def certificateNode[0-9]+ : Certificate :=", proof, re.MULTILINE))
    shared_dag_entries = (int(re.search(
        r"^-- shared-dag-entry-count: ([0-9]+)$", proof, re.MULTILINE).group(1))
        if "shared-dag-entry-count:" in proof else None)
    certificate_format = manifest["conversion"].get("expansion_format", "tree-v1")
    if certificate_format == "shared-dag-v1":
        if shared_dag_entries is None:
            raise ValueError("shared-DAG certificate lacks its entry count")
        checker_steps = shared_dag_entries
    elif certificate_format == "tree-v1":
        checker_steps = tree_certificate_nodes
    else:
        raise ValueError(f"unsupported expansion certificate format: {certificate_format}")
    return {
        "certificate_bytes": path.stat().st_size,
        "proof_bits": path.stat().st_size * 8,
        "proof_body_bits": len(proof.encode("utf-8")) * 8,
        "tree_certificate_nodes": tree_certificate_nodes,
        "shared_dag_entries": shared_dag_entries if shared_dag_entries is not None else "",
        # Exact count of records traversed for an accepted proof. Per-record
        # work is excluded and bounded separately in the Lean cost model.
        "checker_steps": checker_steps,
        "shared_syntax_tree_definitions": int(re.search(
            r"^-- shared-syntax-tree-count: ([0-9]+)$", proof, re.MULTILINE).group(1))
            if "shared-syntax-tree-count:" in proof else "",
        "shared_syntax_tree_bits": sum(
            len(definition.encode("utf-8")) * 8 for definition in shared_tree_definitions),
        "shared_dag_payload_bits": len(dag_payload.group(1).encode("utf-8")) * 8
            if dag_payload else "",
        "shared_dag_model_bits": int(re.search(
            r"^-- shared-dag-model-bits: ([0-9]+)$", proof, re.MULTILINE).group(1))
            if "shared-dag-model-bits:" in proof else "",
        "shared_rule_dependency_count": int(re.search(
            r"^-- shared-rule-dependency-count: ([0-9]+)$", proof, re.MULTILINE).group(1))
            if "shared-rule-dependency-count:" in proof else "",
        "shared_rule_dependency_source_bits":
            len(rule_footprint.group(1).encode("utf-8")) * 8 if rule_footprint else
            (0 if "checkSharedDAGWithExtractedRuleFootprintFresh" in proof else ""),
        "source_ast_nodes": bridge.syntax_nodes(document["source_ast"]),
        "normalized_ast_nodes": bridge.syntax_nodes(document["normalized_ast"]),
        "macro_trace_steps": len(document["macro_trace"]),
        "conversion_events": len(manifest["conversion"]["events"]),
        "environment_sha256": hashlib.sha256(
            bridge.canonical_json(manifest["environment"]).encode("utf-8")).hexdigest(),
    }


def write_results(output_dir: pathlib.Path, rows: list[dict[str, object]]) -> pathlib.Path:
    result = output_dir / "benchmark-results.csv"
    if not rows:
        return result
    fieldnames = list(rows[0])
    for field in ("status", "exit_code", "error"):
        if field not in fieldnames:
            fieldnames.append(field)
    temporary_path: pathlib.Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
                "w", newline="", encoding="utf-8", dir=output_dir,
                prefix=".benchmark-results-", suffix=".tmp", delete=False) as stream:
            temporary_path = pathlib.Path(stream.name)
            writer = csv.DictWriter(stream, fieldnames=fieldnames)
            writer.writeheader()
            writer.writerows(rows)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary_path, result)
    finally:
        if temporary_path is not None and temporary_path.exists():
            temporary_path.unlink()
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nlisp", required=True, help="path to the NLisp executable")
    parser.add_argument("--lake", required=True, help="path to the elan lake launcher")
    parser.add_argument("--output-dir", required=True, help="directory for certificates and CSV")
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--command-timeout", type=float, default=300.0,
                        help="maximum seconds for each measured command")
    parser.add_argument("--formats", action="append",
                        choices=("tree-v1", "shared-dag-v1"),
                        help="certificate encoding to measure; repeat for multiple (default: both)")
    parser.add_argument("examples", nargs="*", default=list(DEFAULT_EXAMPLES))
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be at least 1")
    if args.command_timeout <= 0:
        parser.error("--command-timeout must be positive")
    formats = args.formats or ("tree-v1", "shared-dag-v1")

    nlisp = pathlib.Path(args.nlisp).resolve()
    lake = pathlib.Path(args.lake).resolve()
    output_dir = pathlib.Path(args.output_dir).resolve()
    output_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["PATH"] = str(lake.parent) + os.pathsep + env.get("PATH", "")
    lean_version = output([str(lake), "env", "lean", "--version"], env)
    lake_version = output([str(lake), "--version"], env)
    nlisp_digest = file_sha256(nlisp)
    verifier_digest = file_sha256(BRIDGE)
    benchmark_digest = file_sha256(pathlib.Path(__file__).resolve())

    rows: list[dict[str, object]] = []

    def record(row: dict[str, object]) -> None:
        rows.append(row)
        # Checkpoint every completed measurement so external termination does
        # not discard earlier benchmark results.
        write_results(output_dir, rows)

    for example in args.examples:
        source = ROOT / "examples" / f"{example}.nlisp"
        if not source.is_file():
            raise FileNotFoundError(source)
        source_digest = file_sha256(source)
        expansion = subprocess.run([str(nlisp), "expand", str(source)], cwd=ROOT,
                                   env=env, capture_output=True, check=True)
        source_document = json.loads(subprocess.check_output(
            [str(nlisp), "export-core", str(source)], cwd=ROOT, env=env, text=True))
        source_ast_nodes = bridge.syntax_nodes(source_document["source_ast"])
        normalized_ast_nodes = bridge.syntax_nodes(source_document["normalized_ast"])
        common = [sys.executable, str(BRIDGE), "--nlisp", str(nlisp), "--lake", str(lake)]
        for cert_format in formats:
            certificate = output_dir / f"{example}-{cert_format}.lean"
            for repetition in range(1, args.repeats + 1):
                certificate_data: dict[str, object] = {}
                generation = common + [str(source), "--output", str(certificate)]
                if cert_format == "shared-dag-v1":
                    generation.append("--shared-expansion-certificate")
                for mode, command in (
                    ("no_certificate_run", [str(nlisp), "run", str(source)]),
                    ("certificate_generation", generation),
                ):
                    try:
                        seconds, peak = measure(command, env, args.command_timeout)
                    except CommandFailure as failure:
                        record({
                            "example": example,
                            "certificate_format": cert_format,
                            "repetition": repetition,
                            "repeat_count": args.repeats,
                            "mode": mode,
                            "seconds": f"{failure.seconds:.6f}",
                            "peak_rss_bytes_sampled": "" if failure.peak_rss is None
                                else failure.peak_rss,
                            "status": "failed",
                            "exit_code": failure.returncode,
                            "error": str(failure),
                            "nlisp_sha256": nlisp_digest,
                            "verifier_sha256": verifier_digest,
                            "benchmark_harness_sha256": benchmark_digest,
                            "example_source_sha256": source_digest,
                        })
                        result = output_dir / "benchmark-results.csv"
                        print(result)
                        print(str(failure), file=sys.stderr)
                        return 1
                    if mode == "certificate_generation":
                        certificate_data = certificate_metrics(certificate)
                    record({
                        "example": example,
                        "certificate_format": cert_format,
                        "repetition": repetition,
                        "repeat_count": args.repeats,
                        "mode": mode,
                        "seconds": f"{seconds:.6f}",
                        "peak_rss_bytes_sampled": "" if peak is None else peak,
                        "status": "ok",
                        "exit_code": 0,
                        "error": "",
                        "source_bytes": source.stat().st_size,
                        "expanded_bytes": len(expansion.stdout),
                        "source_ast_nodes": source_ast_nodes,
                        "normalized_ast_nodes": normalized_ast_nodes,
                        **{field: "" for field in CERTIFICATE_METRIC_FIELDS},
                        **(certificate_data if mode == "certificate_generation" else {}),
                        "lean_version": lean_version,
                        "lake_version": lake_version,
                        "python_version": platform.python_version(),
                        "platform": platform.platform(),
                        "logical_cpu_count": os.cpu_count() or "unknown",
                        "rss_sampling_interval_ms": 10 if psutil is not None else "unavailable",
                        "nlisp_sha256": nlisp_digest,
                        "verifier_sha256": verifier_digest,
                        "benchmark_harness_sha256": benchmark_digest,
                        "example_source_sha256": source_digest,
                        "interface_bits": "not_measured",
                        "checker_steps": certificate_data.get(
                            "checker_steps", "not_applicable"),
                    })
                for mode, extra in (
                    ("verification_with_reexecution", ["--verify-certificate", str(certificate)]),
                    ("independent_verification", ["--verify-certificate", str(certificate), "--independent"]),
                ):
                    try:
                        seconds, peak = measure(common + extra, env, args.command_timeout)
                    except CommandFailure as failure:
                        record({
                            "example": example,
                            "certificate_format": cert_format,
                            "repetition": repetition,
                            "repeat_count": args.repeats,
                            "mode": mode,
                            "seconds": f"{failure.seconds:.6f}",
                            "peak_rss_bytes_sampled": "" if failure.peak_rss is None
                                else failure.peak_rss,
                            **certificate_data,
                            "status": "failed",
                            "exit_code": failure.returncode,
                            "error": str(failure),
                            "nlisp_sha256": nlisp_digest,
                            "verifier_sha256": verifier_digest,
                            "benchmark_harness_sha256": benchmark_digest,
                            "example_source_sha256": source_digest,
                        })
                        result = output_dir / "benchmark-results.csv"
                        print(result)
                        print(str(failure), file=sys.stderr)
                        return 1
                    record({
                        "example": example,
                        "certificate_format": cert_format,
                        "repetition": repetition,
                        "repeat_count": args.repeats,
                        "mode": mode,
                        "seconds": f"{seconds:.6f}",
                        "peak_rss_bytes_sampled": "" if peak is None else peak,
                        "status": "ok",
                        "exit_code": 0,
                        "error": "",
                        "source_bytes": source.stat().st_size,
                        "expanded_bytes": len(expansion.stdout),
                        "source_ast_nodes": source_ast_nodes,
                        "normalized_ast_nodes": normalized_ast_nodes,
                        **{field: "" for field in CERTIFICATE_METRIC_FIELDS},
                        **certificate_data,
                        "lean_version": lean_version,
                        "lake_version": lake_version,
                        "python_version": platform.python_version(),
                        "platform": platform.platform(),
                        "logical_cpu_count": os.cpu_count() or "unknown",
                        "rss_sampling_interval_ms": 10 if psutil is not None else "unavailable",
                        "nlisp_sha256": nlisp_digest,
                        "verifier_sha256": verifier_digest,
                        "benchmark_harness_sha256": benchmark_digest,
                        "example_source_sha256": source_digest,
                        "interface_bits": "not_measured",
                        "checker_steps": certificate_data["checker_steps"],
                    })

    result = write_results(output_dir, rows)
    print(result)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
