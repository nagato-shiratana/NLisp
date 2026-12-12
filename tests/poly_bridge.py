"""Integration checks for shared generic bodies and certificate-only replay."""
import importlib.util
import json
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
NLISP = str(pathlib.Path(sys.argv.pop(1)).resolve())
LAKE = str(pathlib.Path(sys.argv.pop(1)).resolve())
POLY_VERIFY_TIMEOUT_SECONDS = 600
spec = importlib.util.spec_from_file_location('bridge', ROOT / 'tools/verify_lean.py')
bridge = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bridge)


def run_process_group(command, *, cwd, timeout):
    """Capture a command and reap its complete process tree on timeout.

    The verifier starts Lean through `lake`; killing only Python leaves those
    descendants holding the captured output pipes open and consuming memory.
    """
    process = subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, encoding='utf-8',
                               start_new_session=True)
    try:
        stdout, stderr = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        stdout, stderr = process.communicate()
        raise subprocess.TimeoutExpired(command, timeout, output=stdout, stderr=stderr)
    return subprocess.CompletedProcess(command, process.returncode, stdout, stderr)


class PolymorphicBridge(unittest.TestCase):
    def test_generated_axiom_audit_rejects_sorry_axiom(self):
        with self.assertRaisesRegex(ValueError, 'unsupported axioms'):
            bridge.check_generated_axioms(
                "'Generated.bad' depends on axioms: [sorryAx]", ['Generated.bad'])

    def test_timeout_kills_verifier_descendants(self):
        with tempfile.TemporaryDirectory() as directory:
            marker = pathlib.Path(directory) / 'survived'
            child = ('import pathlib,time; time.sleep(0.5); pathlib.Path('
                     + repr(str(marker)) + ').touch()')
            parent = ('import subprocess,sys,time; '
                      'subprocess.Popen([sys.executable,"-c",sys.argv[1]]); '
                      'time.sleep(60)')
            with self.assertRaises(subprocess.TimeoutExpired):
                run_process_group([sys.executable, '-c', parent, child],
                                  cwd=ROOT, timeout=0.2)
            # Give an uncaught grandchild enough time to create its marker.
            time.sleep(0.7)
            self.assertFalse(marker.exists())

    def test_generic_program_and_independent_recheck(self):
        with tempfile.TemporaryDirectory() as directory:
            for example, expected_bodies in [('polymorphism', 4), ('polymorphic_recursion', 2),
                                              ('math_macros', 2)]:
                with self.subTest(example=example):
                    certificate = pathlib.Path(directory) / (example + '.lean')
                    command = [sys.executable, str(ROOT / 'tools/verify_lean.py'),
                               str(ROOT / 'examples' / (example + '.nlisp')), '--mode', 'poly',
                               '--nlisp', NLISP, '--lake', LAKE, '--output', str(certificate)]
                    result = run_process_group(command, cwd=ROOT,
                                               timeout=POLY_VERIFY_TIMEOUT_SECONDS)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    manifest, proof = bridge.unpack_bundle(certificate.read_text(encoding='utf-8'))
                    programs = [event for event in manifest['conversion']['events']
                                if event['stage'] == 'generic_program']
                    self.assertEqual(len(programs), 1)
                    self.assertEqual(len(programs[0]['bodies']), expected_bodies)
                    self.assertIn('theorem program_erasure', proof)
                    # The generator emits this helper as a public theorem;
                    # namespace splitting may place it in its own module, but
                    # does not change its visibility.
                    self.assertIn('theorem program_body_at', proof)
                    self.assertIn('NLisp.PolyIR.Program.erase_eq_eraseDefinitions_of_body_at',
                                  proof)
                    self.assertIn('execution_erases', proof)
                    self.assertIn('source_lowering_checked', proof)
                    self.assertIn('sourceAllBodiesChecked', proof)
                    self.assertEqual(proof.count('theorem sourceBodyCheckerAccepted'),
                                     expected_bodies)
                    self.assertIn('lowered_source_matches', proof)
                    self.assertIn('source_evaluation_preserved', proof)
                    self.assertIn('entry_has_no_type_error', proof)
                    self.assertNotIn('Expr.fix', proof)
                    # The certificate checker must not start any C executable.
                    result = run_process_group(
                        [sys.executable, str(ROOT / 'tools/verify_lean.py'), '--verify-certificate',
                         str(certificate), '--independent', '--nlisp', 'NO_SUCH_EXECUTABLE', '--lake', LAKE],
                        cwd=ROOT, timeout=POLY_VERIFY_TIMEOUT_SECONDS)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_top_level_captures_are_not_silently_reinterpreted(self):
        result = subprocess.run([NLISP, 'export-core', str(ROOT / 'examples/closure.nlisp')],
                                cwd=ROOT, capture_output=True, encoding='utf-8', check=True)
        document = json.loads(result.stdout)
        # Test a real declaration if present; insert a top-level value otherwise.
        if not any(bridge.atom(d[0]) == 'define' for d in document['declarations']):
            atom = lambda name: {'atom': name, 'origin': None}
            document['declarations'].insert(0, [atom('define'), [atom('x'), atom('Integer')], atom('1')])
        with self.assertRaisesRegex(ValueError, 'top-level captures'):
            bridge.PolyExporter(document)

    def test_kernel_rejects_type_correct_operation_change(self):
        with tempfile.TemporaryDirectory() as directory:
            source = pathlib.Path(directory) / 'input.nlisp'
            source.write_text('(defun main () Integer (+ 40 2))', encoding='utf-8')
            result = subprocess.run([NLISP, 'export-core', str(source)],
                                    capture_output=True, encoding='utf-8', check=True)
            document = json.loads(result.stdout)
            proof, _ = bridge.render_proof(document, 'poly',
                {'max_certificate_bytes': 4194304, 'max_conversion_steps': 100000})
            altered = proof.replace('(Expr.add ', '(Expr.sub ', 1)
            self.assertNotEqual(proof, altered)
            output = pathlib.Path(directory) / 'Unrelated.lean'
            with self.assertRaises((ValueError, subprocess.CalledProcessError)):
                bridge.verify_certificate(altered, output, LAKE)
            self.assertFalse(output.exists())


if __name__ == '__main__':
    unittest.main()
