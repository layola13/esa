"""Exercise the real census CLI with independent, tiny fixture processes."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CHECKER = Path(__file__).resolve().parents[1] / "g54-census-check.py"
# BEAM fixture uses its own table; native side uses a separate table below.
STUB = r"""
import os
from pathlib import Path
import signal
import sys
import time

tool = Path(sys.argv[0]).stem
args = sys.argv[1:]
if tool == "erlc":
    sys.exit(2 if Path(args[-1]).stem == "q_erlc_failure" else 0)
if tool == "erl":
    name = args[args.index("-s") + 1]
    values = {"q_tail": b'x' * 300 + b'A', "q_delimiter": b'A|B\n',
              "q_binary": b'\x00\xff', "q_ok": b'\x00\xfd\n'}
    if name in ("q_oracle_failed", "q_both_nonzero", "q_both_diverge"):
        sys.exit(1)
    sys.stdout.buffer.write(values.get(name, b"same\n"))
    sys.exit(0)
if tool == "esa":
    Path(args[-1]).write_text(Path(args[0]).stem)
    sys.exit(0)
if tool == "sla":
    Path(args[-1]).write_text(Path(args[1]).read_text())
    sys.exit(0)
if tool == "sa":
    name = Path(args[1]).read_text()
    if name == "q_no_target":
        sys.exit(0)
    path = Path(args[-1])
    native = {
        "q_tail": b'x' * 300 + b'B', "q_delimiter": b'A\nB\n',
        "q_binary": b'\x00\xfe', "q_ok": b'\x00\xfd\n',
        "q_target_failed": b'', "q_oracle_failed": b'', "q_both_nonzero": b'',
        "q_both_diverge": b'',
    }
    def make_body():
        if name == "q_signal":
            return "import os,signal; os.kill(os.getpid(),signal.SIGTERM)"
        if name == "q_timeout":
            return "import time; time.sleep(20)"
        rc = {"q_target_failed": 2, "q_both_nonzero": 1, "q_both_diverge": 9}.get(name, 0)
        return (f"import sys\nsys.stdout.buffer.write({native.get(name, b'same'+bytes([10]))!r})\n"
                + ("sys.stderr.write('different notice')\n" if name == "q_stderr" else "")
                + f"sys.exit({rc})\n")
    path.write_text("#!" + sys.executable + "\n" + make_body())
    path.chmod(0o755)
"""


class CensusGate(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.work = Path(temporary.name)
        self.corpus = self.work / "corpus"
        self.corpus.mkdir()
        self.out = self.work / "out"
        self.logs = self.out / "records.jsonl"
        for tool in ("erlc", "erl", "esa", "sla", "sa"):
            path = self.work / tool
            path.write_text(f"#!{sys.executable}\n" + STUB)
            path.chmod(0o755)

    def corpus_with(self, *names):
        for name in names:
            (self.corpus / f"{name}.esa").write_text(f"-module({name}).\n")

    def command(self, action, *args):
        cli = [sys.executable, str(CHECKER), action,
               "--corpus", str(self.corpus), "--out", str(self.out),
               "--label", "G54-fixture-tag", *map(str, args)]
        if action == "run":
            cli += ["--timeout", "2"]
            for tool in ("erlc", "erl", "esa", "sa"):
                cli += [f"--{tool}", str(self.work / tool)]
        return subprocess.run(cli, capture_output=True, text=True, timeout=40)

    def test_positive_is_byte_exact_and_replayable(self):
        self.corpus_with("q_ok")
        result = self.command("run", "--sla-bin", self.work / "sla", "--expected-count", 1)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("match=1", result.stdout)
        case = self.out / "cases" / "q_ok"
        raw = b"\x00\xfd\n"
        self.assertEqual((case / "beam.stdout").read_bytes(), raw)
        self.assertEqual((case / "exe.stdout").read_bytes(), raw)
        self.assertEqual(self.command("check").returncode, 0)
        self.assertNotEqual(self.command("run").returncode, 0)  # never reuse stale artifacts

    def test_tail_and_delimiter_collisions_and_stderr_are_different(self):
        self.corpus_with("q_tail", "q_delimiter", "q_binary", "q_stderr")
        result = self.command("run")
        self.assertEqual(result.returncode, 1, result.stderr)
        for name in ("q_tail", "q_delimiter", "q_binary", "q_stderr"):
            self.assertIn(f"G54-fixture-tag FAIL {name} output_mismatch", result.stdout)
        self.assertIn("unexpected=4", result.stdout)

    def test_exit_states_do_not_collapse_to_popular_rc_or_name(self):
        self.corpus_with("q_oracle_failed", "q_target_failed", "q_both_diverge",
                         "q_both_nonzero", "q_signal", "q_timeout", "q_no_target",
                         "q_erlc_failure")
        result = self.command("run")
        self.assertEqual(result.returncode, 1, result.stderr)
        expected = {"q_oracle_failed": "candidate_accepts_failure",
                    "q_target_failed": "candidate_runtime_failure",
                    "q_both_diverge": "both_fail_divergent",
                    "q_both_nonzero": "both_fail_unverified",
                    "q_signal": "exe_signal", "q_timeout": "exe_timeout",
                    "q_no_target": "exe_launch_error",
                    "q_erlc_failure": "beam_compile_failed"}
        for name, kind in expected.items():
            self.assertIn(f"FAIL {name} {kind}", result.stdout)

    def test_legacy_allowance_is_exact_and_not_a_match(self):
        self.corpus_with("q_oracle_failed", "q_both_diverge")
        known = self.work / "known.txt"
        known.write_text("q_oracle_failed candidate_accepts_failure 1 0 feature debt\n"
                         "q_both_diverge both_fail_divergent 1 8 fixture debt\n")
        result = self.command("run", "--known", known)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("KNOWN q_oracle_failed candidate_accepts_failure", result.stdout)
        self.assertIn("FAIL q_both_diverge both_fail_divergent", result.stdout)
        self.assertNotIn("match=", result.stdout)
        known.write_text(known.read_text().replace("1 8", "1 9"))
        self.assertEqual(self.command("check", "--known", known).returncode, 0)
        self.assertNotEqual(self.command("check").returncode, 0)

    def test_missing_duplicate_corrupt_and_unknown_records_fail(self):
        self.corpus_with("q_ok", "q_second")
        self.assertEqual(self.command("run").returncode, 0)
        original = self.logs.read_text()
        first, second = original.splitlines()
        for data in (first + "\n", original + first + "\n", first + "\n{",
                     first + "\n" + second.replace("q_second", "q_unknown") + "\n"):
            with self.subTest(rows=data[:25]):
                self.logs.write_text(data)
                self.assertEqual(self.command("check").returncode, 2)
        self.logs.write_text(original)
        self.assertEqual(self.command("check", "--expected-count", 3).returncode, 2)
        (self.corpus / "q_ok.esa").write_text("modified")
        self.assertEqual(self.command("check").returncode, 2)

    def test_missing_phase_or_damaged_bytes_cannot_report_green(self):
        self.corpus_with("q_ok")
        self.assertEqual(self.command("run").returncode, 0)
        original = self.logs.read_text()
        record = json.loads(original)
        del record["stages"]["beam"]
        self.logs.write_text(json.dumps(record) + "\n")
        result = self.command("check")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("beam_missing", result.stdout)
        self.logs.write_text(original)
        case = self.out / "cases" / "q_ok"
        for name in ("beam.stdout", "exe.stdout"):
            (case / name).write_bytes(b"truncated")
        result = self.command("check")
        self.assertEqual(result.returncode, 2)
        self.assertIn("missing or altered raw", result.stderr)
        (case / "beam.stdout").unlink()
        self.assertNotEqual(self.command("check").returncode, 0)


if __name__ == "__main__":
    unittest.main()
