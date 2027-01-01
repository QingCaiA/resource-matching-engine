"""Small end-to-end tests and negative controls. No network or extra packages."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "engine" / "engine_adapter.py"


def call(*args, status=0):
    p = subprocess.run([sys.executable, "-B", "-X", "utf8", str(CLI), *args],
                       cwd=ROOT, text=True, capture_output=True, encoding="utf8", timeout=45)
    if p.returncode != status:
        raise RuntimeError(f"expected exit {status}, got {p.returncode}: {p.stderr[-200:]}")
    return json.loads(p.stdout)


def require(cond, message):
    if not cond:
        raise ValueError(message)


def main():
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "reply.json"
        for src, result in [("engine/tiny.json", [2, "3"]), ("engine/joint.json", [4, "6"]),
                            ("examples/one-slot.json", None)]:
            a = call(src, "--out", out)
            expect = "infeasible" if result is None else "optimal"
            require(a["status"] == expect and a["answer"] == result, (src, a))
            checked = call(src, "--verify", out)
            require(checked == {"answer": result, "status": "verified"}, checked)
            print(src, expect, result)
            r = json.loads(out.read_bytes())
            r["status"] = "infeasible" if result is not None else "optimal"
            out.write_text(json.dumps(r), encoding="utf-8")
            require(call(src, "--verify", out, status=2)["status"] == "rejected", "forged status")
            r["status"] = expect
            r["answer"]["n"] += 1
            out.write_text(json.dumps(r), encoding="utf-8")
            require(call(src, "--verify", out, status=2)["status"] == "rejected", "forged count")
        limited = call("engine/tiny.json", "--limits", "examples/zero-proof-budget.json", status=2)
        require(limited["status"] == "limit" and "answer" not in limited, "budget must not imply infeasibility")
    print("PASS: 3 verified answers, 6 rejected edits and a separate limit result.")


if __name__ == "__main__":
    main()
