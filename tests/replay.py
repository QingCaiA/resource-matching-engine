"""Replay the held-out panel. Expected answers stay in the parent process."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import platform
from pathlib import Path
import subprocess
import sys

TEST = Path(__file__).resolve().parent
ROOT = TEST.parent


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def validate():
    manifest = ROOT / "ENGINE.sha256"
    frozen = json.loads((ROOT / "freeze.json").read_bytes())
    if sha(manifest) != frozen["engine_manifest_sha256"]:
        raise RuntimeError("engine manifest mismatch")
    entries = manifest.read_text(encoding="utf-8").splitlines()
    if len(entries) != frozen["files"]:
        raise RuntimeError("file count mismatch")
    for line in entries:
        value, name = line.split("  ", 1)
        if sha(ROOT / name) != value:
            raise RuntimeError(f"engine file changed: {name}")
    lock = json.loads((TEST / "panel-lock.json").read_bytes())
    for name, value in lock["files"].items():
        if sha(TEST / name) != value:
            raise RuntimeError(f"panel file changed: {name}")
    return frozen["engine_manifest_sha256"]


def invoke(action, payload):
    p = subprocess.run(
        [sys.executable, "-I", "-B", "-X", "utf8", str(TEST / "run_case.py"), action],
        input=json.dumps(payload, allow_nan=False), capture_output=True, encoding="utf-8",
        cwd=ROOT, timeout=30, check=True)
    return json.loads(p.stdout)


def test(case):
    result = {"id": case["id"], "expected": case["expected"], "pass": False}
    step = "solve"
    try:
        reply = invoke(step, {"instance": case["input"]})
        result.update(status=reply["status"], component=reply["metrics"].get("component"))
        if reply["status"] not in ("optimal", "infeasible"):
            return result
        step = "verify"
        check = invoke(step, {"instance": case["input"], "reply": reply})
        result.update(actual=check["result"], verified=check["verified"])
        result["pass"] = (check["verified"] is True and check["result"] == case["expected"]
                          and check["status"] == ("optimal" if case["expected"] is not None else "infeasible"))
    except subprocess.TimeoutExpired:
        result.update(status="timeout", stage=step)
    except (subprocess.CalledProcessError, ValueError, KeyError, TypeError) as exc:
        result.update(status="error", stage=step, error=type(exc).__name__)
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--output", type=Path, help="Create a new JSON report without replacing existing results")
    opt = ap.parse_args()
    if opt.output and opt.output.exists():
        raise FileExistsError(opt.output)
    utc = lambda: datetime.now(timezone.utc).isoformat()
    report = {"engine": validate(), "lock": sha(TEST / "panel-lock.json"), "started_utc": utc(),
              "python": platform.python_version(), "system": platform.system(), "results": []}
    for name in ("alpha", "beta"):
        cases = json.loads((TEST / name / "cases.json").read_bytes())
        for case in cases:
            item = test(case)
            item["panel"] = name
            report["results"].append(item)
    validate()
    items = report["results"]
    report.update(finished_utc=utc(), total=len(items), passed=sum(r["pass"] for r in items),
                  counts=dict(Counter(r["status"] for r in items)))
    if opt.output:
        with opt.output.open("x", encoding="utf-8", newline="\n") as f:
            json.dump(report, f, ensure_ascii=False, indent=2)
            f.write("\n")
    print(json.dumps({k: v for k, v in report.items() if k != "results"}, indent=2))
    for item in items:
        if not item["pass"]:
            print(item)
    if not items or report["passed"] != len(items):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
