"""Isolated worker. Reads an instance on stdin, never the expected answer."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "engine"))
import engine_adapter as engine


def main():
    action = sys.argv[1]
    payload = json.load(sys.stdin)
    instance = payload["instance"]
    if action == "solve":
        # The first request of an entirely new session has no base certificate.
        reply = engine.Session().run(instance)
        reply.pop("certificate", None)
        print(json.dumps(reply, ensure_ascii=True, allow_nan=False))
        return
    if action != "verify":
        raise ValueError("expected solve or verify")
    r = payload["reply"]
    answer, attachments = r["answer"], r["attachments"]
    outcome = engine.result(answer)
    expected_status = "optimal" if outcome is not None else "infeasible"
    if r["status"] != expected_status:
        raise ValueError("inconsistent verdict")
    if not engine.verify_service(instance, answer, attachments, r["service"]):
        raise ValueError("service rejected")
    packet = r["packet"]
    if engine.reconstruct(packet, None) != attachments:
        raise ValueError("packet did not reproduce the original certificate")
    if not engine.receive(instance, answer, packet, None, service=r["service"]):
        raise ValueError("packet rejected")
    print(json.dumps({"status": expected_status, "result": outcome, "verified": True}))


if __name__ == "__main__":
    main()
