"""Regenerate the frozen panels in temporary directories, outside the solver."""
from pathlib import Path
import sys
import subprocess
import tempfile
import json
import hashlib
import shutil

HERE = Path(__file__).resolve().parent


def main():
    lock = json.loads((HERE / "panel-lock.json").read_bytes())
    with tempfile.TemporaryDirectory() as temp:
        for panel in ["alpha", "beta", "gamma"]:
            if panel == "gamma":
                lock = json.loads((HERE / "matrix-lock.json").read_bytes())
            path = Path(temp) / panel
            path.mkdir()
            generator = path / "generate.py"
            shutil.copyfile(HERE / panel / "generate.py", generator)
            subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(generator)],
                           cwd=path, check=True)
            for f in [generator, path / "cases.json"]:
                if hashlib.sha256(f.read_bytes()).hexdigest() != lock["files"][panel + "/" + f.name]:
                    raise SystemExit("Panel mismatch: " + panel + "/" + f.name)
            print(panel, "matches the locked SHA-256 hashes")


if __name__ == "__main__":
    main()
