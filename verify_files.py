"""Verify every byte listed in the public release manifest."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
seen = set()
for line in (root / "SHA256SUMS").read_text("utf8").splitlines():
    digest, name = line.split("  ", 1)
    path = (root / name).resolve()
    if not path.is_relative_to(root) or path in seen:
        raise SystemExit("Invalid entry " + name)
    seen.add(path)
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit("Checksum mismatch " + name)
print("Verified", len(seen), "release files")
