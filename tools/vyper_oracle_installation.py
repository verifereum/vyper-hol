"""Receipt for Vyper installed by the patched bytecode oracle installer."""

import hashlib
import sys
from importlib.util import find_spec
from pathlib import Path

__all__ = ["require_patched_vyper"]

ROOT = Path(__file__).resolve().parent.parent
RECEIPT = "vyper-hol-oracle-receipt"


def _fingerprint() -> str:
    spec = find_spec("vyper")
    if spec is None or spec.origin is None:
        raise SystemExit("Vyper is missing from the oracle environment")
    package = Path(spec.origin).parent
    patches = ROOT / "bytecode" / "patches"
    digest = hashlib.sha256()
    for directory, files in (
        (ROOT, [ROOT / "VYPER_PIN"]),
        (patches, sorted(patches.glob("*.patch"))),
        (package, sorted(path for path in package.rglob("*")
                         if path.is_file() and "__pycache__" not in path.parts)),
    ):
        for path in files:
            digest.update(path.relative_to(directory).as_posix().encode() + b"\0")
            with path.open("rb") as data:
                digest.update(hashlib.file_digest(data, "sha256").digest())
    return digest.hexdigest() + "\n"


def require_patched_vyper() -> None:
    receipt = Path(sys.prefix) / RECEIPT
    if not receipt.is_file() or receipt.read_text() != _fingerprint():
        raise SystemExit("Patched Vyper installation does not match this checkout. "
                         "Run bytecode/python-o1-bytecode-fixtures --install.")


if __name__ == "__main__":
    (Path(sys.prefix) / RECEIPT).write_text(_fingerprint())
