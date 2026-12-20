"""Receipt for Vyper installed by the patched bytecode oracle installer."""

import argparse
import hashlib
import sys
from dataclasses import dataclass
from glob import glob
from importlib.util import find_spec
from os import fsencode
from pathlib import Path

__all__ = ["CompilerPatch", "require_patched_vyper"]

ROOT = Path(__file__).resolve().parent.parent
RECEIPT = "vyper-hol-oracle-receipt-v2"


@dataclass(frozen=True)
class CompilerPatch:
    path: str
    sha256: str


@dataclass(frozen=True)
class _Fingerprint:
    stamp: str
    patches: tuple[CompilerPatch, ...]


def _fingerprint(inputs: Path) -> _Fingerprint:
    spec = find_spec("vyper")
    if spec is None or spec.origin is None:
        raise SystemExit("Vyper is missing from the oracle environment")
    package = Path(spec.origin).parent
    patch_dir = inputs / "bytecode" / "patches"
    patch_names = sorted(glob("*.patch", root_dir=patch_dir), key=fsencode)
    patches = []
    digest = hashlib.sha256()
    for directory, files in (
        (inputs, [inputs / "VYPER_PIN"]),
        (patch_dir, [patch_dir / name for name in patch_names]),
        (package, sorted(path for path in package.rglob("*")
                         if path.is_file() and "__pycache__" not in path.parts)),
    ):
        for path in files:
            digest.update(path.relative_to(directory).as_posix().encode() + b"\0")
            with path.open("rb") as data:
                file_digest = hashlib.file_digest(data, "sha256").digest()
            digest.update(file_digest)
            if directory == patch_dir:
                patches.append(CompilerPatch(path.relative_to(inputs).as_posix(), file_digest.hex()))
    return _Fingerprint(digest.hexdigest() + "\n", tuple(patches))


def require_patched_vyper() -> tuple[CompilerPatch, ...]:
    receipt = Path(sys.prefix) / RECEIPT
    fingerprint = _fingerprint(ROOT)
    if not receipt.is_file() or receipt.read_text() != fingerprint.stamp:
        raise SystemExit("Patched Vyper installation does not match this checkout. "
                         "Run bytecode/python-o1-bytecode-fixtures --install.")
    return fingerprint.patches


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, help="directory with the copied pin and applied patches")
    args = parser.parse_args()
    (Path(sys.prefix) / RECEIPT).write_text(_fingerprint(args.inputs).stamp)
