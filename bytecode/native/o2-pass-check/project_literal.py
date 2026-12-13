"""Project pinned ALLOCAs in a captured cut to the literal-address form."""
from __future__ import annotations

import argparse
import gzip
from pathlib import Path

__all__ = ["project_literal"]


def project_literal(row: str) -> str:
    if not row.startswith("I\talloca\t1\t"):
        return row
    _, _, _, pin, output, _ = row.rstrip("\n").split("\t")
    return row if pin == "-" else f"I\tassign\t1\t-\t{output}\tn{pin}\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="+")
    args = parser.parse_args()
    for path in args.paths:
        target = path.with_suffix(".literal.gz")
        with gzip.open(path, "rt") as source, gzip.open(target, "wt", compresslevel=1) as result:
            result.writelines(project_literal(row) for row in source)
        target.replace(path)


if __name__ == "__main__":
    main()
