#!/usr/bin/env python3
"""Report MLton count profiles using the HOL name table from the same build."""

from __future__ import annotations

import argparse
from collections import defaultdict
import csv
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import subprocess
import sys

__all__ = ["main"]

_NAME_COLUMNS = ("sml_symbol", "cv_constant", "hol_constant")
_SITE_ROW = re.compile(
    r"(?P<name>[^\s<]+(?:<.*>)?)  (?P<file>.+):\s*(?P<line>\d+)"
    r"\s+[\d.]+%\s+\((?P<hits>[\d,]+)\)"
)


@dataclass(frozen=True)
class _Translation:
    sml_symbol: str
    cv_constant: str
    hol_constant: str


@dataclass(frozen=True)
class _Site:
    name: str
    file: str
    line: int
    hits: int


def _read_translations(path: Path, runner: Path) -> list[_Translation]:
    with path.open(newline="") as stream:
        rows = csv.reader(stream, delimiter="\t")
        binding = next(rows, [])
        if len(binding) != 2 or binding[0] != "runner_sha256":
            raise ValueError(f"{path} must start with a runner_sha256 row from the profiled build")
        with runner.open("rb") as binary:
            digest = hashlib.file_digest(binary, "sha256").hexdigest()
        if binding[1] != digest:
            raise ValueError(f"{path} belongs to a different build of {runner}")
        if next(rows, []) != list(_NAME_COLUMNS):
            raise ValueError(f"{path} must have these TSV columns: {', '.join(_NAME_COLUMNS)}")
        return [_Translation(*row) for row in rows]


def _profile_sites(profile: str, names: set[str]) -> dict[str, list[_Site]]:
    lines = profile.splitlines()
    if not lines or not re.fullmatch(r"[\d,]+ ticks", lines[0]):
        raise ValueError("mlprof did not report a count profile")
    sites: dict[str, list[_Site]] = defaultdict(list)
    for line in lines[3:]:
        label, branch, _ = line.partition(" ")[0].partition(".<")
        while label not in names and branch and "." in label:
            label = label.rpartition(".")[0]
        if label not in names:
            continue
        row = _SITE_ROW.fullmatch(line)
        if row is None:
            raise ValueError(f"unrecognized mlprof row for {label}: {line}")
        sites[label].append(_Site(row["name"], row["file"], int(row["line"]),
                                  int(row["hits"].replace(",", ""))))
    return sites


def main() -> None:
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="A blank hit count means mlprof provided no counter for the symbol. "
               "Branch rows refer to emitted SML. Several sites can share a label and line.",
    )
    parser.add_argument("--profile-list", type=Path,
                        help="file of whitespace-separated profile paths passed to mlprof")
    parser.add_argument("runner", type=Path, help="MLton executable built for count and branch profiling")
    parser.add_argument("names", type=Path,
                        help="TSV starting with a runner_sha256 row, then the sml_symbol, "
                             "cv_constant and hol_constant columns")
    parser.add_argument("profiles", type=Path, nargs="*", help="mlmon.out files to merge")
    args = parser.parse_args()
    if not args.profiles and args.profile_list is None:
        parser.error("provide at least one profile or --profile-list")

    runner = args.runner.resolve()
    try:
        translations = _read_translations(args.names, runner)
    except (OSError, ValueError) as error:
        parser.error(str(error))

    profile_list = ["-mlmon", str(args.profile_list)] if args.profile_list else []
    result = subprocess.run(
        ["mlprof", "-raw", "true", "-show-line", "true", *profile_list,
         str(runner), *(str(path.resolve()) for path in args.profiles)],
        check=True, stdout=subprocess.PIPE, text=True,
    )
    try:
        sites = _profile_sites(result.stdout, {entry.sml_symbol for entry in translations})
    except ValueError as error:
        parser.error(str(error))

    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow((*_NAME_COLUMNS, "site", "file", "line", "hits"))
    for entry in translations:
        prefix = (entry.sml_symbol, entry.cv_constant, entry.hol_constant)
        rows = sites.get(entry.sml_symbol, [])
        if not rows:
            writer.writerow((*prefix, entry.sml_symbol, "", "", ""))
        for site in rows:
            writer.writerow((*prefix, site.name, site.file, site.line, site.hits))


if __name__ == "__main__":
    main()
