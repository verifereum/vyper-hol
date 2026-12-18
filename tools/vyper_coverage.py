#!/usr/bin/env python3
"""Report Vyper interpreter coverage with direct TypeError branches counted separately."""

from __future__ import annotations

import argparse
import csv
from dataclasses import asdict, dataclass
from enum import Enum
from hashlib import file_digest
from io import StringIO
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import TextIO

__all__ = ["main"]

_COLUMNS = ["sml_symbol", "cv_constant", "hol_constant", "site", "file", "line", "hits"]
_ERROR_FUNCTIONS = ("vyperState.raise", "vyperSmallStep.apply_exc")
_BOOLEAN_BRANCH = re.compile(r"\.<case (true|false)>$")


@dataclass(frozen=True)
class _Count:
    reached: int
    total: int


@dataclass(frozen=True)
class _Summary:
    sites: _Count
    reachable_sites: _Count
    type_error_sites: _Count
    definitions: _Count
    reachable_definitions: _Count


class _Result(Enum):
    ERROR_SUM = "error_sum"
    EXCEPTION_STATE = "exception_state"
    CONTINUATION = "continuation"


@dataclass(frozen=True)
class _Branch:
    arm: str | None
    result: _Result | None


@dataclass(frozen=True)
class _Site:
    symbol: str
    definition: str
    label: str
    file: str
    line: int
    reached: bool

    def is_type_error(
        self, branches: dict[int, _Branch], results: dict[str, _Result],
    ) -> bool:
        arm = _BOOLEAN_BRANCH.search(self.label)
        if arm is None or Path(self.file).name != "RunTestML.sml" or self.line not in branches:
            return False
        branch = branches[self.line]
        return (branch.arm in (None, arm[1])
                and (branch.result is None or branch.result == results.get(self.symbol)))


def _pair(first: str = "") -> str:
    return rf"Pair\s*\(\s*{first}\s*"


def _tag(name: str) -> str:
    return _pair(rf"Num\s*\(\s*{name}\s*\)\s*,")


def _type_error_branches(source: str, raise_symbol: str, apply_exc_symbol: str) -> dict[int, _Branch]:
    # TypeError = 1, Error = 0, INR = 1, ApplyExc = 1, from their HOL datatypes.
    error = _tag("ONE")
    exception = _tag("ZERO") + error
    outcome = _tag("ONE") + exception
    raised = rf"{re.escape(raise_symbol)}\s+\(\s*{exception}"
    applied = rf"{re.escape(apply_exc_symbol)}\s+\w+\s+\(\s*{exception}"
    continuation = _pair(r"\w+\s*,") + _pair() + outcome
    body = re.compile(
        rf"^[ \t]*(?:(?P<arm>then|else)\b\s*)?\(*\s*(?P<body>"
        rf"{raised}|{applied}|(?P<exception_state>{_pair() + outcome}|{outcome})|"
        rf"(?P<continuation>{continuation})|(?P<error_sum>{_tag('ONE') + error}))",
        re.MULTILINE,
    )
    branches = {}
    line = 1
    previous = 0
    for match in body.finditer(source):
        start = match.start("body")
        line += source.count("\n", previous, start)
        previous = start
        arm = {"then": "true", "else": "false", None: None}[match["arm"]]
        result = next((kind for kind in _Result if match[kind.value]), None)
        branches[line] = _Branch(arm, result)
    return branches


@dataclass(frozen=True)
class _Profile:
    raise_symbol: str
    apply_exc_symbol: str
    sites: list[_Site]


def _read_sites(stream: TextIO, theories: frozenset[str]) -> _Profile:
    rows = csv.reader(stream, delimiter="\t")
    if next(rows, None) != _COLUMNS:
        raise ValueError("expected the TSV output of hol_coverage.py")
    functions: dict[str, set[str]] = {name: set() for name in _ERROR_FUNCTIONS}
    sites = []
    for symbol, _, definition, label, file, line, hits in rows:
        if definition in functions:
            functions[definition].add(symbol.rsplit(".", 1)[-1])
        if hits and definition.partition(".")[0] in theories:
            sites.append(_Site(symbol, definition, label, file, int(line), int(hits) > 0))
    for name, symbols in functions.items():
        if len(symbols) != 1:
            raise ValueError(f"expected one emitted symbol for {name}, got {sorted(symbols)}")
    if not sites:
        raise ValueError("the report has no counted interpreter sites")
    raise_name, apply_exc_name = _ERROR_FUNCTIONS
    return _Profile(functions[raise_name].pop(), functions[apply_exc_name].pop(), sites)


def _site_count(sites: list[_Site]) -> _Count:
    return _Count(sum(site.reached for site in sites), len(sites))


def _definition_count(sites: list[_Site]) -> _Count:
    return _Count(len({site.definition for site in sites if site.reached}),
                  len({site.definition for site in sites}))


def _summarize(
    stream: TextIO, source: str, theories: frozenset[str], results: dict[str, _Result],
) -> _Summary:
    profile = _read_sites(stream, theories)
    branches = _type_error_branches(source, profile.raise_symbol, profile.apply_exc_symbol)
    reachable = []
    type_errors = []
    for site in profile.sites:
        (type_errors if site.is_type_error(branches, results) else reachable).append(site)
    return _Summary(_site_count(profile.sites), _site_count(reachable), _site_count(type_errors),
                    _definition_count(profile.sites), _definition_count(reachable))


def _digest(path: Path) -> str:
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def _read_results(runner: Path, emission: Path) -> dict[str, _Result]:
    manifest = runner.with_suffix(".coverage.tsv")
    with manifest.open() as stream:
        bindings = csv.reader(stream, delimiter="\t")
        for key, path in (("runner_sha256", runner), ("source_sha256", emission)):
            if next(bindings, None) != [key, _digest(path)]:
                raise ValueError(f"{path} does not match {manifest}")
        return {symbol: _Result(kind) for symbol, kind in bindings}


def main() -> None:
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="Use the RunTestML.sml archived with the profiled runner. "
               "Reachable coverage excludes direct TypeError branches. "
               "Other branches may still be unreachable.",
    )
    parser.add_argument("runner", type=Path, help="runner built by emit_run_test.py --profile")
    parser.add_argument("profiles", type=Path, nargs="*", help="mlmon.out files to merge")
    parser.add_argument("--profile-list", type=Path, help="file of whitespace-separated profile paths")
    parser.add_argument("--source", type=Path, help="matching RunTestML.sml beside the runner by default")
    here = Path(__file__).resolve().parent
    parser.add_argument("--semantics", type=Path, default=here.parent / "semantics",
                        help="semantics directory of the runner's checkout")
    args = parser.parse_args()
    if not args.profiles and args.profile_list is None:
        parser.error("provide at least one profile or --profile-list")
    source = args.source or args.runner.with_name("RunTestML.sml")
    theories = frozenset(
        path.name.removesuffix("Script.sml")
        for directory in (args.semantics, args.semantics / "cv")
        for path in directory.glob("*Script.sml")
    )
    profile_list = ["--profile-list", str(args.profile_list)] if args.profile_list else []
    try:
        results = _read_results(args.runner, source)
        coverage = subprocess.run(
            [sys.executable, str(here / "hol_coverage.py"), *profile_list,
             str(args.runner), str(args.runner.with_suffix(".names.tsv")),
             *(str(profile) for profile in args.profiles)],
            stdout=subprocess.PIPE, text=True, check=True,
        )
        report = _summarize(StringIO(coverage.stdout), source.read_text(), theories, results)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
    print(json.dumps(asdict(report), indent=2))


if __name__ == "__main__":
    main()
