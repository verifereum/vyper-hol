#!/usr/bin/env python3
"""Cheat audit for the HOL4 proof development.

Subcommands (run from the repository root, after `holbuild`):

  sites                 List live (uncommented) `cheat` sites in *Script.sml,
                        with the enclosing Theorem or Resume.
  deps THY.THM ...      For each named theorem, list the cheated theorems it
                        transitively depends on (from the built .dat files).
  dependents            For each directly cheated theorem, count the theorems
                        depending on it and list the maximal ones.

Dependency information is read from `.holbuild/obj/**/*Theory.dat`: each
saved theorem records its own dependency id, the ids of the saved theorems
its proof used, and its oracle tags (`cheat` for cheated theorems and
everything derived from them).  A theorem is a *direct* cheat if it carries
the `cheat` tag and either none of its saved dependencies do (tag alone)
or its own source proof contains a `cheat` tactic (source text). Tagged
theorems with tagged dependencies whose proof blocks cannot be found are
reported separately; in that case the count may be low. Local ([local])
theorems are not saved, so their cheats may be attributed to their saved
dependents.

Used to produce docs/compiler-proof-status-2026-09-28.md.
"""

import argparse
import collections
import glob
import re
import subprocess
import sys
from pathlib import Path

# ===== Source cheat sites =====

BLOCK_RE = re.compile(
    r"^[ \t]*(Theorem|Triviality|Lemma|Resume)\s+([A-Za-z0-9_']+)"
    r"(?:[ \t]*\[([^]\n]*)\])?", re.MULTILINE)
CHEAT_RE = re.compile(r"(?<![\w'])cheat(?![\w'])")
QUOTE_RE = re.compile(r'"(?:\\\s+\\|\\.|[^"\\])*"|``.*?``|`[^`]*`|“[^”]*”|‘[^’]*’', re.DOTALL)
PROOF_RE = re.compile(r"^[ \t]*Proof\b", re.MULTILINE)
QED_RE = re.compile(r"^[ \t]*QED\b", re.MULTILINE)


def strip_comments(src: str, *, strip_quotes: bool = False) -> str:
    """Blank nested SML comments (and optionally quotations), keeping lines."""
    out = []
    depth = 0
    i = 0
    while i < len(src):
        if src.startswith("(*", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and src.startswith("*)", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif strip_quotes and not depth and (quote := QUOTE_RE.match(src, i)):
            out.append(re.sub(r"[^\n]", " ", quote.group()))
            i = quote.end()
        else:
            ch = src[i]
            out.append(ch if not depth or ch == "\n" else " ")
            i += 1
    return "".join(out)


def cheat_sites():
    files = subprocess.check_output(
        ["git", "grep", "-lw", "cheat", "--", "*Script.sml"], text=True
    ).split()
    for path in sorted(files):
        lines = strip_comments(open(path, encoding="utf8").read()).split("\n")
        current = None
        for n, line in enumerate(lines, 1):
            if m := BLOCK_RE.match(line):
                kind, name, attrs = m.groups()
                current = f"{name}[{attrs}]" if kind == "Resume" else name
            if CHEAT_RE.search(line):
                yield path, n, current


def cmd_sites(_args):
    count = 0
    for path, n, thm in cheat_sites():
        print(f"{path}:{n}\t{thm}")
        count += 1
    print(f"{count} cheat sites", file=sys.stderr)


def proof_admissions(src: str) -> dict[str, bool]:
    """Map recognized theorem proofs to whether they contain a cheat tactic."""
    clean = strip_comments(src, strip_quotes=True)
    blocks = list(BLOCK_RE.finditer(clean))
    proofs = {}
    for i, block in enumerate(blocks):
        end = blocks[i + 1].start() if i + 1 < len(blocks) else len(clean)
        body = clean[block.end():end].lstrip()
        if not body.startswith(":"):
            continue
        kind, name, _ = block.groups()
        if kind == "Resume":
            if name not in proofs:
                continue
            proof_start = 1
        else:
            proof = PROOF_RE.search(body)
            if proof is None:
                continue
            proof_start = proof.end()
        qed = QED_RE.search(body, proof_start)
        if qed:
            admitted = bool(CHEAT_RE.search(body, proof_start, qed.start()))
            proofs[name] = admitted or (kind == "Resume" and proofs[name])
    return proofs


def load_source_proofs(theories: set[str]) -> dict[str, dict[str, bool]]:
    scripts = collections.defaultdict(list)
    for path in glob.glob("**/*Script.sml", recursive=True):
        script = Path(path)
        thy = script.name.removesuffix("Script.sml")
        if thy in theories:
            scripts[thy].append(script)
    return {thy: proof_admissions(paths[0].read_text(encoding="utf8"))
            for thy, paths in scripts.items() if len(paths) == 1}


# ===== .dat parsing =====

TOKEN_RE = re.compile(r'\s*(?:(\()|(\))|("(?:[^"\\]|\\.)*")|([^\s()"]+))')


def parse_sexp(text):
    stack = [[]]
    pos = 0
    while True:
        m = TOKEN_RE.match(text, pos)
        if not m:
            break
        pos = m.end()
        if m.group(1):
            stack.append([])
        elif m.group(2):
            done = stack.pop()
            stack[-1].append(done)
        elif m.group(3):
            stack[-1].append(("S", m.group(3)[1:-1]))
        else:
            tok = m.group(4)
            try:
                stack[-1].append(int(tok))
            except ValueError:
                stack[-1].append(tok)
    return stack[0]


def find_tagged(items, tag):
    for x in items:
        if isinstance(x, list) and x and x[0] == tag:
            return x
    return None


def load_theorems():
    """Map depid (theory, n) -> (theory, name, [depid], [oracle])."""
    thms = {}
    paths = [p for p in glob.glob(".holbuild/obj/**/*Theory.dat", recursive=True)
             if "/.hol/" not in p]
    if not paths:
        sys.exit("no built theories under .holbuild/obj; run holbuild first")
    for path in paths:
        top = parse_sexp(Path(path).read_text(encoding="utf8", errors="replace"))[0]
        thy = top[1][0][1]
        core = find_tagged(top, "core-data")
        strs = [s[1] for s in find_tagged(find_tagged(core, "tables"),
                                          "string-table")[1:]]
        k = core.index("exports")
        exported = core[k + 3] if len(core) > k + 3 else []
        for th in exported if isinstance(exported, list) else []:
            if not (isinstance(th, list) and isinstance(th[0], int)):
                continue
            deps, oracles = th[1][0], [o[1] for o in th[1][1:]]
            self_id = (strs[deps[0][0]], deps[0][1])
            dep_ids = [(strs[d[0]], i) for d in deps[1:] for i in d[1:]]
            thms[self_id] = (thy, strs[th[0]], dep_ids, oracles)
    return thms


class DepGraph:
    def __init__(self):
        self.thms = load_theorems()
        self.by_name = collections.defaultdict(list)
        self.rev = collections.defaultdict(set)
        for key, (thy, name, deps, _) in self.thms.items():
            self.by_name[(thy, name)].append(key)
            for d in deps:
                self.rev[d].add(key)
        tagged = {k for k in self.thms if self.tagged(k)}
        inherited = {k for k in tagged if any(d in tagged for d in self.forward(k))}
        self.direct = dict.fromkeys(tagged - inherited, "tag alone")
        self.source_not_found = set()
        proofs = load_source_proofs({self.thms[k][0] for k in inherited}) if inherited else {}
        for key in inherited:
            thy, name, _, _ = self.thms[key]
            admitted = proofs.get(thy, {}).get(name)
            if admitted is None:
                self.source_not_found.add(key)
            elif admitted:
                self.direct[key] = "source text"

    def report_missing_sources(self, keys: set[tuple[str, int]]) -> None:
        missing = sorted(self.label(k) for k in keys & self.source_not_found)
        if missing:
            print(f"    source not found ({len(missing)}; direct count may be low):")
            for name in missing:
                print(f"    {name}")

    def tagged(self, key):
        return key in self.thms and "cheat" in self.thms[key][3]

    def label(self, key):
        return f"{self.thms[key][0]}.{self.thms[key][1]}"

    def closure(self, key, edges):
        seen = {key}
        todo = [key]
        while todo:
            for nxt in edges(todo.pop()):
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        return seen

    def forward(self, key):
        return self.thms[key][2] if key in self.thms else []


def cmd_deps(args):
    g = DepGraph()
    for spec in args.theorems:
        thy, _, name = spec.partition(".")
        keys = g.by_name.get((thy, name))
        if not keys:
            print(f"== {spec}: not found in build")
            continue
        for key in keys:
            reach = g.closure(key, g.forward)
            leaves = sorted(reach & g.direct.keys(), key=g.label)
            print(f"== {spec}  cheat-tagged={g.tagged(key)}  "
                  f"direct-cheat-deps={len(leaves)}")
            for leaf in leaves:
                print(f"    {g.label(leaf)} [{g.direct[leaf]}]")
            g.report_missing_sources(reach)


def cmd_dependents(_args):
    g = DepGraph()
    print(f"direct-cheats={len(g.direct)}")
    for key in sorted(g.direct, key=g.label):
        users = g.closure(key, lambda k: g.rev[k]) - {key}
        maximal = sorted({g.label(u) for u in users if not (g.rev[u] & users)})
        print(f"{g.label(key)} [{g.direct[key]}]\tdependents={len(users)}\tmaximal={maximal}")
    g.report_missing_sources(g.source_not_found)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("sites").set_defaults(fn=cmd_sites)
    p = sub.add_parser("deps")
    p.add_argument("theorems", nargs="+", metavar="THY.THM")
    p.set_defaults(fn=cmd_deps)
    sub.add_parser("dependents").set_defaults(fn=cmd_dependents)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
