#!/usr/bin/env python3
"""Render the compiler correctness dossier with the project's pinned HOL."""

import argparse
from collections.abc import Iterator
import html
from pathlib import Path
import re
import subprocess
import tempfile


CONFIG = Path(__file__).resolve().parent
ROOT = CONFIG.parent.parent
VYPER_URL = "https://github.com/verifereum/vyper-hol"
PROVED = ["e2eDeployed", "e2eGasSufficientTop", "e2eModsDeployed", "e2eModsTopsDraft"]
# The overview says these are proved with no admitted step.
SINGLE_THEOREMS = ["e2eDeployedTheory:e2e_deploy_correctness_deployed",
                   "e2eDeployedTheory:vyper_call_correct_deployed",
                   "e2eGasSufficientTopTheory:e2e_deploy_gas_sufficient",
                   "e2eDeployedTheory:vyper_call_gas_sufficient_deployed"]
MODS_THEOREMS = ["e2eModsDeployedTheory:e2e_deploy_correctness_deployed_mods",
                 "e2eModsDeployedTheory:vyper_call_correct_deployed_mods",
                 "e2eModsTopsDraftTheory:e2e_deploy_gas_sufficient_mods",
                 "e2eModsDeployedTheory:vyper_call_gas_sufficient_deployed_mods"]
# --preview-mods puts this at the top of the page and on each module-list theorem.
PREVIEW_NOTICE = ('<p><strong>Not yet proved: preview.</strong> The module-list theorems still rest '
                  'on admitted steps at this commit, and <code>holbuild check</code> does not report '
                  'them clean. Where this page says the theorems are proved, that holds for the four '
                  'single-module theorems only.</p>\n')


def output(*command: str) -> str:
    return subprocess.check_output(command, cwd=ROOT, text=True).strip()


def sml_string(value: str | Path) -> str:
    # SML strings use decimal escapes for bytes outside printable ASCII.
    escaped = []
    for byte in str(value).encode():
        if byte in (34, 92):
            escaped.append("\\" + chr(byte))
        elif 32 <= byte < 127:
            escaped.append(chr(byte))
        else:
            escaped.append(f"\\{byte:03d}")
    return '"' + "".join(escaped) + '"'


def package(context: str, name: str) -> tuple[Path, str, str]:
    snapshot = re.search(rf"^package-snapshot: {name} (.+)$", context, re.M)
    root = re.search(rf"^package-source-root: {name} (.+)$", context, re.M)
    pin = re.search(r"\|\d+:(https://[^|]+?)\.git\|40:([a-f0-9]{40})", snapshot[1]) if snapshot else None
    if not root or not pin:
        raise SystemExit(f"holbuild context did not report a pinned Git source for {name}")
    url, revision = pin.groups()
    return Path(root[1]), f"{url}/blob/{revision}", revision


def source_links(root: Path, base: str) -> Iterator[tuple[str, str]]:
    for script in sorted(root.rglob("*Script.sml")):
        path = script.relative_to(root)
        if not any(part.startswith(".") for part in path.parts):
            yield script.name.removesuffix("Script.sml"), f"{base}/{path.as_posix()}"


def public_expansion() -> tuple[list[str], list[tuple[str, str]]]:
    """The allowlist's theories and single `Thy$name` constants."""
    theories, constants = [], []
    for line in (CONFIG / "public-expand.txt").read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        thy, dollar, name = line.partition("$")
        if dollar:
            constants.append((thy, name))
        else:
            theories.append(line)
    return theories, constants


def markdown_html(text: str) -> str:
    return subprocess.run(["pandoc", "--from", "markdown", "--to", "html5"], input=text,
                          capture_output=True, text=True, check=True).stdout


def conclusion_lists(parts: str) -> dict[str, str]:
    """Each theorem's "Conclusion of" list, from the parts render.sml wrote
    (theorem, key, anchor suffix, part) and the notes in conclusions.md.
    The notes must have exactly one section per key of each theorem."""
    keys: dict[str, dict[str, list[tuple[str, str]]]] = {}
    for line in parts.splitlines():
        theorem, key, anchor, shown = line.split("\t")
        keys.setdefault(theorem, {}).setdefault(key, []).append((anchor, shown))
    notes: dict[str, dict[str, list[str]]] = {}
    theorem = key = None
    for line in (CONFIG / "conclusions.md").read_text().splitlines():
        if line.startswith("# "):
            theorem, key = line[2:].strip(), None
            if theorem in notes:
                raise SystemExit(f"conclusions.md: {theorem} appears twice")
            notes[theorem] = {}
        elif line.startswith("## "):
            key = line[3:].strip()
            if theorem is None or key in notes[theorem]:
                raise SystemExit(f"conclusions.md: section {key} is outside a theorem or appears twice")
            notes[theorem][key] = []
        elif key is not None:
            notes[theorem][key].append(line)
        elif line.strip():
            raise SystemExit(f"conclusions.md: text outside a section: {line}")
    if sorted(notes) != sorted(keys):
        raise SystemExit("conclusions.md must have a section for each of these theorems: " + ", ".join(sorted(keys)))
    lists = {}
    for theorem, parts_of in keys.items():
        if sorted(notes[theorem]) != sorted(parts_of):
            raise SystemExit(f"conclusions.md: {theorem}'s sections must be exactly its conclusion keys: "
                             + ", ".join(parts_of))
        items = [f'<h2 id="conclusion-{theorem}">Conclusion of <code>{theorem}</code></h2>']
        for key, shown in parts_of.items():
            # Link a part to its key's entry only where the key is printed: `MEM`
            # prints an overload of `IN`, whose entry would mislead.
            terms = "<br>".join(
                f'<code data-anchor="{anchor if re.search(rf"(?<![\w$]){re.escape(key)}(?![\w$])", part) else ""}">'
                f'{html.escape(part)}</code>' for anchor, part in shown)
            items.append(f'<h3 id="concl-{theorem}-{re.sub(r"[^A-Za-z0-9_]", "-", key)}">{terms}</h3>')
            items.append(markdown_html("\n".join(notes[theorem][key])))
        lists[theorem] = "\n".join(items) + "\n"
    return lists


def compose_public(dossier: str, conclusions: str, preview_mods: bool) -> str:
    """Place overview.md's sections around the dossier's theorem sections.

    overview.md marks where each dossier part goes with a
    `<!-- dossier: thm-Thy-name -->` line, or `<!-- dossier: index -->` for
    the types, definitions and boundary index that follow the theorems.
    """
    prose = markdown_html((CONFIG / "overview.md").read_text())
    starts = [match.start() for match in re.finditer(r'<h2 id="thm-', dossier)]
    index = dossier.index("<h2>", starts[-1])
    end = dossier.rindex("</body>")
    parts = {re.match(r'<h2 id="([^"]+)"', dossier[start:])[1]: dossier[start:stop]
             for start, stop in zip(starts, starts[1:] + [index])}
    parts["index"] = dossier[index:end]
    for theorem, items in conclusion_lists(conclusions).items():
        parts[next(p for p in parts if p.endswith("-" + theorem))] += items
    head = dossier[:starts[0]]
    if preview_mods:
        head += PREVIEW_NOTICE
        for name in MODS_THEOREMS:
            anchor = "thm-" + name.replace("Theory:", "-")
            parts[anchor] = parts[anchor].replace("</h2>", "</h2>\n" + PREVIEW_NOTICE, 1)
    markers = re.findall(r"<!-- dossier: (\S+) -->", prose)
    if sorted(markers) != sorted(parts):
        raise SystemExit("overview.md must place each of these exactly once: " + ", ".join(sorted(parts)))
    page = head + re.sub(r"<!-- dossier: (\S+) -->", lambda m: parts[m[1]], prose) + dossier[end:]
    ids = set(re.findall(r'\bid="([^"]+)"', page))

    def link(match: re.Match) -> str:
        """Link a conclusion part to its key's definition or boundary entry."""
        target = next((p + match[1] for p in ("def-", "nx-") if match[1] and p + match[1] in ids), None)
        return f'<a href="#{target}"><code>{match[2]}</code></a>' if target else f"<code>{match[2]}</code>"

    page = re.sub(r'<code data-anchor="([^"]*)">(.*?)</code>', link, page)
    missing = sorted(set(re.findall(r'\bhref="#([^"]+)"', page)) - ids)
    if missing:
        raise SystemExit("the page links to anchors that do not exist: " + ", ".join(missing))
    return page


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exporter", type=Path, help="use statementDossierLib.sml from this HOL checkout's HEAD")
    output_arg = parser.add_mutually_exclusive_group(required=True)
    output_arg.add_argument("--output", type=Path, help="HTML file to write")
    output_arg.add_argument("--public", metavar="DIR", type=Path,
                            help="write the public page, index.html: overview.md's explanations around the "
                                 "theorems, expanding only the definitions public-expand.txt lists")
    parser.add_argument("--preview-mods", action="store_true",
                        help="with --public, render the module-list theorems before they are proved, "
                             "marked as a preview")
    parser.add_argument("--depth", type=int,
                        help="expand only definitions this many steps below the theorems (default 4)")
    args = parser.parse_args()
    if args.public and args.depth is not None:
        raise SystemExit("--public takes no --depth")
    if args.preview_mods and not args.public:
        raise SystemExit("--preview-mods needs --public")
    if args.depth is None:
        args.depth = 4
    if args.depth < 1:
        raise SystemExit(f"--depth must be at least 1, not {args.depth}")
    patch = ""
    exporter_revision = ""
    if args.exporter:
        exporter_revision = output("git", "-C", str(args.exporter.resolve()), "rev-parse", "HEAD")
        patch = output("git", "-C", str(args.exporter.resolve()), "show",
                       f"{exporter_revision}:src/statementdossier/statementDossierLib.sml")
    if output("git", "status", "--porcelain", "--untracked-files=no"):
        raise SystemExit("commit or restore modified tracked files before rendering")
    revision = output("git", "rev-parse", "HEAD")
    context = output("holbuild", "context")
    hol, hol_url, hol_revision = package(context, "hol")
    vfm, vfm_url, _ = package(context, "verifereum")
    links = [*source_links(vfm, vfm_url), *source_links(hol / "src", hol_url + "/src")]
    links += [(Path(path).name.removesuffix("Script.sml"), f"{VYPER_URL}/blob/{revision}/{path}")
              for path in output("git", "ls-files", "*Script.sml").splitlines()]
    sources = ",\n  ".join(f"({sml_string(theory)}, {sml_string(url)})" for theory, url in links)
    public_theories, public_consts = public_expansion() if args.public else ([], [])
    public_dir = args.public.resolve() if args.public else None
    destination = public_dir / "index.html" if public_dir else args.output.resolve()
    with tempfile.TemporaryDirectory(prefix=".compiler-dossier-", dir=destination.parent) as temp:
        html = Path(temp) / "dossier.html"
        conclusions = Path(temp) / "conclusions.tsv"
        subprocess.run(["holbuild", "-j4", "build", *[thy + "Theory" for thy in PROVED]],
                       cwd=ROOT, check=True)
        if args.public:
            checked = SINGLE_THEOREMS if args.preview_mods else SINGLE_THEOREMS + MODS_THEOREMS
            subprocess.run(["holbuild", "check", *checked], cwd=ROOT, check=True)
        objects = [ROOT / ".holbuild" / "obj" / "lowering" / (thy + "Theory") for thy in PROVED]
        loads = ",\n  ".join(map(sml_string, objects))
        script = f"""val () = Globals.print_thy_loads := false;
val () = List.app load [
  {loads}];
val () = load "statementDossierLib";

{patch}

val projectRoot = {sml_string(ROOT)}
val configDir = {sml_string(CONFIG)}
val htmlOutput = {sml_string(html)}
val conclusionsOutput = {sml_string(conclusions)}
val sourceRevision = {sml_string(revision)}
val holRevision = {sml_string(hol_revision)}
val exporterRevision = {sml_string(exporter_revision)}
val depth = {args.depth}
val public = {"true" if args.public else "false"}
val publicTheories = [{", ".join(map(sml_string, public_theories))}]
val publicConsts = [{", ".join(f"{{Thy = {sml_string(t)}, Name = {sml_string(n)}}}" for t, n in public_consts)}]
val theorySources = [
  {sources}]

""" + (CONFIG / "render.sml").read_text()
        driver = Path(temp) / "render.sml"
        driver.write_text(script, encoding="utf-8")
        subprocess.run([hol / "bin" / "hol", "--maxheap", "4096", "--gcthreads", "1",
                        "run", driver], cwd=ROOT, check=True)
        if args.public:
            html.write_text(compose_public(html.read_text(), conclusions.read_text(), args.preview_mods),
                            encoding="utf-8")
        html.replace(destination)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode) from error
