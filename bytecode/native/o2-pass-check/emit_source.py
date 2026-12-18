"""Prepare the opt-in O2 pass emitter from the native compiler emitter."""
from __future__ import annotations

import argparse
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    args = parser.parse_args()

    source = (args.native / "compilerNativeEmitScript.sml").read_text()
    template = Path(__file__).with_name("entries.sml.in").read_text()
    header = source[:source.index("(* ---------- fixtures:")]
    header = header.replace("Theory compilerNativeEmit", "Theory o2PassEmit")
    header = header.replace("Libs EmitML", "  functionInlinerDefs venomPassDispatcher loadElimDefs\nLibs EmitML")
    start = header.index("val () = holbuild_extra_outputs")
    header = header[:start] + 'val () = holbuild_extra_outputs ["o2PassML.sml"];\n\n'

    start = source.index("(* ---------- generic helpers")
    stop = source.index('val () = emit ("compilerNative"')
    core = source[start:stop]
    start = core.index("(* ---------- entry points")
    stop = core.index("val root_terms =", start)
    core = core[:start] + template + core[stop:]
    core = core.replace("compilerNativeEmitScript.sml", "o2PassEmitScript.sml")
    core = core.replace('val native_names = [', 'val native_names = [\n  ("While", ["OWHILE"]),\n  ("bit", ["LOG2"]),\n  ("finite_map", ["FMAP_MAP2"]),', 1)

    start = core.index('  else if null (type_vars k) then "hn_FEMPTY_plain"')
    end = core.index("\nend;", start)
    core = core[:start] + '  else "hn_FEMPTY_plain"' + core[end:]
    rewrites = Path(__file__).with_name("rewrites.sml.in").read_text()
    core = core.replace("val code_rewrites = [", "val code_rewrites = [\n" + rewrites, 1)
    (args.native / "o2PassEmitScript.sml").write_text(
        header + 'val pr = TextIO.print;\nval all_fixtures : (string * term) list = [];\n\n'
        + core + 'val () = emit ("o2Pass", [], "", false);\n'
    )


if __name__ == "__main__":
    main()
