"""Prepare the opt-in O2 pass emitter from the native compiler emitter."""
from __future__ import annotations

import argparse
import re
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("--d1", action="store_true")
    parser.add_argument("--pinned-alloca", action="store_true")
    args = parser.parse_args()

    source = (args.native / "compilerNativeEmitScript.sml").read_text()
    template = Path(__file__).with_name("entries.sml.in").read_text()
    venom = args.native.parents[1] / "venom"
    cse_defs = venom / "passes/cse/defs/cseDefsScript.sml"
    if "Definition cse_expr_cost_def:" not in cse_defs.read_text():
        template = template.replace(
            '("cse_pass", ``cse_function``)',
            r'("cse_pass", ``\(cutoff : num) func. cse_function func``)',
        )
    base_ptr_defs = venom / "analysis/base_ptr/defs/basePtrDefsScript.sml"
    if "bp_get_read_location dfg result inst addr_sp =" not in base_ptr_defs.read_text():
        template = template.replace("    let dfg = dfg_build_function func in\n", "")
        template = template.replace("bp_get_read_location dfg bp", "bp_get_read_location bp")
        template = template.replace("bp_get_write_location dfg bp", "bp_get_write_location bp")
    if not args.pinned_alloca:
        template = template.replace(
            "mk_inst id op ops outs with inst_alloc_pin := pin",
            "mk_inst id op ops outs",
        ).replace(
            "if i.inst_opcode = ALLOCA then i.inst_alloc_pin else NONE",
            "(NONE : num option)",
        )
    ancestors = """
  affineFoldingDefs algebraicOptDefs branchOptDefs cseDefs fmpPruneDefs
  functionInlinerDefs irSupply livenessDefs loadElimDefs mem2varDefs
  rtaDefs removeUnusedDefs assertCombinerDefs deadStoreElimCheckerDefs
  concretizeMemLocDefs dfgDefs
"""
    if args.d1:
        ancestors += "  assignElimDefs phiTransform\n"

    header = source[:source.index("(* ---------- fixtures:")]
    header = header.replace("Theory compilerNativeEmit", "Theory o2PassEmit")
    header = re.sub(
        r"Ancestors compileVyper .*?\nLibs EmitML finite_mapLib wordsLib cv_typeLib memoryStoreWitnessLib",
        "Ancestors integer_word alist cv cv_type sha2 toto vfmExecution\n"
        "  dftDefs vyperPinFold vyperOriginFold fmpReclaimDefs\n"
        + ancestors + "Libs EmitML finite_mapLib wordsLib cv_typeLib",
        header,
        flags=re.DOTALL,
    )
    start = header.index("val () = holbuild_extra_outputs")
    header = header[:start] + 'val () = holbuild_extra_outputs ["o2PassML.sml"];\n\n'

    start = source.index("(* ---------- generic helpers")
    stop = source.index('val () = emit ("compilerNative"')
    core = source[start:stop]
    lower_dload = core.index("  prove (``lower_dload_invalidates_layout")
    projections = core.index("  (* CV projections", lower_dload)
    core = core[:lower_dload] + core[projections:]
    supported_program = core.index("  (* supported_program's quantifiers:")
    bounded = core.index("  GSYM listTheory.EXISTS_MEM", supported_program)
    core = core[:supported_program] + core[bounded:]
    # Select the emitter's roots before it traverses their definitions.
    start = core.index("(* ---------- entry points")
    stop = core.index("val root_terms =", start)
    core = core[:start] + template + core[stop:]
    if args.d1:
        core = core.replace("val entries = [", """val entries = [
  ("assign_pass", ``assign_elim_function``),
  ("phi_pass", ``phiTransform$transform_function``),""", 1)
    core = core.replace("compilerNativeEmitScript.sml", "o2PassEmitScript.sml")
    core = core.replace('val native_names = [', 'val native_names = [\n  ("While", ["OWHILE"]),\n  ("bit", ["LOG2"]),\n  ("finite_map", ["FMAP_MAP2"]),', 1)

    start = core.index('  else if null (type_vars k) then "hn_FEMPTY_plain"')
    end = core.index("\nend;", start)
    core = core[:start] + '  else "hn_FEMPTY_plain"' + core[end:]
    core = core.replace(
        "val code_equations = map (fn th => (key (fst (strip_comb (lhs (hd (code_eqs th))))), th)) [",
        "val code_equations = map (fn th => (key (fst (strip_comb (lhs (hd (code_eqs th))))), th)) [\n"
        "  integerTheory.INT_MIN, integerTheory.INT_MAX,",
        1,
    )
    rewrites = Path(__file__).with_name("rewrites.sml.in").read_text()
    core = core.replace("val code_rewrites = [", "val code_rewrites = [\n" + rewrites, 1)
    d1 = '[("AssignElimination", assign_pass), ("PhiEliminationPass", phi_pass)]' if args.d1 else "[]"
    extra = ('val d1_passes = ' + d1).replace('"', r'\"') + r'\n'
    (args.native / "o2PassEmitScript.sml").write_text(
        header + 'val pr = TextIO.print;\nval all_fixtures : (string * term) list = [];\n\n'
        + core + f'val () = emit ("o2Pass", [], "{extra}");\n'
    )


if __name__ == "__main__":
    main()
