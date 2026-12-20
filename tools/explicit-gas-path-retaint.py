#!/usr/bin/env python3
"""Spell out callee-entry mode in gas path, focus and outcome applications."""

import argparse
import csv
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import subprocess

RELATIONS = """
gas_path_ptr gas_path_ptr_edge gas_origin_ptr_path gas_origin_ptr_edge gas_origin_ptr_focus
inst_seq_ptr
pullback_at pullback_cases pullback_or_stopped ptr_run_ok
pulls_back pulls_back_plain boundary_run_ok boundary_union_ok
ptr_discipline_of src_inv_of
gas_outcome_full gas_outcome_full_mods
typed_copy_origin_ptr_entry
stmt_frag_full stmt_frag_full_mods
""".split()

# The singleton outcome forwards the mode to the linked outcome.
DRIVER_MODE_DECLARATIONS = {
    "pullback_at_def",
    "pullback_cases_def",
    "pullback_or_stopped_def",
    "ptr_run_ok_def",
    "pulls_back_def",
    "pulls_back_plain_def",
    "boundary_run_ok_def",
    "boundary_union_ok_def",
    "ptr_discipline_of_def",
    "src_inv_of_def",
    "frame_pullback_rel",
    "driver_ptr_run_carry",
    "driver_ptr_run_carry_plain",
    "ptr_discipline_of_fn_ptr_ok",
    "ptr_discipline_of_run_ok",
    "src_inv_of_o2_defs",
}

MODE_DECLARATIONS = DRIVER_MODE_DECLARATIONS | {
    "gas_outcome_full_mods_def",
    "gas_outcome_full_singleton_def",
    "inst_seq_ptr_def",
    "run_inst_seq_gas_origin_ptr_path_mem_safe",
    "run_inst_seq_gas_origin_ptr_path",
    "run_inst_seq_abort_origin_ptr_cursor",
    "internal_capture_seq_origin_ptr_path",
    "intcall_callee_lock_path",
}

IDENTIFIER = "A-Za-z0-9_'"
NAME = rf"[{IDENTIFIER}]"
RELATION = rf"(?<!{NAME})(?:{'|'.join(RELATIONS)})(?!{NAME})"
HEADER = re.compile(
    rf"^[ \t]*(Theorem|Triviality|Definition|Inductive|CoInductive|Datatype|Resume)"
    rf"(?:[ \t]+({NAME}+)(?:\[[^\]\n]+\])?)?[ \t]*:"
)
END = r"^[ \t]*(?:Proof|Termination|End|QED)\b"
COMMENT_TOKEN = re.compile(r"\(\*|\*\)")
STRING = r'"(?:[^"\\]|\\(?:[^\n]|\n))*"'
QUOTE = r"``|`|“|‘"
QUOTE_END = {"``": "``", "`": "`", "“": "”", "‘": "’"}

ML = re.compile(
    rf"(?P<comment>\(\*)|(?P<string>{STRING})|(?P<header>{HEADER.pattern})|"
    rf"(?P<end>{END})|"
    rf"(?P<quote>{QUOTE})|(?P<paren>[()])",
    re.MULTILINE,
)
HOL = re.compile(
    rf"(?P<comment>\(\*)|(?P<string>{STRING})|(?P<end>{END})|"
    rf"(?P<quote>``|`|”|’)|(?P<anti>\^(?:\(|{NAME}+))|"
    rf"(?P<relation>{RELATION})",
    re.MULTILINE,
)
MODE = re.compile(rf"(?:bool\$[FT]|[FT]|retaint)(?!{NAME})")
SPACE_OR_COMMENT = re.compile(r"\s+|\(\*")
BARE_CONSTANT_END = re.compile(r"(?:``|`|”|’|[),;])")
FALSE_NAME = re.compile(rf"(?<![{IDENTIFIER}$])F(?!{NAME})")
BINDER_LISTS = [
    re.compile(r"(?<![/\\])[!?@\\∀∃λ]+\s*(?=[A-Za-z_($^])([^.;!?@\\∀∃λ]*?)\."),
    re.compile(r"\b(?:let|and)\b\s*([^=;]*?)="),
    re.compile(r"(?:\bof\b|(?<![<|])\|)\s*([^=|]*?)=>"),
    re.compile(r"\{([^{}|]*?)\|"),
    re.compile(r"(?:\bdo\b|;)\s*([^;<]*?)<-"),
]
DEFINITION_LHS = re.compile(r"(?m)^[ \t(]*([^=\n]+?)\s*(?:<=>|=)")
EXPLICIT_VARIABLE = re.compile(rf"\$var\$\(\s*F\s*\)|\^F(?!{NAME})|{FALSE_NAME.pattern}\s*:")
UNKNOWN_BINDER = re.compile(r"(?<![/\\])[!?@\\∀∃λ]+\s*\^|\$var\$\([^)]*\\")


@dataclass
class HolFragment:
    start: int
    delimiter: str | None
    declaration: str | None
    definition: bool = False
    uses: list[tuple[int, bool]] = field(default_factory=list)
    skipped: list[tuple[int, int, str]] = field(default_factory=list)

    def may_bind_false(self, source: str, end: int) -> bool:
        parts = []
        position = self.start
        for lo, hi, replacement in self.skipped:
            parts.extend((source[position:lo], replacement))
            position = hi
        parts.append(source[position:end])
        term = "".join(parts)
        if EXPLICIT_VARIABLE.search(term) or UNKNOWN_BINDER.search(term):
            return True
        if not FALSE_NAME.search(term):
            return False
        if self.definition:
            if FALSE_NAME.search(term.partition("=")[0]) or any(
                FALSE_NAME.search(lhs[1]) for lhs in DEFINITION_LHS.finditer(term)
            ):
                return True
        return any(
            FALSE_NAME.search(match[1])
            for binder in BINDER_LISTS
            for match in binder.finditer(term)
        )


@dataclass(frozen=True)
class Application:
    position: int
    explicit: bool
    spelling: str


def comment_end(source: str, start: int) -> int:
    depth = 1
    for token in COMMENT_TOKEN.finditer(source, start):
        depth += 1 if token[0] == "(*" else -1
        if depth == 0:
            return token.end()
    raise ValueError("unterminated comment")


def next_term(source: str, start: int) -> int:
    while (space := SPACE_OR_COMMENT.match(source, start)) is not None:
        start = space.end()
        if space[0] == "(*":
            start = comment_end(source, start)
    return start


def applications(source: str, bare: list[int] | None = None,
                 fragments: list[tuple[HolFragment, int]] | None = None,
                 cone_modes: bool = False) -> list[Application]:
    # A stack alternates ML, HOL quotations or statements, and ML antiquotations.
    stack: list[HolFragment | int | None] = [None]
    declaration = None
    declaration_binds_false: dict[str, bool] = {}
    uses = []
    cursor = 0
    while stack:
        frame = stack[-1]
        in_hol = isinstance(frame, HolFragment)
        token = (HOL if in_hol else ML).search(source, cursor)
        if token is None:
            break
        cursor = token.end()
        kind = token.lastgroup
        if kind == "comment":
            cursor = comment_end(source, cursor)
            if in_hol:
                frame.skipped.append((token.start(), cursor, " "))
        elif not in_hol:
            if kind == "quote":
                stack.append(HolFragment(cursor, QUOTE_END[token[0]], declaration))
            elif kind == "header" and frame is None:
                header = HEADER.fullmatch(token[0])
                if header is None:
                    raise ValueError("invalid declaration header")
                command, declaration = header.groups()
                if command != "Resume":
                    stack.append(HolFragment(cursor, None, declaration, command == "Definition"))
            elif kind == "end" and frame is None:
                declaration = None
            elif kind == "paren" and frame is not None:
                if token[0] == "(":
                    stack.append(-1)
                else:
                    start = stack.pop()
                    if start != -1:
                        parent = stack[-1]
                        parent.skipped.append((start, cursor, "^"))
        elif (kind == "end" and frame.delimiter is None) or (
            kind == "quote" and token[0] == frame.delimiter
        ):
            stack.pop()
            if fragments is not None:
                fragments.append((frame, token.start()))
            local_binding = frame.may_bind_false(source, token.start())
            if frame.delimiter is None and declaration is not None:
                declaration_binds_false[declaration] = local_binding
                if token[0].strip() == "End":
                    declaration = None
            inherited_binding = declaration_binds_false.get(frame.declaration, False)
            generic_emitted_path = (
                frame.declaration == "emitted_origin_ptr_path"
                and re.search(r"\bgas_origin_ptr_path retaint\b",
                              source[frame.start:token.start()])
            )
            if frame.delimiter is None and (
                frame.declaration in MODE_DECLARATIONS or generic_emitted_path
            ):
                spelling = "retaint"
            else:
                spelling = "bool$F" if local_binding or inherited_binding else "F"
            tactic_pattern = cone_modes and source[frame.start - 5:frame.start] == "Pat `"
            for position, explicit in frame.uses:
                argument = next_term(source, position)
                tactic_mode = "_" if tactic_pattern and source[argument:argument + 2] == "_ " else spelling
                uses.append(Application(position, explicit, tactic_mode))
        elif kind == "string":
            frame.skipped.append((token.start(), cursor, " "))
        elif kind == "anti" and token[0] == "^(":
            stack.append(token.start())
        elif kind == "relation":
            start = next_term(source, cursor)
            if BARE_CONSTANT_END.match(source, start):
                if bare is not None:
                    bare.append(cursor)
            else:
                mode_pattern = False
                if source[start:start + 2] == "_ ":
                    tactic_pattern = source[frame.start - 5:frame.start] == "Pat `"
                    mode_pattern = (
                        tactic_pattern and token[0] in {"inst_seq_ptr", "gas_origin_ptr_path"}
                    )
                    if cone_modes:
                        mode_pattern |= token[0] in {"gas_origin_ptr_path", "gas_outcome_full_mods"}
                        if tactic_pattern and token[0] in RANGE_RELATIONS[:4]:
                            mode_pattern |= re.match(r"(?:_\s+){6}_(?![A-Za-z0-9_'])",
                                                     source[start:]) is not None
                frame.uses.append((cursor, mode_pattern or MODE.match(source, start) is not None))
    if len(stack) != 1:
        raise ValueError("unterminated HOL statement, quotation or antiquotation")
    return sorted(uses, key=lambda use: use.position)


def rewrite(source: str, insertions: list[Application]) -> str:
    pieces = []
    previous = 0
    for insertion in insertions:
        cursor = insertion.position
        pieces.extend((source[previous:cursor], " ", insertion.spelling))
        previous = cursor
    pieces.append(source[previous:])
    return "".join(pieces)


RANGE_RELATIONS = """
expr_sim_full expr_vv_sim_full expr_sim_full_mods expr_vv_sim_full_mods
frame_ret_ok_full_mods body_stmts_full_ok_mods body_for_full_ok_mods
""".split()

DISCIPLINE_RELATIONS = """
frame_reachable frame_reachable_while ptr_discipline final_taint taint_within
ghost_step ghost_block ghost_blocks ghost_run ptr_safe_step ptr_safe_block
ptr_safe_blocks ptr_safe_run frames_ok ptr_point ptr_discipline_upto
taint_within_upto
""".split()

EDGE_USERS = set("""
assignBasePtrBoundary bodyPtrBopAssert bodyPtrBopHashStep bodyPtrBopScalarProbe
bodyPtrBytestringBuiltinsAllocation bodyPtrEnvBuiltinsHashStep
bodyPtrEnvBuiltinsLen externalReturnRawJoint oracleCallStepPtr rawLogPtrInst
reasonPrefixPtr entryChecksPassPtr bodyFullRawCallCallOrigin bodyPtrBytestringBuiltinsUintArithmetic
""".split())

ABORT_USERS = set("""
appendStorageStaticPtr augAssignFullScalarAbort bodyFullAbiDecodePath
bodyFullConvertBytesWordSuffix bodyFullSubscriptArrayCodeBounds
calldataBytesRejectOrigin calldataCountGuardRejectOrigin bodyFullExtract32Suffix
bodyFullAppendNestedFrames bodyFullConvertCastOrigin bodyFullConvertSignedClamp
""".split())

REACH_USERS = set("""
frameJointTransition lowerDloadPtrAllocTransport lowerDloadPtrJointNext
lowerDloadReachableDiscipline lowerDloadSafetyAdvance o1ContractSimplifyCfgSrcFrame
o1FrameLockstep reachableFnSim lowerDloadSafetyAllocation lowerDloadPtrExpansionNext
lowerDloadPtrTerminal ptrDisciplineAgree fmpStageCoverNormalize fmpStageCoverPointRetpc
fmpStageCoverPointAlloc fmpStageBlockSim concretizeLayoutStageSimulation
""".split())


def specialize(name: str, quantified: bool = False) -> str:
    instance = (
        f"Q.SPEC `F` {name}" if quantified else f"Q.INST [`retaint` |-> `F`] {name}"
    )
    return f"(SIMP_RULE (srw_ss()) [] ({instance}))"


def range_proofs(theory: str, source: str) -> str:
    if theory in EDGE_USERS:
        name = "straight_line_ptr_edge"
        source = re.sub(rf"(?<!`F`\] ){name}\b", specialize(name), source)
    if theory in ABORT_USERS:
        name = "run_inst_seq_abort_origin_ptr_uniform"
        instance = f"(Q.INST [`retaint` |-> `F`] {name})"
        source = re.sub(rf"(?<!`F`\] ){name}\b", instance, source)
    if theory in {"bodyFullBopWordAbort", "bodyPtrBopScalarOutcome"}:
        name = "run_inst_seq_origin_ptr_abort_lift"
        source = source.replace(f"drule_all {name}", f"drule_all (Q.INST [`retaint` |-> `F`] {name})")
    if theory in {"bodyFullRawCallFailure", "bodyFullExtendSlotsPayload"}:
        name = "ghost_step_non_invoke"
        source = re.sub(rf"(?<!`F`\] ){name}\b", specialize(name), source)
    if theory == "groupedSelectorStep":
        source = source.replace(
            "`w` |-> `v`, `iid` |-> `id'`, `bb` |-> `bb`] jnz_origin_ptr_path",
            "`w` |-> `v`, `iid` |-> `id'`, `bb` |-> `bb`, `retaint` |-> `F`] jnz_origin_ptr_path",
        )
    if theory == "bodyFullExtendBounds" and "REWRITE_RULE [mode_step_taint_false]" not in source:
        source = source.replace(
            "(Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_emit_op_path))",
            "(REWRITE_RULE [mode_step_taint_false]\n"
            "      (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_emit_op_path)))",
            1,
        )
    if theory in REACH_USERS:
        source = re.sub(
            r"(?<=irule )frame_reachable(?:_while)?_next\b|"
            r"(?<=metis_tac\[)frame_reachable_next\b",
            lambda match: specialize(match[0], quantified=True),
            source,
        )
    if theory == "concretizePtrHistoryObservation":
        source = source.replace(
            "metis_tac[cj 2 frame_reachable_rules]",
            f"metis_tac[{specialize('(cj 2 frame_reachable_rules)', quantified=True)}]",
        )
    if theory in {"bodyFullBopRestWordLoads", "fullStoreDense"}:
        source = source.replace("Pat `inst_seq_ptr F ", "Pat `inst_seq_ptr _ ")
    if theory == "createDallocaReachBound":
        source = source.replace("Pat `gas_origin_ptr_path F ", "Pat `gas_origin_ptr_path _ ")
    if theory == "lowerDloadSafetyTaintWidth":
        source = source.replace(
            "rpt strip_tac >> metis_tac[ld_step_taint_width]",
            "rpt strip_tac >> gvs[mode_step_taint_false] >> metis_tac[ld_step_taint_width]",
        )
    if theory == "decoderLoopHeaderCorePtr":
        source = source.replace(
            "(SPEC_ALL decoderNavigationPtrTheory.jnz_origin_ptr_path))",
            f"(SPEC_ALL {specialize('decoderNavigationPtrTheory.jnz_origin_ptr_path')}))",
        )
    if theory == "entryPrefixPtr":
        old = """  simp[GSYM mk_inst_def, ghost_step_non_invoke] >>
  gvs[MEM, mk_inst_def, is_terminator_def, update_var_def]"""
        replacement = """  `ghost_step F 0 ctx PG G tn (mk_inst id opc ops [out]) s =
    (step_prov PG G (mk_inst id opc ops [out]) (update_var out value s),
     step_taint (mk_inst id opc ops [out]) s (update_var out value s) tn)` by
    (qpat_assum `!fuel. step_inst fuel _ _ _ = _` (qspec_then `0` assume_tac) >>
     simp[Once ghost_step_def, mk_inst_def]) >>
  gvs[MEM, mk_inst_def, is_terminator_def, update_var_def]"""
        source = source.replace(old, replacement, 1)
    if theory == "bodyFullBopRestWordControl":
        for inst in ("a", "b"):
            old = f"  qpat_assum `step_taint {inst} "
            replacement = "  pure_rewrite_tac [mode_step_taint_false] >>\n" + old
            if replacement not in source:
                source = source.replace(old, replacement)
    return source


def range_targets(root: Path, stops: Path) -> list[str]:
    with stops.open(newline="") as handle:
        rows = csv.DictReader(handle, delimiter="\t")
        names = {
            row["theory"].removesuffix("Theory") + "Script.sml"
            for row in rows if row["class"] == "mode instantiation only"
        }
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*Script.sml"], cwd=root,
    ).decode().split("\0")
    paths = sorted(name for name in tracked if Path(name).name in names)
    if len(paths) != len(names):
        raise ValueError("range targets are missing or ambiguous")
    return paths


def matching_files(root: Path, relations: list[str]) -> set[str]:
    pattern = rf"(^|[^{IDENTIFIER}])({'|'.join(relations)})([^{IDENTIFIER}]|$)"
    grep = subprocess.run(
        ["git", "grep", "-zlE", pattern, "--", "*.sml"],
        cwd=root, stdout=subprocess.PIPE, check=False,
    )
    if grep.returncode not in (0, 1):
        grep.check_returncode()
    return set(filter(None, grep.stdout.decode().split("\0")))


def cone_targets(root: Path, plan: Path, relations: list[str]) -> list[str]:
    nodes = json.loads(plan.read_text())["nodes"]
    sources = {source["path"] for node in nodes for source in node["sources"]}
    return sorted(sources & matching_files(root, relations))


def main() -> None:
    global HOL
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worktree", type=Path)
    parser.add_argument("--range-stops", type=Path)
    parser.add_argument("--cone-plan", type=Path)
    parser.add_argument("--dry-run", action="store_true")
    arguments = parser.parse_args()
    root = arguments.worktree.resolve()
    proof_targets = (
        set(range_targets(root, arguments.range_stops))
        if arguments.range_stops is not None else set()
    )
    if arguments.cone_plan is not None:
        names = RELATIONS + RANGE_RELATIONS + DISCIPLINE_RELATIONS
        paths = cone_targets(root, arguments.cone_plan, names)
    elif arguments.range_stops is not None:
        names = RANGE_RELATIONS
        paths = sorted(proof_targets)
    else:
        names = RELATIONS
        paths = sorted(matching_files(root, names))
    relation_pattern = rf"(?<!{NAME})(?:{'|'.join(names)})(?!{NAME})"
    HOL = re.compile(HOL.pattern.replace(RELATION, relation_pattern), re.MULTILINE)

    application_count = 0
    inserted_count = 0
    proof_files = 0
    changed_files = 0
    for filename in filter(None, paths):
        path = root / filename
        source = path.read_bytes().decode()
        try:
            uses = applications(source, cone_modes=arguments.cone_plan is not None)
            missing = [use for use in uses if not use.explicit]
            result = rewrite(source, missing)
            checked = applications(result, cone_modes=arguments.cone_plan is not None)
            if len(checked) != len(uses) or any(not use.explicit for use in checked):
                raise ValueError("rewrite did not preserve and thread all applications")
        except ValueError as error:
            raise SystemExit(f"{filename}: {error}") from error
        if filename in proof_targets:
            repaired = range_proofs(path.stem.removesuffix("Script"), result)
            proof_files += repaired != result
            result = repaired
        if result != source:
            if not arguments.dry_run:
                path.write_bytes(result.encode())
            if arguments.cone_plan is not None:
                print(f"{filename}\t{len(missing)}")
                if arguments.dry_run:
                    for use in missing:
                        line = source.count("\n", 0, use.position) + 1
                        row_end = source.find("\n", use.position)
                        snippet = source[max(0, use.position - 40):row_end]
                        print(f"  {line}: {snippet!r}")
            changed_files += 1
            for use in missing:
                if use.spelling == "bool$F":
                    line = source.count("\n", 0, use.position) + 1
                    column = use.position - source.rfind("\n", 0, use.position)
                    print(f"{filename}:{line}:{column} bool$F")
        application_count += len(uses)
        inserted_count += len(missing)
    print(f"{application_count} applications, {inserted_count} insertions in {changed_files} files")
    if arguments.range_stops is not None:
        print(f"Mode specialization in {proof_files} proof files")


if __name__ == "__main__":
    main()
