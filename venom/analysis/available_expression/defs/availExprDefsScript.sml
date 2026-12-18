(*
 * Available Expression Analysis — Definitions
 *
 * Ports vyper/venom/analysis/available_expression.py to HOL4.
 *
 * TOP-LEVEL:
 *   avail_expr, avail_ctx, canon_expr, mk_expr, avail_exprs,
 *   avail_transfer_inst, avail_analyze, avail_get_expression,
 *   ae_lookup_inst, ae_lookup_bb_out
 *
 * Helper:
 *   expr_leq, mk_operand_expr, mk_inst_expr,
 *   expr_effects, root_effects, avail_nonidempotent,
 *   avail_remove_effect, avail_add,
 *   avail_loc_spaces, avail_loc_effects, avail_loc_conflict,
 *   avail_remove_conflicts, avail_self_conflict,
 *   avail_get_source, avail_empty, avail_meet_two, avail_block_input,
 *   avail_process_block, avail_output_changed
 *)

Theory availExprDefs
Ancestors
  venomEffects dfgDefs cfgDefs dfAnalyzeDefs basePtrDefs dfAnalyzeOptDefs

(* is_pseudo from venomInstTheory *)

(* ===== Expression Tree ===== *)

Datatype:
  avail_expr =
    ExprVar string
  | ExprLit bytes32
  | ExprLabel string
  | ExprOp opcode (avail_expr list)
  | ExprRef num
End

(* Total order for canonical sorting *)
Definition expr_leq_def:
  (expr_leq (ExprVar v1) (ExprVar v2) = (v1 <= v2)) /\
  (expr_leq (ExprVar _) _ = T) /\
  (expr_leq (ExprLit _) (ExprVar _) = F) /\
  (expr_leq (ExprLit l1) (ExprLit l2) = (w2n l1 <= w2n l2)) /\
  (expr_leq (ExprLit _) (ExprLabel _) = T) /\
  (expr_leq (ExprLit _) (ExprOp _ _) = T) /\
  (expr_leq (ExprLit _) (ExprRef _) = T) /\
  (expr_leq (ExprLabel _) (ExprVar _) = F) /\
  (expr_leq (ExprLabel _) (ExprLit _) = F) /\
  (expr_leq (ExprLabel s1) (ExprLabel s2) = (s1 <= s2)) /\
  (expr_leq (ExprLabel _) (ExprOp _ _) = T) /\
  (expr_leq (ExprLabel _) (ExprRef _) = T) /\
  (expr_leq (ExprOp _ _) (ExprVar _) = F) /\
  (expr_leq (ExprOp _ _) (ExprLit _) = F) /\
  (expr_leq (ExprOp _ _) (ExprLabel _) = F) /\
  (expr_leq (ExprOp op1 args1) (ExprOp op2 args2) =
    if opcode2num op1 < opcode2num op2 then T
    else if opcode2num op1 > opcode2num op2 then F
    else expr_list_leq args1 args2) /\
  (expr_leq (ExprOp _ _) (ExprRef _) = T) /\
  (expr_leq (ExprRef n1) (ExprRef n2) = (n1 <= n2)) /\
  (expr_leq (ExprRef _) _ = F) /\
  (expr_list_leq [] _ = T) /\
  (expr_list_leq _ [] = F) /\
  (expr_list_leq (e1::es1) (e2::es2) =
    if e1 = e2 then expr_list_leq es1 es2
    else expr_leq e1 e2)
End

(* Canonical form: sort operands for commutative ops *)
Definition canon_expr_def:
  (canon_expr (ExprOp op args) =
    let args' = MAP canon_expr args in
    if is_commutative op then ExprOp op (QSORT expr_leq args')
    else ExprOp op args') /\
  (canon_expr e = e)
Termination
  WF_REL_TAC `measure avail_expr_size` >>
  rpt strip_tac >>
  Induct_on `args` >> rw[fetch "-" "avail_expr_size_def"] >>
  res_tac >> simp[]
End

(* ===== Build Expression from Instruction + DFG ===== *)

(* Recursion through DFG is bounded by instruction count (SSA: each var
 * has one def, PHI breaks cycles). visited set tracks seen variables. *)
Definition mk_operand_expr_def:
  (mk_operand_expr dfg visited (Lit v) = ExprLit v) /\
  (mk_operand_expr dfg visited (Label l) = ExprLabel l) /\
  (mk_operand_expr dfg visited (Var v) =
    if MEM v visited then ExprVar v
    else case dfg_get_def dfg v of
      NONE => ExprVar v
    | SOME def_inst =>
        if is_pseudo def_inst.inst_opcode then ExprVar v
        else if def_inst.inst_opcode = ASSIGN then
          (case def_inst.inst_operands of
            [src] => mk_operand_expr dfg (v::visited) src
          | _ => ExprVar v)
        else if LENGTH def_inst.inst_outputs > 1 then ExprVar v
        else mk_inst_expr dfg (v::visited) def_inst) /\
  (mk_inst_expr dfg visited inst =
    let args = MAP (mk_operand_expr dfg visited) inst.inst_operands in
    canon_expr (ExprOp inst.inst_opcode args))
Termination
  WF_REL_TAC `measure (λx. case x of
    INL (dfg, visited, op) =>
      CARD (FDOM dfg.dfg_defs DIFF set visited) * 2 + 1
  | INR (dfg, visited, inst) =>
      CARD (FDOM dfg.dfg_defs DIFF set visited) * 2 + 2)` >>
  rpt strip_tac >> (
    `v IN FDOM dfg.dfg_defs` by
      fs[dfgDefsTheory.dfg_get_def_def, finite_mapTheory.FLOOKUP_DEF] >>
    `CARD (FDOM dfg.dfg_defs DIFF set (v::visited)) <
     CARD (FDOM dfg.dfg_defs DIFF set visited)` by (
      irule pred_setTheory.CARD_PSUBSET >>
      conj_tac >- simp[pred_setTheory.FINITE_DIFF, finite_mapTheory.FDOM_FINITE] >>
      simp[pred_setTheory.PSUBSET_DEF] >>
      conj_tac
      >- (simp[pred_setTheory.SUBSET_DEF, pred_setTheory.IN_DIFF] >> metis_tac[])
      >- (simp[pred_setTheory.EXTENSION, pred_setTheory.IN_DIFF] >>
          qexists_tac `v` >> simp[])) >>
    decide_tac)
End

Definition mk_expr_def:
  mk_expr dfg inst = mk_inst_expr dfg [] inst
End

(* ===== Expression Effects ===== *)

(* Recursive effects: includes all sub-expression effects.
   Kept for correctness proofs, but NOT used for ae removal. *)
Definition expr_effects_def:
  (expr_effects (ExprVar _) = empty_effects) /\
  (expr_effects (ExprLit _) = empty_effects) /\
  (expr_effects (ExprLabel _) = empty_effects) /\
  (expr_effects (ExprRef _) = empty_effects) /\
  (expr_effects (ExprOp op args) =
    (read_effects op UNION write_effects op) UNION
    BIGUNION (set (MAP expr_effects args)))
Termination
  WF_REL_TAC `measure avail_expr_size` >>
  rpt strip_tac >>
  Induct_on `args` >> rw[fetch "-" "avail_expr_size_def"] >>
  res_tac >> simp[]
End

(* Read and write effects of the root opcode. *)
Definition root_effects_def:
  (root_effects (ExprOp op _) = read_effects op UNION write_effects op) /\
  (root_effects _ = empty_effects)
End

(* ===== Available Expression Lattice ===== *)

Type avail_exprs = ``:(avail_expr, instruction list) fmap``

Definition avail_empty_def:
  avail_empty : avail_exprs = FEMPTY
End

Definition avail_add_def:
  avail_add (ae : avail_exprs) expr inst =
    case FLOOKUP ae expr of
      NONE => ae |+ (expr, [inst])
    | SOME insts => ae |+ (expr, insts ++ [inst])
End

(* Remove expressions whose root effects overlap the given effects. *)
Definition avail_remove_effect_def:
  avail_remove_effect (ae : avail_exprs) (eff : effects) =
    if eff = empty_effects then ae
    else DRESTRICT ae
      { expr | expr IN FDOM ae /\
               DISJOINT (root_effects expr) eff }
End

Definition avail_loc_spaces_def:
  avail_loc_spaces =
    [(Eff_MEMORY, AddrSp_Memory); (Eff_STORAGE, AddrSp_Storage);
     (Eff_TRANSIENT, AddrSp_Transient)]
End

Definition avail_loc_effects_def:
  avail_loc_effects = {Eff_MEMORY; Eff_STORAGE; Eff_TRANSIENT}
End

Datatype:
  avail_ctx = <| ac_dfg : dfg_analysis; ac_bp : bp_result |>
End

(* A location write invalidates each source whose read or write may overlap.
   A structural expression can have sources at different locations. *)
Definition avail_loc_conflict_def:
  avail_loc_conflict ctx inst src <=>
    EXISTS (\(eff, sp).
      eff IN write_effects inst.inst_opcode /\
      let wloc = bp_get_write_location ctx.ac_dfg ctx.ac_bp inst sp in
      wloc.ml_size <> SOME 0 /\
      (may_overlap wloc
         (bp_get_read_location ctx.ac_dfg ctx.ac_bp src sp) \/
       may_overlap wloc
         (bp_get_write_location ctx.ac_dfg ctx.ac_bp src sp)))
      avail_loc_spaces
End

Definition avail_remove_conflicts_def:
  avail_remove_conflicts ctx inst (ae : avail_exprs) =
    let writes = write_effects inst.inst_opcode in
    let ae' =
      if DISJOINT writes avail_loc_effects then ae
      else
        DRESTRICT ae {expr | root_effects expr = empty_effects \/
                             (case FLOOKUP ae expr of
                                SOME (src :: _) => ~avail_loc_conflict ctx inst src
                              | _ => T)}
    in
    avail_remove_effect ae' (writes DIFF avail_loc_effects)
End

Definition avail_self_conflict_def:
  avail_self_conflict ctx inst <=>
    let both = read_effects inst.inst_opcode INTER
               write_effects inst.inst_opcode in
    (both DIFF avail_loc_effects) <> empty_effects \/
    EXISTS (\(eff, sp).
      eff IN both /\
      may_overlap (bp_get_write_location ctx.ac_dfg ctx.ac_bp inst sp)
                  (bp_get_read_location ctx.ac_dfg ctx.ac_bp inst sp))
      avail_loc_spaces
End

Definition avail_meet_two_def:
  avail_meet_two (a : avail_exprs) (b : avail_exprs) =
    let common =
      FMAP_MAP2 (λ(expr, srcs).
        case FLOOKUP b expr of
          NONE => []
        | SOME others => FILTER (λi. MEM i others) srcs)
        (DRESTRICT a (FDOM b)) in
    DRESTRICT common {expr | FLOOKUP common expr <> SOME []}
End

Definition avail_get_source_def:
  avail_get_source (ae : avail_exprs) expr =
    case FLOOKUP ae expr of
      NONE => NONE
    | SOME [] => NONE
    | SOME (inst :: _) => SOME inst
End

(* ===== Transfer Function ===== *)

(* Matches Python available_expression.py NONIDEMPOTENT_INSTRUCTIONS:
   opcodes writing LOG/BALANCE/EXTCODE/FMP plus STATICCALL, GAS and ALLOCA.
   (Terminators such as SELFDESTRUCT are already excluded by is_terminator.) *)
Definition avail_nonidempotent_def:
  avail_nonidempotent op <=>
    is_nonidempotent op \/ op = GAS \/ op = SETFMP \/
    op = ALLOCA \/ op = DALLOCA \/ op = BUMP \/ op = MEMTOP
End

Type canon_map = ``:(num, num) fmap``

Definition operand_producer_def:
  operand_producer (dfg : dfg_analysis) visited (Var v) =
    (if v IN visited then NONE
     else case FLOOKUP dfg.dfg_defs v of
       NONE => NONE
     | SOME inst =>
         if inst.inst_opcode = ASSIGN then
           (case inst.inst_operands of
              [op] => operand_producer dfg (v INSERT visited) op
            | _ => SOME inst.inst_id)
         else SOME inst.inst_id) /\
  operand_producer dfg visited (Lit _) = NONE /\
  operand_producer dfg visited (Label _) = NONE
Termination
  WF_REL_TAC `measure (λ(dfg, visited, op).
    CARD (FDOM dfg.dfg_defs DIFF visited))` >>
  rw[] >>
  irule pred_setTheory.CARD_PSUBSET >> conj_tac
  >- simp[pred_setTheory.FINITE_DIFF, finite_mapTheory.FDOM_FINITE]
  >> simp[pred_setTheory.PSUBSET_DEF, pred_setTheory.SUBSET_DEF,
          pred_setTheory.EXTENSION]
  >> qexists_tac `v` >> fs[finite_mapTheory.FLOOKUP_DEF]
End

Definition canonical_id_def:
  canonical_id (canon : canon_map) id =
    case FLOOKUP canon id of
      SOME rep => rep
    | NONE => id
End

Definition avail_operand_key_def:
  avail_operand_key dfg (reps : canon_map) op =
    case (mk_operand_expr dfg [] op, operand_producer dfg {} op) of
      (ExprOp _ _, SOME id) => ExprRef (canonical_id reps id)
    | (e, _) => e
End

Definition avail_key_def:
  avail_key dfg reps inst =
    canon_expr (ExprOp inst.inst_opcode
                  (MAP (avail_operand_key dfg reps) inst.inst_operands))
End

Datatype:
  avail_state = <| as_exprs : avail_exprs; as_reps : canon_map |>
End

Definition avail_init_def:
  avail_init = <| as_exprs := avail_empty; as_reps := FEMPTY |>
End

Datatype:
  avail_work_state = <|
    aw_inputs : string |-> avail_exprs;
    aw_outputs : string |-> avail_exprs;
    aw_snapshots : num |-> avail_state;
    aw_reps : canon_map;
    aw_keys : num |-> avail_expr;
    aw_next : num
  |>
End

Definition avail_transfer_inst_def:
  avail_transfer_inst ctx (ae, st : avail_work_state) inst =
    if is_pseudo inst.inst_opcode ∨
       inst.inst_opcode = ASSIGN ∨
       is_terminator inst.inst_opcode then (ae, st)
    else if LENGTH inst.inst_outputs > 1 then
      (* No expression for multi-output instructions, but their writes
         still invalidate available expressions *)
      (avail_remove_conflicts ctx inst ae, st)
    else
      let key = avail_key ctx.ac_dfg st.aw_reps inst in
      let existing = OPTION_BIND (avail_get_source ae key)
        (λsrc. OPTION_BIND (FLOOKUP st.aw_reps src.inst_id)
          (λtoken. OPTION_MAP ($, token) (FLOOKUP st.aw_keys token))) in
      let (rep, rep_key, keys, next) =
        case existing of
          NONE => (st.aw_next, key, st.aw_keys |+ (st.aw_next, key), SUC st.aw_next)
        | SOME (token, rep_key) => (token, rep_key, st.aw_keys, st.aw_next) in
      let snapshot = <| as_exprs := ae; as_reps := st.aw_reps |> in
      let ae' = avail_remove_conflicts ctx inst ae in
      let ae'' =
        if avail_nonidempotent inst.inst_opcode ∨ avail_self_conflict ctx inst
        then ae'
        else avail_add ae' rep_key inst in
      (ae'', st with <|
        aw_snapshots := st.aw_snapshots |+ (inst.inst_id, snapshot);
        aw_reps := st.aw_reps |+ (inst.inst_id, rep);
        aw_keys := keys;
        aw_next := next |>)
End

Definition avail_block_output_def:
  avail_block_output st lbl =
    case FLOOKUP st.aw_outputs lbl of
      NONE => avail_empty
    | SOME out => out
End

Definition avail_block_input_def:
  avail_block_input cfg entry (st : avail_work_state) lbl =
    if entry = SOME lbl then avail_empty
    else
      let outs = MAP (avail_block_output st) (cfg_preds_of cfg lbl) in
      case outs of
        [] => avail_empty
      | a :: rest => FOLDL avail_meet_two a rest
End

Definition avail_process_block_def:
  avail_process_block ctx cfg entry bbs lbl st =
    let input = avail_block_input cfg entry st lbl in
    if (case FLOOKUP st.aw_inputs lbl of
          NONE => F
        | SOME previous => previous = input)
    then st
    else
      case lookup_block lbl bbs of
        NONE => st
      | SOME bb =>
          let (out, st') = FOLDL (avail_transfer_inst ctx) (input, st)
                                bb.bb_instructions in
          st' with <| aw_inputs := st'.aw_inputs |+ (lbl, input);
                       aw_outputs := st'.aw_outputs |+ (lbl, out) |>
End

Definition avail_output_changed_def:
  avail_output_changed lbl old new <=>
    case (FLOOKUP old.aw_outputs lbl, FLOOKUP new.aw_outputs lbl) of
      (SOME old_table, SOME new_table) => old_table <> new_table
    | (NONE, NONE) => F
    | _ => T
End

Definition avail_analyze_def:
  avail_analyze fn =
    let cfg = cfg_analyze fn in
    let entry = fn_entry_label fn in
    let ctx = <| ac_dfg := dfg_build_function fn;
                 ac_bp := bp_analyze cfg fn |> in
    (* Fallback producer IDs are in the function and below the first token. *)
    let next = SUC (FOLDL (λn inst. MAX n inst.inst_id) 0
                     (FLAT (MAP (λbb. bb.bb_instructions) fn.fn_blocks))) in
    let initial = <| aw_inputs := FEMPTY; aw_outputs := FEMPTY;
                     aw_snapshots := FEMPTY; aw_reps := FEMPTY;
                     aw_keys := FEMPTY; aw_next := next |> in
    OPTION_MAP SND
      (wl_iterate_opt avail_output_changed
        (avail_process_block ctx cfg entry fn.fn_blocks) (cfg_succs_of cfg)
        (case entry of NONE => [] | SOME lbl => [lbl]) initial)
End

Definition avail_unwrap_def:
  avail_unwrap NONE = avail_init ∧
  avail_unwrap (SOME st) = st
End

Definition ae_lookup_bb_out_def:
  ae_lookup_bb_out fn lbl =
    case avail_analyze fn of
      NONE => avail_empty
    | SOME result => avail_block_output result lbl
End

Definition ae_lookup_inst_def:
  ae_lookup_inst fn lbl idx =
    avail_unwrap
      (OPTION_BIND (lookup_block lbl fn.fn_blocks) (λbb.
         OPTION_BIND (get_instruction bb idx) (λinst.
           OPTION_BIND (avail_analyze fn) (λresult.
             FLOOKUP result.aw_snapshots inst.inst_id))))
End

Definition avail_result_key_def:
  avail_result_key result inst =
    OPTION_BIND (FLOOKUP result.aw_reps inst.inst_id) (FLOOKUP result.aw_keys)
End

Definition avail_get_expression_def:
  avail_get_expression fn lbl idx inst =
    OPTION_BIND (avail_analyze fn) (λresult.
      OPTION_BIND (lookup_block lbl fn.fn_blocks) (λbb.
        OPTION_BIND (get_instruction bb idx) (λat_idx.
          OPTION_BIND (FLOOKUP result.aw_snapshots at_idx.inst_id) (λst.
            OPTION_BIND (avail_result_key result inst) (λkey.
              OPTION_BIND (avail_get_source st.as_exprs key) (λsrc.
                if src.inst_id = inst.inst_id then NONE
                else SOME (key, src)))))))
End
