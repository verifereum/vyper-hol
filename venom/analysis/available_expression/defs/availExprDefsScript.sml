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
 *   avail_get_source, avail_empty, avail_meet_two, avail_meet_opt,
 *   avail_transfer_opt, avail_edge_transfer, avail_unwrap
 *)

Theory availExprDefs
Ancestors
  venomEffects dfgDefs cfgDefs dfAnalyzeDefs basePtrDefs

(* is_pseudo from venomInstTheory *)

(* ===== Expression Tree ===== *)

Datatype:
  avail_expr =
    ExprVar string
  | ExprLit bytes32
  | ExprLabel string
  | ExprOp opcode (avail_expr list)
  | ExprOrigin string avail_expr
End

(* Total order for canonical sorting *)
Definition expr_leq_def:
  (expr_leq (ExprVar v1) (ExprVar v2) = (v1 <= v2)) /\
  (expr_leq (ExprVar _) _ = T) /\
  (expr_leq (ExprLit _) (ExprVar _) = F) /\
  (expr_leq (ExprLit l1) (ExprLit l2) = (w2n l1 <= w2n l2)) /\
  (expr_leq (ExprLit _) (ExprLabel _) = T) /\
  (expr_leq (ExprLit _) (ExprOp _ _) = T) /\
  (expr_leq (ExprLabel _) (ExprVar _) = F) /\
  (expr_leq (ExprLabel _) (ExprLit _) = F) /\
  (expr_leq (ExprLabel s1) (ExprLabel s2) = (s1 <= s2)) /\
  (expr_leq (ExprLabel _) (ExprOp _ _) = T) /\
  (expr_leq (ExprLabel _) (ExprOrigin _ _) = T) /\
  (expr_leq (ExprLit _) (ExprOrigin _ _) = T) /\
  (expr_leq (ExprOp _ _) (ExprVar _) = F) /\
  (expr_leq (ExprOp _ _) (ExprLit _) = F) /\
  (expr_leq (ExprOp _ _) (ExprLabel _) = F) /\
  (expr_leq (ExprOp op1 args1) (ExprOp op2 args2) =
    if opcode2num op1 < opcode2num op2 then T
    else if opcode2num op1 > opcode2num op2 then F
    else expr_list_leq args1 args2) /\
  (expr_leq (ExprOp _ _) (ExprOrigin _ _) = T) /\
  (expr_leq (ExprOrigin v e) (ExprOrigin v' e') =
    if v = v' then expr_leq e e' else v <= v') /\
  (expr_leq (ExprOrigin _ _) _ = F) /\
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
  (canon_expr (ExprOrigin v e) = ExprOrigin v (canon_expr e)) /\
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
        else
          let e = mk_inst_expr dfg (v::visited) def_inst in
          if MEM def_inst.inst_opcode [ALLOCA; DALLOCA; BUMP] then
            ExprOrigin v e
          else e) /\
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
  (expr_effects (ExprOp op args) =
    (read_effects op UNION write_effects op) UNION
    BIGUNION (set (MAP expr_effects args))) /\
  (expr_effects (ExprOrigin _ e) = expr_effects e)
Termination
  WF_REL_TAC `measure avail_expr_size` >>
  rpt strip_tac >>
  Induct_on `args` >> rw[fetch "-" "avail_expr_size_def"] >>
  res_tac >> simp[]
End

(* Root-only effects: effects of the root opcode only.
   Matches Python's remove_effect which checks expr.opcode only.
   Makes ae an overapproximation — CSE uses operand identity (canon map)
   to filter false matches. *)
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

(* Remove expressions whose ROOT opcode conflicts with the given effects.
   Matches Python's remove_effect(effect) which only checks expr.opcode.
   This is an overapproximation — keeps expressions with affected
   sub-expressions. CSE's canon map + operand_ids check filters out
   false positives at lookup time. *)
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

(* A location write invalidates an expression when it may overlap a read
   or write of the expression's first source. *)
Definition avail_loc_conflict_def:
  avail_loc_conflict ctx inst (ae : avail_exprs) expr <=>
    root_effects expr <> empty_effects /\
    case FLOOKUP ae expr of
      SOME (src :: _) =>
        EXISTS (\(eff, sp).
          eff IN write_effects inst.inst_opcode /\
          let wloc = bp_get_write_location ctx.ac_dfg ctx.ac_bp inst sp in
          wloc.ml_size <> SOME 0 /\
          (may_overlap wloc
             (bp_get_read_location ctx.ac_dfg ctx.ac_bp src sp) \/
           may_overlap wloc
             (bp_get_write_location ctx.ac_dfg ctx.ac_bp src sp)))
          avail_loc_spaces
    | _ => F
End

Definition avail_remove_conflicts_def:
  avail_remove_conflicts ctx inst (ae : avail_exprs) =
    avail_remove_effect
      (DRESTRICT ae { expr | ~avail_loc_conflict ctx inst ae expr })
      (write_effects inst.inst_opcode DIFF avail_loc_effects)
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
    FUN_FMAP
      (λexpr.
        case (FLOOKUP a expr, FLOOKUP b expr) of
          (SOME insts_a, SOME insts_b) =>
            FILTER (λi. MEM i insts_b) insts_a
        | _ => [])
      (FDOM a INTER FDOM b)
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
    op = ALLOCA \/ op = DALLOCA \/ op = BUMP
End

Definition avail_transfer_inst_def:
  avail_transfer_inst ctx inst (ae : avail_exprs) =
    if is_pseudo inst.inst_opcode ∨
       inst.inst_opcode = ASSIGN ∨
       is_terminator inst.inst_opcode then ae
    else if LENGTH inst.inst_outputs > 1 then
      (* No expression for multi-output instructions, but their writes
         still invalidate available expressions *)
      avail_remove_conflicts ctx inst ae
    else
      let expr = mk_expr ctx.ac_dfg inst in
      let ae' = avail_remove_conflicts ctx inst ae in
      if avail_nonidempotent inst.inst_opcode then ae'
      else if avail_self_conflict ctx inst then ae'
      else avail_add ae' expr inst
End

(* ===== Option-wrapped lattice for df_analyze ===== *)

(* Meet with option wrapping: NONE = top (all expressions available).
   FOLDL avail_meet_opt NONE [...] gives the intersection of non-NONE values.
   This is needed because avail_meet_two has no finite identity element. *)
Definition avail_meet_opt_def:
  avail_meet_opt NONE x = x ∧
  avail_meet_opt x NONE = x ∧
  avail_meet_opt (SOME a) (SOME b) = SOME (avail_meet_two a b)
End

(* Per-instruction transfer wrapped for option lattice.
   NONE (top = unprocessed) → SOME (transfer starting from empty).
   SOME ae → SOME (transfer ae). *)
Definition avail_transfer_opt_def:
  avail_transfer_opt (ctx : avail_ctx) (inst : instruction)
                     (ae_opt : avail_exprs option) =
    case ae_opt of
      NONE => SOME (avail_transfer_inst ctx inst avail_empty)
    | SOME ae => SOME (avail_transfer_inst ctx inst ae)
End

(* Edge transfer: identity (no edge-specific handling). *)
Definition avail_edge_transfer_def:
  avail_edge_transfer (ctx : avail_ctx) (src : string) (dst : string)
                      (ae_opt : avail_exprs option) = ae_opt
End

(* ===== Top-level analysis via df_analyze ===== *)

(* The worklist starts at entry and allows repeats.
   A missing predecessor contributes the empty expression table. *)
Definition avail_analyze_def:
  avail_analyze fn =
    let ctx = <| ac_dfg := dfg_build_function fn;
                 ac_bp := bp_analyze (cfg_analyze fn) fn |> in
    let iteration = <| di_missing_neighbor := SOME (SOME avail_empty);
                       di_overwrite := T;
                       di_entry_only := T |> in
    df_analyze_with iteration Forward NONE avail_meet_opt avail_transfer_opt
      avail_edge_transfer ctx NONE fn
End

(* ===== Query API ===== *)

(* Unwrap option lattice value to avail_exprs. *)
Definition avail_unwrap_def:
  avail_unwrap NONE = avail_empty ∧
  avail_unwrap (SOME ae) = ae
End

(* Available expressions at block exit = boundary value. *)
Definition ae_lookup_bb_out_def:
  ae_lookup_bb_out fn lbl =
    avail_unwrap (df_boundary NONE (avail_analyze fn) lbl)
End

(* Available expressions before instruction idx in block lbl. *)
Definition ae_lookup_inst_def:
  ae_lookup_inst fn lbl idx =
    avail_unwrap (df_at NONE (avail_analyze fn) lbl idx)
End

(* Query: find a prior instruction computing the same expression.
   dfg needed to compute mk_expr for the queried instruction. *)
Definition avail_get_expression_def:
  avail_get_expression fn lbl idx inst =
    let dfg = dfg_build_function fn in
    let expr = mk_expr dfg inst in
    let ae = ae_lookup_inst fn lbl idx in
    case avail_get_source ae expr of
      NONE => NONE
    | SOME src =>
        if src.inst_id = inst.inst_id then NONE
        else SOME (expr, src)
End
