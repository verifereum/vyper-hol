(*
 * Generic Dataflow Analysis — Definitions
 *
 * Parameterized dataflow framework: provide lattice + transfer + direction,
 * get per-instruction analysis results via worklist iteration.
 *
 * TOP-LEVEL:
 *   df_analyze         — run analysis on a function
 *   df_analyze_fuel    — bounded analysis for evaluator use
 *   df_at              — query lattice value at instruction point
 *   df_boundary        — query boundary value (exit for forward, entry for backward)
 *   df_fold_block      — fold transfer across block instructions
 *   df_process_block   — process one block: meet predecessors, fold transfer
 *
 * Helper:
 *   direction          — Forward | Backward
 *   df_state           — per-instruction + per-block boundary lattice values
 *   init_df_state      — initialize all blocks to bottom
 *)

Theory dfAnalyzeDefs
Ancestors
  worklistDefs cfgDefs venomInst

(* ===== Direction ===== *)

Datatype:
  direction = Forward | Backward
End

Datatype:
  df_iteration = <|
    di_missing_neighbor : 'a option;
    di_overwrite : bool;
    di_entry_only : bool
  |>
End

Definition df_accumulating_iteration_def:
  df_accumulating_iteration = <|
    di_missing_neighbor := NONE;
    di_overwrite := F;
    di_entry_only := F
  |>
End

(* ===== Analysis state ===== *)

(* Per-instruction lattice values + per-block boundary values.
   boundary: block_label → lattice value at block exit (forward) or entry (backward).
     This is the fold output: the value produced by folding transfer through
     all instructions. Neighbors read this value for inter-block dataflow.
   inst: (block_label, inst_idx) → lattice value BEFORE that instruction.
     For both forward and backward, df_at(lbl, idx) = value just before
     executing instruction idx. df_at(lbl, n) where n = LENGTH instrs
     gives the exit value (after the last instruction). *)
Datatype:
  df_state = <|
    ds_inst : (string # num, 'a) fmap;
    ds_boundary : (string, 'a) fmap
  |>
End

(* ===== Query API ===== *)

(* Lattice value BEFORE instruction idx in block lbl.
   For idx = LENGTH instrs, returns the exit value (after last instruction).
   Returns bottom if not computed (block not yet processed). *)
Theorem df_flookup_funion:
  FLOOKUP (FUNION left right) key =
    case FLOOKUP left key of
      NONE => FLOOKUP right key
    | SOME value => SOME value
Proof
  simp[finite_mapTheory.FLOOKUP_FUNION] >>
  CASE_TAC >> gvs[finite_mapTheory.FLOOKUP_DEF]
QED

Definition df_at_def:
  df_at (bottom : 'a) (st : 'a df_state) lbl idx =
    case FLOOKUP st.ds_inst (lbl, idx) of
      NONE => bottom
    | SOME v => v
End

Theorem df_at_funion_compute[compute]:
  df_at bottom
    <| ds_inst := FUNION left right; ds_boundary := boundary |> lbl idx =
  case FLOOKUP left (lbl,idx) of
    NONE => df_at bottom
      <| ds_inst := right; ds_boundary := boundary |> lbl idx
  | SOME value => value
Proof
  simp[df_at_def, df_flookup_funion] >> CASE_TAC >> simp[]
QED

(* Boundary value for a block: exit (forward) or entry (backward).
   Returns bottom if not computed. *)
Definition df_boundary_def:
  df_boundary (bottom : 'a) (st : 'a df_state) lbl =
    case FLOOKUP st.ds_boundary lbl of
      NONE => bottom
    | SOME v => v
End

(* ===== Fold transfer across instructions ===== *)

(* Fold transfer forward (index 0..n-1), storing each intermediate value.
   val_before_i is stored at index i; transfer produces val_before_(i+1).
   At the end, the exit value (after last instruction) is stored at index n.
   Returns (final_val, inst_map). *)
Definition df_fold_forward_def:
  df_fold_forward transfer lbl [] (idx : num) acc inst_map =
    (acc, inst_map |+ ((lbl, idx), acc)) ∧
  df_fold_forward transfer lbl (inst::rest) idx acc inst_map =
    let inst_map' = inst_map |+ ((lbl, idx), acc) in
    let acc' = transfer inst acc in
    df_fold_forward transfer lbl rest (idx + 1) acc' inst_map'
End

(* Fold transfer backward (index n-1..0), storing each intermediate value.
   val_after_i is input; transfer produces val_before_i stored at index i.
   At the end, the exit value (after last instruction) is stored at index n.
   Returns (final_val, inst_map). *)
Definition df_fold_backward_def:
  df_fold_backward transfer lbl [] (idx : num) acc inst_map =
    (acc, inst_map |+ ((lbl, idx), acc)) ∧
  df_fold_backward transfer lbl (inst::rest) idx acc inst_map =
    let (acc', inst_map') =
      df_fold_backward transfer lbl rest (idx + 1) acc inst_map in
    let val_before = transfer inst acc' in
    (val_before, inst_map' |+ ((lbl, idx), val_before))
End

(* Direction-dispatched fold *)
Definition df_fold_block_def:
  df_fold_block dir transfer lbl instrs init_val =
    case dir of
      Forward =>
        df_fold_forward transfer lbl instrs 0 init_val FEMPTY
    | Backward =>
        df_fold_backward transfer lbl instrs 0 init_val FEMPTY
End

(* ===== Per-block processing ===== *)

(* Clients with unvisited boundaries marked by bottom can supply a
   different input for those edges and for blocks without neighbors. *)
Definition df_joined_val_with_def:
  df_joined_val_with iteration dir bottom join edge_transfer ctx entry_val
                     cfg (st : 'a df_state) lbl =
    let neighbors =
      (case dir of
         Forward => cfg_preds_of cfg lbl
       | Backward => cfg_succs_of cfg lbl) in
    let edge_vals = MAP (λnbr.
          let value = df_boundary bottom st nbr in
          case iteration.di_missing_neighbor of
            NONE => edge_transfer ctx nbr lbl value
          | SOME missing =>
              if value = bottom then missing
              else edge_transfer ctx nbr lbl value) neighbors in
    let base =
      (case edge_vals of [] => bottom | _ => FOLDL join bottom edge_vals) in
    let input =
      if NULL neighbors then
        (case iteration.di_missing_neighbor of
           NONE => base
         | SOME missing => missing)
      else base in
    case entry_val of
      NONE => input
    | SOME (ev_lbl, v) => if lbl = ev_lbl then join v base else input
End

Definition df_joined_val_def:
  df_joined_val dir bottom join edge_transfer ctx entry_val cfg st lbl =
    df_joined_val_with df_accumulating_iteration dir bottom join
      edge_transfer ctx entry_val cfg st lbl
End

Definition df_process_block_with_def:
  df_process_block_with iteration dir bottom join transfer edge_transfer
                        ctx entry_val cfg bbs lbl (st : 'a df_state) =
    let joined = df_joined_val_with iteration dir bottom join edge_transfer
                                   ctx entry_val cfg st lbl in
    let instrs =
      (case lookup_block lbl bbs of
         NONE => []
       | SOME bb => bb.bb_instructions) in
    let (final_val, inst_map) =
      df_fold_block dir (transfer ctx) lbl instrs joined in
    let old_boundary = df_boundary bottom st lbl in
    let new_boundary =
      if iteration.di_overwrite then final_val else join old_boundary final_val in
    if new_boundary = old_boundary then st
    else st with ds_boundary := st.ds_boundary |+ (lbl, new_boundary)
End

Definition df_process_block_def:
  df_process_block dir bottom join transfer edge_transfer
                   ctx entry_val cfg bbs lbl st =
    df_process_block_with df_accumulating_iteration dir bottom join transfer
      edge_transfer ctx entry_val cfg bbs lbl st
End

(* ===== Initialization ===== *)

Definition init_df_state_def:
  init_df_state (bottom : 'a) (lbls : string list) : 'a df_state =
    <| ds_inst := FEMPTY;
       ds_boundary :=
         FOLDL (λm lbl. m |+ (lbl, bottom)) FEMPTY lbls |>
End

(* ===== Inst population ===== *)

(* After boundary fixpoint, populate ds_inst by folding each block once.
   The fold uses the stable boundaries, producing deterministic inst_maps. *)
Definition df_populate_inst_with_def:
  df_populate_inst_with iteration dir bottom join transfer edge_transfer
                        ctx entry_val cfg bbs lbls (st : 'a df_state) =
    FOLDL (λst' lbl.
      let joined = df_joined_val_with iteration dir bottom join edge_transfer
                                     ctx entry_val cfg st lbl in
      let instrs =
        (case lookup_block lbl bbs of
           NONE => []
         | SOME bb => bb.bb_instructions) in
      let (final_val, inst_map) =
        df_fold_block dir (transfer ctx) lbl instrs joined in
      st' with ds_inst := FUNION inst_map st'.ds_inst
    ) st lbls
End

Definition df_populate_inst_def:
  df_populate_inst dir bottom join transfer edge_transfer
                   ctx entry_val cfg bbs lbls st =
    df_populate_inst_with df_accumulating_iteration dir bottom join transfer
      edge_transfer ctx entry_val cfg bbs lbls st
End

(* ===== Top-level analysis ===== *)

(* The entry seed goes through df_joined_val_with, independent of the
   worklist start and the initial block outputs. *)
Definition df_analyze_with_def:
  df_analyze_with iteration dir bottom join transfer edge_transfer
                  ctx entry_val fn =
    let cfg = cfg_analyze fn in
    let bbs = fn.fn_blocks in
    let lbls = MAP (λbb. bb.bb_label) bbs in
    let st0 = init_df_state bottom lbls in
    let process =
      df_process_block_with iteration dir bottom join transfer edge_transfer
                            ctx entry_val cfg bbs in
    let changed =
      (λlbl old new. df_boundary bottom new lbl <> df_boundary bottom old lbl) in
    let deps =
      (case dir of
         Forward => cfg_succs_of cfg
       | Backward => cfg_preds_of cfg) in
    let wl0 =
      if iteration.di_entry_only then
        (case fn_entry_label fn of NONE => [] | SOME lbl => [lbl])
      else
        (case dir of
           Forward => cfg.cfg_dfs_pre
         | Backward => cfg.cfg_dfs_post) in
    let boundary_result = SND (wl_iterate changed process deps wl0 st0) in
    df_populate_inst_with iteration dir bottom join transfer edge_transfer
                          ctx entry_val cfg bbs lbls boundary_result
End

Definition df_analyze_def:
  df_analyze dir bottom join transfer edge_transfer ctx entry_val fn =
    df_analyze_with df_accumulating_iteration dir bottom join transfer
      edge_transfer ctx entry_val fn
End

Definition df_analyze_fuel_def:
  df_analyze_fuel fuel dir bottom join transfer edge_transfer ctx
                  entry_val fn =
    let cfg = cfg_analyze fn in
    let bbs = fn.fn_blocks in
    let lbls = MAP (λbb. bb.bb_label) bbs in
    let st0 = init_df_state bottom lbls in
    let process =
      df_process_block dir bottom join transfer edge_transfer
                       ctx entry_val cfg bbs in
    let changed =
      (λlbl old new. df_boundary bottom new lbl <> df_boundary bottom old lbl) in
    let deps =
      (case dir of
         Forward => cfg_succs_of cfg
       | Backward => cfg_preds_of cfg) in
    let wl0 =
      (case dir of
         Forward => cfg.cfg_dfs_pre
       | Backward => cfg.cfg_dfs_post) in
    let boundary_result =
      SND (wl_iterate_fuel fuel changed process deps wl0 st0) in
    df_populate_inst dir bottom join transfer edge_transfer
                     ctx entry_val cfg bbs lbls boundary_result
End
