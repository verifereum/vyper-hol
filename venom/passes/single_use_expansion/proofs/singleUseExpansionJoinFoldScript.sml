(* The fold and projection used by the PHI branch of function expansion. *)
Theory singleUseExpansionJoinFold
Ancestors
  singleUseExpansionDefs dfgDefs livenessDefs venomInst irSupply list
  rich_list finite_map venomFnInstsProofs

Definition sue_join_block_step_def:
  sue_join_block_step fn state bb =
    let instrs = bb.bb_instructions in
    let live = live_vars_at (liveness_analyze fn) bb.bb_label
                  (phi_prefix_length instrs) in
    FOLDL (sue_expand_join_inst_supply fn.fn_blocks (block_ir_inst_ids bb) live)
          state instrs
End

Definition sue_join_fold_def:
  sue_join_fold fn s =
    FOLDL (sue_join_block_step fn) (dfg_build_function fn,FEMPTY,s) fn.fn_blocks
End

Definition sue_join_segment_def:
  sue_join_segment edits inst =
    case FLOOKUP edits inst.inst_id of
      NONE => [inst]
    | SOME insts => insts
End

Theorem sue_expand_function_supply_join:
  ~EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
  sue_join_fold fn s = (g,edits,s') ==>
  sue_expand_function_supply s fn =
    (fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
      FLAT (MAP (sue_join_segment edits) bb.bb_instructions)) fn.fn_blocks,s')
Proof
  strip_tac >>
  simp[sue_expand_function_supply_def, GSYM sue_join_block_step_def,
       GSYM sue_join_segment_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp[GSYM sue_join_fold_def]
QED

(* Overwrite is by key, even when distinct source occurrences share that key. *)
Theorem sue_join_segment_update:
  sue_join_segment (edits |+ (id,segment)) inst =
    if inst.inst_id = id then segment else sue_join_segment edits inst
Proof
  Cases_on `inst.inst_id = id` >> simp[sue_join_segment_def, FLOOKUP_UPDATE] >>
  metis_tac[]
QED

(* In the PHI-edge write, term supplies the fallback, not the queried inst. *)
Theorem sue_join_segment_insert_before_last:
  sue_join_segment edits term = pre ++ [last] ==>
  sue_join_segment
    (edits |+ (term.inst_id, FRONT (sue_join_segment edits term) ++
                            [a; LAST (sue_join_segment edits term)])) inst =
    if inst.inst_id = term.inst_id then pre ++ [a;last]
    else sue_join_segment edits inst
Proof
  simp[sue_join_segment_update, FRONT_APPEND]
QED

Theorem sue_join_foldl_preserves:
  !P f xs a. P a /\ (!x st. MEM x xs /\ P st ==> P (f st x)) ==>
  P (FOLDL f a xs)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`P`, `f`, `f`, `xs`, `a`] mp_tac FOLDL_CONG_invariant >> simp[]
QED

Theorem sue_join_fold_preserves:
  P (dfg_build_function fn,FEMPTY,s) /\
  (!st i ids live. MEM i (fn_insts fn) /\ P st ==>
    P (sue_expand_join_inst_supply fn.fn_blocks ids live st i)) ==>
  P (sue_join_fold fn s)
Proof
  strip_tac >> simp[sue_join_fold_def] >>
  irule sue_join_foldl_preserves >> simp[] >>
  rpt strip_tac >> simp[sue_join_block_step_def] >>
  irule sue_join_foldl_preserves >> simp[] >>
  metis_tac[MEM_fn_insts]
QED

Theorem sue_join_project_fn_insts:
  fn_insts (fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    FLAT (MAP (sue_join_segment edits) bb.bb_instructions)) fn.fn_blocks) =
  FLAT (MAP (sue_join_segment edits) (fn_insts fn))
Proof
  simp[fn_insts_def] >> qspec_tac (`fn.fn_blocks`, `bbs`) >>
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND]
QED
