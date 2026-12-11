Theory fmpRestoreErase
Ancestors
  fmpReclaimDefs fmpRestoreCheck venomInst dfAnalyzeDefs list rich_list

(* Reclaim analysis runs on the function with all restore points omitted. *)
Definition strip_dalloca_restores_def:
  strip_dalloca_restores fn =
    fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) fn.fn_blocks
End

Definition strip_ctx_dalloca_restores_def:
  strip_ctx_dalloca_restores ctx =
    ctx with ctx_functions := MAP strip_dalloca_restores ctx.ctx_functions
End

Definition fmp_erased_index_def:
  fmp_erased_index insts idx =
    LENGTH (FILTER (\i. i.inst_opcode <> SETFMP) (TAKE idx insts))
End

Definition fmp_restore_point_ok_def:
  fmp_restore_point_ok infos erased live env states lbl p insts v <=>
    case df_at NONE states lbl p of
      NONE => F
    | SOME st =>
        (case st.frs_stack of [] => F | mark::_ => mark = v) /\
        fmp_mark_dead (fn_insts erased) env (live_vars_at live lbl p) v /\
        case FIND (\(_,i). fmp_is_reclaim_point infos i \/
                      is_terminator i.inst_opcode \/ ~pre_fmp_opcode i.inst_opcode \/
                      fmp_clears_marks infos i)
                  (MAPi (\offset i. (p + offset,i)) (DROP p insts)) of
          NONE => F
        | SOME (q,i) =>
            if fmp_is_reclaim_point infos i then
              (case df_at NONE states lbl q of
                 NONE => F
               | SOME sq =>
                   MEM v (FST (fmp_pop_at infos erased live env (lbl,q) i sq)))
            else is_terminator i.inst_opcode /\ pre_fmp_opcode i.inst_opcode /\
                 ~fmp_clears_marks infos i
End

(* Index certificates by raw block and instruction positions. *)
Definition certified_dalloca_restores_def:
  certified_dalloca_restores infos fn =
    if ~EXISTS (\i. i.inst_opcode = SETFMP) (fn_insts fn) then [] else
    let erased = strip_dalloca_restores fn in
    let live = liveness_analyze erased in
    case (fmp_base_analyze (fn_insts erased), fmp_reclaim_states infos erased) of
      (SOME env, SOME states) =>
        FLAT (MAPi (\block bb.
          let body = bb.bb_instructions in
          let stripped = FILTER (\i. i.inst_opcode <> SETFMP) body in
          FLAT (MAPi (\idx i.
            if i.inst_opcode = SETFMP /\ i.inst_outputs = [] then
              case i.inst_operands of
                [Var v] =>
                  let p = fmp_erased_index body idx in
                  if fmp_restore_point_ok infos erased live env states
                       bb.bb_label p stripped v
                  then [(block,idx)] else []
              | _ => []
            else []) body)) fn.fn_blocks)
    | _ => []
End

Definition erase_dalloca_restores_def:
  erase_dalloca_restores infos fn =
    let certified = certified_dalloca_restores infos fn in
    if certified = [] then fn else
    fn with fn_blocks :=
      MAPi (\block bb. bb with bb_instructions :=
        FLAT (MAPi (\idx i. if MEM (block,idx) certified then [] else [i])
                   bb.bb_instructions)) fn.fn_blocks
End
