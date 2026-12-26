(*
 * Scratch statements: where the writers of a pre-inliner output come from.
 * writer_origin is the per-step relation; the carry turns it into the
 * single-writer fact for any opcode set, and the last theorem is that
 * fact for DALLOCA at the inliner's input.  Every Theorem whose proof is
 * `cheat` is a statement only, not a result.
 *)
Theory o2WriterOriginScratch
Ancestors
  icfOutputsSingle simplifyCfgDefs internalReturnCopyFwdDefs
  readonlyInvokeCopyFwdDefs dretDesugarDefs unitLabelMap irSupply
  venomPassDispatcher venomPipelineRunner venomCompilerWf compileUnit
  loweringCallBudgetHistory extendRestoreGeometry o2UnitShapeDefs
  readonlyMemoryArgsProps
  o2PassContract o1PassContract unitShapeDefs cfgTransform cfgWf
  venomInst venomWf list

Definition writer_origin_def:
  writer_origin fn fn' <=>
    !i v. MEM i (fn_insts fn') /\ MEM v i.inst_outputs ==>
      ?old. MEM old (fn_insts fn) /\ old.inst_id = i.inst_id /\
            old.inst_opcode = i.inst_opcode /\ old.inst_outputs = i.inst_outputs
End

(* ----- One statement per step ----- *)

(* The premise is a fact of the lowered unit: no PHI from ptr_ok_check in
   lowering_context_ok, no output on a JNZ from inst_wf in unit_wf. *)
Theorem simplify_cfg_writer_origin:
  (!i. MEM i (fn_insts fn) /\ i.inst_outputs <> [] ==>
       i.inst_opcode <> PHI /\ i.inst_opcode <> JNZ) /\
  simplify_cfg_fn_with_labels fn = (fn',labels) ==>
  writer_origin fn fn'
Proof
  cheat
QED

Theorem ircf_writer_origin:
  writer_origin fn (ircf_transform_function fn_meta ctx_fns rma fn)
Proof
  cheat
QED

Theorem ricf_writer_origin:
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  writer_origin fn fn'
Proof
  cheat
QED

(* no_dret at the lowered unit: raw_context_no_dret. *)
Theorem dret_desugar_writer_origin:
  no_dret fn /\ dret_desugar_function target s fn = SOME (fn',s') ==>
  writer_origin fn fn'
Proof
  cheat
QED

(* What a stage does to the functions its pass is not running on. *)
Theorem subst_label_map_writer_origin:
  writer_origin fn (subst_label_map_fn label_map fn)
Proof
  cheat
QED

(* ----- Distinct ids at the two forwarding passes ----- *)

Theorem ircf_transform_function_inst_ids_distinct:
  fn_inst_ids_distinct fn ==>
  fn_inst_ids_distinct (ircf_transform_function fn_meta ctx_fns rma fn)
Proof
  cheat
QED

Theorem ricf_transform_function_inst_ids_distinct:
  fn_inst_ids_distinct fn /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  fn_inst_ids_distinct fn'
Proof
  cheat
QED

(* ----- The input facts of the window texts, over the two forwarding passes.
   No-DRET is not restated: ircf_opcode_origin and ricf_opcode_origin. ----- *)

Theorem ircf_preserves_wf_function:
  wf_function fn ==>
  wf_function (ircf_transform_function fn_meta ctx_fns rma fn)
Proof
  cheat
QED

Theorem ricf_preserves_wf_function:
  wf_function fn /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  wf_function fn'
Proof
  cheat
QED

Theorem ircf_preserves_all_reachable:
  wf_function fn /\ all_reachable fn ==>
  all_reachable (ircf_transform_function fn_meta ctx_fns rma fn)
Proof
  cheat
QED

Theorem ricf_preserves_all_reachable:
  wf_function fn /\ all_reachable fn /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  all_reachable fn'
Proof
  cheat
QED

(* ----- Single writers ----- *)

Theorem writer_origin_outputs_single_def:
  writer_origin fn fn' /\ icf_outputs_single_def ops fn /\
  fn_inst_ids_distinct fn' ==>
  icf_outputs_single_def ops fn'
Proof
  cheat
QED

Theorem o2_pre_inline_dalloca_single_writers:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  unit_wf unit /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar]]
    unit (init_ir_supply unit) = SOME (pre,supply) ==>
  EVERY (\fn. fn_inst_ids_distinct fn /\ icf_outputs_single_def {DALLOCA} fn)
    pre.cu_context.ctx_functions
Proof
  cheat
QED

(* ----- MCOPY destinations inside a restore window ----- *)

(* Windows match when their DALLOCAs have the same output: that DALLOCA is
   the only writer, and in reachable code its close is unique. *)
val window_mcopy_pair = ``
  extend_restore_ok fn'.fn_blocks opening' a' mids' closing' r' /\
  (EL a' opening'.bb_instructions).inst_outputs = [v] /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  MEM new (inl_restore_interior opening' a' mids' closing' r') /\
  new.inst_opcode = MCOPY /\ new.inst_operands = [Var dst; src; sz]``;

val window_mcopy_kept = ``
  ?old src0 size0.
    MEM old (inl_restore_interior opening a mids closing r) /\
    old.inst_opcode = MCOPY /\ old.inst_operands = [Var dst; src0; size0]``;

val window_mcopy_origin = ``
  !opening' a' mids' closing' r' opening a mids closing r v new dst src sz.
    ^window_mcopy_pair ==> ^window_mcopy_kept``;

val window_input = ``
  wf_function fn /\ all_reachable fn /\ icf_outputs_single_def {DALLOCA} fn /\
  EVERY (\bb. extend_window_targets (LAST bb.bb_instructions) =
              get_successors (LAST bb.bb_instructions)) fn.fn_blocks``;

(* window_input's last clause at the O2 shape, whose fn_shape_ok_at gives
   o2_label_positions_ok of every instruction. *)
Theorem o2_label_positions_extend_window_targets:
  o2_label_positions_ok i ==> extend_window_targets i = get_successors i
Proof
  cheat
QED

(* One DALLOCA output, one window.  The middle blocks agree as a set: their
   order is free, and the interior is only read through MEM. *)
Theorem extend_restore_window_unique:
  ^window_input /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  extend_restore_ok fn.fn_blocks opening' a' mids' closing' r' /\
  (EL a' opening'.bb_instructions).inst_outputs = [v] ==>
  opening' = opening /\ a' = a /\ closing' = closing /\ r' = r /\
  set mids' = set mids
Proof
  cheat
QED

(* ----- The two forwarding passes, instruction by instruction ----- *)

fun forwarding_image (step, out) = ``
  LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\
              LIST_REL ^step bb.bb_instructions bb'.bb_instructions)
    fn.fn_blocks (^out).fn_blocks``;

(* Operand by operand, of the result only: an operand stays, or was the output
   of an ALLOCA or an ASSIGN and is now the output of an ALLOCA.  Which uses
   the pass accepts is not said. *)
val ircf_step = ``\i j. icf_inst_cfg_compat i j /\
  (j.inst_opcode <> NOP ==>
    LIST_REL (\x y. y = x \/
      ?u v old new. x = Var u /\ y = Var v /\
        MEM old (fn_insts fn) /\ MEM u old.inst_outputs /\
        (old.inst_opcode = ASSIGN \/ old.inst_opcode = ALLOCA) /\
        MEM new (fn_insts fn) /\ MEM v new.inst_outputs /\
        new.inst_opcode = ALLOCA)
      i.inst_operands j.inst_operands)``;

val ricf_step = ``\i j. icf_inst_cfg_compat i j /\
  (j.inst_opcode = MCOPY \/ j.inst_opcode = SETFMP ==> j = i)``;

Theorem ircf_forwarding_image:
  ^(forwarding_image (ircf_step,
      ``ircf_transform_function fn_meta ctx_fns rma fn``))
Proof
  cheat
QED

(* Operands are rewritten by instruction id, hence the distinct ids. *)
Theorem ricf_forwarding_image:
  fn_inst_ids_distinct fn /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  ^(forwarding_image (ricf_step, ``fn':ir_function``))
Proof
  cheat
QED

(* ----- An output window lines up with the input window of its DALLOCA -----
   Both open at the one DALLOCA that writes v.  A window's interior has no
   SETFMP, so each closes at the first SETFMP after it, whatever its operand.
   For any per-instruction relation R that keeps the CFG; with R equality and
   fn' = fn it is extend_restore_window_unique. *)
Theorem extend_restore_window_lines_up:
  ^window_input /\
  (!i j. R i j ==> icf_inst_cfg_compat i j) /\
  ^(forwarding_image (``R:instruction -> instruction -> bool``,
      ``fn':ir_function``)) /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  extend_restore_ok fn'.fn_blocks opening' a' mids' closing' r' /\
  (EL a' opening'.bb_instructions).inst_outputs = [v] ==>
  opening'.bb_label = opening.bb_label /\ a' = a /\
  closing'.bb_label = closing.bb_label /\ r' = r /\
  set (MAP (\bb. bb.bb_label) mids') = set (MAP (\bb. bb.bb_label) mids) /\
  !new. MEM new (inl_restore_interior opening' a' mids' closing' r') ==>
        ?old. MEM old (inl_restore_interior opening a mids closing r) /\
              R old new
Proof
  cheat
QED

(* The O2 shape allows DJMP and OFFSET, so no clause reads the dispatch. *)
Theorem simplify_cfg_window_mcopy_origin:
  o1_fn_shape_at ShapeO2 ctx fn /\ EVERY no_phis fn.fn_blocks /\
  icf_outputs_single_def {DALLOCA} fn /\
  simplify_cfg_fn_with_labels fn = (fn',labels) ==>
  ^window_mcopy_origin
Proof
  cheat
QED

(* The restore lane's term, from its scratch theory, at these variables. *)
val forward_safe_window = ``
  EVERY (\i. i.inst_opcode <> NOP /\
    (i.inst_opcode = MCOPY ==>
      !dst src size. i.inst_operands = [Var dst;src;size] ==>
        !writer. MEM writer (fn_insts fn) /\ MEM dst writer.inst_outputs ==>
          writer.inst_opcode <> ASSIGN /\ writer.inst_opcode <> ALLOCA))
    (inl_restore_interior opening a mids closing r)``;

(* The premise is asked at the matching input window only, so the one window
   per closing SETFMP that the restore lane supplies is enough.  Its <> NOP
   half is not used, and is never asked of the output: forwarded copies stay
   there as NOPs. *)
Theorem ircf_window_mcopy_origin:
  ^window_input /\
  ircf_transform_function fn_meta ctx_fns rma fn = fn' /\
  ^window_mcopy_pair /\
  ^forward_safe_window ==>
  ^window_mcopy_kept
Proof
  cheat
QED

Theorem ricf_window_mcopy_origin:
  ^window_input /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  ^window_mcopy_origin
Proof
  cheat
QED

Theorem dret_desugar_window_mcopy_origin:
  ^window_input /\ no_dret fn /\
  dret_desugar_function target s fn = SOME (fn',s') ==>
  ^window_mcopy_origin
Proof
  cheat
QED
