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
  writer_origin fn (ricf_transform_function fn_meta ctx_fns rma fn)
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
  fn_inst_ids_distinct fn ==>
  fn_inst_ids_distinct (ricf_transform_function fn_meta ctx_fns rma fn)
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
