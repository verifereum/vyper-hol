Theory o2RestoreRevisedCutTextsScratch
Ancestors
  o2LoweringNamesUsersScratch
  loweringShapeProps loweringShapeDefs loweringStateRelDefs compileUnit
  functionInlinerRestoreContract pointerClosure pointerConfinedDefs extendRestoreGeometry
  lowerDloadPtrClosure
  loweringCallBudgetHistory venomExecProofs venomWf bodyFullExtendCodeCuts
  runtimePeakMemoryCode runtimePeakMemoryPackage loweringOutputFreshness linkedDeployDallocaWindows cfgTransform slotLoopFirstRepeat wordCopyFirstRepeat
  exprLoweringProps stmtLoweringMono
  venomInstructionPositionProps stmtLowering fragExec
  compileEnv context emitHelper emitHelperProps venomInst
  list rich_list pred_set relation arithmetic

(* Statement-only review of revised cuts. *)

val restore_copy_cut = ``
  \fn closing r v st st'.
    wf_function fn /\ fn_has_code st st' fn /\
    ~not_fresh_at st v /\ not_fresh_at st' v /\
    ~MEM (EL r closing.bb_instructions) (added_insts st st') /\
    (!i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
      MEM i (added_insts st st')) /\
    (!i lbl. MEM i (fn_insts fn) /\ MEM lbl (added_labels st st') /\
       MEM lbl (extend_window_targets i) ==> MEM i (added_insts st st'))
``;

val restore_live_positions = ``
  \fn closing r v. ?live.
    (closing.bb_label,SUC r) NOTIN live /\
    (!p q. inl_restore_unwritten_edge fn v p q /\ q IN live ==> p IN live) /\
    (!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
      get_instruction bb k = SOME i /\ MEM (Var v) i.inst_operands ==>
      (lbl,k) IN live)
``;

val restore_extend_cut = ``
  \fn opening a closing r st st'.
    compile_state_ok st /\ fn_has_code st st' fn /\
    MEM (EL a opening.bb_instructions) (added_insts st st') /\
    MEM (EL r closing.bb_instructions) (added_insts st st') /\
    restore_extend_instruction_scope fn st st'
``;

Theorem restore_typed_store_positions:
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  compile_state_ok st' /\
  ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  cheat
QED

Theorem restore_slot_copy_positions:
  compile_copy_elements_to_slots cenv src dst elem count_op transient st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  (!x. count_op = Var x ==> not_fresh_at st x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  compile_state_ok st' /\
  ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  cheat
QED

Theorem restore_extend_positions:
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  plain_operand (not_fresh_at st) st dst /\
  value_shape_ok (not_fresh_at st) st src_vv /\
  (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  ^restore_extend_cut fn opening a closing r st st' /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] ==>
  inl_restore_confined fn opening a mids closing r /\
  !v. v IN pointer_derived_vars fn {root} DELETE root ==>
    ^restore_live_positions fn closing r v \/
    (?dst_elem src_elem sc sc'.
      compile_store_memory_typed cenv dst_elem elem src_elem src_ty sc = ((),sc') /\
      (!x. dst_elem = Var x ==> not_fresh_at sc x) /\
      (!x. src_elem = Var x ==> not_fresh_at sc x) /\
      compile_state_ok sc' /\
      ^restore_copy_cut fn closing r v sc sc') \/
    (?src_data dst_slot count_op transient sc sc'.
      compile_copy_elements_to_slots cenv src_data dst_slot elem count_op transient sc =
        ((),sc') /\
      (!x. dst_slot = Var x ==> not_fresh_at sc x) /\
      (!x. src_data = Var x ==> not_fresh_at sc x) /\
      (!x. count_op = Var x ==> not_fresh_at sc x) /\
      compile_state_ok sc' /\
      ^restore_copy_cut fn closing r v sc sc')
Proof
  cheat
QED

Theorem lowered_unit_setfmp_extend_anchored_cut:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode
   else lower_vyper_runtime_unit_mods mods exps rpolicy) = SOME unit /\
  MEM fn unit.cu_context.ctx_functions /\ wf_function fn /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
  ?opening a mids cenv dst loc elem cap src_ty src_vv st st'.
    extend_restore_ok fn.fn_blocks opening a mids closing r /\
    compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
    plain_operand (not_fresh_at st) st dst /\
    value_shape_ok (not_fresh_at st) st src_vv /\
    (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
    ^restore_extend_cut fn opening a closing r st st'
Proof
  cheat
QED

fun print_statement_inventory (name, tm) =
  let
    fun print_free v = print ("  " ^ term_to_string v ^ " : " ^
      type_to_string (type_of v) ^ "\n")
    fun print_const c =
      let val {Thy, Name, Ty} = dest_thy_const c
      in print ("  " ^ Thy ^ "$" ^ Name ^ " : " ^ type_to_string Ty ^ "\n") end
  in
    print ("RESTORE TEXT " ^ name ^ "\nFree variables\n");
    List.app print_free (free_vars tm);
    print "Resolved constants\n";
    List.app print_const (Lib.op_mk_set aconv (find_terms is_const tm));
    print ("END RESTORE TEXT " ^ name ^ "\n")
  end;

val _ = List.app print_statement_inventory [
  ("restore_typed_store_positions", concl restore_typed_store_positions),
  ("restore_slot_copy_positions", concl restore_slot_copy_positions),
  ("restore_extend_positions", concl restore_extend_positions),
  ("lowered_unit_setfmp_extend_anchored_cut", concl lowered_unit_setfmp_extend_anchored_cut),
  ("restore_extend_cut", restore_extend_cut)];
