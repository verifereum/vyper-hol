(* Scratch: the four external-call scalar lemmas over the weaker pointer
   clause, old and new text.  Every cheat is a statement awaiting proof. *)
Theory o2FmpCallScalarScratch
Ancestors
  o2PtrRow fmpStageOpSimMemCalls fmpStageOpSimMemCopies fmpStageCoverMemOperands
  lowerDloadExternalInputs fmpStageOpSimMemSupport fmpStagePointRanges fmpStageFocus
  fmpStageOpBase fmpStageRel o1PassContract ptrDiscipline ptrStaticDiscipline
  fmpRestoreCheck decodeStopReach contextCodegenRel codegenRel unitShapeDefs venomWf
  venomExecSemantics venomState venomInst memLocDefs pointerConfinedDefs
  words finite_map pred_set list

(* ===== The weaker clause, and the implication from the landed one ===== *)

Definition ptr_use_static_o2_ok_def:
  ptr_use_static_o2_ok P pv inst <=>
    (inst.inst_opcode = INVOKE ==>
     ?nm args. decode_invoke inst = SOME (nm,args) /\
               !k v. k < LENGTH args /\ EL k args = Var v /\ v IN pv ==>
                     k IN P nm) /\
    !v. MEM (Var v) inst.inst_operands /\ v IN pv /\
        inst.inst_opcode <> INVOKE /\
        ~is_pointer_preserving_op inst.inst_opcode /\
        ~((inst.inst_opcode = LT \/ inst.inst_opcode = GT \/
           inst.inst_opcode = EQ) /\
          ?u w. inst.inst_operands = [Var u; Var w]) ==>
        ptr_addr_only v inst
End

Definition fn_static_o2_ptr_ok_def:
  fn_static_o2_ptr_ok P fn <=>
    (!inst. MEM inst (fn_insts fn) ==>
            (inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn) \/
            inst.inst_opcode <> MEMTOP /\ inst.inst_opcode <> DRET /\
            inst.inst_opcode <> GETFMP /\ inst.inst_opcode <> SETFMP /\
            inst.inst_opcode <> RETFMP /\ inst.inst_opcode <> FMP_PARAM /\
            ((inst.inst_opcode = ISTORE \/ inst.inst_opcode = ILOAD) ==>
             !v. MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn) /\
            ptr_use_static_o2_ok P (fn_pv P fn) inst) /\
    affine_pointer_ops fn (ptr_roots P fn)
End

Theorem ptr_addr_only_single:
  FILTER ($= (Var v)) inst.inst_operands = [Var v] /\
  (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops) /\
  ops.iao_ofst = Var v ==>
  ptr_addr_only v inst
Proof
  rw[ptr_addr_only_def] >> metis_tac[]
QED

Theorem ptr_use_static_ok_o2:
  ptr_use_static_ok P pv inst ==> ptr_use_static_o2_ok P pv inst
Proof
  rewrite_tac[ptr_use_static_ok_def, ptr_use_static_o2_ok_def] >>
  rpt strip_tac >- metis_tac[] >>
  metis_tac[ptr_addr_only_single]
QED

Theorem fn_static_ptr_ok_o2:
  fn_static_ptr_ok P fn ==> fn_static_o2_ptr_ok P fn
Proof
  rw[fn_static_ptr_ok_def, fn_static_o2_ptr_ok_def,
     ptr_use_static_ok_def, ptr_use_static_o2_ok_def] >>
  first_x_assum (drule_then strip_assume_tac) >> gvs[] >>
  rpt strip_tac >> gvs[] >> metis_tac[ptr_addr_only_single]
QED

(* ===== The new side condition and its supplier ===== *)

Theorem no_address_position_not_addr_only:
  (!ops. mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops ==>
     ops.iao_ofst <> op) ==>
  !v. op = Var v ==> ~ptr_addr_only v inst
Proof
  rw[ptr_addr_only_def] >> metis_tac[]
QED

Theorem ld_external_layout_scalars_not_addr_only:
  ((i.inst_opcode = CALL /\
      i.inst_operands = [g;a;v;off;sz;ro;rs] /\ scalars = [g;a;v;sz;rs]) \/
   (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\
      i.inst_operands = [g;a;off;sz;ro;rs] /\ scalars = [g;a;sz;rs]) \/
   (i.inst_opcode = CREATE /\
      i.inst_operands = [v;off;sz] /\ scalars = [v;sz]) \/
   (i.inst_opcode = CREATE2 /\
      i.inst_operands = [v;off;sz;salt] /\ scalars = [v;sz;salt])) ==>
  !op. MEM op scalars ==>
    MEM op i.inst_operands /\ !v. op = Var v ==> ~ptr_addr_only v i
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[Excl "FILTER", MEM] >> rpt strip_tac >>
  gvs[Excl "FILTER", ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def] >>
  qpat_x_assum `_ = _` mp_tac >>
  simp_tac (srw_ss()) [FILTER] >> rpt IF_CASES_TAC >> simp[]
QED

(* ===== The four lemmas ===== *)

Theorem fmp_focus_external_scalar_clean_landed:
  taint_ok fn tn inst s /\
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_ok P (fn_pv P fn) inst /\
  MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  MEM op inst.inst_operands /\
  (FILTER ($= op) inst.inst_operands = [op] ==>
    !ops. mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops ==>
      ops.iao_ofst <> op) ==>
  op_prov G op = NONE /\ op_taint tn op = {}
Proof
  cheat
QED

Theorem fmp_focus_external_scalar_clean_new:
  taint_ok fn tn inst s /\
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~ptr_addr_only v inst) ==>
  op_prov G op = NONE /\ op_taint tn op = {}
Proof
  cheat
QED

Theorem fmp_mem_external_scalar_clean_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  MEM op inst.inst_operands /\
  (FILTER ($= op) inst.inst_operands = [op] ==>
    !ops. mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops ==>
      ops.iao_ofst <> op) ==>
  op_prov G op = NONE /\ op_taint tn op = {}
Proof
  cheat
QED

Theorem fmp_mem_external_scalar_clean_new:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~ptr_addr_only v inst) ==>
  op_prov G op = NONE /\ op_taint tn op = {}
Proof
  cheat
QED

Theorem fmp_focus_external_scalar_landed:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\
  active_inst fn inst s /\ taint_ok fn tn inst s /\
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_ok P (fn_pv P fn) inst /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  MEM op inst.inst_operands /\ eval_operand op s = SOME x /\
  (FILTER ($= op) inst.inst_operands = [op] ==>
    !ops. mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops ==>
      ops.iao_ofst <> op) ==>
  eval_operand op t = SOME x
Proof
  cheat
QED

Theorem fmp_focus_external_scalar_new:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\
  active_inst fn inst s /\ taint_ok fn tn inst s /\
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  MEM op inst.inst_operands /\ eval_operand op s = SOME x /\
  (!v. op = Var v ==> ~ptr_addr_only v inst) ==>
  eval_operand op t = SOME x
Proof
  cheat
QED

Theorem fmp_mem_external_scalar_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  MEM op inst.inst_operands /\ eval_operand op s = SOME x /\
  (FILTER ($= op) inst.inst_operands = [op] ==>
    !ops. mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops ==>
      ops.iao_ofst <> op) ==>
  eval_operand op t = SOME x
Proof
  cheat
QED

Theorem fmp_mem_external_scalar_new:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  MEM op inst.inst_operands /\ eval_operand op s = SOME x /\
  (!v. op = Var v ==> ~ptr_addr_only v inst) ==>
  eval_operand op t = SOME x
Proof
  cheat
QED

(* ===== The two lemmas whose proofs read single occurrence ===== *)

Theorem fmp_mem_copy_scalar_prov_new:
  FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  ((MEM inst.inst_opcode [MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES] /\
    inst.inst_operands = [dst;src;sz] /\
    (op = sz \/ (inst.inst_opcode <> MCOPY /\ op = src))) \/
   (inst.inst_opcode = EXTCODECOPY /\ inst.inst_operands = [addr;dst;src;sz] /\
    MEM op [addr;src;sz])) ==>
  op_prov G op = NONE
Proof
  cheat
QED

Theorem fmp_static_descriptor_size_nonpointer_new:
  ptr_use_static_o2_ok P pv inst /\
  (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops) /\
  ops.iao_max_size = SOME (Var v) ==> v NOTIN pv
Proof
  cheat
QED
