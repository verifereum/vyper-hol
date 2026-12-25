Theory o2PtrRow
Ancestors
  o2PtrRunDriver taintAgreeReadWindow o1PassContract ptrDiscipline
  pointerConfinedDefs fmpRestoreCheck memLocDefs unitMemInv staticLayoutDefs
  lowerDloadDefs venomInst finite_map list
  ptrStaticDiscipline

Definition ptr_use_o2_ok_def:
  ptr_use_o2_ok P pv inst <=>
    (inst.inst_opcode = INVOKE ==>
     ?nm args. decode_invoke inst = SOME (nm,args) /\
               !k v. k < LENGTH args /\ EL k args = Var v /\ v IN pv ==>
                     k IN P nm) /\
    !v. MEM (Var v) inst.inst_operands /\ v IN pv /\
        inst.inst_opcode <> INVOKE /\
        ~is_pointer_preserving_op inst.inst_opcode /\
        ~((inst.inst_opcode = LT \/ inst.inst_opcode = GT) /\
          ?u w. inst.inst_operands = [Var u; Var w] /\ u IN pv /\ w IN pv) ==>
        ptr_addr_only v inst
End

Definition o2_ptr_ok_def:
  o2_ptr_ok P fn <=>
    fn.fn_forced_alloc_positions = FEMPTY /\
    (!inst. MEM inst (fn_insts fn) ==>
            inst.inst_opcode <> BUMP /\
            ((inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn) \/
             inst.inst_opcode <> MEMTOP /\ inst.inst_opcode <> DRET /\
             inst.inst_opcode <> GETFMP /\ inst.inst_opcode <> SETFMP /\
             inst.inst_opcode <> RETFMP /\ inst.inst_opcode <> FMP_PARAM /\
             ((inst.inst_opcode = ISTORE \/ inst.inst_opcode = ILOAD) ==>
              !v. MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn) /\
             ptr_use_o2_ok P (fn_pv P fn) inst)) /\
    affine_pointer_ops fn (ptr_roots P fn) /\
    phi_ptr_ok P fn /\
    (!inst ops v.
       MEM inst (fn_insts fn) /\ mem_write_ops inst = SOME ops /\
       ops.iao_ofst = Var v ==>
       ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
         v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)))
End

Definition src_inv_of_def:
  src_inv_of retaint Q D C vs <=>
    reserved_intervals_wf C.ctx_global_reserved /\ mem_inv raw_mem_ok C vs /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    (?lo. fixed_region_reserved lo C /\ ptr_discipline_of retaint Q lo C vs) /\
    taint_within retaint D C vs /\ fmp_free_ctx C /\
    mem_inv dload_offset_ok C vs /\ mem_inv dload_headroom_ok C vs
End

Theorem o1_src_inv_of_fn_ptr_ok:
  o1_src_inv D C vs <=> src_inv_of F fn_ptr_ok D C vs
Proof
  simp[o1_src_inv_def, src_inv_of_def, ptr_discipline_of_fn_ptr_ok]
QED

Theorem ptr_discipline_of_run_ok:
  ptr_discipline_of retaint Q lo ctx vs <=>
    ptr_run_ok retaint lo ctx vs /\
    ?P. EVERY (\fn. Q P fn /\ Q P (reachable_fn fn)) ctx.ctx_functions
Proof
  simp[ptr_discipline_of_def, ptr_run_ok_def] >> metis_tac[]
QED

Theorem ptr_discipline_of_mono:
  (!P fn. Q P fn ==> Q' P fn) /\ ptr_discipline_of retaint Q lo C vs ==>
  ptr_discipline_of retaint Q' lo C vs
Proof
  simp[ptr_discipline_of_run_ok, EVERY_MEM] >> metis_tac[]
QED

Theorem src_inv_of_mono:
  (!P fn. Q P fn ==> Q' P fn) /\ src_inv_of retaint Q D C vs ==>
  src_inv_of retaint Q' D C vs
Proof
  simp[src_inv_of_def] >> metis_tac[ptr_discipline_of_mono]
QED
