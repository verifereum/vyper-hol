Theory o2M2vStoreLoweringAssemblyScratch
Ancestors
  o2M2vStoreLineScratch compileUnit vyperCompiler vyperTypeContract
  venomInst venomWf callLayoutDefs invokeCopyFwdCommonDefs
  readonlyMemoryArgsDefs list

val write_set = ``\C nm. {k | ~rma_is_readonly (readonly_mem_analyze C) nm k}``;

val store_line_at_alloc = ``\C func a ao.
  !bb j path.
    MEM bb func.fn_blocks /\ j < LENGTH bb.bb_instructions /\
    m2v_ctx_read C func ao (EL j bb.bb_instructions) /\
    is_fn_path func path /\ path <> [] /\
    (?entry. fn_entry_label func = SOME entry /\ HD path = entry) /\
    LAST path = bb.bb_label /\
    (?p. fn_path_inst_before func path j p a) ==>
    (?q inst. fn_path_inst_before func path j q inst /\
              m2v_ctx_write C func ao inst) \/
    m2v_add_witness 0 func ao path (SOME j)``;

Theorem lowered_store_line_assemble:
  !deploy layouts target mods art exps rp rbc unit.
    check_contract deploy layouts target mods = SOME art /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    ((!func a ao.
        MEM func unit.cu_context.ctx_functions /\ MEM a (fn_insts func) /\
        a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
        a.inst_operands = [Lit (32w : bytes32)] /\
        m2v_mutable_arg_guard (^write_set unit.cu_context)
          unit.cu_context 0 func ao ==>
        ^store_line_at_alloc unit.cu_context func a ao) /\
     (!func a ao i v g.
        MEM func unit.cu_context.ctx_functions /\ MEM a (fn_insts func) /\
        a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
        a.inst_operands = [Lit (32w : bytes32)] /\
        MEM i (fn_insts func) /\ i.inst_opcode = INVOKE /\
        1 < LENGTH i.inst_operands /\ EL 1 i.inst_operands = Var v /\
        m2v_addr_member 0 func ao v /\
        icf_invoke_has_ret_buf (icf_fn_meta_of unit.cu_context)
          unit.cu_context.ctx_functions i /\
        MEM g unit.cu_context.ctx_functions /\
        HD i.inst_operands = Label g.fn_name ==>
        ?p. fn_user_param_insts g <> [] /\
            (HD (fn_user_param_insts g)).inst_outputs = [p] /\
            m2v_callee_ret_line unit.cu_context g p /\
            m2v_ret_buf_uses unit.cu_context g p) /\
     (!func a ao.
        MEM func unit.cu_context.ctx_functions /\ MEM a (fn_insts func) /\
        a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
        a.inst_operands = [Lit (32w : bytes32)] /\
        ((?st v x. MEM st (fn_insts func) /\ st.inst_opcode = MSTORE /\
                  st.inst_operands = [Var v; x] /\ m2v_addr_member 0 func ao v) \/
         (?i v. MEM i (fn_insts func) /\ i.inst_opcode = INVOKE /\
                1 < LENGTH i.inst_operands /\ EL 1 i.inst_operands = Var v /\
                m2v_addr_member 0 func ao v /\
                icf_invoke_has_ret_buf (icf_fn_meta_of unit.cu_context)
                  unit.cu_context.ctx_functions i)) ==>
        ^store_line_at_alloc unit.cu_context func a ao)) ==>
    m2v_store_line_pre_walk unit.cu_context
Proof
  rpt gen_tac >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  strip_tac >> strip_tac >>
  simp_tac bool_ss [m2v_store_line_pre_walk_def, m2v_store_line_pre_walk_at_def] >>
  conj_tac
  >- (simp_tac bool_ss [EVERY_MEM, m2v_store_line_ctx_def, m2v_ctx_guard_def] >>
      rpt strip_tac >> metis_tac[])
  >- first_assum ACCEPT_TAC
QED
