Theory loweringWriteRootScratch
Ancestors
  compileEnv context exprLoweringProps fragExec loweringShapeDefs
  venomInst venomExecSemantics memLocDefs pointerConfinedDefs ptrDiscipline
  list pred_set finite_map words functionInlinerPtrCheck compilerInstructionSuffix

val one_origin = ``\P func v.
  ?root. root IN ptr_roots P func /\ v IN pointer_derived_vars func {root} /\
    !other. other IN ptr_roots P func /\
            v IN pointer_derived_vars func {other} ==> other = root``;

val address_copy_or_offset = ``\P func fixed bases inst.
  (?base. bases base /\ inst.inst_opcode = ASSIGN /\
          inst.inst_operands = [Var base]) \/
  (?base offset. bases base /\
     ((inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
        inst.inst_operands = [Var base; offset] \/
      inst.inst_opcode = ADD /\ inst.inst_operands = [offset; Var base]) /\
     ((?w. offset = Lit w) \/
      (?x. offset = Var x /\ x NOTIN fn_pv P func /\ x NOTIN fixed)))``;

val write_root_invariant = ``\P first last func ce issued reserved st.
  ci_mono first st /\ ci_mono st last /\ fn_has_code first last func /\
  (?fixed.
    fixed SUBSET issued /\
    (!inst. MEM inst (added_insts first st) ==> MEM inst (fn_insts func)) /\
    (!v. v IN issued ==>
      ((v IN fn_pv P func /\ v NOTIN fixed) \/
       (v IN fixed /\ v NOTIN fn_pv P func /\
        !root. root IN ptr_roots P func ==>
               v NOTIN pointer_derived_vars func {root})) /\
      (?inst. MEM inst (added_insts first st) /\ inst_output inst = SOME v) /\
      (!inst. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs ==>
        inst_output inst = SOME v /\
        (MEM inst (added_insts first st) \/ reserved v inst) /\
        (if v IN fixed then
           (?sz alloc_start alloc_end aid buf.
              compile_fixed_region_with_id sz alloc_start = ((aid,buf),alloc_end) /\
              buf.buf_operand = Var v /\ MEM inst (added_insts alloc_start alloc_end) /\
              ci_mono first alloc_start /\ ci_mono alloc_end st) \/
           ^address_copy_or_offset P func fixed (\base. base IN fixed) inst
         else
           (v IN ptr_roots P func /\
            (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
             ?idx. inst.inst_opcode = PARAM /\ inst.inst_operands = [Lit idx] /\
                   w2n idx IN P func.fn_name) /\
            FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]) \/
           ^address_copy_or_offset P func fixed
             (\base. base IN issued /\ base NOTIN fixed) inst))) /\
    (!v inst. reserved v inst ==>
      inst.inst_opcode = ASSIGN /\ inst_output inst = SOME v) /\
    (!v inst. v IN issued /\ MEM inst (added_insts st last) /\
              MEM v inst.inst_outputs ==> reserved v inst) /\
    (!name loc. FLOOKUP ce.ce_vars name = SOME loc /\
                var_location_loc loc = LocMemory ==>
      ?v sz. loc = PtrVar (Var v) sz /\ v IN issued /\
             v NOTIN fixed /\ ^one_origin P func v) /\
    (!loc. ce.ce_return_buf = SOME loc ==>
      ?v sz. loc = PtrVar (Var v) sz /\ v IN issued /\
             v NOTIN fixed /\ ^one_origin P func v) /\
    (!opnd. ce.ce_imm_alloca = SOME opnd ==> ?v. opnd = Var v /\ v IN fixed) /\
    (!inst ops v. MEM inst (added_insts first st) /\
         mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v ==>
       v IN issued /\
       (if inst.inst_opcode = ISTORE then v IN fixed
        else v NOTIN fixed /\ ^one_origin P func v)) /\
    (!inst nm args k. MEM inst (added_insts first st) /\
         inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,args) /\
         k < LENGTH args /\ k IN P nm ==>
       ?v. EL k args = Var v /\ v IN issued /\ v NOTIN fixed /\
           ^one_origin P func v))``;

Triviality write_root_invariant_start:
  ci_mono first last /\ fn_has_code first last func /\
  (!name loc. FLOOKUP ce.ce_vars name = SOME loc ==>
              var_location_loc loc <> LocMemory) /\
  ce.ce_return_buf = NONE /\ ce.ce_imm_alloca = NONE ==>
  ^write_root_invariant P first last func ce {} (\v inst. F) first
Proof
  simp[ci_mono_refl, added_insts_def] >> strip_tac >>
  qexists_tac `{}` >> simp[] >> metis_tac[]
QED

Triviality write_root_invariant_write:
  ^write_root_invariant P first last func ce issued reserved st /\
  MEM inst (added_insts first st) /\ mem_write_ops inst = SOME ops ==>
  inline_ptr_single_root P func ops.iao_ofst
Proof
  simp[] >> rpt strip_tac >> Cases_on `ops.iao_ofst` >>
  simp[inline_ptr_single_root_def] >>
  rename1 `ops.iao_ofst = Var v` >>
  qpat_x_assum `!i a v. MEM i (added_insts first st) /\
                  mem_write_ops i = SOME a /\ _ ==> _`
    (qspecl_then [`inst`, `ops`, `v`] mp_tac) >>
  simp[] >> Cases_on `inst.inst_opcode = ISTORE` >> simp[] >> strip_tac
  >- (qpat_x_assum `!v. v IN issued ==> _` (qspec_then `v` mp_tac) >>
      simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality observed_load_scalar:
  fn_ptr_ok P func /\ MEM load (fn_insts func) /\
  load.inst_opcode = MLOAD /\ MEM v load.inst_outputs /\ fn_obs func v ==>
  v NOTIN fn_pv P func
Proof
  strip_tac >> qpat_x_assum `fn_ptr_ok P func` mp_tac >>
  simp[fn_ptr_ok_def] >> strip_tac >>
  qpat_x_assum `!i w. MEM i (fn_insts func) /\ MEM w i.inst_outputs /\ _ ==> _`
    (qspecl_then [`load`, `v`] mp_tac) >>
  simp[IN_DEF, is_pointer_preserving_op_def]
QED

Triviality emitted_mload_offset_scalar:
  fn_ptr_ok P func /\ fn_has_code start after_add func /\
  emit_op MLOAD [cursor_addr] start = (offset,after_load) /\
  emit_op ADD [base_op; offset] after_load = (dst,after_add) ==>
  ?v w. offset = Var v /\ dst = Var w /\ v NOTIN fn_pv P func /\
    MEM (mk_inst start.cs_next_id MLOAD [cursor_addr] [v]) (fn_insts func) /\
    MEM (mk_inst after_load.cs_next_id ADD [base_op; Var v] [w]) (fn_insts func)
Proof
  strip_tac >>
  qpat_x_assum `emit_op MLOAD _ _ = _` (strip_assume_tac o MATCH_MP added_insts_emit_op) >>
  qpat_x_assum `emit_op ADD _ _ = _` (strip_assume_tac o MATCH_MP added_insts_emit_op) >>
  rename1 `offset = Var cursor_var` >> rename1 `dst = Var dst_var` >>
  gvs[ci_mono_def] >>
  `MEM (mk_inst start.cs_next_id MLOAD [cursor_addr] [cursor_var]) (fn_insts func) /\
   MEM (mk_inst after_load.cs_next_id ADD [base_op; Var cursor_var] [dst_var]) (fn_insts func)` by
    (drule_all added_insts_append >> strip_tac >>
     conj_tac >> irule added_insts_function_member >>
     qexistsl_tac [`start`, `after_add`] >> simp[] >>
     metis_tac[cs_extends_trans]) >>
  gvs[] >> irule observed_load_scalar >> simp[] >> conj_tac
  >- (qexists_tac `mk_inst start.cs_next_id MLOAD [cursor_addr] [cursor_var]` >>
      simp[mk_inst_def]) >>
  irule (cj 1 fn_obs_rules) >>
  qexists_tac `mk_inst (start.cs_next_id + 1) ADD [base_op; Var cursor_var] [dst_var]` >>
  simp[mk_inst_def]
QED
