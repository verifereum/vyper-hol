Theory functionInlinerSiteReachMemorySharedInputs
Ancestors
  functionInlinerSiteReachMemoryStep functionInlinerSiteStep
  contextCodegenRelProps lowerDloadReachableDiscipline lowerDloadSafetyValues
  venomExecSemantics venomState venomWf venomInst ptrDiscipline codegenRel
  contextCodegenRel memLocDefs list arithmetic words option pred_set

Theorem inl_reach_shared_step_operands_defined:
  MEM j.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  step_inst fuel C' j ts = OK tp ==>
  IS_SOME (eval_operands j.inst_operands ts)
Proof
  simp[MEM] >> strip_tac >>
  Cases_on `IS_SOME (eval_operands j.inst_operands ts)` >> simp[] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  asm_rewrite_tac[step_inst_base_def, opcode_case_def] >>
  simp[exec_read1_def, exec_write2_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[eval_operands_def]
QED

Theorem shared_scalar_position[local]:
  MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] ==>
  MEM i.inst_opcode [ILOAD;ISTORE] \/
  (FILTER ($= a) i.inst_operands = [a] ==>
   !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==>
        io.iao_ofst <> a)
Proof
  simp[MEM] >> strip_tac >> simp[mem_read_ops_def, mem_write_ops_def]
QED

(* Select the descriptor and concrete range of the immutable key. *)
Theorem shared_immutable_range[local]:
  (i.inst_opcode = ILOAD \/ i.inst_opcode = ISTORE) /\ inst_wf i /\
  i.inst_operands = a::ops /\ eval_operands i.inst_operands ss = SOME vals /\
  eval_operand a ss = SOME key ==>
  ?writing io.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME io /\
    io.iao_ofst = a /\
    MEM (w2n key,32)
      ((if writing then source_memory_write_ranges else source_memory_read_ranges) i ss)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `?writing io.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME io /\
    io.iao_ofst = a /\ io.iao_max_size = SOME (Lit 32w)` by
    (qpat_x_assum `i.inst_opcode = ILOAD \/ _` strip_assume_tac >>
     gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >-
       (qexists_tac `F` >> simp[mem_read_ops_def]) >>
     qexists_tac `T` >> simp[mem_write_ops_def]) >>
  qexistsl_tac [`writing`, `io`] >> simp[] >>
  `eval_operand io.iao_ofst ss = SOME key /\
   eval_operand (Lit 32w) ss = SOME (32w:256 word)` by simp[eval_operand_def] >>
  `w2n (32w:256 word) = 32` by
    simp[dimword_def, fcpLib.INDEX_CONV ``dimindex (:256)``] >>
  drule_all source_memory_access_ranges >> Cases_on `writing` >> fs[]
QED

Theorem inl_reach_memory_inputs_shared:
  MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  inst_wf i /\ j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP M i.inst_operands /\ taint_ok fn tn i ss /\
  (!a y. MEM a i.inst_operands /\ eval_operand (M a) ts = SOME y /\
    (MEM i.inst_opcode [ILOAD;ISTORE] \/
     (FILTER ($= a) i.inst_operands = [a] ==>
      !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==>
           io.iao_ofst <> a)) ==>
    op_prov G a = NONE /\ ?x. eval_operand a ss = SOME x /\
                              word_agree_except (op_taint tn a) x y) /\
  (!writing io x y len.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME io /\
    eval_operand io.iao_ofst ss = SOME x /\
    eval_operand (M io.iao_ofst) ts = SOME y /\ op_taint tn io.iao_ofst = {} /\
    MEM (w2n x,len)
      ((if writing then source_memory_write_ranges else source_memory_read_ranges) i ss)
    ==> (len <> 0 /\ op_prov G io.iao_ofst = NONE ==> w2n x + len <= lo)) /\
  step_inst fuel C' j ts = OK tp ==>
  inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i ss j ts
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `IS_SOME (eval_operands j.inst_operands ts)` by
    (irule inl_reach_shared_step_operands_defined >> metis_tac[]) >>
  `!a. MEM a i.inst_operands ==>
    ?x y. eval_operand a ss = SOME x /\ eval_operand (M a) ts = SOME y /\
          op_prov G a = NONE /\ word_agree_except (op_taint tn a) x y` by
    (gen_tac >> strip_tac >>
     `?y. eval_operand (M a) ts = SOME y` by
       (`MEM (M a) j.inst_operands` by (simp[MEM_MAP] >> metis_tac[]) >>
        fs[eval_operands_IS_SOME_EVERY, EVERY_MEM] >>
        metis_tac[IS_SOME_EXISTS]) >>
     qpat_x_assum `!a y. _ ==> _ /\ ?x. _` (qspecl_then [`a`, `y`] mp_tac) >>
     simp[shared_scalar_position] >> metis_tac[]) >>
  `?a rest. i.inst_operands = a::rest` by
    (qpat_x_assum `MEM _ _` mp_tac >> simp[MEM] >> strip_tac >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  `op_taint tn a = {}` by
    (Cases_on `MEM i.inst_opcode [SLOAD;TLOAD;ILOAD]` >-
       (`~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
          (qpat_x_assum `MEM _ [SLOAD;TLOAD;ILOAD]` mp_tac >> simp[MEM] >>
           strip_tac >> simp[]) >>
        `MEM a i.inst_operands` by simp[] >>
        drule_all ld_numeric_operand_untainted >> simp[]) >>
     `MEM i.inst_opcode [MSTORE;SSTORE;TSTORE;ISTORE] /\ ?v. i.inst_operands = [a;v]` by
       (qpat_x_assum `MEM _ [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE]` mp_tac >>
        fs[MEM] >> strip_tac >> gvs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
     drule_all ld_taint_store_address_clean >> simp[]) >>
  `?key. eval_operand a ss = SOME key /\ eval_operand (M a) ts = SOME key /\
         op_prov G a = NONE` by
    (qpat_x_assum `!a. MEM a _ ==> _` (qspec_then `a` mp_tac) >>
     simp[ld_word_agree_empty]) >>
  `!k. (i.inst_opcode = ILOAD \/ i.inst_opcode = ISTORE) /\ k < 32 ==>
       inl_memory_demand sites dyn lo {} (w2n key + k) (w2n key + k)` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `?vals. eval_operands i.inst_operands ss = SOME vals` by
       (irule (iffLR IS_SOME_EXISTS) >>
        pure_rewrite_tac[eval_operands_IS_SOME_EVERY, EVERY_MEM] >>
        rpt strip_tac >> first_x_assum drule >> simp[IS_SOME_EXISTS] >> metis_tac[]) >>
     drule_all shared_immutable_range >> strip_tac >>
     `w2n key + 32 <= lo` by
       (qpat_x_assum `!writing io x y len. _` irule >> simp[] >>
        qexistsl_tac [`io`, `writing`, `key`] >> simp[]) >>
     `w2n key + k < lo` by decide_tac >> simp[inl_memory_demand_def]) >>
  qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
  gvs[inl_reach_memory_inputs_def, inst_wf_def, LENGTH_EQ_NUM_compute,
      eval_operands_def] >>
  rename1 `i.inst_operands = [a;v]` >>
  qpat_x_assum `!a. _ ==> ?x y. _` (qspec_then `v` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `x` (qx_choose_then `y` strip_assume_tac)) >>
  qexistsl_tac [`key`, `x`, `y`] >> simp[]
QED
