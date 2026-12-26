Theory functionInlinerSiteReachMemoryBytes
Ancestors
  ptrStaticDiscipline
  functionInlinerSiteReachMemoryStep functionInlinerSiteReachSync
  functionInlinerSiteRel lowerDloadSafetyValues ptrDiscipline memLocDefs o2PtrRow
  contextCodegenRel codegenRel venomExecSemantics venomState venomWf venomInst
  list words option pred_set arithmetic
Libs
  stepInstBaseLib

(* Even zero-length copies evaluate every operand. Only the RETURNDATACOPY
   bounds check can reject a fully evaluated list in this family. *)
Theorem inl_reach_byte_step_operands_defined:
  MEM i.inst_opcode [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  LENGTH j.inst_operands = LENGTH i.inst_operands /\ inst_wf i /\
  j.inst_opcode = i.inst_opcode /\ step_inst fuel C j t = OK tp ==>
  !a. MEM a j.inst_operands ==> IS_SOME (eval_operand a t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `j.inst_opcode <> INVOKE` by (Cases_on `i.inst_opcode` >> gvs[]) >>
  `step_inst_base j t = OK tp` by fs[step_inst_non_invoke] >>
  qpat_x_assum `step_inst _ _ _ _ = _` kall_tac >>
  `IS_SOME (eval_operands j.inst_operands t)` suffices_by
    simp[eval_operands_IS_SOME_EVERY, EVERY_MEM] >>
  Cases_on `i.inst_opcode` >> gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  stepInstBaseLib.with_opcode_clause
    (fn clauses => gvs (clauses @ [exec_read1_def, exec_write2_def,
                                   eval_operands_def, AllCaseEqs()]))
QED

(* Exact list layouts identify scalar slots even when their operand is
   syntactically the same as an offset in another slot. *)
fun byte_scalar_tac a =
  qpat_assum `!a. MEM a i.inst_operands /\ _ ==> !x y. _`
    (qspec_then a mp_tac) >>
  (impl_tac >- (
     simp[Excl "FILTER", ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def] >>
     rpt strip_tac >> gvs[Excl "FILTER", AllCaseEqs()] >>
     FIRST [qpat_x_assum `FILTER _ _ = _` mp_tac,
            qpat_x_assum `LENGTH _ = _` mp_tac] >>
     simp[FILTER] >> rpt IF_CASES_TAC >> gvs[])) >>
  simp[ld_word_agree_empty]

fun byte_values_tac a =
  qpat_assum `!a. MEM a i.inst_operands ==> ?x y. _` (qspec_then a mp_tac) >> simp[]

fun byte_clean_tac a =
  qpat_assum `taint_ok _ _ _ _` (mp_tac o CONJUNCT1 o REWRITE_RULE[taint_ok_def]) >>
  disch_then (qspec_then a mp_tac) >> simp[]

fun byte_demand_tac wr len =
  rpt strip_tac >>
  qpat_assum `!writing n io x y k. _` (qspecl_then [wr,len] (fn th =>
    let val tac = irule (SIMP_RULE bool_ss [] th)
    in tac ORELSE (once_rewrite_tac[ADD_COMM] >> tac) end)) >>
  gvs[mem_read_ops_def, mem_write_ops_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def, fixed_source_write_range_def,
       sized_source_write_range_def]

val byte_copy_arguments_tac =
  (`?p q. eval_operand d ss = SOME p /\ eval_operand (M d) ts = SOME q` by byte_values_tac `d`) >>
  (`?r u. eval_operand a ss = SOME r /\ eval_operand (M a) ts = SOME u` by byte_values_tac `a`) >>
  (`?n m. eval_operand b ss = SOME n /\ eval_operand (M b) ts = SOME m` by byte_values_tac `b`) >>
  (`op_taint tn d = {}` by byte_clean_tac `d`) >>
  (`op_taint tn a = {}` by byte_clean_tac `a`) >>
  (`op_taint tn b = {}` by byte_clean_tac `b`) >>
  (`n = m` by byte_scalar_tac `b`)

Triviality byte_inputs_from_scalar_values:
  MEM i.inst_opcode [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  inst_wf i /\ j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP M i.inst_operands /\
  taint_ok (fn : ir_function) tn i ss /\
  (!a. MEM a i.inst_operands ==> ?x y.
     eval_operand a ss = SOME x /\ eval_operand (M a) ts = SOME y) /\
  (!a. MEM a i.inst_operands /\
       (FILTER ($= a) i.inst_operands = [a] ==>
        !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> a) /\
       (!v. a = Var v ==> ~ptr_addr_only v i) ==>
       !x y. eval_operand a ss = SOME x /\ eval_operand (M a) ts = SOME y ==>
         word_agree_except (op_taint tn a) x y) /\
  (!writing n io x y k.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME io /\
    eval_operand io.iao_ofst ss = SOME x /\ eval_operand (M io.iao_ofst) ts = SOME y /\
    op_taint tn io.iao_ofst = {} /\
    MEM (w2n x,n) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i ss) /\
    k < n ==> R (w2n x+k) (w2n y+k)) ==>
  inl_reach_memory_inputs R tn i ss j ts
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = MLOAD`
  >- (`?d v. i.inst_operands = [d] /\ i.inst_outputs = [v]` by
        fs[inst_wf_def,LENGTH_EQ_NUM_compute] >>
      `?p q. eval_operand d ss = SOME p /\ eval_operand (M d) ts = SOME q` by
        byte_values_tac `d` >>
      `op_taint tn d = {}` by fs[taint_ok_def] >>
      `!k. k < 32 ==> R (w2n p+k) (w2n q+k)` by byte_demand_tac `F` `32` >>
      gvs[inl_reach_memory_inputs_def,eval_operands_def]) >>
  Cases_on `i.inst_opcode = MSTORE`
  >- (`?d a. i.inst_operands = [d;a] /\ i.inst_outputs = []` by
        fs[inst_wf_def,LENGTH_EQ_NUM_compute] >>
      `?p q. eval_operand d ss = SOME p /\ eval_operand (M d) ts = SOME q` by
        byte_values_tac `d` >>
      `?x y. eval_operand a ss = SOME x /\ eval_operand (M a) ts = SOME y` by
        byte_values_tac `a` >>
      `op_taint tn d = {}` by byte_clean_tac `d` >>
      `word_agree_except (op_taint tn a) x y` by byte_scalar_tac `a` >>
      `!k. k < 32 ==> R (w2n p+k) (w2n q+k)` by byte_demand_tac `T` `32` >>
      gvs[inl_reach_memory_inputs_def]) >>
  Cases_on `i.inst_opcode = MSTORE8`
  >- (`?d a. i.inst_operands = [d;a] /\ i.inst_outputs = []` by
        fs[inst_wf_def,LENGTH_EQ_NUM_compute] >>
      `?p q. eval_operand d ss = SOME p /\ eval_operand (M d) ts = SOME q` by
        byte_values_tac `d` >>
      `?x y. eval_operand a ss = SOME x /\ eval_operand (M a) ts = SOME y` by
        byte_values_tac `a` >>
      `op_taint tn d = {}` by byte_clean_tac `d` >>
      `op_taint tn a = {}` by byte_clean_tac `a` >>
      `x = y` by byte_scalar_tac `a` >>
      `R (w2n p+0) (w2n q+0)` by byte_demand_tac `T` `1` >>
      gvs[inl_reach_memory_inputs_def,eval_operands_def]) >>
  Cases_on `i.inst_opcode = MCOPY`
  >- (`?d a b. i.inst_operands = [d;a;b] /\ i.inst_outputs = []` by
        fs[inst_wf_def,LENGTH_EQ_NUM_compute] >>
      byte_copy_arguments_tac >>
      `!k. k < w2n n ==> R (w2n p+k) (w2n q+k)` by byte_demand_tac `T` `w2n n` >>
      `!k. k < w2n n ==> R (w2n r+k) (w2n u+k)` by byte_demand_tac `F` `w2n n` >>
      gvs[inl_reach_memory_inputs_def,eval_operands_def]) >>
  Cases_on `i.inst_opcode = EXTCODECOPY`
  >- (`?c d a b. i.inst_operands = [c;d;a;b] /\ i.inst_outputs = []` by
        fs[inst_wf_def,LENGTH_EQ_NUM_compute] >>
      byte_copy_arguments_tac >>
      `?x y. eval_operand c ss = SOME x /\ eval_operand (M c) ts = SOME y` by
        byte_values_tac `c` >>
      `op_taint tn c = {}` by byte_clean_tac `c` >>
      `r = u` by byte_scalar_tac `a` >>
      `x = y` by byte_scalar_tac `c` >>
      `!k. k < w2n n ==> R (w2n p+k) (w2n q+k)` by byte_demand_tac `T` `w2n n` >>
      gvs[inl_reach_memory_inputs_def,eval_operands_def]) >>
  Cases_on `i.inst_opcode` >> gvs[MEM] >>
  `?d a b. i.inst_operands = [d;a;b] /\ i.inst_outputs = []` by
    fs[inst_wf_def,LENGTH_EQ_NUM_compute] >>
  byte_copy_arguments_tac >>
  `r = u` by byte_scalar_tac `a` >>
  `!k. k < w2n n ==> R (w2n p+k) (w2n q+k)` by byte_demand_tac `T` `w2n n` >>
  gvs[inl_reach_memory_inputs_def,eval_operands_def]
QED

Theorem inl_reach_byte_inputs_from_values_addr_only:
  MEM i.inst_opcode [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;
                     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  inst_wf i /\ j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP M i.inst_operands /\
  taint_ok (fn : ir_function) tn i ss /\
  (!a. MEM a i.inst_operands ==> ?x y.
     eval_operand a ss = SOME x /\ eval_operand (M a) ts = SOME y) /\
  (!a. MEM a i.inst_operands /\
       (!v. a = Var v ==> ~ptr_addr_only v i) ==>
       !x y. eval_operand a ss = SOME x /\ eval_operand (M a) ts = SOME y ==>
         word_agree_except (op_taint tn a) x y) /\
  (!writing n io x y k.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME io /\
    eval_operand io.iao_ofst ss = SOME x /\ eval_operand (M io.iao_ofst) ts = SOME y /\
    op_taint tn io.iao_ofst = {} /\
    MEM (w2n x,n) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i ss) /\
    k < n ==> R (w2n x+k) (w2n y+k)) ==>
  inl_reach_memory_inputs R tn i ss j ts
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL byte_inputs_from_scalar_values) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  simp[]
QED

Theorem inl_reach_memory_inputs_bytes:
  MEM s.rc_inst.inst_opcode [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;
                       RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
    inst_wf s.rc_inst /\ t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\ t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
    taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state /\
    (!a y. MEM a s.rc_inst.inst_operands /\ eval_operand ((inl_map_operand w.rw_frame.if_var) a) t.rc_state = SOME y ==>
      ?x. eval_operand a s.rc_state = SOME x) /\
    (!a y. MEM a s.rc_inst.inst_operands /\ eval_operand ((inl_map_operand w.rw_frame.if_var) a) t.rc_state = SOME y /\
      (MEM s.rc_inst.inst_opcode [ILOAD;ISTORE] \/
       (FILTER ($= a) s.rc_inst.inst_operands = [a] ==>
        !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==> io.iao_ofst <> a)) ==>
      (?x. eval_operand a s.rc_state = SOME x /\ word_agree_except (op_taint s.rc_taint a) x y) /\
      op_prov s.rc_prov a = NONE) /\
    (!writing io x y len.
      (if writing then mem_write_ops s.rc_inst else mem_read_ops s.rc_inst) = SOME io /\
      eval_operand io.iao_ofst s.rc_state = SOME x /\ eval_operand ((inl_map_operand w.rw_frame.if_var) io.iao_ofst) t.rc_state = SOME y /\
      op_taint s.rc_taint io.iao_ofst = {} /\
      MEM (w2n x,len)
        ((if writing then source_memory_write_ranges else source_memory_read_ranges) s.rc_inst s.rc_state) ==>
      (len <> 0 /\ op_prov s.rc_prov io.iao_ofst = NONE ==> w2n x + len <= lo) /\
      !k m. k < len /\ w2n x+k NOTIN m ==> (inl_memory_demand w.rw_sites w.rw_dyn lo) m (w2n x+k) (w2n y+k)) /\
    step_inst fuel C' t.rc_inst t.rc_state = OK tp ==>
    inl_reach_memory_inputs ((inl_memory_demand w.rw_sites w.rw_dyn lo) {}) s.rc_taint s.rc_inst s.rc_state t.rc_inst t.rc_state
Proof
  simp_tac bool_ss [LET_THM] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `LENGTH t.rc_inst.inst_operands = LENGTH s.rc_inst.inst_operands` by simp[] >>
  `!a. MEM a t.rc_inst.inst_operands ==> IS_SOME (eval_operand a t.rc_state)` by
    metis_tac[inl_reach_byte_step_operands_defined] >>
  irule byte_inputs_from_scalar_values >> asm_simp_tac bool_ss [] >>
  reverse conj_tac >- (qexists_tac `s.rc_fn` >> simp[]) >>
  qexists_tac `inl_map_operand w.rw_frame.if_var` >> asm_simp_tac bool_ss [] >>
  conj_tac >- metis_tac[NOT_IN_EMPTY] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!a y. _ ==> (?x. _ /\ word_agree_except _ x y) /\ _`
        (qspecl_then [`a`,`y`] mp_tac) >>
      (impl_tac >- metis_tac[]) >> simp[]) >>
  qx_gen_tac `a` >> strip_tac >>
  `MEM (inl_map_operand w.rw_frame.if_var a) t.rc_inst.inst_operands` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  first_x_assum (drule_then mp_tac) >> simp[IS_SOME_EXISTS] >> metis_tac[]
QED
