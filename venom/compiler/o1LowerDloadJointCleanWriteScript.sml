(* Normal clean-payload memory-write family. *)
Theory o1LowerDloadJointCleanWrite
Ancestors
  ptrStaticDiscipline
  decodeAbortDefs
  o1SafeUpto
  o1LowerDloadPtrDiscipline o1LowerDloadJointRead1 o1LowerDloadShared
  o1LowerDloadJointRangeCopy o1LowerDloadJointRelation o1LowerDloadJointScalar
  o1LowerDloadJointMemoryWrite o1LowerDloadRangeTransport
  o1LowerDloadOccurrence o1LowerDloadEnvironment o1LowerDloadRelocationKernel
  o1LowerDloadOpaque ptrDiscipline pointerConfinedDefs memLocDefs
  unitShapeDefs o1PassContract contextCodegenRel codegenRel venomInst venomWf
  venomState venomExecSemantics words finite_map pred_set list o2PtrRow

Theorem ld_joint_clean_write_data_scalar:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==> ptr_addr_only v inst) /\
  (((inst.inst_opcode = CALLDATACOPY \/ inst.inst_opcode = CODECOPY \/
     inst.inst_opcode = RETURNDATACOPY \/ inst.inst_opcode = DLOADBYTES) /\
     inst.inst_operands = [dst;src;sz] /\ MEM op [src;sz]) \/
   (inst.inst_opcode = MSTORE8 /\ inst.inst_operands = [dst;op]) \/
   (inst.inst_opcode = EXTCODECOPY /\ inst.inst_operands = [addr;dst;src;sz] /\
     MEM op [addr;src;sz])) ==>
  eval_operand op s = eval_operand op t
Proof
  rpt gen_tac >> disch_then strip_assume_tac >>
  `MEM op inst.inst_operands` by gvs[MEM] >>
  `op_prov G op = NONE` by
    (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
     Cases_on `FLOOKUP G v` >> simp[] >>
     `v IN FDOM G` by metis_tac[FLOOKUP_DEF, optionTheory.NOT_NONE_SOME] >>
     qpat_x_assum `!v. _ ==> ptr_addr_only v inst` (qspec_then `v` mp_tac) >>
     Cases_on `dst = Var v` >> Cases_on `src = Var v` >>
     Cases_on `sz = Var v` >> Cases_on `addr = Var v` >>
     gvs[ptr_addr_only_def, mem_write_ops_def, mem_read_ops_def] >>
     rpt strip_tac >> gvs[]) >>
  `op_taint tn op = {}` by
    (qpat_assum `ptr_state_ok _ _ _ _ _ _` mp_tac >>
     gvs[ptr_state_ok_def, taint_ok_def] >> metis_tac[]) >>
  drule ld_core_nonaddress_operand >> disch_then irule >> metis_tac[]
QED

Theorem ld_joint_clean_write_scalar:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==> ptr_addr_only v inst) /\
  (((inst.inst_opcode = CALLDATACOPY \/ inst.inst_opcode = CODECOPY \/
     inst.inst_opcode = RETURNDATACOPY) /\
     inst.inst_operands = [dst;src;sz] /\ MEM op [src;sz]) \/
   (inst.inst_opcode = MSTORE8 /\ inst.inst_operands = [dst;op]) \/
   (inst.inst_opcode = EXTCODECOPY /\ inst.inst_operands = [addr;dst;src;sz] /\
     MEM op [addr;src;sz])) ==>
  eval_operand op s = eval_operand op t
Proof
  strip_tac >> irule ld_joint_clean_write_data_scalar >> metis_tac[]
QED

Theorem ld_joint_clean_write_payload_fields:
  ld_joint_core fl lo D owners B H G sites func tn s t ==>
  s.vs_call_ctx.cc_calldata = t.vs_call_ctx.cc_calldata /\
  s.vs_code = t.vs_code /\ s.vs_returndata = t.vs_returndata /\
  s.vs_data_section = t.vs_data_section /\
  (!addr. (lookup_account addr s.vs_accounts).code =
          (lookup_account addr t.vs_accounts).code)
Proof
  strip_tac >>
  `ld_joint_local_fields s t /\
   ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
   s.vs_returndata = t.vs_returndata` by
    fs[ld_joint_core_def] >>
  drule ld_shared_account_observations >>
  fs[ld_joint_local_fields_def]
QED

Theorem ld_joint_clean_write_destination:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\ ~in_revert_forward fn s /\
  (((inst.inst_opcode = CALLDATACOPY \/ inst.inst_opcode = CODECOPY \/
     inst.inst_opcode = RETURNDATACOPY \/ inst.inst_opcode = DLOADBYTES) /\
     inst.inst_operands = [dst;src;sz] /\ eval_operand src s = SOME r /\
     eval_operand sz s = SOME l /\ len=w2n l) \/
   (inst.inst_opcode = MSTORE8 /\ inst.inst_operands = [dst;value] /\
     eval_operand value s = SOME v /\ len=1) \/
   (inst.inst_opcode = EXTCODECOPY /\ inst.inst_operands = [addr;dst;src;sz] /\
     eval_operand addr s = SOME av /\ eval_operand src s = SOME r /\
     eval_operand sz s = SOME l /\ len=w2n l)) /\
  eval_operand dst s = SOME d ==>
  ?d'. eval_operand dst t = SOME d' /\
    (len=0 \/ (w2n d=w2n d' /\ (w2n d+len<=lo \/
       fl<=w2n d /\ w2n d+len<=dimword (:256))) \/
     (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+len<=z /\
                    w2n d=b+j /\ w2n d'=c+j))
Proof
  strip_tac >>
  `taint_ok fn tn inst s` by fs[ptr_state_ok_def] >>
  `op_taint tn dst = {}` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> gvs[taint_ok_def] >> metis_tac[]) >>
  drule ld_core_write_operand_range >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >> disch_then irule >> simp[] >>
  gvs[mem_write_ops_def, source_memory_write_ranges_def,
      fixed_source_write_range_def, sized_source_write_range_def,
      retpc_use_ok_def, eval_operand_def] >> metis_tac[]
QED

Theorem ld_joint_clean_write_execution:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==> ptr_addr_only v inst) /\ ~in_revert_forward fn s /\
  MEM inst.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;EXTCODECOPY;DLOADBYTES] /\
  step_inst fuel C inst s = OK s1 ==>
  ?p q xs. s1 = write_memory_with_expansion p xs s /\
    step_inst fuel C' inst t = OK (write_memory_with_expansion q xs t) /\
    source_memory_write_ranges inst s = [(p,LENGTH xs)] /\
    (LENGTH xs=0 \/ (p=q /\ (p+LENGTH xs<=lo \/
       fl<=p /\ p+LENGTH xs<=dimword (:256))) \/
     (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+LENGTH xs<=z /\
                    p=b+j /\ q=c+j))
Proof
  strip_tac >>
  `s.vs_call_ctx.cc_calldata = t.vs_call_ctx.cc_calldata /\
   s.vs_code = t.vs_code /\ s.vs_returndata = t.vs_returndata /\
   s.vs_data_section = t.vs_data_section /\
   (!addr. (lookup_account addr s.vs_accounts).code =
           (lookup_account addr t.vs_accounts).code)` by
    metis_tac[ld_joint_clean_write_payload_fields] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  fs[] >>
  (simp[step_inst_non_invoke] >>
   asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
   simp[exec_write2_def, AllCaseEqs()] >> strip_tac >> gvs[]) 
  >~ [`inst.inst_opcode = MSTORE8`]
  >- (rename [`inst.inst_operands = [dop;vop]`,
              `eval_operand dop s = SOME d`, `eval_operand vop s = SOME v`] >>
      `eval_operand vop s = eval_operand vop t` by
        (drule ld_joint_clean_write_data_scalar >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >> disch_then irule >> simp[] >> metis_tac[]) >>
      `?d'. eval_operand dop t = SOME d' /\
        ((w2n d=w2n d' /\ (w2n d+1<=lo \/
           fl<=w2n d /\ w2n d+1<=dimword (:256))) \/
         (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+1<=z /\
                        w2n d=b+j /\ w2n d'=c+j))` by
        (drule ld_joint_clean_write_destination >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >> simp[] >> metis_tac[]) >>
      `eval_operand vop t = SOME v` by metis_tac[] >>
      qexistsl_tac [`w2n d`,`w2n d'`,`[w2w v : word8]`] >>
      gvs[mstore8_def, write_memory_with_expansion_def,
           source_memory_write_ranges_def, fixed_source_write_range_def] >> metis_tac[w2n_11])
  >~ [`inst.inst_opcode = EXTCODECOPY`]
  >- suspend "extcopy"
  >> rename [`inst.inst_operands = [dop;rop;lop]`,
             `eval_operand dop s = SOME d`, `eval_operand rop s = SOME r`,
             `eval_operand lop s = SOME l`] >>
  `eval_operand rop t = SOME r /\ eval_operand lop t = SOME l` by
    (`eval_operand rop s = eval_operand rop t /\
      eval_operand lop s = eval_operand lop t` by
       (conj_tac >> drule ld_joint_clean_write_data_scalar >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >> disch_then irule >>
        simp[] >> metis_tac[]) >> metis_tac[]) >>
  `?d'. eval_operand dop t = SOME d' /\
    (w2n l=0 \/ (w2n d=w2n d' /\ (w2n d+w2n l<=lo \/
       fl<=w2n d /\ w2n d+w2n l<=dimword (:256))) \/
     (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+w2n l<=z /\
                    w2n d=b+j /\ w2n d'=c+j))` by
    (drule ld_joint_clean_write_destination >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >> disch_then irule >> simp[] >> metis_tac[]) >>
  qmatch_goalsub_abbrev_tac `write_memory_with_expansion (w2n d) bytes s` >>
  `LENGTH bytes = w2n l` by
    (simp[Abbr `bytes`, LENGTH_TAKE] >> gvs[] >> decide_tac) >>
  qexistsl_tac [`w2n d`,`w2n d'`,`bytes`] >>
  simp[Abbr `bytes`, source_memory_write_ranges_def, sized_source_write_range_def] >>
  gvs[LENGTH_TAKE] >> metis_tac[w2n_11]
QED

Resume ld_joint_clean_write_execution[extcopy]:
  rename [`inst.inst_operands = [aop;dop;rop;lop]`,
          `eval_operand aop s = SOME av`, `eval_operand dop s = SOME d`,
          `eval_operand rop s = SOME r`, `eval_operand lop s = SOME l`] >>
  `!op. MEM op [aop;rop;lop] ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> drule ld_joint_clean_write_data_scalar >>
     disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
     disch_then irule >> simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >> fs[MEM]) >>
  `eval_operand aop t = SOME av /\ eval_operand rop t = SOME r /\
   eval_operand lop t = SOME l` by metis_tac[MEM] >>
  `?d'. eval_operand dop t = SOME d' /\
    (w2n l=0 \/ (w2n d=w2n d' /\ (w2n d+w2n l<=lo \/
       fl<=w2n d /\ w2n d+w2n l<=dimword (:256))) \/
     (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+w2n l<=z /\
                    w2n d=b+j /\ w2n d'=c+j))` by
    (drule ld_joint_clean_write_destination >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >> disch_then irule >> simp[] >> metis_tac[]) >>
  qmatch_goalsub_abbrev_tac `write_memory_with_expansion (w2n d) bytes s` >>
  `LENGTH bytes = w2n l` by simp[Abbr `bytes`, LENGTH_TAKE] >>
  qexistsl_tac [`w2n d`,`w2n d'`,`bytes`] >>
  simp[Abbr `bytes`, source_memory_write_ranges_def, sized_source_write_range_def] >>
  gvs[LENGTH_TAKE] >> metis_tac[w2n_11]
QED

Finalise ld_joint_clean_write_execution

Theorem ld_mem_taint_clean_write:
  MEM inst.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;EXTCODECOPY;DLOADBYTES] /\
  source_memory_write_ranges inst s = [(p,LENGTH xs)] ==>
  mem_taint tn inst s (write_memory_with_expansion p xs s) =
    tn.t_mem DIFF {i | p<=i /\ i<p+LENGTH xs}
Proof
  strip_tac >>
  `written_taint tn inst s = {}` by
    (fs[] >> Cases_on `inst.inst_operands` >> simp[written_taint_def] >>
     rename1 `inst.inst_operands = _::rest` >> Cases_on `rest` >> simp[written_taint_def] >>
     rename1 `inst.inst_operands = _::_::rest2` >> Cases_on `rest2` >> simp[written_taint_def] >>
     rename1 `inst.inst_operands = _::_::_::rest3` >> Cases_on `rest3` >> simp[written_taint_def]) >>
  fs[] >>
  simp[mem_taint_def, step_writes_def, new_site_bytes_def,
       write_memory_with_expansion_def, range_bytes_def] >>
  simp[EXTENSION, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem ld_joint_clean_write_data_step:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==> ptr_addr_only v inst) /\ ~in_revert_forward fn s /\
  MEM inst.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;EXTCODECOPY;DLOADBYTES] /\
  step_inst fuel C inst s = OK s1 ==>
  ?t1. step_inst fuel C' inst t = OK t1 /\
    ld_memory_agree sites lo (mem_taint tn inst s s1)
      s1.vs_memory t1.vs_memory /\
    ld_dyn_agree fl (mem_taint tn inst s s1)
      s1.vs_memory t1.vs_memory /\
    (?ms mt. s1 = s with vs_memory := ms /\ t1 = t with vs_memory := mt)
Proof
  strip_tac >> drule_all ld_joint_clean_write_execution >>
  disch_then (qspec_then `C'` mp_tac) >>
  disch_then (qx_choose_then `p` (qx_choose_then `q` (qx_choose_then `xs` assume_tac))) >>
  gnvs[] >>
  `ld_memory_agree sites lo tn.t_mem s.vs_memory t.vs_memory /\
   ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo owners /\
   ld_dyn_agree fl tn.t_mem s.vs_memory t.vs_memory /\
   ld_dyn_floor_ok fl lo sites (FEMPTY : (num # num) |-> (num # num))` by
    fs[ld_joint_core_def] >>
  `lo <= fl /\ !id b c z. FLOOKUP sites id = SOME (b,c,z) ==>
     b+z <= fl /\ c+z <= fl` by
    (fs[ld_dyn_floor_ok_def] >> metis_tac[]) >>
  `mem_taint tn inst s (write_memory_with_expansion p xs s) =
    tn.t_mem DIFF {i | p<=i /\ i<p+LENGTH xs}` by
    (irule ld_mem_taint_clean_write >> simp[]) >>
  asm_rewrite_tac[] >>
  `ld_memory_agree sites lo (tn.t_mem DIFF {i | p<=i /\ i<p+LENGTH xs})
     (write_memory_with_expansion p xs s).vs_memory
     (write_memory_with_expansion q xs t).vs_memory /\
   ld_dyn_agree fl (tn.t_mem DIFF {i | p<=i /\ i<p+LENGTH xs})
     (write_memory_with_expansion p xs s).vs_memory
     (write_memory_with_expansion q xs t).vs_memory` by
    (* the write's cases: empty, fixed, dynamic region, site.  fs, not gvs:
       gvs would also case-split the opcode disjunction *)
    (qpat_assum `s1 = _ /\ _` (strip_assume_tac o last o CONJUNCTS) >>
     rpt (qpat_x_assum `LENGTH xs = 0`
            (assume_tac o REWRITE_RULE [listTheory.LENGTH_NIL])) >>
     rpt (qpat_x_assum `xs = []` SUBST_ALL_TAC) >>
     rpt (qpat_x_assum `p = q` SUBST_ALL_TAC) >>
     rpt conj_tac >>
     FIRST [
       irule ld_memory_agree_empty_write >> fs[] >> NO_TAC,
       fs[ptrDisciplineTheory.ld_dyn_agree_def,
          regularCallEmitSimTheory.read_byte_write_memory_with_expansion] >> NO_TAC,
       drule_at (Pat `ld_joint_geometry _ _ _ _`) ld_memory_agree_clean_write >>
         disch_then irule >> simp[] >> NO_TAC,
       irule ld_dyn_agree_clean_write_below >> simp[] >> decide_tac,
       drule_at (Pat `ld_dyn_floor_ok _ _ _ _`) ld_memory_agree_clean_write_dyn >>
         disch_then irule >> simp[] >> NO_TAC,
       irule ld_dyn_agree_clean_write_same >> simp[] >> NO_TAC,
       drule_at (Pat `ld_joint_geometry _ _ _ _`) ld_memory_agree_clean_write >>
         disch_then irule >> metis_tac[],
       `b+z <= fl /\ c+z <= fl` by metis_tac[] >>
         irule ld_dyn_agree_clean_write_below >> simp[] >> decide_tac,
       fn (g as (_, w)) => (print ("ld_joint_clean_write_step: no case closes " ^
           term_to_string w ^ "\n"); NO_TAC g)]) >>
  conj_tac >- fs[] >> conj_tac >- fs[] >>
  qexistsl_tac [`(write_memory_with_expansion p xs s).vs_memory`,
                `(write_memory_with_expansion q xs t).vs_memory`] >>
  simp[write_memory_with_expansion_def]
QED

Theorem ld_joint_clean_write_step:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==> ptr_addr_only v inst) /\ ~in_revert_forward fn s /\
  MEM inst.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;EXTCODECOPY] /\
  step_inst fuel C inst s = OK s1 ==>
  ?t1. step_inst fuel C' inst t = OK t1 /\
    ld_memory_agree sites lo (mem_taint tn inst s s1)
      s1.vs_memory t1.vs_memory /\
    ld_dyn_agree fl (mem_taint tn inst s s1)
      s1.vs_memory t1.vs_memory /\
    (?ms mt. s1 = s with vs_memory := ms /\ t1 = t with vs_memory := mt)
Proof
  strip_tac >>
  `MEM inst.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;EXTCODECOPY;DLOADBYTES]` by
    fs[MEM] >>
  drule_all ld_joint_clean_write_data_step >> disch_then (qspec_then `C'` ACCEPT_TAC)
QED

Theorem ld_joint_clean_write_next:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ o1_ctx_shape C /\
  ptr_discipline_upto F lo ncut C vs /\ gas_cut ncut vs s /\ opaque_use_ok fn /\
  active_inst fn inst s /\
  MEM inst.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;EXTCODECOPY] /\
  ~in_revert_forward fn s /\ step_inst fuel C inst s = OK s1 /\
  active_inst fn inst2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?t1 u fn'. step_inst fuel C' inst t = OK t1 /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    ld_joint_control u fn fn' s t /\ active_inst fn' inst t /\
    ld_joint_boundary vs C C' lo D stk PG (step_prov PG G inst s1)
      (step_taint inst s s1 tn) fn inst2
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
      n a U B HP (occurrence_step a HP H inst s1) sites X ts
Proof
  strip_tac >> drule ld_joint_address_operand_premises >>
  disch_then (drule_at (Pat `ptr_discipline_upto _ _ _ _ _`)) >>
  (impl_tac >- gvs[retpc_use_ok_def, pure_decode_opcode_def, operand_only_opcode_def,
                   is_pointer_preserving_op_def]) >>
  strip_tac >> drule_all ld_joint_clean_write_step >>
  disch_then (qspec_then `C'` strip_assume_tac) >>
  `occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H` by
    metis_tac[ld_joint_source] >>
  `occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s` by
    gvs[ld_joint_boundary_def] >>
  `MEM fn C.ctx_functions` by
    (drule occ_frame_reachable_annotation >> simp[]) >>
  `fn_inst_wf fn` by (fs[o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >> metis_tac[]) >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, active_inst_def] >> metis_tac[MEM_EL]) >>
  `inst.inst_outputs = []` by (fs[] >> gvs[inst_wf_def]) >>
  `~MEM inst.inst_opcode [DLOAD;DLOADBYTES] /\
   ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    (fs[] >> gvs[is_terminator_def]) >>
  `step_prov PG G inst s1 = G /\ occurrence_step a HP H inst s1 = H` by
    simp[step_prov_def, occurrence_step_def, set_prov_def, DRESTRICT_UNIV] >>
  `occ_frame_reachable vs C stk PG G (step_taint inst s s1 tn) fn inst2
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) n a U B HP H` by
    (drule_all occ_frame_reachable_next >> simp[occurrence_sites_step_def] >> gvs[]) >>
  `occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G
     (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
    (drule occurrence_annotation_next >>
     disch_then (qspecl_then [`s1`,`inst`,`SUC s.vs_inst_idx`,`fuel`,`C`] mp_tac) >>
     simp[occurrence_sites_step_def] >> gvs[]) >>
  qexists_tac `t1` >> simp[IgnAsm `s1 = _`, IgnAsm `t1 = _`] >>
  irule ld_joint_memory_update_next >> gvs[step_taint_def] >>
  (conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
   qexists_tac `tn` >> simp[] >>
   gvs[set_var_taint_def, store_taint_def, adopt_reset_def, imm_taint_def, DRESTRICT_UNIV])
QED
