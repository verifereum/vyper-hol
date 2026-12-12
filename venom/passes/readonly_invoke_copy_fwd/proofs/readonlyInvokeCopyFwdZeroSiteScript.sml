Theory readonlyInvokeCopyFwdZeroSite
Ancestors
  readonlyInvokeCopyFwdExecutionBoundary readonlyInvokeCopyFwdPlan
  readonlyInvokeCopyFwdOpaque readonlyInvokeCopyFwdOpaqueReturn
  readonlyInvokeCopyFwdRel readonlyInvokeCopyFwdValues
  readonlyInvokeCopyFwdHistoryAbort
  readonlyInvokeCopyFwdExecutionSteps readonlyInvokeCopyFwdExecution
  readonlyInvokeCopyFwdAnalyzedOrigins readonlyInvokeCopyFwdAlignedOrigins
  readonlyInvokeCopyFwdEndpointBounds
  lowerDloadPtrDynamicSupport contextCodegenRel ptrDiscipline pointerConfinedDefs
  o1PassContract unitShapeDefs taintAgree o1LowerDloadRelocationKernel
  frameRelocationGuardedValues
  decodeAbortDefs decodeAbortBlock
  venomExecSemantics venomExecProofs venomInstProofs venomInstProofs1
  venomState venomInst finite_map list rich_list pred_set words pair
Libs
  stepInstBaseLib wordsLib

Definition ricf_zero_site_val_ok_def:
  ricf_zero_site_val_ok (p:(num # num) option) (x:bytes32) y <=>
    !b. p = SOME (b,0) /\ b < 2 ** 254 ==>
        ?r. r < 2 ** 254 /\ y = x + n2w r - n2w b
End

Definition ricf_zero_site_frame_ok_def:
  ricf_zero_site_frame_ok PG G s t <=>
    (!v x y. lookup_var v s = SOME x /\ lookup_var v t = SOME y ==>
       ricf_zero_site_val_ok (FLOOKUP G v) x y) /\
    (!j. j < LENGTH s.vs_params /\ j < LENGTH t.vs_params /\ j < LENGTH PG ==>
       ricf_zero_site_val_ok (EL j PG) (EL j s.vs_params) (EL j t.vs_params))
End

Definition ricf_zero_site_boundary_ok_def:
  ricf_zero_site_boundary_ok mid_of PG G fn s t <=>
    !s1 t1 inst.
      enters_block fn s s1 /\ enters_block (mid_of fn) t t1 /\
      active_inst fn inst s1 ==>
      ricf_zero_site_frame_ok PG G s1 t1
End

Theorem ricf_zero_site_initial:
  ricf_zero_site_boundary_ok mid_of [] FEMPTY fn s t
Proof
  simp[ricf_zero_site_boundary_ok_def, ricf_zero_site_frame_ok_def,
       ricf_zero_site_val_ok_def]
QED

Theorem ricf_zero_site_val_refl:
  ricf_zero_site_val_ok p x x
Proof
  pure_rewrite_tac[ricf_zero_site_val_ok_def] >> rpt strip_tac >>
  qexists_tac `b` >> asm_rewrite_tac[WORD_ADD_SUB]
QED

Theorem ricf_zero_site_frame_fields:
  s'.vs_vars = s.vs_vars /\ t'.vs_vars = t.vs_vars /\
  s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params ==>
  (ricf_zero_site_frame_ok PG G s' t' <=> ricf_zero_site_frame_ok PG G s t)
Proof
  simp[ricf_zero_site_frame_ok_def, lookup_var_def]
QED

Theorem ricf_zero_site_frame_update:
  ricf_zero_site_frame_ok PG G s t /\ ricf_zero_site_val_ok p x y ==>
  ricf_zero_site_frame_ok PG (set_prov G [v] p)
    (update_var v x s) (update_var v y t)
Proof
  Cases_on `p` >> simp[set_prov_def, ricf_zero_site_frame_ok_def,
    lookup_var_def, update_var_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> Cases_on `v = v'` >>
  gvs[ricf_zero_site_val_ok_def] >> metis_tac[]
QED

Theorem ricf_zero_site_operand:
  ricf_zero_site_frame_ok PG G s t /\
  eval_operand op s = SOME x /\ eval_operand op t = SOME y ==>
  ricf_zero_site_val_ok (op_prov G op) x y
Proof
  Cases_on `op` >> simp[op_prov_def, eval_operand_def,
    ricf_zero_site_val_ok_def, ricf_zero_site_frame_ok_def] >> metis_tac[]
QED

Theorem ricf_zero_site_phis[local]:
  !ins PG G s t u w.
    s.vs_prev_bb = t.vs_prev_bb /\ ricf_zero_site_frame_ok PG G s t /\
    eval_phis s ins = OK u /\ eval_phis t ins = OK w ==>
    ricf_zero_site_frame_ok PG (phis_prov s.vs_prev_bb G ins) u w
Proof
  Induct >- simp[eval_phis_def, phis_prov_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `h.inst_opcode = PHI`
  >- (qpat_x_assum `eval_phis s (h::ins) = OK u`
        (mp_tac o ONCE_REWRITE_RULE [eval_phis_def]) >>
      qpat_x_assum `eval_phis t (h::ins) = OK w`
        (mp_tac o ONCE_REWRITE_RULE [eval_phis_def]) >>
      simp[AllCaseEqs()] >> rpt strip_tac >>
      gvs[eval_one_phi_def, AllCaseEqs()] >>
      drule_all ricf_zero_site_operand >> strip_tac >>
      simp[phis_prov_def, phi_prov_def] >>
      irule ricf_zero_site_frame_update >> metis_tac[]) >>
  gvs[eval_phis_def, phis_prov_def]
QED

Theorem ricf_zero_site_enter:
  ricf_zero_site_frame_ok PG G s t /\ ricf_function_edit fn (mid_of fn) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb ==>
  ricf_zero_site_boundary_ok mid_of PG (entry_prov fn s G) fn s t
Proof
  simp[ricf_zero_site_boundary_ok_def] >> rpt strip_tac >>
  qpat_x_assum `enters_block fn s s1` mp_tac >>
  qpat_x_assum `enters_block (mid_of fn) t t1` mp_tac >>
  simp[enters_block_def] >> rpt strip_tac >> gvs[] >>
  fs[ricf_function_edit_def, entry_prov_def] >>
  drule_all ricf_block_edits_lookup >> strip_tac >> gvs[] >>
  fs[ricf_block_edit_def] >> drule ricf_inst_edits_phis >> strip_tac >>
  `eval_phis t bb'.bb_instructions = OK s_phi` by metis_tac[] >>
  drule_all ricf_zero_site_phis >>
  simp[ricf_zero_site_frame_ok_def, lookup_var_def]
QED

Theorem ricf_zero_site_entry_phis[local]:
  s.vs_prev_bb = NONE /\ eval_phis s xs = OK u ==> u = s
Proof
  Cases_on `xs` >> simp[eval_phis_def, eval_one_phi_def, AllCaseEqs()] >>
  strip_tac >> gvs[]
QED

Theorem ricf_zero_site_call_boundary:
  setup_callee fn args s = SOME cs /\ setup_callee fn args' t = SOME ct /\
  (!j. j < LENGTH args /\ j < LENGTH args' /\ j < LENGTH PG ==>
     ricf_zero_site_val_ok (EL j PG) (EL j args) (EL j args')) ==>
  ricf_zero_site_boundary_ok mid_of PG FEMPTY fn cs ct
Proof
  rw[ricf_zero_site_boundary_ok_def] >>
  fs[enters_block_def] >> rpt strip_tac >>
  `cs.vs_prev_bb = NONE /\ ct.vs_prev_bb = NONE` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  imp_res_tac ricf_zero_site_entry_phis >>
  gvs[ricf_zero_site_frame_ok_def, ricf_zero_site_val_ok_def,
      lookup_var_def, setup_callee_def, AllCaseEqs()]
QED

Theorem ricf_zero_site_bind_output_other[local]:
  !outs vals s u v.
    bind_outputs outs vals s = SOME u /\ ~MEM v outs ==>
    lookup_var v u = lookup_var v s
Proof
  simp[bind_outputs_def] >> rpt strip_tac >> gvs[] >>
  irule dload_fold_outputs_unwritten >> simp[MAP_ZIP]
QED

Theorem ricf_zero_site_resume:
  ricf_zero_site_frame_ok PG G s t /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME u /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state t te)) = SOME v ==>
  ricf_zero_site_frame_ok PG (DRESTRICT G (COMPL (set outs)))
    (u with vs_inst_idx := i) (v with vs_inst_idx := i)
Proof
  strip_tac >>
  `u.vs_params = s.vs_params /\ v.vs_params = t.vs_params` by
    (imp_res_tac (Q.ISPEC `\st:venom_state. st.vs_params` bind_outputs_preserves |>
       SIMP_RULE (srw_ss()) [update_var_def]) >>
     Cases_on `ret.iret_adopt_fmp` >>
     fs[adopt_return_fmp_def, merge_callee_state_def]) >>
  gvs[ricf_zero_site_frame_ok_def] >> rpt strip_tac >>
  rename1 `lookup_var name (u with vs_inst_idx := i) = SOME x` >>
  Cases_on `MEM name outs` >- simp[FLOOKUP_DRESTRICT, ricf_zero_site_val_ok_def] >>
  `lookup_var name u = lookup_var name s /\
   lookup_var name v = lookup_var name t` by
    (imp_res_tac ricf_zero_site_bind_output_other >>
     Cases_on `ret.iret_adopt_fmp` >>
     fs[lookup_var_def, adopt_return_fmp_def, merge_callee_state_def]) >>
  gvs[lookup_var_def, FLOOKUP_DRESTRICT] >> metis_tac[]
QED

Theorem ricf_zero_site_frame_advance[local]:
  ricf_zero_site_frame_ok PG G s t /\
  u.vs_params = s.vs_params /\ v.vs_params = t.vs_params /\
  (!w. ~MEM w outs ==> lookup_var w u = lookup_var w s /\
                        lookup_var w v = lookup_var w t) /\
  (!w x y. MEM w outs /\ lookup_var w u = SOME x /\ lookup_var w v = SOME y ==>
     ricf_zero_site_val_ok (FLOOKUP (set_prov G outs p) w) x y) ==>
  ricf_zero_site_frame_ok PG (set_prov G outs p) u v
Proof
  simp[ricf_zero_site_frame_ok_def] >> rpt strip_tac >>
  rename1 `ricf_zero_site_val_ok (FLOOKUP (set_prov G outs p) w) x y` >>
  Cases_on `MEM w outs` >- metis_tac[] >>
  `FLOOKUP (set_prov G outs p) w = FLOOKUP G w` by
    (Cases_on `outs` >> Cases_on `p` >>
     fs[set_prov_def, FLOOKUP_DRESTRICT] >>
     rename1 `~MEM w rest` >> Cases_on `rest` >>
     fs[set_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE]) >>
  metis_tac[]
QED

Theorem ricf_zero_site_affine_base[local]:
  ricf_zero_site_val_ok p x y /\ ricf_zero_site_val_ok q a b /\
  (p = NONE ==> x = y) /\ (q = NONE ==> a = b) /\
  (p = NONE \/ q = NONE) /\ (~is_add ==> q = NONE) ==>
  ricf_zero_site_val_ok (case p of NONE => q | SOME site => p)
    (if is_add then x + a else x - a) (if is_add then y + b else y - b)
Proof
  Cases_on `p` >> Cases_on `q` >> Cases_on `is_add` >>
  simp_tac std_ss [ricf_zero_site_val_ok_def, optionTheory.option_case_def,
                   optionTheory.NOT_SOME_NONE, optionTheory.SOME_11] >>
  rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
  qexists_tac `r` >> asm_rewrite_tac[] >>
  wordsLib.WORD_DECIDE_TAC
QED

Theorem ricf_zero_site_clean_scalar[local]:
  ricf_opaque_frame_agree fn D X sites P0 G tn s t /\
  (!name. op = Var name ==> ~retpc_var fn name) /\
  op_prov G op = NONE /\ op_taint tn op = {} /\
  eval_operand op s = SOME x /\ eval_operand op t = SOME y ==>
  x = y
Proof
  strip_tac >> drule_all ricf_opaque_frame_operand >>
  simp[ricf_opaque_value_agree_def, ricf_is_zero_prov_def,
       ricf_value_agree_def, ld_value_agree_def, word_agree_except_empty]
QED

Theorem ricf_zero_site_affine_step[local]:
  ricf_zero_site_frame_ok PG G s t /\
  ricf_opaque_frame_agree fn D X sites P0 G tn s t /\
  fn_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\
  MEM inst (fn_insts fn) /\ opaque_use_ok fn /\ taint_ok fn tn inst s /\
  MEM inst.inst_opcode [ADD;SUB] /\
  step_inst k C inst s = OK u /\ step_inst m Ct inst t = OK v ==>
  ricf_zero_site_frame_ok PG (step_prov PG G inst u) u v
Proof
  strip_tac >>
  `?op1 op2 out x1 y1 x2 y2.
    inst.inst_operands = [op1;op2] /\ inst.inst_outputs = [out] /\
    eval_operand op1 s = SOME x1 /\ eval_operand op1 t = SOME y1 /\
    eval_operand op2 s = SOME x2 /\ eval_operand op2 t = SOME y2 /\
    u = update_var out (if inst.inst_opcode = ADD then x1+x2 else x1-x2) s /\
    v = update_var out (if inst.inst_opcode = ADD then y1+y2 else y1-y2) t` by
    (qpat_x_assum `step_inst k C inst s = OK u` mp_tac >>
     qpat_x_assum `step_inst m Ct inst t = OK v` mp_tac >>
     fs[MEM] >> strip_tac >> strip_tac >> gvs[step_inst_non_invoke] >>
     with_opcode_clause gvs >> gvs[exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  `(op_prov G op1 = NONE \/ op_prov G op2 = NONE) /\
   (inst.inst_opcode <> ADD ==> op_prov G op2 = NONE)` by
    (`affine_pointer_ops fn (ptr_roots P fn)` by metis_tac[fn_ptr_ok_def] >>
     fs[affine_pointer_ops_def, GSYM fn_pv_def, fn_insts_def,
        o1PassContractTheory.fn_insts_blocks_MEM] >>
     first_x_assum (drule_at (Pat `MEM _ _.bb_instructions`)) >>
     simp[] >> strip_tac >> Cases_on `op1` >> Cases_on `op2` >>
     gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF, MEM] >> metis_tac[]) >>
  `!op. MEM op inst.inst_operands ==>
     op_taint tn op = {} /\ (!name. op = Var name ==> ~retpc_var fn name)` by
    (rpt strip_tac >> fs[taint_ok_def, opaque_use_ok_def] >>
     first_x_assum drule >> simp[retpc_use_ok_def, MEM] >> gvs[MEM] >> metis_tac[]) >>
  `ricf_zero_site_val_ok (op_prov G op1) x1 y1 /\
   ricf_zero_site_val_ok (op_prov G op2) x2 y2 /\
   (op_prov G op1 = NONE ==> x1 = y1) /\ (op_prov G op2 = NONE ==> x2 = y2)` by
    (rpt conj_tac >> rpt strip_tac
     >- (irule (Q.INST [`PG` |-> `PG`] ricf_zero_site_operand) >> metis_tac[])
     >- (irule (Q.INST [`PG` |-> `PG`] ricf_zero_site_operand) >> metis_tac[])
     >- (irule (Q.INST [`op` |-> `op1`] ricf_zero_site_clean_scalar) >>
         gvs[MEM] >> metis_tac[])
     >- (irule (Q.INST [`op` |-> `op2`] ricf_zero_site_clean_scalar) >>
         gvs[MEM] >> metis_tac[])) >>
  `ricf_zero_site_val_ok
     (case op_prov G op1 of NONE => op_prov G op2 | SOME site => op_prov G op1)
     (if inst.inst_opcode = ADD then x1+x2 else x1-x2)
     (if inst.inst_opcode = ADD then y1+y2 else y1-y2)` by
    (mp_tac (Q.INST [`p` |-> `op_prov G op1`, `q` |-> `op_prov G op2`,
          `x` |-> `x1`, `y` |-> `y1`, `a` |-> `x2`, `b` |-> `y2`,
          `is_add` |-> `inst.inst_opcode = ADD`] ricf_zero_site_affine_base) >>
     metis_tac[]) >>
  `!p:(num # num) option. (case p of NONE => NONE | SOME site => SOME site) = p` by
    (Cases >> simp[]) >>
  `!p:(num # num) option. (case p of NONE => NONE | SOME site => p) = p` by
    (Cases >> simp[]) >>
  gvs[MEM, step_prov_def, out_prov_def, first_prov_def] >>
  irule ricf_zero_site_frame_update >> simp[] >>
  gvs[]
QED

Theorem ricf_zero_site_noninvoke:
  ricf_zero_site_frame_ok PG G s t /\
  ricf_opaque_frame_agree fn D X sites P0 G tn s t /\
  fn_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\
  MEM inst (fn_insts fn) /\ opaque_use_ok fn /\ taint_ok fn tn inst s /\
  inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> DALLOCA /\
  ~is_terminator inst.inst_opcode /\ ricf_inst_edit inst ti /\
  step_inst k C inst s = OK u /\ step_inst m Ct ti t = OK v ==>
  ricf_zero_site_frame_ok PG (step_prov PG G inst u) u v
Proof
  strip_tac >> Cases_on `MEM inst.inst_opcode [ADD;SUB]`
  >- (`ti = inst` by fs[ricf_inst_edit_def, MEM] >> gvs[] >>
      irule ricf_zero_site_affine_step >> simp[MEM] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = ASSIGN`
  >- (`ti = inst` by fs[ricf_inst_edit_def] >> gvs[step_inst_non_invoke] >>
      with_opcode_clause gvs >> gvs[exec_pure1_def, AllCaseEqs(), LET_THM] >>
      fs[step_prov_def, out_prov_def, first_prov_def] >>
      irule ricf_zero_site_frame_update >> simp[] >>
      drule_all ricf_zero_site_operand >> Cases_on `op_prov G op1` >> simp[]) >>
  Cases_on `inst.inst_opcode = PARAM`
  >- (`ti = inst` by fs[ricf_inst_edit_def] >> gvs[step_inst_non_invoke] >>
      with_opcode_clause gvs >> gvs[AllCaseEqs(), LET_THM] >>
      fs[step_prov_def, out_prov_def] >> irule ricf_zero_site_frame_update >>
      simp[] >> rename1 `inst.inst_operands = [Lit idx]` >>
      qpat_x_assum `ricf_zero_site_frame_ok PG G s t`
        (strip_assume_tac o REWRITE_RULE [ricf_zero_site_frame_ok_def]) >>
      Cases_on `w2n idx < LENGTH PG` >> gvs[ricf_zero_site_val_ok_def]) >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (`ti = inst` by fs[ricf_inst_edit_def] >>
      `s.vs_allocas = t.vs_allocas /\ s.vs_alloca_next = t.vs_alloca_next` by
        (fs[ricf_opaque_frame_agree_def] >> drule ricf_frame_agree_normalized >>
         disch_then (mp_tac o MATCH_MP taint_agree_allocation_fields) >>
         simp[ricf_opaque_view_def]) >>
      gvs[step_inst_non_invoke] >> with_opcode_clause gvs >>
      gvs[exec_alloca_def, AllCaseEqs(), LET_THM] >>
      gvs[step_prov_def, out_prov_def] >>
      irule ricf_zero_site_frame_update >> simp[ricf_zero_site_val_refl] >>
      gvs[ricf_zero_site_frame_ok_def, lookup_var_def]) >>
  `~is_terminator ti.inst_opcode` by fs[ricf_inst_edit_def, is_terminator_def] >>
  `!name. ~MEM name inst.inst_outputs ==> lookup_var name v = lookup_var name t` by
    (rpt strip_tac >> Cases_on `ti = inst` >- metis_tac[step_preserves_non_output_vars] >>
     `ti.inst_opcode = NOP` by gvs[ricf_inst_edit_def] >>
     gvs[step_inst_non_invoke] >> with_opcode_clause gvs) >>
  fs[step_prov_def, out_prov_def, MEM] >>
  irule ricf_zero_site_frame_advance >> conj_tac
  >- (rpt strip_tac >> Cases_on `inst.inst_outputs` >>
      gvs[set_prov_def, FLOOKUP_DRESTRICT, ricf_zero_site_val_ok_def]) >>
  qexistsl_tac [`s`,`t`] >> simp[] >>
  metis_tac[step_preserves_params, step_preserves_non_output_vars]
QED

Theorem ricf_zero_site_move[local]:
  ricf_zero_site_val_ok (SOME (b,0)) x y ==>
  ?r. r < dimword (:256) /\ (b < 2 ** 254 ==> r < 2 ** 254) /\
      y = x + n2w r - n2w b
Proof
  pure_rewrite_tac[ricf_zero_site_val_ok_def] >> strip_tac >>
  Cases_on `b < 2 ** 254`
  >- (first_x_assum (qspec_then `b` mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qx_choose_then `r` strip_assume_tac) >> qexists_tac `r` >>
      asm_rewrite_tac[] >> fs[dimword_def]) >>
  qexists_tac `w2n (y - x + n2w b)` >>
  conj_tac >- simp[w2n_lt] >>
  asm_rewrite_tac[n2w_w2n, WORD_ADD_SUB_ASSOC, WORD_SUB_REFL, WORD_ADD_0, WORD_SUB_ADD2]
QED

Theorem ricf_zero_site_visible_lookup[local]:
  ricf_opaque_frame_agree fn D X sites P0 G tn s t /\
  ~retpc_var fn v /\ op_taint tn (Var v) = {} /\
  ~ricf_is_zero_prov (FLOOKUP G v) /\ lookup_var v s = SOME x ==>
  lookup_var v t = SOME (reloc_var_val G
    (\v. case FLOOKUP G v of
         | NONE => 0
         | SOME key => case FLOOKUP sites key of
                      | NONE => FST key
                      | SOME tr => FST (SND tr)) v x)
Proof
  strip_tac >>
  `?y. lookup_var v t = SOME y /\
       ricf_value_agree sites (FLOOKUP G v) {} x y` by
    (mp_tac (Q.INST [`op` |-> `Var v`, `PG` |-> `P0`] ricf_opaque_frame_operand) >>
     simp[eval_operand_def, op_prov_def, ricf_opaque_value_agree_def]) >>
  `ricf_sites_ok sites` by fs[ricf_opaque_frame_agree_def, ricf_frame_agree_def] >>
  Cases_on `FLOOKUP G v`
  >- gvs[reloc_var_val_def, ricf_value_agree_def, ld_value_agree_def, word_agree_except_empty] >>
  rename1 `FLOOKUP G v = SOME key` >> PairCases_on `key` >>
  asm_simp_tac std_ss [reloc_var_val_def, optionTheory.option_case_def,
                        pairTheory.pair_case_def, FST, SND] >>
  Cases_on `FLOOKUP sites (key0,key1)`
  >- (asm_simp_tac std_ss [optionTheory.option_case_def, FST, WORD_ADD_SUB] >>
      fs[ricf_value_agree_inactive, FLOOKUP_DEF] >> metis_tac[word_agree_except_empty]) >>
  rename1 `FLOOKUP sites (key0,key1) = SOME tr` >> PairCases_on `tr` >>
  `tr0 = key0 /\ tr2 = key1` by metis_tac[ricf_sites_ok_def] >>
  mp_tac (Q.INST [`db` |-> `key0`, `sz` |-> `key1`, `sb` |-> `tr1`,
      `m` |-> `{}`, `x` |-> `x`, `y` |-> `y`] ricf_value_agree_relocated) >>
  gvs[]
QED

Theorem ricf_zero_site_relocation[local]:
  ricf_zero_site_frame_ok PG G s t /\
  ricf_opaque_frame_agree fn D X sites P0 G tn s t /\
  (!b z c. FLOOKUP sites (b,z) = SOME (b,c,z) ==> c + z < 2 ** 254) ==>
  ?reloc.
    (!v b z. FLOOKUP G v = SOME (b,z) ==>
       (reloc v = b \/ reloc v + z < dimword (:256)) /\
       (b + z < 2 ** 254 ==> reloc v + z < 2 ** 254)) /\
    (!u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
       reloc u = reloc v) /\
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
       lookup_var v t = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t))
Proof
  strip_tac >>
  `!v. IS_SOME (lookup_var v s) <=> IS_SOME (lookup_var v t)` by
    (gen_tac >> mp_tac (Q.INST [`op` |-> `Var v`, `PG` |-> `P0`]
      ricf_opaque_frame_operand_defined) >>
     simp[eval_operand_def]) >>
  `ricf_sites_ok sites` by fs[ricf_opaque_frame_agree_def, ricf_frame_agree_def] >>
  `!name. ?r.
      (!b z. FLOOKUP G name = SOME (b,z) ==>
        (r = b \/ r + z < dimword (:256)) /\
        (b + z < 2 ** 254 ==> r + z < 2 ** 254) /\
        (0 < z ==> r = case FLOOKUP sites (b,z) of
                      | NONE => b
                      | SOME tr => FST (SND tr))) /\
      (~retpc_var fn name /\ op_taint tn (Var name) = {} ==>
        lookup_var name t = OPTION_MAP
          (reloc_var_val G (K r) name) (lookup_var name s))` by
    (gen_tac >> qpat_assum `!v. IS_SOME (lookup_var v s) <=> _`
       (qspec_then `name` assume_tac) >> Cases_on `FLOOKUP G name`
     >- (qexists_tac `0` >> simp[] >> strip_tac >>
         Cases_on `lookup_var name s` >> Cases_on `lookup_var name t` >>
         gvs[reloc_var_val_def] >>
         `~ricf_is_zero_prov (FLOOKUP G name)` by simp[ricf_is_zero_prov_def] >>
         drule_all ricf_zero_site_visible_lookup >> simp[reloc_var_val_def]) >>
     rename1 `FLOOKUP G name = SOME key` >> PairCases_on `key` >>
     Cases_on `key1 = 0`
     >- (Cases_on `lookup_var name s` >> Cases_on `lookup_var name t` >> gvs[]
         >- (qexists_tac `key0` >> simp[]) >>
         `ricf_zero_site_val_ok (SOME (key0,0)) x x'` by
           (fs[ricf_zero_site_frame_ok_def] >> metis_tac[]) >>
         drule ricf_zero_site_move >> strip_tac >> qexists_tac `r` >>
         fs[reloc_var_val_def, dimword_def]) >>
     qabbrev_tac `r = case FLOOKUP sites (key0,key1) of
                       | NONE => key0
                       | SOME tr => FST (SND tr)` >> qexists_tac `r` >>
     conj_tac >-
       (Cases_on `FLOOKUP sites (key0,key1)` >> gvs[Abbr `r`] >>
        rename1 `FLOOKUP sites (key0,key1) = SOME tr` >> PairCases_on `tr` >>
        `tr0 = key0 /\ tr2 = key1` by metis_tac[ricf_sites_ok_def] >>
        `tr1 + key1 < 2 ** 254` by (fs[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
        fs[dimword_def] >> decide_tac) >>
     strip_tac >> Cases_on `lookup_var name s` >> Cases_on `lookup_var name t` >>
     gvs[] >>
     `~ricf_is_zero_prov (FLOOKUP G name)` by simp[ricf_is_zero_prov_def] >>
     drule_all ricf_zero_site_visible_lookup >>
     simp[reloc_var_val_def, Abbr `r`]) >>
  qpat_x_assum `!name. ?r. _`
    (qx_choose_then `reloc` assume_tac o CONV_RULE SKOLEM_CONV) >>
  qexists_tac `reloc` >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      first_assum (mp_tac o Q.SPECL [`b`,`z`] o CONJUNCT1 o Q.SPEC `v`) >> simp[])
  >- (rpt strip_tac >> qpat_assum `!name. _ /\ (_ ==> lookup_var name t = _)`
        (fn th => let
          fun at_name name =
            drule (Q.SPECL [`b`,`z`] (CONJUNCT1 (Q.SPEC name th))) >> strip_tac
        in at_name `u` >> at_name `v` end) >> metis_tac[])
  >- (rpt strip_tac >> first_assum (mp_tac o CONJUNCT2 o Q.SPEC `v`) >>
      simp[] >>
      Cases_on `lookup_var v s` >> Cases_on `FLOOKUP G v` >>
      gvs[reloc_var_val_def]) >>
  rpt strip_tac >> metis_tac[]
QED

Theorem ricf_decode_suffix_replay[local]:
  ricf_block_edit bb tb /\
  pure_decode_run (TAKE n (DROP t.vs_inst_idx bb.bb_instructions)) t ==>
  ?post. exec_block fuel ctx tb t = Abort Revert_abort post /\ post.vs_returndata = []
Proof
  strip_tac >>
  qabbrev_tac `suffix = TAKE n (DROP t.vs_inst_idx bb.bb_instructions)` >>
  mp_tac (Q.INST [`bb` |-> `tb`]
    (Q.SPECL [`suffix`,`t`] pure_decode_run_exec_block)) >>
  impl_tac >-
    (simp[] >> rpt strip_tac >>
     `i < n /\ t.vs_inst_idx + i < LENGTH bb.bb_instructions` by
       (fs[Abbr `suffix`, LENGTH_TAKE_EQ, LENGTH_DROP] >>
        fs[arithmeticTheory.MIN_DEF, AllCaseEqs()] >> decide_tac) >>
     `get_instruction bb (t.vs_inst_idx + i) = SOME (EL i suffix)` by
       simp[Abbr `suffix`, EL_TAKE, EL_DROP, get_instruction_def] >>
     `(EL i suffix).inst_opcode <> MCOPY /\ (EL i suffix).inst_opcode <> INVOKE` by
       fs[pure_decode_opcode_def, operand_only_opcode_def] >>
     drule_all ricf_block_edit_unchanged_fetch >> simp[]) >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  qexists_tac `post` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `post = _` (once_rewrite_tac o single) >>
  simp[revert_state_def, set_returndata_def]
QED

Theorem ricf_decode_prefix_replay[local]:
  ricf_block_edit bb tb /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx = t.vs_inst_idx /\ decode_prefix_reloc_ok G tn fn s /\
  (!v b z. FLOOKUP G v = SOME (b,z) ==>
     (reloc v = b \/ reloc v + z < dimword (:256)) /\
     (b + z < 2 ** 254 ==> reloc v + z < 2 ** 254)) /\
  (!u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
     reloc u = reloc v) /\
  (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
     lookup_var v t = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
  (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)) /\
  t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
  t.vs_data_section = s.vs_data_section ==>
  ?post. exec_block fuel ctx tb t = Abort Revert_abort post /\ post.vs_returndata = []
Proof
  strip_tac >> qpat_x_assum `decode_prefix_reloc_ok _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [decode_prefix_reloc_ok_def]) >>
  `bb' = bb` by fs[] >> qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  first_x_assum (qspecl_then [`reloc`,`t`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  asm_rewrite_tac[] >>
  Cases_on `t.vs_inst_idx < LENGTH bb.bb_instructions /\
    MEM (EL t.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (asm_rewrite_tac[] >> strip_tac >>
      qabbrev_tac `inst = EL t.vs_inst_idx bb.bb_instructions` >>
      `get_instruction tb t.vs_inst_idx = SOME inst` by
        (irule ricf_block_edit_unchanged_fetch >> rpt conj_tac
         >- fs[Abbr `inst`, MEM] >- fs[Abbr `inst`, MEM] >> qexists_tac `bb` >>
         fs[get_instruction_def, Abbr `inst`]) >>
      `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by fs[Abbr `inst`] >>
      drule_all decode_read_step_result >> strip_tac >>
      `step_inst fuel ctx inst t = OK (update_var out w t)` by
        gvs[step_inst_non_invoke, MEM, Abbr `inst`] >>
      first_x_assum (qspec_then `w` assume_tac) >>
      gvs[update_var_def, FUPDATE_EQ] >>
      mp_tac (Q.INST [`n` |-> `m - t.vs_inst_idx`,
        `t` |-> `update_var out w t with vs_inst_idx := SUC t.vs_inst_idx`]
        ricf_decode_suffix_replay) >>
      simp[update_var_def] >> strip_tac >>
      once_rewrite_tac[exec_block_def] >>
      gvs[is_terminator_def, MEM, Abbr `inst`]) >>
  asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`n` |-> `LENGTH (DROP t.vs_inst_idx bb.bb_instructions)`]
    ricf_decode_suffix_replay) >> simp[]
QED

Theorem ricf_execution_point_decode:
  ricf_execution_point vs C log_of D a U B0 E0 outer_history outer_certificates sites maps targets
    stk PG G tn fn inst s t /\
  ricf_zero_site_frame_ok PG G s t /\ decode_stop G tn fn s /\
  vs.vs_allocas = FEMPTY /\ ~ctx_has_dalloca C /\ EVERY wf_function C.ctx_functions /\
  mem_inv (\ctx fn inst s. s.vs_alloca_next < 2 ** 254) C vs /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ ricf_block_edit bb tb ==>
  ?se te. exec_block fuel C bb s = Abort Revert_abort se /\
    exec_block 0 Ct tb t = Abort Revert_abort te /\
    se.vs_returndata = [] /\ te.vs_returndata = []
Proof
  strip_tac >>
  `s.vs_inst_idx = t.vs_inst_idx` by metis_tac[ricf_execution_point_control] >>
  fs[decode_stop_def, in_decode_abort_prefix_def] >>
  drule_all decode_abort_prefix_exec_block >>
  disch_then (qspecl_then [`fuel`,`C`] (qx_choose_then `se` strip_assume_tac)) >>
  qexists_tac `se` >> simp[] >>
  qpat_x_assum `ricf_execution_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ricf_execution_point_def]) >>
  `ricf_opaque_frame_agree fn D (ircf_dead (ricf_original_copy_ids C) s stk)
    sites (ricf_complete_params PG s.vs_params) G tn s t` by
    fs[ricf_execution_invariant_def] >>
  `!b z c. FLOOKUP sites (b,z) = SOME (b,c,z) ==> c + z < 2 ** 254` by
    (rpt strip_tac >> fs[ricf_analyzed_origins_def, ricf_analyzed_map_origins_def] >>
     first_x_assum drule >> strip_tac >>
     drule ricf_aligned_translation_origin_projection >> strip_tac >>
     mp_tac (Q.INST [`ctx0` |-> `ctxP`, `log` |-> `logP`,
        `db` |-> `b`, `sz` |-> `z`, `sb` |-> `c`]
        ricf_translation_origin_decode_endpoint_bounds) >> simp[]) >>
  drule_all ricf_zero_site_relocation >> strip_tac >>
  `t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
   t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
   t.vs_data_section = s.vs_data_section` by
    (fs[ricf_opaque_frame_agree_def] >>
     drule ricf_frame_agree_normalized >>
     disch_then (mp_tac o MATCH_MP taint_agree_frame) >> strip_tac >>
     fs[ricf_opaque_view_def, venom_state_component_equality]) >>
  mp_tac (Q.INST [`fuel` |-> `0`, `ctx` |-> `Ct`] ricf_decode_prefix_replay) >> simp[]
QED
