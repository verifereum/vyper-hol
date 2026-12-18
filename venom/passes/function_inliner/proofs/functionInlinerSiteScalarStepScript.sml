Theory functionInlinerSiteScalarStep
Ancestors
  functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteGuard
  frameRelocationScalarSteps frameRelocationCleanValueSteps
  frameRelocationMemory unitShapeDefs oracleExecProps venomMemProofs
  venomInstProofs1 venomExecSemantics venomState venomInst
  ptrDiscipline codegenRel unitTransformDefs finite_map list pred_set
  o1LowerDloadJointRead0 o1LowerDloadOccurrence functionInlinerSiteReachSync
  functionInlinerSiteRel

Definition inl_scalar_opcode_def:
  inl_scalar_opcode op <=>
    scalar_binary_opcode op \/ (is_read0_opcode op /\ op <> MEMTOP) \/
    MEM op [NOP; ASSERT; ASSERT_UNREACHABLE; PARAM; RETPC_PARAM; ASSIGN;
            ISZERO; NOT; ADDMOD; MULMOD; SHL; SHR; SAR; OFFSET;
            DLOAD; BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE;
            EXTCODEHASH; CALLDATALOAD]
End

Theorem inl_scalar_base:
  inl_scalar_opcode i.inst_opcode ==>
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
  ~is_terminator i.inst_opcode /\ inliner_allocation_fits vs C i s /\
  (!fuel. step_inst fuel C i s = step_inst_base i s)
Proof
  simp[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def, MEM] >>
  strip_tac >>
  simp[is_terminator_def, inliner_allocation_fits_def, dalloca_no_wrap_def,
       step_inst_non_invoke]
QED

Theorem inl_scalar_fields:
  inl_scalar_opcode i.inst_opcode /\ step_inst_base i s = OK sp ==>
  sp.vs_fmp = s.vs_fmp /\ sp.vs_requests = s.vs_requests /\ sp.vs_allocas = s.vs_allocas
Proof
  strip_tac >>
  `~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode /\
   i.inst_opcode <> SETFMP /\ i.inst_opcode <> DALLOCA /\
   i.inst_opcode <> ALLOCA /\ i.inst_opcode <> INVOKE /\
   i.inst_opcode <> CALL /\ i.inst_opcode <> STATICCALL /\
   i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2 /\
   i.inst_opcode <> DELEGATECALL` by
    (qpat_x_assum `inl_scalar_opcode _` mp_tac >>
     simp[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def,
          MEM] >> strip_tac >> simp[is_terminator_def, is_alloca_op_def]) >>
  metis_tac[step_inst_base_preserves_all, step_inst_base_oracle,
            venomMemProofsTheory.step_inst_base_preserves_allocas]
QED

Theorem inl_scalar_taint_fields:
  inl_scalar_opcode i.inst_opcode /\ step_inst_base i s = OK sp ==>
  (step_taint i s sp tn).t_mem = tn.t_mem /\
  (step_taint i s sp tn).t_stor = tn.t_stor /\
  (step_taint i s sp tn).t_trans = tn.t_trans /\
  (step_taint i s sp tn).t_imm = tn.t_imm
Proof
  strip_tac >> drule_all inl_scalar_fields >> strip_tac >>
  `new_site_bytes s sp = {}` by metis_tac[new_site_bytes_unchanged] >>
  `~MEM i.inst_opcode [MSTORE; MSTORE8; ISTORE; MCOPY; CALLDATACOPY;
     RETURNDATACOPY; DLOADBYTES; CODECOPY; EXTCODECOPY; CALL; STATICCALL;
          DELEGATECALL; CREATE; CREATE2; SSTORE; TSTORE; DRET]` by
    (qpat_x_assum `inl_scalar_opcode _` mp_tac >>
     simp[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def, MEM] >>
     strip_tac >> simp[]) >>
  `source_memory_write_ranges i s = []` by
    (Cases_on `i.inst_opcode` >> fs[source_memory_write_ranges_def]) >>
  `written_taint tn i s = {}` by
    (qpat_x_assum `~MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     Cases_on `i.inst_operands` >> simp[written_taint_def] >>
     Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >> Cases_on `t` >> simp[]) >>
  fs[step_taint_def, mem_taint_def, step_writes_def, range_bytes_def,
     store_taint_def, adopt_reset_def, imm_taint_def]
QED

(* All scalar failures, other than an assertion or parameter bound, are
   excluded by the source arity and the existence of its operand words. *)
Theorem inl_scalar_success:
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\
  EVERY (\a. IS_SOME (eval_operand a s)) i.inst_operands /\
  (MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] ==>
     !a. MEM a i.inst_operands ==> eval_operand a s <> SOME 0w) /\
  (i.inst_opcode = PARAM ==>
     !idx. i.inst_operands = [Lit idx] ==> w2n idx < LENGTH s.vs_params) ==>
  ?sp. step_inst_base i s = OK sp
Proof
  strip_tac >>
  Cases_on `MEM i.inst_opcode [GAS; ASSERT; ASSERT_UNREACHABLE; PARAM]`
  >- (fs[MEM] >> fs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute] >>
      simp[step_inst_base_opcode_eqs, exec_gas_def, LET_THM] >>
      gvs[optionTheory.IS_SOME_EXISTS, AllCaseEqs()] >>
      Cases_on `s.vs_gas_readings` >> simp[]) >>
  irule venomInstPropsTheory.effect_free_step_inst_base_ok >>
  simp[] >>
  conj_tac >- fs[EVERY_MEM, optionTheory.IS_SOME_EQ_NOT_NONE] >>
  qpat_x_assum `inl_scalar_opcode _` mp_tac >>
  simp[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def, MEM] >>
  strip_tac >> fs[is_effect_free_op_def]
QED

Definition inl_scalar_read1_def:
  inl_scalar_read1 op <=>
    MEM op [DLOAD; BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE;
            EXTCODEHASH; CALLDATALOAD]
End

Definition inl_scalar_affine_def:
  inl_scalar_affine op <=> MEM op [ADD; SUB]
End

Definition inl_scalar_compare_def:
  inl_scalar_compare op <=> MEM op [EQ; LT; GT]
End

Definition inl_scalar_masked_def:
  inl_scalar_masked op <=> MEM op [SHL; SHR; SAR; MUL]
End

Definition inl_scalar_ident_def:
  inl_scalar_ident op <=> MEM op [NOP; ASSERT; ASSERT_UNREACHABLE]
End

Definition inl_scalar_binary_inputs_def:
  inl_scalar_binary_inputs sites dyn bound f tn op a b x z y w <=>
    (inl_scalar_affine op ==>
      inl_value_agree_bounded sites dyn bound (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y /\
      inl_value_agree_bounded sites dyn bound (op_prov f.if_occ b) (op_prov f.if_prov b) {} z w /\
      (op_prov f.if_occ b = NONE /\ op_prov f.if_prov b = NONE \/
       op = ADD /\ op_prov f.if_occ a = NONE /\ op_prov f.if_prov a = NONE)) /\
    (inl_scalar_compare op ==>
      (x = z <=> y = w) /\ (w2n x < w2n z <=> w2n y < w2n w) /\
      (w2n z < w2n x <=> w2n w < w2n y)) /\
    (inl_scalar_masked op ==>
      word_agree_except (op_taint tn a) x y /\ word_agree_except (op_taint tn b) z w /\
      (op <> MUL ==> x = y) /\
      (op = MUL ==>
        (op_taint tn a = {} \/ (op_taint tn b = {} /\ (z = 0w \/ z = 1w))) /\
        (op_taint tn b = {} \/ (op_taint tn a = {} /\ (x = 0w \/ x = 1w)))))
End

(* Inputs to the ordinary scalar simulators, before either instruction
   has executed.  The retained parameter case has the same opcode on
   both sides; a rewritten parameter is handled by the call handoff. *)
Definition inl_scalar_decoded_def:
  inl_scalar_decoded sites dyn f HP PG tn i j t <=>
    EVERY (\a. IS_SOME (eval_operand a f.if_state)) i.inst_operands /\
    (inl_scalar_ident i.inst_opcode \/ inl_scalar_read1 i.inst_opcode \/
     ~(inl_scalar_affine i.inst_opcode \/ inl_scalar_compare i.inst_opcode \/
       inl_scalar_masked i.inst_opcode \/ is_read0_opcode i.inst_opcode \/
       MEM i.inst_opcode [ASSIGN; PARAM; RETPC_PARAM]) ==>
      LIST_REL (\a b. eval_operand a f.if_state = eval_operand b t)
        i.inst_operands j.inst_operands) /\
    (~(inl_scalar_ident i.inst_opcode \/ inl_scalar_read1 i.inst_opcode \/
       inl_scalar_affine i.inst_opcode \/ inl_scalar_compare i.inst_opcode \/
       inl_scalar_masked i.inst_opcode \/ is_read0_opcode i.inst_opcode \/
       MEM i.inst_opcode [ASSIGN; PARAM; RETPC_PARAM]) ==>
      EVERY (\a. op_prov f.if_occ a = NONE /\ op_prov f.if_prov a = NONE /\
                  op_taint tn a = {}) i.inst_operands) /\
    (inl_scalar_affine i.inst_opcode \/ inl_scalar_compare i.inst_opcode \/
     inl_scalar_masked i.inst_opcode ==>
      !a b a' b'. i.inst_operands = [a;b] /\ j.inst_operands = [a';b'] ==>
        ?x z y w. eval_operand a f.if_state = SOME x /\
          eval_operand b f.if_state = SOME z /\ eval_operand a' t = SOME y /\
          eval_operand b' t = SOME w /\
          inl_scalar_binary_inputs sites dyn (w2n t.vs_fmp) f tn i.inst_opcode a b x z y w) /\
    (i.inst_opcode = ASSIGN ==>
      MEM i (fn_insts f.if_fn) /\
      !u w. lookup_var u f.if_state = SOME w /\ retpc_var f.if_fn u ==>
           ?y. lookup_var (f.if_var u) t = SOME y) /\
    (i.inst_opcode = PARAM ==>
      inl_param_values sites dyn (w2n t.vs_fmp) HP PG f.if_state.vs_params t.vs_params) /\
    (i.inst_opcode = RETPC_PARAM ==> EVERY (retpc_var f.if_fn) i.inst_outputs)
End

Theorem scalar_decoded_success[local]:
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ inst_wf j /\
  j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_scalar_decoded sites dyn f HP PG tn i j t /\
  step_inst_base j t = OK tp ==>
  ?sp. step_inst_base i f.if_state = OK sp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  irule inl_scalar_success >> simp[] >>
  qpat_x_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[inl_scalar_decoded_def]) >>
  reverse conj_tac
  >- (simp[] >> disch_tac >>
      `LIST_REL (\a b. eval_operand a f.if_state = eval_operand b t) i.inst_operands j.inst_operands` by
        (qpat_x_assum `_ ==> LIST_REL _ _ _` irule >> fs[inl_scalar_ident_def]) >>
      fs[MEM] >> fs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute] >>
      gvs[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  disch_tac >> rpt gen_tac >> disch_tac >>
  `LENGTH f.if_state.vs_params = LENGTH t.vs_params` by fs[inl_param_values_def] >>
  gvs[step_inst_base_opcode_eqs, inl_map_operand_def, AllCaseEqs()]
QED

Theorem scalar_binary_arity[local]:
  inst_wf i /\ (inl_scalar_affine i.inst_opcode \/
    inl_scalar_compare i.inst_opcode \/ inl_scalar_masked i.inst_opcode) ==>
  (?a b. i.inst_operands = [a;b]) /\ (?v. i.inst_outputs = [v])
Proof
  simp[inl_scalar_affine_def, inl_scalar_compare_def, inl_scalar_masked_def, MEM] >>
  strip_tac >> fs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute]
QED

(* Read0 and GAS do not inspect their operand list, even if it is nonempty. *)
Theorem scalar_read0_erase[local]:
  is_read0_opcode i.inst_opcode ==>
  step_inst_base (i with inst_operands := []) s = step_inst_base i s /\
  step_taint (i with inst_operands := []) s sp tn = step_taint i s sp tn /\
  occurrence_step a HP H (i with inst_operands := []) sp = occurrence_step a HP H i sp /\
  step_prov PG G (i with inst_operands := []) sp = step_prov PG G i sp
Proof
  strip_tac >>
  `out_taint tn i s = {} /\ written_taint tn i s = {}` by
    (conj_tac >- (irule ld_out_taint_default >>
       qpat_x_assum `is_read0_opcode _` mp_tac >> simp[is_read0_opcode_def, MEM] >>
       strip_tac >> simp[]) >>
     `i.inst_opcode <> MSTORE /\ i.inst_opcode <> ISTORE /\ i.inst_opcode <> MCOPY` by
       (qpat_x_assum `is_read0_opcode _` mp_tac >> simp[is_read0_opcode_def, MEM] >>
        strip_tac >> simp[]) >>
     Cases_on `i.inst_operands` >> simp[written_taint_def] >>
     Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >> Cases_on `t` >> simp[]) >>
  fs[is_read0_opcode_def, MEM] >>
  simp[step_inst_base_opcode_eqs, exec_read0_def, exec_gas_def] >>
  simp[step_taint_def, mem_taint_def, step_writes_def, source_memory_write_ranges_def,
       out_taint_def, written_taint_def, store_taint_def, imm_taint_def, adopt_reset_def] >>
  simp[occurrence_step_def, occurrence_out_def, step_prov_def, out_prov_def]
QED

Theorem scalar_read0_result[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  is_read0_opcode i.inst_opcode /\ i.inst_opcode <> MEMTOP /\ inst_wf i /\
  j.inst_opcode = i.inst_opcode /\ inl_effect_outputs f rest i j /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp) (OK tp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?v. i.inst_outputs = [v]` by
    (qpat_x_assum `is_read0_opcode _` mp_tac >> simp[is_read0_opcode_def, MEM] >>
     strip_tac >> fs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  qabbrev_tac `i0 = i with inst_operands := []` >>
  qabbrev_tac `j0 = j with inst_operands := []` >>
  `i0.inst_opcode = i.inst_opcode /\ j0.inst_opcode = i.inst_opcode /\
   i0.inst_operands = [] /\ j0.inst_operands = [] /\
   i0.inst_outputs = [v] /\ j0.inst_outputs = [f.if_var v]` by
    fs[Abbr`i0`, Abbr`j0`, inl_effect_outputs_def] >>
  `step_inst_base i0 f.if_state = OK sp /\ step_inst_base j0 t = OK tp` by
    simp[Abbr`i0`, Abbr`j0`, scalar_read0_erase] >>
  `inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i0 (OK sp) (OK tp)` by
    (fs[inl_effect_outputs_def, MEM] >>
     Cases_on `i.inst_opcode = GAS`
     >- (`i0.inst_opcode = GAS /\ j0.inst_opcode = GAS` by simp[] >>
         drule_all inl_gas_step >> simp[inl_effect_result_def, LET_THM]) >>
     `is_read0_opcode i0.inst_opcode /\ i0.inst_opcode <> GAS /\
      i0.inst_opcode <> MEMTOP /\ j0.inst_opcode = i0.inst_opcode` by simp[] >>
     drule_all inl_read0_step >> simp[inl_effect_result_def, LET_THM]) >>
  drule_then (fn th => fs[Abbr`i0`, inl_effect_result_def, LET_THM, th]) scalar_read0_erase
QED

Theorem scalar_read1_arity[local]:
  inst_wf i /\ inl_scalar_read1 i.inst_opcode ==>
  (?a. i.inst_operands = [a]) /\ (?v. i.inst_outputs = [v])
Proof
  simp[inl_scalar_read1_def, MEM] >> strip_tac >>
  fs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute]
QED

Theorem scalar_remaining_shape[local]:
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ i.inst_opcode <> OFFSET /\
  ~(inl_scalar_ident i.inst_opcode \/ inl_scalar_read1 i.inst_opcode \/
    inl_scalar_affine i.inst_opcode \/ inl_scalar_compare i.inst_opcode \/
    inl_scalar_masked i.inst_opcode \/ is_read0_opcode i.inst_opcode \/
    MEM i.inst_opcode [ASSIGN; PARAM; RETPC_PARAM]) ==>
  clean_value_shape i /\ (?v. i.inst_outputs = [v])
Proof
  simp[inl_scalar_opcode_def, scalar_binary_opcode_def, inl_scalar_ident_def,
       inl_scalar_read1_def, inl_scalar_affine_def, inl_scalar_compare_def,
       inl_scalar_masked_def, MEM] >> strip_tac >>
  fs[clean_value_shape_def, scalar_binary_opcode_def, venomWfTheory.inst_wf_def,
     LENGTH_EQ_NUM_compute, MEM] >> gvs[]
QED

Theorem scalar_binary_result[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [a;b] /\ j.inst_operands = [a';b'] /\ i.inst_outputs = [v] /\
  eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
  eval_operand a' t = SOME y /\ eval_operand b' t = SOME w /\
  (inl_scalar_affine i.inst_opcode \/ inl_scalar_compare i.inst_opcode \/
   inl_scalar_masked i.inst_opcode) /\
  inl_scalar_binary_inputs sites dyn (w2n t.vs_fmp) f tn i.inst_opcode a b x z y w /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp) (OK tp)
Proof
  simp_tac (srw_ss()) [inl_effect_outputs_def, inl_scalar_binary_inputs_def, MEM] >>
  strip_tac >> fs[] >>
  simp_tac (srw_ss()) [inl_effect_result_def, LET_THM] >>
  FIRST
    [qpat_assum `inl_scalar_affine _` (assume_tac o REWRITE_RULE[inl_scalar_affine_def, MEM]),
     qpat_assum `inl_scalar_compare _` (assume_tac o REWRITE_RULE[inl_scalar_compare_def]),
     qpat_assum `inl_scalar_masked _` (assume_tac o REWRITE_RULE[inl_scalar_masked_def])]
  >- (qpat_assum `inl_scalar_affine _ ==> _`
        (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
      drule_all inl_affine_step >> simp[LET_THM])
  >- (qpat_assum `inl_scalar_compare _ ==> _`
        (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
      drule_all inl_compare_step >> simp[LET_THM]) >>
  qpat_assum `inl_scalar_masked _ ==> _`
    (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_all inl_masked_binary_step >> simp[LET_THM]
QED

Theorem scalar_decoded_result[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\
  j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_effect_outputs f rest i j /\
  inl_scalar_decoded sites dyn f HP PG tn i j t /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp) (OK tp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_scalar_decoded_def]) >>
  Cases_on `inl_scalar_ident i.inst_opcode`
  >- (qpat_assum `inl_scalar_ident _` (assume_tac o REWRITE_RULE[inl_scalar_ident_def]) >>
      `LIST_REL (\a b. eval_operand a f.if_state = eval_operand b t) i.inst_operands j.inst_operands` by
        (qpat_assum `_ ==> LIST_REL _ _ _` irule >> simp[]) >>
      `i.inst_opcode = j.inst_opcode` by simp[] >>
      drule_all inl_identity_step >>
      disch_then (qspecl_then [`PG`, `HP`] strip_assume_tac) >>
      `f with <|if_state := f.if_state; if_occ := f.if_occ; if_prov := f.if_prov;
                if_tvar := tn.t_var|> = f` by simp[inl_frame_component_equality] >>
      drule_all o1LowerDloadJointIdentityTheory.ld_joint_identity_annotations >>
      disch_then (fn th => fs[inl_effect_result_def, LET_THM, th])) >>
  Cases_on `inl_scalar_affine i.inst_opcode \/ inl_scalar_compare i.inst_opcode \/
            inl_scalar_masked i.inst_opcode`
  >- (drule_all scalar_binary_arity >> strip_tac >>
      rename1 `i.inst_operands = [a;b]` >>
      qpat_assum `_ ==> !a b a' b'. _` drule >>
      disch_then (qspecl_then [`a`, `b`, `inl_map_operand f.if_var a`, `inl_map_operand f.if_var b`] mp_tac) >>
      simp[] >> strip_tac >> irule scalar_binary_result >> simp[] >>
      qexistsl_tac [`inl_map_operand f.if_var a`, `inl_map_operand f.if_var b`, `j`, `t`, `w`, `y`] >> simp[]) >>
  Cases_on `is_read0_opcode i.inst_opcode`
  >- (`i.inst_opcode <> MEMTOP` by
        (strip_tac >> fs[inl_scalar_opcode_def, scalar_binary_opcode_def]) >>
      irule scalar_read0_result >> metis_tac[]) >>
  Cases_on `inl_scalar_read1 i.inst_opcode`
  >- (drule_all scalar_read1_arity >> strip_tac >>
      `LIST_REL (\a b. eval_operand a f.if_state = eval_operand b t) i.inst_operands j.inst_operands` by
        (qpat_assum `_ ==> LIST_REL _ _ _` irule >> simp[]) >>
      fs[inl_effect_outputs_def, optionTheory.IS_SOME_EXISTS] >>
      rename1 `eval_operand a f.if_state = SOME x` >>
      `eval_operand (inl_map_operand f.if_var a) t = SOME x` by
        (qpat_x_assum `LIST_REL _ _ _` mp_tac >> simp[]) >>
      qpat_assum `inl_scalar_read1 _` (assume_tac o REWRITE_RULE[inl_scalar_read1_def]) >>
      drule_all inl_read1_step >> simp[inl_effect_result_def, LET_THM]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (fs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute, optionTheory.IS_SOME_EXISTS,
         inl_effect_outputs_def, MEM] >> gvs[] >>
      rename1 `eval_operand a f.if_state = SOME _` >>
      Cases_on `a` >> fs[inl_map_operand_def] >>
      FIRST [rename1 `i.inst_operands = [Lit c]` >>
             drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`a` |-> `Lit c`] inl_assign_step)),
             rename1 `i.inst_operands = [Var arg_v]` >>
             drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`a` |-> `Var arg_v`] inl_assign_step)),
             rename1 `i.inst_operands = [Label l]` >>
             drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`a` |-> `Label l`] inl_assign_step))] >>
      simp[inl_effect_result_def, LET_THM]) >>
  Cases_on `MEM i.inst_opcode [PARAM; RETPC_PARAM]`
  >- (`?idx v. i.inst_operands = [Lit idx] /\ i.inst_outputs = [v]` by
        (fs[MEM] >> fs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute]) >>
      rename1 `i.inst_operands = [Lit idx]` >> rename1 `i.inst_outputs = [v]` >>
      `j.inst_operands = [Lit idx]` by simp[inl_map_operand_def] >>
      `(i.inst_opcode = PARAM /\
        inl_param_values sites dyn (w2n t.vs_fmp) HP PG f.if_state.vs_params t.vs_params) \/
       (i.inst_opcode = RETPC_PARAM /\ retpc_var f.if_fn v)` by fs[MEM] >>
      qpat_assum `step_inst_base j t = OK tp` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
      irule inl_retained_param_step >> fs[] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = OFFSET`
  >- (drule_all venomWfTheory.inst_wf_offset_shape >> strip_tac >>
      `j.inst_operands = i.inst_operands` by simp[inl_map_operand_def] >>
      mp_tac (Q.INST [`ids` |-> `clone_ids`] (SPEC_ALL inl_offset_step)) >>
      impl_tac >- (simp[] >> metis_tac[]) >>
      strip_tac >> gvs[]) >>
  `clean_value_shape i /\ ?v. i.inst_outputs = [v]` by
    (irule scalar_remaining_shape >> fs[]) >>
  `LIST_REL (\a b. eval_operand a f.if_state = eval_operand b t) i.inst_operands j.inst_operands` by
    (qpat_assum `_ ==> LIST_REL _ _ _` irule >> fs[]) >>
  `LIST_REL (\a b. !x. eval_operand a f.if_state = SOME x ==> eval_operand b t = SOME x)
     i.inst_operands j.inst_operands` by
    (irule LIST_REL_mono >> first_assum (irule_at Any) >> simp[]) >>
  fs[inl_effect_outputs_def, MEM] >>
  drule_all inl_clean_value_step >> simp[inl_effect_result_def, LET_THM]
QED

Theorem inl_scalar_step_pair:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ inst_wf j /\
  j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_effect_outputs f rest i j /\
  inl_scalar_decoded sites dyn f HP PG tn i j t /\ step_inst_base j t = OK tp ==>
  ?sp. step_inst_base i f.if_state = OK sp /\
       inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp) (OK tp)
Proof
  strip_tac >> drule_all scalar_decoded_success >> strip_tac >>
  first_assum (irule_at Any) >> irule scalar_decoded_result >> metis_tac[]
QED

Theorem inl_scalar_outputs:
  inl_scalar_opcode i.inst_opcode /\ inst_wf i ==>
  i.inst_outputs = [] \/ ?v. i.inst_outputs = [v]
Proof
  simp[inl_scalar_opcode_def] >> strip_tac
  >- (fs[scalar_binary_opcode_def, MEM] >>
      qpat_x_assum `inst_wf _` mp_tac >> simp[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute])
  >- (fs[is_read0_opcode_def, MEM] >>
      qpat_x_assum `inst_wf _` mp_tac >> simp[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  fs[MEM] >> qpat_x_assum `inst_wf _` mp_tac >>
  simp[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute] >> metis_tac[]
QED

Theorem scalar_param_ghost:
  inl_reach_param_ghost sites dyn HP PG tPG ==>
  inl_reach_prov sites dyn (if n < LENGTH HP then EL n HP else NONE)
     (if n < LENGTH PG then EL n PG else NONE)
     (if n < LENGTH tPG then EL n tPG else NONE)
Proof
  simp[inl_reach_param_ghost_def, LIST_REL_EL_EQN, LENGTH_ZIP] >> strip_tac >>
  `LENGTH PG = LENGTH tPG` by fs[arithmeticTheory.MIN_DEF] >>
  Cases_on `n < LENGTH tPG`
  >- (first_x_assum (qspec_then `n` mp_tac) >> simp[EL_ZIP]) >>
  fs[inl_reach_prov_def]
QED

Theorem scalar_first_prov_two:
  inl_reach_prov sites dyn (op_prov H a) (op_prov G a) (op_prov tG a') /\
  inl_reach_prov sites dyn (op_prov H b) (op_prov G b) (op_prov tG b') /\
  (op_prov G a = NONE ==> op_prov H a = NONE) /\
  (op_prov H b = NONE /\ op_prov G b = NONE \/
   op_prov H a = NONE /\ op_prov G a = NONE) ==>
  inl_reach_prov sites dyn (first_prov H [a;b]) (first_prov G [a;b]) (first_prov tG [a';b'])
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `op_prov G a`
  >- (`op_prov tG a' = NONE /\ op_prov H a = NONE` by fs[inl_reach_prov_def] >>
      Cases_on `op_prov H b` >> Cases_on `op_prov G b` >> Cases_on `op_prov tG b'` >>
      fs[first_prov_def]) >>
  `op_prov H b = NONE /\ op_prov G b = NONE` by fs[] >>
  `op_prov tG a' <> NONE` by (PairCases_on `x` >> fs[inl_reach_prov_def]) >>
  Cases_on `op_prov H a` >> Cases_on `op_prov tG a'` >> fs[first_prov_def]
QED

Theorem inl_scalar_prov:
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_scalar_decoded sites dyn f HP PG tn i j t /\
  (i.inst_opcode = PARAM ==> inl_reach_param_ghost sites dyn HP PG tPG) /\
  (!a. MEM a i.inst_operands ==>
    inl_reach_prov sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a)
      (op_prov tG (inl_map_operand f.if_var a)) /\
    (op_prov f.if_prov a = NONE ==> op_prov f.if_occ a = NONE)) ==>
  inl_reach_prov sites dyn (occurrence_out f.if_owner HP f.if_occ i sp)
    (out_prov PG f.if_prov i sp) (out_prov tPG tG j tp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA` by
    (qpat_x_assum `inl_scalar_opcode _` mp_tac >>
     simp[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def, MEM] >>
     strip_tac >> simp[]) >>
  Cases_on `i.inst_opcode = PARAM`
  >- (qpat_x_assum `inst_wf _` mp_tac >> simp[venomWfTheory.inst_wf_def] >> strip_tac >>
      simp[occurrence_out_def, out_prov_def, inl_map_operand_def, scalar_param_ghost]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (qpat_x_assum `inst_wf _` mp_tac >> simp[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute] >>
      strip_tac >> simp[occurrence_out_def, out_prov_def, first_prov_def] >>
      rename1 `i.inst_operands = [a]` >>
      Cases_on `op_prov f.if_occ a` >> Cases_on `op_prov f.if_prov a` >>
      Cases_on `op_prov tG (inl_map_operand f.if_var a)` >> fs[]) >>
  Cases_on `inl_scalar_affine i.inst_opcode`
  >- (`?a b. i.inst_operands = [a;b]` by metis_tac[scalar_binary_arity] >>
      rename1 `i.inst_operands = [a;b]` >>
      `i.inst_opcode = ADD \/ i.inst_opcode = SUB` by fs[inl_scalar_affine_def, MEM] >>
      `op_prov f.if_occ b = NONE /\ op_prov f.if_prov b = NONE \/
       op_prov f.if_occ a = NONE /\ op_prov f.if_prov a = NONE` by
        (qpat_x_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _` mp_tac >>
         simp[inl_scalar_decoded_def, inl_scalar_binary_inputs_def, MEM] >> metis_tac[]) >>
      simp[occurrence_out_def, out_prov_def] >>
      irule scalar_first_prov_two >> fs[EVERY_MEM]) >>
  fs[inl_scalar_affine_def, occurrence_out_def, out_prov_def, inl_reach_prov_def]
QED

Theorem scalar_mul_component[local]:
  mt SUBSET ms /\ word_agree_except sel x (y:bytes32) /\ (ms <> {} ==> sel = {}) ==>
  (if y = 1w then mt else {}) SUBSET (if x = 1w then ms else {})
Proof
  strip_tac >> Cases_on `mt = {}` >> simp[] >>
  `ms <> {}` by metis_tac[SUBSET_EMPTY] >>
  `x = y` by metis_tac[frameRelocationGuardedValuesTheory.word_agree_except_empty] >>
  Cases_on `y = 1w` >> simp[]
QED

Theorem scalar_masked_taint:
  inl_scalar_masked i.inst_opcode /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [a;b] /\ j.inst_operands = [a';b'] /\
  eval_operand a s = SOME x /\ eval_operand b s = SOME z /\
  eval_operand a' t = SOME y /\ eval_operand b' t = SOME w /\
  inl_scalar_binary_inputs sites dyn (w2n t.vs_fmp) f tn i.inst_opcode a b x z y w /\
  op_taint tt a' SUBSET op_taint tn a /\ op_taint tt b' SUBSET op_taint tn b ==>
  out_taint tt j t SUBSET out_taint tn i s
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = MUL`
  >- (`word_agree_except (op_taint tn a) x y /\ word_agree_except (op_taint tn b) z w /\
       (op_taint tn a <> {} ==> op_taint tn b = {}) /\
       (op_taint tn b <> {} ==> op_taint tn a = {})` by
        (qpat_x_assum `inl_scalar_binary_inputs _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
         simp[inl_scalar_binary_inputs_def, inl_scalar_masked_def] >> metis_tac[]) >>
      simp[out_taint_def, Excl "UNION_SUBSET"] >>
      `!mt nt ms ns:num set. mt SUBSET ms /\ nt SUBSET ns ==>
         (mt UNION nt) SUBSET (ms UNION ns)` by (simp[SUBSET_DEF] >> metis_tac[]) >>
      first_x_assum irule >> conj_tac >> irule scalar_mul_component >> metis_tac[]) >>
  `x = y` by fs[inl_scalar_binary_inputs_def] >>
  fs[inl_scalar_masked_def, out_taint_def, MEM] >>
  simp[lowerDloadShiftProducerTheory.ld_shift_taint_mono]
QED

Theorem inl_scalar_out_taint:
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_scalar_decoded sites dyn f HP PG tn i j t /\
  (!a. MEM a i.inst_operands ==>
     op_taint tt (inl_map_operand f.if_var a) SUBSET op_taint tn a) ==>
  out_taint tt j t SUBSET out_taint tn i f.if_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (fs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute] >>
      rename1 `i.inst_operands = [a]` >>
      simp[out_taint_def] >> Cases_on `eval_operand (inl_map_operand f.if_var a) t` >> simp[] >>
      gvs[inl_scalar_decoded_def, optionTheory.IS_SOME_EXISTS]) >>
  Cases_on `inl_scalar_masked i.inst_opcode`
  >- (`?a b. i.inst_operands = [a;b]` by metis_tac[scalar_binary_arity] >>
      rename1 `i.inst_operands = [a;b]` >>
      qpat_x_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE[inl_scalar_decoded_def]) >>
      qpat_x_assum `_ ==> !a b a' b'. _` mp_tac >> simp[] >>
      strip_tac >> irule scalar_masked_taint >> simp[] >>
      first_assum (irule_at Any)) >>
  `out_taint tt j t = {}` suffices_by simp[] >>
  irule ld_out_taint_default >>
  `~MEM i.inst_opcode [MLOAD; ILOAD; SLOAD; TLOAD]` by
    (qpat_x_assum `inl_scalar_opcode _` mp_tac >>
     simp[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def, MEM] >>
     strip_tac >> simp[]) >>
  fs[inl_scalar_masked_def, MEM]
QED

Theorem inl_scalar_affine_one:
  inl_scalar_decoded sites dyn f HP PG tn i j t /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\ i.inst_operands = [a;b] ==>
  op_prov f.if_prov a = NONE \/ op_prov f.if_prov b = NONE
Proof
  strip_tac >> qpat_x_assum `inl_scalar_decoded _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_scalar_decoded_def]) >>
  qpat_x_assum `_ ==> !a b a' b'. _` mp_tac >>
  simp[inl_scalar_affine_def, MEM] >>
  simp[inl_scalar_binary_inputs_def, inl_scalar_affine_def, MEM] >> metis_tac[]
QED
