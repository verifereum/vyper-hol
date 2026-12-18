Theory functionInlinerSiteFitStorageEffects
Ancestors
  functionInlinerSiteFitOrdinarySupport functionInlinerSiteStep contextActiveInstProps
  functionInlinerSiteRun functionInlinerSiteRel o1LowerDloadOccurrence
  o1LowerDloadGhost allocaFrontierBound
  lowerDloadReachableDiscipline lowerDloadOwnership
  pointerConfinedDefs ptrDiscipline memLocDefs taintAgree frameRelocationGuardedValues
  contextCodegenRel codegenRel venomExecSemantics venomState venomInst venomWf
  arithmetic words finite_map pred_set list

Triviality inl_fit_storage_source_args:
  MEM i.inst_opcode [SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE] /\
  inst_wf i /\ step_inst_base i s = OK post ==>
  ((MEM i.inst_opcode [SLOAD;TLOAD;ILOAD] /\
    (?a off v. i.inst_operands = [a] /\ i.inst_outputs = [v] /\
               eval_operand a s = SOME off)) \/
   (MEM i.inst_opcode [SSTORE;TSTORE;ISTORE] /\
    (?a w off x. i.inst_operands = [a;w] /\ i.inst_outputs = [] /\
                 eval_operand a s = SOME off /\ eval_operand w s = SOME x)))
Proof
  simp[MEM] >> strip_tac >> gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
  simp[step_inst_base_opcode_eqs, exec_read1_def, exec_write2_def,
       eval_operands_def, AllCaseEqs()] >> metis_tac[]
QED

(* The immutable offset is unchanged, and the actual immutable access
   witnesses a full identity range, independently of the current taint. *)
Triviality inl_fit_immutable_demands:
  access_ok lo G (fn with fn_blocks := []) i s /\
  occurrence_env_ok fl B owners H G /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn s t /\
  (!op. MEM op i.inst_operands ==> op_prov G op = NONE /\ op_prov H op = NONE) ==>
  !a off. eval_operand a s = SOME off /\
    (i.inst_opcode = ILOAD /\ i.inst_operands = [a] \/
     i.inst_opcode = ISTORE /\ ?w x. i.inst_operands = [a;w] /\
                                   eval_operand w s = SOME x) ==>
    !k. k < 32 ==> inl_memory_demand sites dyn lo {} (k+w2n off) (k+w2n off)
Proof
  strip_tac >> rpt strip_tac >> once_rewrite_tac[ADD_COMM] >>
  irule inl_fit_ordinary_range_demands >> simp[] >>
  qexistsl_tac [`B`,`G`,`H`,`fl`,`fn`,`i`,
    `<|iao_ofst := a; iao_size := SOME (Lit 32w); iao_max_size := SOME (Lit 32w)|>`,
    `32`,`owners`,`s`,`t`] >>
  simp[inl_value_agree_def, word_agree_except_def, mem_read_ops_def, mem_write_ops_def,
       source_memory_read_ranges_def, source_memory_write_ranges_def, fixed_source_write_range_def]
QED

Theorem inl_fit_storage_immutable_effect_operands:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  (!op. MEM op i.inst_operands ==>
    op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE) /\
  occurrence_env_ok (dyn_floor C vs) B (f.if_owner::MAP (\u. u.of_owner) U)
    f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo (f.if_owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by (fs[MEM] >> metis_tac[]) >>
  `MEM i (fn_insts f.if_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  drule inl_fit_mapped_regular_no_prov >>
  disch_then (qspec_then `i` mp_tac) >>
  simp[] >> disch_then assume_tac >>
  `!a off. MEM a i.inst_operands /\ eval_operand a f.if_state = SOME off /\
       op_taint tn a = {} ==> eval_operand (inl_map_operand f.if_var a) t = SOME off` by
    metis_tac[word_agree_except_empty] >>
  drule inl_fit_immutable_demands >> ntac 5 (disch_then drule) >> strip_tac >>
  qpat_x_assum `inl_operands_mapped _ _ _`
    (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >>
  drule_all inl_fit_storage_source_args >> strip_tac
  >- (`op_taint tn a = {}` by
       (drule ld_taint_operand_clean >> disch_then (qspec_then `a` mp_tac) >>
        fs[MEM] >> metis_tac[]) >>
      `eval_operand (inl_map_operand f.if_var a) t = SOME off` by metis_tac[MEM] >>
      Cases_on `i.inst_opcode = ILOAD`
      >- (irule inl_immutable_step >> simp[] >> qexists_tac `off` >>
          simp[eval_operands_def]) >>
      irule inl_storage_step >> simp[] >> qexists_tac `off` >>
      fs[inl_operands_mapped_def, eval_operands_def, MEM]) >>
  `op_taint tn a = {}` by
    (`MEM i.inst_opcode [MSTORE;SSTORE;TSTORE;ISTORE]` by
       (qpat_assum `MEM i.inst_opcode [SSTORE;TSTORE;ISTORE]` mp_tac >> simp[]) >>
     drule_all ld_taint_store_address_clean >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var a) t = SOME off` by metis_tac[MEM] >>
  `?y. eval_operand (inl_map_operand f.if_var w) t = SOME y /\
       word_agree_except (op_taint tn w) x y` by metis_tac[MEM] >>
  Cases_on `i.inst_opcode = ISTORE`
  >- (irule inl_immutable_step >> simp[] >> qexistsl_tac [`off`,`x`,`y`] >>
      simp[eval_operands_def] >> metis_tac[inl_empty_mask_injective]) >>
  irule inl_storage_step >> simp[] >> qexistsl_tac [`off`,`x`,`y`] >>
  fs[inl_operands_mapped_def, eval_operands_def, MEM]
QED

Theorem inl_fit_storage_immutable_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state
    n f.if_owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (f.if_owner::MAP (\u. u.of_owner) U)
    f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo (f.if_owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `!op. MEM op i.inst_operands ==> op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE` by
    (gen_tac >> disch_tac >> drule inl_fit_storage_operand_prov >>
     disch_then (qspec_then `op` mp_tac) >> simp[] >> metis_tac[]) >>
  irule inl_fit_storage_immutable_effect_operands >> simp[] >>
  qexistsl_tac [`B`,`C`,`U`,`vs`] >> simp[]
QED
