Theory ctorGeneratorShape
Ancestors
  ctorShapeProps ctorRegisterShape loweringShapeProps loweringShapeDefs
  loweringShapeRules moduleLowering compileEnv context emitHelper unitShapeDefs
  venomInst vyperCompiler list

Theorem deploy_fixed_region_plain_mode:
  !sz. loweringShapeDefs$shape_mode_step VP static F compiler_label (\st. T)
    (compile_fixed_region_with_id sz)
    (\p st. loweringShapeDefs$plain_operand VP st (SND p).buf_operand)
Proof
  gen_tac >> simp[compile_fixed_region_with_id_def] >>
  irule shape_step_bind_mode >> qexists_tac `\id st. T` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_id_mode >> simp[shape_mode_stable_def]) >>
  qx_gen_tac `id` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\out st. loweringShapeDefs$plain_operand VP st (Var out)` >> reverse conj_tac
  >- (mp_tac (Q.SPECL [`F`, `compiler_label`, `\st. T`]
        shape_step_fresh_var_mode) >> simp[shape_mode_stable_def]) >>
  qx_gen_tac `out` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. loweringShapeDefs$plain_operand VP st (Var out)` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  `loweringShapeDefs$shape_mode_stable VP static (\st. loweringShapeDefs$plain_operand VP st (Var out))` by
    (rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  mp_tac (Q.SPECL [`F`, `compiler_label`,
    `\st. loweringShapeDefs$plain_operand VP st (Var out)`,
    `mk_inst id ASSIGN [Lit 0w] [out]`] shape_step_emit_mode) >>
  simp[label_or_plain_def, plain_operand_def, shape_inst_names_def,
    stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def,
    mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
    is_read0_opcode_def, label_positions_ok_def, operand_case_not_label,
    is_terminator_def, is_param_opcode_def]
QED

Theorem deploy_cenv_exit_shape_mode[local]:
  cenv_shape_mode_ok VP static st cenv /\ cenv.ce_return_pc = NONE /\ jump_label_ok lbl ==>
  cenv_shape_mode_ok VP static st (cenv with ce_ctor_exit_label := SOME lbl)
Proof
  strip_tac >> gvs[cenv_shape_mode_ok_def] >> metis_tac[]
QED

Theorem deploy_constructor_tail_shape_mode:
  !cenv body imm nr key trans vw runtime_size immutables_len.
    cenv.ce_return_pc = NONE /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
    (static ==> ~EXISTS stmt_has_extend body) ==>
    loweringShapeDefs$shape_mode_step VP static F compiler_label
      (\st. cenv_shape_mode_ok VP static st cenv /\ loweringShapeDefs$plain_operand VP st imm)
      (do (if nr then compile_nonreentrant_lock key trans vw else return ());
          exit_lbl <- fresh_label "ctor_exit";
          compile_stmts (cenv with ce_ctor_exit_label := SOME exit_lbl)
            NoLoop NoneT body;
          cs <- comp_get;
          (if block_is_terminated cs then return ()
           else emit_inst JMP [Label exit_lbl] []);
          new_block exit_lbl;
          (if nr then compile_nonreentrant_unlock key trans vw else return ());
          compile_constructor_epilogue runtime_size immutables_len imm od)
      (\u st. T)
Proof
  rpt gen_tac >> strip_tac >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok VP static st cenv /\ loweringShapeDefs$plain_operand VP st imm` >>
  reverse conj_tac >- suspend "lock" >>
  gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\lbl st. (cenv_shape_mode_ok VP static st cenv /\ loweringShapeDefs$plain_operand VP st imm) /\
    compiler_label lbl` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_label_mode >> ho_match_mp_tac shape_stable_conj_mode >>
      simp[cenv_shape_ok_stable_mode] >> rw[shape_mode_stable_def] >>
      metis_tac[plain_operand_mono_mode]) >>
  qx_gen_tac `lbl` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. loweringShapeDefs$plain_operand VP st imm /\ compiler_label lbl` >>
  reverse conj_tac >- suspend "body" >>
  gen_tac >> BETA_TAC >> suspend "finish"
QED

Resume deploy_constructor_tail_shape_mode[lock]:
  Cases_on `nr` >> simp[]
  >- (mp_tac (Q.SPECL [`F`, `compiler_label`, `key`, `trans`, `vw`]
        compile_nonreentrant_lock_shape_mode) >>
      simp[shape_mode_step_def] >> rpt strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      `cenv_shape_mode_ok VP static st' cenv` by
        (mp_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
         rw[shape_mode_stable_def] >> metis_tac[]) >>
      metis_tac[plain_operand_mono_mode]) >>
  irule shape_step_return_mode >> simp[]
QED

Resume deploy_constructor_tail_shape_mode[body]:
  rename1 `~supported_stmts_expr_exists (expr_shape_root_mode static) ss` >>
  qspecl_then [`cenv with ce_ctor_exit_label := SOME lbl`,
    `NoLoop`, `NoneT`, `ss`] mp_tac (CONJUNCT2 compile_stmt_shape_mode) >>
  impl_tac >- asm_rewrite_tac[vyperTypeSystemTheory.is_inf_bytestring_type_def] >>
  simp[shape_mode_step_def, loop_ctx_shape_ok_def] >>
  rpt strip_tac >>
  `cenv_shape_mode_ok VP static st (cenv with ce_ctor_exit_label := SOME lbl)` by
    (irule deploy_cenv_exit_shape_mode >> simp[] >>
     gvs[jump_label_ok_def]) >>
  first_x_assum drule_all >> strip_tac >>
  metis_tac[plain_operand_mono_mode]
QED

Resume deploy_constructor_tail_shape_mode[finish]:
  irule shape_step_bind_mode >>
  qexists_tac `\cs st. loweringShapeDefs$plain_operand VP st imm /\ compiler_label lbl` >>
  reverse conj_tac
  >- simp[shape_mode_step_def, comp_get_def, shape_extends_refl_mode] >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. loweringShapeDefs$plain_operand VP st imm /\ compiler_label lbl` >>
  reverse conj_tac
  >- (IF_CASES_TAC >- (irule shape_step_return_mode >> simp[]) >>
      irule shape_step_conseq_mode >> irule_at Any shape_step_emit_inst_guarded_mode >>
      qexists_tac `\st. loweringShapeDefs$plain_operand VP st imm /\ compiler_label lbl` >>
      qexists_tac `compiler_label` >> simp[] >> conj_tac
      >- (rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
      simp[label_or_plain_def, lowered_inst_mode_ok_def, mk_inst_def,
        raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
        jump_label_ok_def, label_positions_ok_def, is_terminator_def,
        is_read0_opcode_def, operand_case_not_label, is_param_opcode_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. loweringShapeDefs$plain_operand VP st imm` >>
  reverse conj_tac
  >- (`loweringShapeDefs$shape_mode_stable VP static (\st. loweringShapeDefs$plain_operand VP st imm)` by
        (rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
      mp_tac (Q.SPECL [`F`, `compiler_label`, `\st. loweringShapeDefs$plain_operand VP st imm`, `lbl`]
        shape_step_new_block_mode) >>
      simp[shape_mode_step_def] >> rpt strip_tac >> gvs[] >>
      first_x_assum drule_all >> simp[] >> strip_tac >>
      metis_tac[plain_operand_mono_mode, shape_mode_stable_def]) >>
  gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. loweringShapeDefs$plain_operand VP st imm` >> reverse conj_tac
  >- (Cases_on `nr` >> simp[]
      >- (mp_tac (Q.SPECL [`F`, `compiler_label`, `key`, `trans`, `vw`]
            compile_nonreentrant_unlock_shape_mode) >>
          simp[shape_mode_step_def] >> rpt strip_tac >>
          first_x_assum drule_all >> strip_tac >> metis_tac[plain_operand_mono_mode]) >>
      irule shape_step_return_mode >> simp[]) >>
  gen_tac >> BETA_TAC >> irule compile_constructor_epilogue_shape_mode
QED

Finalise deploy_constructor_tail_shape_mode[local]

Theorem deploy_constructor_prefix_shape_mode:
  !cenv body pay nr key trans vw runtime_size immutables_len args data_size.
    (cenv_static_mode_ok static) cenv /\ cenv.ce_return_pc = NONE /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
    (static ==> ~EXISTS stmt_has_extend body) ==>
    loweringShapeDefs$shape_mode_step VP static F compiler_label (\st. T)
      (do (if ~pay then
             do cv <- emit_op CALLVALUE [];
                no_val <- emit_op ISZERO [cv]; emit_void ASSERT [no_val] od
           else return ());
          imm <- (if immutables_len > 0 then
                    do p <- compile_fixed_region_with_id immutables_len;
                       return (SND p).buf_operand od
                  else return (Lit 0w));
          ce <- compile_register_constructor_args
            (cenv with ce_imm_alloca :=
              (if immutables_len > 0 then SOME imm else NONE)) args 0 data_size;
          (if nr then compile_nonreentrant_lock key trans vw else return ());
          lbl <- fresh_label "ctor_exit";
          compile_stmts (ce with ce_ctor_exit_label := SOME lbl) NoLoop NoneT body;
          cs <- comp_get;
          (if block_is_terminated cs then return () else emit_inst JMP [Label lbl] []);
          new_block lbl;
          (if nr then compile_nonreentrant_unlock key trans vw else return ());
          compile_constructor_epilogue runtime_size immutables_len imm od)
      (\u st. T)
Proof
  ntac 11 gen_tac >> strip_tac >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. T` >> reverse conj_tac >- suspend "pay" >>
  gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\imm st. loweringShapeDefs$plain_operand VP st imm` >> reverse conj_tac
  >- suspend "allocate" >>
  qx_gen_tac `imm` >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\ce st. cenv_shape_mode_ok VP static st ce /\ loweringShapeDefs$plain_operand VP st imm /\
    ce.ce_return_pc = NONE` >> reverse conj_tac >- suspend "register" >>
  qx_gen_tac `ce` >> BETA_TAC >>
  irule shape_step_conseq_mode >> irule_at Any extbodies_assume_mode >>
  qexists_tac `ce.ce_return_pc = NONE` >>
  qexists_tac `\u st. T` >>
  qexists_tac `\st. cenv_shape_mode_ok VP static st ce /\ loweringShapeDefs$plain_operand VP st imm` >>
  qexists_tac `compiler_label` >> simp[] >>
  strip_tac >> irule deploy_constructor_tail_shape_mode >> asm_rewrite_tac[]
QED

Resume deploy_constructor_prefix_shape_mode[pay]:
  Cases_on `pay` >> simp[]
  >- (irule shape_step_return_mode >> simp[]) >>
  irule shape_step_bind_mode >> qexists_tac `\cv st. loweringShapeDefs$plain_operand VP st cv` >>
  reverse conj_tac
  >- (mp_tac (Q.SPECL [`F`, `compiler_label`, `\st. T`, `CALLVALUE`, `[]`]
        shape_step_emit_op_mode) >>
      simp[shape_mode_stable_def, lowered_inst_mode_ok_def, mk_inst_def,
        raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
        label_positions_ok_def, is_terminator_def, is_read0_opcode_def,
        is_param_opcode_def]) >>
  qx_gen_tac `cv` >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\v st. loweringShapeDefs$plain_operand VP st v` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_guarded_mode >>
      qexists_tac `\st. loweringShapeDefs$plain_operand VP st cv` >>
      qexists_tac `compiler_label` >> simp[] >> conj_tac
      >- (rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
      simp[label_or_plain_def, lowered_inst_mode_ok_def, mk_inst_def,
        raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
        label_positions_ok_def, is_terminator_def, is_read0_opcode_def,
        is_param_opcode_def, operand_case_not_label, plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `v` >> BETA_TAC >>
  rewrite_tac[extbodies_emit_inst_void |> GSYM] >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_inst_guarded_mode >>
  qexists_tac `\st. loweringShapeDefs$plain_operand VP st v` >> qexists_tac `compiler_label` >>
  simp[] >> conj_tac
  >- (rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[label_or_plain_def, lowered_inst_mode_ok_def, mk_inst_def,
    raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
    label_positions_ok_def, is_terminator_def, is_read0_opcode_def,
    is_param_opcode_def, operand_case_not_label, plain_operand_def,
    stackPlanTypesTheory.is_label_operand_def]
QED
Resume deploy_constructor_prefix_shape_mode[allocate]:
  IF_CASES_TAC
  >- (irule shape_step_bind_mode >>
      qexists_tac `\p st. loweringShapeDefs$plain_operand VP st (SND p).buf_operand` >>
      reverse conj_tac >- irule deploy_fixed_region_plain_mode >>
      gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_return_mode >> simp[plain_operand_def,
    stackPlanTypesTheory.is_label_operand_def]
QED
Resume deploy_constructor_prefix_shape_mode[register]:
  qmatch_goalsub_abbrev_tac `compile_register_constructor_args ce0 args 0 data_size` >>
  `!st. loweringShapeDefs$plain_operand VP st imm ==> cenv_shape_mode_ok VP static st ce0` by
    (rpt strip_tac >> simp[Abbr `ce0`] >>
     irule cenv_shape_ok_install_imm_alloca_mode >> simp[] >>
     metis_tac[cenv_static_ok_shape_ok_mode]) >>
  `ce0.ce_return_pc = NONE` by simp[Abbr `ce0`] >>
  qspecl_then [`args`, `ce0`, `0`, `data_size`] mp_tac
    compile_register_constructor_args_shape_mode >>
  simp[shape_mode_step_def] >> rpt strip_tac >>
  first_x_assum drule_all >> simp[] >> strip_tac >>
  metis_tac[plain_operand_mono_mode]
QED

Finalise deploy_constructor_prefix_shape_mode[local]

Theorem compile_generate_deploy_shape_mode:
  !has_constructor runtime_size immutables_len constructor_args data_size
   ctor_internal_fns cenv body is_payable is_nonreentrant nkey use_transient st1.
    compile_generate_deploy has_constructor runtime_size immutables_len
      constructor_args data_size ctor_internal_fns cenv body is_payable
      is_nonreentrant nkey use_transient (initial_compile_state "__deploy") =
        ((), st1) /\
    (has_constructor ==>
      (cenv_static_mode_ok static) cenv /\ cenv.ce_return_pc = NONE /\
      ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
      (static ==> ~EXISTS stmt_has_extend body) /\
      EVERY (internal_fn_shape_mode_ok static) ctor_internal_fns /\
      EVERY (\d. internal_label_ok (FST d))
        (internal_fn_descriptors ctor_internal_fns)) ==>
    shape_state st1 /\
    ?entry_blocks segs.
      all_blocks st1 = entry_blocks ++ FLAT segs /\
      entry_blocks <> [] /\ (HD entry_blocks).bb_label = "__deploy" /\
      EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry_blocks)) /\
      EVERY (\bb. EVERY (\inst. lowered_inst_mode_ok static F inst \/
        ~static /\ lowered_restore_ok entry_blocks inst) bb.bb_instructions)
        entry_blocks /\
      LIST_REL (internal_segment_mode_ok static)
        (internal_fn_descriptors (if has_constructor then ctor_internal_fns else []))
        segs
Proof
  rpt gen_tac >> Cases_on `has_constructor` >> simp[] >> strip_tac
  >- suspend "present"
  >> suspend "absent"
QED

Resume compile_generate_deploy_shape_mode[present]:
  rename1 `~supported_stmts_expr_exists (expr_shape_root_mode static) ss` >>
  `?g k t vw. cenv.ce_nonreentrant = (g,k,t,vw)` by
    metis_tac[pairTheory.ABS_PAIR_THM] >>
  drule_all (SRULE []
    (Q.INST [`VP` |-> `K T`] deploy_constructor_prefix_shape_mode)) >>
  disch_then (qspecl_then [`is_payable`, `is_nonreentrant`, `nkey`,
    `use_transient`, `vw`, `runtime_size`, `immutables_len`,
    `constructor_args`, `data_size`] assume_tac) >>
  qmatch_asmsub_abbrev_tac `shape_mode_step static F compiler_label (\st. T) prefix _` >>
  `compile_generate_deploy T runtime_size immutables_len constructor_args
     data_size ctor_internal_fns cenv ss is_payable is_nonreentrant nkey
     use_transient = comp_ignore_bind prefix
       (compile_internal_fn_bodies ctor_internal_fns)` by
    (qpat_x_assum `cenv.ce_nonreentrant = _` (fn th =>
       simp[th, compile_generate_deploy_def, Abbr `prefix`,
         comp_ignore_bind_def, comp_bind_assoc])) >>
  qpat_x_assum `compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  asm_rewrite_tac [] >>
  Cases_on `prefix (initial_compile_state "__deploy")` >>
  rename1 `prefix _ = (prefix_result, entry_st)` >>
  Cases_on `prefix_result` >>
  simp[comp_ignore_bind_def, comp_bind_def] >> strip_tac >>
  qpat_x_assum `shape_mode_step static _ _ _ _ _` mp_tac >> simp[shape_mode_step_def] >>
  disch_then drule >> simp[shape_state_initial_compile_state] >> strip_tac >>
  `shape_mode_extends static F jump_label_ok (initial_compile_state "__deploy") entry_st` by
    (irule shape_extends_LP_mono_mode >>
     qexists_tac `compiler_label` >> simp[jump_label_ok_def]) >>
  drule initial_entry_blocks_shape_mode >> strip_tac >>
  drule_all compile_internal_fn_bodies_shape_mode >> strip_tac >>
  conj_tac >- simp[] >>
  qexistsl_tac [`all_blocks entry_st`, `segs`] >> simp[]
QED

Resume compile_generate_deploy_shape_mode[absent]:
  gvs[compile_generate_deploy_def, comp_ignore_bind_def, comp_return_def,
    comp_bind_def] >>
  pairarg_tac >> gvs[] >>
  mp_tac (Q.SPECL [`runtime_size`, `immutables_len`]
    (Q.INST [`VP` |-> `K T`] compile_simple_deploy_shape_mode)) >>
  simp[shape_mode_step_def] >> disch_then drule >>
  simp[shape_state_initial_compile_state] >> strip_tac >>
  rename1 `shape_state st1` >>
  `shape_mode_extends static F jump_label_ok (initial_compile_state "__deploy") st1` by
    (irule shape_extends_LP_mono_mode >> qexists_tac `compiler_label` >>
     simp[jump_label_ok_def]) >>
  drule initial_entry_blocks_shape_mode >> strip_tac >>
  qexistsl_tac [`all_blocks st1`, `[]`] >> simp[internal_fn_descriptors_def]
QED

Finalise compile_generate_deploy_shape_mode

Theorem compile_generate_deploy_names:
  compile_generate_deploy has_constructor runtime_size immutables_len
    constructor_args data_size ctor_internal_fns cenv stmts is_payable
    is_nonreentrant nkey use_transient (initial_compile_state "__deploy") =
      ((),last) /\
  shape_fresh_names VP (initial_compile_state "__deploy") /\
  (has_constructor ==>
    cenv_static_mode_ok static cenv /\ cenv.ce_return_pc = NONE /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) stmts /\
    (static ==> ~EXISTS stmt_has_extend stmts) /\
    EVERY (internal_fn_shape_mode_ok static) ctor_internal_fns /\
    EVERY (\d. internal_label_ok (FST d))
      (internal_fn_descriptors ctor_internal_fns)) ==>
  EVERY (shape_inst_names VP) (added_insts (initial_compile_state "__deploy") last)
Proof
  Cases_on `has_constructor` >> simp[] >> strip_tac
  >- suspend "present"
  >> suspend "absent"
QED

Resume compile_generate_deploy_names[present]:
  `?g k t vw. cenv.ce_nonreentrant = (g,k,t,vw)` by
    metis_tac[pairTheory.ABS_PAIR_THM] >>
  drule_all (SRULE [] deploy_constructor_prefix_shape_mode) >>
  disch_then (qspecl_then [`VP`, `is_payable`, `is_nonreentrant`, `nkey`,
    `use_transient`, `vw`, `runtime_size`, `immutables_len`,
    `constructor_args`, `data_size`] assume_tac) >>
  qmatch_asmsub_abbrev_tac
    `loweringShapeDefs$shape_mode_step VP static F compiler_label (\st. T) prefix _` >>
  `compile_generate_deploy T runtime_size immutables_len constructor_args
     data_size ctor_internal_fns cenv stmts is_payable is_nonreentrant nkey
     use_transient = comp_ignore_bind prefix
       (compile_internal_fn_bodies ctor_internal_fns)` by
    (qpat_x_assum `cenv.ce_nonreentrant = _` (fn th =>
       simp[th, compile_generate_deploy_def, Abbr `prefix`,
         comp_ignore_bind_def, comp_bind_assoc])) >>
  qpat_x_assum `compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  asm_rewrite_tac [] >> Cases_on `prefix (initial_compile_state "__deploy")` >>
  rename1 `prefix _ = (u,mid)` >> Cases_on `u` >>
  simp[comp_ignore_bind_def, comp_bind_def] >> strip_tac >>
  assume_tac (Q.SPEC `"__deploy"` shape_state_initial_compile_state) >>
  drule_all compile_internal_fn_bodies_after_prefix_names >> simp[]
QED

Resume compile_generate_deploy_names[absent]:
  gvs[compile_generate_deploy_def, comp_ignore_bind_def, comp_return_def,
      comp_bind_def] >>
  pairarg_tac >> gvs[] >>
  mp_tac (Q.SPECL [`runtime_size`, `immutables_len`] compile_simple_deploy_shape_mode) >>
  simp[shape_mode_step_def] >> disch_then drule >>
  simp[shape_state_initial_compile_state, shape_mode_extends_def]
QED

Finalise compile_generate_deploy_names

(* The static shape facts used by the existing clients. *)

Theorem compile_generate_deploy_shape:
  !has_constructor runtime_size immutables_len constructor_args data_size
   ctor_internal_fns cenv body is_payable is_nonreentrant nkey use_transient st1.
    compile_generate_deploy has_constructor runtime_size immutables_len
      constructor_args data_size ctor_internal_fns cenv body is_payable
      is_nonreentrant nkey use_transient (initial_compile_state "__deploy") =
        ((), st1) /\
    (has_constructor ==>
      cenv_static_ok cenv /\ cenv.ce_return_pc = NONE /\
      ~supported_stmts_expr_exists expr_shape_root body /\
      ~EXISTS stmt_has_extend body /\
      EVERY internal_fn_shape_ok ctor_internal_fns /\
      EVERY (\d. internal_label_ok (FST d))
        (internal_fn_descriptors ctor_internal_fns)) ==>
    shape_state st1 /\
    ?entry_blocks segs.
      all_blocks st1 = entry_blocks ++ FLAT segs /\
      entry_blocks <> [] /\ (HD entry_blocks).bb_label = "__deploy" /\
      EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry_blocks)) /\
      EVERY (\bb. EVERY (lowered_inst_ok F) bb.bb_instructions) entry_blocks /\
      LIST_REL internal_segment_ok
        (internal_fn_descriptors (if has_constructor then ctor_internal_fns else []))
        segs
Proof
  mp_tac (SIMP_RULE bool_ss
    [lowered_inst_mode_ok_static, expr_shape_root_mode_static,
     cenv_static_mode_ok_static, internal_fn_shape_mode_ok_static,
     internal_segment_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_generate_deploy_shape_mode)) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  DISCH_THEN ACCEPT_TAC
QED
