Theory runtimePeakScopedSuppliersScratch
Ancestors
  runtimePeakMemoryPackage linkedRuntimeDallocaWindows deployPeakMemoryBound
  loweringShapeProps loweringShapeDefs compileUnit compileVyper moduleLowering
  stmtLowering compileEnv venomInst list pair pred_set runtimeUnitShapeMods
  runtimePeakMemoryStmtAll runtimePeakMemoryStmt runtimePeakMemoryExprAll
  runtimePeakMemoryExpr supportedStmtTraverseFalse supportedTraverseFalse
  ctorGeneratorShape ctorRegisterShape loweringShapeRules loweringFunctionOpcodes
  context emitHelper intCallPrologueShape unitShapeDefs
  runtimePeakMemoryCode externalEntryChecks abiDecoderCounters
  emitHelperProps loweringStateRelDefs placeMemoryCodeLayout

(* Supplier lane. Obtain the scoped witness at the always-true window
   and the bare linked region at the actual window. *)
Theorem linked_runtime_external_body_regions_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  exts = MAP (set_external_package_target target o package_external_fn_unit mods tr keys) fs /\
  EVERY (external_fn_shape_mode_ok F) exts ==>
  EVERY (\(k,ce,args,cds,pay,nr,key,trans,view,ss,rt).
    !st. compile_state_ok st /\ shape_state st ==>
      peak_region_with_scoped_extend_runs mods window {} {} st
        (SND (compile_external_function_body ce args nr key trans view ss rt st)) /\
      shape_state
        (SND (compile_external_function_body ce args nr key trans view ss rt st))) exts
Proof
  cheat
QED

Theorem linked_runtime_fallback_body_regions_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  fb = set_fallback_package_target target (package_fallback_fn_unit mods tr keys fallback) /\
  fallback_shape_mode_ok F fb ==>
  case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,ss,rt) =>
    !st. compile_state_ok st /\ shape_state st ==>
      peak_region_with_scoped_extend_runs mods window {} {} st
        (SND (compile_fallback_body ce pay nr key trans view ss rt st)) /\
      shape_state (SND (compile_fallback_body ce pay nr key trans view ss rt st))
Proof
  cheat
QED

Theorem linked_runtime_group_regions_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  groups = MAP (package_external_group_unit mods target tr keys) fs /\
  EVERY (external_group_shape_mode_ok F) groups ==>
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,trans,view,ss,rt) =>
      ce.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_struct_fields = make_struct_fields_map_mods mods /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\ shape_state st /\
        cenv_shape_mode_ok (K T) F st env ==>
        peak_region_with_scoped_extend_runs mods window {} {} st
          (SND (compile_stmts env NoLoop ty ss st)) /\
          shape_state (SND (compile_stmts env NoLoop ty ss st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_struct_fields = make_struct_fields_map_mods mods /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\ shape_state st /\
        cenv_shape_mode_ok (K T) F st env ==>
        peak_region_with_scoped_extend_runs mods window {} {} st
          (SND (compile_stmts env NoLoop ty common.ec_body st)) /\
          shape_state (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\
        compile_state_ok st /\ shape_state st /\
        cenv_shape_mode_ok (K T) F st common.ec_env ==>
        peak_region_with_scoped_extend_runs mods window {} {} st
          (SND (compile_expr common.ec_env ct e st)))) groups
Proof
  cheat
QED

Theorem runtime_common_body_region_scoped:
  external_common_shape_mode_ok F common /\ common.ec_env.ce_ctor_exit_label = NONE /\
  common.ec_env.ce_struct_fields = make_struct_fields_map_mods mods /\
  (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
    env.ce_struct_fields = make_struct_fields_map_mods mods /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\ shape_state st /\
    cenv_shape_mode_ok (K T) F st env ==>
    peak_region_with_scoped_extend_runs mods window {} {} st
      (SND (compile_stmts env NoLoop ty common.ec_body st)) /\
      shape_state (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
  compile_state_ok st /\ shape_state st /\ kwarg_vars_shape_mode (K T) F st vars ==>
  peak_region_with_scoped_extend_runs mods window {} {} st
    (SND (compile_common_function_body common.ec_env common.ec_pos_args vars
      common.ec_nonreentrant common.ec_nkey common.ec_transient common.ec_view
      common.ec_body common.ec_return st)) /\
  shape_state (SND (compile_common_function_body common.ec_env common.ec_pos_args vars
    common.ec_nonreentrant common.ec_nkey common.ec_transient common.ec_view
    common.ec_body common.ec_return st))
Proof
  cheat
QED

Theorem internal_scoped_prefix_shape:
  cenv_static_mode_ok F ce ==>
  shape_mode_step (K T) F T compiler_label (\st. internal_label_ok st.cs_current_bb)
    (do imm <- (if ctor /\ im > 0 then
                  do p <- compile_fixed_region_with_id im;
                     return (SOME (SND p).buf_operand) od else return NONE);
        rb <- (if buf then do op <- emit_op PARAM [Lit 0w]; return (SOME op) od
               else return NONE);
        r <- compile_internal_prologue_args ce params (if buf then 1 else 0);
        pc <- emit_op RETPC_PARAM [Lit (n2w (SND r))];
        (case ret of SOME ty => if ce.ce_returns_count > 0 then
             do compile_alloc_buffer (type_memory_bytes ce ty); return () od
           else return () | NONE => return ());
        (if nr then compile_nonreentrant_lock key tr vw else return ());
        return ((FST r) with
          <| ce_return_buf := (case (rb,ce.ce_return_buf) of
                (SOME op,SOME (MemLoc _ sz)) => SOME (PtrVar op sz)
                | _ => ce.ce_return_buf);
             ce_return_pc := SOME (PtrVar pc 0);
             ce_imm_alloca := imm; ce_alloca_locals := T |>,pc) od)
    (\(env,pc) st. cenv_shape_mode_ok (K T) F st env /\
       env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
       retpc_operand (K T) st pc)
Proof
  strip_tac >> irule shape_step_bind_mode >>
  qexists_tac `\imm st. (!b. imm = SOME b ==> plain_operand (K T) st b) /\
    internal_label_ok st.cs_current_bb` >> reverse conj_tac
  >- (qspecl_then [`ctor`,`im`] assume_tac
        (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_internal_imm_alloc_shape_mode) >>
      drule_then (qspec_then `internal_label_ok` mp_tac) shape_step_keep_bb_mode >>
      impl_tac >- (rpt gen_tac >> IF_CASES_TAC >>
        simp[compile_fixed_region_with_id_def,comp_bind_def,comp_ignore_bind_def,
             comp_return_def,fresh_id_def,fresh_var_def,emit_def] >> strip_tac >> gvs[]) >>
      simp[]) >>
  qx_gen_tac `imm` >> BETA_TAC >>
  qabbrev_tac `imm_ok = \st. !b. imm = SOME b ==> plain_operand (K T) st b` >>
  `shape_mode_stable (K T) F imm_ok` by
    (simp[Abbr `imm_ok`,shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  irule shape_step_bind_mode >> qexists_tac
    `\rb st. (imm_ok st /\ (!op. rb = SOME op ==> plain_operand (K T) st op)) /\
      internal_label_ok st.cs_current_bb` >> reverse conj_tac
  >- (Cases_on `buf` >> simp[] >-
      (irule shape_step_bind_mode >>
       qexists_tac `\op st. (imm_ok st /\ plain_operand (K T) st op) /\
          internal_label_ok st.cs_current_bb` >> conj_tac
       >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
       mp_tac (Q.SPECL [`T`,`compiler_label`,`imm_ok`,`PARAM`,`[Lit 0w]`]
           (Q.INST [`VP` |-> `K T`,`static` |-> `F`] shape_step_emit_op_mode)) >>
       simp[shape_mode_stable_def,label_or_plain_def,plain_operand_def,
         stackPlanTypesTheory.is_label_operand_def,lowered_inst_mode_ok_def,
         mk_inst_def,raw_opcode_ok_def,inst_shape_ok_def,inst_jump_labels_ok_def,
         is_read0_opcode_def,label_positions_ok_def,is_terminator_def] >> strip_tac >>
       drule_then (qspec_then `internal_label_ok` mp_tac) shape_step_keep_bb_mode >>
       impl_tac >- MATCH_ACCEPT_TAC emit_op_keep_bb >> simp[]) >>
      irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `rb` >> BETA_TAC >>
  qabbrev_tac `rb_ok = \st. imm_ok st /\ (!op. rb = SOME op ==> plain_operand (K T) st op)` >>
  `shape_mode_stable (K T) F rb_ok` by
    (simp[Abbr `rb_ok`] >> ho_match_mp_tac shape_stable_conj_mode >>
      simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  irule shape_step_bind_mode >> qexists_tac
    `\r st. (rb_ok st /\ cenv_shape_mode_ok (K T) F st
         (FST r with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>)) /\
      internal_label_ok st.cs_current_bb /\
      FST r = ce with ce_vars := (FST r).ce_vars` >> reverse conj_tac
  >- (qspecl_then [`params`,`ce`,`if buf then 1 else 0`] assume_tac
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_internal_prologue_args_shape_mode) >>
      drule shape_step_frame_mode >> disch_then (qspec_then `rb_ok` mp_tac) >>
      simp[] >> strip_tac >>
      drule_then (qspec_then `internal_label_ok` mp_tac) shape_step_keep_bb_mode >>
      impl_tac >- MATCH_ACCEPT_TAC compile_internal_prologue_args_keep_bb >>
      simp[shape_mode_step_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
      `cenv_shape_mode_ok (K T) F st (ce with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>)` by
        (irule cenv_static_ok_shape_ok_mode >> fs[cenv_static_mode_ok_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `!st x st'. compile_internal_prologue_args _ _ _ st = _ /\ _ ==> _`
        (qspecl_then [`st`,`r`,`st'`] mp_tac) >> simp[] >> strip_tac >>
      drule_all_then strip_assume_tac (SRULE [] compile_internal_prologue_args_shape) >> gvs[]) >>
  qx_gen_tac `r` >> BETA_TAC >>
  qabbrev_tac `args_ok = \st. rb_ok st /\ cenv_shape_mode_ok (K T) F st
    (FST r with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>) /\
       FST r = ce with ce_vars := (FST r).ce_vars` >>
  `shape_mode_stable (K T) F args_ok` by
    (simp[Abbr `args_ok`] >> ho_match_mp_tac shape_stable_conj_mode >>
     simp[] >> ho_match_mp_tac shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode,shape_mode_stable_def]) >>
  irule shape_step_bind_mode >> qexists_tac
    `\pc st. args_ok st /\ retpc_operand (K T) st pc` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      irule_at Any (Q.SPECL [`compiler_label`,`args_ok`,`n2w (SND r)`]
        shape_step_emit_op_retpc_mode) >> simp[Abbr `args_ok`] >>
      qexists_tac `\st. rb_ok st /\ cenv_shape_mode_ok (K T) F st
        (FST r with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>) /\
        FST r = ce with ce_vars := (FST r).ce_vars` >> simp[]) >>
  qx_gen_tac `pc` >> BETA_TAC >>
  qabbrev_tac `pc_ok = \st. args_ok st /\ retpc_operand (K T) st pc` >>
  `shape_mode_stable (K T) F pc_ok` by
    (simp[Abbr `pc_ok`] >> ho_match_mp_tac shape_stable_conj_mode >>
      simp[shape_mode_stable_def] >> metis_tac[retpc_operand_mono_mode]) >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. pc_ok st` >> reverse conj_tac
  >- (Cases_on `ret` >> simp[shape_step_return_mode] >>
      IF_CASES_TAC >> simp[shape_step_return_mode] >>
      irule shape_step_ignore_bind_mode >> qexists_tac `\u st. pc_ok st` >>
      simp[shape_step_return_mode] >>
      irule shape_step_frame_from_mode >> irule_at Any compile_alloc_buffer_shape_triv_mode >>
      qexists_tac `pc_ok` >> simp[]) >>
  gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. pc_ok st` >> reverse conj_tac
  >- (Cases_on `nr` >> simp[shape_step_return_mode] >>
      irule shape_step_frame_from_mode >> irule_at Any compile_nonreentrant_lock_shape_mode >>
      qexists_tac `pc_ok` >> simp[]) >>
  gen_tac >> BETA_TAC >> irule shape_step_return_mode >>
  simp[Abbr `pc_ok`,Abbr `args_ok`,Abbr `rb_ok`,Abbr `imm_ok`] >> rpt strip_tac >>
  qpat_x_assum `FST r = ce with ce_vars := _` (fn th =>
    map_every (fn tm => assume_tac (SIMP_RULE (srw_ss()) [] (AP_TERM (Parse.Term tm) th)))
      [`\e:compile_env. e.ce_func_defaults`, `\e:compile_env. e.ce_struct_fields`,
       `\e:compile_env. e.ce_return_buf`]) >>
  fs[cenv_shape_mode_ok_def,cenv_static_mode_ok_def] >>
  Cases_on `rb` >> Cases_on `ce.ce_return_buf` >> gvs[loc_shape_ok_def] >>
  rpt strip_tac >> res_tac >> fs[]
QED

Triviality internal_scoped_region:
  cenv_static_mode_ok F ce /\ ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_struct_fields = ce.ce_struct_fields /\ env.ce_ctor_exit_label = NONE /\
    compile_state_ok st /\ shape_state st /\ cenv_shape_mode_ok (K T) F st env ==>
    peak_region_with_scoped_extend_runs mods window {} {} st
      (SND (compile_stmts env NoLoop ty ss st))) /\
  compile_state_ok st /\ shape_state st /\ internal_label_ok st.cs_current_bb ==>
  peak_region_with_scoped_extend_runs mods window {} {} st
    (SND (compile_internal_function ce params buf nr key tr vw ctor im ss ret st))
Proof
  strip_tac >>
  qabbrev_tac `p = (do imm <- (if ctor /\ im > 0 then
                  do p <- compile_fixed_region_with_id im;
                     return (SOME (SND p).buf_operand) od else return NONE);
        rb <- (if buf then do op <- emit_op PARAM [Lit 0w]; return (SOME op) od
               else return NONE);
        r <- compile_internal_prologue_args ce params (if buf then 1 else 0);
        pc <- emit_op RETPC_PARAM [Lit (n2w (SND r))];
        (case ret of SOME ty => if ce.ce_returns_count > 0 then
             do compile_alloc_buffer (type_memory_bytes ce ty); return () od
           else return () | NONE => return ());
        (if nr then compile_nonreentrant_lock key tr vw else return ());
        return ((FST r) with
          <| ce_return_buf := (case (rb,ce.ce_return_buf) of
                (SOME op,SOME (MemLoc _ sz)) => SOME (PtrVar op sz)
                | _ => ce.ce_return_buf);
             ce_return_pc := SOME (PtrVar pc 0);
             ce_imm_alloca := imm; ce_alloca_locals := T |>,pc) od)` >>
  Cases_on `p st` >> PairCases_on `q` >> rename1 `_ = ((env,pc),b)` >>
  qmatch_asmsub_abbrev_tac `prefix st = ((env,pc),b)` >>
  qabbrev_tac `ty = case ret of SOME t => t | NONE => BaseT BoolT` >>
  qabbrev_tac `t = SND (compile_stmts env NoLoop ty ss b)` >>
  qabbrev_tac `fin = SND ((do cs <- comp_get;
    (if block_is_terminated cs then return () else
       do (if nr then compile_nonreentrant_unlock key tr vw else return ());
          (case ret of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] []) od);
    return () od) t)` >>
  `peak_target_region_step window {} {} st b /\
    EVERY (\i. i.inst_opcode <> SETFMP) (added_insts st b)` by
    (mp_tac (Q.INST [`s` |-> `st`,`w` |-> `window`] runtime_internal_scaffold_prefix) >> simp[GSYM (Abbr `prefix`)]) >>
  `shape_mode_extends (K T) F T compiler_label st b /\ shape_state b /\
    cenv_shape_mode_ok (K T) F b env /\ env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_struct_fields = ce.ce_struct_fields /\ retpc_operand (K T) b pc` by
    (mp_tac internal_scoped_prefix_shape >> simp[shape_mode_step_def,GSYM (Abbr `prefix`)] >>
     strip_tac >> first_x_assum (qspecl_then [`st`,`(env,pc)`,`b`] mp_tac) >> simp[]) >>
  `env.ce_ctor_exit_label = NONE` by
    (qpat_x_assum `prefix st = _` mp_tac >>
     simp_tac bool_ss [Abbr `prefix`,Abbr `p`,comp_bind_def,comp_ignore_bind_def,comp_return_def,pairTheory.UNCURRY] >>
     simp_tac bool_ss [pairTheory.ELIM_UNCURRY,LET_THM] >> strip_tac >>
     qmatch_asmsub_abbrev_tac `compile_internal_prologue_args ce params idx mid` >>
     Cases_on `compile_internal_prologue_args ce params idx mid` >>
     drule compile_internal_prologue_args_shape >> strip_tac >> gvs[]) >>
  `compile_state_ok b /\ st.cs_next_var <= b.cs_next_var` by
    fs[peak_target_region_step_def,peak_target_emit_step_def,shape_mode_extends_def] >>
  `peak_region_with_scoped_extend_runs mods window {} {} b t` by simp[Abbr `t`] >>
  `compile_state_ok t` by fs[peak_target_region_step_def,peak_target_emit_step_def] >>
  `b.cs_next_var <= t.cs_next_var` by simp[Abbr `t`,SRULE [abi_decoder_vars_mono_def] compile_stmts_vars_mono] >>
  `peak_target_region_step window {} {} t fin /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts t fin) /\
    EVERY (shape_inst_names (not_fresh_at b)) (added_insts t fin) /\ fin.cs_next_var = t.cs_next_var` by
    (mp_tac (Q.INST [`b` |-> `b`, `s` |-> `t`, `w` |-> `window`] (INST_TYPE [alpha |-> ``:type``] runtime_internal_scaffold_suffix)) >> simp[Abbr `fin`]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} t fin` by
    (mp_tac (Q.INST [`window` |-> `window`,`allowed` |-> `{}:string set`,`binds` |-> `{}:string set`,
      `st` |-> `t`,`st'` |-> `fin`] peak_target_region_step_no_restore_scoped_runs) >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} b fin` by
    (irule peak_target_region_step_compose_scoped_extend_runs >> qexists_tac `t` >> simp[] >>
     rpt strip_tac >> fs[EVERY_MEM,shape_inst_names_def] >> rpt strip_tac >>
     disj1_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >> qexists_tac `b` >> simp[] >> res_tac) >>
  `peak_target_region_step window {} {} st fin` by
    (irule peak_target_region_step_compose >> qexists_tac `b` >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} st fin` by
    (mp_tac (Q.INST [`a` |-> `st`,`b` |-> `b`,`c` |-> `fin`,
      `t` |-> `{}:string set`,`p` |-> `{}:string set`,`more` |-> `{}:string set`,
      `binds` |-> `{}:string set`,`w` |-> `window`] peak_target_scoped_runs_after_plain_prefix) >>
     impl_tac >- (simp[] >> fs[peak_target_region_step_def]) >> simp[]) >>
  `compile_internal_function ce params buf nr key tr vw ctor im ss ret =
    comp_bind prefix (\(e,r). do compile_stmts e NoLoop ty ss; cs <- comp_get;
      (if block_is_terminated cs then return () else do
         (if nr then compile_nonreentrant_unlock key tr vw else return ());
         (case ret of NONE => emit_inst RET [r] [] | SOME _ => emit_inst INVALID [] []) od);
      return () od)` by
    simp[Abbr `prefix`,Abbr `p`,Abbr `ty`,compile_internal_function_def,
         comp_bind_assoc,comp_ignore_bind_def,fragFuelTheory.comp_bind_return] >>
  `SND (compile_internal_function ce params buf nr key tr vw ctor im ss ret st) = fin` suffices_by
    (simp_tac bool_ss [] >> disch_then SUBST1_TAC >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_rewrite_tac []) >>
  asm_simp_tac bool_ss [comp_bind_def,comp_ignore_bind_def,pairTheory.ELIM_UNCURRY] >>
  simp_tac bool_ss [Abbr `fin`,Abbr `t`,comp_bind_def,comp_ignore_bind_def,
    comp_get_def,comp_return_def,pairTheory.ELIM_UNCURRY,LET_THM,pairTheory.FST,pairTheory.SND]
QED

Theorem linked_internal_package_regions_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  packages =
    MAP (set_internal_package_target target o package_internal_fn_unit mods tr keys mode ilen) fs /\
  EVERY (internal_fn_shape_mode_ok F) packages ==>
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !st. compile_state_ok st /\ shape_state st /\ internal_label_ok st.cs_current_bb ==>
      peak_region_with_scoped_extend_runs mods window {} {} st
        (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt st))) packages
Proof
  suspend "assembly"
QED

Triviality ctor_scoped_prefix_shape:
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE ==>
  shape_mode_step (K T) F F compiler_label (\st. T)
    (do compile_entry_checks 0 pay;
        imm <- (if cap > 0 then do p <- compile_fixed_region_with_id cap;
                   return (SND p).buf_operand od else return (Lit 0w));
        env <- compile_register_constructor_args
          (ce with ce_imm_alloca := (if cap > 0 then SOME imm else NONE)) args 0 data_size;
        (if nr then compile_nonreentrant_lock key tr vw else return ());
        lbl <- fresh_label "ctor_exit";
        return (imm,env with ce_ctor_exit_label := SOME lbl,lbl) od)
    (\(imm,env,lbl) st. cenv_shape_mode_ok (K T) F st env /\ plain_operand (K T) st imm /\
       env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
       env.ce_return_pc = NONE /\ env.ce_ctor_exit_label = SOME lbl /\ compiler_label lbl)
Proof
  strip_tac >> irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >>
  reverse conj_tac >- simp[compile_entry_checks_shape_mode] >> gen_tac >> BETA_TAC >>
  irule shape_step_bind_mode >> qexists_tac `\imm st. plain_operand (K T) st imm` >>
  reverse conj_tac
  >- (IF_CASES_TAC
      >- (irule shape_step_bind_mode >> qexists_tac `\p st. plain_operand (K T) st (SND p).buf_operand` >>
          reverse conj_tac >- irule deploy_fixed_region_plain_mode >>
          gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
      irule shape_step_return_mode >> simp[plain_operand_def,stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `imm` >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\env st. cenv_shape_mode_ok (K T) F st env /\ plain_operand (K T) st imm /\
    env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_return_pc = NONE` >>
  reverse conj_tac >-
    (qmatch_goalsub_abbrev_tac `compile_register_constructor_args ce0 args 0 data_size` >>
     `!st. plain_operand (K T) st imm ==> cenv_shape_mode_ok (K T) F st ce0` by
       (rpt strip_tac >> simp[Abbr `ce0`] >> irule cenv_shape_ok_install_imm_alloca_mode >>
        simp[] >> metis_tac[cenv_static_ok_shape_ok_mode]) >>
     `ce0.ce_return_pc = NONE /\ ce0.ce_func_defaults = ce.ce_func_defaults /\
       ce0.ce_struct_fields = ce.ce_struct_fields` by simp[Abbr `ce0`] >>
     mp_tac (Q.SPECL [`args`,`ce0`,`0`,`data_size`]
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_register_constructor_args_shape_mode)) >>
     simp[shape_mode_step_def] >> rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
     metis_tac[plain_operand_mono_mode, register_constructor_args_defaults,
       register_constructor_args_struct_fields, pairTheory.FST]) >>
  qx_gen_tac `env` >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok (K T) F st env /\ plain_operand (K T) st imm /\
    env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_return_pc = NONE` >>
  reverse conj_tac >-
    (Cases_on `nr` >> simp[shape_step_return_mode] >>
     mp_tac (Q.SPECL [`F`,`compiler_label`,`key`,`tr`,`vw`]
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_nonreentrant_lock_shape_mode)) >>
     simp[shape_mode_step_def] >> rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
     metis_tac[plain_operand_mono_mode, SIMP_RULE bool_ss [shape_mode_stable_def]
       (Q.SPEC `env` (Q.INST [`VP` |-> `K T`,`static` |-> `F`] cenv_shape_ok_stable_mode))]) >>
  gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\lbl st. (cenv_shape_mode_ok (K T) F st env /\ plain_operand (K T) st imm /\
    env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_return_pc = NONE) /\ compiler_label lbl` >>
  reverse conj_tac >-
    (ho_match_mp_tac shape_step_fresh_label_mode >> simp[shape_mode_stable_def] >>
     metis_tac[plain_operand_mono_mode, SIMP_RULE bool_ss [shape_mode_stable_def]
       (Q.SPEC `env` (Q.INST [`VP` |-> `K T`,`static` |-> `F`] cenv_shape_ok_stable_mode))]) >>
  qx_gen_tac `lbl` >> BETA_TAC >> irule shape_step_return_mode >>
  simp[cenv_shape_mode_ok_def,jump_label_ok_def] >> metis_tac[]
QED

Triviality ctor_scoped_suffix_gap:
  shape_state t /\ plain_operand (K T) a imm /\
  plain_operand (K T) t imm /\
  a.cs_next_var <= t.cs_next_var /\ compiler_label lbl /\
  a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= t.cs_next_var /\
  fin = SND ((do emit_jmp_if_not_terminated lbl; new_block lbl;
      (if nr then compile_nonreentrant_unlock key tr vw else return ());
      compile_constructor_epilogue runtime_size cap imm od) t) ==>
    t.cs_next_var <= fin.cs_next_var /\
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts t fin)
Proof
  strip_tac >>
  qabbrev_tac `VP = \v. not_fresh_at es v \/ ~not_fresh_at es' v` >>
  `shape_fresh_names VP t` by
    (simp[shape_fresh_names_def,Abbr `VP`] >> metis_tac[not_fresh_at_mono]) >>
  `plain_operand VP t imm` by
    (fs[plain_operand_def,Abbr `VP`] >> metis_tac[not_fresh_at_mono]) >>
  qabbrev_tac `R = \st. plain_operand VP st imm` >>
  `shape_mode_stable VP F R` by
    (rw[shape_mode_stable_def,Abbr `R`] >> metis_tac[plain_operand_mono_mode]) >>
  `shape_mode_step VP F F compiler_label (\st. T)
      (emit_jmp_if_not_terminated lbl) (\u st. T)` by
    (simp[emit_jmp_if_not_terminated_def] >>
     irule shape_step_bind_mode >> qexists_tac `\cs st. T` >>
     conj_tac >- (gen_tac >> BETA_TAC >> IF_CASES_TAC
       >- simp[shape_step_return_mode] >>
       mp_tac (Q.SPECL [`F`,`compiler_label`,`\st. T`,`JMP`,`[Label lbl]`,`[]`]
         (Q.INST [`VP` |-> `VP`,`static` |-> `F`] shape_step_emit_inst_mode)) >>
       simp[shape_mode_stable_def,label_or_plain_def,stackPlanTypesTheory.is_label_operand_def,
         lowered_inst_mode_ok_def,mk_inst_def,raw_opcode_ok_def,inst_shape_ok_def,
         inst_jump_labels_ok_def,is_terminator_def,is_read0_opcode_def,
         label_positions_ok_def,operand_case_not_label,is_param_opcode_def,jump_label_ok_def]) >>
     simp[shape_mode_step_def,comp_get_def,shape_extends_refl_mode]) >>
  `!m:unit compiler. shape_mode_step VP F F compiler_label (\st. T) m (\u st. T) ==>
      shape_mode_step VP F F compiler_label R m (\u st. R st)` by
    (rpt strip_tac >> drule_all (Q.INST [`R` |-> `R`] shape_step_frame_mode) >> simp[Abbr `R`]) >>
  `shape_mode_step VP F F compiler_label R
    (do emit_jmp_if_not_terminated lbl; new_block lbl;
      (if nr then compile_nonreentrant_unlock key tr vw else return ());
      compile_constructor_epilogue runtime_size cap imm od) (\u st. T)` by
    (irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >>
     simp[] >>
     irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >>
     reverse conj_tac >- (simp[Abbr `R`,shape_step_new_block_mode,compiler_label_not_internal,
       shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
     simp[] >> irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >>
     conj_tac >- (gen_tac >> simp[Abbr `R`,ctorShapePropsTheory.compile_constructor_epilogue_shape_mode]) >>
     Cases_on `nr` >> simp[ETA_AX] >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss [ETA_AX]) >> first_x_assum irule >>
     simp[compile_nonreentrant_unlock_shape_mode,shape_step_return_mode]) >>
  qpat_x_assum `shape_mode_step _ _ _ _ R _ _` mp_tac >>
  simp[shape_mode_step_def,Abbr `R`] >> disch_then (qspec_then `t` mp_tac) >>
  qmatch_goalsub_abbrev_tac `SND p` >> Cases_on `p` >>
  simp[shape_mode_extends_def,Abbr `VP`]
QED

Theorem deploy_constructor_entry_region_scoped:
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\
  ce.ce_struct_fields = make_struct_fields_map_mods mods /\
  (!env st. env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_return_pc = NONE /\
    env.ce_struct_fields = make_struct_fields_map_mods mods /\
    compile_state_ok st /\ shape_state st /\ cenv_shape_mode_ok (K T) F st env ==>
    peak_region_with_scoped_extend_runs mods window (peak_stmt_targets env NoLoop) {} st
      (SND (compile_stmts env NoLoop NoneT fbody st)) /\
      shape_state (SND (compile_stmts env NoLoop NoneT fbody st))) /\
  compile_state_ok s /\ shape_state s ==>
  peak_region_with_scoped_extend_runs mods window {} {} s
    (SND (compile_generate_deploy T runtime_size cap args data_size [] ce fbody pay nr key tr s))
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `?x y z vw. ce.ce_nonreentrant = (x,y,z,vw)` by metis_tac[pairTheory.ABS_PAIR_THM] >>
  qabbrev_tac `p = do compile_entry_checks 0 pay;
       imm <- (if cap > 0 then do v <- compile_fixed_region_with_id cap;
                 return (SND v).buf_operand od else return (Lit 0w));
       env <- compile_register_constructor_args
         (ce with ce_imm_alloca := (if cap > 0 then SOME imm else NONE)) args 0 data_size;
       (if nr then compile_nonreentrant_lock key tr vw else return ());
       return (imm,env) od` >>
  Cases_on `p s` >> PairCases_on `q` >> rename1 `p s = ((imm,env),a)` >>
  Cases_on `fresh_label "ctor_exit" a` >> rename1 `fresh_label "ctor_exit" a = (lbl,b)` >>
  qabbrev_tac `env1 = env with ce_ctor_exit_label := SOME lbl` >>
  qabbrev_tac `t = SND (compile_stmts env1 NoLoop NoneT fbody b)` >>
  qabbrev_tac `fin = SND ((do emit_jmp_if_not_terminated lbl; new_block lbl;
    (if nr then compile_nonreentrant_unlock key tr vw else return ());
    compile_constructor_epilogue runtime_size cap imm od) t)` >>
  `peak_target_region_step window {} {} s a /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s a)` by
    (mp_tac (CONJUNCT1 deploy_constructor_scaffold_cuts) >> simp[GSYM (Abbr `p`)]) >>
  `compile_state_ok a /\ cs_extends s a` by fs[peak_target_region_step_def,peak_target_emit_step_def] >>
  drule_all_then strip_assume_tac fresh_label_produces_external >>
  `shape_state b /\ cenv_shape_mode_ok (K T) F b env1 /\
    plain_operand (K T) b imm /\ env1.ce_func_defaults = ce.ce_func_defaults /\
    env1.ce_struct_fields = ce.ce_struct_fields /\ env1.ce_return_pc = NONE /\
    compiler_label lbl /\ s.cs_next_var <= b.cs_next_var` by
    (mp_tac (Q.INST [`vw` |-> `vw`] ctor_scoped_prefix_shape) >>
     simp[shape_mode_step_def] >> strip_tac >>
     first_x_assum (qspecl_then [`s`,`(imm,env1,lbl)`,`b`] mp_tac) >>
     impl_tac >-
       (qpat_x_assum `p s = _` (mp_tac o AP_TERM
          ``\((i:operand,e:compile_env),st:compile_state). (\(l,m). ((i,e with ce_ctor_exit_label := SOME l,l),m))
                          (fresh_label "ctor_exit" st)``) >>
        simp[Abbr `p`,Abbr `env1`,comp_bind_def,comp_return_def,comp_ignore_bind_def,
             pairTheory.ELIM_UNCURRY]) >>
     simp[shape_mode_extends_def]) >>
  `peak_region_with_scoped_extend_runs mods window {lbl} {} b t /\ shape_state t` by
    (qpat_x_assum `!env st. _ ==> _` (qspecl_then [`env1`,`b`] mp_tac) >>
     simp[Abbr `t`,Abbr `env1`,peak_stmt_targets_def,pred_setTheory.EXTENSION]) >>
  `peak_target_region_step window {lbl} {} b t` by fs[] >>
  `compile_state_ok t /\ label_external t lbl` by
    (conj_tac >- fs[peak_target_region_step_def,peak_target_emit_step_def] >>
     qpat_x_assum `peak_target_region_step window {lbl} {} b t` mp_tac >>
     simp_tac bool_ss [peak_target_region_step_def,peak_target_emit_step_def] >> strip_tac >>
     drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (lbl:string)``) >>
     drule emitHelperPropsTheory.compiler_labels_future_antimono >>
     fs[label_external_def,bound_labels_def,all_blocks_def,MAP_APPEND,MAP_REVERSE,EVERY_MEM,SUBSET_DEF] >>
     metis_tac[]) >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM,expr_shape_root_mode_def] >>
  `plain_operand (K T) t imm` by
    (mp_tac (Q.SPECL [`env1`,`NoLoop`,`NoneT`,`fbody`]
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] (cj 2 compile_stmt_shape_mode))) >>
     simp[supported_stmt_exists_false] >> simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspec_then `b` mp_tac) >>
     Cases_on `compile_stmts env1 NoLoop NoneT fbody b` >>
     fs[Abbr `t`,shape_fresh_names_def,loop_ctx_shape_ok_def] >>
     metis_tac[plain_operand_mono_mode]) >>
  `b.cs_next_var <= t.cs_next_var` by
    simp[Abbr `t`,SRULE [abi_decoder_vars_mono_def] compile_stmts_vars_mono] >>
  `peak_target_region_step window {lbl} {lbl} t fin /\
    EVERY (\i. i.inst_opcode <> SETFMP) (added_insts t fin)` by
    (simp_tac bool_ss [Abbr `fin`] >>
     irule (SIMP_RULE bool_ss [] (CONJUNCT2 deploy_constructor_scaffold_cuts)) >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods window {lbl} {lbl} t fin` by
    (mp_tac (Q.INST [`window` |-> `window`,`allowed` |-> `{lbl}`,`binds` |-> `{lbl}`,
       `st` |-> `t`,`st'` |-> `fin`] peak_target_region_step_no_restore_scoped_runs) >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods window {lbl} {lbl} b t` by
    (irule peak_target_region_mono_scoped_runs >> qexistsl_tac [`{lbl}`,`{}`] >> simp[]) >>
  `t.cs_next_var <= fin.cs_next_var` by
    (mp_tac (Q.INST [`a` |-> `b`,`es` |-> `b`,`es'` |-> `t`,`t` |-> `t`,
      `fin` |-> `fin`] ctor_scoped_suffix_gap) >> simp[Abbr `fin`]) >>
  `peak_region_with_scoped_extend_runs mods window {lbl} {lbl} b fin` by
    (irule peak_target_region_step_compose_scoped_extend_runs >> qexists_tac `t` >>
     simp[] >> rpt strip_tac >>
     mp_tac (Q.INST [`a` |-> `b`,`es` |-> `es`,`es'` |-> `es'`,
       `t` |-> `t`,`fin` |-> `fin`] ctor_scoped_suffix_gap) >> simp[Abbr `fin`]) >>
  `!ai ri. peak_scoped_extend_run mods b fin ai ri ==> peak_scoped_extend_run mods a fin ai ri` by
    (simp_tac bool_ss [] >> rpt gen_tac >> disch_tac >>
     irule (SIMP_RULE bool_ss [] peak_scoped_extend_run_weaken_start) >> qexists_tac `b` >>
     imp_res_tac cs_extends_fresh_label >> imp_res_tac fresh_label_next_var >> asm_simp_tac bool_ss [arithmeticTheory.LESS_EQ_REFL]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} a fin` by
    (mp_tac (Q.INST [`witness` |-> `peak_scoped_extend_run mods`,
       `allowed` |-> `{}`,`binds` |-> `{}`,`st` |-> `a`,`mid` |-> `b`,
       `suffix` |-> `"ctor_exit"`,`fin` |-> `fin`,`lbl` |-> `lbl`,
       `window` |-> `window`] peak_target_region_step_fresh_label_scope_with_restore) >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss [] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  `peak_target_region_step window {} {} s fin` by
    (irule peak_target_region_step_compose >> qexists_tac `a` >> simp[]) >>
  `peak_target_emit_step {} s a` by fs[peak_target_region_step_def] >>
  `s.cs_next_var <= a.cs_next_var` by (imp_res_tac fresh_label_next_var >> fs[]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} s fin` by
    (mp_tac (Q.INST [`w` |-> `window`,`t` |-> `{}`,`p` |-> `{}`,`a` |-> `s`,
       `b` |-> `a`,`c` |-> `fin`,`more` |-> `{}`,`binds` |-> `{}`]
      peak_target_scoped_runs_after_plain_prefix) >> simp[]) >>
  `SND (compile_generate_deploy T runtime_size cap args data_size [] ce fbody pay nr key tr s) = fin` suffices_by
    (simp_tac bool_ss [] >> disch_then SUBST1_TAC >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_rewrite_tac[]) >>
  qpat_x_assum `p s = _` (mp_tac o AP_TERM
    ``\((imm:operand,env:compile_env),st:compile_state).
      SND ((do lbl <- fresh_label "ctor_exit";
          compile_stmts (env with ce_ctor_exit_label := SOME lbl) NoLoop NoneT fbody;
          emit_jmp_if_not_terminated lbl; new_block lbl;
          (if nr then compile_nonreentrant_unlock key tr vw else return ());
          compile_constructor_epilogue runtime_size cap imm od) st)``) >>
  simp[Abbr `p`,Abbr `fin`,Abbr `t`,Abbr `env1`,compile_generate_deploy_def,
       compile_entry_checks_def,emit_jmp_if_not_terminated_def,compile_internal_fn_bodies_def,
       comp_bind_def,comp_ignore_bind_def,comp_return_def,comp_get_def,pairTheory.ELIM_UNCURRY]
QED

Theorem run_deploy_lowering_without_constructor_scoped:
  run_deploy_lowering F rpolicy bc ilen args data_size ints ce ss pay nr key tr lbl =
    SOME dunit /\ MEM fn dunit.cu_context.ctx_functions ==>
  function_dalloca_windows window fn /\
  !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
      peak_scoped_extend_run mods start finish (EL i b0.bb_instructions) (EL r bk.bb_instructions) /\
      (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn)
Proof
  cheat
QED

Theorem package_fallback_fn_unit_shape_dynamic:
  fallback_shape_mode_ok F
    (set_fallback_package_target target (package_fallback_fn_unit mods tr keys fallback))
Proof
  cheat
QED

Theorem linked_runtime_ordinary_package_cut_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  check_contract F layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (fs,internal_src,fallback,ctor,imports) /\
  sels = build_selectors (type_env_all_modules mods) (MAP SND fs) /\
  exts = MAP (set_external_package_target target o package_external_fn_unit mods tr keys) fs /\
  fb = set_fallback_package_target target (package_fallback_fn_unit mods tr keys fallback) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  run_lowering sels exts ints fb policy 0 0 [] info "__entry" = SOME unit /\
  compile_generate_runtime sels exts ints fb Linear 0 0 [] info
    (initial_compile_state "__entry") = ((),fin) ==>
  ?mid r.
    peak_region_with_scoped_extend_runs mods window (set (MAP FST exts)) (set (MAP FST exts))
      (initial_compile_state "__entry") mid /\
    shape_state mid /\ compile_internal_fn_bodies ints mid = (r,fin) /\
    (!k. k IN set (MAP FST exts) ==> isPREFIX "fn_" k)
Proof
  cheat
QED

Theorem linked_runtime_grouped_package_cut_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  check_contract F layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (fs,internal_src,fallback,ctor,imports) /\
  groups = MAP (package_external_group_unit mods target tr keys) fs /\
  fb = set_fallback_package_target target (package_fallback_fn_unit mods tr keys fallback) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit /\
  compile_generate_grouped_runtime groups ints fb (initial_compile_state "__entry") = ((),fin) ==>
  ?mid r allowed pending.
    peak_region_with_scoped_extend_runs mods window allowed pending
      (initial_compile_state "__entry") mid /\
    shape_state mid /\ compile_internal_fn_bodies ints mid = (r,fin) /\
    (!k. k IN allowed ==> isPREFIX "fn_" k) /\
    (!k. k IN pending ==> isPREFIX "fn_" k)
Proof
  cheat
QED

Theorem linked_deploy_constructor_package_cut_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (fs,internal_src,fallback,SOME cf,imports) /\
  set_constructor_package_target target (package_constructor_unit mods tr keys cf) =
    (ce,args,pay,nr,key,tr,fbody,ret) /\
  compile_generate_deploy T runtime_size cap args data_size ints ce fbody pay nr key tr
    (initial_compile_state "__deploy") = ((),fin) ==>
  ?mid r.
    peak_region_with_scoped_extend_runs mods window {} {}
      (initial_compile_state "__deploy") mid /\
    mid = SND (compile_generate_deploy T runtime_size cap args data_size [] ce fbody pay nr key tr
      (initial_compile_state "__deploy")) /\
    shape_state mid /\ compile_internal_fn_bodies ints mid = (r,fin)
Proof
  cheat
QED

Theorem peak_compile_stmt_scoped_with_runs:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  ((!env lp rt stmt st.
      env.ce_func_defaults = ce.ce_func_defaults /\
      env.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
      compile_state_ok st /\ shape_state st /\
      cenv_shape_mode_ok (K T) F st env /\ loop_ctx_shape_ok lp ==>
      peak_region_with_scoped_extend_runs mods window (peak_stmt_targets env lp) {} st
        (SND (compile_stmt env lp rt stmt st)) /\
      shape_state (SND (compile_stmt env lp rt stmt st))) /\
   (!env lp rt body st.
      env.ce_func_defaults = ce.ce_func_defaults /\
      env.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
      compile_state_ok st /\ shape_state st /\
      cenv_shape_mode_ok (K T) F st env /\ loop_ctx_shape_ok lp ==>
      peak_region_with_scoped_extend_runs mods window (peak_stmt_targets env lp) {} st
        (SND (compile_stmts env lp rt body st)) /\
      shape_state (SND (compile_stmts env lp rt body st))))
Proof
  strip_tac >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  `!ce ty e. preserves_dalloca_windows window (compile_expr ce ty e)` by
    (simp[dalloca_windows_result_state] >>
     mp_tac dalloca_windows_compile_expr_all_mutual >> simp[]) >>
  `!ce ty e a. compile_state_ok a ==>
     peak_target_region_step window {} {} a (SND (compile_expr ce ty e a))` by
    (rpt strip_tac >> Cases_on `compile_expr ce ty e a` >> simp[] >>
     metis_tac[peak_compile_expr_from_windows]) >>
  drule_all dalloca_windows_compile_stmt_targets_all >> strip_tac >>
  mp_tac (Q.INST [`w` |-> `window`] peak_compile_stmt_scoped_from_regions) >>
  impl_tac >-
    (asm_simp_tac bool_ss [supported_stmt_exists_false, supported_exists_false] >>
     rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`w` |-> `window`, `ce` |-> `ce`, `lc` |-> `lc`,
       `ty` |-> `ty`, `bt` |-> `bt`, `e` |-> `e`, `a` |-> `a`, `mods` |-> `mods`]
        peak_stmt_extend_scoped_from_regions) >> asm_simp_tac bool_ss []) >>
  strip_tac >> conj_tac >> rpt gen_tac >> strip_tac
  >- (conj_tac >- (first_x_assum irule >> simp[]) >>
      mp_tac (Q.SPECL [`env`,`lp`,`rt`,`stmt`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 1 compile_stmt_shape_mode))) >>
      simp[supported_stmt_exists_false] >> simp_tac bool_ss [shape_mode_step_def] >>
      disch_then (qspec_then `st` mp_tac) >>
      Cases_on `compile_stmt env lp rt stmt st` >> simp[]) >>
  conj_tac >- (first_x_assum irule >> simp[]) >>
  rename1 `shape_state (SND (compile_stmts env lp rt ss st))` >>
  mp_tac (Q.SPECL [`env`,`lp`,`rt`,`ss`]
    (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 2 compile_stmt_shape_mode))) >>
  simp[supported_stmt_exists_false] >> simp_tac bool_ss [shape_mode_step_def] >>
  disch_then (qspec_then `st` mp_tac) >>
  Cases_on `compile_stmts env lp rt ss st` >> simp[]
QED

Resume linked_internal_package_regions_scoped[assembly]:
  strip_tac >> gvs[] >> fs[EVERY_MAP,EVERY_MEM] >>
  qx_gen_tac `f` >> PairCases_on `f` >> strip_tac >>
  first_x_assum drule >> simp[combinTheory.o_DEF,package_internal_fn_unit_def,
    set_internal_package_target_def,internal_fn_shape_mode_ok_def] >> strip_tac >>
  simp[combinTheory.o_DEF,package_internal_fn_unit_def,set_internal_package_target_def] >>
  gen_tac >> strip_tac >>
  irule (SIMP_RULE (srw_ss()) [EVERY_MEM] internal_scoped_region) >> asm_simp_tac bool_ss [] >>
  simp[update_cenv_nonreentrant_def,build_compile_env_unit_def] >>
  rpt (pairarg_tac >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`ce` |-> `env`, `window` |-> `window`, `mods` |-> `mods`]
    (cj 2 peak_compile_stmt_scoped_with_runs)) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspecl_then [`env`,`NoLoop`,`ty`,`f8`,`st'`] mp_tac) >>
  simp[peak_stmt_targets_def,loop_ctx_shape_ok_def,EVERY_MEM] >>
  strip_tac >> first_assum ACCEPT_TAC
QED
Finalise linked_internal_package_regions_scoped

fun print_statement_inventory (name, tm) =
  let
    fun print_free v = print ("  " ^ term_to_string v ^ " : " ^
      type_to_string (type_of v) ^ "\n")
    fun print_const c =
      let val {Thy, Name, Ty} = dest_thy_const c
      in print ("  " ^ Thy ^ "$" ^ Name ^ " : " ^ type_to_string Ty ^ "\n") end
  in
    print ("RESTORE TEXT " ^ name ^ "\nFree variables\n");
    List.app print_free (free_vars tm);
    print "Resolved constants\n";
    List.app print_const (Lib.op_mk_set aconv (find_terms is_const tm));
    print ("END RESTORE TEXT " ^ name ^ "\n")
  end;

val _ = List.app print_statement_inventory [
  ("peak_compile_stmt_scoped_with_runs", concl peak_compile_stmt_scoped_with_runs),
  ("runtime_common_body_region_scoped", concl runtime_common_body_region_scoped),
  ("linked_runtime_group_regions_scoped", concl linked_runtime_group_regions_scoped),
  ("linked_internal_package_regions_scoped", concl linked_internal_package_regions_scoped),
  ("deploy_constructor_entry_region_scoped", concl deploy_constructor_entry_region_scoped),
  ("linked_runtime_ordinary_package_cut_scoped", concl linked_runtime_ordinary_package_cut_scoped),
  ("linked_runtime_grouped_package_cut_scoped", concl linked_runtime_grouped_package_cut_scoped),
  ("linked_deploy_constructor_package_cut_scoped", concl linked_deploy_constructor_package_cut_scoped),
  ("package_fallback_fn_unit_shape_dynamic", concl package_fallback_fn_unit_shape_dynamic),
  ("run_deploy_lowering_without_constructor_scoped", concl run_deploy_lowering_without_constructor_scoped)];
