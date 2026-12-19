Theory intCallLinkedPrologueLayout
Ancestors
  bodyFullIntCallDefs bodyFullShadowBodyInv fragGasFocus compileUnit compileVyper
  ptrDiscipline transientLockPtr contextCodegenRel
  bodyPtrDefs constSubstMods fragFuelUnit[qualified] intCallCallee

Theorem intcall_linked_env_layout[local]:
  (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_modules = mods /\
  (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_module_vars =
    add_immutable_locations_unit (get_struct_fields (make_struct_fields_map_mods mods))
      mods (add_module_var_locations_mods mods FEMPTY) /\
  (!nm p sz. FLOOKUP (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_vars nm <>
             SOME (PtrVar p sz)) /\
  (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_imm_alloca = NONE /\
  (!rb. (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_return_buf = SOME rb ==>
        ?off. rb = MemLoc off 32) /\
  (!pc. (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_return_pc = SOME pc ==>
        ?off. pc = MemLoc off 32)
Proof
  Cases_on `build_flag_info_mods mods (K (K 0)) (K 0)` >>
  Cases_on `allocate_args (get_struct_fields (make_struct_fields_map_mods mods)) args 0 FEMPTY` >>
  simp[NoAsms, build_compile_env_unit_def] >>
  qpat_assum `build_flag_info_mods _ _ _ = _` (rewrite_tac o single) >>
  qpat_assum `allocate_args _ _ _ _ = _` (rewrite_tac o single) >>
  simp[allocate_internal_special_vars_def] >> IF_CASES_TAC >> simp[] >>
  rpt strip_tac >> drule_all fragFuelUnitTheory.allocate_args_vars >> simp[]
QED

Theorem intcall_linked_initial_layout:
  set_internal_package_target target
    (package_internal_fn_unit mods use_trans keys deploy len
       (src,(mut,nr,rr,name,args,dflts,ret,ss))) =
    (label,ce,params,has_rb,nr',key,trans,view,ctor,ilen,ss',rt) ==>
  ce.ce_modules = mods /\
  ce.ce_module_vars = add_immutable_locations_unit
    (get_struct_fields (make_struct_fields_map_mods mods)) mods
    (add_module_var_locations_mods mods FEMPTY) /\
  (!nm p sz. FLOOKUP ce.ce_vars nm <> SOME (PtrVar p sz)) /\
  ce.ce_imm_alloca = NONE /\
  (!rb. ce.ce_return_buf = SOME rb ==> ?off. rb = MemLoc off 32) /\
  (!pc. ce.ce_return_pc = SOME pc ==> ?off. pc = MemLoc off 32)
Proof
  strip_tac >> qpat_assum `set_internal_package_target _ _ = _` mp_tac >>
  simp[NoAsms, package_internal_fn_unit_def, set_internal_package_target_def,
          update_cenv_nonreentrant_def] >>
  strip_tac >>
  qpat_x_assum `_ with <|ce_target := _; ce_is_ctor := _; ce_nonreentrant := _;
                       ce_raw_return := _|> = ce` (SUBST1_TAC o SYM) >>
  simp[NoAsms, intcall_linked_env_layout] >>
  rpt strip_tac >>
  FIRST [drule_then ACCEPT_TAC (cj 5 intcall_linked_env_layout),
         drule_then ACCEPT_TAC (cj 6 intcall_linked_env_layout)]
QED

Theorem intcall_linked_ghost_frame:
  ghost_inv_at D lo d ce0 cx es0 G tn u /\
  ce.ce_modules = ce0.ce_modules /\ ce.ce_module_vars = ce0.ce_module_vars /\
  (!nm p sz. FLOOKUP ce.ce_vars nm <> SOME (PtrVar p sz)) /\
  ce.ce_imm_alloca = NONE /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
       op_taint tn' (Var x) = {}) /\
  tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
  tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
  s.vs_memory = u.vs_memory /\ s.vs_accounts = u.vs_accounts /\
  s.vs_call_ctx = u.vs_call_ctx /\ s.vs_transient = u.vs_transient /\
  s.vs_immutables = u.vs_immutables /\ s.vs_allocas = FEMPTY /\
  s.vs_alloca_next = u.vs_alloca_next ==>
  ghost_inv_at D lo NONE ce cx es J tn' s
Proof
  simp[ghost_inv_at_def, return_buf_ptr_def, stor_taint_ok_at_def,
       ptrDisciplineTheory.allocas_from_def, immSectionDeadTheory.imm_section_dead_mods_def] >>
  rpt strip_tac >> fs[]
QED
