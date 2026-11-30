(* Machine-side evidence for entering a linked internal call's lock prologue. *)
Theory bodyIntCallFailedLockEntry
Ancestors
  bodyFullIntCallDefs bodyFullShadowBodyInv fragGasFocus compileUnit compileVyper
  ptrDiscipline transientLockPtr contextCodegenRel
  bodyPtrDefs constSubstMods fragFuelUnit[qualified] intCallCallee

Theorem intcall_linked_entry_cursor:
  intcall_entry_full_mods (DF,lo,d) H mods src tops ctx func cenv cx tenv name es sa sm
    vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 u G tn ==>
  ?bb inst label ops argv callee setup entered.
    lookup_block u.vs_current_bb func.fn_blocks = SOME bb /\
    get_instruction bb u.vs_inst_idx = SOME inst /\
    inst.inst_opcode = INVOKE /\
    decode_invoke inst = SOME (label,ops) /\
    eval_operands ops u = SOME argv /\
    lookup_function label ctx.ctx_functions = SOME callee /\
    setup_callee callee argv u = SOME setup /\
    gas_invoke_entry (ctx,func) u callee entered /\
    enters_block callee setup entered /\ ~u.vs_halted /\
    label = internal_fn_label
      (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
      (nsid_to_string (src,name)) (MAP SND args) cenv.ce_is_ctor
Proof
  disch_then (strip_assume_tac o REWRITE_RULE [intcall_entry_full_mods_def]) >>
  qpat_assum `gas_invoke_entry _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [gas_invoke_entry_def]) >>
  `bb' = bb` by
    (ntac 2 (qpat_x_assum `lookup_block u.vs_current_bb func.fn_blocks = SOME _` mp_tac) >>
     simp[NoAsms]) >> pop_assum SUBST_ALL_TAC >>
  `inst' = inst` by
    (ntac 2 (qpat_x_assum `get_instruction _ u.vs_inst_idx = SOME _` mp_tac) >>
     simp[NoAsms]) >> pop_assum SUBST_ALL_TAC >>
  `name' = lbl /\ arg_ops' = arg_ops` by
    (ntac 2 (qpat_x_assum `decode_invoke _ = SOME _` mp_tac) >> simp[NoAsms]) >>
  qpat_x_assum `name' = lbl` SUBST_ALL_TAC >>
  qpat_x_assum `arg_ops' = arg_ops` SUBST_ALL_TAC >>
  `args' = argv` by
    (ntac 2 (qpat_x_assum `eval_operands _ u = SOME _` mp_tac) >> simp[NoAsms]) >>
  pop_assum SUBST_ALL_TAC >>
  qexistsl [`bb`, `inst`, `lbl`, `arg_ops`, `argv`, `callee`, `setup`, `entered`] >>
  `enters_block callee setup entered` by
    (pure_rewrite_tac[contextCodegenRelTheory.enters_block_def] >>
     qexistsl [`first`,`phi_state`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `!callee setup use_trans nkeys ilen dflts lbl' ce params has_rb
      is_nr key trans view ctor ilen' ss' rt. _ ==> (lbl' = lbl /\ _)`
    (qspecl_then [`callee`,`setup`,`F`,`K 0`,`0`,`[]`] mp_tac) >>
  qpat_assum `lookup_function lbl _ = SOME callee` (rewrite_tac o single) >>
  qpat_assum `setup_callee callee argv u = SOME setup` (rewrite_tac o single) >>
  simp[NoAsms, compileUnitTheory.package_internal_fn_unit_def,
       compileVyperTheory.set_internal_package_target_def]
QED

Theorem intcall_linked_package_entry:
  intcall_entry_full_mods (DF,lo,d) H mods src tops ctx func cenv cx tenv name es sa sm
    vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 u G tn /\
  lookup_block u.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb u.vs_inst_idx = SOME inst /\
  decode_invoke inst = SOME (label,ops) /\ eval_operands ops u = SOME argv /\
  lookup_function label ctx.ctx_functions = SOME callee /\
  setup_callee callee argv u = SOME setup /\
  set_internal_package_target cenv.ce_target
    (package_internal_fn_unit mods T (K global_nonreentrant_slot) cenv.ce_is_ctor
      package_imm_len (src,(mut,nr,rr,name,args,(dflts : expr list),ret,ss))) =
    (label,ce,params,has_rb,nr',key,trans,view,ctor,ilen,ss,rt) ==>
  (!mem. mem_agree_outside tn.t_mem u.vs_memory mem ==>
    internal_args_rel ce params penv (if has_rb then 1 else 0) argv
      u.vs_alloca_next mem) /\
  (!i off sz.
    i < LENGTH params /\ ~SND (EL i params) /\
    FLOOKUP ce.ce_vars (FST (EL i params)) = SOME (MemLoc off sz) ==>
    ?b bsz.
      op_prov G (EL ((if has_rb then 1 else 0) + i) ops) = SOME (b,bsz) /\
      b <= w2n (EL ((if has_rb then 1 else 0) + i) argv) /\
      w2n (EL ((if has_rb then 1 else 0) + i) argv) + sz <= b + bsz) /\
  u.vs_alloca_next + internal_stack_size ce params < dimword (:256) /\
  alloca_room ctx callee setup /\ EVERY (\op. op_taint tn op = {}) ops /\
  ghost_inv_at (DF H) lo d cenv cx (es1 with scopes := prev) G tn u
Proof
  strip_tac >>
  qhdtm_x_assum `intcall_entry_full_mods`
    (strip_assume_tac o REWRITE_RULE [intcall_entry_full_mods_def]) >>
  `bb' = bb` by
    (ntac 2 (qpat_x_assum `lookup_block u.vs_current_bb func.fn_blocks = SOME _` mp_tac) >>
     simp[NoAsms]) >>
  pop_assum SUBST_ALL_TAC >>
  `inst' = inst` by
    (ntac 2 (qpat_x_assum `get_instruction _ u.vs_inst_idx = SOME _` mp_tac) >>
     simp[NoAsms]) >>
  pop_assum SUBST_ALL_TAC >>
  `lbl = label /\ arg_ops = ops` by
    (ntac 2 (qpat_x_assum `decode_invoke _ = SOME _` mp_tac) >> simp[NoAsms]) >>
  qpat_x_assum `arg_ops = ops` SUBST_ALL_TAC >>
  qpat_x_assum `lbl = label` SUBST_ALL_TAC >>
  `argv' = argv` by
    (ntac 2 (qpat_x_assum `eval_operands _ u = SOME _` mp_tac) >> simp[NoAsms]) >>
  pop_assum SUBST_ALL_TAC >>
  qpat_x_assum `!bb inst lbl ops argv. lookup_block _ _ = SOME bb /\ _ ==> _`
    drule_all >> strip_tac >>
  qpat_x_assum `!callee setup use_trans nkeys ilen dflts lbl' ce params has_rb
      is_nr key trans view ctor ilen' ss' rt. _ ==> (lbl' = label /\ _)`
    (drule_at_then (Pat `set_internal_package_target _ _ = _`)
       (drule_all_then strip_assume_tac)) >>
  qpat_x_assum `!callee setup use_trans nkeys ilen dflts lbl' ce params has_rb
      is_nr key trans view ctor ilen' ss' rt.
       _ ==> ((!mem. mem_agree_outside _ _ mem ==> _) /\ _)`
    drule_all >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >>
      qpat_x_assum `!i off sz. _ ==> ?b bsz aid. _`
        (qspecl_then [`i`, `off`, `sz`] mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (qx_choose_then `b` (qx_choose_then `bsz` strip_assume_tac)) >>
      qexistsl [`b`, `bsz`] >> simp[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem intcall_dead_lo_mods_lock_clean:
  dead_lo_ok_mods (H : (bool # 256 word # type_value) list # num list) D lo ce cx /\
  stor_taint_ok_at D tn s /\ MEM key (SND H) /\ key < dimword (:256) ==>
  key_taint tn.t_trans (n2w key) = {}
Proof
  simp[dead_lo_ok_mods_def, stor_taint_ok_at_def] >> strip_tac >>
  `stor_taint_ok H cx (tn with t_imm := {}) s` by
    (simp[NoAsms, stor_taint_ok_def] >>
     qpat_assum `D.d_stor = _` (rewrite_tac o single o SYM) >>
     qpat_assum `D.d_trans = _` (rewrite_tac o single o SYM) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all transientLockPtrTheory.nonreentrant_slot_untainted >>
  simp[key_taint_def, pred_setTheory.EXTENSION]
QED

Theorem intcall_linked_env_layout[local]:
  (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_modules = mods /\
  (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_module_vars =
    add_immutable_locations_unit (get_struct_fields (make_struct_fields_map_mods mods))
      mods (add_module_var_locations_mods mods FEMPTY) /\
  (!nm p sz. FLOOKUP (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_vars nm <>
             SOME (PtrVar p sz)) /\
  (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_imm_alloca = NONE /\
  (!rb. (build_compile_env_unit mods src Internal mut fname args ret ss use_trans).ce_return_buf = SOME rb ==>
        ?off. rb = MemLoc off 32)
Proof
  Cases_on `build_flag_info_mods mods (K (K 0)) (K 0)` >>
  Cases_on `allocate_args (get_struct_fields (make_struct_fields_map_mods mods)) args 0 FEMPTY` >>
  simp[NoAsms, build_compile_env_unit_def] >>
  qpat_assum `build_flag_info_mods _ _ _ = _` (rewrite_tac o single) >>
  qpat_assum `allocate_args _ _ _ _ = _` (rewrite_tac o single) >>
  simp[allocate_internal_special_vars_def] >> IF_CASES_TAC >> simp[] >>
  rpt strip_tac >> drule_all fragFuelUnitTheory.allocate_args_vars >> simp[]
QED

(* Both the callee package and the caller's invariant use the same linked
   layout. The capture prefix changes only the two return fields. *)
Theorem intcall_linked_capture_layout:
  set_internal_package_target target
    (package_internal_fn_unit mods use_trans keys deploy len
       (src,(mut,nr,rr,name,args,dflts,ret,ss))) =
    (label,ce,params,has_rb,nr',key,trans,view,ctor,ilen,ss',rt) /\
  compile_internal_entry_prefix ce params has_rb entry = ((ce1,caps,rpc),cap_end) ==>
  ce1.ce_modules = mods /\
  ce1.ce_module_vars = add_immutable_locations_unit
    (get_struct_fields (make_struct_fields_map_mods mods)) mods
    (add_module_var_locations_mods mods FEMPTY) /\
  (!nm p sz. FLOOKUP ce1.ce_vars nm <> SOME (PtrVar p sz)) /\
  ce.ce_imm_alloca = NONE /\
  (!rb. ce.ce_return_buf = SOME rb ==> ?off. rb = MemLoc off 32) /\
  ce1.ce_imm_alloca = NONE /\
  ((~has_rb \/ ce.ce_return_buf = NONE) ==> ce1.ce_return_buf = ce.ce_return_buf)
Proof
  strip_tac >>
  `ce.ce_modules = mods /\
   ce.ce_module_vars = add_immutable_locations_unit
     (get_struct_fields (make_struct_fields_map_mods mods)) mods
     (add_module_var_locations_mods mods FEMPTY) /\
   (!nm p sz. FLOOKUP ce.ce_vars nm <> SOME (PtrVar p sz)) /\
   ce.ce_imm_alloca = NONE /\
   (!rb. ce.ce_return_buf = SOME rb ==> ?off. rb = MemLoc off 32)` by
    (qpat_assum `set_internal_package_target _ _ = _` mp_tac >>
     simp[NoAsms, package_internal_fn_unit_def, set_internal_package_target_def,
          update_cenv_nonreentrant_def] >>
     strip_tac >>
     qpat_x_assum `_ with <|ce_target := _; ce_is_ctor := _; ce_nonreentrant := _;
                          ce_raw_return := _|> = ce` (SUBST1_TAC o SYM) >>
     simp[NoAsms, intcall_linked_env_layout] >>
     rpt strip_tac >> drule_then ACCEPT_TAC (cj 5 intcall_linked_env_layout)) >>
  qpat_assum `compile_internal_entry_prefix _ _ _ _ = _` mp_tac >>
  Cases_on `has_rb` >>
  simp[NoAsms, compile_internal_entry_prefix_def, compileEnvTheory.comp_bind_def,
       compileEnvTheory.comp_return_def,
       emitHelperTheory.emit_op_def, compileEnvTheory.comp_ignore_bind_def,
       compileEnvTheory.fresh_id_def, compileEnvTheory.fresh_var_def, compileEnvTheory.emit_def] >>
  pairarg_tac >> simp[] >>
  disch_then (strip_assume_tac o GSYM) >> simp[]
QED

Theorem intcall_linked_entry_resources:
  intcall_entry_full_mods (DF,lo,d) H mods src tops ctx func cenv cx tenv name es sa sm
    vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 u G tn ==>
  stmt_state_rel H ctx func cenv cx (es1 with scopes := prev) u /\
  ghost_inv_at (DF H) lo d cenv cx (es1 with scopes := prev) G tn u /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  scope_well_typed penv
Proof
  disch_then (strip_assume_tac o REWRITE_RULE [intcall_entry_full_mods_def]) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  drule_then ACCEPT_TAC
    vyperTypeBindArgumentsTheory.bind_arguments_scope_well_typed_from_success
QED

Theorem intcall_linked_capture_ghost:
  ghost_inv_at D lo d ce cx es G tn u /\
  ce1.ce_modules = ce.ce_modules /\ ce1.ce_module_vars = ce.ce_module_vars /\
  (!nm p sz. FLOOKUP ce1.ce_vars nm <> SOME (PtrVar p sz)) /\
  ce1.ce_imm_alloca = NONE /\ ce1.ce_return_pc = SOME (PtrVar rpc 0) /\
  op_taint tnf rpc = {} /\
  tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
  tnf.t_trans = tn.t_trans /\ tnf.t_imm = tn.t_imm /\
  fixed.vs_memory = u.vs_memory /\ fixed.vs_accounts = u.vs_accounts /\
  fixed.vs_call_ctx = u.vs_call_ctx /\ fixed.vs_transient = u.vs_transient /\
  fixed.vs_immutables = u.vs_immutables /\ fixed.vs_allocas = FEMPTY /\
  fixed.vs_alloca_next = u.vs_alloca_next ==>
  ghost_inv_at D lo NONE ce1 cx es' Gf tnf fixed
Proof
  simp[ghost_inv_at_def, return_buf_ptr_def, stor_taint_ok_at_def,
       ptrDisciplineTheory.allocas_from_def, immSectionDeadTheory.imm_section_dead_mods_def] >>
  rpt strip_tac >> fs[]
QED
