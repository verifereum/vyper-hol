(* Locate the installed nonpayable check in a default-free linked runtime. *)
Theory dispatchedRejectCodeMods
Ancestors
  defaultDispatchModsRun entryDispatchProps entryRejectCode e2eModsDefs
  linkedLinearSelectedCode runtimeBodyStartDefs acceptedContextPhi venomExecProofs
  compileUnit compileVyper compileEnv vyperCompiler venomInst fragExec list pair

Theorem linked_routed_reject_code:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  source_typing_ok_mods mods exps am tx /\
  ~EXISTS (external_has_defaults o SND) exts /\
  mut <> Payable /\
  ((?rr body. MEM (src,(mut,nr,rr,name,args,[],ret,body)) exts /\
              !fl. (linear_dispatch_target cd (MAP (\(sel,lbl,z). (sel,lbl)) (build_selectors
                (type_env_all_modules mods) (MAP SND exts)))) fl = "fn_" ++ name) \/
   (?rr body. fb = SOME (src,(mut,nr,rr,"__default__",[],[],ret,body)) /\
              !fl. (linear_dispatch_target cd (MAP (\(sel,lbl,z). (sel,lbl)) (build_selectors
                (type_env_all_modules mods) (MAP SND exts)))) fl = fl)) ==>
  ?fn selectors fl ds mid de fallback_open opened checked mc.
    unit.cu_context.ctx_entry = SOME "__entry" /\
    venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME "__entry" /\
    selectors = MAP (\(sel,l,z). (sel,l))
      (build_selectors (type_env_all_modules mods) (MAP SND exts)) /\
    EVERY (\(sel,lbl). sel < 2 ** 32) selectors /\
    linear_runtime_dispatch_prefix fl ds mid de /\
    linear_runtime_fallback_open selectors
      (MAP (set_external_package_target rp.rpol_target o
        package_external_fn_unit mods T (K global_nonreentrant_slot)) exts)
      fl mid de fallback_open /\
    fn_has_code ds de fn /\ fn_has_code ds fallback_open fn /\
    ds.cs_current_bb = "__entry" /\ ds.cs_current_insts = [] /\
    compile_entry_checks mc F opened = ((),checked) /\
    fn_has_code opened checked fn /\ opened.cs_current_insts = [] /\
    ~block_is_terminated opened /\
    opened.cs_current_bb = linear_dispatch_target cd selectors fl /\
    (!lbl bb. lookup_block lbl fn.fn_blocks = SOME bb ==>
      phi_prefix_length bb.bb_instructions = 0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `sels = MAP (\(sel,lbl,z). (sel,lbl))
    (build_selectors (type_env_all_modules mods) (MAP SND exts))` >>
  `EVERY (\(sel,lbl). sel < 2 ** 32) sels` by simp[Abbr `sels`, linear_selectors_lt] >>
  drule_all (SIMP_RULE pure_ss [LET_THM] default_unit_linear_run) >>
  disch_then (qx_choose_then `ips` strip_assume_tac) >>
  drule run_lowering_entry >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `fn` assume_tac)) >>
  `fn_entry_label fn = SOME "__entry"` by
    (drule_all_then ACCEPT_TAC run_lowering_entry_label) >>
  `!lbl bb. lookup_block lbl fn.fn_blocks = SOME bb ==>
     phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> irule lowering_context_ok_block_phi >>
     metis_tac[run_lowering_context_ok]) >>
  qpat_x_assum `(?rr body. MEM _ _ /\ _) \/ _` strip_assume_tac
  >- (rename1 `MEM (src,(mut,nr,rr,name,args,[],ret,body_code)) exts` >>
      qabbrev_tac `pack = set_external_package_target rp.rpol_target
        (package_external_fn_unit mods T (K global_nonreentrant_slot)
          (src,(mut,nr,rr,name,args,([]:expr list),ret,body_code)))` >>
      PairCases_on `pack` >>
      qpat_assum `Abbrev ((pack0,_) = _)`
        (strip_assume_tac o SIMP_RULE (srw_ss())
          [markerTheory.Abbrev_def, package_external_fn_unit_def, LET_THM,
           set_external_package_target_def]) >>
      `set_external_package_target rp.rpol_target
        (package_external_fn_unit mods T (K global_nonreentrant_slot)
          (src,(mut,nr,rr,name,args,[],ret,body_code))) =
        (pack0,pack1,pack2,pack3,F,nr,pack6,pack7,pack8,body_code,pack10)` by
        simp[package_external_fn_unit_def, LET_THM, set_external_package_target_def] >>
      drule_all linked_linear_selected_registration_code >> strip_tac >>
      `fn' = fn` by metis_tac[optionTheory.SOME_11] >>
      qexistsl_tac [`fn`, `sels`, `fl`, `ds`, `mid`, `de`, `fallback_open`,
        `opened`, `checked`, `pack3`] >>
      fs[Abbr `sels`] >> first_assum ACCEPT_TAC) >>
  drule_all run_lowering_linear_dispatch_code >>
  disch_then (qx_choosel_then [`fl'`,`sf'`,`mid'`,`sd'`,`sc'`] strip_assume_tac) >>
  qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >> strip_tac >>
  drule_all run_lowering_fallback_check_code >> strip_tac >>
  `fl = fl' /\ sf = sf' /\ mid = mid' /\ sd = sd'` by
    (fs[linear_runtime_dispatch_prefix_def] >>
     qpat_x_assum `(_,_) = fresh_label _ _` (assume_tac o SYM) >> gvs[]) >>
  qexistsl_tac [`sf`, `mid`, `sd`, `sc'`, `sc`, `sk`, `0`] >>
  fs[Abbr `sels`, block_is_terminated_def] >> first_assum ACCEPT_TAC
QED
