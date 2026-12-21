(* The selector prefix of a linked entry ends before its argument checks. *)
Theory linkedLinearDispatchPath
Ancestors
  entryPrefixPtr entryDispatchPtr entryDispatchProps acceptedContextPhi
  moduleLoweringProps fragGasOriginPtr
  fragExec actualEntryAllocationFrame vyperCompiler
  ptrDiscipline venomState venomInst venomWf venomInstIdsProps
  compileEnv loweringStateRelDefs emitHelperProps runtimeBodyStartDefs finite_map list words
Theorem linked_linear_dispatch_entry_path:
  lowering_context_ok ctx /\
  ctx.ctx_entry = SOME "__entry" /\
  venomInst$lookup_function "__entry" ctx.ctx_functions = SOME fn /\
  LENGTH vs.vs_call_ctx.cc_calldata < dimword (:256) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ vs.vs_allocas = FEMPTY /\
  vs.vs_fmp = vs.vs_initial_fmp /\
  linear_runtime_dispatch_prefix fl ds mid de /\
  linear_runtime_fallback_open sels packs fl mid de fb_st /\
  fn_has_code ds de fn /\ fn_has_code ds fb_st fn /\
  EVERY (\(sel,lbl). sel < 2 ** 32) sels /\
  EVERY (\p. IS_SOME (ALOOKUP packs (SND p))) sels /\
  ds.cs_current_bb = "__entry" /\ ds.cs_current_insts = [] /\ ds.cs_next_var = 0 ==>
  ?s G tn.
    entry_prov fn
      (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry";
                 vs_inst_idx := 0|>) FEMPTY = FEMPTY /\
    entry_taint_vars fn
      (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry";
                 vs_inst_idx := 0|>) entry_taint = entry_taint /\
    (!D explicit. gas_origin_ptr_path F (D,0,explicit,ctx,fn,[])
      (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry";
                 vs_inst_idx := 0|>,FEMPTY,entry_taint) [] (OK s,G,tn)) /\
    vars_pc_only vs s /\ fresh_vars_wrt fb_st s /\ ~s.vs_halted /\
    (!pkg opened. 4 <= LENGTH vs.vs_call_ctx.cc_calldata /\
      ALL_DISTINCT (MAP SND sels) /\
      (!fallback. linear_dispatch_target vs.vs_call_ctx.cc_calldata sels fallback =
        FST pkg) /\
      linear_runtime_selected_open sels packs mid de pkg opened ==>
      fresh_vars_wrt opened s) /\
    s.vs_current_bb = linear_dispatch_target vs.vs_call_ctx.cc_calldata sels fl /\
    s.vs_inst_idx = 0 /\ s.vs_call_ctx = vs.vs_call_ctx /\
    LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\ allocas_from 0 s /\
    allocas_below_fmp s /\
    tn.t_mem = {} /\ tn.t_stor = {} /\ tn.t_trans = {} /\ tn.t_imm = {}
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `ss =
    vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>` >>
  `LENGTH ss.vs_call_ctx.cc_calldata < dimword (:256) /\
   fresh_vars_wrt ds ss /\ ~ss.vs_halted /\ allocas_from 0 ss /\
   allocas_below_fmp ss` by
    simp[Abbr `ss`, fresh_vars_wrt_def, allocas_from_def, allocas_below_fmp_def] >>
  `!l bb. lookup_block l fn.fn_blocks = SOME bb ==>
    phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >>
     `MEM fn ctx.ctx_functions` by (drule_then ACCEPT_TAC lookup_function_MEM) >>
     drule_all_then ACCEPT_TAC lowering_context_ok_block_phi) >>
  qpat_assum `linear_runtime_dispatch_prefix _ _ _ _ `
    (strip_assume_tac o REWRITE_RULE [linear_runtime_dispatch_prefix_def]) >>
  mp_tac (Q.INST [`selectors` |-> `sels`, `packages` |-> `packs`, `fallback` |-> `fl`,
     `st` |-> `ds`, `ds` |-> `de`, `ss` |-> `ss`,
     `ctx` |-> `ctx`, `fn` |-> `fn`, `lo` |-> `0`,
     `PG` |-> `[]`, `G` |-> `FEMPTY`, `tn` |-> `entry_taint`]
     linear_runtime_dispatch_ptr_endpoint) >>
  (impl_tac >- (simp[Abbr `ss`] >> metis_tac[])) >>
  disch_then (qx_choosel_then [`s`,`G`,`tn`,`fin`] strip_assume_tac) >>
  `fb_st.cs_next_var = fin.cs_next_var` by
    (fs[linear_runtime_fallback_open_def, emitHelperTheory.emit_inst_def,
        comp_bind_def, emit_def, fresh_id_def, new_block_def, LET_THM] >> gvs[]) >>
  `fresh_vars_wrt fb_st s` by
    (irule fresh_vars_wrt_mono >> qexists_tac `fin` >> simp[]) >>
  `?b0. lookup_block ds.cs_current_bb fn.fn_blocks = SOME b0 /\
    get_instruction b0 (LENGTH ds.cs_current_insts) =
      SOME (mk_inst ds.cs_next_id CALLDATASIZE []
        [STRING #"%" (toString ds.cs_next_var)])` by
    (drule_all_then (qx_choosel_then [`d`,`b0`,`bd`] strip_assume_tac)
       compile_linear_dispatch_prefix_layout >>
     qexists_tac `b0` >> simp[]) >>
  `entry_prov fn ss FEMPTY = FEMPTY /\
   entry_taint_vars fn ss entry_taint = entry_taint` by
    (Cases_on `b0.bb_instructions` >>
     gvs[get_instruction_def, mk_inst_def, entry_prov_def, entry_taint_vars_def,
         phis_prov_def, phis_taint_def, Abbr `ss`]) >>
  `vars_pc_only vs s` by
    (irule vars_pc_only_trans >> qexists_tac `ss` >>
     simp[Abbr `ss`, vars_pc_only_def, venom_state_component_equality]) >>
  `s.vs_call_ctx = ss.vs_call_ctx` by
    (qpat_assum `vars_pc_only ss s` (ACCEPT_TAC o cj 1 o
      MATCH_MP vars_pc_only_fields)) >>
  `s.vs_allocas = FEMPTY` by
    (drule vars_pc_only_allocas >> simp[Abbr `ss`]) >>
  qexistsl_tac [`s`,`G`,`tn`] >>
  fs[Abbr `ss`, allocas_from_def, allocas_below_fmp_def, entry_taint_def] >>
  qpat_assum `vars_pc_only vs s`
    (mp_tac o Q.AP_TERM `\st. (st.vs_initial_fmp,st.vs_fmp)` o
     REWRITE_RULE [vars_pc_only_def]) >> simp[] >> rpt strip_tac >>
  qpat_assum `!pkg opened. _ ==> fresh_vars_wrt opened s`
    (qspecl_then [`pkg`,`opened`] irule) >>
  simp[] >>
  `!fallback.
    (case selector_hit (calldata_method_id vs.vs_call_ctx.cc_calldata) sels of
       SOME lbl => lbl | NONE => fallback) = FST pkg` by
    (gen_tac >>
     qspecl_then [`sels`,`vs.vs_call_ctx.cc_calldata`,`fallback`] mp_tac
       linear_dispatch_target_selector_hit >> simp[]) >>
  qpat_x_assum `!fallback. (case selector_hit _ _ of SOME lbl => lbl | NONE => fallback) = _ `
    (fn eq => mp_tac (Q.SPEC `""` eq) >> mp_tac (Q.SPEC `"x"` eq)) >>
  Cases_on `selector_hit (calldata_method_id vs.vs_call_ctx.cc_calldata) sels` >>
  simp[] >> strip_tac >> qexists_tac `pkg` >> simp[]
QED
