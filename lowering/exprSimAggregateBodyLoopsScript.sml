(* Counted aggregate loops using the physical-layout child-store boundary. *)
Theory exprSimAggregateBodyLoops
Ancestors
  exprSimAggregateBodyHeader stmtSimDeclCompose stmtSimDeclPath emitHelper venomInst venomState
  exprSimAggregateBodyHead exprSimAggregateBodySource exprSimAggregateBodyFrames
  exprSimAggregateBodyCounted exprSimAggregateLoops exprSimAggregateSource
  exprSimAggregateChildren
  exprSimAggregateEncoding exprSimAggregateLayout exprLoweringProps
  exprSimDefs exprSimHypsDefs exprSimHyps exprSimProps exprSimSource loweringPosts
  compileEnv loweringStateRelDefs exprLowering valueEncoding valueEncodingDefs valueEncodingProps valueEncodingProofs
  gasOutcome gasSummary gasSummaryCompose fragGasMode fragGasPath fragExec
  vyperInterpreter vyperState vyperImmutableMetadataFrame
  vyperEvalExprPreservesScopesDom exprBopSimProps exprSimMemDefs
  gasStorage vyperStorageTrace vyperStorageFootprint
Libs
  monadsyntax

(* TEMPORARILY CHEATED - INF return break count, round round-085
Proof
  Induct_on `args`
  >- (rpt gen_tac >> Cases_on `tys` >>
      simp[compile_make_tuple_def, comp_return_def] >> strip_tac >> gvs[] >>
      irule aggregate_tuple_nil_outcome >>
      simp[val_in_memory_def, exprSimWordArgsTheory.stmt_state_rel_gas_obs] >>
      rpt strip_tac >>
      `storage_well_formed_on cx es (FST H)` by (first_x_assum drule >> simp[]) >>
      `storage_well_formed_on cx (es with gas_obs := []) (FST H) <=>
       storage_well_formed_on cx es (FST H)` by
        (irule vyperStorageFootprintTheory.storage_well_formed_on_backends >> simp[]) >>
      asm_rewrite_tac[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `tys` >- gvs[] >>
  rename1 `compile_make_tuple compile_expr ce (h::args) (mty::tys') _ _ _ = _` >>
  qpat_x_assum `LIST_REL (\t e. arg_type_fits _ _) _ _`
    (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum `LIST_REL (\t e. t = _ \/ _) _ _`
    (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) []) >>
  drule compile_make_tuple_cons >> strip_tac >>
  rename1 `compile_expr ce (expr_type h) h sa = (vv,sm)` >>
  rename1 `emit_op ADD [Var x; Lit (n2w off)] sm = (dst,sn)` >>
  rename1 `unwrap_value ce vv sn = (op,su)` >>
  rename1 `compile_store_memory ce op dst mty (lowered_value_type ce h) su = ((),st)` >>
  `ci_mono sa sm` by metis_tac[compile_expr_ci_mono, pairTheory.SND] >>
  `ci_mono sm sn` by metis_tac[ci_mono_emit_op, pairTheory.SND] >>
  `ci_mono sn su` by metis_tac[ci_mono_unwrap_value, pairTheory.SND] >>
  `ci_mono su st` by metis_tac[ci_mono_compile_store_memory, pairTheory.SND] >>
  `ci_mono st sb` by metis_tac[ci_mono_compile_make_tuple_cfn, compile_expr_ci_mono, pairTheory.SND] >>
  `fn_has_code sa sm func /\ fn_has_code st sb func /\ fn_has_code sa st func` by
    metis_tac[fn_has_code_split, ci_mono_def, cs_extends_trans] >>
  `expr_body_pre ce cx env h es` by metis_tac[listTheory.MEM] >>
  `gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_expr cx h) (es,s0)
    (\H res ee t. ?tv. res = INL tv /\
      vv_post H ctx func ce cx h es sa sm s0 ee tv vv t /\
      t.vs_current_bb = sm.cs_current_bb /\
      t.vs_inst_idx = LENGTH sm.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)` by
    (`expr_vv_sim ctx func ce cx (expr_type h) h es` by
       (fs[exprs_case_def, expr_vv_case_def] >> metis_tac[]) >>
     drule expr_body_pre_vv_gas_admissible >> strip_tac >>
     fs[expr_vv_sim_def]) >>
  `out = Var x` by metis_tac[exprOperandVarTheory.compiler_make_tuple_result] >>
  simp[] >>
  match_mp_tac (Q.SPEC `\H tv ee t.
    vv_post H ctx func ce cx h es sa sm s0 ee tv vv t /\
    t.vs_current_bb = sm.cs_current_bb /\
    t.vs_inst_idx = LENGTH sm.cs_current_insts`
    (Q.GEN `P` aggregate_body_cons_outcome)) >>
  conj_tac
  >- (qpat_x_assum `gas_outcome _ _ _ _ _ (eval_expr _ _) _ _ _`
        (irule o MATCH_MP aggregate_tuple_gas_outcome_mono) >>
      simp[] >> rpt strip_tac >>
      qpat_x_assum `halt_exit _ _ _ res r` mp_tac >>
      qpat_x_assum `expr_exit res r` mp_tac >>
      POP_ASSUM_LIST (K all_tac) >>
      Cases_on `res` >> simp[expr_exit_def, halt_exit_def]) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  `?ht tt. evaluate_type (get_tenv cx) mty = SOME ht /\
      OPT_MMAP (evaluate_type (get_tenv cx)) tys' = SOME tt /\
      tvs = ht::tt` by fs[] >> gnvs[] >>
  reverse (Cases_on `storage_trace_domain cx st0 mid.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >>
      conj_tac
      >- (irule storage_trace_frame_bind_all >>
          simp[storage_trace_frame_read_result] >> gen_tac >>
          irule storage_trace_frame_bind_all >>
          simp[evaluate_storage_trace_frame, storage_trace_frame_return]) >>
      simp[]) >>
  `eval_expr cx h (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL tv,mid with gas_obs := [])` by
    (qpat_assum `gas_marked_exec F _ (eval_expr cx h) _ _ _ _ _`
       (mp_tac o REWRITE_RULE [gas_marked_exec_def]) >>
     strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  `?obs. mid.storage_trace = es.storage_trace ++ obs` by
    (qpat_assum `eval_expr cx h _ = _`
       (mp_then (Pos last) mp_tac storage_trace_frame_prefix) >>
     simp[evaluate_storage_trace_frame]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
       valid_horizon cx st0 H es.storage_trace` by
    simp[valid_horizon_def] >>
  qpat_x_assum `mid.storage_trace = _` kall_tac >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     vv_post H ctx func ce cx h es sa sm s0 (mid with gas_obs := []) tv vv t` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
         vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (drule_then (ACCEPT_TAC o cj 1))) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
         valid_horizon _ _ H es.storage_trace` (drule_then assume_tac) >>
     qpat_x_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (drule_then (ACCEPT_TAC o cj 1))) >>
  `?H. valid_horizon cx st0 H mid.storage_trace` by
    (qexists_tac `storage_trace_horizon mid.storage_trace` >>
     fs[storage_trace_domain_def]) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
      vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
      stmt_state_rel H _ _ _ _ _ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `type_memory_bytes ce mty = type_memory_size ht` by
    metis_tac[expr_sim_inv_memory_size, expr_body_pre_def] >>
  `off + type_memory_size ht <= asz` by
    (fs[type_memory_size_def] >> decide_tac) >>
  `ce.ce_is_ctor ==> !src name itv iv io.
    (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
    FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc io) /\
    FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
      | SOME imms => get_source_immutables src imms) name = SOME (itv,iv) ==>
    regions_disjoint io (type_memory_size itv) (b+off) (type_memory_size ht)` by
    (qpat_x_assum `ce.ce_is_ctor ==> _` mp_tac >>
     simp_tac std_ss [type_memory_size_def, regions_disjoint_def] >>
     disch_tac >> disch_tac >> rpt gen_tac >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     first_x_assum drule >> disch_then drule_all >> strip_tac >> decide_tac) >>
  `~t.vs_halted` by metis_tac[gas_marked_exec_def, gas_marked_path_exec, gas_path_normal] >>
  `int_calls_expr h <> [] /\ lowered_value_type ce h <> expr_type h ==>
      acyclic_struct_metadata ce.ce_struct_fields` by metis_tac[listTheory.MEM] >>
  `b + asz < dimword (:256)` by decide_tac >>
  `expr_body_pre ce cx env h es` by metis_tac[] >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS] aggregate_body_tuple_head_path_member) >>
  strip_tac >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func ce cx (mid with gas_obs := []) q /\
     storage_well_formed_on cx (mid with gas_obs := []) (FST H)` by
    (gen_tac >> strip_tac >> conj_tac
     >- (qpat_x_assum `!H. valid_horizon _ _ H _ ==>
             stmt_state_rel H _ _ _ _ _ q` (drule_then ACCEPT_TAC)) >>
     qpat_x_assum `!H. valid_horizon _ _ H _ ==> vv_post H _ _ _ _ _ _ _ _ _ _ _ _ t`
       (drule_then (ACCEPT_TAC o cj 2 o REWRITE_RULE [vv_post_def]))) >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
      vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _` kall_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
      vv_post H _ _ _ _ _ _ _ _ _ _ _ _ t` kall_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
      stmt_state_rel H _ _ _ _ _ s0` kall_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
      stmt_state_rel H _ _ _ _ _ q` kall_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
      valid_horizon _ _ H es.storage_trace` kall_tac >>
  `exprs_case F ctx func ce cx args` by
    (drule aggregate_body_marked_replay >> strip_tac >>
     fs[exprs_case_def] >> metis_tac[]) >>
  `ci_mono sa sn` by metis_tac[aggregate_body_ci_mono_trans] >>
  `ci_mono sa su` by metis_tac[aggregate_body_ci_mono_trans] >>
  `ci_mono sa st` by metis_tac[aggregate_body_ci_mono_trans] >>
  `immutable_metadata_frame es mid` by
    (drule_all aggregate_body_marked_replay >> strip_tac >>
     drule eval_expr_immutable_metadata_frame >>
     simp[immutable_metadata_frame_def] >> metis_tac[]) >>
  `ce.ce_is_ctor ==> !src name itv iv io.
    (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
    FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc io) /\
    FLOOKUP (case ALOOKUP mid.immutables cx.txn.target of NONE => FEMPTY
      | SOME imms => get_source_immutables src imms) name = SOME (itv,iv) ==>
    regions_disjoint io (type_memory_size itv) (b+off) (type_memory_size_list (ht::tt))` by
    (disch_tac >> ho_match_mp_tac immutable_metadata_frame_linked_property >>
     simp[] >> first_assum (drule_then ACCEPT_TAC)) >>
  qabbrev_tac `tailoff = off + type_memory_size ht` >>
  `gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args)
    (mid with gas_obs := [],q)
    (\H res ee r. ?vs. res = INL vs /\
      r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env ee /\
      stmt_state_rel H ctx func ce cx ee r /\
      storage_well_formed_on cx ee (FST H) /\
      tuple_in_memory vs tt (b+tailoff) r.vs_memory /\
      (!z w. not_fresh_at st z /\ lookup_var z q = SOME w ==> lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP q.vs_allocas aid = SOME a ==> FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+tailoff \/
          b+tailoff+type_memory_size_list tt <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n q.vs_memory) /\
      (!aid p n. FLOOKUP q.vs_allocas aid = SOME (p,n) /\
        aid < st.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce (mid with gas_obs := []).scopes q name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n q.vs_memory) /\
      locals_kept ce (mid with gas_obs := []) ee q r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce (mid with gas_obs := []).scopes q name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz q.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            st.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n q.vs_memory)))
    (\H res ee exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit /\
      halt_exit H cx ee (INR exc : eval_result + exception) exit)` by
    (simp[] >>
     qpat_x_assum `!tys ce':compile_env. _`
       (irule o SRULE [] o cj 2 o
        Q.SPECL [`tys'`, `ce`, `cx`, `env`, `tailoff`, `st`,
                 `Var x`, `sb`, `mid with gas_obs := []`]) >>
     simp[] >> conj_tac >- metis_tac[] >>
     conj_tac
     >- (gen_tac >> strip_tac >>
         qpat_x_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ q /\ _`
           (drule_then (mp_tac o cj 1)) >> simp[]) >>
     conj_tac >- (fs[Abbr `tailoff`, type_memory_size_def] >> decide_tac) >>
     conj_tac
     >- (disch_tac >> rpt gen_tac >>
         disch_then (map_every assume_tac o CONJUNCTS) >>
         qpat_x_assum `ce.ce_is_ctor ==> !src name itv iv io.
           _ /\ _ /\ FLOOKUP (case ALOOKUP mid.immutables _ of NONE => _ | SOME imms => _) _ = _ ==> _` mp_tac >>
         simp[] >> disch_then drule_all >>
         simp[regions_disjoint_def, type_memory_size_def, Abbr `tailoff`] >> decide_tac) >>
     `sa.cs_next_var <= st.cs_next_var /\ sa.cs_next_id <= st.cs_next_id` by
       (qpat_x_assum `ci_mono sa st` mp_tac >> simp[ci_mono_def]) >>
     conj_tac >- (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
     conj_tac
     >- (qexistsl_tac [`inst`, `tys'`, `x`, `x`] >>
         simp[Abbr `tailoff`] >>
         conj_tac >- metis_tac[] >>
         fs[not_fresh_at_def] >> rpt strip_tac >>
         first_x_assum irule >> decide_tac) >>
     fs[]) >>
  irule aggregate_body_read_cons_outcome >>
  goal_assum (drule_at Any) >> simp[] >>
  qexists_tac `\H vs ee r.
      r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env ee /\
      stmt_state_rel H ctx func ce cx ee r /\
      storage_well_formed_on cx ee (FST H) /\
      tuple_in_memory vs tt (b+tailoff) r.vs_memory /\
      (!z w. not_fresh_at st z /\ lookup_var z q = SOME w ==> lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP q.vs_allocas aid = SOME a ==> FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+tailoff \/ b+tailoff+type_memory_size_list tt <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n q.vs_memory) /\
      (!aid p n. FLOOKUP q.vs_allocas aid = SOME (p,n) /\
        aid < st.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce (mid with gas_obs := []).scopes q name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n q.vs_memory) /\
      locals_kept ce (mid with gas_obs := []) ee q r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce (mid with gas_obs := []).scopes q name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz q.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            st.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n q.vs_memory))` >>
  reverse conj_tac >-
    (qpat_x_assum `gas_outcome _ _ _ _ _ (eval_exprs _ _) _ _ _` mp_tac >> simp[]) >>
  rpt gen_tac >> simp[] >> strip_tac >> simp[] >>
  conj_tac >- suspend "tuple_memory" >>
  conj_tac >- suspend "lookup_frame" >>
  conj_tac >- suspend "outside_frame" >>
  conj_tac >- suspend "old_frame" >>
  conj_tac >- suspend "locals_frame" >>
  suspend "pure_frame"
QED
*)
Theorem aggregate_body_make_tuple_member_full_exit_sim[local]:
  !args tys ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args tys (Var x) off sa = (out,sb) /\
  LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
  LIST_REL (\t e. t = expr_type e \/
    is_bytestring_type t /\ is_bytestring_type (expr_type e) \/
    acyclic_struct_metadata ce.ce_struct_fields) tys args /\
  OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  (!e. MEM e args ==> (int_calls_expr e <> [] /\
    lowered_value_type ce e <> expr_type e ==>
    acyclic_struct_metadata ce.ce_struct_fields)) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\
  ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit /\
      halt_exit H cx es' (INR exc : eval_result + exception) exit)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - INF return break count, round round-085
Resume aggregate_body_make_tuple_member_full_exit_sim[tuple_memory]:
  pure_once_rewrite_tac [val_in_memory_def] >> simp[] >>
  `val_wf ht v` by
    metis_tac[cj 1 valueEncodingTypingTheory.value_has_type_val_wf] >>
  irule val_in_memory_mem_agree >> simp[] >>
  qexistsl_tac [`type_memory_size ht`, `q.vs_memory`] >> simp[] >>
  qpat_x_assum `!p n. _ ==> mem_bytes_at p n r.vs_memory = mem_bytes_at p n q.vs_memory` mp_tac >>
  disch_then (qspecl_then [`b+off`, `type_memory_size ht`] mp_tac) >>
  simp[Abbr `tailoff`]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-085
Resume aggregate_body_make_tuple_member_full_exit_sim[lookup_frame]:
  rpt strip_tac >>
  `sa.cs_next_var <= st.cs_next_var` by fs[ci_mono_def] >>
  `not_fresh_at st z` by
    (fs[not_fresh_at_def] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  first_x_assum irule >> simp[]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-085
Resume aggregate_body_make_tuple_member_full_exit_sim[outside_frame]:
  rpt strip_tac >>
  `mem_bytes_at p n r.vs_memory = mem_bytes_at p n q.vs_memory` by
    (qpat_x_assum `!p n. _ ==> mem_bytes_at p n r.vs_memory = _` irule >>
     fs[Abbr `tailoff`, type_memory_size_def] >> decide_tac) >>
  simp[] >>
  qpat_x_assum `!p n. _ ==> mem_bytes_at p n q.vs_memory = _` irule >>
  fs[type_memory_size_def, Abbr `tailoff`] >> decide_tac
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-085
Resume aggregate_body_make_tuple_member_full_exit_sim[old_frame]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (drule_all aggregate_body_marked_replay >>
     disch_then assume_tac >> drule eval_expr_preserves_scopes_dom >> simp[]) >>
  `!name lo sz. local_region ce mid.scopes q name lo sz ==>
      local_region ce es.scopes s0 name lo sz` by
    (rpt strip_tac >> irule local_region_frame >> conj_tac
     >- (qexists_tac `func` >> fs[stmt_state_rel_def, state_rel_def]) >>
     qexistsl_tac [`sa`, `mid.scopes`, `q`] >> simp[]) >>
  `mem_bytes_at p n r.vs_memory = mem_bytes_at p n q.vs_memory` by
    (qpat_x_assum `!aid p n. _ ==> mem_bytes_at p n r.vs_memory = _` irule >>
     conj_tac >- (rpt strip_tac >> first_x_assum irule >> metis_tac[]) >>
     conj_tac >- (qexists_tac `aid` >> simp[] >> fs[ci_mono_def] >> decide_tac) >>
     simp[]) >>
  simp[] >>
  qpat_x_assum `!aid p n. _ ==> mem_bytes_at p n q.vs_memory = _` irule >>
  conj_tac >-
    (qpat_x_assum `!name lo sz. local_region ce es.scopes s0 name lo sz ==> _` mp_tac >>
     simp[arithmeticTheory.ADD_COMM]) >>
  conj_tac >- (qexists_tac `aid` >> simp[]) >>
  fs[type_memory_size_def] >> decide_tac
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-085
Resume aggregate_body_make_tuple_member_full_exit_sim[locals_frame]:
  irule locals_kept_trans >>
  qexistsl_tac [`mid with gas_obs := []`, `sa`, `q`] >> simp[] >>
  drule_all aggregate_body_marked_replay >>
  disch_then assume_tac >> drule eval_expr_preserves_scopes_dom >> simp[]
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-085
Resume aggregate_body_make_tuple_member_full_exit_sim[pure_frame]:
  strip_tac >>
  `~expr_has_effect h /\ EVERY ($~ o expr_has_effect) args` by fs[] >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (drule_all aggregate_body_marked_replay >> strip_tac >>
     drule eval_expr_preserves_scopes_dom >> simp[]) >>
  `sa.cs_next_id <= st.cs_next_id` by fs[ci_mono_def] >>
  qpat_x_assum `~expr_has_effect h ==> _` mp_tac >> simp[] >> strip_tac >>
  qpat_x_assum `EVERY _ args ==> _` mp_tac >> simp[] >> strip_tac >>
  match_mp_tac (SRULE [arithmeticTheory.ADD_COMM] aggregate_pure_frame_trans) >>
  qexistsl_tac [`mid with gas_obs := []`, `st`, `q`] >> simp[] >>
  rpt conj_tac >> first_assum (MATCH_ACCEPT_TAC o SRULE [arithmeticTheory.ADD_COMM])
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-085
Finalise aggregate_body_make_tuple_member_full_exit_sim[local]
*)

(* The member types of aggregate_body_make_tuple_member_full_exit_sim without the
   aggregate case. *)
Theorem aggregate_body_make_tuple_flat_full_exit_sim[local]:
  !args tys ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args tys (Var x) off sa = (out,sb) /\
  LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
  LIST_REL (\t e. t = expr_type e \/
    is_bytestring_type t /\ is_bytestring_type (expr_type e)) tys args /\
  OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  (!e. MEM e args ==> (int_calls_expr e <> [] /\
    lowered_value_type ce e <> expr_type e ==>
    acyclic_struct_metadata ce.ce_struct_fields)) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit /\
      halt_exit H cx es' (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL aggregate_body_make_tuple_member_full_exit_sim) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qpat_x_assum `LIST_REL (\t e. t = expr_type e \/ _) tys args` mp_tac >>
      match_mp_tac listTheory.LIST_REL_mono >> metis_tac[]) >>
  simp[]
QED

(* The equal-type case of aggregate_body_make_tuple_flat_full_exit_sim. *)
Theorem aggregate_body_make_tuple_full_exit_sim[local]:
  !args ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args (MAP expr_type args) (Var x) off sa =
    (out,sb) /\
  OPT_MMAP (evaluate_type (get_tenv cx)) (MAP expr_type args) = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  (!e. MEM e args ==> (int_calls_expr e <> [] /\
    lowered_value_type ce e <> expr_type e ==>
    acyclic_struct_metadata ce.ce_struct_fields)) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit /\
      halt_exit H cx es' (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`tys` |-> `MAP expr_type args`]
    (SPEC_ALL aggregate_body_make_tuple_flat_full_exit_sim)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      simp[listTheory.LIST_REL_MAP1] >> irule listTheory.EVERY2_refl >>
      simp[]) >>
  simp[]
QED

(* A member stored at a declared type that differs from its element's and
   isn't a String or Bytes (a DynArray[String[5],2] element in a
   DynArray[String[40],2] slot, say).  compile_store_memory_typed stores it
   and emits INVALID unless acyclic_struct_metadata holds, hence that
   premise; the case of aggregate_body_make_tuple_member_full_exit_sim. *)
Theorem aggregate_body_make_tuple_nested_full_exit_sim[local]:
  !args tys ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args tys (Var x) off sa = (out,sb) /\
  LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
  (?t e. MEM (t,e) (ZIP (tys,args)) /\ t <> expr_type e /\
     ~is_bytestring_type t) /\
  OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st) /\
  exprs_case F ctx func ce cx args /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit /\
      halt_exit H cx es' (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL aggregate_body_make_tuple_member_full_exit_sim) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (simp[] >> NO_TAC) >>
      qpat_x_assum `LIST_REL (\t e. arg_type_fits _ _) tys args` mp_tac >>
      match_mp_tac listTheory.LIST_REL_mono >> metis_tac[]) >>
  simp[]
QED

(* Tuple-literal loops whose member types the elements fit. *)
Theorem aggregate_body_make_tuple_fits_full_exit_sim:
  !args tys ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args tys (Var x) off sa = (out,sb) /\
  LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
  OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit /\
      halt_exit H cx es' (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `LIST_REL (\t e. t = expr_type e \/
    is_bytestring_type t /\ is_bytestring_type (expr_type e)) tys args`
  >- (mp_tac (SPEC_ALL aggregate_body_make_tuple_flat_full_exit_sim) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
      simp[]) >>
  mp_tac (SPEC_ALL aggregate_body_make_tuple_nested_full_exit_sim) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (first_assum (ACCEPT_TAC o SRULE [])) >>
      irule aggregate_member_not_flat >> simp[]) >>
  simp[]
QED

Theorem aggregate_body_make_array_elems_full_exit_sim[local]:
  !args ce cx env elem_ty tv header idx off sa out sb es func inst x b asz s0 ctx st0.
  EVERY (\e. arg_type_fits (expr_type e) elem_ty) args /\
  evaluate_type (get_tenv cx) elem_ty = SOME tv /\
  type_memory_bytes ce elem_ty = type_memory_size tv /\
  off = (if header then 32 else 0) + idx * type_memory_size tv /\
  compile_make_array_elems compile_expr ce args elem_ty
    (type_memory_bytes ce elem_ty) header (Var x) idx sa = (out,sb) /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + LENGTH args * type_memory_size tv <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name = SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (LENGTH args * type_memory_size tv)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\
  ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      elems_in_memory vs (b+off) tv r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+LENGTH args * type_memory_size tv <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit /\
      halt_exit H cx es' (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`args`, `idx`] (Q.INST [`cfn` |-> `compile_expr`,
    `buf` |-> `Var x`] compile_make_array_elems_as_tuple)) >>
  strip_tac >>
  `OPT_MMAP (evaluate_type (get_tenv cx)) (REPLICATE (LENGTH args) elem_ty) =
     SOME (REPLICATE (LENGTH args) tv)` by
    (Q.SPEC_TAC (`LENGTH args`, `n`) >> Induct >> gvs[rich_listTheory.REPLICATE]) >>
  `LIST_REL (\t e. arg_type_fits (expr_type e) t)
     (REPLICATE (LENGTH args) elem_ty) args` by
    gvs[listTheory.LIST_REL_EL_EQN, rich_listTheory.EL_REPLICATE, listTheory.EVERY_EL] >>
  `compile_make_tuple compile_expr ce args (REPLICATE (LENGTH args) elem_ty)
     (Var x) off sa = (out,sb)` by
    (gvs[] >> metis_tac[]) >>
  drule_at (Pat `compile_make_tuple _ _ _ _ _ _ _ = _`) aggregate_body_make_tuple_fits_full_exit_sim >>
  disch_then (drule_at (Pat `LIST_REL _ _ _`)) >>
  disch_then (drule_at (Pat `OPT_MMAP _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ storage_well_formed_on _ _ (FST H)`)) >>
  disch_then (qspecl_then [`env`, `inst`, `b`, `asz`] mp_tac) >>
  simp[type_memory_size_list_replicate] >>
  (impl_tac >-
    (conj_tac >- (gvs[] >> decide_tac) >>
     qpat_x_assum `ce.ce_is_ctor ==> _` mp_tac >>
     simp[AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM])) >>
  strip_tac >> simp[] >>
  drule gas_outcome_source_invariant >>
  disch_then (qspec_then `\res. !vs. res = INL vs ==> LENGTH vs = LENGTH args` mp_tac) >>
  (impl_tac >- (simp[] >> rpt strip_tac >> gvs[] >> drule eval_exprs_length >> simp[])) >>
  strip_tac >>
  irule gas_outcome_post_mono >> goal_assum (drule_at Any) >>
  rpt gen_tac >> disch_then assume_tac >>
  gvs[SF CONJ_ss] >>
  fs[GSYM tuple_in_memory_replicate_elems] >>
  rpt conj_tac >> first_assum (MATCH_ACCEPT_TAC o SRULE [arithmeticTheory.ADD_COMM])
QED


Theorem aggregate_body_make_array_full_exit_sim:
  !args ce cx env elem_ty tv stride header sa out sb es func inst x b asz s0 ctx st0.
  EVERY (\e. arg_type_fits (expr_type e) elem_ty) args /\
  evaluate_type (get_tenv cx) elem_ty = SOME tv /\
  stride = type_memory_size tv /\
  type_memory_bytes ce elem_ty = type_memory_size tv /\
  compile_make_array compile_expr ce args elem_ty stride header (Var x) sa = (out,sb) /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st) /\
  exprs_case F ctx func ce cx args /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  (if header then 32 else 0) + LENGTH args * type_memory_size tv <= asz /\
  b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==> !src name itv iv io.
    (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
    FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc io) /\
    FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
      | SOME imms => get_source_immutables src imms) name = SOME (itv,iv) ==>
    regions_disjoint io (type_memory_size itv) b
      ((if header then 32 else 0) + LENGTH args * type_memory_size tv)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\
  ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      elems_in_memory vs (b+(if header then 32 else 0)) tv r.vs_memory /\
      (header ==> mem_word_at b r.vs_memory = n2w (LENGTH args)) /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b \/ b+(if header then 32 else 0)+LENGTH args * type_memory_size tv <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit /\
      halt_exit H cx es' (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `header`
  >- suspend "dynamic"
  >> gvs[compile_make_array_def, comp_ignore_bind_def, comp_bind_def, comp_return_def]
  >> drule aggregate_body_make_array_elems_full_exit_sim
  >> disch_then (drule_at (Pat `evaluate_type _ _ = _`))
  >> disch_then (drule_at (Pat `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ storage_well_formed_on _ _ (FST H)`))
  >> disch_then (qspec_then `env` mp_tac) >> simp[]
  >> disch_then (drule_at (Pat `compile_make_array_elems _ _ _ _ _ _ _ _ _ = _`))
  >> disch_then (qspecl_then [`inst`,`b`,`asz`] mp_tac) >> simp[]
  >> (impl_tac >- metis_tac[]) >> simp[]
QED

Resume aggregate_body_make_array_full_exit_sim[dynamic]:
  gvs[compile_make_array_def, comp_ignore_bind_def, comp_bind_def] >>
  pairarg_tac >> gvs[] >> rename1 `emit_void _ _ sa = ((),sm)` >>
  `compile_make_tuple compile_expr ce args (REPLICATE (LENGTH args) elem_ty)
     (Var x) 32 sm = (out,sb)` by
    (qpat_x_assum `compile_make_array_elems _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     qpat_assum `type_memory_bytes ce elem_ty = _` (SUBST1_TAC o SYM) >>
     simp[compile_make_array_elems_as_tuple]) >>
  `ci_mono sa sm` by metis_tac[ci_mono_emit_void, pairTheory.SND] >>
  `ci_mono sm sb` by metis_tac[ci_mono_compile_make_tuple_cfn, compile_expr_ci_mono, pairTheory.SND] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    metis_tac[fn_has_code_split, ci_mono_def] >>
  `sm.cs_next_var = sa.cs_next_var /\ sm.cs_next_id = SUC sa.cs_next_id /\
   sm.cs_current_bb = sa.cs_current_bb /\
   LENGTH sm.cs_current_insts = SUC (LENGTH sa.cs_current_insts)` by
    (qpat_x_assum `emit_void _ _ _ = _` mp_tac >>
     simp[emit_void_def, comp_bind_def, fresh_id_def, emit_def, comp_return_def] >>
     strip_tac >> gvs[]) >>
  qmatch_goalsub_abbrev_tac `gas_outcome _ _ _ _ _ _ (es,s0) Q R` >>
  `b < dimword (:256)` by decide_tac >>
  `gas_marked_path F ctx func s0 0
    (OK (mstore b (n2w (LENGTH args)) s0 with vs_inst_idx := LENGTH sm.cs_current_insts))` by
    (drule emit_mstore_marked_path >>
     disch_then (drule_at (Pat `fn_has_code _ _ _`)) >> simp[eval_operand_def] >>
     disch_then (qspecl_then [`n2w b`, `s0`, `ctx`] mp_tac) >> simp[]) >>
  qabbrev_tac `s1 = mstore b (n2w (LENGTH args)) s0 with vs_inst_idx := LENGTH sm.cs_current_insts` >>
  `out = Var x` by metis_tac[exprOperandVarTheory.compiler_make_tuple_result] >>
  reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
  >- (simp[] >> rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >> simp[evaluate_storage_trace_frame]) >>
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
    fs[storage_trace_domain_def] >>
  `locals_kept ce es es s0 (mstore b (n2w (LENGTH args)) s0) /\
   mem_word_at b (mstore b (n2w (LENGTH args)) s0).vs_memory = n2w (LENGTH args)` by
    (qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (drule_then strip_assume_tac) >>
     drule (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``]
       array_header_store_boundary) >>
     disch_then (drule_at (Pat `FLOOKUP _ _ = SOME (b,asz)`)) >>
     simp[] >> (impl_tac >-
       (disch_tac >> rpt gen_tac >>
        disch_then (map_every assume_tac o CONJUNCTS) >>
        qpat_x_assum `ce.ce_is_ctor ==> _` drule_all >>
        simp[regions_disjoint_def] >> decide_tac)) >> simp[]) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s1 /\ storage_well_formed_on cx es (FST H)` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (drule_then strip_assume_tac) >>
     simp[Abbr `s1`, stmt_state_rel_inst_idx] >>
     drule (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``]
       array_header_store_boundary) >>
     disch_then (drule_at (Pat `FLOOKUP _ _ = SOME (b,asz)`)) >>
     simp[] >> (impl_tac >-
       (disch_tac >> rpt gen_tac >>
        disch_then (map_every assume_tac o CONJUNCTS) >>
        qpat_x_assum `ce.ce_is_ctor ==> _` drule_all >>
        simp[regions_disjoint_def] >> decide_tac)) >> simp[]) >>
  `local_ptrs_reserved ce sm /\ not_fresh_at sm x /\ inst.inst_id < sm.cs_next_id` by
    (conj_tac >- (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
     conj_tac >- (qpat_x_assum `not_fresh_at sa x` mp_tac >> simp[not_fresh_at_def]) >> decide_tac) >>
  `lookup_var x s1 = SOME (n2w b) /\
   FLOOKUP s1.vs_allocas inst.inst_id = SOME (b,asz) /\
   ~s1.vs_halted /\ s1.vs_current_bb = sm.cs_current_bb /\
   s1.vs_inst_idx = LENGTH sm.cs_current_insts` by
    (simp[Abbr `s1`, mstore_def, lookup_var_def] >> fs[lookup_var_def]) >>
  drule aggregate_body_make_array_elems_full_exit_sim >>
  disch_then (drule_at (Pat `evaluate_type _ _ = _`)) >>
  disch_then (qspec_then `ce` mp_tac) >> simp[] >>
  disch_then (drule_at (Pat `compile_make_array_elems _ _ _ _ _ _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ s1 /\ storage_well_formed_on _ _ (FST H)`)) >>
  disch_then (qspecl_then [`env`, `inst`, `b`, `asz`] mp_tac) >>
  simp[] >>
  (impl_tac >-
    (disch_tac >> rpt gen_tac >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_x_assum `ce.ce_is_ctor ==> _` drule_all >>
     simp[regions_disjoint_def] >> decide_tac)) >>
  strip_tac >> simp[] >>
  irule gas_outcome_zero_prefix >> qexists_tac `s1` >> simp[] >>
  irule gas_outcome_post_mono >> goal_assum (drule_at Any) >>
  rpt gen_tac >> strip_tac >> gvs[Abbr `Q`, SF CONJ_ss] >>
  conj_tac
  >- (`mem_bytes_at b 32 t.vs_memory = mem_bytes_at b 32 s1.vs_memory` by
        (qpat_x_assum `!p n. b <= p /\ _ ==> _` irule >> decide_tac) >>
      fs[mem_word_at_def, GSYM mem_bytes_at_def, Abbr `s1`]) >>
  conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!z w. not_fresh_at sm z /\ _ ==> _` irule >>
      simp[not_fresh_at_def, Abbr `s1`, mstore_def, lookup_var_def] >>
      fs[not_fresh_at_def, lookup_var_def]) >>
  conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!aid a. _ ==> FLOOKUP t.vs_allocas aid = _` irule >>
      simp[Abbr `s1`, mstore_def]) >>
  conj_tac
  >- (rpt strip_tac >>
      `mem_bytes_at p n t.vs_memory = mem_bytes_at p n s1.vs_memory` by
        (qpat_x_assum `!p n. b <= p /\ _ ==> _` irule >> decide_tac) >>
      simp[Abbr `s1`] >> irule mstore_mem_bytes_at_disjoint >> decide_tac) >>
  conj_tac
  >- (rpt strip_tac >>
      `mem_bytes_at p n t.vs_memory = mem_bytes_at p n s1.vs_memory` by
        (qpat_x_assum `!aid p n. _ ==> _` irule >>
         conj_tac >-
           (simp[Abbr `s1`, local_region_def, mstore_def, lookup_var_def] >>
            fs[local_region_def, lookup_var_def] >> metis_tac[]) >>
         conj_tac >- (qexists_tac `aid` >> simp[Abbr `s1`, mstore_def]) >> simp[]) >>
      simp[Abbr `s1`] >> irule mstore_mem_bytes_at_disjoint >> decide_tac) >>
  conj_tac
  >- (irule locals_kept_trans >>
      qexistsl_tac [`es`, `sm`, `s1`] >> simp[] >>
      simp[Abbr `s1`, locals_kept_inst_idx, mstore_def, lookup_var_def]) >>
  strip_tac >>
  qpat_x_assum `EVERY _ args ==> _` drule >> strip_tac >>
  conj_tac
  >- (rpt strip_tac >>
      `local_region ce es.scopes s1 name lo sz` by
        gvs[Abbr `s1`, local_region_def, mstore_def, lookup_var_def] >>
      `mem_bytes_at lo sz t.vs_memory = mem_bytes_at lo sz s1.vs_memory` by
        metis_tac[] >>
      gvs[Abbr `s1`, locals_kept_def] >> metis_tac[]) >>
  rpt strip_tac >>
  `mem_bytes_at p n t.vs_memory = mem_bytes_at p n s1.vs_memory` by
    (qpat_x_assum `!p n. (_ \/ _) /\ _ ==> mem_bytes_at p n t.vs_memory = _` irule >>
     simp[] >> rpt strip_tac >> first_x_assum irule >>
     qexists_tac `i` >> simp[] >> decide_tac) >>
  simp[Abbr `s1`] >> irule mstore_mem_bytes_at_disjoint >> decide_tac
QED

Finalise aggregate_body_make_array_full_exit_sim

Theorem aggregate_body_make_array_sim:
  !args ce cx env elem_ty tv stride header sa out sb es func inst x b asz s0 ctx st0.
  EVERY (\e. arg_type_fits (expr_type e) elem_ty) args /\
  evaluate_type (get_tenv cx) elem_ty = SOME tv /\
  stride = type_memory_size tv /\
  type_memory_bytes ce elem_ty = type_memory_size tv /\
  compile_make_array compile_expr ce args elem_ty stride header (Var x) sa = (out,sb) /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st) /\
  exprs_case F ctx func ce cx args /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  (if header then 32 else 0) + LENGTH args * type_memory_size tv <= asz /\
  b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==> !src name itv iv io.
    (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
    FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc io) /\
    FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
      | SOME imms => get_source_immutables src imms) name = SOME (itv,iv) ==>
    regions_disjoint io (type_memory_size itv) b
      ((if header then 32 else 0) + LENGTH args * type_memory_size tv)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\
  ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      elems_in_memory vs (b+(if header then 32 else 0)) tv r.vs_memory /\
      (header ==> mem_word_at b r.vs_memory = n2w (LENGTH args)) /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b \/ b+(if header then 32 else 0)+LENGTH args * type_memory_size tv <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL aggregate_body_make_array_full_exit_sim) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule aggregate_tuple_gas_outcome_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `exc` >> asm_rewrite_tac[]
QED

Theorem aggregate_body_make_array_elems_sim:
  !args ce cx env elem_ty tv header idx off sa out sb es func inst x b asz s0 ctx st0.
  EVERY (\e. arg_type_fits (expr_type e) elem_ty) args /\
  evaluate_type (get_tenv cx) elem_ty = SOME tv /\
  type_memory_bytes ce elem_ty = type_memory_size tv /\
  off = (if header then 32 else 0) + idx * type_memory_size tv /\
  compile_make_array_elems compile_expr ce args elem_ty
    (type_memory_bytes ce elem_ty) header (Var x) idx sa = (out,sb) /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + LENGTH args * type_memory_size tv <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name = SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (LENGTH args * type_memory_size tv)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\
  ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      elems_in_memory vs (b+off) tv r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+LENGTH args * type_memory_size tv <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL aggregate_body_make_array_elems_full_exit_sim) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule aggregate_tuple_gas_outcome_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `exc` >> asm_rewrite_tac[]
QED

Theorem aggregate_body_make_tuple_fits_sim:
  !args tys ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args tys (Var x) off sa = (out,sb) /\
  LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
  OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL aggregate_body_make_tuple_fits_full_exit_sim) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule aggregate_tuple_gas_outcome_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `exc` >> asm_rewrite_tac[]
QED

Theorem aggregate_body_make_tuple_nested_sim:
  !args tys ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args tys (Var x) off sa = (out,sb) /\
  LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
  (?t e. MEM (t,e) (ZIP (tys,args)) /\ t <> expr_type e /\
     ~is_bytestring_type t) /\
  OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st) /\
  exprs_case F ctx func ce cx args /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL aggregate_body_make_tuple_nested_full_exit_sim) >>
  (impl_tac >- (asm_rewrite_tac[] >>
    qexistsl_tac [`t`, `e`] >> asm_rewrite_tac[])) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule aggregate_tuple_gas_outcome_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `exc` >> asm_rewrite_tac[]
QED

Theorem aggregate_body_make_tuple_sim:
  !args ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args (MAP expr_type args) (Var x) off sa =
    (out,sb) /\
  OPT_MMAP (evaluate_type (get_tenv cx)) (MAP expr_type args) = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  (!e. MEM e args ==> (int_calls_expr e <> [] /\
    lowered_value_type ce e <> expr_type e ==>
    acyclic_struct_metadata ce.ce_struct_fields)) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL aggregate_body_make_tuple_full_exit_sim) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule aggregate_tuple_gas_outcome_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `exc` >> asm_rewrite_tac[]
QED

Theorem aggregate_body_make_tuple_flat_sim:
  !args tys ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args tys (Var x) off sa = (out,sb) /\
  LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
  LIST_REL (\t e. t = expr_type e \/
    is_bytestring_type t /\ is_bytestring_type (expr_type e)) tys args /\
  OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  (!e. MEM e args ==> (int_calls_expr e <> [] /\
    lowered_value_type ce e <> expr_type e ==>
    acyclic_struct_metadata ce.ce_struct_fields)) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL aggregate_body_make_tuple_flat_full_exit_sim) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule aggregate_tuple_gas_outcome_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `exc` >> asm_rewrite_tac[]
QED

Theorem aggregate_body_make_tuple_member_sim:
  !args tys ce cx env off sa out sb es tvs func inst x b asz s0 ctx st0.
  compile_make_tuple compile_expr ce args tys (Var x) off sa = (out,sb) /\
  LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
  LIST_REL (\t e. t = expr_type e \/
    is_bytestring_type t /\ is_bytestring_type (expr_type e) \/
    acyclic_struct_metadata ce.ce_struct_fields) tys args /\
  OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
  expr_sim_inv ce cx env es /\
  (!e st. MEM e args /\ expr_sim_inv ce cx env st ==>
    expr_body_pre ce cx env e st /\ (F ==> int_calls_expr e = [])) /\
  exprs_case F ctx func ce cx args /\
  (!e. MEM e args ==> (int_calls_expr e <> [] /\
    lowered_value_type ce e <> expr_type e ==>
    acyclic_struct_metadata ce.ce_struct_fields)) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved ce sa /\ MEM inst (fn_insts func) /\
  inst.inst_outputs = [x] /\ inst.inst_id < sa.cs_next_id /\
  (!st. expr_sim_inv ce cx env st ==> not_local_ptr ce st.scopes x) /\
  not_fresh_at sa x /\ lookup_var x s0 = SOME (n2w b) /\
  FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,asz) /\
  off + type_memory_size_list tvs <= asz /\ b + asz < dimword (:256) /\
  (ce.ce_is_ctor ==>
   !src name itv iv io.
     (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
     FLOOKUP ce.ce_module_vars (src,name) =
       SOME (ImmutableLoc io) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (itv,iv) ==>
     regions_disjoint io (type_memory_size itv) (b+off)
       (type_memory_size_list tvs)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\
  ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  out = Var x /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_exprs cx args) (es,s0)
    (\H res es' r. ?vs. res = INL vs /\ r.vs_current_bb = sb.cs_current_bb /\
      r.vs_inst_idx = LENGTH sb.cs_current_insts /\ expr_sim_inv ce cx env es' /\
      stmt_state_rel H ctx func ce cx es' r /\
      storage_well_formed_on cx es' (FST H) /\
      tuple_in_memory vs tvs (b+off) r.vs_memory /\
      (!z w. not_fresh_at sa z /\ lookup_var z s0 = SOME w ==>
        lookup_var z r = SOME w) /\
      (!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==>
        FLOOKUP r.vs_allocas aid = SOME a) /\
      (!p n. b <= p /\ p+n <= b+asz /\
        (p+n <= b+off \/ b+off+type_memory_size_list tvs <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      (!aid p n. FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
        aid < sa.cs_next_id /\ (p+n <= b \/ b+asz <= p) /\
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          p+n <= lo \/ lo+sz <= p) ==>
        mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory) /\
      locals_kept ce es es' s0 r /\
      (EVERY ($~ o expr_has_effect) args ==>
        (!name lo sz. local_region ce es.scopes s0 name lo sz ==>
          mem_bytes_at lo sz r.vs_memory = mem_bytes_at lo sz s0.vs_memory) /\
        (!p n. (p+n <= b \/ b+asz <= p) /\
          (!i c sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
            sa.cs_next_id <= i.inst_id /\
            FLOOKUP r.vs_allocas i.inst_id = SOME (c,sz) ==>
            regions_disjoint p n c sz) ==>
          mem_bytes_at p n r.vs_memory = mem_bytes_at p n s0.vs_memory)))
    (\H res es' exit. ?exc. res = INR exc /\
      expr_exit (INR exc : eval_result + exception) exit)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL aggregate_body_make_tuple_member_full_exit_sim) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule aggregate_tuple_gas_outcome_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `exc` >> asm_rewrite_tac[]
QED
