Theory concretizeLayoutLocalCompare
Ancestors concretizeLayoutCutSafe concretizeLayoutPointerRanges frameRelocationCompareAccess
  frameRelocationCompareSteps frameActivationSeparation frameResolvedTrace
  frameActivationLifetime frameActivationCache frameJointTransition finite_map list
  frameActivationLookup frameRawEndpoints concretizeLayoutPositions
  concretizeLayoutLocalAffine frameRelocationCleanOperands frameRelocationScalarSteps
  frameRelocationEnvironment concretizeLayoutReaderContext frameRelocationReachableSupport
  frameRelocationBinding frameJointDemand frameJointTrace frameJointTaint
  frameOriginReachable frameOriginHistory frameRelocationLocal frameRelocationDemand
  frameRelocationGuardedValues frameOriginUpdates venomExecSemantics venomState
  venomInst ptrDiscipline frameRelocationOpaque pointerConfinedDefs memLocDefs
  codegenRel frameRelocationCleanValueSteps concretizePtrStageBounds

Theorem resolved_positive_site_tokens[local]:
  joint_config_reachable vs0 C
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  vs0.vs_allocas = FEMPTY /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  FLOOKUP rv u = SOME ((tu,au),(b,sz)) /\
  FLOOKUP rv w = SOME ((tw,aw),(b,sz)) /\ 0 < sz ==>
  (tu,au) = (tw,aw)
Proof
  strip_tac >>
  `?ku owneru. ku < LENGTH (birth::ids) /\ EL ku (birth::ids) = tu /\
    activation_cache (JointConfig stk PG G tn fn inst s oms om hs h)
      (LENGTH stk-ku) owneru au (b,sz)` by metis_tac[resolved_current_owner] >>
  `?kw ownerw. kw < LENGTH (birth::ids) /\ EL kw (birth::ids) = tw /\
    activation_cache (JointConfig stk PG G tn fn inst s oms om hs h)
      (LENGTH stk-kw) ownerw aw (b,sz)` by metis_tac[resolved_current_owner] >>
  `LENGTH stk-ku = LENGTH stk-kw /\ owneru = ownerw /\ au = aw` by
    (`b <= b /\ b < b+sz` by decide_tac >>
     metis_tac[joint_activation_cache_byte_unique]) >>
  `LENGTH ids = LENGTH stk` by fs[lifetime_ok_def, activation_depth_def] >>
  `ku = kw` by (fs[] >> decide_tac) >> gvs[]
QED

Triviality layout_decode_relocation_values:
  (!v e. FLOOKUP rv v = SOME e ==> FLOOKUP G v = SOME (SND e)) /\
  local_rel (\u. F) (guarded_ptr (retpc_var fn) position rv)
    (guarded_bytes (retpc_var fn) rv tn) R Obs s t ==>
  !v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v t =
      OPTION_MAP (reloc_var_val G (\u. case FLOOKUP rv u of
        NONE => FST (THE (FLOOKUP G u))
      | SOME p => position (FST p)) v) (lookup_var v s)
Proof
  rpt strip_tac >>
  `variable_domains s t` by metis_tac[local_rel_domains] >>
  Cases_on `lookup_var v s`
  >- (fs[frameRelocationValuesTheory.variable_domains_def] >> metis_tac[]) >>
  rename1 `lookup_var v s = SOME x` >>
  Cases_on `lookup_var v t`
  >- (qpat_assum `variable_domains _ _`
        (qspec_then `v` mp_tac o REWRITE_RULE [frameRelocationValuesTheory.variable_domains_def]) >>
      simp[]) >>
  rename1 `lookup_var v t = SOME y` >>
  Cases_on `FLOOKUP rv v`
  >- (`guarded_bytes (retpc_var fn) rv tn v x y` by metis_tac[local_rel_bytes] >>
      `x = y` by metis_tac[guarded_bytes_def, frameRelocationGhostCopyTheory.copy_bytes_def,word_agree_except_empty] >>
      Cases_on `FLOOKUP G v` >- simp[reloc_var_val_def] >>
      rename1 `FLOOKUP G v = SOME site` >> PairCases_on `site` >>
      asm_simp_tac std_ss [reloc_var_val_def, wordsTheory.WORD_ADD_SUB,
        optionTheory.OPTION_MAP_DEF, optionTheory.option_case_def, optionTheory.THE_DEF,
        optionTheory.SOME_11, pairTheory.pair_case_def, pairTheory.FST]) >>
  rename1 `FLOOKUP rv v = SOME p` >> PairCases_on `p` >>
  `FLOOKUP G v = SOME (p1,p2)` by (first_x_assum (qspecl_then [`v`, `(p0,p1,p2)`] mp_tac) >> simp[]) >>
  `guarded_ptr (retpc_var fn) (position) rv v x y` by
    (metis_tac[local_rel_pointer]) >>
  `x - n2w p1 = y - n2w (position p0)` by
    (qpat_x_assum `guarded_ptr _ _ _ _ _ _` mp_tac >>
     asm_simp_tac std_ss [guarded_ptr_def, frameRelocationGhostCopyTheory.copy_ptr_def] >>
     disch_then (qspecl_then [`p0`, `p1`, `p2`] mp_tac) >> asm_rewrite_tac[]) >>
  asm_simp_tac std_ss [reloc_var_val_def, optionTheory.OPTION_MAP_DEF,
    optionTheory.option_case_def, optionTheory.SOME_11, pairTheory.pair_case_def, pairTheory.FST,
    wordsTheory.WORD_ADD_SUB_SYM, wordsTheory.WORD_SUB_ADD]
QED

Triviality layout_decode_relocation_bound:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
  vs0.vs_allocas = FEMPTY /\ max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  joint_config_reachable vs0 C (JointConfig stk PG G tn fn inst s oms om hs h) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  FLOOKUP rv v = SOME ((token,aid),(b,sz)) ==>
  activation_lookup (0:num) (concretize_positions C') (birth::ids) (fn::MAP (\f. f.cf_fn) stk)
    (token,aid) + sz < 2 ** 254
Proof
  strip_tac >>
  drule_all (Q.ISPECL [`concretize_positions C'`, `0:num`]
    (Q.GENL [`positions`, `default`] resolved_activation_lookup)) >>
  disch_then (qspec_then `C'` strip_assume_tac) >>
  drule_all concretizeAnalysisRuntimeItemsTheory.activation_cache_source_static_item_static >>
  strip_tac >>
  `MEM owner C.ctx_functions` by metis_tac[concretizeAnalysisRuntimeItemsTheory.activation_cache_source_owner] >>
  drule_all concretize_positions_static_item >> strip_tac >>
  `?g. MEM g C'.ctx_functions /\
     MEM (Allocation aid,concretize_positions C' owner aid,sz) g.fn_mems_used` by
    (fs[concretizeLayoutMetadataScheduleTheory.canonical_metadata_def] >>
     metis_tac[venomInstTheory.lookup_function_MEM, venomInstTheory.FIND_MEM]) >>
  drule_all ptr_stage_mems_endpoint_bound >> strip_tac >>
  fs[] >> decide_tac
QED

Triviality layout_decode_relocation_same_site:
  vs0.vs_allocas = FEMPTY /\
  joint_config_reachable vs0 C (JointConfig stk PG G tn fn inst s oms om hs h) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  (!v e. FLOOKUP rv v = SOME e ==> FLOOKUP G v = SOME (SND e)) /\
  (!u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\
      0 < sz /\ FLOOKUP rv v = NONE ==> FLOOKUP rv u = NONE) ==>
  !u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\ 0 < sz ==>
    (case FLOOKUP rv u of NONE => b | SOME p => position (FST p)) =
    (case FLOOKUP rv v of NONE => b | SOME p => position (FST p))
Proof
  rpt strip_tac >>
  Cases_on `FLOOKUP rv u`
  >- (`FLOOKUP rv v = NONE` by metis_tac[] >> simp[]) >>
  Cases_on `FLOOKUP rv v` >- metis_tac[optionTheory.NOT_SOME_NONE] >>
  rename1 `FLOOKUP rv u = SOME pu` >> rename1 `FLOOKUP rv v = SOME pv` >>
  PairCases_on `pu` >> PairCases_on `pv` >>
  `pu2 = b /\ pu3 = sz /\ pv2 = b /\ pv3 = sz` by
    metis_tac[pairTheory.SND, pairTheory.PAIR_EQ, optionTheory.SOME_11] >>
  `(pu0,pu1) = (pv0,pv1)` by
    (irule resolved_positive_site_tokens >>
     rpt (goal_assum (drule_at Any)) >> qexists_tac `u` >> fs[]) >>
  simp[]
QED

Triviality layout_decode_relocation_untracked:
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  ((!k aid b sz.
      k < LENGTH ((fn,s.vs_allocas)::MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk) /\
      FLOOKUP (SND (EL k ((fn,s.vs_allocas)::
        MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk))) aid = SOME (b,sz) ==>
      b + sz <= w2n s.vs_initial_fmp) \/ SND o_f rv = G) ==>
  !u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\
      0 < sz /\ FLOOKUP rv v = NONE ==> FLOOKUP rv u = NONE
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule resolved_config_current >> simp[] >> strip_tac >>
  drule resolved_frame_erasure >> strip_tac >>
  rpt gen_tac >> strip_tac >> Cases_on `FLOOKUP rv u` >> simp[] >>
  Cases_on `SND o_f rv = G`
  >- (`FLOOKUP (SND o_f rv) v = FLOOKUP G v` by simp[] >>
      gvs[FLOOKUP_o_f]) >>
  qpat_x_assum `(!k aid b sz. _) \/ _` strip_assume_tac >> gvs[] >>
  rename1 `FLOOKUP rv u = SOME p` >> PairCases_on `p` >>
  `p2 = b /\ p3 = sz` by metis_tac[pairTheory.SND, pairTheory.PAIR_EQ, optionTheory.SOME_11] >>
  `resolved_live (birth::ids)
     ((fn,s.vs_allocas)::MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk)
     ((p0,p1),(b,sz))` by (fs[resolved_frame_ok_def] >> metis_tac[]) >>
  `b + sz <= w2n s.vs_initial_fmp` by
    (qpat_x_assum `resolved_live _ _ _` (strip_assume_tac o REWRITE_RULE [resolved_live_def]) >>
     qpat_assum `!k aid b sz. _ ==> _` (qspecl_then [`k`, `p1`, `b`, `sz`] mp_tac) >> fs[]) >>
  `w2n s.vs_initial_fmp <= b` by metis_tac[pairTheory.FST] >> decide_tac
QED

Triviality layout_decode_move_has_headroom:
  (!v b sz e. FLOOKUP G v = SOME (b,sz) /\ FLOOKUP (rv : string |-> (num # num) # num # num) v = SOME e ==>
     position (FST e) + sz < 2 ** 254) ==>
  !v b sz. FLOOKUP G v = SOME (b,sz) ==>
    ((case FLOOKUP rv v of NONE => b | SOME e => position (FST e)) = b \/
     (case FLOOKUP rv v of NONE => b | SOME e => position (FST e)) + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==>
     (case FLOOKUP rv v of NONE => b | SOME e => position (FST e)) + sz < 2 ** 254)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `FLOOKUP rv v`
  >- asm_simp_tac std_ss [optionTheory.option_case_def] >>
  rename1 `FLOOKUP rv v = SOME e` >>
  `position (FST e) + sz < 2 ** 254` by metis_tac[] >>
  `position (FST e) + sz < dimword (:256)` by
    (`2 ** 254 < dimword (:256)` by simp[wordsTheory.dimword_def] >>
     irule arithmeticTheory.LESS_TRANS >> qexists_tac `2 ** 254` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  asm_simp_tac std_ss [optionTheory.option_case_def] >>
  disch_tac >> qpat_assum `position _ + sz < 2 ** 254`
    (ACCEPT_TAC o CONV_RULE (RAND_CONV numLib.REDUCE_CONV))
QED

Theorem layout_decode_relocation:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
  vs0.vs_allocas = FEMPTY /\ max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  joint_config_reachable vs0 C (JointConfig stk PG G tn fn inst s oms om hs h) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  ((!k aid b sz.
      k < LENGTH ((fn,s.vs_allocas)::MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk) /\
      FLOOKUP (SND (EL k ((fn,s.vs_allocas)::
        MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk))) aid = SOME (b,sz) ==>
      b + sz <= w2n s.vs_initial_fmp) \/ SND o_f rv = G) /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn) R Obs s t ==>
  ?move.
    (!v b sz. FLOOKUP G v = SOME (b,sz) ==>
      (move v = b \/ move v + sz < dimword (:256)) /\
      (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
    (!u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\
      0 < sz ==> move u = move v) /\
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
      lookup_var v t = OPTION_MAP (reloc_var_val G move v) (lookup_var v s)) /\
    (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!u. ~retpc_var fn u /\ IS_SOME (lookup_var u s) ==> IS_SOME (lookup_var u t)` by
    (`variable_domains s t` by metis_tac[local_rel_domains] >>
     gen_tac >>
     qpat_assum `variable_domains _ _`
       (qspec_then `u` mp_tac o REWRITE_RULE [frameRelocationValuesTheory.variable_domains_def]) >>
     PURE_REWRITE_TAC [optionTheory.IS_SOME_EQ_NOT_NONE] >> tautLib.TAUT_TAC) >>
  drule resolved_config_current >> simp[] >> strip_tac >>
  drule resolved_frame_erasure >> strip_tac >>
  mp_tac (SPEC_ALL layout_decode_relocation_untracked) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qexists_tac `\v. case FLOOKUP rv v of
    NONE => FST (THE (FLOOKUP G v))
  | SOME p => activation_lookup (0:num) (concretize_positions C') (birth::ids) (fn::MAP (\f. f.cf_fn) stk) (FST p)` >>
  PURE_REWRITE_TAC [BETA_THM] >> rpt conj_tac
  >- (
      mp_tac (Q.INST [`position` |-> `activation_lookup (0:num) (concretize_positions C')
              (birth::ids) (fn::MAP (\f. f.cf_fn) stk)`]
            (SPEC_ALL layout_decode_move_has_headroom)) >>
      impl_tac
      >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
          `SND e = (b,sz)` by metis_tac[optionTheory.SOME_11] >>
          `FLOOKUP rv v = SOME (FST e,b,sz)` by metis_tac[pairTheory.PAIR] >>
          mp_tac (PURE_REWRITE_RULE [pairTheory.PAIR]
            (Q.INST [`token` |-> `FST (FST (e : (num # num) # num # num))`,
              `aid` |-> `SND (FST (e : (num # num) # num # num))`,
              `b` |-> `b:num`, `sz` |-> `sz:num`] (SPEC_ALL layout_decode_relocation_bound))) >>
          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then ACCEPT_TAC) >>
      asm_simp_tac std_ss [optionTheory.option_case_def, optionTheory.THE_DEF,
        pairTheory.FST] >> simp[])
  >- (rpt gen_tac >> strip_tac >> simp[] >>
      mp_tac (Q.INST [`position` |-> `activation_lookup (0:num) (concretize_positions C')
          (birth::ids) (fn::MAP (\f. f.cf_fn) stk)`]
        (SPEC_ALL layout_decode_relocation_same_site)) >> simp[] >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`u`, `v`, `b`, `sz`] mp_tac) >> simp[])
  >- (qpat_assum `!u e. FLOOKUP rv u = SOME e ==> FLOOKUP G u = SOME (SND e)`
        (fn erasure => qpat_assum `local_rel _ _ _ _ _ _ _`
          (fn rel => ACCEPT_TAC (MATCH_MP layout_decode_relocation_values (CONJ erasure rel)))))
  >> simp[]
QED

Theorem concretize_comparison_geometry_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\ s.vs_alloca_next < dimword (:256) /\
  vs0.vs_allocas = FEMPTY /\
  joint_config_reachable vs0 C
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  ((!k aid b sz.
      k < LENGTH ((fn,s.vs_allocas)::MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk) /\
      FLOOKUP (SND (EL k ((fn,s.vs_allocas)::
        MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk))) aid = SOME (b,sz) ==>
      b + sz <= w2n s.vs_initial_fmp) \/
   SND o_f rv = G) /\
  access_ok lo G fn inst s /\
  (inst.inst_opcode = EQ \/ inst.inst_opcode = LT \/ inst.inst_opcode = GT) /\
  inst.inst_operands = [Var u; Var w] /\
  (FLOOKUP rv u <> NONE \/ FLOOKUP rv w <> NONE) ==>
  ?token aid b sz x z.
    FLOOKUP rv u = SOME ((token,aid),(b,sz)) /\
    FLOOKUP rv w = SOME ((token,aid),(b,sz)) /\
    lookup_var u s = SOME x /\ lookup_var w s = SOME z /\
    b <= w2n x /\ w2n x <= b+sz /\
    b <= w2n z /\ w2n z <= b+sz /\
    b+sz < dimword (:256) /\
    activation_lookup (0:num) (concretize_positions C') (birth::ids)
      (fn::MAP (\f. f.cf_fn) stk) (token,aid) + sz < dimword (:256)
Proof
  strip_tac >> (
  drule resolved_config_current >> simp[] >> strip_tac >>
  drule resolved_compare_access >> disch_then drule >>
  disch_then (qspecl_then [`w`, `u`] mp_tac) >>
  (impl_tac >- (fs[] >> metis_tac[])) >> strip_tac >>
  PairCases_on `tu` >> PairCases_on `tw` >>
  `?d owner.
    activation_cache (JointConfig stk PG G tn fn inst s oms om hs h)
      d owner tu1 (b,sz) /\
    activation_lookup (0:num) (concretize_positions C') (birth::ids)
      (fn::MAP (\f. f.cf_fn) stk) (tu0,tu1) = concretize_positions C' owner tu1` by
    metis_tac[resolved_activation_lookup] >>
  `((tu0,tu1):num # num) = (tw0,tw1)` by
    (irule resolved_positive_site_tokens >> goal_assum (drule_at Any) >>
     simp[] >> metis_tac[]) >> gvs[] >>
  `b+sz < dimword (:256)` by
    (drule_all joint_activation_cache_strict_frontier >> simp[]) >>
  drule_all concretize_positions_activation_numeric_static >> strip_tac >>
  simp[arithmeticTheory.ADD_COMM])
QED

Theorem concretize_comparison_geometry:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\ s.vs_alloca_next < dimword (:256) /\
  vs0.vs_allocas = FEMPTY /\
  joint_config_reachable vs0 C
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  ((!k aid b sz.
      k < LENGTH ((fn,s.vs_allocas)::MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk) /\
      FLOOKUP (SND (EL k ((fn,s.vs_allocas)::
        MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk))) aid = SOME (b,sz) ==>
      b + sz <= w2n s.vs_initial_fmp) \/
   SND o_f rv = G) /\
  access_ok lo G fn inst s /\
  (inst.inst_opcode = EQ \/ inst.inst_opcode = LT \/ inst.inst_opcode = GT) /\
  inst.inst_operands = [Var u; Var w] /\
  (FLOOKUP rv u <> NONE \/ FLOOKUP rv w <> NONE) ==>
  ?token aid b sz x z.
    FLOOKUP rv u = SOME ((token,aid),(b,sz)) /\
    FLOOKUP rv w = SOME ((token,aid),(b,sz)) /\
    lookup_var u s = SOME x /\ lookup_var w s = SOME z /\
    b <= w2n x /\ w2n x <= b+sz /\
    b <= w2n z /\ w2n z <= b+sz /\
    b+sz < dimword (:256) /\
    activation_lookup (0:num) (concretize_positions C') (birth::ids)
      (fn::MAP (\f. f.cf_fn) stk) (token,aid) + sz < dimword (:256)
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL concretize_comparison_geometry_headroom_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED

Theorem disciplined_compare_vars[local]:
  fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  (inst.inst_opcode = EQ \/ inst.inst_opcode = LT \/ inst.inst_opcode = GT) /\
  MEM (Var w) inst.inst_operands /\ w IN fn_pv P fn ==>
  ?u v. inst.inst_operands = [Var u; Var v]
Proof
  strip_tac >> (
  `ptr_use_ok P (fn_pv P fn) inst` by
    (irule (cj 8 ptrDisciplineTheory.fn_ptr_ok_non_setfmp) >> simp[] >> CCONTR_TAC >> fs[MEM]) >>
  qpat_x_assum `ptr_use_ok _ _ _` mp_tac >>
  simp[ptr_use_ok_def] >> strip_tac >>
  first_x_assum (qspec_then `w` mp_tac) >>
  gvs[is_pointer_preserving_op_def, mem_write_ops_def, mem_read_ops_def] >>
  metis_tac[])
QED

Theorem concretize_compare_local_complete_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe Dc lo ncut vs0 C q /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  joint_trace vs0 C q0 es qs q /\ c < LENGTH es /\
  EL c (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  EL c es = SOME (OriginOrdinary fuel post) /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  (~ctx_has_dalloca C ==> SND o_f rv = G) /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  (inst.inst_opcode = EQ \/ inst.inst_opcode = LT \/ inst.inst_opcode = GT) /\
  inst.inst_outputs = [v] /\ step_inst_base inst s = OK post /\
  relocation_env s t /\ relocation_reader_context s t /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c)
    (\s t. dead_result_rel D (Halt s) (Halt t)) s t /\
  relocation_taint_le
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c) tn un ==>
  ?tpost. step_inst_base inst t = OK tpost /\
    local_rel (\u. F)
      (guarded_ptr (retpc_var fn)
        (activation_lookup (0:num) (concretize_positions C')
          (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) (origin_set rv [v] NONE))
      (guarded_bytes (retpc_var fn) (origin_set rv [v] NONE)
        (step_taint inst s post tn))
      (joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC c))
      (\s t. dead_result_rel D (Halt s) (Halt t)) post tpost /\
    step_prov PG (SND o_f rv) inst post = SND o_f (origin_set rv [v] NONE) /\
    relocation_taint_le
      (joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC c))
      (step_taint inst s post tn) (step_taint inst t tpost un) /\
    relocation_env post tpost /\ relocation_reader_context post tpost
Proof
  strip_tac >> (
  `scalar_binary_opcode inst.inst_opcode` by simp[scalar_binary_opcode_def] >>
  `joint_config_reachable vs0 C
    (JointConfig stk PG G tn fn inst s oms om hs h)` by
    (drule_all joint_trace_edge_at >> strip_tac >> gvs[]) >>
  `frame_reachable vs0 C stk PG G tn fn inst s` by
    (fs[joint_config_reachable_def] >>
     metis_tac[joint_origin_history_erasure, origin_frame_erasure]) >>
  `taint_ok fn tn inst s /\ access_ok lo G fn inst s` by
    (drule_all_then strip_assume_tac layout_cut_safe_ptr_edge >> simp[]) >>
  `c <= LENGTH es` by decide_tac >>
  `gas_cut ncut vs0 s` by metis_tac[layout_cut_safe_frame] >>
  `ptr_discipline_upto lo ncut C vs0` by fs[layout_cut_safe_def] >>
  Q.SUBGOAL_THEN `(!k aid b sz.
      k < LENGTH ((fn,s.vs_allocas)::MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk) /\
      FLOOKUP (SND (EL k ((fn,s.vs_allocas)::
        MAP (\f. (f.cf_fn,f.cf_state.vs_allocas)) stk))) aid = SOME (b,sz) ==>
      b + sz <= w2n s.vs_initial_fmp) \/
   SND o_f rv = G` assume_tac
  >- (Cases_on `ctx_has_dalloca C`
      >- (disj1_tac >> rpt strip_tac >> irule frameAllocationOwnershipTheory.frame_reachable_caches_below_upto >> metis_tac[]) >>
      fs[]) >>
  `!u. FLOOKUP rv u <> NONE ==> u IN fn_pv P fn` by
    (drule resolved_config_current >> simp[] >> strip_tac >>
     rpt strip_tac >> irule reachable_resolved_support >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> metis_tac[]) >>
  `?a b z. inst.inst_operands = [a;b] /\ post = update_var v z s` by
    (drule_all scalar_binary_dispatch >> strip_tac >>
     `exec_pure2 f inst s = OK post` by metis_tac[] >>
     gvs[exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  `!w. MEM (Var w) inst.inst_operands ==> ~retpc_var fn w` by
    (rpt strip_tac >> drule_all disciplined_retpc_operand_use >> gvs[]) >>
  `!s t x y. dead_result_rel D (Halt s) (Halt t) ==>
     dead_result_rel D (Halt (update_var v x s)) (Halt (update_var v y t))` by
    simp[dead_result_rel_def, update_var_def] >>
  `?tpost. step_inst_base inst t = OK tpost /\
    local_rel (\u. F)
      (guarded_ptr (retpc_var fn)
        (activation_lookup (0:num) (concretize_positions C')
          (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) (origin_set rv [v] NONE))
      (guarded_bytes (retpc_var fn) (origin_set rv [v] NONE)
        (step_taint inst s post tn))
      (joint_relocation_demand lo (concretize_positions C') q0 es qs c)
      (\s t. dead_result_rel D (Halt s) (Halt t)) post tpost` by
    (Cases_on `!w. MEM (Var w) inst.inst_operands ==> FLOOKUP rv w = NONE`
     >- (
  `!w. MEM (Var w) inst.inst_operands ==> clean_scalar (retpc_var fn) rv tn w` by
    (rpt strip_tac >>
     `~MEM inst.inst_opcode [ASSIGN; PHI; RET; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by simp[] >>
     `FLOOKUP rv w = NONE` by metis_tac[] >>
     drule_all disciplined_clean_scalar >> simp[]) >>
  drule_at (Pat `local_rel _ _ _ _ _ _ _`) guarded_scalar_binary_step >>
  disch_then (drule_at (Pat `step_inst_base _ _ = OK _`)) >> simp[] >>
  disch_then (qspec_then `PG` mp_tac) >>
  (impl_tac >- (simp[relocation_env_def, dead_result_rel_def, update_var_def] >>
     fs[relocation_env_def] >> rpt strip_tac >>
     qpat_x_assum `!w. MEM (Var w) _ ==> clean_scalar _ _ _ _` irule >> simp[])) >>
  strip_tac >> goal_assum (drule_at Any) >> simp[])
     >> (
  `?w. MEM (Var w) inst.inst_operands /\ FLOOKUP rv w <> NONE` by metis_tac[] >>
  `w IN fn_pv P fn` by metis_tac[] >>
  `?u k. inst.inst_operands = [Var u; Var k]` by
    (irule disciplined_compare_vars >> simp[] >>
     qexistsl_tac [`P`, `fn`, `w`] >> gvs[]) >>
  `FLOOKUP rv u <> NONE \/ FLOOKUP rv k <> NONE` by (fs[] >> metis_tac[]) >>
  `c <= LENGTH es` by simp[] >>
  `s.vs_alloca_next < dimword (:256)` by
    (drule_all layout_cut_safe_frontier >> simp[]) >>
  drule_at (Pat `ctx_pass_stage _ _ _ _ _`) concretize_comparison_geometry_headroom_static >>
  disch_then (drule_at (Pat `resolved_config_ok _ _ _`)) >>
  disch_then (drule_at (Pat `lifetime_ok _ _ _`)) >>
  disch_then (qspecl_then [`k`, `vs0`, `u`, `lo`]
    (drule_at (Pat `_ \/ SND o_f _ = _`))) >>
  disch_then (qspecl_then [`vs0`, `u`, `lo`, `k`] mp_tac) >>
  impl_tac >- fs[] >> strip_tac >>
  drule_at (Pat `local_rel _ _ _ _ _ _ _`) guarded_pointer_compare_step >>
  disch_then (drule_at (Pat `step_inst_base _ _ = OK _`)) >>
  simp[] >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  goal_assum (drule_at Any) >> simp[])) >>
  `!a b. joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC c) a b ==>
         joint_relocation_demand lo (concretize_positions C') q0 es qs c a b` by
    (rpt strip_tac >> irule joint_relocation_demand_retained >>
     goal_assum (drule_at Any) >>
     simp[joint_writes_def, step_writes_def, source_memory_write_ranges_def,
          range_bytes_def] >> metis_tac[]) >>
  `?y. tpost = update_var v y t` by
    (drule scalar_binary_dispatch >> strip_tac >>
     `exec_pure2 f inst t = OK tpost` by metis_tac[] >>
     gvs[exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  `step_taint inst s post tn = tn with t_var := tn.t_var |+ (v,{})` by
    (gvs[] >> irule scalar_binary_taint >> simp[]) >>
  `step_taint inst t tpost un = un with t_var := un.t_var |+ (v,{})` by
    (gvs[] >> irule scalar_binary_taint >> simp[]) >>
  `step_prov PG (SND o_f rv) inst post = SND o_f (origin_set rv [v] NONE)` by
    (irule compare_prov_erasure >> simp[]) >>
  qexists_tac `tpost` >> gvs[] >>
  rpt conj_tac >>
  FIRST [
    irule relocation_env_update_var >> simp[] >> NO_TAC,
    irule relocation_reader_context_update_var >> simp[] >> NO_TAC,
    irule relocation_clean_write_taint >> goal_assum (drule_at Any) >> simp[] >> NO_TAC,
    fs[local_rel_def] >> irule demand_agree_restrict >> goal_assum (drule_at Any) >>
      simp[] >> NO_TAC])
QED

Theorem concretize_compare_local_complete:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe Dc lo ncut vs0 C q /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  joint_trace vs0 C q0 es qs q /\ c < LENGTH es /\
  EL c (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  EL c es = SOME (OriginOrdinary fuel post) /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  (~ctx_has_dalloca C ==> SND o_f rv = G) /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  (inst.inst_opcode = EQ \/ inst.inst_opcode = LT \/ inst.inst_opcode = GT) /\
  inst.inst_outputs = [v] /\ step_inst_base inst s = OK post /\
  relocation_env s t /\ relocation_reader_context s t /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c)
    (\s t. dead_result_rel D (Halt s) (Halt t)) s t /\
  relocation_taint_le
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c) tn un ==>
  ?tpost. step_inst_base inst t = OK tpost /\
    local_rel (\u. F)
      (guarded_ptr (retpc_var fn)
        (activation_lookup (0:num) (concretize_positions C')
          (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) (origin_set rv [v] NONE))
      (guarded_bytes (retpc_var fn) (origin_set rv [v] NONE)
        (step_taint inst s post tn))
      (joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC c))
      (\s t. dead_result_rel D (Halt s) (Halt t)) post tpost /\
    step_prov PG (SND o_f rv) inst post = SND o_f (origin_set rv [v] NONE) /\
    relocation_taint_le
      (joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC c))
      (step_taint inst s post tn) (step_taint inst t tpost un) /\
    relocation_env post tpost /\ relocation_reader_context post tpost
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL concretize_compare_local_complete_headroom_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED

val _ = export_theory();
