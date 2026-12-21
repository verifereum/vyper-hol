(* Classified memory reads and comparisons through the ordinary adapter. *)
Theory lowerDloadSafetyClassifiedReadCoverage
Ancestors
  lowerDloadClassifiedReadPointEffect lowerDloadSafetyOrdinaryCoverage
  lowerDloadOracleCallAssembly lowerDloadSafetyAssemblyPremises
  lowerDloadSafetyAmbient lowerDloadSafetyRelation lowerDloadSafetyKernel
  ptrDiscipline venomExecSemantics finite_map pred_set list words

Theorem ld_sync_classified_read_effect:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\ ptr_discipline F lo C vs0 /\
  mem_inv dload_headroom_ok C vs0 /\
  (MEM inst.inst_opcode [MLOAD;ILOAD] ==> ~in_revert_forward fn s) /\
  MEM inst.inst_opcode [MLOAD;ILOAD;LT;GT;EQ] /\
  step_inst fuel C' inst t = OK ts ==>
  ?ss H'. step_inst fuel C inst s = OK ss /\
    ld_vars P A (f with <|lf_src := ss; lf_tgt := ts; lf_H := H';
      lf_tv := (step_taint inst s ss tn).t_var|>) /\
    ld_memory lo A (step_taint inst s ss tn) ss ts /\
    ld_nonghost (step_taint inst s ss tn) ss ts /\
    step_prov (MAP (OPTION_MAP (ld_erase A)) f.lf_Q) (ld_erase A o_f f.lf_H)
      inst ss = ld_erase A o_f H' /\
    (!a. a IN FRANGE H' ==> a IN FDOM A) /\
    ss.vs_allocas = s.vs_allocas /\ ts.vs_allocas = t.vs_allocas /\
    ss.vs_alloca_next = s.vs_alloca_next /\ ts.vs_alloca_next = t.vs_alloca_next /\
    ss.vs_current_bb = s.vs_current_bb /\ ts.vs_current_bb = t.vs_current_bb /\
    ss.vs_prev_bb = s.vs_prev_bb /\ ts.vs_prev_bb = t.vs_prev_bb
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ld_sync_slots >> strip_tac >>
  drule ld_sync_maps >> strip_tac >>
  drule_all ld_sync_dyn_floor >> strip_tac >>
  `t.vs_alloca_next < dimword(:256)` by metis_tac[ld_sync_ambient_headroom] >>
  `!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz < dimword(:256)` by
    (drule ld_sync_active >> simp[Excl "MEM"] >> strip_tac >>
     metis_tac[ld_alloc_target_no_wrap, HD]) >>
  `!a b c n. FLOOKUP A a = SOME (b,c,n) ==> b+n <= dyn_floor C vs0` by metis_tac[] >>
  `access_ok lo G fn inst s /\ taint_ok fn tn inst s` by
    metis_tac[ld_sync_access_ok, ld_sync_taint_ok] >>
  drule_all ld_sync_classified_read_effect_at >> simp[]
QED
