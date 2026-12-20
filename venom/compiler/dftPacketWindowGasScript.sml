Theory dftPacketWindowGas
Ancestors
  dftFinitePacket dftContractGas dftPacketKeyMap dftPacketWindowTrace
  dftPacketNativeContinuation dftGasFromListTraceDefs dftGasFromListTraceNames
  dftStructural dftShape frameJointTransition venomExecProofs venomInst venomState
  finite_map pred_set option pair list rich_list arithmetic

Triviality window_member:
  MEM i (FST (SPLITP P (DROP pos ys))) ==> MEM i (DROP pos ys)
Proof
  Cases_on ‘SPLITP P (DROP pos ys)’ >> simp[] >>
  drule SPLITP_JOIN >> metis_tac[MEM_APPEND]
QED

Triviality trace_suffix_key_fresh:
  R = trace_blocks [] 0 N C8 root_tf root_entry /\
  EVERY (λf. EVERY (λbb. ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions))
    f.fn_blocks) C8.ctx_functions /\
  EVERY (λbb. ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions)) root_tf.fn_blocks /\
  j < LENGTH R /\ EL j R = ((p,d,inst.inst_id),fn,inst,s) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bt /\
  ALL_DISTINCT (MAP (λi. i.inst_id) bt.bb_instructions) /\
  MEM i (DROP s.vs_inst_idx bt.bb_instructions) ==>
  ~MEM (p,d,i.inst_id) (MAP FST (trace_gas (TAKE j R)))
Proof
  rpt strip_tac >>
  drule_then (strip_assume_tac o REWRITE_RULE [MEM_MAP, MEM_EL]) trace_gas_name_mem >>
  rename1 ‘v = EL k (TAKE j R)’ >>
  ‘LENGTH (TAKE j R) = j’ by (irule LENGTH_TAKE >> decide_tac) >>
  ‘k < j’ by (fs[LENGTH_TAKE] >> decide_tac) >>
  PairCases_on ‘v’ >> gvs[EL_TAKE] >>
  ‘k < LENGTH (trace_blocks [] 0 N C8 root_tf root_entry)’ by decide_tac >>
  qpat_x_assum ‘((p,d,i.inst_id),v3,v4,v5) = EL k _’ (assume_tac o SYM) >>
  ‘fn = v3 /\ s.vs_current_bb = v5.vs_current_bb /\ v5.vs_inst_idx < s.vs_inst_idx’ by
    (mp_tac (cj 3 trace_visit_cursor_order) >>
     disch_then (qspecl_then [‘[]’,‘0’,‘N’,‘C8’,‘root_tf’,‘root_entry’] mp_tac) >>
     simp[] >> disch_then (qspecl_then [‘k’,‘j’] mp_tac) >>
     asm_simp_tac bool_ss [pair_case_def, FST, SND] >> simp[] >> metis_tac[]) >>
  ‘?bt'. lookup_block v5.vs_current_bb v3.fn_blocks = SOME bt' /\
     get_instruction bt' v5.vs_inst_idx = SOME v4 /\ i.inst_id = v4.inst_id’ by
    (mp_tac (Q.SPECL [‘[]’,‘0’,‘N’,‘C8’,‘root_tf’,‘root_entry’,
       ‘k’,‘p’,‘d’,‘i.inst_id’,‘v3’,‘v4’,‘v5’] native_trace_blocks_continuation) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum ‘MEM i (DROP _ _)’ (strip_assume_tac o REWRITE_RULE [MEM_DROP]) >>
  gvs[get_instruction_def] >>
  qpat_x_assum ‘ALL_DISTINCT (MAP _ bt.bb_instructions)’
    (mp_tac o Q.SPECL [‘v5.vs_inst_idx’, ‘m + s.vs_inst_idx’] o
     ONCE_REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
  ‘v5.vs_inst_idx < LENGTH bt.bb_instructions’ by decide_tac >>
  simp[EL_MAP] >> decide_tac
QED

Triviality window_row_keys:
  LIST_REL (λq y. q < LENGTH xs /\ y.inst_id = (EL q xs).inst_id /\
      from_block [EL q xs] y) sched ys /\
  LENGTH ms = LENGTH xs /\ LIST_REL (λm keys. LENGTH m = LENGTH keys) ms ks /\
  (!q. q < LENGTH xs /\ (EL q xs).inst_opcode = GAS ==>
        EL q ms = [ALOOKUP obs (p,d,(EL q xs).inst_id)] /\
        EL q ks = [(p,d,(EL q xs).inst_id)]) /\
  MEM i ys /\ i.inst_opcode = GAS ==>
  MEM ((p,d,i.inst_id),ALOOKUP obs (p,d,i.inst_id)) (ZIP (FLAT ks,FLAT ms))
Proof
  strip_tac >>
  qpat_x_assum ‘MEM i ys’ (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum ‘LIST_REL _ sched ys’
    (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  qpat_x_assum ‘!n. n < LENGTH sched ==> _’ (qspec_then ‘n’ mp_tac) >>
  simp[] >> strip_tac >>
  ‘(EL (EL n sched) xs).inst_opcode = GAS’ by
    (qpat_x_assum ‘from_block _ _’ mp_tac >>
     simp[dftStructuralTheory.from_block_def] >> rw[] >> gvs[] >>
     drule dftShapeTheory.flip_operands_special_opcode >> simp[]) >>
  qpat_x_assum ‘!q. _ /\ _ ==> EL q ms = _ /\ _’ drule_all >> strip_tac >>
  irule dft_packet_row_pair >> simp[] >> qexists_tac ‘EL n sched’ >>
  simp[LIST_REL_EL_EQN]
QED

Triviality window_keys_distinct:
  !win. ALL_DISTINCT (MAP (λi. i.inst_id) win) ==>
    ALL_DISTINCT (MAP (λi. (p,d,i.inst_id)) (FILTER P win))
Proof
  Induct >> simp[] >> gen_tac >> Cases_on ‘P h’ >>
  simp[MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem packet_window_gas_keys:
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,body_entry,pos,OK s,F,NONE) /\
  keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
  wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS)
            (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) ==>
  ALL_DISTINCT wkeys /\ EVERY (\key. ~MEM key (MAP FST obs)) wkeys /\
  (IS_SOME body_entry ==>
     wkeys = MAP (\i. (p,d,i.inst_id))
           (FILTER (\i. i.inst_opcode = GAS)
             (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys)))))
Proof
  strip_tac >>
  drule dft_packet_retained_pair_root >>
  disch_then (qspecl_then [
    ‘λa. FLAT (MAP (λe. FLAT (THE (FLOOKUP ms_tab (a,e))))
      (FST (SND (SND (SND (SND (THE (FLOOKUP acts a))))))))’,
    ‘λa. FLAT (MAP (λe. FLAT (THE (FLOOKUP ks_tab (a,e))))
      (FST (SND (SND (SND (SND (THE (FLOOKUP acts a))))))))’] mp_tac) >>
  simp[] >> disch_tac >>
  qhdtm_x_assum ‘dft_focus_packet_rel’
    (strip_assume_tac o REWRITE_RULE [dft_focus_packet_rel_def]) >>
  qpat_x_assum ‘JointConfig _ _ _ _ _ _ _ _ _ _ _ = _’
    (fn th => map_every (SUBST_ALL_TAC o SYM)
      (CONJUNCTS (PURE_REWRITE_RULE [joint_config_11] th))) >>
  qpat_x_assum ‘(j,obs) = _’
    (fn th => map_every (SUBST_ALL_TAC o SYM)
      (CONJUNCTS (PURE_REWRITE_RULE [PAIR_EQ] th))) >>
  qpat_x_assum ‘FLOOKUP blocks (p,d) = SOME (bb,bt,ps,xs,ys,_,_,_,_,pos,_,_,_)’
    (fn th => qpat_x_assum ‘FLOOKUP blocks (p,d) = _’
      (fn other => map_every (SUBST_ALL_TAC o SYM)
        (CONJUNCTS (PURE_REWRITE_RULE [th,SOME_11,PAIR_EQ] other))) >>
      assume_tac th) >>
  qpat_x_assum ‘!a e bb bt ps xs ys row_order in_state h0 body_entry count front closed brest.
    FLOOKUP blocks (a,e) = _ ==> _’ drule >> strip_tac >>
  qpat_assum ‘FLOOKUP acts p = SOME (_,fn,_,_,_,NONE,NONE)’
    (fn th => qpat_x_assum ‘FLOOKUP acts p = SOME (_,tf,_,_,_,_,_)’
       (map_every (SUBST_ALL_TAC o SYM) o CONJUNCTS o
          PURE_REWRITE_RULE [th,SOME_11,PAIR_EQ])) >>
  ‘EVERY (λf. EVERY (λbb. ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions))
      f.fn_blocks) C8.ctx_functions’ by
    (qpat_assum ‘LIST_REL dft_fn_rel _ _’ (mp_tac o MATCH_MP dft_ctx_block_ids_distinct) >> simp[]) >>
  ‘MEM root_tf C8.ctx_functions’ by metis_tac[lookup_function_MEM] >>
  ‘EVERY (λbb. ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions)) root_tf.fn_blocks’ by
    (qpat_assum ‘EVERY _ C8.ctx_functions’
       (mp_tac o Q.SPEC ‘root_tf’ o ONCE_REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  ‘MEM fn C8.ctx_functions’ by
    (qpat_assum ‘!a sf tf inc entry order res nrest. FLOOKUP acts a = _ ==> _’ (fn th =>
       qpat_assum ‘FLOOKUP acts p = SOME (sf,fn,_,_,_,NONE,NONE)’
         (strip_assume_tac o MATCH_MP th)) >>
     qpat_assum ‘LIST_REL (λf g. g = dft_fn f) _ _’ mp_tac >>
     qpat_assum ‘MEM sf C7.ctx_functions’ mp_tac >>
     qpat_assum ‘fn = dft_fn sf’ mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >> drule_all LIST_REL_MEM_IMP >> simp[] >>
     metis_tac[]) >>
  ‘ALL_DISTINCT (MAP (λi. i.inst_id) bt.bb_instructions)’ by
    (‘MEM bt fn.fn_blocks’ by metis_tac[lookup_block_MEM] >>
     qpat_assum ‘EVERY _ C8.ctx_functions’ (fn th => mp_tac (Q.SPEC ‘fn’
       (ONCE_REWRITE_RULE [EVERY_MEM] th))) >> simp[] >>
     disch_then (mp_tac o Q.SPEC ‘bt’ o REWRITE_RULE [EVERY_MEM]) >>
     asm_simp_tac bool_ss [MAP_APPEND]) >>
  ‘!i. MEM i (DROP pos ys) ==> MEM i (DROP s.vs_inst_idx bt.bb_instructions)’ by
    (qpat_assum ‘bt.bb_instructions = _’ mp_tac >>
     qpat_assum ‘case body_entry of NONE => phi_prefix_length _ <= _ /\ _ | SOME _ => _’ mp_tac >>
     qpat_assum ‘case body_entry of NONE => p = _ /\ _ | SOME _ => _’ mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     Cases_on ‘body_entry’ >-
       (simp[] >> rpt strip_tac >>
        ‘s.vs_inst_idx - LENGTH ps = 0’ by decide_tac >>
        simp[DROP_APPEND, MEM_APPEND]) >>
     PairCases_on ‘x’ >> simp[] >> rpt strip_tac >>
     fs[DROP_APPEND]) >>
  qabbrev_tac ‘win = FST (SPLITP (λi. i.inst_opcode = INVOKE) (DROP pos ys))’ >>
  ‘!i. MEM i win ==> MEM i ys /\ MEM i (DROP s.vs_inst_idx bt.bb_instructions)’ by
    (gen_tac >> strip_tac >>
     ‘MEM i (DROP pos ys)’ by
       (qpat_x_assum ‘MEM i win’ mp_tac >>
        simp[Abbr ‘win’] >> MATCH_ACCEPT_TAC window_member) >>
     conj_tac >- (qpat_assum ‘MEM i (DROP pos ys)’ (ACCEPT_TAC o MATCH_MP MEM_DROP_IMP)) >>
     qpat_assum ‘!i. MEM i (DROP pos ys) ==> _’ drule >> simp[]) >>
  ‘ALL_DISTINCT (MAP (λi. i.inst_id) win)’ by
    (qpat_assum ‘ALL_DISTINCT (MAP _ bt.bb_instructions)’ mp_tac >>
     qpat_assum ‘bt.bb_instructions = _’ (fn th => rewrite_tac [th]) >>
     qpat_assum ‘Abbrev (win = _)’ (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[MAP_APPEND, ALL_DISTINCT_APPEND] >> strip_tac >> strip_tac >>
     ‘ALL_DISTINCT (MAP (λi. i.inst_id) (DROP pos ys))’ by simp[MAP_DROP, ALL_DISTINCT_DROP] >>
     Cases_on ‘SPLITP (λi. i.inst_opcode = INVOKE) (DROP pos ys)’ >> gvs[] >>
     drule SPLITP_JOIN >> strip_tac >> fs[MAP_APPEND, ALL_DISTINCT_APPEND]) >>
  qpat_x_assum ‘wkeys = _’ SUBST_ALL_TAC >>
  conj_tac
  >- (irule FILTER_ALL_DISTINCT >> irule window_keys_distinct >> simp[]) >>
  conj_tac
  >- (PURE_REWRITE_TAC [EVERY_MEM, MEM_FILTER] >> gen_tac >> strip_tac >>
      qpat_x_assum ‘MEM _ (MAP _ (FILTER _ win))’
        (strip_assume_tac o BETA_RULE o REWRITE_RULE [MEM_MAP, MEM_FILTER]) >>
      qpat_x_assum ‘key = (p,d,_)’ SUBST_ALL_TAC >>
      qpat_assum ‘obs = trace_gas _’ (fn th => rewrite_tac[th]) >>
      BETA_TAC >>
      irule (Q.INST [‘R’ |-> ‘trace_blocks [] 0 N C8 root_tf root_entry’,
        ‘bt’ |-> ‘bt’, ‘fn’ |-> ‘fn’, ‘inst’ |-> ‘inst’, ‘s’ |-> ‘s’] trace_suffix_key_fresh) >>
      asm_rewrite_tac[] >>
      qpat_assum ‘!i. MEM i win ==> _’ drule >> simp[]) >>
  Cases_on ‘body_entry’ >> simp[] >> PairCases_on ‘x’ >>
  simp[FILTER_EQ_ID, EVERY_MEM, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  rpt strip_tac >>
  ‘(p,d) IN FDOM blocks’ by
    (qpat_assum ‘FLOOKUP blocks (p,d) = SOME _’ mp_tac >>
     simp[FLOOKUP_DEF] >> metis_tac[]) >>
  ‘(p,d) IN FDOM ms_tab’ by
    (qpat_assum ‘FDOM blocks = FDOM ms_tab’ (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  Cases_on ‘FLOOKUP ms_tab (p,d)’ >-
    (qpat_x_assum ‘FLOOKUP ms_tab (p,d) = NONE’ mp_tac >> simp[FLOOKUP_DEF]) >>
  ‘(p,d) IN FDOM es_tab’ by
    (qpat_assum ‘FDOM blocks = FDOM es_tab’ (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  Cases_on ‘FLOOKUP es_tab (p,d)’ >-
    (qpat_x_assum ‘FLOOKUP es_tab (p,d) = NONE’ mp_tac >> simp[FLOOKUP_DEF]) >>
  ‘(p,d) IN FDOM ks_tab’ by
    (qpat_assum ‘FDOM blocks = FDOM ks_tab’ (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  Cases_on ‘FLOOKUP ks_tab (p,d)’ >-
    (qpat_x_assum ‘FLOOKUP ks_tab (p,d) = NONE’ mp_tac >> simp[FLOOKUP_DEF]) >>
  qpat_x_assum ‘!a e bb bt ps xs ys rho in_state h0 be hbe count front closed brest ms ess ks.
    FLOOKUP blocks (a,e) = _ /\ FLOOKUP ms_tab (a,e) = _ /\
    FLOOKUP es_tab (a,e) = _ /\ FLOOKUP ks_tab (a,e) = _ ==> _’
    drule_all >> strip_tac >>
  qpat_x_assum ‘!sf tf inc entry order res nrest. _’ drule >> strip_tac >>
  rename1 ‘FLOOKUP ms_tab (p,d) = SOME ms’ >>
  rename1 ‘FLOOKUP ks_tab (p,d) = SOME ks’ >>
  rename1 ‘MEM i win’ >>
  ‘MEM ((p,d,i.inst_id),ALOOKUP obs (p,d,i.inst_id)) (ZIP (FLAT ks,FLAT ms))’ by
    (irule window_row_keys >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
     qexistsl [‘sched’,‘ys’] >>
     qpat_assum ‘!i. MEM i win ==> _’ drule >> strip_tac >> simp[] >>
     qx_gen_tac ‘q’ >> strip_tac >>
     qpat_assum ‘!q. q < LENGTH xs ==> _’ (qspec_then ‘q’ mp_tac) >> simp[]) >>
  qpat_x_assum ‘!a e rows keyrows kv. _ ==> MEM kv (ZIP _ )’ drule_all >>
  strip_tac >>
  ‘LENGTH (FLAT (MAP (λe. FLAT (THE (FLOOKUP ks_tab ([],e)))) order)) =
   LENGTH (FLAT (MAP (λe. FLAT (THE (FLOOKUP ms_tab ([],e)))) order))’ by
    (qpat_x_assum ‘LENGTH (AM []) = LENGTH (AK [])’ mp_tac >>
     qpat_assum ‘AM = _’ (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum ‘AK = _’ (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum ‘FLOOKUP acts [] = SOME _’ (fn th =>
       simp_tac bool_ss [th, THE_DEF, FST, SND]) >>
     disch_then (ACCEPT_TAC o SYM)) >>
  qpat_x_assum ‘MEM _ (ZIP (FLAT _,FLAT _))’ mp_tac >>
  simp[MEM_ZIP, MEM_EL] >> strip_tac >>
  qexists_tac ‘n’ >> simp[]
QED
