Theory dftPacketReservedGas
Ancestors
  dftPacketWindowGas dftFinitePacket dftGasAheadDefs frameJointTransition
  venomInst venomState venomEffects finite_map alist option pair words list
  rich_list arithmetic

Triviality filter_splitp_at:
  k < LENGTH xs /\ ~P (EL k xs) /\ Q (EL k xs) /\
  EVERY (λx. ~P x) (TAKE k xs) /\ n = LENGTH (FILTER Q (TAKE k xs)) ==>
  n < LENGTH (FILTER Q (FST (SPLITP P xs))) /\
  EL n (FILTER Q (FST (SPLITP P xs))) = EL k xs
Proof
  strip_tac >>
  `~EXISTS P (TAKE k xs)` by (fs[EVERY_MEM, EXISTS_MEM] >> metis_tac[]) >>
  `SPLITP P xs = SPLITP P (TAKE k xs ++ (EL k xs :: DROP (k + 1) xs))` by
    (AP_TERM_TAC >> metis_tac[DROP_EL_CONS, TAKE_DROP]) >>
  pop_assum SUBST1_TAC >>
  simp[SPLITP_APPEND, SPLITP] >>
  Cases_on `SPLITP P (DROP (k + 1) xs)` >>
  simp[FILTER_APPEND, EL_LENGTH_APPEND_0]
QED

Triviality alookup_zip_index:
  ALL_DISTINCT ks /\ LENGTH ks = LENGTH ws /\ n < LENGTH ks ==>
  ALOOKUP (ZIP (ks,ws)) (EL n ks) = SOME (EL n ws)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`ZIP (ks,ws)`,`n`] ALOOKUP_ALL_DISTINCT_EL) >>
  simp[MAP_ZIP, EL_ZIP, LENGTH_ZIP]
QED

Triviality reserved_reading:
  ALL_DISTINCT keys /\ ALL_DISTINCT wkeys /\
  EVERY (λkey. MEM key keys /\ ~MEM key (MAP FST obs)) wkeys /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  LIST_REL (λslot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (obs ++ resv)) keys) raw /\
  k < LENGTH wkeys /\ k < LENGTH unused ==>
  ALOOKUP (obs ++ ZIP (keys,raw)) (EL k wkeys) = SOME (EL k unused)
Proof
  strip_tac >>
  `k < n /\ n <= LENGTH wkeys /\ n <= LENGTH unused` by simp[MIN_DEF] >>
  `MEM (EL k wkeys) keys /\ ALOOKUP obs (EL k wkeys) = NONE` by
    (qpat_assum `EVERY _ wkeys` (mp_tac o Q.SPEC `EL k wkeys` o REWRITE_RULE [EVERY_MEM]) >>
     simp[ALOOKUP_NONE, EL_MEM]) >>
  `ALOOKUP resv (EL k wkeys) = SOME (EL k unused)` by
    (mp_tac (Q.INST [`ks` |-> `TAKE n wkeys`, `ws` |-> `TAKE n unused`,
       `n` |-> `k`] alookup_zip_index) >>
     simp[ALL_DISTINCT_TAKE, LENGTH_TAKE, EL_TAKE]) >>
  qpat_x_assum `MEM (EL k wkeys) keys` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `EL k wkeys = EL m keys` >>
  fs[LIST_REL_EL_EQN, EL_MAP] >>
  qpat_x_assum `!i. _ < LENGTH keys ==> _` (qspec_then `m` mp_tac) >>
  impl_tac >- simp[] >>
  `ALOOKUP obs (EL m keys) = NONE /\ ALOOKUP resv (EL m keys) = SOME (EL k unused)` by metis_tac[] >>
  simp[ALOOKUP_APPEND] >>
  strip_tac >>
  `ALOOKUP (ZIP (keys,raw)) (EL m keys) = SOME (EL m raw)` by
    (irule alookup_zip_index >> simp[]) >>
  fs[]
QED

Theorem reserved_gas_agree_readings:
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,SOME (be,hbe),pos,OK s,F,NONE) /\
  keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
  wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS)
            (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (obs ++ resv)) keys) raw /\
  orc = (\key. case ALOOKUP (obs ++ ZIP (keys,raw)) key of
                 NONE => 0w | SOME w => w) ==>
  (!bb' m.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb' /\
     s.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))) <
       LENGTH s.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))))
               s.vs_gas_readings of
       [] => 0w
     | r :: _ => r)
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  drule_all_then strip_assume_tac packet_window_gas_keys >>
  qpat_x_assum `IS_SOME _ ==> _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `unused = s.vs_gas_readings /\ ALL_DISTINCT keys /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bt /\
    DROP s.vs_inst_idx bt.bb_instructions = DROP pos ys` by
    (qhdtm_x_assum `dft_focus_packet_rel`
       (strip_assume_tac o REWRITE_RULE [dft_focus_packet_rel_def]) >>
     qpat_x_assum `!a e bb bt ps xs ys row_order in_state h0 body_entry count front closed brest.
       FLOOKUP blocks (a,e) = _ ==> _` drule >>
     strip_tac >>
     map_every (fn pat => qpat_x_assum pat mp_tac)
       [`JointConfig _ _ _ _ _ _ _ _ _ _ _ = _`,
        `FLOOKUP blocks (p,d) = SOME (bb,bt,ps,xs,ys,_,_,_,_,_,_,_,_)`,
        `FLOOKUP blocks (p,d) = _`, `unused = st.vs_gas_readings`,
        `lookup_block st.vs_current_bb fn'.fn_blocks = _`,
        `bt'.bb_instructions = _`,
        `case body_entry of NONE => phi_prefix_length _ <= _ /\ _ | SOME _ => _`,
        `ALL_DISTINCT (AK [])`, `AK = _`, `keys = _`] >>
     POP_ASSUM_LIST (K all_tac) >> rpt disch_tac >> gvs[DROP_APPEND]) >>
  `EVERY (λkey. MEM key keys /\ ~MEM key (MAP FST obs)) wkeys` by
    (PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >> qx_gen_tac `key` >> strip_tac >> conj_tac
     >- (qpat_x_assum `MEM key wkeys` mp_tac >>
         qpat_assum `wkeys = FILTER _ _` (fn th => PURE_REWRITE_TAC [th]) >>
         simp[MEM_FILTER]) >>
     qpat_assum `EVERY _ wkeys` (mp_tac o Q.SPEC `key` o REWRITE_RULE [EVERY_MEM]) >>
     simp[]) >>
  rpt gen_tac >> strip_tac >>
  `bb' = bt` by gvs[] >>
  pop_assum SUBST_ALL_TAC >>
  qabbrev_tac `k = m - s.vs_inst_idx` >>
  qabbrev_tac `gs = DROP s.vs_inst_idx bt.bb_instructions` >>
  `k < LENGTH gs /\ EL k gs = EL m bt.bb_instructions` by
    (qpat_x_assum `gs = DROP _ _` kall_tac >>
     simp[Abbr `gs`, Abbr `k`, EL_DROP] >> decide_tac) >>
  qabbrev_tac `jgas = LENGTH (FILTER (λi. i.inst_opcode = GAS) (TAKE k gs))` >>
  mp_tac (Q.INST [`P` |-> `λi. i.inst_opcode = INVOKE`,
    `Q` |-> `λi. i.inst_opcode = GAS`, `xs` |-> `gs`,
    `k` |-> `k`, `n` |-> `jgas`] (INST_TYPE [alpha |-> ``:instruction``] filter_splitp_at)) >>
  BETA_TAC >>
  impl_tac >- (unabbrev_all_tac >> gvs[]) >>
  strip_tac >>
  `jgas < LENGTH wkeys /\ EL jgas wkeys = (p,d,(EL m bt.bb_instructions).inst_id)` by
    (qpat_assum `wkeys = MAP _ _` SUBST1_TAC >> gvs[EL_MAP, Abbr `gs`]) >>
  `jgas < LENGTH unused` by fs[] >>
  drule_all_then assume_tac reserved_reading >>
  qpat_x_assum `orc = _` SUBST_ALL_TAC >>
  qpat_assum `EL jgas wkeys = _` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
  fs[DROP_EL_CONS]
QED

Theorem reserved_gas_agree_budget:
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,SOME (be,hbe),pos,OK s,F,NONE) /\
  keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
  wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS)
            (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (obs ++ resv)) keys) raw /\
  orc = (\key. case ALOOKUP (obs ++ ZIP (keys,raw)) key of
                 NONE => 0w | SOME w => w) ==>
  (!bb' m.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb' /\
     s.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))) <
       LENGTH s.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))))
               s.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  !budget.
    (!bb' m.
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb' /\
       s.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
       (EL m bb'.bb_instructions).inst_opcode = GAS /\
       EVERY (\i. i.inst_opcode <> INVOKE)
         (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions)) /\
       EVERY (\i. Eff_MEMORY NOTIN write_effects i.inst_opcode)
         (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions)) /\
       LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
         (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))) <= budget ==>
       LENGTH (FILTER (\i. i.inst_opcode = GAS)
         (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))) <
         LENGTH unused) ==>
    gas_ahead_agree_upto orc p d fn s budget
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  mp_tac reserved_gas_agree_readings >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `unused = s.vs_gas_readings` by
    (qhdtm_x_assum `dft_focus_packet_rel`
       (strip_assume_tac o REWRITE_RULE [dft_focus_packet_rel_def]) >>
     qpat_x_assum `JointConfig _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     qpat_x_assum `unused = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[joint_config_11]) >>
  simp[gas_ahead_agree_upto_def] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  first_x_assum irule >> simp[]
QED
