Theory asmSymTableBackward
Ancestors
  asmSymTable asmTableOffsets asmTableLayout asmTableJump asmSymBridge
  asmSymSem asmSymOwnCode asmSymForwardOwn asmSymExceptionalOwn asmOwnCodeInvariant
  asmRelocDataEnv asmOptimizer asmIR asmSem asmWf symbolResolve stackOpAsmSim
  vfmTypes finite_map list rich_list arithmetic words

Triviality table_env_lo_ok:
  asm_static_wf_tbl p ==>
  (asm_data_env_lo_ok (SND (compute_label_offsets p)) p env own <=>
   asm_data_env_ok p env own)
Proof
  strip_tac >>
  simp[asm_data_env_lo_ok_def, asm_data_env_ok_def, sym_data_label_def] >>
  eq_tac >- metis_tac[] >>
  rpt strip_tac >>
  `l IN FDOM (SND (compute_label_offsets p))` by simp[compute_label_offsets_domain] >>
  `?off. FLOOKUP (SND (compute_label_offsets p)) l = SOME off` by fs[FLOOKUP_DEF] >>
  qexists_tac `off` >>
  drule_all_then assume_tac asm_table_offset_fits >>
  simp[dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  strip_tac >>
  qpat_x_assum `!name. _ ==> ?off. _` (qspec_then `l` mp_tac) >>
  simp[]
QED

Triviality table_normal_jump_lookup:
  asm_static_wf_tbl p /\ sym_jump_dest p dest = SOME i /\
  sval_conc (SND (compute_label_offsets p)) dest = SOME w ==>
  FLOOKUP (build_offset_to_pc p) (w2n w) = SOME i
Proof
  Cases_on `dest` >> simp[sym_jump_dest_def, sval_conc_def] >> strip_tac >>
  drule_all_then strip_assume_tac asm_table_code_label >>
  gvs[] >>
  `off < dimword (:256)` by
    (simp[dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >> decide_tac) >>
  simp[LESS_MOD]
QED

Triviality table_own_step:
  asm_static_wf_tbl p /\ asm_sym_rel p env cs ss /\ cs.as_code = own /\ MEM inst p ==>
  asm_sym_step_rel p env (sym_step_own p env own inst ss)
    (asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p) inst cs)
Proof
  strip_tac >>
  `asm_sym_rel_own (SND (compute_label_offsets p)) p env own =
    (\c t. asm_sym_rel p env c t /\ c.as_code = own)` by
    (simp[FUN_EQ_THM] >> rpt gen_tac >>
     Cases_on `c.as_code = own` >>
     simp[asm_sym_rel_own_def, asm_sym_rel_def, table_env_lo_ok]) >>
  `!l. MEM (AsmPushLabel l) p \/ (?d. MEM (AsmPushOfst l d) p) ==>
    ?off. FLOOKUP (SND (compute_label_offsets p)) l = SOME off` by
    (rpt strip_tac >>
     `MEM l (asm_label_refs p)` by
       (simp[asm_label_refs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
        first_assum (irule_at Any) >> simp[]) >>
     `MEM (AsmLabel l) p \/ MEM (AsmDataHeader l) p` by metis_tac[asm_static_wf_tbl_def] >>
     fs[FLOOKUP_DEF, compute_label_offsets_domain]) >>
  `asm_sym_rel_own (SND (compute_label_offsets p)) p env own cs ss` by simp[] >>
  mp_tac (Q.INST [`lo` |-> `SND (compute_label_offsets p)`]
    asm_sym_inst_step_own_conditional) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- (rpt strip_tac >> irule table_normal_jump_lookup >> simp[] >> metis_tac[])
      >- (rpt strip_tac >> irule asm_sym_exceptional_op_own >> simp[])
      >- first_assum ACCEPT_TAC >>
      first_assum ACCEPT_TAC) >>
  Cases_on `sym_step_own p env own inst ss` >>
  simp[asm_sym_step_rel_def] >> metis_tac[]
QED

Triviality table_dest_member:
  sym_table_dest p env w = SOME pc ==>
  ?h k l.
    MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) /\
    h IN FDOM env /\ INDEX_OF (AsmLabel l) p = SOME pc /\
    w2n w < 2 ** (8 * symbol_size) /\
    TAKE symbol_size (DROP k (env ' h)) =
      DROP (32 - symbol_size) (word_to_bytes w T)
Proof
  simp[sym_table_dest_def] >> strip_tac >>
  qabbrev_tac `matches = FILTER (\(h,k,l). h IN FDOM env /\
    TAKE symbol_size (DROP k (env ' h)) =
      DROP (32 - symbol_size) (word_to_bytes w T))
    (data_label_slots "" 0 (FILTER is_data_inst p))` >>
  namedCases_on `matches` ["", "entry entries"] >> fs[] >>
  PairCases_on `entry` >> fs[] >>
  rename1 `FILTER _ _ = (header, offset, label)::entries` >>
  qpat_assum `FILTER _ _ = _`
    (mp_tac o AP_TERM ``MEM (header:string, offset:num, label:string)``) >>
  simp[MEM_FILTER] >> metis_tac[]
QED

Triviality table_word_jump_lookup:
  asm_static_wf_tbl p /\ data_headers_distinct p /\ asm_data_env_ok p env own /\
  isPREFIX (assemble p) own /\ sym_table_dest p env w = SOME pc ==>
  FLOOKUP (build_offset_to_pc p) (w2n w) = SOME pc
Proof
  strip_tac >> drule_then strip_assume_tac table_dest_member >>
  drule_all_then strip_assume_tac asm_table_slot_bytes >>
  `env ' h = DROP header own` by
    (fs[asm_data_env_ok_def, sym_data_label_def] >>
     qpat_x_assum `!name. _ ==> ?offset. _` (qspec_then `h` mp_tac) >> simp[]) >>
  `off = w2n w` by
    (irule table_bytes_offset_inj >>
     simp[] >>
     qpat_assum `w2n w < _` (mp_tac o MATCH_MP table_word_bytes) >>
     fs[DROP_DROP_T, ADD_COMM]) >>
  drule_all_then strip_assume_tac asm_table_code_label >> gvs[]
QED

Triviality table_word_jump_step:
  asm_sym_rel p env cs ss /\ ss.sym_stack = Val w :: stk /\
  (!pc. sym_table_dest p env w = SOME pc ==>
     FLOOKUP (build_offset_to_pc p) (w2n w) = SOME pc) ==>
  asm_sym_step_rel p env (sym_jump_tbl p env ss)
    (asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
      (AsmOp "JUMP") cs)
Proof
  strip_tac >>
  `?cstk. cs.as_stack = w :: cstk /\
    LIST_REL (\sv word. sval_conc (SND (compute_label_offsets p)) sv = SOME word)
      stk cstk` by fs[asm_sym_rel_def, LIST_REL_CONS1, sval_conc_def] >>
  Cases_on `sym_table_dest p env w` >> simp[sym_jump_tbl_def, asm_sym_step_rel_def] >>
  fs[asm_step_jump, asm_jump_def] >>
  ONCE_REWRITE_TAC [GSYM asm_sym_rel_core_canonical] >>
  irule asm_sym_rel_core_stack_pc >>
  qpat_x_assum `asm_sym_rel p env cs ss` mp_tac >>
  simp[asm_sym_rel_def, sval_conc_def] >> metis_tac[]
QED

Triviality asm_sym_step_own_tbl_canonical:
  asm_static_wf_tbl p /\ data_headers_distinct p /\
  asm_sym_rel p env cs ss /\ isPREFIX (assemble p) own /\ cs.as_code = own /\
  cs.as_pc < LENGTH p ==>
  asm_sym_step_rel p env
    (sym_step_own_tbl p env own (EL cs.as_pc p) ss)
    (asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
      (EL cs.as_pc p) cs)
Proof
  strip_tac >>
  Cases_on `EL cs.as_pc p = AsmOp "JUMP" /\ ?w stk. ss.sym_stack = Val w :: stk`
  >- (gvs[sym_step_own_tbl_def] >> irule table_word_jump_step >> simp[] >>
      rpt strip_tac >> irule table_word_jump_lookup >>
      fs[asm_sym_rel_def] >> metis_tac[]) >>
  `sym_step_own_tbl p env own (EL cs.as_pc p) ss =
    sym_step_own p env own (EL cs.as_pc p) ss` by
    (Cases_on `EL cs.as_pc p = AsmOp "JUMP"` >>
     gvs[sym_step_own_tbl_def, sym_step_own_def, sym_step_op_own_def, sym_step_op_def] >>
     Cases_on `ss.sym_stack` >> gvs[sym_jump_tbl_def] >>
     rename1 `ss.sym_stack = v :: tail` >> Cases_on `v` >>
     gvs[sym_jump_tbl_def]) >>
  simp[] >> irule table_own_step >> simp[EL_MEM]
QED

Triviality asm_sym_run_own_tbl_same_fuel:
  !fuel cs ss.
    asm_static_wf_tbl p /\ data_headers_distinct p /\
    asm_sym_rel p env cs ss /\ isPREFIX (assemble p) own /\ cs.as_code = own /\
    sym_terminal (sym_run_own_tbl p env own fuel ss) ==>
    sym_result_rel (sym_run_own_tbl p env own fuel ss)
      (asm_result_sym (asm_steps (SND (compute_label_offsets p))
         (build_offset_to_pc p) p fuel cs))
Proof
  Induct >- simp[Once sym_run_own_tbl_def, sym_terminal_def] >>
  rpt gen_tac >> strip_tac >>
  drule asm_sym_rel_pc >> strip_tac >>
  reverse (Cases_on `cs.as_pc < LENGTH p`)
  >- (qpat_x_assum `sym_terminal _` mp_tac >>
      simp[Once sym_run_own_tbl_def, sym_terminal_def]) >>
  `sym_run_own_tbl p env own (SUC fuel) ss =
     case sym_step_own_tbl p env own (EL cs.as_pc p) ss of
       SymOK ss' => sym_run_own_tbl p env own fuel ss'
     | r => r` by simp[Once sym_run_own_tbl_def] >>
  drule_all asm_sym_step_own_tbl_canonical >>
  Cases_on `sym_step_own_tbl p env own (EL cs.as_pc p) ss` >>
  fs[sym_terminal_def, asm_sym_step_rel_def] >>
  strip_tac >> fs[asm_steps_def, asm_result_sym_def, sym_result_rel_def] >>
  first_x_assum irule >> simp[] >> metis_tac[asm_step_code_preserved]
QED

Theorem asm_sym_backward_own_tbl:
  asm_static_wf_tbl p /\ data_headers_distinct p /\
  s.as_pc = 0 /\ asm_data_env_ok p env s.as_code /\
  isPREFIX (assemble p) s.as_code /\
  sym_terminal (sym_run_own_tbl p env s.as_code fuel (sym_init s)) ==>
  ?n. sym_result_rel (sym_run_own_tbl p env s.as_code fuel (sym_init s))
        (asm_result_sym (asm_steps (SND (compute_label_offsets p))
           (build_offset_to_pc p) p n s))
Proof
  strip_tac >> qexists_tac `fuel` >>
  irule asm_sym_run_own_tbl_same_fuel >> simp[asm_sym_rel_init]
QED
