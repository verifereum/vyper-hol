Theory dftCreateCoreBoundedSupplier
Ancestors
  dftGasFromListTraceDefs dftPacketObservedGasHead gasCount
  venomExecSemantics venomInst venomState
  dftGasFromListTraceContinuation venomExecProofs alist list rich_list arithmetic
  venomInstProofs venomEffects venomWf oracleExecProps requestCutOracleReplay
  extCallOracle dftRunRel

Triviality create_step_request_length:
  MEM i.inst_opcode [CREATE; CREATE2] /\ step_inst fuel C i s = OK v ==>
  LENGTH v.vs_requests = SUC (LENGTH s.vs_requests)
Proof
  strip_tac >> irule external_ok_records_request >> simp[record_request_def] >>
  map_every qexists_tac [`C`, `fuel`, `i`] >> fs[]
QED

Triviality trace_step_request_length:
  i.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  step_inst fuel C i s = OK v ==>
  LENGTH v.vs_requests =
    LENGTH s.vs_requests + LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) [i])
Proof
  strip_tac >> Cases_on `MEM i.inst_opcode [CREATE; CREATE2]`
  >- (drule_all create_step_request_length >> simp[ADD1]) >>
  `i.inst_opcode <> CALL /\ i.inst_opcode <> STATICCALL /\ i.inst_opcode <> DELEGATECALL` by
    (rpt conj_tac >> strip_tac >> fs[write_effects_def, all_effects_def]) >>
  fs[MEM] >> drule_all step_inst_noninvoke_oracle >> simp[]
QED

Theorem root_trace_walk:
  R = dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry /\
  EVERY (\g. EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions))
                   g.fn_blocks) C8.ctx_functions /\
  EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions)) root_tf.fn_blocks /\
  h < LENGTH R /\ EL h R = ((a,e,inst.inst_id),fn,inst,t) /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bt /\ bb_well_formed bt /\
  t.vs_inst_idx + q < LENGTH bt.bb_instructions /\
  EVERY (\x. x.inst_opcode <> INVOKE)
    (TAKE q (DROP t.vs_inst_idx bt.bb_instructions)) /\
  h + q < LENGTH R ==>
  ?v. EL (h + q) R =
        ((a,e,(EL (t.vs_inst_idx + q) bt.bb_instructions).inst_id),fn,
         EL (t.vs_inst_idx + q) bt.bb_instructions,v) /\
      v.vs_gas_readings =
        DROP (LENGTH (FILTER (\x. x.inst_opcode = GAS)
                (TAKE q (DROP t.vs_inst_idx bt.bb_instructions))))
             t.vs_gas_readings /\
      (EVERY (\x. Eff_MEMORY NOTIN write_effects x.inst_opcode)
         (TAKE q (DROP t.vs_inst_idx bt.bb_instructions)) ==>
       LENGTH v.vs_requests <=
         LENGTH t.vs_requests +
         LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2])
           (TAKE q (DROP t.vs_inst_idx bt.bb_instructions))))
Proof
  map_every qid_spec_tac [`t`, `inst`, `h`, `q`] >>
  Induct_on `q` >> rpt gen_tac >> strip_tac
  >- (mp_tac (Q.SPECL [`[]`,`0`,`N`,`C8`,`root_tf`,`root_entry`,
                       `h`,`a`,`e`,`inst.inst_id`,`fn`,`inst`,`t`]
                       focus_row_continuation) >>
      gvs[get_instruction_def, AllCaseEqs()] >>
      strip_tac >> gvs[]) >>
  `get_instruction bt t.vs_inst_idx = SOME inst /\
   ?rest. DROP h R = trace_block a e (N - e) C8 fn bt t ++ rest` by
    (mp_tac (Q.SPECL [`[]`,`0`,`N`,`C8`,`root_tf`,`root_entry`,
                     `h`,`a`,`e`,`inst.inst_id`,`fn`,`inst`,`t`]
                     focus_row_continuation) >>
     impl_tac >- gvs[] >> strip_tac >> conj_tac >- gvs[] >>
     qexists_tac `rest` >> gvs[]) >>
  `t.vs_inst_idx < LENGTH bt.bb_instructions` by decide_tac >>
  `inst = EL t.vs_inst_idx bt.bb_instructions` by gvs[get_instruction_def, AllCaseEqs()] >>
  `DROP t.vs_inst_idx bt.bb_instructions =
     inst :: DROP (SUC t.vs_inst_idx) bt.bb_instructions` by
    simp[Once DROP_CONS_EL] >>
  `inst.inst_opcode <> INVOKE` by fs[TAKE_def] >>
  `~is_terminator inst.inst_opcode` by
    (qpat_assum `inst = EL _ _` SUBST1_TAC >> strip_tac >>
     qpat_assum `bb_well_formed bt`
       (qspec_then `t.vs_inst_idx` mp_tac o cj 3 o REWRITE_RULE [bb_well_formed_def]) >>
     simp[] >> decide_tac) >>
  `?post. step_inst (N - e) C8 inst t = OK post` by
    (spose_not_then assume_tac >>
     `(?v. step_inst (N - e) C8 inst t = Halt v) \/
      (?err v. step_inst (N - e) C8 inst t = Abort err v) \/
      (?err. step_inst (N - e) C8 inst t = Error err)` by
       (Cases_on `step_inst (N - e) C8 inst t` >> simp[] >>
        metis_tac[dft_swap_nonterminator_no_intret]) >>
     `DROP h R = [((a,e,inst.inst_id),fn,inst,t)]` by
       (mp_tac (Q.SPECL [`[]`,`0`,`N`,`C8`,`root_tf`,`root_entry`,
                        `h`,`a`,`e`,`fn`,`inst`,`t`,`step_inst (N - e) C8 inst t`]
                        (cj 3 focus_stopped_nonreturning_suffix_with_error)) >>
        impl_tac >- metis_tac[ADD_CLAUSES] >> gvs[trace_step_noninvoke]) >>
     `LENGTH (DROP h R) = 1` by
       (qpat_assum `DROP h R = [_]` SUBST1_TAC >> simp[]) >>
     fs[LENGTH_DROP] >> decide_tac) >>
  qabbrev_tac `next = post with vs_inst_idx := SUC t.vs_inst_idx` >>
  qabbrev_tac `i = EL next.vs_inst_idx bt.bb_instructions` >>
  `get_instruction bt next.vs_inst_idx = SOME i` by
    (simp[get_instruction_def, Abbr `i`, Abbr `next`] >> decide_tac) >>
  `trace_block a e (N - e) C8 fn bt t =
     ((a,e,inst.inst_id),fn,inst,t) :: trace_block a e (N - e) C8 fn bt next` by
    (qpat_assum `get_instruction bt t.vs_inst_idx = SOME inst`
       (mp_tac o Q.INST [`p` |-> `a`, `d` |-> `e`, `fuel` |-> `N - e`, `ctx` |-> `C8`] o
        MATCH_MP trace_block_visit) >> gvs[trace_step_noninvoke, Abbr `next`]) >>
  `1 + h < LENGTH R` by decide_tac >>
  `EL (SUC h) R = ((a,e,i.inst_id),fn,i,next)` by
    (qpat_assum `DROP h R = _` (mp_tac o AP_TERM ``EL 1 : list_visit list -> list_visit``) >>
     qpat_assum `get_instruction bt next.vs_inst_idx = SOME i`
       (mp_tac o Q.INST [`p` |-> `a`, `d` |-> `e`, `fuel` |-> `N - e`, `ctx` |-> `C8`] o
        MATCH_MP trace_block_visit) >>
     gvs[EL_DROP, ADD1]) >>
  `lookup_block next.vs_current_bb fn.fn_blocks = SOME bt` by
    (drule_all step_preserves_control_flow >> simp[Abbr `next`]) >>
  `step_inst_base inst t = OK post` by metis_tac[step_inst_non_invoke] >>
  `next.vs_gas_readings = DROP (if inst.inst_opcode = GAS then 1 else 0) t.vs_gas_readings` by
    (mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `t`] gas_count_base) >>
     simp[gas_count_suffix_def, Abbr `next`]) >>
  qpat_x_assum `!h inst t. _` (qspecl_then [`SUC h`, `i`, `next`] mp_tac) >>
  impl_tac >- (gvs[Abbr `next`, TAKE_def, ADD_CLAUSES] >> decide_tac) >>
  strip_tac >> qexists_tac `v` >>
  conj_tac >- gvs[Abbr `next`, ADD_CLAUSES] >>
  conj_tac
  >- (Cases_on `inst.inst_opcode = GAS` >>
      gvs[Abbr `next`, TAKE_def, DROP_DROP_T, ADD1]) >>
  gvs[Abbr `next`, TAKE_def] >> strip_tac >>
  drule_all trace_step_request_length >>
  IF_CASES_TAC >> fs[ADD1] >> decide_tac
QED

Theorem count_gas_supplier:
  R = dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry /\
  j < LENGTH R /\
  obs = dftGasFromListTraceDefs$trace_gas (TAKE j R) /\
  root_entry.vs_gas_readings = MAP SND obs ++ unused /\
  ALL_DISTINCT (MAP FST obs) /\
  orc = (\key. case ALOOKUP (obs ++ filling) key of NONE => 0w | SOME w => w) /\
  EVERY (\g. EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions))
                   g.fn_blocks) C8.ctx_functions /\
  EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions)) root_tf.fn_blocks /\
  h < j /\ EL h R = ((a,e,inst.inst_id),fn,inst,t) /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bt /\ bb_well_formed bt /\
  LENGTH t.vs_requests <= k /\
  k < LENGTH (SND (SND (SND (EL j R)))).vs_requests ==>
  !bb m.
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
    (EL m bb.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
    EVERY (\i. Eff_MEMORY NOTIN write_effects i.inst_opcode)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
    LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))) <=
      k - LENGTH t.vs_requests ==>
    orc (a, e, (EL m bb.bb_instructions).inst_id) =
    case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                 (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
              t.vs_gas_readings of
      [] => 0w
    | r :: _ => r
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `bb = bt` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  qabbrev_tac `q = m - t.vs_inst_idx` >>
  `t.vs_inst_idx + q = m` by simp[Abbr `q`] >>
  `h < LENGTH R` by decide_tac >>
  `h + q < j` by
    (spose_not_then assume_tac >>
     qabbrev_tac `cut = j - h` >>
     `h + cut = j /\ cut <= q /\ t.vs_inst_idx + cut < LENGTH bt.bb_instructions` by
       (simp[Abbr `cut`] >> decide_tac) >>
     qabbrev_tac `suffix = DROP t.vs_inst_idx bt.bb_instructions` >>
     `TAKE q suffix = TAKE cut suffix ++ DROP cut (TAKE q suffix)` by
       (qspecl_then [`cut`, `TAKE q suffix`] mp_tac TAKE_DROP >>
        asm_simp_tac bool_ss [TAKE_TAKE_T]) >>
     `EVERY (\i. i.inst_opcode <> INVOKE) (TAKE cut suffix) /\
      EVERY (\i. Eff_MEMORY NOTIN write_effects i.inst_opcode) (TAKE cut suffix) /\
      LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) (TAKE cut suffix)) <=
        k - LENGTH t.vs_requests` by
       (qpat_x_assum `TAKE q suffix = _` SUBST_ALL_TAC >>
        fs[EVERY_APPEND, FILTER_APPEND] >> decide_tac) >>
     mp_tac (Q.INST [`q` |-> `cut`] root_trace_walk) >>
     impl_tac >- gvs[Abbr `suffix`] >>
     strip_tac >>
     `LENGTH v.vs_requests <= k` by
       (qpat_x_assum `EVERY _ _ ==> LENGTH v.vs_requests <= _` mp_tac >>
        fs[Abbr `suffix`] >> decide_tac) >>
     qpat_x_assum `k < LENGTH (SND (SND (SND (EL j R)))).vs_requests` mp_tac >>
     gvs[ADD_COMM] >> decide_tac) >>
  `h + q < LENGTH R` by decide_tac >>
  mp_tac root_trace_walk >>
  impl_tac >- asm_rewrite_tac[] >>
  simp[] >> strip_tac >>
  `MEM ((a,e,(EL m bt.bb_instructions).inst_id),fn,EL m bt.bb_instructions,v)
       (TAKE j R)` by
    (rewrite_tac[MEM_EL] >> qexists_tac `h + q` >> gvs[LENGTH_TAKE_EQ, EL_TAKE]) >>
  `LENGTH obs <= LENGTH root_entry.vs_gas_readings` by simp[] >>
  mp_tac (Q.INST [`key` |-> `(a,e,(EL m bt.bb_instructions).inst_id)`,
                  `tf` |-> `fn`, `i` |-> `EL m bt.bb_instructions`, `u` |-> `v`]
            dft_packet_observed_gas_head) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `ALOOKUP obs (a,e,(EL m bt.bb_instructions).inst_id) = SOME (HD v.vs_gas_readings)` by
    (irule ALOOKUP_ALL_DISTINCT_MEM >> asm_rewrite_tac[]) >>
  qpat_x_assum `v.vs_gas_readings = DROP _ _` (SUBST1_TAC o GSYM) >>
  Cases_on `v.vs_gas_readings` >> gvs[ALOOKUP_APPEND]
QED
