Theory dftCreateCoreBoundedSupplier
Ancestors
  dftGasAheadDefs dftGasFromListTraceDefs dftGasOracleDefs dftPacketObservedGasHead
  dftGasFromListReadings gasCount venomExecSemantics venomInst venomState
  dftGasFromListTraceContinuation venomExecProofs alist list rich_list arithmetic

Theorem trace_block_walk:
  !p d fuel C fn bb s k q n g i u.
    ALL_DISTINCT (MAP (\x. x.inst_id) bb.bb_instructions) /\
    s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions /\
    q < LENGTH (dftGasFromListTraceDefs$trace_block p d fuel C fn bb s) /\
    EL q (dftGasFromListTraceDefs$trace_block p d fuel C fn bb s) =
      ((p,d,(EL k bb.bb_instructions).inst_id),g,i,u) /\
    n <= k - s.vs_inst_idx /\
    EVERY (\x. x.inst_opcode <> INVOKE)
      (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) ==>
    n <= q /\ (n < k - s.vs_inst_idx ==> n < q) /\
    ?v. EL n (dftGasFromListTraceDefs$trace_block p d fuel C fn bb s) =
          ((p,d,(EL (s.vs_inst_idx + n) bb.bb_instructions).inst_id),fn,
           EL (s.vs_inst_idx + n) bb.bb_instructions,v) /\
        v.vs_gas_readings =
          DROP (LENGTH (FILTER (\x. x.inst_opcode = GAS)
                  (TAKE n (DROP s.vs_inst_idx bb.bb_instructions))))
               s.vs_gas_readings
Proof
  rpt gen_tac >> map_every qid_spec_tac [`q`, `s`, `n`] >>
  Induct
  >- (rpt gen_tac >> strip_tac >>
      `s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
      `get_instruction bb s.vs_inst_idx = SOME (EL s.vs_inst_idx bb.bb_instructions)` by
        simp[get_instruction_def] >>
      drule trace_block_visit >> strip_tac >>
      Cases_on `q` >-
        (fs[] >>
         qspecl_then [`MAP (\x. x.inst_id) bb.bb_instructions`,`s.vs_inst_idx`,`k`]
           mp_tac ALL_DISTINCT_EL_IMP >>
         gvs[EL_MAP] >> decide_tac) >>
      simp[]) >>
  rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx < k` by decide_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  qabbrev_tac `head = EL s.vs_inst_idx bb.bb_instructions` >>
  `get_instruction bb s.vs_inst_idx = SOME head` by simp[get_instruction_def, Abbr `head`] >>
  `DROP s.vs_inst_idx bb.bb_instructions = head :: DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    simp[Once DROP_CONS_EL, Abbr `head`] >>
  `head.inst_opcode <> INVOKE` by fs[TAKE_def] >>
  drule trace_block_visit >> simp[trace_step_noninvoke] >> strip_tac >>
  Cases_on `q` >-
    (fs[] >>
     qspecl_then [`MAP (\x. x.inst_id) bb.bb_instructions`,`s.vs_inst_idx`,`k`]
       mp_tac ALL_DISTINCT_EL_IMP >>
     gvs[Abbr `head`, EL_MAP] >> decide_tac) >>
  Cases_on `step_inst fuel C head s` >> fs[] >>
  rename1 `step_inst fuel C head s = OK post` >>
  Cases_on `is_terminator head.inst_opcode` >> fs[] >>
  qabbrev_tac `next = post with vs_inst_idx := SUC s.vs_inst_idx` >>
  `SUC s.vs_inst_idx <= k /\ n <= k - SUC s.vs_inst_idx` by decide_tac >>
  qpat_x_assum `!s q. _` (qspecl_then [`next`, `n'`] mp_tac) >>
  impl_tac >- fs[Abbr `next`, TAKE_def] >>
  strip_tac >>
  conj_tac >- decide_tac >>
  conj_tac >- (fs[Abbr `next`] >> decide_tac) >>
  `step_inst_base head s = OK post` by metis_tac[step_inst_non_invoke] >>
  `post.vs_gas_readings = DROP (if head.inst_opcode = GAS then 1 else 0) s.vs_gas_readings` by
    (mp_tac (Q.INST [`inst` |-> `head`] gas_count_base) >>
     simp[gas_count_suffix_def]) >>
  rename1 `EL n (trace_block p d fuel C fn bb next) = (_,_,_,v)` >>
  qexists_tac `v` >>
  fs[Abbr `next`, TAKE_def, ADD_CLAUSES, DROP_DROP_T] >>
  Cases_on `head.inst_opcode = GAS` >> fs[ADD1]
QED

Theorem visit_readings_follow_obs:
  R = dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry /\
  obs = dftGasFromListTraceDefs$trace_gas (TAKE j R) /\
  root_entry.vs_gas_readings = MAP SND obs ++ unused /\
  n <= j /\ n < LENGTH R ==>
  (SND (SND (SND (EL n R)))).vs_gas_readings =
    MAP SND (DROP (LENGTH (dftGasFromListTraceDefs$trace_gas (TAKE n R))) obs) ++
    unused
Proof
  strip_tac >>
  `LENGTH (trace_gas (TAKE n R)) <= LENGTH obs` by
    (`trace_gas (TAKE j R) =
       trace_gas (TAKE n R) ++ trace_gas (DROP n (TAKE j R))` by
       (qspecl_then [`n`,`TAKE j R`] (mp_tac o AP_TERM ``trace_gas``) TAKE_DROP >>
        asm_simp_tac bool_ss [TAKE_TAKE_T, trace_gas_append]) >>
     asm_rewrite_tac[] >> simp[]) >>
  mp_tac (Q.SPECL [`[]`,`0`,`N`,`C8`,`root_tf`,`root_entry`,`n`]
            (cj 3 trace_visit_readings)) >>
  gvs[DROP_APPEND1, MAP_DROP]
QED

Triviality trace_visit_functions:
  (!p d fuel ctx fn inst s.
    EVERY (\row. FST (SND row) = fn \/ MEM (FST (SND row)) ctx.ctx_functions)
      (trace_step p d fuel ctx fn inst s)) /\
  (!p d fuel ctx fn bb s.
    EVERY (\row. FST (SND row) = fn \/ MEM (FST (SND row)) ctx.ctx_functions)
      (trace_block p d fuel ctx fn bb s)) /\
  (!p d fuel ctx fn s.
    EVERY (\row. FST (SND row) = fn \/ MEM (FST (SND row)) ctx.ctx_functions)
      (trace_blocks p d fuel ctx fn s))
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> simp[Once (cj 1 trace_defs)] >>
      Cases_on `inst.inst_opcode = INVOKE` >> gvs[] >>
      Cases_on `decode_invoke inst` >> gvs[] >>
      rename1 `decode_invoke inst = SOME pair` >> PairCases_on `pair` >>
      Cases_on `lookup_function pair0 ctx.ctx_functions` >> gvs[] >>
      rename1 `lookup_function _ _ = SOME callee` >>
      Cases_on `eval_operands pair1 s` >> gvs[] >>
      rename1 `eval_operands _ _ = SOME args` >>
      Cases_on `setup_callee callee args s` >> gvs[] >>
      drule lookup_function_MEM >> fs[EVERY_MEM] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> simp[Once (cj 2 trace_defs)] >>
      Cases_on `get_instruction bb s.vs_inst_idx` >> gvs[EVERY_APPEND] >>
      rename1 `get_instruction _ _ = SOME i` >>
      Cases_on `step_inst fuel ctx i s` >> gvs[] >>
      Cases_on `is_terminator i.inst_opcode` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> Cases_on `fuel` >> simp[Once (cj 3 trace_defs)] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> gvs[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions` >> gvs[EVERY_APPEND] >>
  rename1 `eval_phis _ _ = OK sp` >>
  Cases_on `exec_block n ctx bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  gvs[] >>
  rename1 `exec_block _ _ _ _ = OK post` >>
  Cases_on `post.vs_halted` >> gvs[]
QED

Theorem root_trace_block_walk:
  R = dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry /\
  EVERY (\g. EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions))
                   g.fn_blocks) C8.ctx_functions /\
  EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions)) root_tf.fn_blocks /\
  h < LENGTH R /\ EL h R = ((a,e,inst.inst_id),fn,inst,t) /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bt /\
  t.vs_inst_idx <= k /\ k < LENGTH bt.bb_instructions /\
  h <= h' /\ h' < LENGTH R /\
  EL h' R = ((a,e,(EL k bt.bb_instructions).inst_id),g,i,u) /\
  n <= k - t.vs_inst_idx /\
  EVERY (\x. x.inst_opcode <> INVOKE)
    (TAKE n (DROP t.vs_inst_idx bt.bb_instructions)) ==>
  h + n <= h' /\ (n < k - t.vs_inst_idx ==> h + n < h') /\
  ?v. EL (h + n) R =
        ((a,e,(EL (t.vs_inst_idx + n) bt.bb_instructions).inst_id),fn,
         EL (t.vs_inst_idx + n) bt.bb_instructions,v) /\
      v.vs_gas_readings =
        DROP (LENGTH (FILTER (\x. x.inst_opcode = GAS)
                (TAKE n (DROP t.vs_inst_idx bt.bb_instructions))))
             t.vs_gas_readings
Proof
  strip_tac >>
  `MEM ((a,e,inst.inst_id),fn,inst,t) R` by
    (simp[MEM_EL] >> qexists_tac `h` >> gvs[]) >>
  `EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions)) fn.fn_blocks` by
    (mp_tac (Q.SPECL [`[]`,`0`,`N`,`C8`,`root_tf`,`root_entry`]
                      (cj 3 trace_visit_functions)) >>
     simp[EVERY_MEM] >>
     disch_then (qspec_then `((a,e,inst.inst_id),fn,inst,t)` mp_tac) >>
     gvs[EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\x. x.inst_id) bt.bb_instructions)` by
    (imp_res_tac lookup_block_MEM >> fs[EVERY_MEM] >> metis_tac[]) >>
  `?rest. DROP h R = trace_block a e (N - e) C8 fn bt t ++ rest /\
          !id' g j u. ~MEM ((a,e,id'),g,j,u) rest` by
    (mp_tac (Q.SPECL [`[]`,`0`,`N`,`C8`,`root_tf`,`root_entry`,
                     `h`,`a`,`e`,`inst.inst_id`,`fn`,`inst`,`t`]
                      focus_row_continuation) >>
     impl_tac >- (gvs[] >> decide_tac) >>
     strip_tac >> qexists_tac `rest` >> gvs[]) >>
  qabbrev_tac `q = h' - h` >>
  `q + h = h' /\ q < LENGTH (DROP h R)` by
    (gvs[Abbr `q`, LENGTH_DROP] >> decide_tac) >>
  `EL q (DROP h R) = ((a,e,(EL k bt.bb_instructions).inst_id),g,i,u)` by
    gvs[EL_DROP] >>
  `q < LENGTH (trace_block a e (N - e) C8 fn bt t)` by
    (spose_not_then assume_tac >>
     `q < LENGTH (trace_block a e (N - e) C8 fn bt t) + LENGTH rest` by
       (qpat_assum `DROP h R = _` (mp_tac o AP_TERM ``LENGTH : list_visit list -> num``) >>
        gvs[LENGTH_DROP] >> decide_tac) >>
     `MEM ((a,e,(EL k bt.bb_instructions).inst_id),g,i,u) rest` by
       (rewrite_tac[MEM_EL] >>
        qexists_tac `q - LENGTH (trace_block a e (N - e) C8 fn bt t)` >>
        gvs[EL_APPEND_EQN] >> decide_tac) >>
     metis_tac[]) >>
  mp_tac (Q.SPECL [`a`,`e`,`N - e`,`C8`,`fn`,`bt`,`t`,`k`,`q`,`n`,`g`,`i`,`u`]
                   trace_block_walk) >>
  impl_tac >- gvs[EL_APPEND_EQN] >>
  strip_tac >>
  conj_tac >- decide_tac >>
  conj_tac >- (strip_tac >> fs[] >> decide_tac) >>
  `n < LENGTH (trace_block a e (N - e) C8 fn bt t)` by decide_tac >>
  `n + h < LENGTH R` by (gvs[LENGTH_DROP] >> decide_tac) >>
  qexists_tac `v` >>
  qpat_assum `DROP h R = _` (mp_tac o AP_TERM ``EL n : list_visit list -> list_visit``) >>
  gvs[EL_DROP, EL_APPEND_EQN, ADD_COMM]
QED

Theorem recording_arm_gas_supplier:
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
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bt /\
  t.vs_inst_idx <= jc /\ jc < LENGTH bt.bb_instructions /\
  h <= h' /\ h' <= j /\
  EL h' R = ((a,e,(EL jc bt.bb_instructions).inst_id),fn,EL jc bt.bb_instructions,u') ==>
  !bb m.
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\ m < jc /\
    (EL m bb.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) ==>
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
  qabbrev_tac `n = m - t.vs_inst_idx` >>
  `n < jc - t.vs_inst_idx /\ t.vs_inst_idx + n = m` by
    (simp[Abbr `n`] >> decide_tac) >>
  `h < LENGTH R /\ h' < LENGTH R` by decide_tac >>
  mp_tac (Q.INST [`k` |-> `jc`, `g` |-> `fn`,
                  `i` |-> `EL jc bt.bb_instructions`, `u` |-> `u'`]
            root_trace_block_walk) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  simp[] >> strip_tac >>
  `h + n < j` by decide_tac >>
  `MEM ((a,e,(EL m bt.bb_instructions).inst_id),fn,EL m bt.bb_instructions,v)
       (TAKE j R)` by
    (rewrite_tac[MEM_EL] >> qexists_tac `h + n` >> gvs[LENGTH_TAKE_EQ, EL_TAKE]) >>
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
