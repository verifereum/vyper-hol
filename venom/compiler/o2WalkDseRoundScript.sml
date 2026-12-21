Theory o2WalkDseRound
Ancestors
  deadStoreElimRefDefs deadStoreElimDefs o2DseCandidates o2DseSyntax
  cfgDefs basePtrDefs dominatorDefs memLocDefs
  venomWf venomInst unitShapeDefs While pair list

Theorem dse_ref_function_space_induct:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn) /\
  MEM space [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] /\ property fn /\
  (!ids f.
    wf_function f /\ fn_inst_wf f /\
    EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) /\ property f /\
    (!i. MEM i (fn_insts f) /\ i.inst_id IN ids ==> i.inst_outputs = []) ==>
    property (dse_single_pass ids space f)) ==>
  property (dse_ref_function_space space fn)
Proof
  strip_tac >>
  simp[dse_ref_function_space_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance initial` >>
  Cases_on `OWHILE guard advance initial` >- simp[] >>
  rename1 `OWHILE guard advance initial = SOME result` >>
  mp_tac (Q.SPECL [`guard`, `advance`, `initial`]
    (OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:ir_function # mem_loc list # bool``] |>
     Q.INST [`P` |-> `\state.
       wf_function (FST state) /\ fn_inst_wf (FST state) /\
       EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
         (fn_insts (FST state)) /\
       FST (SND state) = [] /\ cfg_analyze (FST state) = cfg_analyze fn /\
       bp_analyze (cfg_analyze fn) (FST state) = bp_analyze (cfg_analyze fn) fn /\
       property (FST state)`])) >>
  impl_tac
  >- (simp[Abbr `initial`] >> rpt strip_tac >>
      rename1 `guard current` >> PairCases_on `current` >>
      qpat_x_assum `MEM space _` (fn th => gvs[Abbr `advance`, Abbr `guard`] >> assume_tac th) >>
      `EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts current0)` by
        (simp[EVERY_MEM] >> qx_gen_tac `i` >> strip_tac >>
         qpat_assum `EVERY _ (fn_insts current0)`
           (mp_tac o Q.SPEC `i` o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
      mp_tac (Q.INST [`fn` |-> `current0`, `cfg` |-> `cfg_analyze fn`,
        `dom` |-> `dom_analyze (cfg_analyze fn) fn`,
        `bp` |-> `bp_analyze (cfg_analyze fn) fn`, `space` |-> `space`, `changed` |-> `T`]
        dse_ref_round_adapter) >>
      impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, first_assum (ACCEPT_TAC o SYM)]) >>
      strip_tac >> qpat_x_assum `next = _` SUBST_ALL_TAC >> simp[]
      >- simp[dse_single_pass_preserves_no_dload] >>
      qpat_assum `!ids f. _ ==> property (dse_single_pass ids space f)`
        (qspecl_then [`ids`, `current0`] match_mp_tac) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[MEM_EL]) >>
  disch_then (qspec_then `result` mp_tac) >> simp[] >> PairCases_on `result` >> simp[]
QED
