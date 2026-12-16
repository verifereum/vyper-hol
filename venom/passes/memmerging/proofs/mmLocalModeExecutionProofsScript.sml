(* Function replay through a local copy phase. *)
Theory mmLocalModeExecutionProofs
Ancestors
  mmLocalSafeExecutionProofs mmLocalMem2MemProofs mmLocalReplayProofs mmLocalPayloadReplayProofs
  mmLocalPhaseWfProofs mmLocalPrefix mmLocalCaptureProofs mmLocalStructureProofs mmDfgProofs mmTraceProofs
  mmScan mmCopy mmTransformSupply mmSupplyWfProofs
  venomExecutionReplayProps venomTransformStructureProps
  venomInst venomWf cfgWf stateEquiv dftGasFromListTraceDefs dftIndexedExec
  o1PassLift list rich_list
Libs
  wordsLib

Theorem mm_local_mode_function_correct:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] = SOME mode /\
  transform_block_mode_supply phase_dfg mode sk bb = (bb',sk') /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  fn_entry_state fn s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  eom < dimword (:256) /\
  EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_function fuel ctx fn s) /\
  ~(?err. run_function fuel ctx fn s = Error err) ==>
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
    (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
  EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_function fuel ctx fn' s)
Proof
  strip_tac >>
  `k <= 4` by decide_tac >>
  `fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
    ir_supply_covers_fn sk fn /\ fn_entry_label fn = fn_entry_label fn0` by
    metis_tac[mm_local_prefix_structure] >>
  `mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk')` by
    (qpat_assum `EL _ _ = SOME _` (fn eq => simp[NoAsms, eq, mm_local_phase_def]) >>
     first_assum ACCEPT_TAC) >>
  `fn_entry_label fn' = fn_entry_label fn0` by
    metis_tac[mm_local_phase_structure] >>
  `MEM (SOME mode) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])` by
    (`k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> gvs[]) >>
  qabbrev_tac `is = bb.bb_instructions` >>
  qabbrev_tac `gs = (scan_block phase_dfg mode bb).ss_flushed` >>
  qabbrev_tac `rs = rep_map_of_groups is gs` >>
  qabbrev_tac `deleted = {v | (?q. MEM q is /\ MEM v q.inst_outputs) /\
    ~(?q. MEM q bb'.bb_instructions /\ MEM v q.inst_outputs)}` >>
  qabbrev_tac `excluded = {v | ~MEM v sk.irs_used_vars \/ v IN deleted}` >>
  qabbrev_tac `h = phi_prefix_length is` >>
  qabbrev_tac `R = \a b. state_equiv excluded
    (a with vs_inst_idx := 0) (b with vs_inst_idx := 0)` >>
  qabbrev_tac `P = \((p,d,id),f,i,t):list_visit.
    p = [] ==> mm_mem_ok L eom ctx f i t` >>
  mp_tac (Q.INST [`cc` |-> `bb'`] mm_local_copy_execution_chunks) >>
  (impl_tac >- simp[Abbr `is`, Abbr `gs`, Abbr `rs`, Abbr `deleted`, Abbr `excluded`]) >>
  disch_then (qx_choose_then `ns` (qx_choose_then `chunk` strip_assume_tac)) >>
  `!i. mm_zero_write fn i ==> mm_zero_write fn' i` by
    (rpt strip_tac >>
     qpat_assum `fn = _` (fn th => qpat_assum `mm_zero_write fn i`
       (assume_tac o REWRITE_RULE [th])) >>
     mp_tac (Q.INST [`chunk` |-> `chunk:instruction -> instruction list`]
       mm_local_copy_zero_write) >>
     simp[Abbr `is`, Abbr `gs`, Abbr `rs`]) >>
  `EVERY (\i. i.inst_opcode = PHI ==>
    !v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) bb.bb_instructions` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `chunk i = [i]` by
       (mp_tac (Q.INST [`chunk` |-> `chunk:instruction -> instruction list`]
          mm_local_copy_chunk_other_opcode) >>
        (impl_tac >- (simp[Abbr `is`, Abbr `gs`, Abbr `rs`] >>
          Cases_on `mode` >> simp[mode_copy_opcode_def, mode_load_opcode_def])) >>
        simp[]) >>
     qpat_assum `!i v. _ /\ chunk i = [i] /\ _ ==> _` (qspecl_then [`i`,`v`] mp_tac) >>
     simp[Abbr `is`]) >>
  `!cb i v. MEM cb fn0.fn_blocks /\ cb.bb_label <> bb.bb_label /\
    MEM i cb.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded` by
    (rpt gen_tac >> strip_tac >>
     `MEM v supply.irs_used_vars` by
       metis_tac[venomTransformStructurePropsTheory.supply_operand] >>
     `MEM v sk.irs_used_vars` by metis_tac[mm_local_prefix_used_vars_mono] >>
     `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
       metis_tac[mm_local_prefix_wf_last, wf_ssa_def] >>
     `~MEM i (EL index fn0.fn_blocks).bb_instructions` by
       (strip_tac >>
        mp_tac (Q.INST [`fn` |-> `fn0`, `a` |-> `cb`,
           `b` |-> `EL index fn0.fn_blocks`, `inst` |-> `i`]
          venomWfPropsTheory.wf_function_instruction_block) >>
        simp[EL_MEM] >> metis_tac[]) >>
     `MEM i (fn_insts fn0) /\ MEM v (venomInst$inst_uses i)` by
       metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,
         venomWfPropsTheory.operand_var_in_inst_uses] >>
     mp_tac (Q.INST [`cc` |-> `bb'`, `t` |-> `sk'`]
       mm_local_mode_demands_exclude_deleted) >>
     (impl_tac >- simp[Abbr `is`, Abbr `deleted`]) >> strip_tac >>
     `v NOTIN deleted` by
       (qpat_assum `!u v. MEM u (fn_insts _) /\ _ /\ _ ==> _`
         (qspecl_then [`i`,`v`] mp_tac) >> simp[]) >>
     simp[Abbr `excluded`]) >>
  `MEM bb fn.fn_blocks` by
    (simp[MEM_EL] >> qexists `index` >> simp[EL_LUPDATE]) >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) is)` by
    (simp[Abbr `is`] >> metis_tac[mm_local_prefix_wf_id_distinct]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP h is)` by
    (simp[Abbr `h`,Abbr `is`] >>
     irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >>
     qpat_x_assum `bb_well_formed bb` mp_tac >>
     pure_rewrite_tac[bb_well_formed_def] >> strip_tac >>
     first_assum MATCH_ACCEPT_TAC) >>
  `FLAT (MAP chunk (TAKE h is)) = TAKE h is` by
    (mp_tac (Q.INST [`chunk` |-> `chunk:instruction -> instruction list`]
       mm_local_copy_chunk_phi_prefix) >>
     simp[Abbr `h`, Abbr `is`, Abbr `gs`, Abbr `rs`]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP chunk (DROP h is)))` by
    (simp[EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     qx_gen_tac `i` >> qx_gen_tac `q` >> rpt strip_tac >>
     `MEM q is` by (drule MEM_DROP_IMP >> simp[]) >>
     qpat_assum `!i. MEM i is ==> ?es es'. _` (qspec_then `q` (fn imp =>
       qpat_assum `MEM q is` (qx_choose_then `es` (qx_choose_then `es'` strip_assume_tac)
         o MATCH_MP imp))) >>
     `i = q` by
       (qspecl_then [`mode`, `ns`, `rs`, `es`, `q`, `chunk q`, `es'`, `i`] mp_tac
          apply_groups_inst_supply_phi_origin >> simp[]) >>
     qpat_x_assum `i = q` SUBST_ALL_TAC >>
     qpat_assum `EVERY _ (DROP h is)` (qspec_then `q` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[]) >>
  `bb'.bb_instructions = TAKE h is ++ FLAT (MAP chunk (DROP h is))` by
    (`FLAT (MAP chunk (TAKE h is ++ DROP h is)) = bb'.bb_instructions` by
       (pure_rewrite_tac[TAKE_DROP] >> simp[]) >>
     qpat_x_assum `FLAT (MAP chunk (_ ++ _)) = _`
       (mp_tac o REWRITE_RULE [MAP_APPEND, FLAT_APPEND]) >> simp[]) >>
  `phi_prefix_length bb'.bb_instructions = h /\
    (!z. eval_phis z bb'.bb_instructions = eval_phis z bb.bb_instructions)` by
    (`EVERY (\i. i.inst_opcode = PHI) (TAKE h is)` by
       simp[Abbr `h`, analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
     `phi_prefix_length (TAKE h is) = h` by
       (mp_tac (Q.SPECL [`TAKE h is`, `DROP h is`]
          dftIndexedExecTheory.dft_phi_prefix_append) >>
        simp[TAKE_DROP, Abbr `h`]) >>
     conj_tac >- simp[dftIndexedExecTheory.dft_phi_prefix_append] >>
     gen_tac >>
     qpat_assum `bb'.bb_instructions = TAKE h is ++ _` (fn th => REWRITE_TAC [th]) >>
     qspecl_then [`TAKE h is`, `DROP h is`, `z`] mp_tac
       dftIndexedExecTheory.dft_eval_phis_append >>
     pure_rewrite_tac[TAKE_DROP] >>
     fs[dftIndexedExecTheory.dft_eval_phis_append, Abbr `is`]) >>
  qpat_x_assum `bb'.bb_instructions = TAKE h is ++ _` kall_tac >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_wf_last,wf_ssa_def] >>
  `bb'.bb_label = bb.bb_label` by
    metis_tac[mmSupplyWfProofsTheory.transform_block_mode_supply_label] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn0.fn_blocks)` by
    fs[wf_function_def,venomInstTheory.fn_labels_def] >>
  `!lbl. lookup_block lbl fn.fn_blocks =
    if lbl = bb.bb_label then SOME bb else lookup_block lbl fn0.fn_blocks` by
    (gen_tac >> qspecl_then [`fn0.fn_blocks`,`index`,`bb`,`lbl`] mp_tac
       venomTransformStructurePropsTheory.lookup_block_lupdate >> simp[]) >>
  `!lbl. lookup_block lbl fn'.fn_blocks =
    if lbl = bb.bb_label then SOME bb' else lookup_block lbl fn0.fn_blocks` by
    (gen_tac >> qspecl_then [`fn0.fn_blocks`,`index`,`bb'`,`lbl`] mp_tac
       venomTransformStructurePropsTheory.lookup_block_lupdate >> simp[]) >>
  `!n d a b. R a b /\ EVERY P (trace_blocks [] d n ctx fn a) /\
    ~(?err. run_blocks n ctx fn a = Error err) ==>
    lift_result R (execution_equiv excluded) revert_equiv
      (run_blocks n ctx fn a) (run_blocks n ctx fn' b) /\
    EVERY P (trace_blocks [] d n ctx fn' b)` suffices_by
  (strip_tac >> mp_tac (Q.INST [`Q` |-> `P`,`Rt` |-> `execution_equiv excluded`,
    `Ra` |-> `revert_equiv`] venomExecutionReplayPropsTheory.function_pair) >>
  (impl_tac >- (asm_rewrite_tac[] >>
    simp[Abbr `R`,state_equiv_def,execution_equiv_def,
      stateFrameTheory.execution_frame_def,venomStateTheory.lookup_var_def])) >>
  disch_then (qspecl_then [`fuel`,`s`,`s`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >>
    simp[Abbr `R`,state_equiv_def,execution_equiv_def])) >>
  simp[Abbr `P`] >> metis_tac[venomExecutionReplayPropsTheory.function_forget_vars]) >>
    (mp_tac (Q.INST [`Q` |-> `P`, `Rt` |-> `execution_equiv excluded`,
       `Ra` |-> `revert_equiv`] venomExecutionReplayPropsTheory.blocks_pair) >>
     (impl_tac >- (conj_tac
     >- simp[Abbr `R`,state_equiv_def,execution_equiv_def,
          stateFrameTheory.execution_frame_def,venomStateTheory.lookup_var_def] >>
     map_every qx_gen_tac [`fuel1`,`d`,`a`,`b`,`cb`] >> strip_tac >>
     `a.vs_current_bb = b.vs_current_bb` by fs[Abbr `R`,state_equiv_def] >>
     `a.vs_current_bb = cb.bb_label` by
       metis_tac[venomExecProofsTheory.lookup_block_label] >>
     Cases_on `a.vs_current_bb <> bb.bb_label`
     >- (     `b.vs_current_bb <> bb.bb_label` by metis_tac[] >>
     `lookup_block a.vs_current_bb fn0.fn_blocks = SOME cb` by
       (qpat_x_assum `lookup_block a.vs_current_bb fn.fn_blocks = SOME cb` mp_tac >> simp[]) >>
     `MEM cb fn0.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
     `lookup_block b.vs_current_bb fn'.fn_blocks = SOME cb` by
       (qpat_assum `!lbl. lookup_block lbl fn'.fn_blocks = _`
         (qspec_then `b.vs_current_bb` mp_tac) >> simp[] >> metis_tac[]) >>
     qexists_tac `cb` >> simp[] >>
     mp_tac (Q.INST [`s` |-> `a`,`t` |-> `b`,`fuel` |-> `fuel1`,`bb` |-> `cb`, `L` |-> `L`]
       venomExecutionReplayPropsTheory.same_run_block_correct) >>
     (impl_tac >- (asm_rewrite_tac[] >> fs[Abbr `R`,Abbr `P`] >> metis_tac[])) >>
     simp[Abbr `R`,Abbr `P`]) >>
     `a.vs_current_bb = bb.bb_label` by fs[] >>
     `lookup_block a.vs_current_bb fn.fn_blocks = SOME bb` by
           (qpat_assum `!lbl. lookup_block lbl fn.fn_blocks = _`
             (fn th => pure_rewrite_tac[SPEC ``a.vs_current_bb`` th]) >>
            asm_rewrite_tac[]) >>
         `cb = bb` by metis_tac[optionTheory.SOME_11] >>
         qpat_x_assum `cb = bb` SUBST_ALL_TAC >>
         `b.vs_current_bb = bb.bb_label` by metis_tac[] >>
         qexists_tac `bb'` >> conj_tac
         >- (qpat_assum `!lbl. lookup_block lbl fn'.fn_blocks = _`
               (fn th => pure_rewrite_tac[SPEC ``b.vs_current_bb`` th]) >>
             qpat_assum `b.vs_current_bb = bb.bb_label`
               (fn th => rewrite_tac[th])) >>
         mp_tac (Q.INST [`s` |-> `a`, `t` |-> `b`, `fuel` |-> `fuel1`,
           `d` |-> `SUC d`, `Rt` |-> `execution_equiv excluded`,
           `Ra` |-> `revert_equiv`] venomExecutionReplayPropsTheory.run_block_pair) >>
         (impl_tac >- (conj_tac >- first_assum MATCH_ACCEPT_TAC >>
           qx_gen_tac `sp` >> strip_tac >>
           `?tp. eval_phis b bb.bb_instructions = OK tp /\
             state_equiv excluded (sp with vs_inst_idx := h) (tp with vs_inst_idx := h)` by
             (irule venomExecutionReplayPropsTheory.phi_entry_pair >> fs[Abbr `R`] >> metis_tac[]) >>
           qexists_tac `tp` >> conj_tac >- metis_tac[] >>
           `sp.vs_current_bb = bb.bb_label` by
             metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
           `EVERY (\((p,d',id),f,i,t). p=[] ==> mm_mem_ok L eom ctx f i t)
             (trace_block [] (SUC d) fuel1 ctx fn bb (sp with vs_inst_idx := h))` by
             (mp_tac (Q.INST [`p` |-> `[]`,`s` |-> `a`,`fuel` |-> `fuel1`]
               dftGasFromListTraceDefsTheory.trace_blocks_enter) >>
              (impl_tac >- asm_rewrite_tac[]) >>
              disch_then (fn th =>
                qpat_x_assum `EVERY P (trace_blocks _ _ _ _ _ _)`
                  (mp_tac o REWRITE_RULE [th])) >>
              simp[Abbr `P`,Abbr `h`,Abbr `is`,EVERY_APPEND]) >>
           `~(?err. exec_block fuel1 ctx bb (sp with vs_inst_idx := h) = Error err)` by
             (qpat_x_assum `~(?err. run_block fuel1 ctx bb a = Error err)` mp_tac >>
              simp[venomExecSemanticsTheory.run_block_def,Abbr `h`,Abbr `is`]) >>
           Cases_on `mode = Mem2Mem`
           >- (qpat_x_assum `mode = Mem2Mem` SUBST_ALL_TAC >>
               conj_tac
               >- (mp_tac (Q.INST [`s` |-> `sp with vs_inst_idx := h`,
                     `t0` |-> `tp with vs_inst_idx := h`, `fuel` |-> `fuel1`,
                     `d` |-> `SUC d`, `L` |-> `L`] mm_local_mem2mem_post_phi_result) >>
                   (impl_tac >- (simp[Abbr `is`, Abbr `deleted`, Abbr `excluded`, Abbr `h`] >>
                    qpat_assum `~(?err. exec_block fuel1 ctx bb _ = Error err)`
                      mp_tac >> simp[])) >>
                   simp[Abbr `R`]) >>
               mp_tac (Q.INST [`s` |-> `sp with vs_inst_idx := h`,
                 `t0` |-> `tp with vs_inst_idx := h`, `fuel` |-> `fuel1`,
                 `d` |-> `SUC d`, `L` |-> `L`] mm_local_mem2mem_post_phi_trace) >>
               (impl_tac >- (simp[Abbr `is`, Abbr `deleted`, Abbr `excluded`, Abbr `h`] >>
                    qpat_assum `~(?err. exec_block fuel1 ctx bb _ = Error err)`
                      mp_tac >> simp[])) >>
               simp[Abbr `P`]) >>
           `mode IN {CalldataMerge;DloadMerge}` by (Cases_on `mode` >> gvs[]) >>
           `!j u v. u.vs_current_bb = bb.bb_label /\ u.vs_inst_idx = j /\
             v.vs_current_bb = bb.bb_label /\
             v.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE j is))) /\
             in_revert_forward fn u ==> in_revert_forward fn' v` by
             (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
              qpat_x_assum `fn = _` SUBST_ALL_TAC >>
              qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
              mp_tac (Q.INST [`n` |-> `j`, `pre` |-> `FLAT (MAP (chunk:instruction -> instruction list)
                (TAKE j bb.bb_instructions))`, `s` |-> `u:venom_state`, `t` |-> `v:venom_state`]
                mm_local_prefix_in_revert_forward) >>
              simp[Abbr `is`, Abbr `gs`, Abbr `rs`]) >>
           mp_tac (Q.INST [`s` |-> `sp with vs_inst_idx := h`,
             `t0` |-> `tp with vs_inst_idx := h`, `fuel` |-> `fuel1`,
             `d` |-> `SUC d`, `L` |-> `L`,
             `chunk` |-> `chunk:instruction -> instruction list`]
             mm_local_payload_post_phi_pair_if_forward) >>
           (impl_tac >-
             (`is = bb.bb_instructions /\ gs = (scan_block phase_dfg mode bb).ss_flushed /\
               rs = rep_map_of_groups is gs /\ h = phi_prefix_length is /\
               deleted = {v | (?q. MEM q is /\ MEM v q.inst_outputs) /\
                              ~(?q. MEM q bb'.bb_instructions /\ MEM v q.inst_outputs)} /\
               excluded = {v | ~MEM v sk.irs_used_vars \/ v IN deleted}` by
                simp[Abbr `is`, Abbr `gs`, Abbr `rs`, Abbr `h`, Abbr `deleted`, Abbr `excluded`] >>
              `(sp with vs_inst_idx := h).vs_inst_idx = h /\
               (sp with vs_inst_idx := h).vs_current_bb = bb.bb_label` by
                (simp[NoAsms] >> first_assum ACCEPT_TAC) >>
              asm_rewrite_tac[])) >>
           simp[Abbr `R`, Abbr `P`])) >> simp[])) >> simp[])
QED
