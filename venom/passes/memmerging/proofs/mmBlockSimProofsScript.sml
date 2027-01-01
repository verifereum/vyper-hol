(* Correctness of the ordered supply-threaded memory merging pass. *)
Theory mmBlockSimProofs
Ancestors
  mmCorrectnessProofs mmTraceProofs mmDloadProofs mmLocalScanProofs mmLocalPrefix
  mmLocalStructureProofs unitMemInv
  mmSupplyWalkWfProofs mmSupplyWfProofs mmLocalPayloadExecutionProofs
  mmTransformSupply dftCorrectnessFinal passSimulationDefs passSimulationProofs
  stateEquiv stateEquivProofs cfgWf mmWfProofs venomInst venomWf irSupply list rich_list

Theorem mm_result_refl[local]:
  !r. lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv r r
Proof
  Cases >> simp[lift_result_def, state_equiv_refl,
                execution_equiv_refl, revert_equiv_def]
QED

Theorem mm_result_trans[local]:
  !r1 r2 r3.
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv r1 r2 /\
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv r2 r3 ==>
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv r1 r3
Proof
  rpt strip_tac >> irule lift_result_trans_proof >>
  metis_tac[state_equiv_trans, execution_equiv_trans, revert_equiv_def]
QED

Theorem mm_result_no_error[local]:
  !r1 r2.
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv r1 r2 /\
  ~(?e. r1 = Error e) ==> ~(?e. r2 = Error e)
Proof
  Cases >> Cases >> simp[lift_result_def]
QED

Theorem mm_entry_state_transport[local]:
  fn_entry_state fn s /\ fn_entry_label fn' = fn_entry_label fn ==>
  fn_entry_state fn' s
Proof
  simp[o1PassLiftTheory.fn_entry_state_def]
QED

Triviality mm_fields_result_refl:
  lift_result (state_equiv UNIV) (execution_equiv UNIV)
    (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests) r r
Proof
  irule lift_result_refl_proof >> simp[state_equiv_refl, execution_equiv_refl]
QED

Triviality mm_fields_result_trans:
  lift_result (state_equiv UNIV) (execution_equiv UNIV)
    (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests) r1 r2 /\
  lift_result (state_equiv UNIV) (execution_equiv UNIV)
    (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests) r2 r3 ==>
  lift_result (state_equiv UNIV) (execution_equiv UNIV)
    (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests) r1 r3
Proof
  rpt strip_tac >> irule lift_result_trans_proof >>
  metis_tac[state_equiv_trans, execution_equiv_trans]
QED

Theorem mm_local_prefix_correct[local]:
  !k fn0 supply index bb sk.
  k <= 4 /\ fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  fn_inst_wf (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  wf_function (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  wf_ssa (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  all_reachable (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  ir_supply_covers_fn sk (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  fn_entry_label (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) = fn_entry_label fn0 /\
  (EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn0) ==> EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks))) /\
  (!fuel ctx eom s L.
    fn_entry_state fn0 s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
    (EL index fn0.fn_blocks).bb_label NOTIN L /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
      (trace_function fuel ctx fn0 s) ==>
    (~(?err. run_function fuel ctx fn0 s = Error err) ==>
      lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
            (run_function fuel ctx fn0 s)
            (run_function fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s) /\
          EVERY (\((p,d,id),f,i,t). p = [] ==>
            mm_mem_ok ((EL index fn0.fn_blocks).bb_label INSERT L) eom ctx f i t)
            (trace_function fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s)) /\
    ((EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn0)) ==>
      lift_result (state_equiv UNIV) (execution_equiv UNIV) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
            (run_function fuel ctx fn0 s)
            (run_function fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s) /\
          EVERY (\((p,d,id),f,i,t). p = [] ==>
            mm_mem_ok ((EL index fn0.fn_blocks).bb_label INSERT L) eom ctx f i t)
            (trace_function fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s) /\
        gas_events_blocks fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s =
          gas_events_blocks fuel ctx fn0 s))
Proof
  Induct_on `k`
  >- (simp[mm_local_prefix_zero] >> rpt strip_tac >>
      gvs[LUPDATE_SAME, mm_result_refl, mm_fields_result_refl] >>
      irule mm_root_trace_mem_ok_mono >> qexists_tac `L` >> simp[pred_setTheory.SUBSET_DEF]) >>
  rpt gen_tac >> strip_tac >>
  `k < 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `_ = (b,t)` >>
  first_x_assum (qspecl_then [`fn0`,`supply`,`index`,`b`,`t`] mp_tac) >>
  simp[] >> strip_tac >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
     (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
     (b,t) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  qspecl_then [`fn0`,`supply`,`index`,`k`] mp_tac mm_local_stage_correct >>
  simp[] >> strip_tac >> asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `k = 0`
  >- (gvs[mm_local_prefix_zero, LUPDATE_SAME] >>
      qpat_assum `!fuel ctx eom s L. _ /\ _ /\ _ /\ _ ==> _`
        (qspecl_then [`fuel`, `ctx`, `eom`, `s`, `L`] mp_tac) >> simp[]) >>
  qpat_assum `!fuel ctx eom s L. fn_entry_state fn0 s /\ _ ==> _`
    (qspecl_then [`fuel`, `ctx`, `eom`, `s`, `L`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `fn_entry_state (fn0 with fn_blocks := LUPDATE b index fn0.fn_blocks) s`
    by metis_tac[mm_entry_state_transport] >>
  conj_tac >> strip_tac
  >- (`~(?err. run_function fuel ctx (fn0 with fn_blocks := LUPDATE b index fn0.fn_blocks) s = Error err)`
        by metis_tac[mm_result_no_error] >>
      qpat_assum `!fuel ctx eom s L. fn_entry_state (fn0 with fn_blocks := LUPDATE b index fn0.fn_blocks) s /\ _ ==> _`
        (qspecl_then [`fuel`, `ctx`, `eom`, `s`, `(EL index fn0.fn_blocks).bb_label INSERT L`] mp_tac) >>
      impl_tac >- metis_tac[] >>
      disch_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [pred_setTheory.INSERT_INSERT]) >>
      fs[] >> irule mm_result_trans >>
      qexists_tac `run_function fuel ctx (fn0 with fn_blocks := LUPDATE b index fn0.fn_blocks) s` >>
      asm_rewrite_tac[] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts (fn0 with fn_blocks := LUPDATE b index fn0.fn_blocks))` by metis_tac[] >>
  qpat_assum `!fuel ctx eom s L. fn_entry_state (fn0 with fn_blocks := LUPDATE b index fn0.fn_blocks) s /\ _ ==> _`
    (qspecl_then [`fuel`, `ctx`, `eom`, `s`, `(EL index fn0.fn_blocks).bb_label INSERT L`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [pred_setTheory.INSERT_INSERT]) >>
  fs[] >> irule mm_fields_result_trans >>
  qexists_tac `run_function fuel ctx (fn0 with fn_blocks := LUPDATE b index fn0.fn_blocks) s` >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem mm_local_supply_correct[local]:
  !fn0 supply index bb sk.
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  transform_block_supply (dfg_build_function fn0) supply (EL index fn0.fn_blocks) = (bb,sk) ==>
  fn_inst_wf (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  wf_function (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  wf_ssa (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  all_reachable (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  ir_supply_covers_fn sk (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) /\
  fn_entry_label (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) = fn_entry_label fn0 /\
  (EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn0) ==> EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks))) /\
  (!fuel ctx eom s L.
    fn_entry_state fn0 s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
    (EL index fn0.fn_blocks).bb_label NOTIN L /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
      (trace_function fuel ctx fn0 s) ==>
    (~(?err. run_function fuel ctx fn0 s = Error err) ==>
      lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
            (run_function fuel ctx fn0 s)
            (run_function fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s) /\
          EVERY (\((p,d,id),f,i,t). p = [] ==>
            mm_mem_ok ((EL index fn0.fn_blocks).bb_label INSERT L) eom ctx f i t)
            (trace_function fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s)) /\
    ((EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn0)) ==>
      lift_result (state_equiv UNIV) (execution_equiv UNIV) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
            (run_function fuel ctx fn0 s)
            (run_function fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s) /\
          EVERY (\((p,d,id),f,i,t). p = [] ==>
            mm_mem_ok ((EL index fn0.fn_blocks).bb_label INSERT L) eom ctx f i t)
            (trace_function fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s) /\
        gas_events_blocks fuel ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s =
          gas_events_blocks fuel ctx fn0 s))
Proof
  rpt gen_tac >> strip_tac >>
  fs[mm_local_supply_prefix] >>
  qspec_then `4` (qspecl_then [`fn0`,`supply`,`index`] mp_tac)
    mm_local_prefix_correct >>
  simp[] >> metis_tac[]
QED

Theorem mm_same_labels_at[local]:
  fn_labels fn' = fn_labels fn /\ index < LENGTH fn.fn_blocks ==>
  index < LENGTH fn'.fn_blocks /\
  (EL index fn'.fn_blocks).bb_label = (EL index fn.fn_blocks).bb_label
Proof
  simp[fn_labels_def, Once LIST_EQ_REWRITE] >> strip_tac >>
  `index < LENGTH fn'.fn_blocks` by decide_tac >>
  qpat_assum `!i. _ ==> EL _ _ = EL _ _` (qspec_then `index` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `index < LENGTH fn.fn_blocks` (fn old_bound =>
    qpat_assum `index < LENGTH fn'.fn_blocks` (fn new_bound =>
      disch_then (ACCEPT_TAC o SIMP_RULE (srw_ss()) [EL_MAP, old_bound, new_bound])))
QED

Theorem mm_dload_fold_correct[local]:
  !ids fn supply fn' supply'.
    fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
    ir_supply_covers_fn supply fn /\ index < LENGTH fn.fn_blocks /\
    ALL_DISTINCT ids /\
    (!id. MEM id ids ==> ?li. MEM li (EL index fn.fn_blocks).bb_instructions /\
      li.inst_id = id /\ li.inst_opcode = DLOAD) /\
    FOLDL (mm_merge_dload
      (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)) index)
      (fn,supply) ids = (fn',supply') /\
    fn_entry_state fn s /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
      (trace_function fuel ctx fn s) /\
    ~(?err. run_function fuel ctx fn s = Error err) ==>
    fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
    ir_supply_covers_fn supply' fn' /\ fn_labels fn' = fn_labels fn /\
    fn_entry_state fn' s /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
      (trace_function fuel ctx fn' s) /\
    ~(?err. run_function fuel ctx fn' s = Error err) /\
    lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
      (run_function fuel ctx fn s) (run_function fuel ctx fn' s)
Proof
  Induct >- simp[mm_result_refl] >>
  pure_rewrite_tac[FOLDL, ALL_DISTINCT, MEM] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!id. _ ==> ?li. _` (qspec_then `h`
    (strip_assume_tac o SIMP_RULE bool_ss [])) >>
  qabbrev_tac `mid = mm_merge_dload
      (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)) index (fn,supply) h` >>
  Cases_on `mid` >>
  qpat_x_assum `Abbrev _` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  rename1 `(mid,st) = mm_merge_dload _ _ _ _` >>
  qpat_x_assum `(_,_) = mm_merge_dload _ _ _ _` (fn th =>
    assume_tac (SYM th) >>
    qpat_x_assum `FOLDL _ _ _ = _` (assume_tac o REWRITE_RULE [SYM th])) >>
  `mm_merge_dload
    (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st))
    index (fn,supply) li.inst_id = (mid,st)` by
    (qpat_assum `mm_merge_dload _ _ _ h = _` (mp_tac o REWRITE_RULE [LET_THM]) >>
     asm_rewrite_tac[]) >>
  drule_all_then (qspec_then `L` (map_every assume_tac o CONJUNCTS)) mm_dload_visit_correct >>
  qpat_assum `!fuel ctx eom s. fn_entry_state fn s /\ _ ==> _`
    (qspecl_then [`fuel`, `ctx`, `eom`, `s`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `fn_entry_state mid s` by metis_tac[mm_entry_state_transport] >>
  `~(?err. run_function fuel ctx mid s = Error err)` by metis_tac[mm_result_no_error] >>
  `index < LENGTH mid.fn_blocks` by metis_tac[mm_same_labels_at] >>
  `!id. MEM id ids ==> ?li. MEM li (EL index mid.fn_blocks).bb_instructions /\
       li.inst_id = id /\ li.inst_opcode = DLOAD` by
    (`mm_supply_wf_inv supply fn` by metis_tac[wf_ssa_def, mm_supply_wf_inv_init] >>
     `MEM li (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts, EL_MEM] >>
     mp_tac (Q.INST [`n` |-> `index`, `s` |-> `supply`, `fn'` |-> `mid`,
       `t` |-> `st`] mm_merge_dload_supply_wf) >>
     (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
     qx_gen_tac `id` >> strip_tac >>
     qpat_assum `!id. _ ==> ?li. _` (qspec_then `id` mp_tac) >>
     (impl_tac >- (disj2_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (qx_choose_then `other` strip_assume_tac) >>
     qpat_assum `!i. _ /\ _ /\ i.inst_id <> li.inst_id ==> _` (qspec_then `other` mp_tac) >>
     (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >>
     asm_rewrite_tac[]) >>
  qpat_assum `!fn supply fn' supply'. _`
    (qspecl_then [`mid`, `st`, `fn'`, `supply'`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  asm_rewrite_tac[] >>
  irule mm_result_trans >> qexists_tac `run_function fuel ctx mid s` >> asm_rewrite_tac[]
QED

Theorem mm_visit_correct[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn supply fn /\ index < LENGTH fn.fn_blocks /\
  supply_step (fn,supply) index = (fn',sk) /\
  (EL index fn.fn_blocks).bb_label NOTIN L /\
  fn_entry_state fn s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_function fuel ctx fn s) ==>
  (~(?err. run_function fuel ctx fn s = Error err) ==>
    fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
      ir_supply_covers_fn sk fn' /\ fn_entry_state fn' s /\
      MAP (\b. b.bb_label) fn'.fn_blocks = MAP (\b. b.bb_label) fn.fn_blocks /\
      EVERY (\((p,d,id),f,i,t). p = [] ==>
          mm_mem_ok ((EL index fn.fn_blocks).bb_label INSERT L) eom ctx f i t)
        (trace_function fuel ctx fn' s) /\
      ~(?err. run_function fuel ctx fn' s = Error err) /\
      lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
        (run_function fuel ctx fn s) (run_function fuel ctx fn' s)) /\
  (EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn) ==>
    fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
      ir_supply_covers_fn sk fn' /\ fn_entry_state fn' s /\
      MAP (\b. b.bb_label) fn'.fn_blocks = MAP (\b. b.bb_label) fn.fn_blocks /\
      EVERY (\((p,d,id),f,i,t). p = [] ==>
          mm_mem_ok ((EL index fn.fn_blocks).bb_label INSERT L) eom ctx f i t)
        (trace_function fuel ctx fn' s) /\
      lift_result (state_equiv UNIV) (execution_equiv UNIV) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
        (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
      gas_events_blocks fuel ctx fn' s =
        gas_events_blocks fuel ctx fn s /\
      EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
          (fn_insts fn'))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `ids = MAP (\i. i.inst_id)
    (FILTER (\i. i.inst_opcode = DLOAD) (EL index fn.fn_blocks).bb_instructions)` >>
  qpat_x_assum `supply_step _ _ = _` mp_tac >>
  simp[supply_step_def] >>
  pairarg_tac >> simp[] >>
  Cases_on `transform_block_supply (dfg_build_function updated) s1 (EL index updated.fn_blocks)` >>
  rename1 `transform_block_supply _ _ _ = (cc,t)` >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn)`
  >- (`ids = []` by
        (fs[Abbr `ids`,FILTER_EQ_NIL,EVERY_MEM] >>
         metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,EL_MEM]) >>
      `updated = fn /\ s1 = supply` by fs[Abbr `ids`] >> gvs[] >>
      qspecl_then [`fn`,`s1`,`index`,`cc`,`sk`] mp_tac mm_local_supply_correct >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qpat_assum `!fuel ctx eom s L. fn_entry_state fn s /\ _ ==> _`
        (qspecl_then [`fuel`,`ctx`,`eom`,`s`,`L`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      `cc.bb_label = (EL index fn.fn_blocks).bb_label` by
        metis_tac[transform_block_supply_label] >>
      `MAP (\b. b.bb_label) (LUPDATE cc index fn.fn_blocks) = MAP (\b. b.bb_label) fn.fn_blocks` by
        (`EL index (MAP (\b. b.bb_label) fn.fn_blocks) = cc.bb_label` by simp[EL_MAP] >>
         simp[NoAsms,LUPDATE_MAP] >>
         qpat_assum `EL index (MAP _ _) = cc.bb_label` (fn eq => pure_rewrite_tac[GSYM eq]) >>
         simp[LUPDATE_SAME]) >>
      `fn_entry_state (fn with fn_blocks := LUPDATE cc index fn.fn_blocks) s`
        by metis_tac[mm_entry_state_transport] >>
      `lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
        (run_function fuel ctx fn s) (run_function fuel ctx (fn with fn_blocks := LUPDATE cc index fn.fn_blocks) s)` by
        (irule lift_result_mono_proof >>
         qexistsl [`\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests`,
           `state_equiv UNIV`,`execution_equiv UNIV`] >> fs[revert_equiv_def]) >>
      fs[] >> metis_tac[mm_result_no_error]) >>
  simp[] >> strip_tac >>
  `ALL_DISTINCT ids /\
   (!id. MEM id ids ==> ?li. MEM li (EL index fn.fn_blocks).bb_instructions /\
      li.inst_id = id /\ li.inst_opcode = DLOAD)` by
    (simp[Abbr `ids`, MEM_MAP, MEM_FILTER] >>
     conj_tac >- (fs[wf_function_def] >>
       metis_tac[venomFnInstsProofsTheory.fn_inst_ids_block_distinct, EL_MEM,
         sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]) >>
     metis_tac[]) >>
  mp_tac (Q.SPECL [`ids`, `fn`, `supply`, `updated`, `s1`] mm_dload_fold_correct) >>
  (impl_tac >- (asm_rewrite_tac[] >> fs[Abbr `ids`])) >> strip_tac >>
  `index < LENGTH updated.fn_blocks /\
   (EL index updated.fn_blocks).bb_label = (EL index fn.fn_blocks).bb_label` by
    metis_tac[mm_same_labels_at] >>
  qspecl_then [`updated`, `s1`, `index`, `cc`, `t`] mp_tac mm_local_supply_correct >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_assum `!fuel ctx eom s L. fn_entry_state updated s /\ _ ==> _`
    (qspecl_then [`fuel`, `ctx`, `eom`, `s`, `L`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >> fs[] >>
  `cc.bb_label = (EL index updated.fn_blocks).bb_label` by
    metis_tac[transform_block_supply_label] >>
  `fn_labels (updated with fn_blocks := LUPDATE cc index updated.fn_blocks) = fn_labels fn` by
    (`EL index (MAP (\b. b.bb_label) updated.fn_blocks) = cc.bb_label` by simp[EL_MAP] >>
     qpat_assum `fn_labels updated = fn_labels fn` (fn eq => pure_rewrite_tac[GSYM eq]) >>
     simp[NoAsms, fn_labels_def, LUPDATE_MAP] >>
     qpat_assum `EL index (MAP _ _) = cc.bb_label` (fn eq => pure_rewrite_tac[GSYM eq]) >>
     simp[LUPDATE_SAME]) >>
  `fn_entry_state (updated with fn_blocks := LUPDATE cc index updated.fn_blocks) s`
    by metis_tac[mm_entry_state_transport] >>
  `~(?err. run_function fuel ctx
      (updated with fn_blocks := LUPDATE cc index updated.fn_blocks) s = Error err)`
    by metis_tac[mm_result_no_error] >>
  gvs[GSYM fn_labels_def] >>
  irule mm_result_trans >> qexists_tac `run_function fuel ctx updated s` >> asm_rewrite_tac[]
QED

Theorem mm_visit_fold_correct[local]:
  !indices fn supply fn' supply' L.
    fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
    ir_supply_covers_fn supply fn /\ fn_entry_state fn s /\
    LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
      (trace_function fuel ctx fn s) /\
    ALL_DISTINCT indices /\
    EVERY (\i. i < LENGTH fn.fn_blocks /\ (EL i fn.fn_blocks).bb_label NOTIN L) indices /\
    FOLDL supply_step (fn,supply) indices = (fn',supply') ==>
    (~(?err. run_function fuel ctx fn s = Error err) ==>
      lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
            (run_function fuel ctx fn s) (run_function fuel ctx fn' s)) /\
    (EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn) ==>
      lift_result (state_equiv UNIV) (execution_equiv UNIV) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
            (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
        gas_events_blocks fuel ctx fn' s =
          gas_events_blocks fuel ctx fn s /\
        EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
            (fn_insts fn'))
Proof
  Induct >- simp[mm_result_refl,mm_fields_result_refl] >>
  pure_rewrite_tac[FOLDL, ALL_DISTINCT, EVERY_DEF] >> rpt gen_tac >>
  BETA_TAC >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `supply_step (fn,supply) h` >>
  rename1 `supply_step (fn,supply) h = (mid,st)` >>
  qpat_assum `supply_step _ _ = _` (fn th =>
    qpat_x_assum `FOLDL _ _ _ = _` (assume_tac o REWRITE_RULE [th])) >>
  mp_tac (Q.INST [`index` |-> `h`, `fn'` |-> `mid`, `sk` |-> `st`]
    mm_visit_correct) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  reverse (Cases_on `~(?err. run_function fuel ctx fn s = Error err) \/
    EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn)`)
  >- metis_tac[] >>
  `fn_inst_wf mid /\ wf_function mid /\ wf_ssa mid /\ all_reachable mid /\
    ir_supply_covers_fn st mid /\ fn_entry_state mid s /\
    MAP (\b. b.bb_label) mid.fn_blocks = MAP (\b. b.bb_label) fn.fn_blocks /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok ((EL h fn.fn_blocks).bb_label INSERT L) eom ctx f i t)
      (trace_function fuel ctx mid s)` by metis_tac[] >>
  `fn_labels mid = fn_labels fn` by simp[fn_labels_def] >>
  `EVERY (\i. i < LENGTH mid.fn_blocks /\
      (EL i mid.fn_blocks).bb_label NOTIN ((EL h fn.fn_blocks).bb_label INSERT L)) indices` by
    (simp[NoAsms, EVERY_MEM] >> qx_gen_tac `i` >> strip_tac >>
     `i < LENGTH fn.fn_blocks /\ (EL i fn.fn_blocks).bb_label NOTIN L` by
       (qpat_assum `EVERY _ indices` (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        BETA_TAC >> asm_rewrite_tac[]) >>
     drule_all_then strip_assume_tac mm_same_labels_at >>
     asm_rewrite_tac[pred_setTheory.IN_INSERT] >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     `i < LENGTH (fn_labels fn)` by simp[fn_labels_def] >>
     `h < LENGTH (fn_labels fn)` by simp[fn_labels_def] >>
     `i <> h` by metis_tac[] >>
     `EL i (fn_labels fn) <> EL h (fn_labels fn)` by
       (qpat_assum `ALL_DISTINCT (fn_labels fn)` mp_tac >>
        qpat_assum `i < LENGTH (fn_labels fn)` mp_tac >>
        qpat_assum `h < LENGTH (fn_labels fn)` mp_tac >>
        qpat_assum `i <> h` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        metis_tac[listTheory.ALL_DISTINCT_EL_IMP]) >>
     qpat_x_assum `EL i (fn_labels fn) <> EL h (fn_labels fn)` mp_tac >>
     simp[fn_labels_def, EL_MAP]) >>
  qpat_assum `!fn supply fn' supply' L. _`
    (qspecl_then [`mid`, `st`, `fn'`, `supply'`,
      `(EL h fn.fn_blocks).bb_label INSERT L`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  conj_tac >> strip_tac
  >- (irule mm_result_trans >> qexists_tac `run_function fuel ctx mid s` >> metis_tac[]) >>
  conj_tac >- (irule mm_fields_result_trans >> qexists_tac `run_function fuel ctx mid s` >> metis_tac[]) >>
  metis_tac[]
QED

Theorem mm_function_correct:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn supply fn /\ fn_entry_state fn s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  transform_function_supply supply fn = (fn', supply') ==>
  ((?e. run_function fuel ctx fn s = Error e) \/
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
    (run_function fuel ctx fn s) (run_function fuel ctx fn' s)) /\
  (EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn) ==>
    lift_result (state_equiv UNIV) (execution_equiv UNIV) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
        (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
      gas_events_blocks fuel ctx fn' s =
        gas_events_blocks fuel ctx fn s /\
      EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
          (fn_insts fn'))
Proof
  strip_tac >>
  `EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok {} (2 * dimword (:256)) ctx f i t)
     (trace_function fuel ctx fn s)` by
    (simp[mm_mem_ok_empty, mm_static_mem_ok_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
     metis_tac[SRULE [EVERY_MEM, pairTheory.FORALL_PROD] inst_mem_ranges_word_ceiling]) >>
  qspecl_then [`COUNT_LIST (LENGTH fn.fn_blocks)`, `fn`, `supply`, `fn'`, `supply'`, `{}`]
    mp_tac (Q.INST [`eom` |-> `2 * dimword (:256)`] mm_visit_fold_correct) >>
  impl_tac >- (asm_rewrite_tac[] >>
    simp[all_distinct_count_list, EVERY_MEM, MEM_COUNT_LIST,
      GSYM transform_function_supply_fold]) >>
  strip_tac >> metis_tac[]
QED

Theorem eol_function_pass_correct[local]:
  !R_ok R_term R_abort exec1 exec2.
    (!fuel. (?e. exec1 fuel = Error e) \/
            lift_result R_ok R_term R_abort
              (exec1 fuel) (exec2 fuel)) /\
    (!fuel fuel'. terminates (exec1 fuel) /\ terminates (exec1 fuel') ==>
      exec1 fuel = exec1 fuel') /\
    (!fuel fuel'. terminates (exec2 fuel) /\ terminates (exec2 fuel') ==>
      exec2 fuel = exec2 fuel') /\
    (?f0. terminates (exec1 f0)) ==>
    pass_correct R_ok R_term R_abort exec1 exec2
Proof
  rw[pass_correct_def]
  >- ((* Goal 1: ∃fuel'. terminates (exec2 fuel') *)
      qpat_x_assum `!fuel. _ \/ lift_result _ _ _ _ _`
        (qspec_then `f0` mp_tac) >>
      strip_tac >> gvs[]
      >- (Cases_on `exec1 f0` >> gvs[terminates_def]) >>
      qexists_tac `f0` >>
      Cases_on `exec1 f0` >> Cases_on `exec2 f0` >>
      gvs[lift_result_def, terminates_def])
  >- ((* Goal 2: lift_result when both terminate *)
      qpat_x_assum `!fuel. _ \/ lift_result _ _ _ _ _`
        (qspec_then `fuel` mp_tac) >>
      strip_tac >> gvs[]
      >- (Cases_on `exec1 fuel` >> gvs[terminates_def]) >>
      `terminates (exec2 fuel)` by
        (Cases_on `exec1 fuel` >> Cases_on `exec2 fuel` >>
         gvs[lift_result_def, terminates_def]) >>
      `exec2 fuel' = exec2 fuel` by metis_tac[] >>
      gvs[])
QED

Theorem mm_pass_correct:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn supply fn /\ fn_entry_state fn s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  transform_function_supply supply fn = (fn', supply') /\
  (?fuel. terminates (run_function fuel ctx fn s)) ==>
  pass_correct (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
    (\fuel. run_function fuel ctx fn s)
    (\fuel. run_function fuel ctx fn' s)
Proof
  rpt strip_tac >>
  irule eol_function_pass_correct >>
  BETA_TAC >> rpt conj_tac >>
  metis_tac[mm_function_correct, run_function_fuel_determ]
QED
