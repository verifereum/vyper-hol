Theory firstRepeatDretOrigins
Ancestors
  firstRepeatNonassignOutputs firstRepeatPhi dretDesugarDefs dretDesugarProofs irSupply venomInst venomWf makeSsaCurrentCfg
  algebraicOptSupplyProofs arithmetic list rich_list sorting pred_set

Definition dret_new_outputs_def[local]:
  dret_new_outputs s insts s' <=>
    EVERY (\i. i.inst_opcode <> PHI) insts /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) insts)) /\
    set (FLAT (MAP (\i. i.inst_outputs) insts)) SUBSET
      (set s'.irs_used_vars DIFF set s.irs_used_vars)
End

Triviality supply_vars_mono:
  dret_supply_extends s t ==> set s.irs_used_vars SUBSET set t.irs_used_vars
Proof
  simp[dret_supply_extends_def, SUBSET_DEF, PULL_EXISTS] >> metis_tac[]
QED

Triviality new_outputs_append:
  dret_supply_extends s s1 /\ dret_supply_extends s1 s2 /\
  dret_new_outputs s head s1 /\ dret_new_outputs s1 tail s2 ==>
  dret_new_outputs s (head ++ tail) s2
Proof
  simp[dret_new_outputs_def, EVERY_APPEND, MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND,
       SUBSET_DEF] >>
  metis_tac[supply_vars_mono, SUBSET_DEF]
QED

Triviality fresh_id_vars:
  fresh_inst_id s = (id,s') ==> s'.irs_used_vars = s.irs_used_vars
Proof
  simp[fresh_inst_id_def] >> strip_tac >> gvs[]
QED

Triviality pair_outputs:
  expand_dret_pairs s cursor pairs =
    SOME (DretPairExpansion emitted dsts final_cursor s') /\
  ir_supply_inst_ok s ==> dret_new_outputs s emitted s'
Proof
  map_every qid_spec_tac [`emitted`,`dsts`,`final_cursor`,`s'`,`pairs`,`cursor`,`s`] >>
  recInduct expand_dret_pairs_ind >> rpt strip_tac >>
  gvs[expand_dret_pairs_def, AllCaseEqs(), dret_new_outputs_def] >>
  `s7.irs_used_vars = s3.irs_used_vars` by metis_tac[fresh_id_vars] >>
  `ir_supply_inst_ok s3` by metis_tac[fresh_var_extends_ok] >>
  `ir_supply_inst_ok s7` by metis_tac[fresh_id_extends] >>
  `dret_supply_extends s7 s'` by metis_tac[expand_dret_pairs_supply] >>
  `s3.irs_used_vars = next_v::aligned_v::plus31_v::s.irs_used_vars /\
    ~MEM plus31_v s.irs_used_vars /\ ~MEM aligned_v (plus31_v::s.irs_used_vars) /\
    ~MEM next_v (aligned_v::plus31_v::s.irs_used_vars)` by
    (let
       fun add_fresh_var_facts equation =
         let val contract = MATCH_MP fresh_ir_var_contract equation
         in assume_tac (CONJUNCT1 contract) >>
            assume_tac (CONJUNCT1 (CONJUNCT2 contract))
         end
     in
       qpat_assum `fresh_ir_var s = _` add_fresh_var_facts >>
       qpat_assum `fresh_ir_var s1 = _` add_fresh_var_facts >>
       qpat_assum `fresh_ir_var s2 = _` add_fresh_var_facts >>
       gvs[]
     end) >>
  simp[mk_inst_def] >>
  qpat_x_assum `_ ==> EVERY _ _ /\ ALL_DISTINCT _ /\ _` mp_tac >>
  simp[] >>
  strip_tac >>
  drule supply_vars_mono >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Triviality replace_outputs:
  ir_supply_inst_ok s /\ replace_dret_inst s cursor i = SOME (out,s') ==>
  dret_new_outputs s out s'
Proof
  rw[replace_dret_inst_def, AllCaseEqs()] >>
  drule_all pair_outputs >> strip_tac >>
  `s'.irs_used_vars = s1.irs_used_vars` by metis_tac[fresh_id_vars] >>
  gvs[dret_new_outputs_def, MAP_APPEND, FLAT_APPEND, mk_inst_def]
QED

Definition dret_inst_origin_def[local]:
  dret_inst_origin s insts out s' <=>
    ?new. PERM out (FILTER (\i. i.inst_opcode <> DRET) insts ++ new) /\
      dret_new_outputs s new s'
End

Triviality inst_origin_append:
  dret_supply_extends s s1 /\ dret_supply_extends s1 s2 /\
  dret_inst_origin s xs ys s1 /\ dret_inst_origin s1 zs ws s2 ==>
  dret_inst_origin s (xs ++ zs) (ys ++ ws) s2
Proof
  simp[dret_inst_origin_def, FILTER_APPEND_DISTRIB, PULL_EXISTS] >> rpt strip_tac >>
  qexists_tac `new ++ new'` >>
  conj_tac
  >- (irule PERM_TRANS >>
      qexists_tac `(FILTER (\i. i.inst_opcode <> DRET) xs ++ new) ++
                   (FILTER (\i. i.inst_opcode <> DRET) zs ++ new')` >>
      conj_tac >- metis_tac[PERM_CONG] >>
      simp[PERM_alt, FILTER_APPEND_DISTRIB, AC ADD_ASSOC ADD_COMM]) >>
  metis_tac[new_outputs_append]
QED

Triviality insts_origin:
  !insts s out s'.
    ir_supply_inst_ok s /\ dret_desugar_insts s cursor insts = SOME (out,s') ==>
    dret_inst_origin s insts out s'
Proof
  Induct >> simp[Once dret_desugar_insts_def] >>
  rpt gen_tac >> strip_tac
  >- (gvs[dret_desugar_insts_def, dret_inst_origin_def] >> simp[dret_new_outputs_def]) >>
  Cases_on `h.inst_opcode = DRET` >> gvs[dret_desugar_insts_def, AllCaseEqs()]
  >- (drule_all replace_dret_inst_supply >> strip_tac >>
      drule_all dret_desugar_insts_supply >> strip_tac >>
      drule_all replace_outputs >> strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      `dret_inst_origin s [h] replacement s1` by
        (simp[dret_inst_origin_def] >> qexists_tac `replacement` >> simp[]) >>
      drule_all (Q.INST [`xs` |-> `[h]`] inst_origin_append) >> simp[]) >>
  first_x_assum drule_all >> strip_tac >>
  fs[dret_inst_origin_def] >>
  qexists_tac `new` >> simp[]
QED

Triviality blocks_origin:
  !bbs s out s'.
    ir_supply_inst_ok s /\ dret_desugar_blocks s cursor bbs = SOME (out,s') ==>
    dret_inst_origin s (fn_insts_blocks bbs) (fn_insts_blocks out) s'
Proof
  Induct >> simp[dret_desugar_blocks_def, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >> gvs[AllCaseEqs(), fn_insts_blocks_def]
  >- simp[dret_inst_origin_def, dret_new_outputs_def] >>
  drule_all dret_desugar_insts_supply >> strip_tac >>
  drule_all dret_desugar_blocks_supply >> strip_tac >>
  drule_all insts_origin >>
  first_x_assum drule_all >> rpt strip_tac >>
  metis_tac[inst_origin_append]
QED

Triviality after_param_permutation:
  !insts. PERM (insert_after_last_param new insts) (new::insts)
Proof
  Induct >> simp[insert_after_last_param_def] >>
  Cases_on `EXISTS (\i. is_param_opcode i.inst_opcode) insts` >>
  Cases_on `is_param_opcode h.inst_opcode` >> simp[PERM_SWAP_AT_FRONT] >>
  irule PERM_TRANS >> qexists_tac `h::new::insts` >>
  simp[PERM_SWAP_AT_FRONT]
QED

Triviality function_origin:
  ir_supply_inst_ok s /\ dret_desugar_function target s fn = SOME (fn',s') ==>
  fn' = fn \/ dret_inst_origin s (fn_insts fn) (fn_insts fn') s'
Proof
  rpt strip_tac >> gvs[dret_desugar_function_def, AllCaseEqs()] >>
  rename1 `fresh_ir_var s = (ev,s1)` >>
  rename1 `fresh_inst_id s1 = (id,s2)` >>
  rename1 `dret_desugar_blocks s2 (Var ev) (bb::bbs) = SOME (bb'::bbs',s')` >>
  `dret_supply_extends s s1 /\ ir_supply_inst_ok s1` by
    metis_tac[fresh_var_extends_ok] >>
  `dret_supply_extends s1 s2 /\ ir_supply_inst_ok s2` by
    metis_tac[fresh_id_extends] >>
  drule_all (Q.INST [`cursor` |-> `Var ev`] blocks_origin) >>
  strip_tac >>
  disj2_tac >>
  fs[dret_inst_origin_def] >>
  qabbrev_tac `get = mk_inst id GETFMP [] [ev]` >>
  qexists_tac `get :: new` >>
  conj_tac
  >- (simp[fn_insts_def, fn_insts_blocks_def] >>
      qpat_assum `PERM (fn_insts_blocks (bb'::bbs')) _`
        (assume_tac o REWRITE_RULE [fn_insts_blocks_def]) >>
      irule PERM_TRANS >>
      qexists_tac `get :: (bb'.bb_instructions ++ fn_insts_blocks bbs')` >>
      conj_tac
      >- (mp_tac (MATCH_MP PERM_CONG
            (CONJ (Q.INST [`new` |-> `get`] (Q.SPEC `bb'.bb_instructions` after_param_permutation))
                  (Q.ISPEC `fn_insts_blocks bbs'` PERM_REFL))) >> simp[]) >>
      irule CONS_PERM >> simp[]) >>
  `dret_supply_extends s2 s'` by metis_tac[dret_desugar_blocks_supply] >>
  `dret_new_outputs s [get] s2` by
    (simp[dret_new_outputs_def, Abbr `get`, mk_inst_def, SUBSET_DEF] >>
     drule fresh_ir_var_contract >> strip_tac >> drule fresh_id_vars >> simp[]) >>
  `dret_supply_extends s s2` by metis_tac[dret_supply_extends_trans] >>
  metis_tac[new_outputs_append, APPEND]
QED

Theorem dret_desugar_unique_nonassign_defs:
  fn_nonassign_outputs_single_def func /\
  wf_function func /\ fn_inst_wf func /\
  ir_supply_covers_fn supply func /\ ir_supply_inst_ok supply /\
  dret_desugar_function target supply func = SOME (func',supply') ==>
  fn_nonassign_outputs_single_def func'
Proof
  PURE_REWRITE_TAC [fn_nonassign_outputs_single_def_filter] >>
  strip_tac >> drule_all function_origin >> strip_tac >> gvs[dret_inst_origin_def] >>
  rpt gen_tac >> strip_tac >>
  drule ao_initial_output_coverage >>
  simp[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> strip_tac >>
  `PERM (FILTER (\i. MEM v i.inst_outputs) (fn_insts func'))
      (FILTER (\i. MEM v i.inst_outputs)
        (FILTER (\i. i.inst_opcode <> DRET) (fn_insts func) ++ new))` by
    metis_tac[PERM_FILTER] >>
  `MEM inst (FILTER (\i. MEM v i.inst_outputs)
        (FILTER (\i. i.inst_opcode <> DRET) (fn_insts func) ++ new))` by
    (qpat_assum `PERM (fn_insts func') _`
       (mp_tac o Q.SPEC `inst` o MATCH_MP PERM_MEM_EQ) >>
     simp[MEM_FILTER, MEM_APPEND]) >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs)
        (FILTER (\i. i.inst_opcode <> DRET) (fn_insts func) ++ new)) <= 1` by
    (fs[dret_new_outputs_def, SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     Cases_on `MEM v supply.irs_used_vars`
     >- (`FILTER (\i. MEM v i.inst_outputs) new = []` by
           (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
         `MEM inst (FILTER (\i. i.inst_opcode <> DRET) (fn_insts func))` by
           (qpat_x_assum `MEM inst (FILTER _ (_ ++ new))` mp_tac >>
            simp[FILTER_APPEND_DISTRIB, MEM_FILTER, MEM_APPEND] >> metis_tac[]) >>
         `FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]` by
           fs[MEM_FILTER] >>
         simp[FILTER_APPEND_DISTRIB, FILTER_FILTER] >>
         `FILTER (\i. MEM v i.inst_outputs /\ i.inst_opcode <> DRET)
             (fn_insts func) =
           FILTER (\i. i.inst_opcode <> DRET)
             (FILTER (\i. MEM v i.inst_outputs) (fn_insts func))` by
           simp[FILTER_FILTER, CONJ_COMM] >>
         fs[MEM_FILTER]) >>
     `FILTER (\i. MEM v i.inst_outputs)
        (FILTER (\i. i.inst_opcode <> DRET) (fn_insts func)) = []` by
       (simp[FILTER_EQ_NIL, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
     simp[FILTER_APPEND_DISTRIB] >>
     metis_tac[ssa_outputs_single_def]) >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts func')) <= 1` by
    metis_tac[PERM_LENGTH] >>
  `MEM inst (FILTER (\i. MEM v i.inst_outputs) (fn_insts func'))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts func')` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

Theorem dret_desugar_no_phi:
  ir_supply_inst_ok supply /\ dret_desugar_function target supply fn = SOME (fn',supply') /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn')
Proof
  strip_tac >> drule_all function_origin >>
  rw[dret_inst_origin_def, dret_new_outputs_def] >>
  fs[EVERY_MEM, MEM_APPEND, MEM_FILTER] >>
  metis_tac[PERM_MEM_EQ, MEM_APPEND, MEM_FILTER]
QED
