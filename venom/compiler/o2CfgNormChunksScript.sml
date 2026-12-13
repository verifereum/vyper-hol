(* Composition of first-cut execution chunks along an annotated split trace. *)
Theory o2CfgNormChunks
Ancestors
  o2CfgNormOneSplit o2CfgNormFrameFuel o2CfgNormFramePrefix o2CfgNormCut o2CfgNormPrimitive
  o2CfgNormCallOracle o2CfgNormShape cfgNormSupplySim cfgNormSupplyProofs
  o1PassLift contextCodegenRel venomExecSemantics venomExecProofs venomExecProps venomState
  venomInst venomInstProps venomFnInstsProofs venomWf venomWfProps irSupply
  option finite_map list arithmetic passSimulationDefs stateFrame o2DataLayout
  cfgNormDefs cfgTransformProps cfgTransform simplifyCfgReferences simplifyCfgStruct
  pred_set combin venomInstProofs1 venomFnScheduleRunner

val _ = List.app (ignore o hide) ["S", "C", "K"]

Theorem o2_chunk_rel_sym[local]:
  o2_cut_result_rel R a b ==> o2_cut_result_rel (\v u. R u v) b a
Proof
  Cases_on `a` >> Cases_on `b` >> simp[o2_cut_result_rel_def] >>
  metis_tac[frame_result_rel_sym]
QED

Theorem o2_chunk_compose_results[local]:
  o2_cut_result_rel R a b /\ o2_cut_result_rel S b c ==>
  o2_cut_result_rel (\s t. ?u. R s u /\ S u t) a c
Proof
  strip_tac >> Cases_on `?u. b = OK u` >- (gvs[] >> metis_tac[]) >>
  `!u. a <> OK u` by (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `o2_cut_result_rel (\v u. R u v) b a` by metis_tac[o2_chunk_rel_sym] >>
  fs[o2_cut_result_rel_terminal] >> metis_tac[frame_result_rel_sym, frame_result_rel_trans]
QED

Theorem o2_chunk_OK_membership[local]:
  (!u v. S u v ==> u.vs_current_bb = v.vs_current_bb) /\
  o2_cut_result_rel S a b ==>
  ((!u. a = OK u ==> MEM u.vs_current_bb cuts) <=>
   (!v. b = OK v ==> MEM v.vs_current_bb cuts))
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[o2_cut_result_rel_def, frame_result_rel_def, result_with_labels_def] >>
  metis_tac[]
QED

Theorem o2_chunk_iter_success[local]:
  o2_cut_chunk K g cuts d s r ==> terminates (o2_oracle_iter K g s)
Proof
  Cases_on `d` >> simp[o2_cut_chunk_def] >>
  Cases_on `o2_oracle_iter K g s` >> simp[terminates_def]
QED

Theorem o2_chunk_uncons[local]:
  o2_cut_chunk K g cuts (SUC d) s a ==>
  (d = 0 /\ o2_oracle_iter K g s = a /\
   (!u. a = OK u ==> MEM u.vs_current_bb cuts)) \/
  (?u. o2_oracle_iter K g s = OK u /\ ~MEM u.vs_current_bb cuts /\
       o2_cut_chunk K g cuts d u a)
Proof
  simp[o2_cut_chunk_def] >> Cases_on `o2_oracle_iter K g s` >> simp[] >>
  IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Theorem o2_chunk_push[local]:
  !d K g h small B S s t a.
    o2_chunk_sim B S g h /\ (!u v. S u v ==> u.vs_current_bb = v.vs_current_bb) /\
    (!l. MEM l small ==> MEM l (fn_labels g)) /\
    S s t /\ o2_cut_chunk K g small d s a ==>
    ?k b. k <= B * d /\ o2_cut_chunk K h small k t b /\ o2_cut_result_rel S a b
Proof
  Induct >- simp[o2_cut_chunk_def] >> rpt gen_tac >> strip_tac >>
  `terminates (o2_oracle_iter K g s)` by metis_tac[o2_chunk_iter_success] >>
  `?j c. j <= B /\ o2_cut_chunk K h (fn_labels g) j t c /\
         o2_cut_result_rel S (o2_oracle_iter K g s) c` by
    (qpat_assum `o2_chunk_sim _ _ _ _` (mp_tac o REWRITE_RULE [o2_chunk_sim_def]) >>
     disch_then (qspecl_then [`K`,`s`,`t`] mp_tac) >> simp[]) >>
  drule_then strip_assume_tac o2_chunk_uncons
  >- (qexistsl_tac [`j`,`c`] >> gvs[] >>
      irule o2_cut_chunk_narrow >> conj_tac >- metis_tac[o2_chunk_OK_membership] >>
      qexists_tac `fn_labels g` >> simp[]) >>
  gvs[] >>
  `~MEM u'.vs_current_bb small` by metis_tac[] >>
  `?k b. k <= B * d /\ o2_cut_chunk K h small k u' b /\ o2_cut_result_rel S a b` by
    (first_x_assum irule >> simp[] >> qexistsl_tac [`g`,`u`] >> simp[]) >>
  qexistsl_tac [`j+k`,`b`] >> simp[MULT_CLAUSES] >>
  irule o2_cut_chunk_join >> qexistsl_tac [`fn_labels g`,`u'`] >> simp[]
QED

Theorem o2_chunk_pull[local]:
  !d K g h small B S s t b.
    o2_chunk_sim B S g h /\ (!u v. S u v ==> u.vs_current_bb = v.vs_current_bb) /\
    (!l. MEM l small ==> MEM l (fn_labels g)) /\
    S s t /\ o2_cut_chunk K h small d t b ==>
    ?k a. o2_cut_chunk K g small k s a /\ o2_cut_result_rel S a b
Proof
  completeInduct_on `d` >> rpt gen_tac >> strip_tac >>
  drule_all o2_cut_chunk_split >>
  disch_then (qx_choose_then `j` (qx_choose_then `c`
    (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  `o2_cut_result_rel S (o2_oracle_iter K g s) c` by
    (qpat_assum `o2_chunk_sim _ _ _ _` (mp_tac o REWRITE_RULE [o2_chunk_sim_def]) >>
     disch_then (qspecl_then [`K`,`s`,`t`] mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `(_ /\ _) \/ _`
    (DISJ_CASES_THEN2 strip_assume_tac
      (qx_choose_then `next` (qx_choose_then `m` strip_assume_tac)))
  >- (qexistsl_tac [`1`,`o2_oracle_iter K g s`] >>
      simp[o2_cut_chunk_one] >>
      metis_tac[o2_cut_result_rel_terminates, o2_cut_chunk_complete, o2_chunk_OK_membership]) >>
  qpat_x_assum `o2_cut_result_rel _ _ _` mp_tac >> simp[] >>
  disch_then (qx_choose_then `midstate` strip_assume_tac) >>
  `~MEM midstate.vs_current_bb small` by metis_tac[] >>
  `0 < j` by metis_tac[o2_cut_chunk_complete] >>
  `?k a. o2_cut_chunk K g small k midstate a /\ o2_cut_result_rel S a b` by
    (first_x_assum irule >> simp[] >> qexistsl_tac [`B`,`h`,`m`,`next`] >> simp[] >> decide_tac) >>
  qexistsl_tac [`SUC k`,`a`] >> simp[o2_cut_chunk_def]
QED

Theorem o2_chunk_sim_compose:
  o2_chunk_sim B R f g /\ o2_chunk_sim C S g h /\
  (!l. MEM l (fn_labels f) ==> MEM l (fn_labels g)) /\
  (!u v. S u v ==> u.vs_current_bb = v.vs_current_bb) ==>
  o2_chunk_sim (B * C) (\s t. ?u. R s u /\ S u t) f h
Proof
  strip_tac >> simp[o2_chunk_sim_def] >> rpt gen_tac >> strip_tac >> conj_tac
  >- (strip_tac >>
      `?j a. j <= B /\ o2_cut_chunk K g (fn_labels f) j u a /\
             o2_cut_result_rel R (o2_oracle_iter K f s) a` by
        (fs[o2_chunk_sim_def] >> metis_tac[]) >>
      drule_all_then strip_assume_tac o2_chunk_push >>
      qexistsl_tac [`k`,`b`] >> simp[] >>
      conj_tac >- (irule LESS_EQ_TRANS >> qexists_tac `C * j` >> simp[] >>
                   CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [MULT_COMM])) >> simp[LE_MULT_LCANCEL]) >>
      metis_tac[o2_chunk_compose_results]) >>
  rpt gen_tac >> strip_tac >> drule_all_then strip_assume_tac o2_chunk_pull >>
  `o2_cut_result_rel R (o2_oracle_iter K f s) a` by
    (fs[o2_chunk_sim_def] >> metis_tac[]) >>
  metis_tac[o2_chunk_compose_results]
QED

(* On an empty trace, other functions can still have moved their labels.
   Keep the same control and compare this function's variables and frame. *)
Definition o2_map_cut_def:
  o2_map_cut f m n s t <=>
    s.vs_labels = m /\ t.vs_labels = n /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
    s.vs_inst_idx = t.vs_inst_idx /\ ~s.vs_halted /\ ~t.vs_halted /\
    supply_state_agree f s (t with vs_labels := m)
End

Definition o2_trace_cut_def:
  (o2_trace_cut x m [] n s t <=> o2_map_cut (SND x) m n s t) /\
  (o2_trace_cut x m ((e,y,p)::rows) n s t <=>
     ?u. o2_split_cut (SND x) m e p s u /\ o2_trace_cut y p rows n u t)
End

Theorem o2_trace_cut_fields:
  !rows x m n s t. o2_trace_cut x m rows n s t ==>
    s.vs_labels = m /\ t.vs_labels = n /\ s.vs_current_bb = t.vs_current_bb
Proof
  Induct >- simp[o2_trace_cut_def, o2_map_cut_def] >>
  PairCases >> simp[o2_trace_cut_def, PULL_EXISTS] >> rpt strip_tac >>
  fs[o2_split_cut_def] >> metis_tac[]
QED

Theorem o2_chunk_edge_growth[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n ==>
    fn_entry_label f = fn_entry_label g /\
    fn_labels g = fn_labels f ++ [e.ocs_forward.bb_label]
Proof
  simp[o2_cfg_split_edge_def, o2_cfg_split_shape_def] >> strip_tac >>
  `f.fn_blocks <> []` by (strip_tac >> fs[]) >>
  metis_tac[insert_split_supply_entry, insert_split_supply_labels, pairTheory.PAIR_EQ]
QED

Theorem o2_cfg_trace_entry:
  !rows P x m y n. o2_cfg_split_trace P x m rows y n ==>
    fn_entry_label (SND x) = fn_entry_label (SND y) /\
    !s. fn_entry_state (SND x) s /\ s.vs_labels = m ==>
        o2_trace_cut x m rows n s (s with vs_labels := n)
Proof
  Induct >- (simp[o2_cfg_split_trace_def, o2_trace_cut_def, o2_map_cut_def, fn_entry_state_def] >>
             rpt strip_tac >> gvs[]) >>
  PairCases >> simp[o2_cfg_split_trace_def, o2_trace_cut_def] >>
  simp[pairTheory.FORALL_PROD] >> rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac o2_chunk_edge_growth >>
  first_x_assum (drule_then strip_assume_tac) >> fs[] >>
  gen_tac >> strip_tac >>
  qexists_tac `s with vs_labels := h3` >> conj_tac
  >- metis_tac[o2_split_cut_map_entry] >>
  first_x_assum (qspec_then `s with vs_labels := h3` mp_tac) >>
  fs[fn_entry_state_def]
QED

Theorem o2_forward_assigns_no_invoke[local]:
  !xs sr repls insts tr. build_forwarding_assigns_supply sr xs = (repls,insts,tr) ==>
    EVERY (\i. i.inst_opcode <> INVOKE) insts
Proof
  Induct >> simp[build_forwarding_assigns_supply_def] >> rpt gen_tac >>
  Cases_on `fresh_ir_var sr` >> rename1 `fresh_ir_var sr = (_,s1)` >>
  Cases_on `fresh_inst_id s1` >> rename1 `fresh_inst_id s1 = (_,s2)` >>
  Cases_on `build_forwarding_assigns_supply s2 xs` >>
  rename1 `build_forwarding_assigns_supply s2 xs = (pairs,rest)` >> PairCases_on `rest` >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem o2_forward_block_no_invoke[local]:
  build_split_block_supply sr pred target = (bb,repls,tr) ==>
    EVERY (\i. i.inst_opcode <> INVOKE) bb.bb_instructions
Proof
  Cases_on `fresh_ir_label sr` >>
  rename1 `fresh_ir_label sr = (_,s1)` >>
  Cases_on `build_forwarding_assigns_supply s1
              (nub (phi_vars_needing_forward pred.bb_label pred target.bb_instructions))` >>
  PairCases_on `r` >> rename1 `build_forwarding_assigns_supply _ _ = (_,_,s2)` >>
  Cases_on `fresh_inst_id s2` >> simp[build_split_block_supply_def] >>
  strip_tac >> gvs[] >> metis_tac[o2_forward_assigns_no_invoke]
QED

Theorem o2_lookup_cut[local]:
  lookup_block l f.fn_blocks = NONE <=> ~MEM l (fn_labels f)
Proof
  simp[lookup_block_NONE, fn_labels_def]
QED

Theorem o2_lookup_some_cut[local]:
  lookup_block l f.fn_blocks = SOME bb ==> MEM l (fn_labels f)
Proof
  metis_tac[o2_lookup_cut, optionTheory.NOT_SOME_NONE]
QED

Theorem o2_chunk_edge_no_invoke[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ o2_chunk_no_invoke f cuts ==>
  o2_chunk_no_invoke g cuts
Proof
  strip_tac >> drule_then strip_assume_tac o2_chunk_edge_growth >>
  `o2_cfg_split_shape (sr,f) e (tr,g)` by fs[o2_cfg_split_edge_def] >>
  fs[o2_chunk_no_invoke_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (`s.vs_current_bb = e.ocs_forward.bb_label` by
        (drule o2_lookup_some_cut >> fs[o2_lookup_cut]) >>
      fs[o2_cfg_split_shape_def] >>
      `~MEM e.ocs_forward.bb_label (fn_labels f)` by fs[o2_lookup_cut] >>
      `lookup_block e.ocs_forward.bb_label g.fn_blocks = SOME e.ocs_forward` by
        (irule insert_split_supply_split_lookup >> fs[fn_labels_def] >> metis_tac[]) >>
      gvs[] >> metis_tac[o2_forward_block_no_invoke]) >>
  drule_all o2_split_image_lookup >> strip_tac >> gvs[] >>
  `!xs. EVERY (\i. i.inst_opcode <> INVOKE) xs <=> ~MEM INVOKE (MAP (\i. i.inst_opcode) xs)` by
    (simp[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  simp[o2_split_image_def, supply_block_image_opcodes] >> metis_tac[]
QED

Theorem o2_cfg_trace_no_invoke:
  !rows P x m y n cuts. o2_cfg_split_trace P x m rows y n /\
    o2_chunk_no_invoke (SND x) cuts ==> o2_chunk_no_invoke (SND y) cuts
Proof
  Induct >- simp[o2_cfg_split_trace_def] >>
  PairCases >> simp[o2_cfg_split_trace_def, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >> drule_all o2_chunk_edge_no_invoke >> strip_tac >>
  first_x_assum (drule_then mp_tac) >> simp[]
QED

Theorem o2_cfg_trace_admin:
  o2_cfg_split_trace P x m rows y n ==> o2_chunk_no_invoke (SND y) (fn_labels (SND x))
Proof
  strip_tac >> irule o2_cfg_trace_no_invoke >> qexistsl_tac [`P`,`m`,`n`,`rows`,`x`] >>
  simp[o2_chunk_no_invoke_def, fn_labels_def, MEM_MAP] >>
  metis_tac[lookup_block_MEM, lookup_block_label]
QED

Theorem o2_map_cut_sym[local]:
  o2_map_cut f m n s t ==> o2_map_cut f n m t s
Proof
  simp[o2_map_cut_def] >> strip_tac >> irule supply_state_agree_sym >>
  drule_then (qspec_then `n` mp_tac) (GEN_ALL o2_supply_state_agree_labels) >>
  `t with vs_labels := n = t` by simp[] >> simp[]
QED

Theorem o2_map_phi_one[local]:
  supply_state_agree f s t /\ s.vs_prev_bb = t.vs_prev_bb /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (irSupply$fn_ir_vars f)) ==>
  eval_one_phi s i = eval_one_phi t i
Proof
  strip_tac >> simp[eval_one_phi_def] >>
  Cases_on `i.inst_outputs` >> simp[] >> Cases_on `t'` >> simp[] >>
  Cases_on `t.vs_prev_bb` >> simp[] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[] >>
  rename1 `resolve_phi _ _ = SOME op` >>
  `eval_operand op s = eval_operand op t` by
    (irule supply_eval_operand_agree >> qexists_tac `f` >> simp[] >> metis_tac[resolve_phi_MEM_el]) >>
  simp[]
QED

Theorem o2_map_phi_zip[local]:
  !xs. (!i v. MEM i xs /\ MEM (Var v) i.inst_operands ==> MEM v (irSupply$fn_ir_vars f)) /\
       supply_state_agree f s t /\ s.vs_prev_bb = t.vs_prev_bb ==>
       LIST_REL (\i j. i.inst_opcode = j.inst_opcode /\
               (i.inst_opcode = PHI ==> eval_one_phi s i = eval_one_phi t j)) xs xs
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >> conj_tac
  >- (strip_tac >> irule o2_map_phi_one >> simp[] >> metis_tac[]) >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem o2_map_phis_fwd[local]:
  o2_map_cut f m n s t /\ MEM bb f.fn_blocks /\ fn_inst_wf f /\
  eval_phis s bb.bb_instructions = OK u ==>
  ?v. eval_phis t bb.bb_instructions = OK v /\
      o2_map_cut f m n (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
                       (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)
Proof
  strip_tac >> `EVERY inst_wf bb.bb_instructions` by (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  fs[o2_map_cut_def] >>
  `?w. eval_phis (t with vs_labels := m) bb.bb_instructions = OK w /\
       supply_state_agree f u w` by
    (irule supply_eval_phis_agree >> qexistsl_tac [`bb.bb_instructions`,`s`] >> simp[] >>
     irule o2_map_phi_zip >>
     simp[] >> metis_tac[supply_operand_in_fn]) >>
  qpat_x_assum `eval_phis (t with vs_labels := m) _ = OK w` mp_tac >>
  simp[o2_eval_phis_labels] >> Cases_on `eval_phis t bb.bb_instructions` >>
  simp[result_with_labels_def] >> strip_tac >> gvs[] >>
  imp_res_tac o2_eval_phis_controls >>
  fs[supply_state_agree_inst_idx]
QED

Theorem o2_map_phis[local]:
  o2_map_cut f m n s t /\ MEM bb f.fn_blocks /\ fn_inst_wf f /\
  ((?u. eval_phis s bb.bb_instructions = OK u) \/
   (?v. eval_phis t bb.bb_instructions = OK v)) ==>
  ?u v. eval_phis s bb.bb_instructions = OK u /\ eval_phis t bb.bb_instructions = OK v /\
        o2_map_cut f m n (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
                         (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)
Proof
  strip_tac >- metis_tac[o2_map_phis_fwd] >>
  `o2_map_cut f n m t s` by metis_tac[o2_map_cut_sym] >>
  drule_all_then strip_assume_tac o2_map_phis_fwd >> metis_tac[o2_map_cut_sym]
QED

Theorem o2_map_value_operands[local]:
  o2_cfg_reads P sr f /\ o2_cfg_maps P (o2_cfg_djmp_targets f) I m n /\
  o2_map_cut f m n s t /\ MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_opcode <> PHI /\ MEM op (inst_value_operands i) ==>
  eval_operand op s = eval_operand op t
Proof
  strip_tac >> `MEM i (fn_insts f)` by metis_tac[MEM_fn_insts] >>
  `MEM op i.inst_operands` by metis_tac[value_operands_subset] >>
  fs[o2_map_cut_def, o2_cfg_reads_def, o2_cfg_maps_def] >>
  irule o2_eval_operand_agree >> simp[] >> conj_tac
  >- (rpt strip_tac >> gvs[IN_APP] >> metis_tac[]) >>
  qexists_tac `f` >> simp[] >> metis_tac[supply_operand_in_fn]
QED

Theorem o2_map_listed_target[local]:
  wf_function f /\ MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_opcode = DJMP /\ MEM (Label l) i.inst_operands ==>
  l IN o2_cfg_djmp_targets f
Proof
  strip_tac >> `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  `is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  drule_all simplifyCfgStructTheory.bb_well_formed_terminator_last >> strip_tac >>
  `bb_ends_in_djmp bb` by fs[bb_ends_in_djmp_def, bb_well_formed_def] >>
  drule_all bb_terminator_label_successor >> strip_tac >>
  simp[o2_cfg_djmp_targets_def, MEM_MAP, MEM_FILTER, block_preds_def] >> metis_tac[]
QED

Theorem o2_map_jump_operands[local]:
  inst_wf i /\ MEM i.inst_opcode [JMP; JNZ; DJMP] /\
  (!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t) /\
  (i.inst_opcode = DJMP ==> !l. MEM (Label l) i.inst_operands ==>
    ?a. resolve_label_addr s.vs_labels a = SOME l /\ resolve_label_addr t.vs_labels a = SOME l) ==>
  o2_jump_operands I i i s t
Proof
  simp[MEM] >> strip_tac >> gvs[inst_wf_def, inst_value_operands_def, o2_jump_operands_def] >>
  drule o2_labels_operand_list >> strip_tac >> gvs[] >>
  qexists_tac `ls` >> simp[MEM_MAP] >> metis_tac[]
QED

Definition o2_map_exit_def:
  o2_map_exit f m n u v <=> o2_map_cut f m n u v /\ MEM u.vs_current_bb (fn_labels f)
End

Theorem o2_map_jump_step[local]:
  wf_function f /\ MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  MEM i.inst_opcode [JMP; JNZ; DJMP] /\ o2_jump_operands I i i s t /\
  o2_map_cut f m n s t /\
  (terminates (o2_oracle_step K i s) \/ terminates (o2_oracle_step K i t)) ==>
  o2_cut_result_rel (o2_map_exit f m n) (o2_oracle_step K i s) (o2_oracle_step K i t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i.inst_opcode <> INVOKE /\ is_terminator i.inst_opcode` by fs[MEM, is_terminator_def] >>
  qpat_x_assum `terminates _ \/ _` mp_tac >> simp[o2_oracle_step_def] >> disch_tac >>
  qpat_x_assum `o2_map_cut _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [o2_map_cut_def]) >>
  `supply_state_agree f s (t with vs_labels := s.vs_labels)` by simp[] >>
  drule_all o2_relabel_jump_step >> simp[] >> strip_tac >>
  simp[o2_map_exit_def, o2_map_cut_def] >>
  `bb_well_formed bb /\ fn_succs_closed f` by (fs[wf_function_def] >> metis_tac[]) >>
  drule_all bb_terminator_label_successor >> strip_tac >>
  fs[fn_succs_closed_def] >> metis_tac[fn_cfg_edge_member_label]
QED

Theorem o2_map_body_advance[local]:
  o2_map_cut f m n s t /\ o2_body_step_agree f s t u v ==>
  o2_map_cut f m n (u with vs_inst_idx := SUC s.vs_inst_idx)
                   (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  simp[o2_map_cut_def, o2_body_step_agree_def, o2_same_body_control_def,
       supply_state_agree_inst_idx] >> metis_tac[]
QED

Theorem o2_map_plain_values[local]:
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  ~MEM i.inst_opcode [JMP; JNZ; DJMP] ==>
  inst_value_operands i = i.inst_operands
Proof
  Cases_on `i.inst_opcode` >> simp[inst_value_operands_def]
QED

Theorem o2_map_plain_step[local]:
  o2_map_cut f m n s t /\ i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  ~MEM i.inst_opcode [JMP; JNZ; DJMP] /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (irSupply$fn_ir_vars f)) /\
  (!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t) /\
  (terminates (o2_oracle_step K i s) \/ terminates (o2_oracle_step K i t)) ==>
  o2_cut_result_rel
    (\u v. o2_body_step_agree f s t u v /\ ~is_terminator i.inst_opcode)
    (o2_oracle_step K i s) (o2_oracle_step K i t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inst_value_operands i = i.inst_operands` by metis_tac[o2_map_plain_values] >>
  qpat_x_assum `terminates _ \/ _` mp_tac >>
  gvs[o2_map_cut_def, o2_oracle_step_def, MEM] >> disch_tac >>
  drule_all o2_relabel_base_step >> strip_tac >>
  pop_assum (irule o MATCH_MP o2_cut_result_rel_mono) >>
  simp[o2_body_step_agree_def, o2_same_body_control_def] >> metis_tac[]
QED

Theorem o2_map_aligned_step[local]:
  wf_function f /\ fn_inst_wf f /\ MEM bb f.fn_blocks /\
  o2_cfg_reads P sr f /\ o2_cfg_maps P (o2_cfg_djmp_targets f) I m n /\
  o2_map_cut f m n s t /\ phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  (terminates (o2_oracle_step K i s) \/ terminates (o2_oracle_step K i t)) ==>
  o2_cut_result_rel
    (\u v. if is_terminator i.inst_opcode then
        ~u.vs_halted /\ ~v.vs_halted /\ o2_map_exit f m n u v
      else o2_map_cut f m n (u with vs_inst_idx := SUC s.vs_inst_idx)
                            (v with vs_inst_idx := SUC t.vs_inst_idx))
    (o2_oracle_step K i s) (o2_oracle_step K i t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `bb_well_formed bb` by (fs[wf_function_def] >> metis_tac[]) >>
  `MEM i bb.bb_instructions /\ i.inst_opcode <> PHI` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM, supply_body_non_phi]) >>
  `!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t` by
    metis_tac[o2_map_value_operands] >>
  Cases_on `MEM i.inst_opcode [JMP; JNZ; DJMP]`
  >- (`is_terminator i.inst_opcode` by fs[is_terminator_def, MEM] >> simp[] >>
      `o2_jump_operands I i i s t` by
        (irule o2_map_jump_operands >> simp[] >> conj_tac >- metis_tac[fn_inst_wf_def] >>
         rpt strip_tac >>
         `l IN o2_cfg_djmp_targets f` by metis_tac[o2_map_listed_target] >>
         fs[o2_cfg_maps_def, o2_map_cut_def] >> metis_tac[]) >>
      `o2_cut_result_rel (o2_map_exit f m n) (o2_oracle_step K i s) (o2_oracle_step K i t)` by
        metis_tac[o2_map_jump_step] >>
      pop_assum (irule o MATCH_MP o2_cut_result_rel_mono) >> simp[o2_map_exit_def, o2_map_cut_def]) >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (`~is_terminator i.inst_opcode` by simp[is_terminator_def] >> simp[] >>
      `o2_cut_result_rel (o2_body_step_agree f s t) (o2_oracle_step K i s) (o2_oracle_step K i t)` by
        (irule o2_invoke_step_pair >> fs[o2_map_cut_def]) >>
      pop_assum (irule o MATCH_MP o2_cut_result_rel_mono) >> simp[o2_map_body_advance]) >>
  `o2_cut_result_rel (\u v. o2_body_step_agree f s t u v /\ ~is_terminator i.inst_opcode)
       (o2_oracle_step K i s) (o2_oracle_step K i t)` by
    (irule o2_map_plain_step >> simp[] >> metis_tac[supply_operand_in_fn]) >>
  pop_assum (irule o MATCH_MP o2_cut_result_rel_mono) >> simp[o2_map_body_advance]
QED

Theorem o2_map_exec_pair[local]:
  wf_function f /\ fn_inst_wf f /\ MEM bb f.fn_blocks /\
  o2_cfg_reads P sr f /\ o2_cfg_maps P (o2_cfg_djmp_targets f) I m n /\
  o2_map_cut f m n s t /\ phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
  (terminates (o2_oracle_exec K bb s) \/ terminates (o2_oracle_exec K bb t)) ==>
  o2_cut_result_rel (o2_map_exit f m n) (o2_oracle_exec K bb s) (o2_oracle_exec K bb t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> irule o2_oracle_exec_zip >> simp[] >>
  qexists_tac `\s t. o2_map_cut f m n s t /\ phi_prefix_length bb.bb_instructions <= s.vs_inst_idx` >>
  simp[] >> reverse conj_tac >- simp[o2_map_cut_def] >>
  map_every qx_gen_tac [`u0`,`v0`,`i`,`j`] >> strip_tac >>
  `u0.vs_inst_idx = v0.vs_inst_idx` by fs[o2_map_cut_def] >> gvs[] >>
  disch_tac >> rename1 `get_instruction _ _ = SOME ins` >>
  `o2_cut_result_rel
    (\u v. if is_terminator ins.inst_opcode then ~u.vs_halted /\ ~v.vs_halted /\ o2_map_exit f m n u v
           else o2_map_cut f m n (u with vs_inst_idx := SUC u0.vs_inst_idx)
                                 (v with vs_inst_idx := SUC v0.vs_inst_idx))
    (o2_oracle_step K ins u0) (o2_oracle_step K ins v0)` by
    (irule o2_map_aligned_step >> simp[] >> conj_tac >- (qexists_tac `bb` >> simp[]) >>
     qexistsl_tac [`P`,`sr`] >> simp[]) >>
  pop_assum (irule o MATCH_MP o2_cut_result_rel_mono) >>
  simp[]
QED

Theorem o2_map_block_pair[local]:
  wf_function f /\ fn_inst_wf f /\ MEM bb f.fn_blocks /\
  o2_cfg_reads P sr f /\ o2_cfg_maps P (o2_cfg_djmp_targets f) I m n /\
  o2_map_cut f m n s t /\
  (terminates (o2_oracle_block K bb s) \/ terminates (o2_oracle_block K bb t)) ==>
  o2_cut_result_rel (o2_map_exit f m n)
     (o2_iter_exit (o2_oracle_block K bb s)) (o2_iter_exit (o2_oracle_block K bb t))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `?u v. eval_phis s bb.bb_instructions = OK u /\ eval_phis t bb.bb_instructions = OK v /\
        o2_map_cut f m n (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
                         (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (irule o2_map_phis >> simp[] >>
     qpat_x_assum `terminates _ \/ _` mp_tac >> simp[o2_oracle_block_def] >>
     qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
     qspecl_then [`t`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
     simp[terminates_def]) >>
  qpat_x_assum `terminates _ \/ _` mp_tac >> simp[o2_oracle_block_def] >> disch_tac >>
  irule o2_iter_exit_pair >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`s` |-> `u with vs_inst_idx := phi_prefix_length bb.bb_instructions`,
             `t` |-> `v with vs_inst_idx := phi_prefix_length bb.bb_instructions`] o2_map_exec_pair)) >>
  disch_then (irule o MATCH_MP o2_cut_result_rel_mono) >> simp[o2_map_exit_def, o2_map_cut_def]
QED

Theorem o2_map_iter_pair[local]:
  wf_function f /\ fn_inst_wf f /\
  o2_cfg_reads P sr f /\ o2_cfg_maps P (o2_cfg_djmp_targets f) I m n /\
  o2_map_cut f m n s t /\
  (terminates (o2_oracle_iter K f s) \/ terminates (o2_oracle_iter K f t)) ==>
  o2_cut_result_rel (o2_map_exit f m n) (o2_oracle_iter K f s) (o2_oracle_iter K f t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `s.vs_current_bb = t.vs_current_bb` by fs[o2_map_cut_def] >>
  qpat_x_assum `terminates _ \/ _` mp_tac >> simp[o2_oracle_iter_def] >>
  Cases_on `lookup_block t.vs_current_bb f.fn_blocks` >- simp[terminates_def] >>
  simp[] >> disch_tac >>
  drule_then assume_tac lookup_block_MEM >>
  irule o2_map_block_pair >> simp[] >> qexistsl_tac [`P`,`sr`] >> simp[]
QED

Theorem o2_map_pair_one[local]:
  o2_cut_result_rel (o2_map_exit f m n) a (o2_oracle_iter K f t) ==>
  o2_cut_chunk K f (fn_labels f) 1 t (o2_oracle_iter K f t) /\
  o2_cut_result_rel (o2_map_cut f m n) a (o2_oracle_iter K f t)
Proof
  strip_tac >> drule_then strip_assume_tac o2_cut_result_rel_terminates >>
  simp[o2_cut_chunk_one] >> conj_tac
  >- (rpt strip_tac >> gvs[o2_map_exit_def, o2_map_cut_def]) >>
  first_x_assum (irule o MATCH_MP o2_cut_result_rel_mono) >> simp[o2_map_exit_def]
QED

Theorem o2_map_chunk:
  wf_function f /\ fn_inst_wf f /\ o2_cfg_reads P sr f /\
  o2_cfg_maps P (o2_cfg_djmp_targets f) I m n ==>
  o2_chunk_sim 1 (o2_map_cut f m n) f f
Proof
  strip_tac >> pure_rewrite_tac[o2_chunk_sim_def] >> rpt gen_tac >> strip_tac >>
  `!K. (terminates (o2_oracle_iter K f s) \/ terminates (o2_oracle_iter K f t)) ==>
       o2_cut_chunk K f (fn_labels f) 1 t (o2_oracle_iter K f t) /\
       o2_cut_result_rel (o2_map_cut f m n) (o2_oracle_iter K f s) (o2_oracle_iter K f t)` by
    (rpt gen_tac >> disch_tac >> irule o2_map_pair_one >> irule o2_map_iter_pair >>
     simp[] >> qexistsl_tac [`P`,`sr`] >> simp[]) >>
  conj_tac
  >- (strip_tac >> qexistsl_tac [`1`,`o2_oracle_iter K f t`] >> metis_tac[LESS_EQ_REFL]) >>
  rpt gen_tac >> strip_tac >>
  `terminates (o2_oracle_iter K f t)` by metis_tac[o2_chunk_iter_success] >>
  first_x_assum (qspec_then `K` mp_tac) >> simp[] >>
  metis_tac[o2_cut_chunk_deterministic]
QED

(* A mapped cursor uses the same block and index, just a different label map. *)
Theorem o2_map_cut_active[local]:
  o2_map_cut f m n s t ==> (active_inst f j s <=> active_inst f j t)
Proof
  simp[o2_map_cut_def, active_inst_def]
QED

Theorem o2_map_active_instruction[local]:
  wf_function f /\ active_inst f j t /\
  lookup_block t.vs_current_bb f.fn_blocks = SOME bb ==>
  get_instruction bb t.vs_inst_idx = SOME j
Proof
  rw[wf_function_def, fn_labels_def, active_inst_def] >>
  drule_all_then assume_tac MEM_lookup_block >> gvs[get_instruction_def]
QED

Theorem o2_map_enters[local]:
  fn_inst_wf f /\ o2_map_cut f m n u v /\ enters_block f v t ==>
  ?s bb. enters_block f u s /\ o2_map_cut f m n s t /\
    lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
    phi_prefix_length bb.bb_instructions <= t.vs_inst_idx
Proof
  rw[enters_block_def] >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `?u' v'. eval_phis u bb.bb_instructions = OK u' /\
           eval_phis v bb.bb_instructions = OK v' /\
           o2_map_cut f m n (u' with vs_inst_idx := phi_prefix_length bb.bb_instructions)
                            (v' with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (irule o2_map_phis >> simp[] >> metis_tac[]) >>
  gvs[] >>
  `u.vs_current_bb = v.vs_current_bb` by fs[o2_map_cut_def] >>
  drule_then strip_assume_tac o2_eval_phis_controls >>
  qexistsl_tac [`u' with vs_inst_idx := phi_prefix_length bb.bb_instructions`, `bb`] >>
  simp[] >> metis_tac[]
QED

Theorem o2_map_aligned_ok[local]:
  wf_function f /\ fn_inst_wf f /\ o2_cfg_reads P sr f /\
  o2_cfg_maps P (o2_cfg_djmp_targets f) I m n /\ o2_map_cut f m n s t /\
  lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
  phi_prefix_length bb.bb_instructions <= t.vs_inst_idx /\
  get_instruction bb t.vs_inst_idx = SOME j /\ o2_oracle_step K j t = OK v ==>
  ?u. o2_oracle_step K j s = OK u /\
    (if is_terminator j.inst_opcode then o2_map_cut f m n u v
     else o2_map_cut f m n (u with vs_inst_idx := SUC s.vs_inst_idx)
                          (v with vs_inst_idx := SUC t.vs_inst_idx))
Proof
  strip_tac >> `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[o2_map_cut_def] >>
  `o2_cut_result_rel
    (\u w. if is_terminator j.inst_opcode then
        ~u.vs_halted /\ ~w.vs_halted /\ o2_map_exit f m n u w
      else o2_map_cut f m n (u with vs_inst_idx := SUC s.vs_inst_idx)
                            (w with vs_inst_idx := SUC t.vs_inst_idx))
    (o2_oracle_step K j s) (o2_oracle_step K j t)` by
    (irule o2_map_aligned_step >> simp[terminates_def] >>
     conj_tac >- (qexists_tac `bb` >> simp[]) >>
     qexistsl_tac [`P`, `sr`] >> simp[]) >>
  pop_assum mp_tac >> Cases_on `is_terminator j.inst_opcode` >>
  simp[o2_map_exit_def] >> metis_tac[]
QED

(* Keep the post-PHI index bound at every active mapped cursor. *)
Theorem o2_map_frame_prefix_cursor[local]:
  !K f t0 j t. o2_frame_prefix K f t0 j t ==>
  !P sr m n s0.
    wf_function f /\ fn_inst_wf f /\ o2_cfg_reads P sr f /\
    o2_cfg_maps P (o2_cfg_djmp_targets f) I m n /\ o2_map_cut f m n s0 t0 ==>
    ?bb s. o2_frame_prefix K f s0 j s /\ o2_map_cut f m n s t /\
      lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
      get_instruction bb t.vs_inst_idx = SOME j /\
      phi_prefix_length bb.bb_instructions <= t.vs_inst_idx
Proof
  ho_match_mp_tac o2_frame_prefix_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (drule_all_then strip_assume_tac o2_map_enters >>
      drule_all_then assume_tac o2_map_active_instruction >>
      metis_tac[o2_map_cut_active, o2_frame_prefix_start]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  drule_all_then strip_assume_tac o2_map_aligned_ok
  >- (rename1 `o2_oracle_step K i t = OK v` >>
      qpat_x_assum `if _ then _ else _` mp_tac >> simp[] >> strip_tac >>
      `v.vs_current_bb = t.vs_current_bb` by metis_tac[o2_oracle_nonterm_keeps_bb] >>
      qmatch_asmsub_abbrev_tac `active_inst _ _ t'` >>
      `lookup_block t'.vs_current_bb f.fn_blocks = SOME bb` by simp[Abbr `t'`] >>
      drule_all_then assume_tac o2_map_active_instruction >>
      rename1 `o2_oracle_step K i s = OK u_src` >>
      qexistsl_tac [`bb`, `u_src with vs_inst_idx := SUC s.vs_inst_idx`] >>
      fs[Abbr `t'`] >> irule o2_frame_prefix_next >>
      reverse conj_tac >- (qexists_tac `i` >> simp[]) >>
      metis_tac[o2_map_cut_active]) >>
  qpat_x_assum `if _ then _ else _` mp_tac >> simp[] >> strip_tac >>
  drule_all_then strip_assume_tac o2_map_enters >>
  drule_all_then assume_tac o2_map_active_instruction >>
  metis_tac[o2_map_cut_active, o2_map_cut_def, o2_frame_prefix_block]
QED

Theorem o2_map_frame_prefix_project:
  wf_function f /\ fn_inst_wf f /\ o2_cfg_reads P sr f /\
  o2_cfg_maps P (o2_cfg_djmp_targets f) I m n /\
  o2_map_cut f m n s0 t0 /\ o2_frame_prefix K f t0 j t ==>
    ?s. o2_frame_prefix K f s0 j s /\
      s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
      supply_state_agree f s (t with vs_labels := s.vs_labels) /\
      (!op. MEM op (inst_value_operands j) ==> eval_operand op s = eval_operand op t)
Proof
  strip_tac >> drule_all_then strip_assume_tac o2_map_frame_prefix_cursor >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  `MEM j bb.bb_instructions /\ j.inst_opcode <> PHI` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM, supply_body_non_phi]) >>
  `!op. MEM op (inst_value_operands j) ==> eval_operand op s = eval_operand op t` by
    metis_tac[o2_map_value_operands] >>
  qexists_tac `s` >> fs[o2_map_cut_def]
QED

Theorem o2_cfg_trace_chunks:
  !rows P x m y n.
    o2_cfg_split_trace P x m rows y n /\ wf_function (SND x) /\ fn_inst_wf (SND x) ==>
    o2_chunk_sim (2 ** LENGTH rows) (o2_trace_cut x m rows n) (SND x) (SND y)
Proof
  Induct
  >- (simp[o2_cfg_split_trace_def] >> rpt strip_tac >>
      `o2_trace_cut x m [] n = o2_map_cut (SND x) m n` by simp[FUN_EQ_THM, o2_trace_cut_def] >>
      simp[] >> irule o2_map_chunk >> metis_tac[]) >>
  PairCases >> simp[o2_cfg_split_trace_def, EXP, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac o2_chunk_edge_growth >>
  `wf_function h2 /\ fn_inst_wf h2` by
    fs[o2_cfg_split_edge_def, o2_cfg_split_shape_def, supply_norm_inv_def] >>
  first_x_assum (drule_then mp_tac) >> simp[] >> strip_tac >>
  `o2_trace_cut (p_1,p_2) m ((h0,(h1,h2),h3)::rows) n =
   (\s t. ?u. o2_split_cut p_2 m h0 h3 s u /\ o2_trace_cut (h1,h2) h3 rows n u t)` by
    simp[FUN_EQ_THM, o2_trace_cut_def] >>
  simp[] >> irule o2_chunk_sim_compose >> simp[] >>
  conj_tac >- metis_tac[o2_trace_cut_fields] >>
  qexists_tac `h2` >> simp[] >> metis_tac[o2_cfg_split_chunk]
QED

Theorem o2_chunk_sim_weaken:
  o2_chunk_sim a R f g /\ a <= b ==> o2_chunk_sim b R f g
Proof
  simp[o2_chunk_sim_def] >> metis_tac[LESS_EQ_TRANS]
QED

(* Packaging for the common context-wide budget: exponentiation is bounded
   by the final number of blocks, not multiplied once per function. *)
Theorem o2_cfg_trace_fn_chunk_ok:
  o2_cfg_split_trace P x m rows y n /\ wf_function (SND x) /\ fn_inst_wf (SND x) /\
  LENGTH (SND y).fn_blocks <= bound /\
  R (SND x) (SND y) = o2_trace_cut x m rows n ==>
  o2_fn_chunk_ok (2 ** bound) R m n (SND x) (SND y)
Proof
  strip_tac >> drule_then strip_assume_tac o2_cfg_trace_entry >>
  drule_all_then assume_tac o2_cfg_trace_chunks >>
  drule_then assume_tac o2_cfg_trace_admin >>
  drule_then assume_tac o2_cfg_split_trace_length >>
  simp[o2_fn_chunk_ok_def] >>
  conj_tac >- metis_tac[o2_trace_cut_fields] >>
  irule o2_chunk_sim_weaken >> qexists_tac `2 ** LENGTH rows` >> simp[] >>
  irule bitTheory.TWOEXP_MONO2 >> decide_tac
QED
