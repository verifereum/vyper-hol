(* Pre-PHI boundaries of one annotated edge split. *)
Theory o2CfgNormCut
Ancestors
  o2CfgNormShape o2CfgNormCallOracle o2DataLayout cfgNormSupplySim cfgNormBase
  o1PassLift stateFrame venomState venomExecSemantics venomExecProps
  venomExecProofs venomWf venomInst irSupply finite_map list option
  execEquivParamBase

Definition o2_split_cut_def:
  o2_split_cut f m e n s t <=>
    s.vs_labels = m /\ t.vs_labels = n /\
    supply_state_agree f s (t with vs_labels := m) /\
    ~s.vs_halted /\ ~t.vs_halted /\ s.vs_current_bb = t.vs_current_bb /\
    supply_entry_defined f s /\
    case s.vs_prev_bb of
      NONE => t.vs_prev_bb = NONE /\ fn_entry_label f = SOME s.vs_current_bb
    | SOME p => fn_cfg_edge f p s.vs_current_bb /\
        if p = e.ocs_pred.bb_label /\ s.vs_current_bb = e.ocs_target.bb_label then
          t.vs_prev_bb = SOME e.ocs_forward.bb_label /\
          (!x y. ALOOKUP e.ocs_repls x = SOME y ==>
                 lookup_var y t = lookup_var x s)
        else t.vs_prev_bb = SOME p
End

Theorem o2_split_cut_entry:
  fn_entry_state f s /\ fn_entry_state f t /\
  s.vs_labels = m /\ t.vs_labels = n /\
  supply_state_agree f s (t with vs_labels := m) ==>
  o2_split_cut f m e n s t
Proof
  simp[fn_entry_state_def, o2_split_cut_def] >>
  metis_tac[supply_entry_defined_entry, SOME_11]
QED

Theorem o2_split_cut_map_entry:
  fn_entry_state f s ==>
  o2_split_cut f s.vs_labels e n s (s with vs_labels := n)
Proof
  strip_tac >> irule o2_split_cut_entry >> fs[fn_entry_state_def]
QED

Theorem o2_supply_state_agree_labels:
  supply_state_agree f s t ==>
  supply_state_agree f (s with vs_labels := m) (t with vs_labels := m)
Proof
  simp[supply_state_agree_def, lookup_var_def] >> strip_tac >>
  qpat_assum `execution_frame _ = execution_frame _`
    (mp_tac o AP_TERM ``\s:venom_state. s with vs_labels := m``) >>
  simp[execution_frame_def]
QED

Theorem o2_resolve_phi_wf_var[local]:
  phi_well_formed ops /\ resolve_phi p ops = SOME op ==>
  ?v. op = Var v
Proof
  strip_tac >> drule_then (qspec_then `p` assume_tac) resolve_phi_phi_pairs >>
  Cases_on `ALOOKUP (phi_pairs ops) p` >> gvs[]
QED

(* Changing the map of a well-formed PHI only changes the map of its
   result. Its selected operand, if present, must be a variable. *)
Theorem o2_eval_one_phi_labels[local]:
  phi_well_formed i.inst_operands ==>
  eval_one_phi (s with vs_labels := m) i = eval_one_phi s i
Proof
  strip_tac >> Cases_on `i.inst_outputs` >> simp[eval_one_phi_def] >>
  Cases_on `t` >> simp[eval_one_phi_def] >>
  Cases_on `s.vs_prev_bb` >> simp[eval_one_phi_def] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[] >>
  drule_all o2_resolve_phi_wf_var >> strip_tac >>
  simp[eval_operand_def, lookup_var_def]
QED

Theorem o2_eval_phis_labels:
  !xs s m. EVERY inst_wf xs ==>
    eval_phis (s with vs_labels := m) xs =
      result_with_labels m (eval_phis s xs)
Proof
  Induct >> simp[eval_phis_def, result_with_labels_def] >> rpt gen_tac >> strip_tac >>
  reverse (Cases_on `h.inst_opcode = PHI`)
  >- simp[result_with_labels_def] >>
  `phi_well_formed h.inst_operands` by fs[inst_wf_def] >>
  simp[o2_eval_one_phi_labels] >>
  Cases_on `eval_one_phi s h` >> simp[result_with_labels_def] >>
  PairCases_on `x` >> Cases_on `eval_phis s xs` >>
  simp[result_with_labels_def, update_var_def]
QED

Definition o2_split_image_def:
  o2_split_image e =
    supply_block_image e.ocs_pred e.ocs_target e.ocs_forward e.ocs_repls
End

Theorem o2_split_image_lookup:
  o2_cfg_split_shape (sr,f) e (tr,g) /\
  lookup_block l f.fn_blocks = SOME bb ==>
  lookup_block l g.fn_blocks = SOME (o2_split_image e bb)
Proof
  simp[o2_cfg_split_shape_def, o2_split_image_def] >> strip_tac >>
  qpat_assum `supply_norm_inv sr f`
    (strip_assume_tac o MATCH_MP supply_norm_inv_projections) >>
  `MEM bb f.fn_blocks /\ bb.bb_label = l` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `~MEM e.ocs_forward.bb_label (fn_labels f)` by
    metis_tac[supply_split_label_not_old] >>
  `e.ocs_forward.bb_label <> bb.bb_label` by
    (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  metis_tac[insert_split_supply_image_lookup]
QED

Theorem o2_other_phis_pair[local]:
  MEM bb f.fn_blocks /\ supply_state_agree f s t /\
  s.vs_prev_bb = t.vs_prev_bb /\
  (bb.bb_label = e.ocs_target.bb_label ==>
     s.vs_prev_bb <> SOME e.ocs_pred.bb_label /\
     s.vs_prev_bb <> SOME e.ocs_forward.bb_label) ==>
  let xs = bb.bb_instructions; ys = (o2_split_image e bb).bb_instructions in
    (!u. eval_phis s xs = OK u ==>
         ?v. eval_phis t ys = OK v /\ supply_state_agree f u v) /\
    (!v. eval_phis t ys = OK v ==>
         ?u. eval_phis s xs = OK u /\ supply_state_agree f u v)
Proof
  simp[o2_split_image_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> irule supply_other_entry_phis >> simp[] >>
      qexists_tac `s` >> simp[]) >>
  rpt strip_tac >> irule supply_other_entry_phis_reverse >> simp[] >>
  qexistsl_tac [`e.ocs_pred`, `e.ocs_repls`, `e.ocs_forward`, `t`, `e.ocs_target`] >>
  simp[] >> metis_tac[]
QED

Theorem o2_cut_same_map_phis[local]:
  o2_cfg_split_shape (sr,f) e (tr,g) /\
  o2_split_cut f m e m s t /\ MEM bb f.fn_blocks /\
  bb.bb_label = s.vs_current_bb ==>
  let xs = bb.bb_instructions; ys = (o2_split_image e bb).bb_instructions in
    (!u. eval_phis s xs = OK u ==>
         ?v. eval_phis t ys = OK v /\ supply_state_agree f u v) /\
    (!v. eval_phis t ys = OK v ==>
         ?u. eval_phis s xs = OK u /\ supply_state_agree f u v)
Proof
  simp[o2_cfg_split_shape_def, o2_split_cut_def] >> strip_tac >>
  qpat_assum `supply_norm_inv sr f`
    (strip_assume_tac o MATCH_MP supply_norm_inv_projections) >>
  `t with vs_labels := m = t` by simp[] >>
  fs[] >>
  `~MEM e.ocs_forward.bb_label (fn_labels f)` by
    metis_tac[supply_split_label_not_old] >>
  `!p. fn_cfg_edge f p s.vs_current_bb ==> p <> e.ocs_forward.bb_label` by
    metis_tac[supply_fresh_label_no_edges] >>
  Cases_on `s.vs_prev_bb`
  >- (irule (SIMP_RULE bool_ss [LET_THM] o2_other_phis_pair) >> fs[]) >>
  rename1 `s.vs_prev_bb = SOME p` >>
  Cases_on `p = e.ocs_pred.bb_label /\ s.vs_current_bb = e.ocs_target.bb_label`
  >- (fs[] >> simp[o2_split_image_def, supply_eval_phis_block_image] >>
      `!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
           resolve_phi e.ocs_forward.bb_label i.inst_operands = NONE /\
           (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars f))` by
        (rpt strip_tac
         >- metis_tac[supply_split_resolve_phi_fresh] >>
         metis_tac[supply_operand_in_fn]) >>
      metis_tac[supply_eval_phis_forwarded, supply_eval_phis_forwarded_reverse]) >>
  irule (SIMP_RULE bool_ss [LET_THM] o2_other_phis_pair) >> fs[] >> metis_tac[]
QED

Theorem o2_eval_phis_controls:
  eval_phis s xs = OK u ==>
  u.vs_labels = s.vs_labels /\ u.vs_current_bb = s.vs_current_bb /\
  u.vs_prev_bb = s.vs_prev_bb /\ u.vs_halted = s.vs_halted
Proof
  disch_then (mp_tac o MATCH_MP eval_phis_only_updates_vs_vars) >>
  disch_then (fn th => once_rewrite_tac[th]) >> simp[]
QED

(* Either successful PHI evaluation fixes the pair of body states. The
   index used by exec is the common prefix length, not an incoming index. *)
Theorem o2_split_cut_phis:
  o2_cfg_split_shape (sr,f) e (tr,g) /\ o2_split_cut f m e n s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==>
  let xs = bb.bb_instructions; ys = (o2_split_image e bb).bb_instructions in
    phi_prefix_length ys = phi_prefix_length xs /\
    (((?u. eval_phis s xs = OK u) \/ (?v. eval_phis t ys = OK v)) ==>
     ?u v. eval_phis s xs = OK u /\ eval_phis t ys = OK v /\
           supply_state_agree f u (v with vs_labels := m) /\
           u.vs_labels = m /\ v.vs_labels = n /\
           u.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb /\
           u.vs_prev_bb = s.vs_prev_bb /\ v.vs_prev_bb = t.vs_prev_bb /\
           ~u.vs_halted /\ ~v.vs_halted)
Proof
  simp[] >> strip_tac >>
  conj_tac >- simp[o2_split_image_def, supply_block_image_phi_prefix] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `o2_split_cut f m e m s (t with vs_labels := m)` by
    (fs[o2_split_cut_def, lookup_var_def] >> Cases_on `s.vs_prev_bb` >> gvs[]) >>
  drule_all o2_cut_same_map_phis >> simp[] >> strip_tac >>
  `EVERY inst_wf (o2_split_image e bb).bb_instructions` by
    (`lookup_block s.vs_current_bb g.fn_blocks = SOME (o2_split_image e bb)` by
       metis_tac[o2_split_image_lookup] >>
     drule lookup_block_MEM >> strip_tac >>
     fs[o2_cfg_split_shape_def, supply_norm_inv_def, fn_inst_wf_def, EVERY_MEM] >>
     metis_tac[]) >>
  drule_then (qspecl_then [`t`, `m`] assume_tac) o2_eval_phis_labels >>
  strip_tac >>
  `?u v. eval_phis s bb.bb_instructions = OK u /\
        eval_phis t (o2_split_image e bb).bb_instructions = OK v /\
        supply_state_agree f u (v with vs_labels := m)` by
    (Cases_on `eval_phis t (o2_split_image e bb).bb_instructions` >>
     fs[result_with_labels_def] >> metis_tac[]) >>
  qexistsl_tac [`u`, `v`] >>
  imp_res_tac o2_eval_phis_controls >> gvs[o2_split_cut_def, result_with_labels_def]
QED

Theorem o2_split_cut_other:
  s.vs_labels = m /\ t.vs_labels = n /\
  supply_state_agree f s (t with vs_labels := m) /\
  ~s.vs_halted /\ ~t.vs_halted /\ s.vs_current_bb = t.vs_current_bb /\
  supply_entry_defined f s /\
  s.vs_prev_bb = SOME p /\ t.vs_prev_bb = SOME p /\
  fn_cfg_edge f p s.vs_current_bb /\
  ~(p = e.ocs_pred.bb_label /\ s.vs_current_bb = e.ocs_target.bb_label) ==>
  o2_split_cut f m e n s t
Proof
  strip_tac >> gvs[o2_split_cut_def] >> metis_tac[]
QED

Theorem o2_split_forward_fresh:
  o2_cfg_split_shape (sr,f) e (tr,g) ==>
  ~MEM e.ocs_forward.bb_label (fn_labels f)
Proof
  simp[o2_cfg_split_shape_def, supply_norm_inv_def] >>
  metis_tac[supply_split_label_not_old]
QED

Theorem o2_split_forward_lookup:
  o2_cfg_split_shape (sr,f) e (tr,g) ==>
  lookup_block e.ocs_forward.bb_label g.fn_blocks = SOME e.ocs_forward
Proof
  strip_tac >> drule_then assume_tac o2_split_forward_fresh >>
  fs[o2_cfg_split_shape_def, fn_labels_def] >>
  metis_tac[insert_split_supply_split_lookup]
QED

Theorem o2_split_forward_no_invoke:
  o2_cfg_split_shape (sr,f) e (tr,g) ==>
  EVERY (\i. i.inst_opcode <> INVOKE) e.ocs_forward.bb_instructions
Proof
  simp[o2_cfg_split_shape_def] >> strip_tac >>
  drule supply_split_opcodes >> simp[EVERY_MEM] >>
  disch_tac >> rpt strip_tac >> first_x_assum drule >> simp[]
QED

Theorem o2_split_forward_run_block:
  o2_cfg_split_shape (sr,f) e (tr,g) /\
  supply_state_agree f s (t with vs_labels := s.vs_labels) /\
  ~s.vs_halted /\ ~t.vs_halted /\ t.vs_current_bb = e.ocs_forward.bb_label /\
  EVERY (\x. MEM x sr.irs_used_vars /\ IS_SOME (lookup_var x s))
    (nub (phi_vars_needing_forward e.ocs_pred.bb_label e.ocs_pred
                                   e.ocs_target.bb_instructions)) ==>
  ?u. run_block fuel C e.ocs_forward t = OK u /\
      supply_state_agree f s (u with vs_labels := s.vs_labels) /\
      (!x y. ALOOKUP e.ocs_repls x = SOME y ==> lookup_var y u = lookup_var x s) /\
      u.vs_current_bb = e.ocs_target.bb_label /\
      u.vs_prev_bb = SOME e.ocs_forward.bb_label /\ u.vs_inst_idx = 0 /\
      ~u.vs_halted /\ u.vs_labels = t.vs_labels
Proof
  strip_tac >>
  qpat_assum `o2_cfg_split_shape _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2_cfg_split_shape_def]) >>
  qpat_assum `supply_norm_inv sr f`
    (strip_assume_tac o MATCH_MP supply_norm_inv_projections) >>
  qabbrev_tac `z = s with vs_labels := t.vs_labels` >>
  `supply_state_agree f z t` by
    (drule_then (qspec_then `t.vs_labels` mp_tac) o2_supply_state_agree_labels >>
     simp[Abbr `z`]) >>
  `EVERY (\x. MEM x sr.irs_used_vars /\ IS_SOME (lookup_var x z))
    (nub (phi_vars_needing_forward e.ocs_pred.bb_label e.ocs_pred
                                   e.ocs_target.bb_instructions))` by
    fs[Abbr `z`, lookup_var_def] >>
  drule_all supply_split_exec_agree >>
  disch_then (qspecl_then [`fuel`, `C`] strip_assume_tac) >>
  `run_block fuel C e.ocs_forward t = OK mid` by
    (drule_then (qspec_then `t` strip_assume_tac) supply_split_no_phi_entry >>
     simp[run_block_def]) >>
  qexists_tac `mid` >> simp[] >>
  `mid.vs_labels = t.vs_labels` by metis_tac[run_block_preserves_labels] >>
  `~mid.vs_halted` by metis_tac[supply_state_agree_halted] >>
  qpat_assum `supply_state_agree f z mid`
    (mp_tac o Q.INST [`m` |-> `s.vs_labels`] o MATCH_MP o2_supply_state_agree_labels) >>
  fs[Abbr `z`, lookup_var_def]
QED

(* A related exit along the redirected edge consumes exactly the new
   forwarding block, preserving the old pre-PHI values for the next cut. *)
Theorem o2_split_cut_forward:
  o2_cfg_split_shape (sr,f) e (tr,g) /\
  s.vs_labels = m /\ t.vs_labels = n /\
  supply_entry_defined f s /\
  supply_state_agree f s (t with vs_labels := m) /\ ~s.vs_halted /\ ~t.vs_halted /\
  s.vs_prev_bb = SOME e.ocs_pred.bb_label /\ s.vs_current_bb = e.ocs_target.bb_label /\
  t.vs_current_bb = e.ocs_forward.bb_label /\
  EVERY (\x. MEM x sr.irs_used_vars /\ IS_SOME (lookup_var x s))
    (nub (phi_vars_needing_forward e.ocs_pred.bb_label e.ocs_pred
                                   e.ocs_target.bb_instructions)) ==>
  ?u. o2_oracle_iter oracle g t = OK u /\ u.vs_inst_idx = 0 /\ o2_split_cut f m e n s u
Proof
  strip_tac >> qpat_x_assum `s.vs_labels = m` (SUBST_ALL_TAC o SYM) >>
  drule_all o2_split_forward_run_block >>
  disch_then (qspecl_then [`0`, `ARB`] strip_assume_tac) >>
  `lookup_block t.vs_current_bb g.fn_blocks = SOME e.ocs_forward` by
    metis_tac[o2_split_forward_lookup] >>
  `!bb. lookup_block t.vs_current_bb g.fn_blocks = SOME bb ==>
       EVERY (\i. i.inst_opcode <> INVOKE) bb.bb_instructions` by
    (simp[] >> metis_tac[o2_split_forward_no_invoke]) >>
  qexists_tac `u` >> simp[] >> conj_tac
  >- (irule EQ_TRANS >>
      qexists_tac `o2_oracle_iter (o2_real_oracle ARB t.vs_labels 0) g t` >>
      simp[o2_oracle_iter_no_invoke, o2_oracle_iter_replay, o2_iter_exit_def]) >>
  fs[o2_split_cut_def, o2_cfg_split_shape_def]
QED
