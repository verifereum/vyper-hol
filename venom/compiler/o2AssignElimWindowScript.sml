Theory o2AssignElimWindow
Ancestors
  assignElimDefs passSharedDefs assignElimMap assignElimStructure assignElimStep
  o2AssignElimPtr venomWf venomWfProps venomFnInstsProofs venomInst
  venomState venomExecSemantics decodeAbortDefs decodeWindowRun
  decodeWindowStutter readWindowTransport ptrDiscipline frameHistoryCfg frameExecutionHistory
  simplifyCfgDataflow[qualified] irSupply allocaRemapSSA
  list rich_list[qualified] finite_map pred_set arithmetic While

Definition ae_deleted_def:
  ae_deleted fn inst <=> is_forwardable_assign (phi_used_vars fn) inst
End

Theorem ae_window_slice:
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label ==>
  ?b pre post. MEM b fn.fn_blocks /\ fn_reachable fn b.bb_label /\
    b.bb_instructions = pre ++ TAKE n (DROP k bb.bb_instructions) ++ post
Proof
  strip_tac >> qexistsl_tac [`bb`, `TAKE k bb.bb_instructions`,
    `DROP n (DROP k bb.bb_instructions)`] >>
  `TAKE n (DROP k bb.bb_instructions) ++ DROP n (DROP k bb.bb_instructions) =
    DROP k bb.bb_instructions` by simp[TAKE_DROP] >>
  `TAKE k bb.bb_instructions ++ DROP k bb.bb_instructions =
    bb.bb_instructions` by simp[TAKE_DROP] >>
  metis_tac[APPEND_ASSOC]
QED

Theorem ae_frame_block_reachable:
  EVERY wf_function C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn inst s ==>
  fn_reachable fn s.vs_current_bb
Proof
  strip_tac >> drule_all frame_reachable_cfg_histories >> strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  fs[frame_history_cfg_def] >>
  irule simplifyCfgDataflowTheory.entry_path_member_reachable >>
  metis_tac[rich_listTheory.LAST_MEM]
QED

Theorem ae_copy_root:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM i bb.bb_instructions /\ ae_deleted fn i /\
  i.inst_outputs = [x] /\ i.inst_operands = [a] ==>
  FLOOKUP (assign_elim_copies fn) x =
    SOME (subst_op_map (assign_elim_copies fn) a) /\
  (!v. subst_op_map (assign_elim_copies fn) a = Var v ==>
       v NOTIN FDOM (assign_elim_copy fn))
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `is_forwardable_assign (phi_used_vars fn) i` by fs[ae_deleted_def] >>
  `FLOOKUP (assign_elim_copy fn) x = SOME a` by metis_tac[pin_copy_lookup] >>
  `i.inst_opcode = ASSIGN` by metis_tac[assign_elim_forwardable_shape] >>
  `!v. a = Var v ==> def_available_at fn bb (SOME i) v` by
    (rpt strip_tac >>
     irule def_on_all_paths_available >> simp[] >>
     fs[fn_defs_reach_uses_def] >>
     qpat_x_assum `!bb inst. _` (qspecl_then [`bb`, `i`] mp_tac) >>
     simp[]) >>
  `CARD (FDOM (assign_elim_copy fn) INTER
    {v | def_available_at fn bb (SOME i) v}) <= LENGTH (fn_insts fn)` by
    (irule LESS_EQ_TRANS >>
     qexists_tac `CARD (FDOM (assign_elim_copy fn))` >>
     simp[CARD_INTER_LESS_EQ, assign_elim_copy_domain_bound]) >>
  qabbrev_tac `r = assign_elim_resolve (assign_elim_copy fn)
      (LENGTH (fn_insts fn)) a` >>
  `!v. r = Var v ==> v NOTIN FDOM (assign_elim_copy fn)` by
    (simp[Abbr`r`] >> metis_tac[assign_elim_resolve_available]) >>
  `subst_op_map (assign_elim_copy fn) r = r` by
    (Cases_on `r` >> simp[subst_op_map_def, FLOOKUP_DEF] >> metis_tac[]) >>
  `subst_op_map (assign_elim_copies fn) a = r` by
    (simp[pin_subst_resolve, pin_resolve_funpow] >>
     irule pin_funpow_extend >> simp[] >>
     qexists_tac `LENGTH (fn_insts fn)` >> simp[Abbr`r`, pin_resolve_funpow]) >>
  simp[assign_elim_copies_def, FLOOKUP_o_f, Abbr`r`]
QED

Theorem ae_finished_key_not_root[local]:
  x IN FDOM (assign_elim_copy fn) /\
  (?k r. assign_elim_resolve (assign_elim_copy fn) k (Var x) = r /\
         subst_op_map (assign_elim_copy fn) r = r /\ r <> Var x) ==>
  subst_op_map (assign_elim_copies fn) op <> Var x
Proof
  simp[pin_subst_resolve] >> strip_tac >> strip_tac >>
  qabbrev_tac `m = assign_elim_copy fn` >>
  qabbrev_tac `n = SUC (LENGTH (fn_insts fn))` >>
  qabbrev_tac `r = assign_elim_resolve m k (Var x)` >>
  mp_tac (BETA_RULE (Q.ISPEC `\j. assign_elim_resolve m j op = r`
    LEAST_EXISTS_IMP)) >>
  impl_tac
  >- (qexists_tac `k + n` >> simp[pin_resolve_funpow, FUNPOW_ADD] >>
      fs[pin_resolve_funpow, Abbr`r`]) >>
  qabbrev_tac `j = LEAST fuel. assign_elim_resolve m fuel op = r` >>
  strip_tac >>
  `n < j` by
    (spose_not_then assume_tac >>
     `assign_elim_resolve m n op = r` by
       (REWRITE_TAC[pin_resolve_funpow] >> irule pin_funpow_extend >> simp[] >>
        qexists_tac `j` >> fs[pin_resolve_funpow]) >>
     gvs[]) >>
  `(!b. b < j ==> FUNPOW (subst_op_map m) b op <> r) /\
    FUNPOW (subst_op_map m) j op = r` by fs[pin_resolve_funpow] >>
  drule_all pin_funpow_before_end >> strip_tac >>
  `!b. b < n ==> assign_elim_resolve m b op <> Var x` by
    (rpt strip_tac >>
     qpat_x_assum `!a b. a < j /\ b < j /\ _ ==> a = b`
       (qspecl_then [`b`, `n`] mp_tac) >>
     fs[pin_resolve_funpow] >> decide_tac) >>
  drule_all pin_resolve_terminal_bound >> strip_tac >>
  assume_tac (Q.INST [`fn` |-> `fn`] assign_elim_copy_domain_bound) >>
  fs[Abbr`m`, Abbr`n`] >> decide_tac
QED

Theorem ae_deleted_var_absent:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM i bb.bb_instructions /\ ae_deleted fn i /\ MEM x i.inst_outputs ==>
  ~MEM x (fn_ir_vars (assign_elim_function fn))
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `is_forwardable_assign (phi_used_vars fn) i` by fs[ae_deleted_def] >>
  drule assign_elim_forwardable_shape >> strip_tac >> gvs[] >>
  rename1 `i.inst_outputs = [x]` >>
  drule_all ae_copy_root >> strip_tac >>
  `x IN FDOM (assign_elim_copy fn)` by
    (simp[assign_elim_copy_domain] >> metis_tac[]) >>
  qabbrev_tac `r = subst_op_map (assign_elim_copies fn) op` >>
  `subst_op_map (assign_elim_copy fn) r = r /\ r <> Var x` by
    (Cases_on `r` >> simp[subst_op_map_def, FLOOKUP_DEF] >> metis_tac[]) >>
  `assign_elim_resolve (assign_elim_copy fn)
      (SUC (LENGTH (fn_insts fn))) (Var x) = r` by
    (REWRITE_TAC[GSYM pin_subst_resolve] >> simp[subst_op_map_def]) >>
  `!a. subst_op_map (assign_elim_copies fn) a <> Var x` by
    (gen_tac >> irule ae_finished_key_not_root >> simp[] >>
     metis_tac[]) >>
  spose_not_then assume_tac >>
  fs[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >>
  rename1 `MEM target_bb (assign_elim_function fn).fn_blocks` >>
  rename1 `MEM j target_bb.bb_instructions` >>
  `MEM j (fn_insts (assign_elim_function fn))` by metis_tac[MEM_fn_insts] >>
  fs[pin_inst_members] >>
  rename1 `MEM source (fn_insts fn)` >>
  `i <> source` by metis_tac[] >>
  `~MEM x source.inst_outputs` by
    (strip_tac >> `i = source` by
      metis_tac[allocaRemapSSATheory.ssa_unique_output, MEM]) >>
  Cases_on `source.inst_opcode = PHI` >>
  gvs[subst_operands_map_def, MEM_MAP] >>
  drule fn_insts_mem_block >> strip_tac >>
  metis_tac[assign_elim_phi_operand_kept]
QED

Theorem ae_subst_root_target:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM i bb.bb_instructions /\ i.inst_opcode <> PHI /\
  MEM op i.inst_operands /\
  subst_op_map (assign_elim_copies fn) op = Var w ==>
  w NOTIN FDOM (assign_elim_copy fn) /\
  MEM w (fn_ir_vars (assign_elim_function fn))
Proof
  strip_tac >> Cases_on `op` >> gvs[subst_op_map_def] >>
  rename1 `MEM (Var v) i.inst_operands` >>
  `def_available_at fn bb (SOME i) v` by
    (irule def_on_all_paths_available >> simp[] >>
     fs[fn_defs_reach_uses_def] >>
     qpat_x_assum `!bb inst. _` (qspecl_then [`bb`, `i`] mp_tac) >>
     simp[]) >>
  `subst_op_map (assign_elim_copies fn) (Var v) = Var w` by
    simp[subst_op_map_def] >>
  drule_all assign_elim_subst_available >> strip_tac >> simp[] >>
  fs[def_available_at_def] >>
  rename1 `MEM w root_inst.inst_outputs` >>
  `~is_forwardable_assign (phi_used_vars fn) root_inst` by
    metis_tac[pin_writer_kept] >>
  `MEM root_inst (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `MEM (if root_inst.inst_opcode = PHI then root_inst
        else subst_operands_map (assign_elim_copies fn) root_inst)
        (fn_insts (assign_elim_function fn))` by
    (simp[pin_inst_members] >> qexists_tac `root_inst` >> simp[]) >>
  drule fn_insts_mem_block >> strip_tac >>
  irule (iffRL fn_ir_vars_member) >>
  metis_tac[pin_kept_fields]
QED

Theorem ae_window_pure1[local]:
  exec_pure1 f i s = OK u /\
  (!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
      eval_operand (subst_op_map m op) t = SOME w) ==>
  ?out w. i.inst_outputs = [out] /\ u = update_var out w s /\
    exec_pure1 f (subst_operands_map m i) t = OK (update_var out w t)
Proof
  strip_tac >> gvs[exec_pure1_def, AllCaseEqs(), subst_operands_map_def] >>
  res_tac >> simp[] >> metis_tac[]
QED

Theorem ae_window_pure2[local]:
  exec_pure2 f i s = OK u /\
  (!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
      eval_operand (subst_op_map m op) t = SOME w) ==>
  ?out w. i.inst_outputs = [out] /\ u = update_var out w s /\
    exec_pure2 f (subst_operands_map m i) t = OK (update_var out w t)
Proof
  strip_tac >> gvs[exec_pure2_def, AllCaseEqs(), subst_operands_map_def] >>
  res_tac >> simp[] >> metis_tac[]
QED

Theorem ae_window_pure3[local]:
  exec_pure3 f i s = OK u /\
  (!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
      eval_operand (subst_op_map m op) t = SOME w) ==>
  ?out w. i.inst_outputs = [out] /\ u = update_var out w s /\
    exec_pure3 f (subst_operands_map m i) t = OK (update_var out w t)
Proof
  strip_tac >> gvs[exec_pure3_def, AllCaseEqs(), subst_operands_map_def] >>
  res_tac >> simp[] >> metis_tac[]
QED

Theorem ae_window_pure_step[local]:
  (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
   (i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = [])) /\
  inst_wf i /\ step_inst_base i s = OK u /\
  (!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
     eval_operand (subst_op_map m op) t = SOME w) ==>
  (?out w. i.inst_outputs = [out] /\ u = update_var out w s /\
    step_inst_base (subst_operands_map m i) t = OK (update_var out w t)) \/
  (i.inst_outputs = [] /\ u = s /\
    step_inst_base (subst_operands_map m i) t = OK t)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  Cases_on `i.inst_opcode = NOP`
  >- gvs[pure_decode_opcode_def, operand_only_opcode_def,
         step_inst_base_opcode_eqs, subst_operands_map_def] >>
  Cases_on `i.inst_opcode = ASSERT`
  >- (gvs[step_inst_base_opcode_eqs, subst_operands_map_def, inst_wf_def,
           AllCaseEqs()] >> res_tac >> simp[]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (gvs[step_inst_base_opcode_eqs, subst_operands_map_def, AllCaseEqs()] >>
      res_tac >> simp[] >> metis_tac[]) >>
  `(subst_operands_map m i).inst_opcode = i.inst_opcode` by
    simp[subst_operands_map_def] >>
  gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  simp[step_inst_base_opcode_eqs] >>
  qpat_x_assum `step_inst_base i s = OK u` mp_tac >>
  simp[step_inst_base_opcode_eqs] >> strip_tac >>
  disj1_tac >>
  FIRST [irule ae_window_pure1, irule ae_window_pure2, irule ae_window_pure3] >>
  simp[] >> metis_tac[]
QED

Theorem ae_window_operand_eval[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM i bb.bb_instructions /\ i.inst_opcode <> PHI /\
  t.vs_labels = s.vs_labels /\
  (!v. MEM v (fn_ir_vars (assign_elim_function fn)) ==>
       lookup_var v t = lookup_var v s) /\
  (!x r w. FLOOKUP (assign_elim_copies fn) x = SOME r /\
       MEM (Var x) i.inst_operands /\ lookup_var x s = SOME w ==>
       eval_operand r t = SOME w) ==>
  !op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
    eval_operand (subst_op_map (assign_elim_copies fn) op) t = SOME w
Proof
  strip_tac >> Cases >> simp[eval_operand_def, subst_op_map_def] >>
  rpt strip_tac >> rename1 `MEM (Var v) i.inst_operands` >>
  Cases_on `FLOOKUP (assign_elim_copies fn) v` >> simp[]
  >- (`subst_op_map (assign_elim_copies fn) (Var v) = Var v` by
        simp[subst_op_map_def] >>
      drule_all ae_subst_root_target >> simp[eval_operand_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem ae_window_order_tail[local]:
  (!x r k n. FLOOKUP copies x = SOME r /\
     k < n /\ n < LENGTH (i::xs) /\
     (?v. r = Var v /\ MEM v (EL k (i::xs)).inst_outputs) /\
     MEM (Var x) (EL n (i::xs)).inst_operands ==>
     ?m. k < m /\ m < n /\ MEM x (EL m (i::xs)).inst_outputs) ==>
  !x r k n. FLOOKUP copies x = SOME r /\
     k < n /\ n < LENGTH xs /\
     (?v. r = Var v /\ MEM v (EL k xs).inst_outputs) /\
     MEM (Var x) (EL n xs).inst_operands ==>
     ?m. k < m /\ m < n /\ MEM x (EL m xs).inst_outputs
Proof
  rpt strip_tac >>
  first_x_assum (qspecl_then [`x`,`Var v`,`SUC k`,`SUC n`] mp_tac) >>
  simp[] >> strip_tac >> Cases_on `m` >> fs[] >>
  qexists_tac `n'` >> simp[]
QED

Theorem ae_window_copy_tail[local]:
  (!x r k n. FLOOKUP copies x = SOME r /\
     k < n /\ n < LENGTH (i::xs) /\
     (?v. r = Var v /\ MEM v (EL k (i::xs)).inst_outputs) /\
     MEM (Var x) (EL n (i::xs)).inst_operands ==>
     ?m. k < m /\ m < n /\ MEM x (EL m (i::xs)).inst_outputs) /\
  (!x r n w. FLOOKUP copies x = SOME r /\ n < LENGTH (i::xs) /\
     MEM (Var x) (EL n (i::xs)).inst_operands /\
     (!m. m < n ==> ~MEM x (EL m (i::xs)).inst_outputs) /\
     lookup_var x s = SOME w ==> eval_operand r t = SOME w) /\
  (!x r w. FLOOKUP copies x = SOME r /\ MEM x i.inst_outputs /\
     lookup_var x s' = SOME w ==> eval_operand r t' = SOME w) /\
  (!x. ~MEM x i.inst_outputs ==> lookup_var x s' = lookup_var x s) /\
  (!r. (!v. r = Var v ==> ~MEM v i.inst_outputs) ==>
       eval_operand r t' = eval_operand r t) ==>
  !x r n w. FLOOKUP copies x = SOME r /\ n < LENGTH xs /\
     MEM (Var x) (EL n xs).inst_operands /\
     (!m. m < n ==> ~MEM x (EL m xs).inst_outputs) /\
     lookup_var x s' = SOME w ==> eval_operand r t' = SOME w
Proof
  rpt strip_tac >> Cases_on `MEM x i.inst_outputs` >- metis_tac[] >>
  `!v. r = Var v ==> ~MEM v i.inst_outputs` by
    (rpt strip_tac >>
     qpat_x_assum `!x r k n. _`
       (qspecl_then [`x`,`Var v`,`0`,`SUC n`] mp_tac) >>
     simp[] >> strip_tac >>
     Cases_on `m` >> fs[] >> metis_tac[]) >>
  `!m. m < SUC n ==> ~MEM x (EL m (i::xs)).inst_outputs` by
    (Cases >> simp[]) >>
  qpat_x_assum `!x r n w. _`
    (qspecl_then [`x`,`r`,`SUC n`,`w`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem ae_window_kept_step[local]:
  (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
   (i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = [])) /\
  inst_wf i /\ step_inst_base i s = OK u /\
  (!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
     eval_operand (subst_op_map m op) t = SOME w) ==>
  ?v. step_inst_base (subst_operands_map m i) t = OK v /\
    (!x. MEM x i.inst_outputs ==> lookup_var x v = lookup_var x u) /\
    (!x. ~MEM x i.inst_outputs ==>
         lookup_var x v = lookup_var x t /\ lookup_var x u = lookup_var x s) /\
    v.vs_labels = t.vs_labels /\ u.vs_labels = s.vs_labels
Proof
  disch_then (strip_assume_tac o MATCH_MP ae_window_pure_step) >> gvs[] >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Theorem ae_window_stutter:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn ==>
  !xs ys s t.
    (?bb pre post. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
       bb.bb_instructions = pre ++ xs ++ post) /\
    ys = MAP (subst_operands_map (assign_elim_copies fn))
             (FILTER (\i. ~ae_deleted fn i) xs) /\
    (!v. MEM v (fn_ir_vars (assign_elim_function fn)) ==>
         lookup_var v t = lookup_var v s) /\
    (!x r k n. FLOOKUP (assign_elim_copies fn) x = SOME r /\
       k < n /\ n < LENGTH xs /\
       (?v. r = Var v /\ MEM v (EL k xs).inst_outputs) /\
       MEM (Var x) (EL n xs).inst_operands ==>
       ?m. k < m /\ m < n /\ MEM x (EL m xs).inst_outputs) /\
    (!x r n w. FLOOKUP (assign_elim_copies fn) x = SOME r /\ n < LENGTH xs /\
       MEM (Var x) (EL n xs).inst_operands /\
       (!m. m < n ==> ~MEM x (EL m xs).inst_outputs) /\
       lookup_var x s = SOME w ==> eval_operand r t = SOME w) /\
    t.vs_labels = s.vs_labels /\ pure_decode_run xs s ==>
    pure_decode_run ys t
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [
    `R` |-> `\xs ys s t.
      (?bb pre post. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
         bb.bb_instructions = pre ++ xs ++ post) /\
      ys = MAP (subst_operands_map (assign_elim_copies fn))
               (FILTER (\i. ~ae_deleted fn i) xs) /\
      (!v. MEM v (fn_ir_vars (assign_elim_function fn)) ==>
           lookup_var v t = lookup_var v s) /\
      (!x r k n. FLOOKUP (assign_elim_copies fn) x = SOME r /\
         k < n /\ n < LENGTH xs /\
         (?v. r = Var v /\ MEM v (EL k xs).inst_outputs) /\
         MEM (Var x) (EL n xs).inst_operands ==>
         ?m. k < m /\ m < n /\ MEM x (EL m xs).inst_outputs) /\
      (!x r n w. FLOOKUP (assign_elim_copies fn) x = SOME r /\ n < LENGTH xs /\
         MEM (Var x) (EL n xs).inst_operands /\
         (!m. m < n ==> ~MEM x (EL m xs).inst_outputs) /\
         lookup_var x s = SOME w ==> eval_operand r t = SOME w) /\
      t.vs_labels = s.vs_labels`,
    `step_ok` |-> `\i t u.
        (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) /\
        step_inst_base i t = OK u`] decode_window_stutter_transport)) >>
  impl_tac
  >- suspend "arms" >>
  simp[GSYM pure_decode_run_instance, CONJ_ASSOC]
QED

Resume ae_window_stutter[arms]:
  qx_gen_tac `xs` >> namedCases_on `xs` ["", "i rest"]
  >- simp[decode_window_run_def] >>
  map_every qx_gen_tac [`ys`,`s`,`t`] >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `?bb pre post. _` strip_assume_tac >>
  `MEM i bb.bb_instructions` by simp[MEM_APPEND] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `i.inst_opcode <> PHI` by
    (qpat_x_assum `decode_window_run _ _ _` mp_tac >>
     simp[Once decode_window_run_def, decode_fault_at_def,
          decode_window_step_def] >>
     metis_tac[read_window_opcode_facts, MEM]) >>
  `!x r w. FLOOKUP (assign_elim_copies fn) x = SOME r /\
       MEM (Var x) i.inst_operands /\ lookup_var x s = SOME w ==>
       eval_operand r t = SOME w` by
    (rpt strip_tac >>
     qpat_x_assum `!x r n w. _`
        (qspecl_then [`x`,`r`,`0`,`w`] mp_tac) >> simp[]) >>
  `!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
       eval_operand (subst_op_map (assign_elim_copies fn) op) t = SOME w` by
    (rpt strip_tac >> irule ae_window_operand_eval >>
     simp[] >> qexistsl_tac [`bb`,`i`,`s`] >> simp[] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!x r k n. _`
    (fn th => (ASSUME_TAC th >> ASSUME_TAC (MATCH_MP ae_window_order_tail th))) >>
  Cases_on `decode_fault_at i s`
  >- suspend "fault" >>
  suspend "step"
QED

Resume ae_window_stutter[fault]:
  fs[decode_fault_at_def] >>
  `~ae_deleted fn i` by simp[ae_deleted_def, is_forwardable_assign_def] >>
  disj1_tac >> gvs[decode_fault_at_def, subst_operands_map_def] >>
  res_tac >> simp[]
QED

Resume ae_window_stutter[step]:
  qpat_x_assum `decode_window_run _ _ _` mp_tac >>
  simp[Once decode_window_run_def] >> strip_tac >>
  Q.SUBGOAL_THEN
    `(pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       (i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = []))`
    ASSUME_TAC
  >- fs[decode_window_step_def] >>
  `step_inst_base i s = OK u` by fs[decode_window_step_def] >>
  `?b p q. MEM b fn.fn_blocks /\ fn_reachable fn b.bb_label /\
       b.bb_instructions = p ++ rest ++ q` by
    (qexistsl_tac [`bb`, `pre ++ [i]`, `post`] >>
     simp[APPEND_ASSOC]) >>
  Cases_on `ae_deleted fn i`
  >- suspend "deleted" >>
  suspend "kept"
QED

Resume ae_window_stutter[deleted]:
  `is_forwardable_assign (phi_used_vars fn) i` by fs[ae_deleted_def] >>
  drule assign_elim_forwardable_shape >> strip_tac >>
  rename1 `i.inst_outputs = [out]` >>
  rename1 `i.inst_operands = [a]` >>
  `?w. eval_operand a s = SOME w /\ u = update_var out w s` by
    fs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  `~MEM out (fn_ir_vars (assign_elim_function fn))` by
    (irule ae_deleted_var_absent >> simp[] >>
     qexistsl_tac [`bb`,`i`] >> simp[]) >>
  drule_all ae_copy_root >> strip_tac >>
  `eval_operand (subst_op_map (assign_elim_copies fn) a) t = SOME w` by
    metis_tac[MEM] >>
  `!x r n w0. FLOOKUP (assign_elim_copies fn) x = SOME r /\
      n < LENGTH rest /\ MEM (Var x) (EL n rest).inst_operands /\
      (!m. m < n ==> ~MEM x (EL m rest).inst_outputs) /\
      lookup_var x (u with vs_inst_idx := SUC s.vs_inst_idx) = SOME w0 ==>
      eval_operand r t = SOME w0` by
    (mp_tac (Q.INST [
        `copies` |-> `assign_elim_copies fn`, `i` |-> `i`,
        `xs` |-> `rest`, `s` |-> `s`, `t` |-> `t`,
        `s'` |-> `u with vs_inst_idx := SUC s.vs_inst_idx`,
        `t'` |-> `t`] ae_window_copy_tail) >>
     impl_tac
     >- (rpt conj_tac
         >- (simp[] >> first_assum ACCEPT_TAC)
         >- (map_every qx_gen_tac [`x`,`r`,`n`,`value`] >> strip_tac >>
             qpat_x_assum `!x r n w. _`
               (qspecl_then [`x`,`r`,`n`,`value`] mp_tac) >>
             simp[])
         >- (rpt strip_tac >> gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE])
         >- (simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
         simp[]) >>
     simp[]) >>
  disj2_tac >> disj2_tac >>
  simp[] >> disj1_tac >>
  qexists_tac `u` >>
  simp[] >> rpt conj_tac
  >- (qexistsl_tac [`b`,`p`,`q`] >> simp[])
  >- (rpt strip_tac >>
      `v <> out` by metis_tac[] >>
      qpat_x_assum `!v. MEM v (fn_ir_vars _) ==> _`
        (qspec_then `v` mp_tac) >>
      simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  qpat_x_assum `u = update_var out w s` SUBST_ALL_TAC >>
  first_assum ACCEPT_TAC
QED

Resume ae_window_stutter[kept]:
  `?v. step_inst_base (subst_operands_map (assign_elim_copies fn) i) t = OK v /\
    (!x. MEM x i.inst_outputs ==> lookup_var x v = lookup_var x u) /\
    (!x. ~MEM x i.inst_outputs ==>
         lookup_var x v = lookup_var x t /\ lookup_var x u = lookup_var x s) /\
    v.vs_labels = t.vs_labels /\ u.vs_labels = s.vs_labels` by
    (irule ae_window_kept_step >> simp[] >>
     qexists_tac `s` >> simp[] >> first_assum ACCEPT_TAC) >>
  `!x. MEM x i.inst_outputs ==> x NOTIN FDOM (assign_elim_copy fn)` by
    (rpt strip_tac >>
     `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
     `~is_forwardable_assign (phi_used_vars fn) i` by fs[ae_deleted_def] >>
     fs[assign_elim_copy_domain] >>
     metis_tac[allocaRemapSSATheory.ssa_unique_output, MEM]) >>
  `!x r n w0. FLOOKUP (assign_elim_copies fn) x = SOME r /\
      n < LENGTH rest /\ MEM (Var x) (EL n rest).inst_operands /\
      (!m. m < n ==> ~MEM x (EL m rest).inst_outputs) /\
      lookup_var x (u with vs_inst_idx := SUC s.vs_inst_idx) = SOME w0 ==>
      eval_operand r (v with vs_inst_idx := SUC t.vs_inst_idx) = SOME w0` by
    (mp_tac (Q.INST [
        `copies` |-> `assign_elim_copies fn`, `i` |-> `i`,
        `xs` |-> `rest`, `s` |-> `s`, `t` |-> `t`,
        `s'` |-> `u with vs_inst_idx := SUC s.vs_inst_idx`,
        `t'` |-> `v with vs_inst_idx := SUC t.vs_inst_idx`] ae_window_copy_tail) >>
     impl_tac
     >- (rpt conj_tac
         >- (simp[] >> first_assum ACCEPT_TAC)
         >- (map_every qx_gen_tac [`x`,`r`,`n`,`value`] >> strip_tac >>
             qpat_x_assum `!x r n w. _`
               (qspecl_then [`x`,`r`,`n`,`value`] mp_tac) >>
             simp[])
         >- (rpt strip_tac >>
             `x IN FDOM (assign_elim_copy fn)` by fs[FLOOKUP_DEF] >>
             metis_tac[])
         >- (rpt strip_tac >>
             qpat_x_assum `!x. ~MEM x i.inst_outputs ==> _`
               (qspec_then `x` mp_tac) >> simp[lookup_var_def]) >>
         Cases >> simp[eval_operand_def, lookup_var_def] >>
         rpt strip_tac >> rename1 `~MEM name i.inst_outputs` >>
         qpat_x_assum `!x. ~MEM x i.inst_outputs ==> _`
           (qspec_then `name` mp_tac) >> simp[lookup_var_def]) >>
     simp[]) >>
  `decode_window_step (\i t u.
      (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) /\
      step_inst_base i t = OK u)
      (subst_operands_map (assign_elim_copies fn) i) t v` by
    gvs[decode_window_step_def, subst_operands_map_def] >>
  disj2_tac >> disj2_tac >> simp[] >>
  conj_tac >- metis_tac[] >>
  qx_gen_tac `target_post` >> strip_tac >>
  `target_post = v` by gvs[decode_window_step_def] >>
  qexists_tac `u` >> simp[] >> rpt conj_tac
  >- (qexistsl_tac [`b`,`p`,`q`] >> simp[])
  >- (qx_gen_tac `x` >> strip_tac >>
      Cases_on `MEM x i.inst_outputs` >> fs[lookup_var_def] >> metis_tac[]) >>
  first_assum ACCEPT_TAC
QED

Finalise ae_window_stutter


Theorem ae_window_read_stutter:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  (?bb pre post. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
       bb.bb_instructions = pre ++ (i::xs) ++ post) /\
  (!v. MEM v (fn_ir_vars (assign_elim_function fn)) ==>
       lookup_var v t = lookup_var v s) /\
  (!x r k n. FLOOKUP (assign_elim_copies fn) x = SOME r /\
       k < n /\ n < LENGTH (i::xs) /\
       (?v. r = Var v /\ MEM v (EL k (i::xs)).inst_outputs) /\
       MEM (Var x) (EL n (i::xs)).inst_operands ==>
       ?m. k < m /\ m < n /\ MEM x (EL m (i::xs)).inst_outputs) /\
  (!x r n w. FLOOKUP (assign_elim_copies fn) x = SOME r /\ n < LENGTH (i::xs) /\
       MEM (Var x) (EL n (i::xs)).inst_operands /\
       (!m. m < n ==> ~MEM x (EL m (i::xs)).inst_outputs) /\
       lookup_var x s = SOME w ==> eval_operand r t = SOME w) /\
  t.vs_labels = s.vs_labels /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  step_inst_base i s = OK u /\ i.inst_outputs = [out] /\
  (!w. pure_decode_run xs
    (update_var out w u with vs_inst_idx := SUC s.vs_inst_idx)) ==>
  ?v. step_inst_base (subst_operands_map (assign_elim_copies fn) i) t = OK v /\
      !w. pure_decode_run
        (MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) xs))
        (update_var out w v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  `MEM i bb.bb_instructions /\ i.inst_opcode <> PHI` by fs[] >>
  `!x r w. FLOOKUP (assign_elim_copies fn) x = SOME r /\
     MEM (Var x) i.inst_operands /\ lookup_var x s = SOME w ==>
     eval_operand r t = SOME w` by
    (rpt strip_tac >> qpat_assum `!x r n w. _` (qspecl_then [`x`,`r`,`0`,`w`] mp_tac) >> simp[]) >>
  `!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
     eval_operand (subst_op_map (assign_elim_copies fn) op) t = SOME w` by
    (mp_tac (Q.INST [`bb` |-> `bb`, `fn` |-> `fn`, `i` |-> `i`,
       `s` |-> `s`, `t` |-> `t`] ae_window_operand_eval) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`i'` |-> `subst_operands_map (assign_elim_copies fn) i`,
    `u` |-> `s`, `u1` |-> `u`] decode_window_step_operand_values) >>
  impl_tac >-
    (fs[subst_operands_map_def,LIST_REL_EL_EQN,EL_MAP] >> rpt strip_tac >>
     qpat_assum `!op w. _` (qspecl_then [`EL n i.inst_operands`,`x`] mp_tac) >> simp[EL_MEM]) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac
    (qx_choose_then `src_out` (qx_choose_then `dst_out`
      (qx_choose_then `r` (qx_choose_then `r'`
        (map_every ASSUME_TAC o CONJUNCTS))))))
  >- fs[] >>
  `src_out = out /\ dst_out = out` by fs[subst_operands_map_def] >>
  `u = update_var out r s` by metis_tac[] >>
  `step_inst_base (subst_operands_map (assign_elim_copies fn) i) t =
       OK (update_var out r' t)` by metis_tac[] >>
  qexists_tac `update_var out r' t` >> asm_rewrite_tac[] >>
  `out NOTIN FDOM (assign_elim_copy fn)` by
    (`MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
     `~is_forwardable_assign (phi_used_vars fn) i` by
       (strip_tac >> drule assign_elim_forwardable_shape >> fs[]) >>
     strip_tac >>
     qpat_x_assum `out IN FDOM (assign_elim_copy fn)` mp_tac >>
     simp[assign_elim_copy_domain] >>
     metis_tac[allocaRemapSSATheory.ssa_unique_output,MEM]) >>
  gen_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`] ae_window_stutter) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`xs`,
    `MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) xs)`,
    `update_var out w u with vs_inst_idx := SUC s.vs_inst_idx`,
    `update_var out w (update_var out r' t) with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac
      >- (qexistsl_tac [`bb`,`pre ++ [i]`,`post`] >> simp[APPEND_ASSOC])
      >- REFL_TAC
      >- (rpt strip_tac >> simp[lookup_var_def,update_var_def,FLOOKUP_UPDATE] >>
          Cases_on `v = out` >> simp[] >> metis_tac[lookup_var_def])
      >- (mp_tac (Q.INST [`copies` |-> `assign_elim_copies fn`, `i` |-> `i`, `xs` |-> `xs`]
             ae_window_order_tail) >> impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC)
      >- (mp_tac (Q.INST [
             `copies` |-> `assign_elim_copies fn`, `i` |-> `i`, `xs` |-> `xs`,
             `s` |-> `s`, `t` |-> `t`,
             `s'` |-> `update_var out w u with vs_inst_idx := SUC s.vs_inst_idx`,
             `t'` |-> `update_var out w (update_var out r' t) with vs_inst_idx := SUC t.vs_inst_idx`]
             ae_window_copy_tail) >>
          impl_tac >-
            (rpt conj_tac
             >- first_assum ACCEPT_TAC
             >- first_assum ACCEPT_TAC
             >- (rpt strip_tac >>
                 `x = out` by metis_tac[MEM] >> fs[FLOOKUP_DEF])
             >- simp[lookup_var_def,update_var_def,FLOOKUP_UPDATE] >>
             Cases >> simp[eval_operand_def,lookup_var_def,update_var_def,FLOOKUP_UPDATE]) >>
          disch_then ACCEPT_TAC)
      >- simp[update_var_def] >>
      qpat_assum `!w. pure_decode_run xs _` (qspec_then `w` ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED
