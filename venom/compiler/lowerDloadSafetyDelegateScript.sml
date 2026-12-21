Theory lowerDloadSafetyDelegate
Ancestors
  lowerDloadExternalBoundary lowerDloadExternalEffects[qualified,ignore_grammar]
  lowerDloadOracleCallAssembly lowerDloadSafetyKernel contextActiveInstProps
  lowerDloadSafetyValues lowerDloadSafetyUpdates lowerDloadSafetyAssemblyPremises
  lowerDloadSafetyRelation lowerDloadSafetyAmbient lowerDloadSafetyAllocBounds
  ptrDiscipline venomExecSemantics venomCallOracleDefs extCallOracle venomState pointerConfinedDefs
  codegenRel contextCodegenRel memLocDefs venomInst finite_map pred_set list words arithmetic

Theorem ld_delegate_dispatch:
  inst.inst_opcode = DELEGATECALL /\
  step_inst_base inst t = OK ts ==>
  ?g a ao az ro rz gas addr y n q rn.
    inst.inst_operands = [g;a;ao;az;ro;rz] /\
    eval_operand g t = SOME gas /\ eval_operand a t = SOME addr /\
    eval_operand ao t = SOME y /\ eval_operand az t = SOME n /\
    eval_operand ro t = SOME q /\ eval_operand rz t = SOME rn /\
    exec_delegatecall inst t gas addr y n q rn = OK ts
Proof
  strip_tac >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  pure_once_rewrite_tac[step_inst_base_def] >>
  asm_rewrite_tac[opcode_case_def] >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem ld_delegate_operands:
  ld_vars P A f /\ f.lf_src.vs_labels = f.lf_tgt.vs_labels /\
  fn_shape_ok f.lf_fn /\ fn_ptr_ok P f.lf_fn /\
  MEM inst (fn_insts f.lf_fn) /\
  taint_ok f.lf_fn tn inst f.lf_src /\ tn.t_var = f.lf_tv /\
  inst.inst_opcode = DELEGATECALL /\
  step_inst_base inst f.lf_tgt = OK ts ==>
  ?g a ao az ro rz gas addr x y n r q rn.
    inst.inst_operands = [g;a;ao;az;ro;rz] /\
    eval_operand g f.lf_src = SOME gas /\ eval_operand a f.lf_src = SOME addr /\
    eval_operand ao f.lf_src = SOME x /\ eval_operand az f.lf_src = SOME n /\
    eval_operand ro f.lf_src = SOME r /\ eval_operand rz f.lf_src = SOME rn /\
    eval_operand ao f.lf_tgt = SOME y /\ eval_operand ro f.lf_tgt = SOME q /\
    (op_prov f.lf_H ao = NONE ==> x = y) /\
    (!k. op_prov f.lf_H ao = SOME k ==> ld_wordrel A (SOME k) x y) /\
    (op_prov f.lf_H ro = NONE ==> r = q) /\
    (!k. op_prov f.lf_H ro = SOME k ==> ld_wordrel A (SOME k) r q) /\
    exec_delegatecall inst f.lf_tgt gas addr y n q rn = OK ts
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all ld_delegate_dispatch >> strip_tac >>
  `!i. MEM i [0;1;3;5] ==>
    eval_operand (EL i inst.inst_operands) f.lf_src =
    eval_operand (EL i inst.inst_operands) f.lf_tgt` by
    (rpt strip_tac >> irule ld_oracle_call_scalar_equal >> simp[] >>
     (conj_tac >- metis_tac[]) >> qexists `tn` >> simp[]) >>
  `!op z. MEM op inst.inst_operands /\ eval_operand op f.lf_tgt = SOME z ==>
    ?w. eval_operand op f.lf_src = SOME w /\
      (op_prov f.lf_H op = NONE ==> w = z) /\
      (!k. op_prov f.lf_H op = SOME k ==> ld_wordrel A (SOME k) w z)` by
    (rpt strip_tac >>
     `op_taint tn op = {}` by
       (`~MEM inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by simp[] >>
        drule_all ld_numeric_operand_untainted >> simp[]) >>
     irule ld_numeric_operand_observation >> simp[] >>
     (conj_tac >- (qexists `tn` >> simp[])) >>
     (conj_tac >- (qexists `inst` >> simp[])) >>
     qexists `P` >> simp[]) >>
  `?x. eval_operand ao f.lf_src = SOME x /\
      (op_prov f.lf_H ao = NONE ==> x = y) /\
      (!k. op_prov f.lf_H ao = SOME k ==> ld_wordrel A (SOME k) x y)` by
    (first_x_assum irule >> simp[]) >>
  `?r. eval_operand ro f.lf_src = SOME r /\
      (op_prov f.lf_H ro = NONE ==> r = q) /\
      (!k. op_prov f.lf_H ro = SOME k ==> ld_wordrel A (SOME k) r q)` by
    (first_x_assum irule >> simp[]) >>
  qexistsl [`g`,`a`,`ao`,`az`,`ro`,`rz`,`gas`,`addr`,`x`,`y`,`n`,`r`,`q`,`rn`] >>
  simp[] >>
  qpat_x_assum `!i. MEM i _ ==> _` mp_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM, EL]
QED

Theorem ld_consume_delegate_nonghost[local]:
  ld_nonghost tn s t /\
  rq.cr_kind = DelegateMessageCall /\ rq'.cr_kind = DelegateMessageCall /\
  rq.cr_static = rq'.cr_static /\
  consume_call_outcome rq ro n s = (w,ss) /\
  consume_call_outcome rq' rt n t = (w',ts) /\
  tn'.t_imm = tn.t_imm /\ tn'.t_stor = tn.t_stor /\
  tn'.t_trans = tn.t_trans ==>
  ld_nonghost tn' ss ts
Proof
  strip_tac >>
  `s.vs_outcomes = t.vs_outcomes` by fs[ld_nonghost_def] >>
  namedCases_on `t.vs_outcomes` ["", "outcome rest"] >>
  Cases_on `rq'.cr_static` >> Cases_on `outcome.co_success` >>
  gvs[consume_call_outcome_eq, take_outcome_def, adopt_outcome_def,
      computed_precompile_def, failed_outcome_def] >>
  gvs[ld_nonghost_def, storage_agree_except_def, word_agree_except_def] >>
  metis_tac[]
QED

(* Each run's request carries its own accounts; both take the same outcome
   and adopt it alike, so storage still agrees outside the taint. *)
Theorem ld_consume_delegate_effect[local]:
  ld_memory lo A tn s t /\ ld_nonghost tn s t /\
  (!a u v z. FLOOKUP A a = SOME (u,v,z) ==> lo <= u /\ lo <= v) /\
  (!a k u v z b c sz.
    FLOOKUP A a = SOME (u,v,z) /\ FLOOKUP A k = SOME (b,c,sz) /\
    a <> k /\ 0 < z /\ 0 < sz ==>
    (u+z <= b \/ b+sz <= u) /\ (v+z <= c \/ c+sz <= v)) /\
  rq.cr_accounts = s.vs_accounts /\ rq'.cr_accounts = t.vs_accounts /\
  rq.cr_tStorage = s.vs_transient /\ rq'.cr_tStorage = t.vs_transient /\
  rq.cr_target = rq'.cr_target /\ rq.cr_value = rq'.cr_value /\
  rq.cr_data = rq'.cr_data /\ rq.cr_static = rq'.cr_static /\
  rq.cr_kind = rq'.cr_kind /\ rq.cr_kind = DelegateMessageCall /\
  consume_call_outcome rq' rt n t = (w,ts) /\
  xs = TAKE n ts.vs_returndata /\
  tn'.t_mem = tn.t_mem DIFF {ro+j | j < LENGTH xs} /\
  tn'.t_imm = tn.t_imm /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
  (xs = [] \/ (ro = rt /\ ro + LENGTH xs <= lo) \/
   (?k b c sz delta. FLOOKUP A k = SOME (b,c,sz) /\
     ro = b+delta /\ rt = c+delta /\ delta + LENGTH xs <= sz) \/
   (ro = rt /\ fl <= ro)) /\
  lo <= fl /\
  (!a u v z. FLOOKUP A a = SOME (u,v,z) ==> u+z <= fl /\ v+z <= fl) /\
  ld_dyn_agree fl tn.t_mem s.vs_memory t.vs_memory ==>
  ?ss. consume_call_outcome rq ro n s = (w,ss) /\
    ld_memory lo A tn' ss ts /\ ld_nonghost tn' ss ts /\
    ld_dyn_agree fl tn'.t_mem ss.vs_memory ts.vs_memory /\
    ss.vs_returndata = ts.vs_returndata /\
    ss.vs_params = s.vs_params /\ ts.vs_params = t.vs_params /\
    ss.vs_fmp = s.vs_fmp /\ ts.vs_fmp = t.vs_fmp /\
    ss.vs_vars = s.vs_vars /\ ts.vs_vars = t.vs_vars /\
    ss.vs_allocas = s.vs_allocas /\ ts.vs_allocas = t.vs_allocas /\
    ss.vs_alloca_next = s.vs_alloca_next /\ ts.vs_alloca_next = t.vs_alloca_next /\
    ss.vs_current_bb = s.vs_current_bb /\ ts.vs_current_bb = t.vs_current_bb /\
    ss.vs_prev_bb = s.vs_prev_bb /\ ts.vs_prev_bb = t.vs_prev_bb /\
    ss.vs_inst_idx = s.vs_inst_idx /\ ts.vs_inst_idx = t.vs_inst_idx
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `s.vs_outcomes = t.vs_outcomes` by fs[ld_nonghost_def] >>
  `(FST (take_outcome rq s.vs_outcomes)).co_success =
   (FST (take_outcome rq' t.vs_outcomes)).co_success` by
    (asm_rewrite_tac[] >> irule ld_take_outcome_success >> metis_tac[]) >>
  `(FST (take_outcome rq s.vs_outcomes)).co_returnData =
   (FST (take_outcome rq' t.vs_outcomes)).co_returnData` by
    (asm_rewrite_tac[] >> irule ld_take_outcome_returndata >> metis_tac[]) >>
  `ld_memory lo A tn'
     (write_memory_with_expansion ro xs s)
     (write_memory_with_expansion rt xs t)` by
    (irule ld_memory_write_classified >> metis_tac[]) >>
  `ld_dyn_agree fl tn'.t_mem
     (write_memory_with_expansion ro xs s).vs_memory
     (write_memory_with_expansion rt xs t).vs_memory` by
    (qpat_assum `tn'.t_mem = _` (fn th => rewrite_tac[th]) >>
     irule ld_dyn_agree_write_classified >> metis_tac[]) >>
  Cases_on `consume_call_outcome rq ro n s` >>
  rename1 `consume_call_outcome rq ro n s = (ws,ss)` >>
  `ws = w /\ ss.vs_returndata = ts.vs_returndata` by
    gvs[consume_call_outcome_eq] >>
  `ld_memory lo A tn' ss ts` by
    (qpat_x_assum `ld_memory lo A tn' _ _` mp_tac >>
     qpat_x_assum `consume_call_outcome rq ro n s = _` mp_tac >>
     qpat_x_assum `consume_call_outcome rq' rt n t = _` mp_tac >>
     qpat_x_assum `xs = _` mp_tac >>
     qpat_x_assum `_.co_returnData = _.co_returnData` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[consume_call_outcome_eq] >> rpt strip_tac >>
     gvs[ld_memory_def] >> metis_tac[]) >>
  `ld_nonghost tn' ss ts` by
    (irule ld_consume_delegate_nonghost >> metis_tac[]) >>
  qexists_tac `ss` >> simp[] >> gvs[consume_call_outcome_eq] >>
  qpat_x_assum `_ = ts` (SUBST1_TAC o SYM) >> simp[]
QED

(* The target run consumes the shared oracle with its own delegate request. *)
Theorem ld_delegate_execution:
  ld_nonghost tn s t /\
  read_memory (w2n (ao:bytes32)) (w2n (az:bytes32)) s =
    read_memory (w2n (at:bytes32)) (w2n az) t /\
  exec_delegatecall inst t (gas:bytes32) (addr:bytes32) at az (rt:bytes32) (rz:bytes32) = OK ts ==>
  ?rq out w u.
    rq = venom_call_request t addr 0w at az F with <|cr_kind := DelegateMessageCall; cr_gas := SOME (w2n gas)|> /\
    consume_call_outcome rq (w2n rt) (w2n rz) t = (w,u) /\
    inst.inst_outputs = [out] /\ ts = update_var out w u
Proof
  strip_tac >>
  qpat_x_assum `exec_delegatecall _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[exec_delegatecall_def, Excl "consume_call_outcome_eq"] >>
  qmatch_goalsub_abbrev_tac `consume_call_outcome rq _ _ t` >>
  Cases_on `consume_call_outcome rq (w2n rt) (w2n rz) t` >>
  simp[AllCaseEqs(), Excl "consume_call_outcome_eq"] >> strip_tac >>
  gvs[Abbr `rq`, Excl "consume_call_outcome_eq"]
QED

Theorem ld_delegate_observed_effect:
  ld_vars P A f /\ tn.t_var = f.lf_tv /\ MEM inst (fn_insts f.lf_fn) /\
  ld_memory lo A tn f.lf_src f.lf_tgt /\ ld_nonghost tn f.lf_src f.lf_tgt /\
  inst.inst_opcode = DELEGATECALL /\
  3 < LENGTH inst.inst_operands /\
  source_memory_write_ranges inst f.lf_src = [(w2n (ro:bytes32),w2n (rz:bytes32))] /\
  (!a u v z. FLOOKUP A a = SOME (u,v,z) ==> lo <= u /\ lo <= v) /\
  (!a k u v z b c sz.
    FLOOKUP A a = SOME (u,v,z) /\ FLOOKUP A k = SOME (b,c,sz) /\
    a <> k /\ 0 < z /\ 0 < sz ==>
    (u+z <= b \/ b+sz <= u) /\ (v+z <= c \/ c+sz <= v)) /\
  lo <= fl /\
  (!a u v z. FLOOKUP A a = SOME (u,v,z) ==> u+z <= fl /\ v+z <= fl) /\
  ld_dyn_agree fl tn.t_mem f.lf_src.vs_memory f.lf_tgt.vs_memory /\
  read_memory (w2n (ao:bytes32)) (w2n (az:bytes32)) f.lf_src =
    read_memory (w2n (at:bytes32)) (w2n az) f.lf_tgt /\
  exec_delegatecall inst f.lf_tgt (gas:bytes32) (addr:bytes32) at az (rt:bytes32) rz = OK ts /\
  (w2n rz = 0 \/ (w2n ro = w2n rt /\ w2n ro + w2n rz <= lo) \/
   (?k b c sz delta. FLOOKUP A k = SOME (b,c,sz) /\
     w2n ro = b+delta /\ w2n rt = c+delta /\ delta + w2n rz <= sz) \/
   (w2n ro = w2n rt /\ fl <= w2n ro)) ==>
  ?ss. exec_delegatecall inst f.lf_src gas addr ao az ro rz = OK ss /\
    ld_vars P A (f with <|lf_src := ss; lf_tgt := ts;
      lf_H := set_prov f.lf_H inst.inst_outputs NONE;
      lf_tv := (step_taint inst f.lf_src ss tn).t_var|>) /\
    ld_memory lo A (step_taint inst f.lf_src ss tn) ss ts /\
    ld_nonghost (step_taint inst f.lf_src ss tn) ss ts /\
    ld_dyn_agree fl (step_taint inst f.lf_src ss tn).t_mem ss.vs_memory ts.vs_memory /\
    ss.vs_allocas = f.lf_src.vs_allocas /\ ts.vs_allocas = f.lf_tgt.vs_allocas /\
    ss.vs_alloca_next = f.lf_src.vs_alloca_next /\ ts.vs_alloca_next = f.lf_tgt.vs_alloca_next /\
    ss.vs_current_bb = f.lf_src.vs_current_bb /\ ts.vs_current_bb = f.lf_tgt.vs_current_bb /\
    ss.vs_prev_bb = f.lf_src.vs_prev_bb /\ ts.vs_prev_bb = f.lf_tgt.vs_prev_bb /\
    ss.vs_inst_idx = f.lf_src.vs_inst_idx /\ ts.vs_inst_idx = f.lf_tgt.vs_inst_idx
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `f.lf_tgt.vs_outcomes <> []` by
    (CCONTR_TAC >> gvs[exec_delegatecall_def, AllCaseEqs()]) >>
  `f.lf_src.vs_outcomes <> []` by fs[ld_nonghost_def] >>
  drule_at Any ld_delegate_execution >>
  disch_then (qspecl_then [`tn`,`f.lf_src`,`ao`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  qabbrev_tac `rqs = venom_call_request f.lf_src addr 0w ao az F with
    <|cr_kind := DelegateMessageCall; cr_gas := SOME (w2n gas)|>` >>
  qabbrev_tac `xs = TAKE (w2n rz) u.vs_returndata` >>
  qabbrev_tac `tn' = tn with t_mem := tn.t_mem DIFF {w2n ro+j | j < LENGTH xs}` >>
  `LENGTH xs <= w2n rz` by simp[Abbr `xs`, LENGTH_TAKE_EQ, MIN_DEF] >>
  `xs = [] \/ (w2n ro = w2n rt /\ w2n ro + LENGTH xs <= lo) \/
   (?k b c sz delta. FLOOKUP A k = SOME (b,c,sz) /\
     w2n ro = b+delta /\ w2n rt = c+delta /\ delta + LENGTH xs <= sz) \/
   (w2n ro = w2n rt /\ fl <= w2n ro)` by
    (qpat_x_assum `exec_delegatecall _ _ _ _ _ _ _ _ = _` kall_tac >>
     qpat_x_assum `w2n rz = 0 \/ _` strip_assume_tac
     >- (disj1_tac >> fs[Abbr `xs`])
     >- (disj2_tac >> disj1_tac >> (conj_tac >- asm_rewrite_tac[]) >> decide_tac)
     >- (disj2_tac >> disj2_tac >> disj1_tac >>
         qexistsl [`k`,`b`,`c`,`sz`,`delta`] >> simp[] >> decide_tac) >>
     disj2_tac >> disj2_tac >> disj2_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `?rs. consume_call_outcome rqs (w2n ro) (w2n rz) f.lf_src = (w,rs) /\
    ld_memory lo A tn' rs u /\ ld_nonghost tn' rs u /\
    ld_dyn_agree fl tn'.t_mem rs.vs_memory u.vs_memory /\
    rs.vs_returndata = u.vs_returndata /\
    rs.vs_params = f.lf_src.vs_params /\ u.vs_params = f.lf_tgt.vs_params /\
    rs.vs_fmp = f.lf_src.vs_fmp /\ u.vs_fmp = f.lf_tgt.vs_fmp /\
    rs.vs_vars = f.lf_src.vs_vars /\ u.vs_vars = f.lf_tgt.vs_vars /\
    rs.vs_allocas = f.lf_src.vs_allocas /\ u.vs_allocas = f.lf_tgt.vs_allocas /\
    rs.vs_alloca_next = f.lf_src.vs_alloca_next /\ u.vs_alloca_next = f.lf_tgt.vs_alloca_next /\
    rs.vs_current_bb = f.lf_src.vs_current_bb /\ u.vs_current_bb = f.lf_tgt.vs_current_bb /\
    rs.vs_prev_bb = f.lf_src.vs_prev_bb /\ u.vs_prev_bb = f.lf_tgt.vs_prev_bb /\
    rs.vs_inst_idx = f.lf_src.vs_inst_idx /\ u.vs_inst_idx = f.lf_tgt.vs_inst_idx` by
    (irule ld_consume_delegate_effect >>
     qpat_x_assum `exec_delegatecall _ _ _ _ _ _ _ _ = _` kall_tac >>
     qpat_assum `consume_call_outcome rq _ _ _ = _` (irule_at Any) >>
     qexistsl [`xs`,`tn`] >>
     simp[Abbr `tn'`, Abbr `rqs`, venom_call_request_def] >>
     `f.lf_src.vs_call_ctx = f.lf_tgt.vs_call_ctx` by fs[ld_nonghost_def] >>
     fs[venom_call_request_def] >>
     asm_rewrite_tac[] >> fs[Abbr `xs`, w2n_11] >> metis_tac[]) >>
  qabbrev_tac `adopts =
    (~f.lf_src.vs_call_ctx.cc_static /\ (HD f.lf_src.vs_outcomes).co_success)` >>
  `rs.vs_requests <> f.lf_src.vs_requests /\
   ~computed_precompile (LAST rs.vs_requests) /\
   rs.vs_outcomes <> f.lf_src.vs_outcomes` by
    (Cases_on `f.lf_src.vs_outcomes` >- fs[] >>
     qpat_x_assum `consume_call_outcome rqs _ _ _ = _` mp_tac >>
     simp[Abbr `rqs`, consume_call_outcome_eq, take_outcome_def,
          computed_precompile_def] >>
     strip_tac >> qpat_x_assum `_ = rs` (fn th => REWRITE_TAC[GSYM th]) >>
     simp[record_request_changed, record_request_def, computed_precompile_def]) >>
  `adopts ==> rs.vs_accounts = u.vs_accounts /\
    rs.vs_transient = u.vs_transient` by
    (`f.lf_src.vs_call_ctx = f.lf_tgt.vs_call_ctx /\
      f.lf_src.vs_outcomes = f.lf_tgt.vs_outcomes` by fs[ld_nonghost_def] >>
     `rqs.cr_kind = rq.cr_kind /\ rqs.cr_value = rq.cr_value /\
      rqs.cr_target = rq.cr_target /\ rqs.cr_data = rq.cr_data` by
       simp[Abbr `rqs`, venom_call_request_def] >>
     strip_tac >>
     `~rqs.cr_static /\ ~rq.cr_static /\ (HD f.lf_src.vs_outcomes).co_success` by
       (qpat_assum `rq = _` (fn th => once_rewrite_tac[th]) >>
        simp[Abbr `rqs`, venom_call_request_def] >>
        fs[Abbr `adopts`, Excl "consume_call_outcome_eq"] >>
        metis_tac[]) >>
     drule_all lowerDloadExternalEffectsTheory.ld_call_consume_reset_maps >>
     simp[Excl "consume_call_outcome_eq"]) >>
  qabbrev_tac `tn'' = tn' with
    <|t_stor := if adopts then {} else tn'.t_stor;
      t_trans := if adopts then {} else tn'.t_trans|>` >>
  `ld_nonghost tn'' rs u` by
    (Cases_on `adopts`
     >- (`rs.vs_accounts = u.vs_accounts /\ rs.vs_transient = u.vs_transient` by
           (qpat_assum `T ==> _` mp_tac >> simp[NoAsms]) >>
         qpat_assum `ld_nonghost tn' rs u`
           (strip_assume_tac o SRULE [ld_nonghost_def]) >>
         simp[Abbr `tn''`, ld_nonghost_def,
              storage_agree_except_def, word_agree_except_def,
              Excl "consume_call_outcome_eq"] >>
         qpat_x_assum `!k x y. _ ==> word_agree_except _ x y` mp_tac >>
         rpt (pop_assum kall_tac) >> simp[word_agree_except_def]) >>
     simp[Abbr `tn''`, Excl "consume_call_outcome_eq"]) >>
  `step_taint inst f.lf_src (update_var out w rs) tn =
    tn'' with t_var := set_var_taint f.lf_tv inst.inst_outputs {}` by
    (drule_at (Pat `source_memory_write_ranges _ _ = _`) ld_oracle_call_taint >>
     disch_then (qspecl_then [`tn`,`update_var out w rs`] mp_tac) >>
     simp[update_var_def] >>
     disch_then SUBST1_TAC >>
     simp[Abbr `tn''`, Abbr `tn'`, Abbr `xs`, Abbr `adopts`,
          adopt_reset_def, ADD_COMM, taint_component_equality]) >>
  qexists `update_var out w rs` >>
  (conj_tac >-
    (simp[NoAsms, exec_delegatecall_def, Excl "consume_call_outcome_eq"] >>
     fs[Abbr `rqs`, Excl "consume_call_outcome_eq"])) >>
  (conj_tac >- (simp[update_var_def] >> irule ld_oracle_call_vars >> simp[] >>
     (conj_tac >- (qexists `w` >> simp[])) >>
     irule ld_inst_output_ir >> qexists `inst` >> simp[])) >>
  qpat_assum `step_taint inst f.lf_src (update_var out w rs) tn = _`
    (fn th => once_rewrite_tac[th]) >>
  qpat_assum `ts = update_var out w u` (fn th => once_rewrite_tac[th]) >>
  (conj_tac >-
    (irule ld_memory_update_var >>
     qpat_assum `ld_memory lo A tn' rs u` mp_tac >>
     simp[NoAsms, Abbr `tn''`, ld_memory_def] >>
     disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
     rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  (conj_tac >- (irule ld_nonghost_update_var >> first_assum ACCEPT_TAC)) >>
  simp[update_var_def, Abbr `tn''`, Excl "consume_call_outcome_eq"]
QED

Theorem ld_delegate_step:
  ld_vars P A f /\ f.lf_src.vs_labels = f.lf_tgt.vs_labels /\
  fn_shape_ok f.lf_fn /\ fn_ptr_ok P f.lf_fn /\ MEM inst (fn_insts f.lf_fn) /\
  taint_ok f.lf_fn tn inst f.lf_src /\ tn.t_var = f.lf_tv /\
  access_ok lo G f.lf_fn inst f.lf_src /\ ld_ghost_ok fl A f.lf_H G /\
  ld_dyn_agree fl tn.t_mem f.lf_src.vs_memory f.lf_tgt.vs_memory /\
  ~in_revert_forward f.lf_fn f.lf_src /\
  ld_memory lo A tn f.lf_src f.lf_tgt /\ ld_nonghost tn f.lf_src f.lf_tgt /\
  (!a u v z. FLOOKUP A a = SOME (u,v,z) ==> lo <= u /\ lo <= v) /\
  lo <= fl /\
  (!a u v z. FLOOKUP A a = SOME (u,v,z) ==> u+z <= fl /\ v+z <= fl) /\
  (!a k u v z b c sz.
    FLOOKUP A a = SOME (u,v,z) /\ FLOOKUP A k = SOME (b,c,sz) /\
    a <> k /\ 0 < z /\ 0 < sz ==>
    (u+z <= b \/ b+sz <= u) /\ (v+z <= c \/ c+sz <= v)) /\
  (!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz < dimword(:256)) /\
  inst.inst_opcode = DELEGATECALL /\ step_inst_base inst f.lf_tgt = OK ts ==>
  ?ss. step_inst_base inst f.lf_src = OK ss /\
    ld_vars P A (f with <|lf_src := ss; lf_tgt := ts;
      lf_H := set_prov f.lf_H inst.inst_outputs NONE;
      lf_tv := (step_taint inst f.lf_src ss tn).t_var|>) /\
    ld_memory lo A (step_taint inst f.lf_src ss tn) ss ts /\
    ld_nonghost (step_taint inst f.lf_src ss tn) ss ts /\
    ld_dyn_agree fl (step_taint inst f.lf_src ss tn).t_mem ss.vs_memory ts.vs_memory /\
    ss.vs_allocas = f.lf_src.vs_allocas /\ ts.vs_allocas = f.lf_tgt.vs_allocas /\
    ss.vs_alloca_next = f.lf_src.vs_alloca_next /\ ts.vs_alloca_next = f.lf_tgt.vs_alloca_next /\
    ss.vs_current_bb = f.lf_src.vs_current_bb /\ ts.vs_current_bb = f.lf_tgt.vs_current_bb /\
    ss.vs_prev_bb = f.lf_src.vs_prev_bb /\ ts.vs_prev_bb = f.lf_tgt.vs_prev_bb /\
    ss.vs_inst_idx = f.lf_src.vs_inst_idx /\ ts.vs_inst_idx = f.lf_tgt.vs_inst_idx
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all ld_delegate_operands >> strip_tac >>
  `read_memory (w2n x) (w2n n) f.lf_src = read_memory (w2n y) (w2n n) f.lf_tgt /\
   (w2n rn = 0 \/ (w2n r = w2n q /\ w2n r + w2n rn <= lo) \/
    (?k b c sz delta. FLOOKUP A k = SOME (b,c,sz) /\
     w2n r = b+delta /\ w2n q = c+delta /\ delta + w2n rn <= sz) \/
    (w2n r = w2n q /\ fl <= w2n r))` by
    (irule ld_oracle_call_ranges >>
     qpat_assum `access_ok _ _ _ _ _` (irule_at Any) >>
     qpat_assum `taint_ok _ _ _ _` (irule_at Any) >>
     simp[] >> metis_tac[]) >>
  `3 < LENGTH inst.inst_operands /\
   source_memory_write_ranges inst f.lf_src = [(w2n r,w2n rn)]` by
    simp[source_memory_write_ranges_def, fixed_source_write_range_def,
         memory_range_of_operands_def] >>
  (Q.SUBGOAL_THEN
    `w2n rn = 0 \/ (w2n r = w2n q /\ w2n r + w2n rn <= lo) \/
     (?k b c sz delta. FLOOKUP A k = SOME (b,c,sz) /\
      w2n r = b+delta /\ w2n q = c+delta /\ delta + w2n rn <= sz) \/
     (w2n r = w2n q /\ fl <= w2n r)`
    assume_tac >- metis_tac[]) >>
  drule_all ld_delegate_observed_effect >> strip_tac >>
  qexists `ss` >> simp[] >>
  pure_once_rewrite_tac[step_inst_base_def] >>
  asm_rewrite_tac[opcode_case_def] >> simp[eval_operands_def]
QED

Theorem ld_sync_delegate_effect:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\
  ptr_discipline F lo C vs0 /\ mem_inv dload_headroom_ok C vs0 /\
  ~in_revert_forward fn s /\ inst.inst_opcode = DELEGATECALL /\
  step_inst fuel C' inst t = OK ts ==>
  ?ss H'. step_inst fuel C inst s = OK ss /\
    ld_vars P A (f with <|lf_src := ss; lf_tgt := ts; lf_H := H';
      lf_tv := (step_taint inst s ss tn).t_var|>) /\
    ld_memory lo A (step_taint inst s ss tn) ss ts /\
    ld_nonghost (step_taint inst s ss tn) ss ts /\
    step_prov (MAP (OPTION_MAP (ld_erase A)) f.lf_Q) (ld_erase A o_f f.lf_H)
      inst ss = ld_erase A o_f H' /\
    ld_dyn_agree (dyn_floor C vs0) (step_taint inst s ss tn).t_mem
      ss.vs_memory ts.vs_memory /\
    (!a. a IN FRANGE H' ==> a IN FDOM A) /\
    ss.vs_allocas = s.vs_allocas /\ ts.vs_allocas = t.vs_allocas /\
    ss.vs_alloca_next = s.vs_alloca_next /\ ts.vs_alloca_next = t.vs_alloca_next /\
    ss.vs_current_bb = s.vs_current_bb /\ ts.vs_current_bb = t.vs_current_bb /\
    ss.vs_prev_bb = s.vs_prev_bb /\ ts.vs_prev_bb = t.vs_prev_bb /\
    ss.vs_inst_idx = s.vs_inst_idx /\ ts.vs_inst_idx = t.vs_inst_idx
Proof
  strip_tac >>
  `fn_shape_ok fn` by
    (drule_all ld_sync_fn_shape >> metis_tac[o1_fn_shape_components]) >>
  `MEM inst (fn_insts fn)` by
    (drule ld_sync_source >> metis_tac[active_inst_mem_fn_insts]) >>
  `fn_ptr_ok P fn` by metis_tac[ld_sync_ptr_ok] >>
  `s.vs_labels = t.vs_labels` by metis_tac[ld_sync_labels] >>
  `~(pure_decode_opcode inst.inst_opcode \/
    MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
  `access_ok lo G fn inst s /\ taint_ok fn tn inst s` by
    metis_tac[ld_sync_access_ok_nonwindow, ld_sync_taint_ok_nonwindow] >>
  `t.vs_alloca_next < dimword(:256)` by metis_tac[ld_sync_ambient_headroom] >>
  `FDOM A = ld_slots A (f::fs) /\ EVERY (ld_maps A) (f::fs)` by
    metis_tac[ld_sync_slots, ld_sync_maps] >>
  `!a u v z. FLOOKUP A a = SOME (u,v,z) ==> lo <= u /\ lo <= v` by
    metis_tac[ld_alloc_bounds] >>
  `!a k u v z b c sz. FLOOKUP A a = SOME (u,v,z) /\
    FLOOKUP A k = SOME (b,c,sz) /\ a <> k /\ 0 < z /\ 0 < sz ==>
    (u+z <= b \/ b+sz <= u) /\ (v+z <= c \/ c+sz <= v)` by
    metis_tac[ld_alloc_separate] >>
  `!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz < dimword(:256)` by
    (drule ld_sync_active >> simp[] >> strip_tac >>
     metis_tac[ld_alloc_target_no_wrap, HD]) >>
  `!a. a IN FRANGE f.lf_H ==> a IN FDOM A` by
    metis_tac[ld_global_selected, MEM] >>
  `lo <= dyn_floor C vs0 /\
   !a u v z. FLOOKUP A a = SOME (u,v,z) ==>
     u+z <= dyn_floor C vs0 /\ v+z <= dyn_floor C vs0` by
    (`EVERY (ld_maps A) (f::fs)` by
       FIRST [first_assum ACCEPT_TAC, rewrite_tac[listTheory.EVERY_DEF] >>
              conj_tac >> first_assum ACCEPT_TAC] >>
     drule_all ld_sync_dyn_floor >> metis_tac[]) >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  drule ld_sync_ghosts >> simp[] >> strip_tac >>
  drule ld_sync_memory >> strip_tac >>
  drule ld_sync_dyn_agree >> strip_tac >>
  `inst.inst_opcode <> INVOKE` by simp[] >>
  gvs[step_inst_non_invoke] >>
  `tn.t_var = f.lf_tv` by simp[] >>
  drule_all ld_delegate_step >> strip_tac >>
  qexistsl [`ss`,`set_prov f.lf_H inst.inst_outputs NONE`] >>
  simp[] >>
  (conj_tac >- simp[step_prov_def, out_prov_def, ld_erase_set_prov]) >>
  qpat_assum `FDOM A = _` (fn th => rewrite_tac[GSYM th]) >>
  gen_tac >> strip_tac >> irule ld_set_prov_selected >>
  qexistsl [`f.lf_H`,`inst.inst_outputs`,`NONE`] >> simp[]
QED
