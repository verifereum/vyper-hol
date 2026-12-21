Theory lowerDloadSafetyCreate
Ancestors
  lowerDloadExternalBoundary lowerDloadSafetyHashLog contextActiveInstProps
  lowerDloadOracleCallAssembly lowerDloadSafetyUpdates lowerDloadSafetyKernel
  lowerDloadSafetyValues lowerDloadSafetyAssemblyPremises
  lowerDloadSafetyRelation lowerDloadSafetyAmbient lowerDloadSafetyAllocBounds
  lowerDloadExternalBackward lowerDloadPtrCreateInterfaces
  ptrDiscipline venomExecSemantics venomCallOracleDefs venomState
  pointerConfinedDefs codegenRel contextCodegenRel memLocDefs finite_map pred_set list words

(* Separate request observation from the finite CREATE outcome consumption. *)
Theorem ld_create_exec_steps:
  venom_create_request s value off sz salt =
    venom_create_request t value off' sz salt /\
  s.vs_outcomes = t.vs_outcomes /\
  exec_create inst t value off' sz salt = OK ts ==>
  ?out w ss rs rt. inst.inst_outputs = [out] /\
    consume_create_outcome (venom_create_request t value off' sz salt) s = (w,rs) /\
    consume_create_outcome (venom_create_request t value off' sz salt) t = (w,rt) /\
    ss = update_var out w rs /\ ts = update_var out w rt /\
    exec_create inst s value off sz salt = OK ss
Proof
  strip_tac >>
  qpat_x_assum `exec_create _ t _ _ _ _ = _` mp_tac >>
  simp[exec_create_def, Excl "consume_create_outcome_eq", AllCaseEqs()] >>
  rpt strip_tac >>
  Cases_on `consume_create_outcome (venom_create_request t value off' sz salt) s` >>
  Cases_on `consume_create_outcome (venom_create_request t value off' sz salt) t` >>
  gvs[Excl "consume_create_outcome_eq"] >>
  `q = q'` by gvs[consume_create_outcome_eq] >>
  simp[]
QED

Theorem ld_create_effect:
  ld_vars P A f /\ tn.t_var = f.lf_tv /\
  MEM inst (fn_insts f.lf_fn) /\
  ld_memory lo A tn f.lf_src f.lf_tgt /\
  ld_nonghost tn f.lf_src f.lf_tgt /\ ~f.lf_src.vs_call_ctx.cc_static /\
  MEM inst.inst_opcode [CREATE;CREATE2] /\
  read_memory (w2n off) (w2n sz) f.lf_src =
    read_memory (w2n off') (w2n sz) f.lf_tgt /\
  exec_create inst f.lf_tgt value off' sz salt = OK ts ==>
  ?ss. exec_create inst f.lf_src value off sz salt = OK ss /\
    ld_vars P A (f with <|lf_src := ss; lf_tgt := ts;
      lf_H := set_prov f.lf_H inst.inst_outputs NONE;
      lf_tv := (step_taint inst f.lf_src ss tn).t_var|>) /\
    ld_memory lo A (step_taint inst f.lf_src ss tn) ss ts /\
    ld_nonghost (step_taint inst f.lf_src ss tn) ss ts /\
    step_prov PG (ld_erase A o_f f.lf_H) inst ss =
      ld_erase A o_f set_prov f.lf_H inst.inst_outputs NONE /\
    ss.vs_memory = f.lf_src.vs_memory /\ ts.vs_memory = f.lf_tgt.vs_memory /\
    (step_taint inst f.lf_src ss tn).t_mem = tn.t_mem /\
    ss.vs_allocas = f.lf_src.vs_allocas /\ ts.vs_allocas = f.lf_tgt.vs_allocas /\
    ss.vs_alloca_next = f.lf_src.vs_alloca_next /\ ts.vs_alloca_next = f.lf_tgt.vs_alloca_next /\
    ss.vs_current_bb = f.lf_src.vs_current_bb /\ ts.vs_current_bb = f.lf_tgt.vs_current_bb /\
    ss.vs_prev_bb = f.lf_src.vs_prev_bb /\ ts.vs_prev_bb = f.lf_tgt.vs_prev_bb /\
    ss.vs_inst_idx = f.lf_src.vs_inst_idx /\ ts.vs_inst_idx = f.lf_tgt.vs_inst_idx
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `f.lf_src.vs_outcomes = f.lf_tgt.vs_outcomes` by fs[ld_nonghost_def] >>
  `f.lf_tgt.vs_outcomes <> []` by fs[dload_exec_create_success_iff] >>
  `f.lf_src.vs_outcomes <> []` by fs[] >>
  drule_all ld_exec_create_backward >> strip_tac >>
  rename1 `consume_create_outcome _ f.lf_src = (_,rs)` >>
  rename1 `consume_create_outcome _ f.lf_tgt = (_,rt)` >>
  qpat_assum `consume_create_outcome _ f.lf_src = _`
    (strip_assume_tac o MATCH_MP dload_consume_create_footprint) >>
  qpat_assum `consume_create_outcome _ f.lf_tgt = _`
    (strip_assume_tac o MATCH_MP dload_consume_create_footprint) >>
  `ld_memory lo A tn rs rt /\
   (!tn'. tn'.t_imm = tn.t_imm ==> ld_nonghost tn' rs rt)` by
    (drule_all dload_consume_create_world >> strip_tac >>
     conj_tac >-
       (qpat_assum `rs.vs_memory = _` (fn th => REWRITE_TAC[ld_memory_def, th]) >>
        qpat_assum `rt.vs_memory = _` (fn th => REWRITE_TAC[th]) >>
        first_assum (ACCEPT_TAC o REWRITE_RULE [ld_memory_def])) >>
     rpt strip_tac >>
     qpat_assum `consume_create_outcome _ f.lf_src = _`
       (fn th => once_rewrite_tac[MATCH_MP dload_consume_create_state th]) >>
     qpat_assum `consume_create_outcome _ f.lf_tgt = _`
       (fn th => once_rewrite_tac[MATCH_MP dload_consume_create_state th]) >>
     qpat_assum `ld_nonghost _ f.lf_src f.lf_tgt`
       (strip_assume_tac o REWRITE_RULE [ld_nonghost_def]) >>
     fs[ld_nonghost_def, storage_agree_except_def, word_agree_except_def,
        Excl "consume_create_outcome_eq"] >> metis_tac[]) >>
  `rs.vs_fmp = f.lf_src.vs_fmp /\ rs.vs_memory = f.lf_src.vs_memory /\
   rt.vs_memory = f.lf_tgt.vs_memory` by gvs[consume_create_outcome_eq] >>
  `step_taint inst f.lf_src (update_var out w rs) tn =
   tn with <|t_var := set_var_taint tn.t_var inst.inst_outputs (out_taint tn inst f.lf_src);
     t_stor := {}; t_trans := {}|>` by
    (qpat_assum `consume_create_outcome _ f.lf_src = _`
       (mp_then (Pat `consume_create_outcome _ _ = _`) mp_tac
         dload_create_taint_after_consume) >>
     disch_then (qspecl_then [`tn`,`out`,`inst`] mp_tac) >>
     simp[Excl "consume_create_outcome_eq"]) >>
  `ld_nonghost (step_taint inst f.lf_src (update_var out w rs) tn) rs rt` by
    (first_x_assum irule >> simp[]) >>
  qexists `update_var out w rs` >>
  (conj_tac >- metis_tac[]) >>
  (conj_tac >-
    (`rs.vs_params = f.lf_src.vs_params /\ rt.vs_params = f.lf_tgt.vs_params /\
      rs.vs_vars = f.lf_src.vs_vars /\ rt.vs_vars = f.lf_tgt.vs_vars` by
       gvs[consume_create_outcome_eq] >>
     simp[update_var_def] >> irule ld_oracle_call_vars >> simp[] >>
     (conj_tac >- (qexists `w` >> simp[])) >>
     irule ld_inst_output_ir >> qexists `inst` >> simp[])) >>
  qpat_assum `ts = update_var _ _ _` (fn th => REWRITE_TAC[th]) >>
  conj_tac
  >- (qpat_x_assum `ld_memory lo A tn rs rt` mp_tac >>
      qpat_assum `step_taint _ _ _ _ = _` (fn th => REWRITE_TAC[th]) >>
      simp[NoAsms, ld_memory_def, update_var_def] >> metis_tac[]) >>
  conj_tac
  >- (qpat_x_assum `ld_nonghost (step_taint _ _ _ _) rs rt` mp_tac >>
      simp[NoAsms, ld_nonghost_def, update_var_def] >> metis_tac[]) >>
  fs[update_var_def, step_prov_def, ld_erase_set_prov, out_prov_def]
QED

Theorem ld_create_observed_bytes:
  ld_memory lo A tn s t /\
  access_ok lo G fn inst s /\ ld_ghost_ok fl A H G /\
  ld_dyn_agree fl tn.t_mem s.vs_memory t.vs_memory /\
  taint_ok fn tn inst s /\
  ~in_revert_forward fn s /\
  ((inst.inst_opcode = CREATE /\ inst.inst_operands = [value;off;len]) \/
   (inst.inst_opcode = CREATE2 /\ inst.inst_operands = [value;off;len;salt])) /\
  eval_operand value s = SOME v /\
  (inst.inst_opcode = CREATE2 ==> ?sw. eval_operand salt s = SOME sw) /\
  eval_operand off s = SOME x /\ eval_operand len s = SOME n /\
  (op_prov H off = NONE ==> x = y) /\
  (!k. op_prov H off = SOME k ==> ld_wordrel A (SOME k) x y) /\
  (!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz < dimword(:256)) ==>
  read_memory (w2n x) (w2n n) s = read_memory (w2n y) (w2n n) t
Proof
  strip_tac >> (gvs[] >>
  `mem_read_ops inst = SOME <|iao_ofst := off; iao_size := SOME len;
                             iao_max_size := SOME len|>` by
    simp[mem_read_ops_def] >>
  `MEM (w2n x,w2n n) (source_memory_read_ranges inst s)` by
    simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
  irule ld_observed_memory_read >>
  qexistsl_tac [`A`,`G`,`H`,`fl`,`fn`,`inst`,`lo`,
    `<|iao_ofst := off; iao_size := SOME len; iao_max_size := SOME len|>`,`tn`] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, fs[]])
QED

Theorem ld_create_scalar_nonpointer:
  fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  ((inst.inst_opcode = CREATE /\ inst.inst_operands = [value;off;len] /\
    MEM op [value;len]) \/
   (inst.inst_opcode = CREATE2 /\ inst.inst_operands = [value;off;len;salt] /\
    MEM op [value;len;salt])) /\ op = Var v ==>
  v NOTIN fn_pv P fn
Proof
  strip_tac >> (
  `ptr_use_ok P (fn_pv P fn) inst` by
    (irule (cj 8 fn_ptr_ok_non_setfmp) >> simp[]) >>
  qpat_x_assum `fn_ptr_ok _ _` kall_tac >> disch_tac >>
  qpat_x_assum `ptr_use_ok _ _ _` mp_tac >>
  pure_rewrite_tac[ptr_use_ok_def] >>
  disch_then (CONJUNCTS_THEN2 kall_tac (qspec_then `v` mp_tac)) >>
  gvs[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
  gvs[AllCaseEqs()])
QED

Theorem ld_create_scalar_equal:
  ld_vars P A f /\ f.lf_src.vs_labels = f.lf_tgt.vs_labels /\
  fn_shape_ok f.lf_fn /\ fn_ptr_ok P f.lf_fn /\
  MEM inst (fn_insts f.lf_fn) /\
  taint_ok f.lf_fn tn inst f.lf_src /\ tn.t_var = f.lf_tv /\
  ((inst.inst_opcode = CREATE /\ inst.inst_operands = [value;off;len] /\
    MEM op [value;len]) \/
   (inst.inst_opcode = CREATE2 /\ inst.inst_operands = [value;off;len;salt] /\
    MEM op [value;len;salt])) ==>
  eval_operand op f.lf_src = eval_operand op f.lf_tgt
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM op inst.inst_operands` by (gvs[] >> gvs[]) >>
  `!v. op = Var v ==> v NOTIN fn_pv P f.lf_fn` by
    metis_tac[ld_create_scalar_nonpointer] >>
  `op_prov f.lf_H op = NONE` by
    (irule ld_vars_nonpointer_provenance >> metis_tac[]) >>
  irule ld_vars_operand_equal >> simp[] >>
  reverse conj_tac >- metis_tac[] >>
  gen_tac >> disch_tac >> conj_tac
  >- (irule ld_inst_input_ir >> metis_tac[]) >> conj_tac
  >- (irule ld_numeric_operand_nonopaque >> simp[] >>
      qexists `inst` >> gvs[]) >>
  `op_taint tn op = {}` by
    (drule taint_ok_observation_operand >> disch_then irule >> gvs[]) >>
  gvs[op_taint_def]
QED

Theorem ld_create_dispatch:
  MEM inst.inst_opcode [CREATE;CREATE2] /\
  step_inst_base inst t = OK ts ==>
  ?value off len salt v y n sw.
    ((inst.inst_opcode = CREATE /\ inst.inst_operands = [value;off;len] /\ sw = NONE) \/
     (inst.inst_opcode = CREATE2 /\ inst.inst_operands = [value;off;len;salt] /\
      ?w. eval_operand salt t = SOME w /\ sw = SOME w)) /\
    eval_operand value t = SOME v /\ eval_operand off t = SOME y /\
    eval_operand len t = SOME n /\ ~t.vs_call_ctx.cc_static /\
    exec_create inst t v y n sw = OK ts
Proof
  strip_tac >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  pure_once_rewrite_tac[step_inst_base_def] >>
  gvs[] >> simp[AllCaseEqs()] >> rpt strip_tac >>
  gvs[eval_operands_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem ld_create_operands:
  ld_vars P A f /\ f.lf_src.vs_labels = f.lf_tgt.vs_labels /\
  fn_shape_ok f.lf_fn /\ fn_ptr_ok P f.lf_fn /\
  MEM inst (fn_insts f.lf_fn) /\
  taint_ok f.lf_fn tn inst f.lf_src /\ tn.t_var = f.lf_tv /\
  MEM inst.inst_opcode [CREATE;CREATE2] /\
  step_inst_base inst f.lf_tgt = OK ts ==>
  ?value off len salt v x y n sw.
    ((inst.inst_opcode = CREATE /\ inst.inst_operands = [value;off;len] /\ sw = NONE) \/
     (inst.inst_opcode = CREATE2 /\ inst.inst_operands = [value;off;len;salt] /\
      ?w. eval_operand salt f.lf_src = SOME w /\ sw = SOME w)) /\
    eval_operand value f.lf_src = SOME v /\
    eval_operand off f.lf_src = SOME x /\
    eval_operand off f.lf_tgt = SOME y /\
    eval_operand len f.lf_src = SOME n /\
    (op_prov f.lf_H off = NONE ==> x = y) /\
    (!k. op_prov f.lf_H off = SOME k ==> ld_wordrel A (SOME k) x y) /\
    ~f.lf_tgt.vs_call_ctx.cc_static /\
    exec_create inst f.lf_tgt v y n sw = OK ts
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all ld_create_dispatch >> strip_tac >>
  `!op. MEM op [value;len] \/ (inst.inst_opcode = CREATE2 /\ op = salt) ==>
    eval_operand op f.lf_src = eval_operand op f.lf_tgt` by
    (rpt strip_tac >> irule ld_create_scalar_equal >> simp[] >>
     (conj_tac >- metis_tac[]) >>
     qexists `inst` >> simp[] >>
     gvs[] >> metis_tac[]) >>
  `MEM off inst.inst_operands` by simp[] >>
  `op_taint tn off = {}` by
    (`~MEM inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by simp[] >>
     drule_all ld_numeric_operand_untainted >> simp[]) >>
  `?x. eval_operand off f.lf_src = SOME x /\
    (op_prov f.lf_H off = NONE ==> x = y) /\
    (!k. op_prov f.lf_H off = SOME k ==> ld_wordrel A (SOME k) x y)` by
    (irule ld_numeric_operand_observation >> simp[] >>
     (conj_tac >- (qexists `tn` >> simp[])) >>
     (conj_tac >- (qexists `inst` >> simp[])) >>
     qexists `P` >> simp[]) >>
  qexistsl [`value`,`off`,`len`,`salt`,`v`,`x`,`y`,`n`,`sw`] >>
  simp[] >> metis_tac[]
QED

Theorem ld_create_step:
  ld_vars P A f /\ f.lf_src.vs_labels = f.lf_tgt.vs_labels /\
  fn_shape_ok f.lf_fn /\ fn_ptr_ok P f.lf_fn /\ MEM inst (fn_insts f.lf_fn) /\
  taint_ok f.lf_fn tn inst f.lf_src /\ tn.t_var = f.lf_tv /\
  access_ok lo G f.lf_fn inst f.lf_src /\ ld_ghost_ok fl A f.lf_H G /\
  ld_dyn_agree fl tn.t_mem f.lf_src.vs_memory f.lf_tgt.vs_memory /\
  ~in_revert_forward f.lf_fn f.lf_src /\
  ld_memory lo A tn f.lf_src f.lf_tgt /\ ld_nonghost tn f.lf_src f.lf_tgt /\
  (!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz < dimword(:256)) /\
  MEM inst.inst_opcode [CREATE;CREATE2] /\
  step_inst_base inst f.lf_tgt = OK ts ==>
  ?ss. step_inst_base inst f.lf_src = OK ss /\
    ld_vars P A (f with <|lf_src := ss; lf_tgt := ts;
      lf_H := set_prov f.lf_H inst.inst_outputs NONE;
      lf_tv := (step_taint inst f.lf_src ss tn).t_var|>) /\
    ld_memory lo A (step_taint inst f.lf_src ss tn) ss ts /\
    ld_nonghost (step_taint inst f.lf_src ss tn) ss ts /\
    step_prov PG (ld_erase A o_f f.lf_H) inst ss =
      ld_erase A o_f set_prov f.lf_H inst.inst_outputs NONE /\
    ss.vs_memory = f.lf_src.vs_memory /\ ts.vs_memory = f.lf_tgt.vs_memory /\
    (step_taint inst f.lf_src ss tn).t_mem = tn.t_mem /\
    ss.vs_allocas = f.lf_src.vs_allocas /\ ts.vs_allocas = f.lf_tgt.vs_allocas /\
    ss.vs_alloca_next = f.lf_src.vs_alloca_next /\ ts.vs_alloca_next = f.lf_tgt.vs_alloca_next /\
    ss.vs_current_bb = f.lf_src.vs_current_bb /\ ts.vs_current_bb = f.lf_tgt.vs_current_bb /\
    ss.vs_prev_bb = f.lf_src.vs_prev_bb /\ ts.vs_prev_bb = f.lf_tgt.vs_prev_bb /\
    ss.vs_inst_idx = f.lf_src.vs_inst_idx /\ ts.vs_inst_idx = f.lf_tgt.vs_inst_idx
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all ld_create_operands >> strip_tac >>
  `read_memory (w2n x) (w2n n) f.lf_src = read_memory (w2n y) (w2n n) f.lf_tgt` by
    (irule ld_create_observed_bytes >>
     qpat_assum `access_ok _ _ _ _ _` (irule_at Any) >>
     qpat_assum `taint_ok _ _ _ _` (irule_at Any) >>
     simp[] >> metis_tac[]) >>
  `f.lf_src.vs_call_ctx = f.lf_tgt.vs_call_ctx` by fs[ld_nonghost_def] >>
  `~f.lf_src.vs_call_ctx.cc_static` by simp[] >>
  drule_all ld_create_effect >> disch_then (qspec_then `PG` strip_assume_tac) >>
  qexists `ss` >> simp[] >>
  pure_once_rewrite_tac[step_inst_base_def] >>
  gvs[] >> simp[eval_operands_def]
QED

Theorem ld_sync_create_effect:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\
  ptr_discipline F lo C vs0 /\ mem_inv dload_headroom_ok C vs0 /\
  ~in_revert_forward fn s /\ MEM inst.inst_opcode [CREATE;CREATE2] /\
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
  `!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz < dimword(:256)` by
    (drule ld_sync_active >> simp[] >> strip_tac >>
     metis_tac[ld_alloc_target_no_wrap, HD]) >>
  `!a. a IN FRANGE f.lf_H ==> a IN FDOM A` by
    metis_tac[ld_global_selected, MEM] >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  drule ld_sync_ghosts >> simp[] >> strip_tac >>
  drule ld_sync_memory >> strip_tac >>
  drule ld_sync_dyn_agree >> strip_tac >>
  `inst.inst_opcode <> INVOKE` by (fs[MEM] >> gvs[]) >>
  gvs[step_inst_non_invoke] >>
  `tn.t_var = f.lf_tv` by simp[] >>
  `MEM inst.inst_opcode [CREATE;CREATE2]` by simp[] >>
  drule_all ld_create_step >>
  disch_then (qspec_then `MAP (OPTION_MAP (ld_erase A)) f.lf_Q` strip_assume_tac) >>
  qexistsl [`ss`,`set_prov f.lf_H inst.inst_outputs NONE`] >>
  simp[] >>
  qpat_assum `FDOM A = _` (fn th => rewrite_tac[GSYM th]) >>
  gen_tac >> strip_tac >> irule ld_set_prov_selected >>
  qexistsl [`f.lf_H`,`inst.inst_outputs`,`NONE`] >> simp[]
QED
