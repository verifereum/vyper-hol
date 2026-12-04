Theory functionInlinerSiteReplayAdvanceObserve
Ancestors
  functionInlinerSiteReplayAdvanceMemoryArgs functionInlinerSiteStep functionInlinerSiteRel functionInlinerSiteRun
  o1LowerDloadOccurrence o1LowerDloadRangeTransport ptrDiscipline contextCodegenRel pointerConfinedDefs
  memLocDefs venomWf venomInst venomExecSemantics venomState frameRelocationDemand venomOperandProps
  finite_map list pred_set arithmetic
  algebraicOptMainCallProofs[qualified]

Theorem inl_advance_request_scope:
  taint_within D C vs /\ frame_reachable vs C stk PG G tn fn i s /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE /\ step_inst_base i s = OK post ==>
  inl_effect_request_scope D tn s (OK post)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `step_inst 0 C i s = OK post` by simp[step_inst_non_invoke] >>
  simp[inl_effect_request_scope_def] >> strip_tac >>
  qpat_x_assum `taint_within _ _ _` (mp_tac o CONJUNCT1 o REWRITE_RULE [taint_within_def]) >>
  metis_tac[]
QED

Theorem inl_advance_observed_clean:
  taint_ok (fn:ir_function) tn i s /\
  MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
  (!op. MEM op i.inst_operands ==> op_taint tn op = {}) /\
  !off len k. MEM (off,len) (source_memory_read_ranges i s) /\ k < len ==> off+k NOTIN tn.t_mem
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def] >> strip_tac >>
  conj_tac
  >- (rpt strip_tac >> CCONTR_TAC >> res_tac >> gvs[]) >>
  rpt strip_tac >>
  `off <= k + off /\ k + off < len + off` by decide_tac >>
  qpat_x_assum `!off len j. _ ==> _`
    (qspecl_then [`off`, `len`, `k + off`] mp_tac) >> simp[] >>
  qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >> simp[]
QED

Theorem inl_advance_observed_bytes:
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory /\
  (!k. k < len ==> inl_memory_demand sites dyn lo tn.t_mem (p+k) (q+k)) ==>
  read_memory p len s = read_memory q len t
Proof
  simp[inl_site_memory_demand, demand_agree_def] >> strip_tac >>
  irule LIST_EQ >> simp[ld_read_memory_length, ld_read_memory_element] >>
  ONCE_REWRITE_TAC[ADD_COMM] >> metis_tac[]
QED

Theorem inl_advance_observed_read_argument:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] /\
  taint_ok f.if_fn tn i f.if_state /\ MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x /\
  MEM (w2n x,len) (source_memory_read_ranges i f.if_state) /\
  mem_read_ops i = SOME io /\ io.iao_ofst = op /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn f.if_state t ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      read_memory (w2n x) len f.if_state = read_memory (w2n y) len t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_observed_clean >> strip_tac >>
  `op_taint tn op = {} /\ ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by
    (conj_tac >- metis_tac[] >> fs[]) >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`wr` |-> `F`] inl_advance_address_argument)) >> strip_tac >>
  qexists `y` >> simp[] >> irule inl_advance_observed_bytes >>
  map_every qexists [`dyn`, `lo`, `sites`, `tn`] >> conj_tac
  >- (rpt strip_tac >> metis_tac[]) >>
  fs[inl_R_def, LET_THM]
QED

Theorem inl_advance_observed_scalar_arguments:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] /\
  taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  (!op. MEM op ops ==> MEM op i.inst_operands) /\
  (!op io. MEM op ops /\ FILTER ($= op) i.inst_operands = [op] /\
    (mem_read_ops i = SOME io \/ mem_write_ops i = SOME io) ==> io.iao_ofst <> op) ==>
  !op x. MEM op ops /\ eval_operand op f.if_state = SOME x ==>
    eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_observed_clean >> strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET;INVOKE;LT;GT;EQ] /\
   ~is_pointer_preserving_op i.inst_opcode` by fs[is_pointer_preserving_op_def] >>
  rpt strip_tac >>
  `MEM op i.inst_operands /\ op_taint tn op = {}` by metis_tac[] >>
  `(FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op)` by metis_tac[] >>
  drule_all inl_advance_clean_memory_argument >> simp[]
QED

Theorem inl_advance_single_read_shape[local]:
  MEM i.inst_opcode [SHA3;CREATE;CREATE2] /\ inst_wf i /\ step_inst_base i s = OK sp ==>
  ?pre post a b p z xs ys v.
    i.inst_operands = pre ++ [a;b] ++ post /\ i.inst_outputs = [v] /\
    eval_operand a s = SOME p /\ eval_operand b s = SOME z /\
    eval_operands pre s = SOME xs /\ eval_operands post s = SOME ys /\
    ((i.inst_opcode = SHA3 /\ xs = [] /\ ys = []) \/
     (i.inst_opcode = CREATE /\ (?value. xs = [value]) /\ ys = []) \/
     (i.inst_opcode = CREATE2 /\ (?value salt. xs = [value] /\ ys = [salt]))) /\
    (?io. mem_read_ops i = SOME io /\ io.iao_ofst = a) /\ mem_write_ops i = NONE /\
    MEM (w2n p,w2n z) (source_memory_read_ranges i s)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac
  >- (`?a b v. i.inst_operands = [a;b] /\ i.inst_outputs = [v]` by
        fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
      `?p z. eval_operand a s = SOME p /\ eval_operand b s = SOME z` by
        (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
      map_every qexists [`[]`, `[]`, `a`, `b`, `p`, `z`, `[]`, `[]`, `v`] >>
      simp[mem_read_ops_def, mem_write_ops_def, source_memory_read_ranges_def,
           memory_range_of_operands_def, eval_operands_def])
  >- (`?w a b v. i.inst_operands = [w;a;b] /\ i.inst_outputs = [v]` by
        fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
      `?x p z. eval_operand w s = SOME x /\ eval_operand a s = SOME p /\ eval_operand b s = SOME z` by
        (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
      map_every qexists [`[w]`, `[]`, `a`, `b`, `p`, `z`, `[x]`, `[]`, `v`] >>
      simp[mem_read_ops_def, mem_write_ops_def, source_memory_read_ranges_def,
           memory_range_of_operands_def, eval_operands_def]) >>
  `?w a b c v. i.inst_operands = [w;a;b;c] /\ i.inst_outputs = [v]` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
  `?x p z y. eval_operand w s = SOME x /\ eval_operand a s = SOME p /\
             eval_operand b s = SOME z /\ eval_operand c s = SOME y` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  map_every qexists [`[w]`, `[c]`, `a`, `b`, `p`, `z`, `[x]`, `[y]`, `v`] >>
  simp[mem_read_ops_def, mem_write_ops_def, source_memory_read_ranges_def,
       memory_range_of_operands_def, eval_operands_def]
QED

Theorem inl_advance_single_read_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ MEM i.inst_opcode [SHA3;CREATE;CREATE2] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\ taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo (owner::MAP (\u. u.of_owner) U) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  inl_effect_request_scope D tn f.if_state (OK sp) /\ step_inst_base i f.if_state = OK sp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_single_read_shape >>
  disch_then (REPEAT_TCL CHOOSE_THEN (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  `MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] /\ MEM a i.inst_operands` by
    (simp[MEM_APPEND] >> fs[]) >>
  qpat_x_assum `?io. mem_read_ops i = SOME io /\ _` strip_assume_tac >>
  drule_all inl_advance_observed_read_argument >> strip_tac >>
  `!op x. MEM op (pre ++ [b] ++ post) /\ eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) t = SOME x` by
    (`!op. MEM op (pre ++ [b] ++ post) ==> MEM op i.inst_operands` by
       (simp[MEM_APPEND] >> metis_tac[]) >>
     `!op io'. MEM op (pre ++ [b] ++ post) /\ FILTER ($= op) i.inst_operands = [op] /\
        (mem_read_ops i = SOME io' \/ mem_write_ops i = SOME io') ==> io'.iao_ofst <> op` by
       (rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
        `io'.iao_ofst = a` by (qpat_x_assum `mem_read_ops i = SOME io' \/ _` mp_tac >> simp[] >> metis_tac[]) >>
        simp[] >> ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule inl_advance_operand_elsewhere >>
        map_every qexists [`[b] ++ post`, `pre`] >> simp[] >> metis_tac[MEM_APPEND, MEM]) >>
     rpt strip_tac >> drule_all inl_advance_observed_scalar_arguments >> simp[]) >>
  `eval_operands i.inst_operands f.if_state = SOME (xs ++ [p;z] ++ ys)` by
    simp[eval_operands_append, eval_operands_def] >>
  rename1 `eval_operand (inl_map_operand f.if_var a) t = SOME q` >>
  `eval_operands j.inst_operands t = SOME (xs ++ [q;z] ++ ys)` by
    (`eval_operands (MAP (inl_map_operand f.if_var) pre) t = SOME xs /\
      eval_operands (MAP (inl_map_operand f.if_var) post) t = SOME ys` by
        (conj_tac >> irule algebraicOptMainCallProofsTheory.ao_main_eval_operands_map >> simp[] >> metis_tac[MEM_APPEND, MEM]) >>
     `eval_operand (inl_map_operand f.if_var b) t = SOME z` by metis_tac[MEM_APPEND, MEM] >>
     fs[inl_operands_mapped_def, MAP_APPEND, eval_operands_append, eval_operands_def]) >>
  qpat_x_assum `(i.inst_opcode = SHA3 /\ _) \/ _` strip_assume_tac
  >- (irule inl_memory_observation_step >> simp[] >> metis_tac[]) >>
  irule inl_create_step >> gvs[] >> metis_tac[]
QED

Theorem inl_advance_log_shape[local]:
  i.inst_opcode = LOG /\ inst_wf i /\ step_inst_base i s = OK sp ==>
  ?tc ops topics a b p z io.
    i.inst_operands = Lit tc :: (ops ++ [b;a]) /\ i.inst_outputs = [] /\
    LENGTH ops = w2n tc /\ LENGTH topics = w2n tc /\
    eval_operand a s = SOME p /\ eval_operand b s = SOME z /\ eval_operands ops s = SOME topics /\
    mem_read_ops i = SOME io /\ io.iao_ofst = a /\ mem_write_ops i = NONE /\
    MEM (w2n p,w2n z) (source_memory_read_ranges i s)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?tc rs. i.inst_operands = Lit tc :: rs /\ LENGTH rs = w2n tc + 2 /\
     i.inst_outputs = []` by
       (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  `?a b rt. REVERSE rs = a::b::rt` by
    (`2 <= LENGTH (REVERSE rs)` by simp[] >>
     Cases_on `REVERSE rs` >> fs[] >> Cases_on `t` >> fs[]) >>
  `rs = REVERSE rt ++ [b;a]` by
    (qpat_x_assum `REVERSE rs = _` (mp_tac o AP_TERM ``REVERSE : operand list -> operand list``) >>
     PURE_REWRITE_TAC[REVERSE_REVERSE, REVERSE_DEF, GSYM APPEND_ASSOC, APPEND] >>
     disch_then ACCEPT_TAC) >>
  `?p z rtvals. eval_operand a s = SOME p /\ eval_operand b s = SOME z /\ eval_operands rt s = SOME rtvals` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, LET_THM, REVERSE_APPEND, AllCaseEqs()] >> metis_tac[]) >>
  `LENGTH rt = w2n tc` by
    (qpat_x_assum `LENGTH rs = _` mp_tac >> simp[] >> decide_tac) >>
  `LENGTH rtvals = LENGTH rt` by metis_tac[logEmitSimTheory.eval_operands_length] >>
  map_every qexists [`tc`, `REVERSE rt`, `REVERSE rtvals`, `a`, `b`, `p`, `z`] >>
  simp[mem_read_ops_def, mem_write_ops_def, source_memory_read_ranges_def,
       memory_range_of_operands_def, eval_operands_reverse, REVERSE_APPEND, LET_THM] >>
  Cases_on `rt` >> simp[]
QED

Theorem inl_advance_log_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ i.inst_opcode = LOG /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\ taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo (owner::MAP (\u. u.of_owner) U) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\ step_inst_base i f.if_state = OK sp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_log_shape >> strip_tac >>
  `MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] /\ MEM a i.inst_operands` by
    simp[MEM_APPEND] >>
  drule_all inl_advance_observed_read_argument >> strip_tac >>
  `!op x. MEM op (ops ++ [b]) /\ eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) t = SOME x` by
    (`!op. MEM op (ops ++ [b]) ==> MEM op i.inst_operands` by
       (simp[MEM_APPEND] >> metis_tac[]) >>
     `!op io'. MEM op (ops ++ [b]) /\ FILTER ($= op) i.inst_operands = [op] /\
        (mem_read_ops i = SOME io' \/ mem_write_ops i = SOME io') ==> io'.iao_ofst <> op` by
       (rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
        `io'.iao_ofst = a` by (qpat_x_assum `mem_read_ops i = SOME io' \/ _` mp_tac >> simp[] >> metis_tac[]) >>
        simp[] >> ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule inl_advance_operand_elsewhere >>
        map_every qexists [`[]`, `Lit tc :: (ops ++ [b])`] >>
        qpat_x_assum `FILTER _ _ = [op]` mp_tac >>
        simp[GSYM APPEND_ASSOC, MEM_APPEND] >> metis_tac[MEM_APPEND, MEM]) >>
     rpt strip_tac >> drule_all inl_advance_observed_scalar_arguments >> simp[]) >>
  rename1 `eval_operand (inl_map_operand f.if_var a) t = SOME q` >>
  `eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME topics` by
    (irule algebraicOptMainCallProofsTheory.ao_main_eval_operands_map >> simp[] >> metis_tac[MEM_APPEND]) >>
  `eval_operand (inl_map_operand f.if_var b) t = SOME z` by metis_tac[MEM_APPEND, MEM] >>
  `?os os'. i.inst_operands = Lit tc :: os /\ j.inst_operands = Lit tc :: os' /\
    eval_operands os f.if_state = SOME (topics ++ [z;p]) /\ eval_operands os' t = SOME (topics ++ [z;q])` by
    (fs[inl_operands_mapped_def, inl_map_operand_def, MAP_APPEND] >>
     simp[eval_operands_append, eval_operands_def]) >>
  irule inl_memory_observation_step >> simp[] >> metis_tac[]
QED
