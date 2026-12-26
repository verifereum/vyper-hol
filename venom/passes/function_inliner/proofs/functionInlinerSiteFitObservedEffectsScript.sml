Theory functionInlinerSiteFitObservedEffects
Ancestors
  ptrStaticDiscipline
  functionInlinerSiteFitOrdinarySupport functionInlinerSiteStep
  functionInlinerSiteReachMemoryStep functionInlinerSiteReachEffects o2PtrRow
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteGuard
  o1LowerDloadOccurrence allocaFrontierBound lowerDloadReachableDiscipline
  pointerConfinedDefs ptrDiscipline memLocDefs taintAgree frameRelocationGuardedValues
  contextCodegenRel codegenRel venomExecSemantics venomState venomInst venomWf
  venomOperandProps arithmetic words finite_map pred_set list rich_list option

(* LOG's metadata is first, but the memory address is last. *)
Triviality inl_fit_log_shape:
  i.inst_opcode = LOG /\ inst_wf i ==>
  ?tc ops l a. i.inst_operands = Lit tc :: (ops ++ [l;a]) /\
               LENGTH ops = w2n tc /\ i.inst_outputs = []
Proof
  strip_tac >> qpat_x_assum `inst_wf i` mp_tac >>
  simp[inst_wf_def] >>
  disch_then (qx_choose_then `tc` (qx_choose_then `tail` strip_assume_tac)) >>
  qpat_x_assum `LENGTH tail = _` mp_tac >>
  simp[Once LENGTH_EQ_SUM, LENGTH_EQ_NUM_compute] >> metis_tac[]
QED

Triviality inl_fit_observed_defined:
  MEM i.inst_opcode [SHA3; LOG; CREATE; CREATE2; CALL; STATICCALL; DELEGATECALL] /\
  inst_wf i /\ step_inst_base i s = OK post ==>
  IS_SOME (eval_operands i.inst_operands s)
Proof
  strip_tac >> Cases_on `i.inst_opcode = LOG`
  >- (drule_all inl_fit_log_shape >> strip_tac >>
      qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
      simp[step_inst_base_opcode_eqs, REVERSE_APPEND, eval_operands_def,
           eval_operands_append, eval_operands_reverse, eval_operand_def,
           AllCaseEqs(), LET_THM] >> rpt strip_tac >> simp[]) >>
  qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
  simp[step_inst_base_opcode_eqs, eval_operands_def, AllCaseEqs()] >>
  rpt strip_tac >> simp[]
QED

(* A scalar occupying another position cannot be the unique occurrence
   of an address operand, even when the operand names coincide. *)
Triviality inl_fit_log_topic_not_offset:
  MEM op ops /\ FILTER ($= op) (Lit tc :: (ops ++ [l;a])) = [op] ==> op <> a
Proof
  strip_tac >> CCONTR_TAC >> gvs[FILTER_APPEND] >>
  `MEM a (FILTER ($= a) ops)` by simp[MEM_FILTER] >>
  Cases_on `FILTER ($= a) ops` >> gvs[] >>
  Cases_on `a = l` >> Cases_on `a = Lit tc` >> gvs[APPEND_EQ_SING]
QED

Triviality inl_fit_observed_bytes:
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory /\
  taint_ok (fn:ir_function) tn i s /\ ~MEM i.inst_opcode [MLOAD;ILOAD;MCOPY;RETURN] /\
  MEM (w2n p,w2n n) (source_memory_read_ranges i s) /\
  (!k. k < w2n n /\ w2n p+k NOTIN tn.t_mem ==>
       inl_memory_demand sites dyn lo tn.t_mem (w2n p+k) (w2n q+k)) ==>
  read_memory (w2n p) (w2n n) s = read_memory (w2n q) (w2n n) t
Proof
  strip_tac >> irule inl_read_memory >>
  qexistsl_tac [`dyn`,`lo`,`tn.t_mem`,`sites`] >> simp[] >>
  qx_gen_tac `k` >> disch_tac >> once_rewrite_tac[ADD_COMM] >>
  first_x_assum irule >> simp[] >> strip_tac >>
  qpat_x_assum `taint_ok _ _ _ _` (mp_tac o CONJUNCT2 o REWRITE_RULE [taint_ok_def]) >>
  disch_then (qspecl_then [`w2n p`,`w2n n`,`w2n p+k`] mp_tac) >>
  simp[] >> fs[MEM]
QED

(* Read/write selectors are computed from the concrete operand list. *)
val observed_scalar_side =
  qpat_assum `i.inst_opcode = _` (fn opc =>
    qpat_assum `i.inst_operands = _` (fn ops =>
      simp_tac (srw_ss()) [opc,ops,MEM,mem_read_ops_def,mem_write_ops_def,REVERSE_APPEND])) >>
  rpt (pop_assum kall_tac) >> rpt strip_tac >>
  gvs[AllCaseEqs(),FILTER_APPEND,APPEND_EQ_SING];

fun observed_scalar opq =
  qpat_assum `!op. MEM op _ /\ (_ ==> _) ==> eval_operand _ _ = SOME _`
    (qspec_then opq irule) >> observed_scalar_side;

fun observed_scalars ops =
  map_every (fn opq =>
    qpat_assum `!op. MEM op _ /\ (_ ==> _) ==> eval_operand _ _ = SOME _`
      (qspec_then opq mp_tac) >> (impl_tac >- observed_scalar_side) >> disch_tac) ops;

val observed_syntax =
  qpat_x_assum `inst_wf i` mp_tac >>
  qpat_assum `i.inst_opcode = _` (fn opc =>
    simp_tac (srw_ss()) [opc,inst_wf_def,LENGTH_EQ_NUM_compute]) >>
  rpt (pop_assum kall_tac) >> metis_tac[];

fun observed_address opq outq =
  qpat_assum `!op. MEM op _ ==> ?y. _` (qspec_then opq mp_tac) >>
  (impl_tac >- simp[MEM]) >> disch_then (qx_choose_then outq strip_assume_tac);

fun observed_read opq lenq outq defs =
  qpat_assum `!op l q. inl_value_agree _ _ _ _ _ _ _ /\ _ ==> read_memory _ _ _ = _`
    (qspecl_then [opq,lenq,outq] irule) >>
  simp ([MEM,mem_read_ops_def,source_memory_read_ranges_def,memory_range_of_operands_def] @ defs);

Theorem inl_fit_observed_request_effect_operands:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [SHA3; LOG; CREATE; CREATE2; CALL; STATICCALL; DELEGATECALL] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  inl_effect_request_scope D tn f.if_state (OK post) /\
  (!op. MEM op i.inst_operands /\
    (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op) ==>
    op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE) /\
  occurrence_env_ok (dyn_floor C vs) B (f.if_owner::MAP (\u. u.of_owner) U)
    f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo (f.if_owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\
   ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~MEM i.inst_opcode [MLOAD;ILOAD;MCOPY;RETURN] /\
   ~MEM i.inst_opcode [MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE] /\
   i.inst_opcode <> ASSIGN /\ i.inst_opcode <> INVOKE /\
   ~is_pointer_preserving_op i.inst_opcode` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> pure_rewrite_tac[MEM] >>
     strip_tac >> simp[is_pointer_preserving_op_def]) >>
  `!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
                 inl_memory_demand sites dyn lo {} a' b' ==> (a = a' <=> b = b')` by
    metis_tac[inl_empty_mask_injective] >>
  `IS_SOME (eval_operands i.inst_operands f.if_state)` by
    metis_tac[inl_fit_observed_defined] >>
  qpat_x_assum `IS_SOME (eval_operands _ _)`
    (assume_tac o SIMP_RULE (srw_ss()) [eval_operands_IS_SOME_EVERY, EVERY_MEM]) >>
  qabbrev_tac `w = \op. THE (eval_operand op f.if_state)` >>
  `!op. MEM op i.inst_operands ==> eval_operand op f.if_state = SOME (w op)` by
    (rpt strip_tac >>
     qpat_assum `!op. MEM op _ ==> IS_SOME _` drule >>
     Cases_on `eval_operand op f.if_state` >> simp[Abbr `w`]) >>
  `!op. MEM op i.inst_operands ==>
     ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
         inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} (w op) y` by
    (rpt strip_tac >>
     `?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
         inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
           (op_taint tn op) (w op) y` by
       (irule inl_mapped_regular_operand >> simp[] >>
        (conj_tac >- (qexists_tac `i` >> fs[MEM])) >> metis_tac[]) >>
     `op_taint tn op = {}` by metis_tac[ld_taint_operand_clean] >> metis_tac[]) >>
  `!op. MEM op i.inst_operands /\
       (FILTER ($= op) i.inst_operands = [op] ==>
        !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op) ==>
       eval_operand (inl_map_operand f.if_var op) t = SOME (w op)` by
    (rpt gen_tac >> strip_tac >>
     res_tac >>
     qpat_assum `!op. MEM op _ ==> ?y. _` drule >>
     strip_tac >> metis_tac[inl_fit_value_no_prov, word_agree_except_empty]) >>
  `!op (l:256 word) q mask. inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} (w op) q /\
      ((?io. mem_read_ops i = SOME io /\ io.iao_ofst = op /\
             MEM (w2n (w op),w2n l) (source_memory_read_ranges i f.if_state)) \/
       (?io. mem_write_ops i = SOME io /\ io.iao_ofst = op /\
             MEM (w2n (w op),w2n l) (source_memory_write_ranges i f.if_state))) ==>
      !k. k < w2n l /\ w2n (w op)+k NOTIN mask ==>
           inl_memory_demand sites dyn lo mask (w2n (w op)+k) (w2n q+k)` by
    (rpt strip_tac >> irule inl_fit_ordinary_range_demands >> simp[] >>
     qexistsl_tac [`B`,`f.if_prov`,`f.if_occ`,`dyn_floor C vs`,`f.if_fn`,`i`,`io`,
       `w2n l`,`f.if_owner::MAP (\u. u.of_owner) U`,`f.if_state`,`t`] >> simp[]) >>
  `!op (l:256 word) q. inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} (w op) q /\
      (?io. mem_read_ops i = SOME io /\ io.iao_ofst = op /\
            MEM (w2n (w op),w2n l) (source_memory_read_ranges i f.if_state)) ==>
      read_memory (w2n (w op)) (w2n l) f.if_state = read_memory (w2n q) (w2n l) t` by
    (rpt strip_tac >>
     `inl_site_memory_agree sites dyn lo tn.t_mem f.if_state.vs_memory t.vs_memory` by
       fs[inl_R_def, LET_THM] >>
     irule inl_fit_observed_bytes >>
     qexistsl_tac [`dyn`,`f.if_fn`,`i`,`lo`,`sites`,`tn`] >>
     simp_tac std_ss [] >> metis_tac[]) >>
  qpat_x_assum `inl_operands_mapped _ _ _`
    (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >>
  Cases_on `i.inst_opcode = SHA3`
  >- suspend "sha3" >>
  Cases_on `i.inst_opcode = LOG`
  >- suspend "log" >>
  Cases_on `MEM i.inst_opcode [CREATE;CREATE2]`
  >- suspend "create" >>
  suspend "call"
QED

Resume inl_fit_observed_request_effect_operands[sha3]:
  `?a l out. i.inst_operands = [a;l] /\ i.inst_outputs = [out]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def,LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
  `eval_operand (inl_map_operand f.if_var l) t = SOME (w l)` by observed_scalar `l` >>
  observed_address `a` `q` >>
  `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
   read_memory (w2n q) (w2n (w l)) t` by observed_read `a` `w l` `q` [] >>
  irule inl_memory_observation_step >> simp[eval_operands_def,MEM]
QED

Resume inl_fit_observed_request_effect_operands[log]:
  drule_all inl_fit_log_shape >>
  disch_then (qx_choose_then `tc` (qx_choose_then `ops`
    (qx_choose_then `l` (qx_choose_then `a` strip_assume_tac)))) >>
  `mem_read_ops i = SOME <|iao_ofst := a; iao_size := SOME l; iao_max_size := SOME l|>` by
    (simp[mem_read_ops_def, REVERSE_APPEND] >> Cases_on `REVERSE ops` >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var l) t = SOME (w l)` by
    (qpat_assum `!op. MEM op _ /\ (_ ==> _) ==> eval_operand _ _ = SOME _`
       (qspec_then `l` irule) >>
     simp[MEM_APPEND,mem_write_ops_def] >>
     disch_tac >> strip_tac >>
     qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
     Cases_on `l = Lit tc` >> simp[FILTER_APPEND,APPEND_EQ_SING]) >>
  observed_address `a` `q` >>
  `!op. MEM op ops ==> eval_operand op f.if_state = SOME (w op) /\
      eval_operand (inl_map_operand f.if_var op) t = SOME (w op)` by
    (gen_tac >> disch_tac >> (conj_tac >- simp[MEM_APPEND]) >>
     qpat_assum `!op. MEM op _ /\ (_ ==> _) ==> eval_operand _ _ = SOME _`
       (qspec_then `op` irule) >>
     simp[MEM_APPEND,mem_write_ops_def] >> disch_tac >>
     `FILTER ($= op) (Lit tc :: (ops ++ [l;a])) = [op]` by simp[] >>
     metis_tac[inl_fit_log_topic_not_offset]) >>
  `eval_operands ops f.if_state = SOME (MAP w ops) /\
   eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME (MAP w ops)` by
    (qpat_x_assum `!op. MEM op ops ==> eval_operand _ _ = _ /\ _` mp_tac >>
     qid_spec_tac `ops` >> Induct >> simp[eval_operands_def] >> metis_tac[]) >>
  `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
   read_memory (w2n q) (w2n (w l)) t` by
     observed_read `a` `w l` `q` [REVERSE_APPEND,eval_operands_reverse,MEM_APPEND,LET_THM] >>
  irule inl_memory_observation_step >> simp[MEM,inl_map_operand_def] >>
  qexistsl_tac [`w l`,`w a`,`q`,`MAP w ops`] >>
  simp[eval_operands_append,eval_operands_def,MEM_APPEND]
QED

Resume inl_fit_observed_request_effect_operands[create]:
  qpat_x_assum `MEM i.inst_opcode [CREATE;CREATE2]` mp_tac >>
  pure_rewrite_tac[MEM] >> strip_tac
  >- (`?v a l out. i.inst_operands = [v;a;l] /\ i.inst_outputs = [out]` by observed_syntax >>
      observed_scalars [`v`,`l`] >> observed_address `a` `q` >>
      `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
       read_memory (w2n q) (w2n (w l)) t` by observed_read `a` `w l` `q` [] >>
      irule inl_create_step >> simp[eval_operands_def,MEM]) >>
  `?v a l salt out. i.inst_operands = [v;a;l;salt] /\ i.inst_outputs = [out]` by observed_syntax >>
  observed_scalars [`v`,`l`,`salt`] >> observed_address `a` `q` >>
  `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
   read_memory (w2n q) (w2n (w l)) t` by observed_read `a` `w l` `q` [] >>
  irule inl_create_step >> simp[eval_operands_def,MEM]
QED

(* CALL's output buffer is a separate demand, with an empty mask.
   No assumption about overlap with the input buffer is needed. *)
Resume inl_fit_observed_request_effect_operands[call]:
  `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL]` by fs[MEM] >>
  qpat_x_assum `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL]` mp_tac >>
  ((pure_rewrite_tac[MEM] >> strip_tac) >>>
   HEADGOAL
     (`?g addr v a l dst z out. i.inst_operands = [g;addr;v;a;l;dst;z] /\
       i.inst_outputs = [out]` by observed_syntax) >>>
   SPLIT_LT 1
     (ALL_LT, ALLGOALS
       (`?g addr a l dst z out. i.inst_operands = [g;addr;a;l;dst;z] /\
         i.inst_outputs = [out]` by observed_syntax)) >>>
   HEADGOAL (observed_scalars [`g`,`addr`,`v`,`l`,`z`]) >>>
   SPLIT_LT 1 (ALL_LT, ALLGOALS (observed_scalars [`g`,`addr`,`l`,`z`]))) >>
  observed_address `a` `q` >> observed_address `dst` `e` >>
  `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
   read_memory (w2n q) (w2n (w l)) t` by observed_read `a` `w l` `q` [] >>
  `!k. k < w2n (w z) ==> inl_memory_demand sites dyn lo {} (w2n (w dst)+k) (w2n e+k)` by
    (qpat_assum `!op l q mask. inl_value_agree _ _ _ _ _ _ _ /\ _ ==> _`
       (qspecl_then [`dst`,`w z`,`e`,`{}`] mp_tac) >>
     (impl_tac >- simp[MEM,mem_write_ops_def,source_memory_write_ranges_def]) >> simp[]) >>
  irule inl_external_call_step >> simp[eval_operands_def,MEM] >>
  once_rewrite_tac[ADD_COMM] >> first_assum ACCEPT_TAC
QED

Finalise inl_fit_observed_request_effect_operands

val observed_addr_only_scalar_side =
  qpat_assum `i.inst_opcode = _` (fn opc =>
    qpat_assum `i.inst_operands = _` (fn ops =>
      simp_tac (srw_ss()) [opc,ops,MEM,ptr_addr_only_def,mem_read_ops_def,mem_write_ops_def,REVERSE_APPEND])) >>
  rpt (pop_assum kall_tac) >> rpt strip_tac >>
  gvs[AllCaseEqs(),FILTER_APPEND,APPEND_EQ_SING] >>
  qpat_x_assum `LENGTH _ = _` mp_tac >> rpt (COND_CASES_TAC >> gvs[]);

fun observed_addr_only_scalar opq =
  qpat_assum `!op. MEM op _ /\ (!v. _ ==> _) ==> eval_operand _ _ = SOME _`
    (qspec_then opq irule) >> observed_addr_only_scalar_side;

fun observed_addr_only_scalars ops =
  map_every (fn opq =>
    qpat_assum `!op. MEM op _ /\ (!v. _ ==> _) ==> eval_operand _ _ = SOME _`
      (qspec_then opq mp_tac) >> (impl_tac >- observed_addr_only_scalar_side) >> disch_tac) ops;

Theorem inl_fit_observed_request_inputs_addr_only:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [SHA3; LOG; CREATE; CREATE2; CALL; STATICCALL; DELEGATECALL] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  inl_effect_request_scope D tn f.if_state (OK post) /\
  (!op. MEM op i.inst_operands /\
    (!v. op = Var v ==> ~ptr_addr_only v i) ==>
    op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE) /\
  occurrence_env_ok (dyn_floor C vs) B (f.if_owner::MAP (\u. u.of_owner) U)
    f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo (f.if_owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t) /\
  (MEM i.inst_opcode [SHA3;LOG] ==>
    inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i f.if_state j t) /\
  (MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
    inl_reach_effect_inputs lo sites dyn i f.if_state j t (OK post))
Proof
  strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\
   ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~MEM i.inst_opcode [MLOAD;ILOAD;MCOPY;RETURN] /\
   ~MEM i.inst_opcode [MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE] /\
   i.inst_opcode <> ASSIGN /\ i.inst_opcode <> INVOKE /\
   ~is_pointer_preserving_op i.inst_opcode` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> pure_rewrite_tac[MEM] >>
     strip_tac >> simp[is_pointer_preserving_op_def]) >>
  `!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
                 inl_memory_demand sites dyn lo {} a' b' ==> (a = a' <=> b = b')` by
    metis_tac[inl_empty_mask_injective] >>
  `IS_SOME (eval_operands i.inst_operands f.if_state)` by
    metis_tac[inl_fit_observed_defined] >>
  qpat_x_assum `IS_SOME (eval_operands _ _)`
    (assume_tac o SIMP_RULE (srw_ss()) [eval_operands_IS_SOME_EVERY, EVERY_MEM]) >>
  qabbrev_tac `w = \op. THE (eval_operand op f.if_state)` >>
  `!op. MEM op i.inst_operands ==> eval_operand op f.if_state = SOME (w op)` by
    (rpt strip_tac >>
     qpat_assum `!op. MEM op _ ==> IS_SOME _` drule >>
     Cases_on `eval_operand op f.if_state` >> simp[Abbr `w`]) >>
  `!op. MEM op i.inst_operands ==>
     ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
         inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} (w op) y` by
    (rpt strip_tac >>
     `?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
         inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
           (op_taint tn op) (w op) y` by
       (irule inl_mapped_regular_operand >> simp[] >>
        (conj_tac >- (qexists_tac `i` >> fs[MEM])) >> metis_tac[]) >>
     `op_taint tn op = {}` by metis_tac[ld_taint_operand_clean] >> metis_tac[]) >>
  `!op. MEM op i.inst_operands /\
       (!v. op = Var v ==> ~ptr_addr_only v i) ==>
       eval_operand (inl_map_operand f.if_var op) t = SOME (w op)` by
    (rpt gen_tac >> strip_tac >>
     res_tac >>
     qpat_assum `!op. MEM op _ ==> ?y. _` drule >>
     strip_tac >> metis_tac[inl_fit_value_no_prov, word_agree_except_empty]) >>
  `!op (l:256 word) q mask. inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} (w op) q /\
      ((?io. mem_read_ops i = SOME io /\ io.iao_ofst = op /\
             MEM (w2n (w op),w2n l) (source_memory_read_ranges i f.if_state)) \/
       (?io. mem_write_ops i = SOME io /\ io.iao_ofst = op /\
             MEM (w2n (w op),w2n l) (source_memory_write_ranges i f.if_state))) ==>
      !k. k < w2n l /\ w2n (w op)+k NOTIN mask ==>
           inl_memory_demand sites dyn lo mask (w2n (w op)+k) (w2n q+k)` by
    (rpt strip_tac >> irule inl_fit_ordinary_range_demands >> simp[] >>
     qexistsl_tac [`B`,`f.if_prov`,`f.if_occ`,`dyn_floor C vs`,`f.if_fn`,`i`,`io`,
       `w2n l`,`f.if_owner::MAP (\u. u.of_owner) U`,`f.if_state`,`t`] >> simp[]) >>
  `!op (l:256 word) q. inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} (w op) q /\
      (?io. mem_read_ops i = SOME io /\ io.iao_ofst = op /\
            MEM (w2n (w op),w2n l) (source_memory_read_ranges i f.if_state)) ==>
      read_memory (w2n (w op)) (w2n l) f.if_state = read_memory (w2n q) (w2n l) t` by
    (rpt strip_tac >>
     `inl_site_memory_agree sites dyn lo tn.t_mem f.if_state.vs_memory t.vs_memory` by
       fs[inl_R_def, LET_THM] >>
     irule inl_fit_observed_bytes >>
     qexistsl_tac [`dyn`,`f.if_fn`,`i`,`lo`,`sites`,`tn`] >>
     simp_tac std_ss [] >> metis_tac[]) >>
  qpat_x_assum `inl_operands_mapped _ _ _`
    (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >>
  Cases_on `i.inst_opcode = SHA3`
  >- suspend "sha3" >>
  Cases_on `i.inst_opcode = LOG`
  >- suspend "log" >>
  Cases_on `MEM i.inst_opcode [CREATE;CREATE2]`
  >- suspend "create" >>
  suspend "call"
QED

Resume inl_fit_observed_request_inputs_addr_only[sha3]:
  `?a l out. i.inst_operands = [a;l] /\ i.inst_outputs = [out]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def,LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
  `eval_operand (inl_map_operand f.if_var l) t = SOME (w l)` by observed_addr_only_scalar `l` >>
  observed_address `a` `q` >>
  `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
   read_memory (w2n q) (w2n (w l)) t` by observed_read `a` `w l` `q` [] >>
  conj_tac >- (irule inl_memory_observation_step >> simp[eval_operands_def,MEM]) >>
  simp[inl_reach_memory_inputs_def, eval_operands_def, MEM]
QED

Resume inl_fit_observed_request_inputs_addr_only[log]:
  drule_all inl_fit_log_shape >>
  disch_then (qx_choose_then `tc` (qx_choose_then `ops`
    (qx_choose_then `l` (qx_choose_then `a` strip_assume_tac)))) >>
  `mem_read_ops i = SOME <|iao_ofst := a; iao_size := SOME l; iao_max_size := SOME l|>` by
    (simp[mem_read_ops_def, REVERSE_APPEND] >> Cases_on `REVERSE ops` >> simp[]) >>
  `eval_operand (inl_map_operand f.if_var l) t = SOME (w l)` by
    (qpat_assum `!op. MEM op _ /\ (!v. _ ==> _) ==> eval_operand _ _ = SOME _`
       (qspec_then `l` irule) >>
     simp[MEM_APPEND, ptr_addr_only_def, mem_write_ops_def] >>
     rpt strip_tac >> gvs[FILTER_APPEND, APPEND_EQ_SING]) >>
  observed_address `a` `q` >>
  `!op. MEM op ops ==> eval_operand op f.if_state = SOME (w op) /\
      eval_operand (inl_map_operand f.if_var op) t = SOME (w op)` by
    (gen_tac >> disch_tac >> (conj_tac >- simp[MEM_APPEND]) >>
     qpat_assum `!op. MEM op _ /\ (!v. _ ==> _) ==> eval_operand _ _ = SOME _`
       (qspec_then `op` irule) >>
     simp[MEM_APPEND, ptr_addr_only_def, mem_write_ops_def] >>
     rpt strip_tac >> gvs[] >>
     `FILTER ($= (Var v)) (Lit tc :: (ops ++ [l;Var v])) = [Var v]` by simp[] >>
     metis_tac[inl_fit_log_topic_not_offset]) >>
  `eval_operands ops f.if_state = SOME (MAP w ops) /\
   eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME (MAP w ops)` by
    (qpat_x_assum `!op. MEM op ops ==> eval_operand _ _ = _ /\ _` mp_tac >>
     qid_spec_tac `ops` >> Induct >> simp[eval_operands_def] >> metis_tac[]) >>
  `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
   read_memory (w2n q) (w2n (w l)) t` by
     observed_read `a` `w l` `q` [REVERSE_APPEND,eval_operands_reverse,MEM_APPEND,LET_THM] >>
  conj_tac
  >- (irule inl_memory_observation_step >> simp[MEM,inl_map_operand_def] >>
      qexistsl_tac [`w l`,`w a`,`q`,`MAP w ops`] >>
      simp[eval_operands_append,eval_operands_def,MEM_APPEND]) >>
  simp[MEM, inl_reach_memory_inputs_def, inl_map_operand_def] >>
  qexistsl_tac [`MAP w ops`,`w a`,`q`,`w l`] >>
  simp[eval_operands_append, eval_operands_def]
QED

Resume inl_fit_observed_request_inputs_addr_only[create]:
  qpat_x_assum `MEM i.inst_opcode [CREATE;CREATE2]` mp_tac >>
  pure_rewrite_tac[MEM] >> strip_tac
  >- (`?v a l out. i.inst_operands = [v;a;l] /\ i.inst_outputs = [out]` by observed_syntax >>
      observed_addr_only_scalars [`v`,`l`] >> observed_address `a` `q` >>
      `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
       read_memory (w2n q) (w2n (w l)) t` by observed_read `a` `w l` `q` [] >>
      conj_tac >- (irule inl_create_step >> simp[eval_operands_def,MEM]) >>
      simp[MEM, inl_reach_effect_inputs_def] >>
      qexistsl_tac [`w v`,`w a`,`q`,`w l`] >> simp[eval_operands_def]) >>
  `?v a l salt out. i.inst_operands = [v;a;l;salt] /\ i.inst_outputs = [out]` by observed_syntax >>
  observed_addr_only_scalars [`v`,`l`,`salt`] >> observed_address `a` `q` >>
  `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
   read_memory (w2n q) (w2n (w l)) t` by observed_read `a` `w l` `q` [] >>
  conj_tac >- (irule inl_create_step >> simp[eval_operands_def,MEM]) >>
  simp[MEM, inl_reach_effect_inputs_def] >>
  qexistsl_tac [`w v`,`w a`,`q`,`w l`,`w salt`] >> simp[eval_operands_def]
QED

(* CALL's output buffer is a separate demand, with an empty mask.
   No assumption about overlap with the input buffer is needed. *)
Resume inl_fit_observed_request_inputs_addr_only[call]:
  `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL]` by fs[MEM] >>
  qpat_x_assum `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL]` mp_tac >>
  ((pure_rewrite_tac[MEM] >> strip_tac) >>>
   HEADGOAL
     (`?g addr v a l dst z out. i.inst_operands = [g;addr;v;a;l;dst;z] /\
       i.inst_outputs = [out]` by observed_syntax) >>>
   SPLIT_LT 1
     (ALL_LT, ALLGOALS
       (`?g addr a l dst z out. i.inst_operands = [g;addr;a;l;dst;z] /\
         i.inst_outputs = [out]` by observed_syntax)) >>>
   HEADGOAL (observed_addr_only_scalars [`g`,`addr`,`v`,`l`,`z`]) >>>
   SPLIT_LT 1 (ALL_LT, ALLGOALS (observed_addr_only_scalars [`g`,`addr`,`l`,`z`]))) >>
  observed_address `a` `q` >> observed_address `dst` `e` >>
  `read_memory (w2n (w a)) (w2n (w l)) f.if_state =
   read_memory (w2n q) (w2n (w l)) t` by observed_read `a` `w l` `q` [] >>
  `!k. k < w2n (w z) ==> inl_memory_demand sites dyn lo {} (w2n (w dst)+k) (w2n e+k)` by
    (qpat_assum `!op l q mask. inl_value_agree _ _ _ _ _ _ _ /\ _ ==> _`
       (qspecl_then [`dst`,`w z`,`e`,`{}`] mp_tac) >>
     (impl_tac >- simp[MEM,mem_write_ops_def,source_memory_write_ranges_def]) >> simp[]) >>
  (conj_tac
   >- (irule inl_external_call_step >> simp[eval_operands_def,MEM] >>
       once_rewrite_tac[ADD_COMM] >> first_assum ACCEPT_TAC) >>
   simp[MEM, inl_reach_effect_inputs_def, eval_operands_def] >>
   once_rewrite_tac[ADD_COMM] >> first_assum ACCEPT_TAC)
QED

Finalise inl_fit_observed_request_inputs_addr_only

Theorem inl_fit_observed_request_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [SHA3; LOG; CREATE; CREATE2; CALL; STATICCALL; DELEGATECALL] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  inliner_guarded_taint D C vs /\
  inliner_checked_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state /\
  inliner_headroom_at C f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state
    n f.if_owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (f.if_owner::MAP (\u. u.of_owner) U)
    f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo (f.if_owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\
   ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~MEM i.inst_opcode [MLOAD;ILOAD;MCOPY;RETURN] /\
   ~MEM i.inst_opcode [MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE] /\
   i.inst_opcode <> ASSIGN /\ i.inst_opcode <> INVOKE /\
   ~is_pointer_preserving_op i.inst_opcode` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> pure_rewrite_tac[MEM] >>
     strip_tac >> simp[is_pointer_preserving_op_def]) >>
  `inl_effect_request_scope D tn f.if_state (OK post)` by
    metis_tac[inl_fit_request_scope] >>
  `!op. MEM op i.inst_operands /\
    (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op) ==>
    op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE` by
    (rpt gen_tac >> strip_tac >>
     drule inl_scalar_operand_provenance >> disch_then (qspec_then `op` mp_tac) >>
     simp[] >> metis_tac[]) >>
  irule inl_fit_observed_request_effect_operands >> simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`B`,`C`,`U`,`vs`] >> simp[]
QED
