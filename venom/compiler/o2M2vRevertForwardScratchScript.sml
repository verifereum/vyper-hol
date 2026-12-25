(* Scratch: the states between a revert forwarding's RETURNDATACOPY and its
   REVERT, for the Mem2Var pullback relation's third disjunct.

   - revert_forward_not_decode_prefix: no decode-abort prefix starts there.
   - taint_agree_restricted_assign, taint_agree_restricted_returndatacopy:
     the taint relation against a target whose variables are cut down to
     the complement of a set, across an ASSIGN and across the copy.
   - var_below_assign, var_below_no_output, step_taint_keeps_stores: the
     taint bookkeeping of those two steps.
   - revert_forward_assign_step_eval: the REVERT's operands, resolved
     through the ASSIGNs still ahead, keep their values across an ASSIGN.
   - rf_assign_step_state, rf_copy_step_state: the pieces above at the
     successor states of the two steps. *)
Theory o2M2vRevertForwardScratch
Ancestors
  decodeAbortDefs contextCodegenRel contextCodegenRelProps taintAgree
  ptrDiscipline stepTaintVarFrame venomExecSemantics venomInst venomState
  venomWf regularCallEmitSim finite_map pred_set list rich_list

(* ===== No decode-abort prefix between the copy and the REVERT ===== *)

Theorem pure_decode_run_assigns_revert[local]:
  !xs s. EVERY (\a. a.inst_opcode = ASSIGN) xs /\ r.inst_opcode = REVERT ==>
         ~pure_decode_run (xs ++ r :: rest) s
Proof
  Induct >>
  rw[pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
     operand_only_opcode_def]
QED

Theorem drop_take_el_drop[local]:
  !k j (l:'a list). k <= j /\ j < LENGTH l ==>
    DROP k l = TAKE (j - k) (DROP k l) ++ EL j l :: DROP (SUC j) l
Proof
  rpt strip_tac >>
  `DROP (j - k) (DROP k l) = EL j l :: DROP (SUC j) l` by
    (REWRITE_TAC[DROP_DROP_T] >>
     `j - k + k = j` by decide_tac >> pop_assum SUBST1_TAC >>
     irule DROP_CONS_EL >> simp[]) >>
  pop_assum (SUBST1_TAC o SYM) >> simp[TAKE_DROP]
QED

Theorem revert_forward_not_decode_prefix:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i0 j0 /\ i0 < s.vs_inst_idx /\ s.vs_inst_idx <= j0 ==>
  ~in_decode_abort_prefix fn s
Proof
  rw[in_decode_abort_prefix_def, revert_forward_pair_def] >>
  gvs[get_instruction_def] >>
  qabbrev_tac `l = bb.bb_instructions` >>
  `!m. s.vs_inst_idx <= m /\ m < j0 ==> (EL m l).inst_opcode = ASSIGN` by
    (rpt strip_tac >> first_x_assum (qspec_then `m` mp_tac) >> simp[]) >>
  `(EL s.vs_inst_idx l).inst_opcode = ASSIGN \/
   (EL s.vs_inst_idx l).inst_opcode = REVERT` by
    (Cases_on `s.vs_inst_idx = j0` >> gvs[]) >>
  simp[decode_abort_prefix_at_def] >>
  `DROP s.vs_inst_idx l =
   TAKE (j0 - s.vs_inst_idx) (DROP s.vs_inst_idx l) ++
   EL j0 l :: DROP (SUC j0) l` by (irule drop_take_el_drop >> simp[]) >>
  pop_assum SUBST1_TAC >>
  irule pure_decode_run_assigns_revert >>
  simp[EVERY_EL, EL_TAKE, EL_DROP]
QED

(* ===== Variables cut down to the complement of a set ===== *)

Theorem eval_operand_drestrict[local]:
  (!v. oper = Var v ==> v NOTIN fresh) ==>
  eval_operand oper (s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh)) =
  eval_operand oper s
Proof
  Cases_on `oper` >> simp[eval_operand_def, lookup_var_def, FLOOKUP_DRESTRICT]
QED

Theorem update_var_drestrict[local]:
  v NOTIN fresh ==>
  update_var v w (s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh)) =
  (update_var v w s) with vs_vars :=
      DRESTRICT (update_var v w s).vs_vars (COMPL fresh)
Proof
  simp[update_var_def, GSYM fmap_EQ_THM, DRESTRICT_DEF, FDOM_FUPDATE,
       EXTENSION, FAPPLY_FUPDATE_THM] >>
  metis_tac[]
QED

(* ===== The ASSIGN step ===== *)

Theorem taint_agree_restricted_assign:
  taint_agree dyn D X tn s (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
  j.inst_operands = i.inst_operands /\ j.inst_outputs = i.inst_outputs /\
  (!v. MEM v i.inst_outputs ==> v NOTIN fresh) /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  step_inst_base i s = OK se /\ step_inst_base j t = OK te ==>
  taint_agree dyn D X (step_taint i s se tn) se
    (te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh))
Proof
  strip_tac >>
  `?t'. step_inst_base i (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) =
          OK t' /\
        taint_agree dyn D X (step_taint i s se tn) se t'` by
    (irule taint_agree_assign >> simp[]) >>
  `t' = te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh)`
    suffices_by (strip_tac >> gvs[]) >>
  qpat_x_assum `step_inst_base j t = _` mp_tac >>
  qpat_x_assum `step_inst_base i (t with vs_vars := _) = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  rename1 `i.inst_operands = [op1]` >>
  `eval_operand op1 (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) =
   eval_operand op1 t` by (irule eval_operand_drestrict >> simp[]) >>
  gvs[] >> irule update_var_drestrict >> simp[]
QED

(* ===== The RETURNDATACOPY step ===== *)

Theorem write_memory_with_expansion_vars[local]:
  write_memory_with_expansion off bytes (s with vs_vars := vars) =
  (write_memory_with_expansion off bytes s) with vs_vars := vars
Proof
  simp[write_memory_with_expansion_def]
QED

Theorem write_memory_with_expansion_frame[local]:
  (write_memory_with_expansion off bytes s).vs_vars = s.vs_vars /\
  (write_memory_with_expansion off bytes s).vs_current_bb = s.vs_current_bb /\
  (write_memory_with_expansion off bytes s).vs_inst_idx = s.vs_inst_idx /\
  !q. eval_operand q (write_memory_with_expansion off bytes s) =
      eval_operand q s
Proof
  simp[write_memory_with_expansion_def] >>
  Cases >> simp[eval_operand_def, lookup_var_def]
QED

Theorem taint_agree_restricted_returndatacopy:
  taint_agree dyn D X tn s (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  taint_ok fn tn i s /\
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [dst; src; sz] /\
  i.inst_outputs = [] /\
  j.inst_opcode = RETURNDATACOPY /\ j.inst_operands = i.inst_operands /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  step_inst_base i s = OK se /\ step_inst_base j t = OK te ==>
  taint_agree dyn D X (step_taint i s se tn) se
    (te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh)) /\
  se.vs_current_bb = s.vs_current_bb /\
  se.vs_inst_idx = s.vs_inst_idx /\ te.vs_inst_idx = t.vs_inst_idx /\
  (!q. eval_operand q se = eval_operand q s) /\
  ?a n. eval_operand dst s = SOME a /\ eval_operand sz s = SOME n /\
        !k. k < w2n n ==>
            read_byte (w2n a + k) se.vs_memory =
            read_byte (w2n a + k) te.vs_memory
Proof
  strip_tac >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)` >>
  `?t'. step_inst_base i tr = OK t' /\
        taint_agree dyn D X (step_taint i s se tn) se t'` by
    (irule taint_agree_source_copy_step >> simp[] >> metis_tac[]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op tr` by
    (rpt strip_tac >> irule taint_agree_operand_clean >>
     gvs[taint_ok_def] >> metis_tac[]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op tr = eval_operand op t` by
    (rpt strip_tac >> simp[Abbr `tr`] >> irule eval_operand_drestrict >>
     rpt strip_tac >> gvs[]) >>
  `s.vs_returndata = tr.vs_returndata` by
    (qpat_assum `taint_agree _ _ _ tn s tr`
       (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  `tr.vs_returndata = t.vs_returndata` by simp[Abbr `tr`] >>
  qpat_x_assum `step_inst_base j t = _` mp_tac >>
  qpat_x_assum `step_inst_base i tr = _` mp_tac >>
  qpat_x_assum `step_inst_base i s = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  gvs[Abbr `tr`, write_memory_with_expansion_vars,
      write_memory_with_expansion_frame] >>
  simp[read_byte_write_memory_with_expansion, LENGTH_TAKE_EQ]
QED

(* ===== Taint bookkeeping of the two steps ===== *)

Theorem step_taint_keeps_stores:
  ~MEM i.inst_opcode [SSTORE; TSTORE; ISTORE; CALL; DELEGATECALL; CREATE; CREATE2] ==>
  (step_taint i s se tn).t_stor = tn.t_stor /\
  (step_taint i s se tn).t_trans = tn.t_trans /\
  (step_taint i s se tn).t_imm = tn.t_imm
Proof
  simp[step_taint_def, adopt_reset_def, store_taint_def, imm_taint_def]
QED

Theorem var_below_no_output:
  (!v. v NOTIN fresh ==> op_taint tg (Var v) SUBSET op_taint tn (Var v)) /\
  i.inst_outputs = [] /\ j.inst_outputs = [] ==>
  !v. v NOTIN fresh ==>
      op_taint (step_taint j t te tg) (Var v) SUBSET
      op_taint (step_taint i s se tn) (Var v)
Proof
  rw[op_taint_def, step_taint_other_var]
QED

Theorem var_below_assign:
  (!v. v NOTIN fresh ==> op_taint tg (Var v) SUBSET op_taint tn (Var v)) /\
  i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
  j.inst_operands = i.inst_operands /\ j.inst_outputs = i.inst_outputs /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  step_inst_base i s = OK se /\ step_inst_base j t = OK te ==>
  !v. v NOTIN fresh ==>
      op_taint (step_taint j t te tg) (Var v) SUBSET
      op_taint (step_taint i s se tn) (Var v)
Proof
  strip_tac >>
  qpat_x_assum `step_inst_base j t = _` mp_tac >>
  qpat_x_assum `step_inst_base i s = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  rename1 `i.inst_operands = [op1]` >>
  `op_taint tg op1 SUBSET op_taint tn op1` by
    (Cases_on `op1` >> gvs[] >> simp[op_taint_def]) >>
  gvs[op_taint_def, step_taint_def, set_var_taint_def, out_taint_def,
      FLOOKUP_UPDATE] >>
  rw[] >> gvs[]
QED

(* ===== The resolved REVERT operands across an ASSIGN ===== *)

Theorem assign_step_base_resolve[local]:
  i.inst_opcode = ASSIGN /\ step_inst_base i s = OK se ==>
  se.vs_memory = s.vs_memory /\ se.vs_current_bb = s.vs_current_bb /\
  se.vs_inst_idx = s.vs_inst_idx /\
  !q. eval_operand q se = eval_operand (resolve_block_assigns [i] q) s
Proof
  strip_tac >> qpat_x_assum `step_inst_base i s = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >> gvs[update_var_def] >>
  Cases >> simp[resolve_block_assigns_def, eval_operand_def, lookup_var_def,
                FLOOKUP_UPDATE] >>
  rw[] >> gvs[eval_operand_def, lookup_var_def]
QED

Theorem revert_forward_window_shape:
  revert_forward_pair bb i0 j0 /\
  (!inst. MEM inst bb.bb_instructions ==> inst_wf inst) ==>
  j0 < LENGTH bb.bb_instructions /\
  (EL j0 bb.bb_instructions).inst_opcode = REVERT /\
  !m. i0 < m /\ m < j0 ==>
      (EL m bb.bb_instructions).inst_opcode = ASSIGN /\
      LENGTH (EL m bb.bb_instructions).inst_outputs = 1 /\
      LENGTH (EL m bb.bb_instructions).inst_operands = 1
Proof
  strip_tac >> fs[revert_forward_pair_def, get_instruction_def] >> gvs[] >>
  gen_tac >> strip_tac >>
  `m < LENGTH bb.bb_instructions` by decide_tac >>
  `(EL m bb.bb_instructions).inst_opcode = ASSIGN` by
    (first_x_assum (qspec_then `m` mp_tac) >> simp[]) >>
  `inst_wf (EL m bb.bb_instructions)` by
    (first_x_assum irule >> simp[EL_MEM]) >>
  pop_assum mp_tac >> simp[inst_wf_def]
QED

Theorem revert_forward_assign_step_eval:
  revert_forward_pair bb i0 j0 /\
  (!inst. MEM inst bb.bb_instructions ==> inst_wf inst) /\
  i0 < k /\ k < j0 /\ step_inst_base (EL k bb.bb_instructions) s = OK se ==>
  !q. eval_operand
        (resolve_block_assigns
           (REVERSE (TAKE (j0 - SUC k) (DROP (SUC k) bb.bb_instructions))) q) se =
      eval_operand
        (resolve_block_assigns
           (REVERSE (TAKE (j0 - k) (DROP k bb.bb_instructions))) q) s
Proof
  strip_tac >> drule_all revert_forward_window_shape >> strip_tac >>
  qabbrev_tac `l = bb.bb_instructions` >>
  `(EL k l).inst_opcode = ASSIGN` by simp[] >>
  drule_all assign_step_base_resolve >> strip_tac >>
  `TAKE (j0 - k) (DROP k l) = EL k l :: TAKE (j0 - SUC k) (DROP (SUC k) l)` by
    (`DROP k l = EL k l :: DROP (SUC k) l` by (irule DROP_CONS_EL >> simp[]) >>
     `j0 - k = SUC (j0 - SUC k)` by decide_tac >>
     ntac 2 (pop_assum SUBST1_TAC) >> simp[]) >>
  gen_tac >> pop_assum SUBST1_TAC >>
  `resolve_block_assigns
     (REVERSE (TAKE (j0 - SUC k) (DROP (SUC k) l)) ++ [EL k l]) q =
   resolve_block_assigns [EL k l]
     (resolve_block_assigns (REVERSE (TAKE (j0 - SUC k) (DROP (SUC k) l))) q)` by
    (irule resolve_block_assigns_copy_append >>
     simp[EVERY_REVERSE, EVERY_EL, EL_TAKE, EL_DROP]) >>
  simp[REVERSE_DEF]
QED

(* ===== The two steps, at their successor states ===== *)

Theorem rf_assign_step_state:
  taint_agree dyn D X tn s (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  (!v. v NOTIN fresh ==> op_taint tg (Var v) SUBSET op_taint tn (Var v)) /\
  tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans /\
  tg.t_imm SUBSET tn.t_imm /\
  i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
  j.inst_operands = i.inst_operands /\ j.inst_outputs = i.inst_outputs /\
  (!v. MEM v i.inst_outputs ==> v NOTIN fresh) /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  step_inst_base i s = OK se /\ step_inst_base j t = OK te ==>
  taint_agree dyn D X (step_taint i s se tn)
    (se with vs_inst_idx := SUC s.vs_inst_idx)
    ((te with vs_inst_idx := SUC t.vs_inst_idx) with vs_vars :=
       DRESTRICT (te with vs_inst_idx := SUC t.vs_inst_idx).vs_vars
         (COMPL fresh)) /\
  (!v. v NOTIN fresh ==>
       op_taint (step_taint j t te tg) (Var v) SUBSET
       op_taint (step_taint i s se tn) (Var v)) /\
  (step_taint j t te tg).t_stor SUBSET (step_taint i s se tn).t_stor /\
  (step_taint j t te tg).t_trans SUBSET (step_taint i s se tn).t_trans /\
  (step_taint j t te tg).t_imm SUBSET (step_taint i s se tn).t_imm /\
  se.vs_memory = s.vs_memory /\ te.vs_memory = t.vs_memory /\
  se.vs_current_bb = s.vs_current_bb
Proof
  strip_tac >>
  `s.vs_inst_idx = t.vs_inst_idx` by
    (qpat_assum `taint_agree _ _ _ tn s _`
       (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  mp_tac taint_agree_restricted_assign >> impl_tac >- simp[] >> strip_tac >>
  `taint_agree dyn D X (step_taint i s se tn)
     (se with vs_inst_idx := SUC t.vs_inst_idx)
     ((te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh)) with
      vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule taint_agree_inst_idx >> simp[]) >>
  mp_tac var_below_assign >> impl_tac >- simp[] >> strip_tac >>
  mp_tac assign_step_base_resolve >> impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `j`, `s` |-> `t`, `se` |-> `te`]
            assign_step_base_resolve) >>
  impl_tac >- simp[] >> strip_tac >>
  gvs[step_taint_keeps_stores]
QED

Theorem rf_copy_step_state:
  taint_agree dyn D X tn s (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  taint_ok fn tn i s /\
  (!v. v NOTIN fresh ==> op_taint tg (Var v) SUBSET op_taint tn (Var v)) /\
  tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans /\
  tg.t_imm SUBSET tn.t_imm /\
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [dst; src; sz] /\
  i.inst_outputs = [] /\
  j.inst_opcode = RETURNDATACOPY /\ j.inst_operands = i.inst_operands /\
  j.inst_outputs = [] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  step_inst_base i s = OK se /\ step_inst_base j t = OK te ==>
  taint_agree dyn D UNIV (step_taint i s se tn)
    (se with vs_inst_idx := SUC s.vs_inst_idx)
    ((te with vs_inst_idx := SUC t.vs_inst_idx) with vs_vars :=
       DRESTRICT (te with vs_inst_idx := SUC t.vs_inst_idx).vs_vars
         (COMPL fresh)) /\
  (!v. v NOTIN fresh ==>
       op_taint (step_taint j t te tg) (Var v) SUBSET
       op_taint (step_taint i s se tn) (Var v)) /\
  (step_taint j t te tg).t_stor SUBSET (step_taint i s se tn).t_stor /\
  (step_taint j t te tg).t_trans SUBSET (step_taint i s se tn).t_trans /\
  (step_taint j t te tg).t_imm SUBSET (step_taint i s se tn).t_imm /\
  se.vs_current_bb = s.vs_current_bb /\
  (!q. eval_operand q se = eval_operand q s) /\
  ?a n. eval_operand dst s = SOME a /\ eval_operand sz s = SOME n /\
        !k. k < w2n n ==>
            read_byte (w2n a + k) se.vs_memory =
            read_byte (w2n a + k) te.vs_memory
Proof
  strip_tac >>
  `s.vs_inst_idx = t.vs_inst_idx` by
    (qpat_assum `taint_agree _ _ _ tn s _`
       (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  mp_tac taint_agree_restricted_returndatacopy >> impl_tac >- simp[] >>
  strip_tac >>
  `taint_agree dyn D UNIV (step_taint i s se tn)
     (se with vs_inst_idx := SUC t.vs_inst_idx)
     ((te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh)) with
      vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule taint_agree_inst_idx >> irule taint_agree_hidden_mono >>
     qexists_tac `X` >> simp[]) >>
  mp_tac var_below_no_output >> impl_tac >- simp[] >> strip_tac >>
  gvs[step_taint_keeps_stores] >> metis_tac[]
QED
