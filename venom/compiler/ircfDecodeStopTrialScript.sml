Theory ircfDecodeStopTrial
Ancestors
  decodeAbortDefs venomEffects venomExecSemantics venomExecProps
  invokeCopyFwdCommonDefs ptrDiscipline words venomState venomInst venomWf
  finite_map pred_set list rich_list arithmetic

Triviality abort_rewrite_at:
  decode_abort_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  decode_abort_run
    (EL s.vs_inst_idx bb.bb_instructions ::
     DROP (SUC s.vs_inst_idx) bb.bb_instructions) s
Proof
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    metis_tac[DROP_LENGTH_TOO_LONG, NOT_LESS, cj 1 decode_abort_run_def] >>
  metis_tac[DROP_CONS_EL]
QED

Triviality decode_prefix_step:
  decode_prefix_opcode opc ==> ~is_terminator opc /\ opc <> INVOKE /\ opc <> PHI
Proof
  Cases_on `opc` >>
  simp[decode_prefix_opcode_def, write_effects_def, all_effects_def,
       is_terminator_def, is_pseudo_def]
QED

Triviality decode_fault_step:
  decode_fault_at inst s ==>
  step_inst k C inst s = Abort Revert_abort (revert_state (set_returndata [] s))
Proof
  rw[decode_fault_at_def, Once step_inst_def, step_inst_base_opcode_eqs] >> simp[]
QED

Triviality redirected_read_step:
  step_inst_base inst s = OK u /\
  (inst.inst_opcode = MLOAD \/ inst.inst_opcode = SHA3) /\
  ti = inst with inst_operands := operands /\
  LENGTH operands = LENGTH inst.inst_operands /\
  (!op. MEM op operands /\ ~MEM op inst.inst_operands ==> IS_SOME (eval_operand op s)) ==>
  ?out x y.
    inst.inst_outputs = [out] /\ ~operand_only_opcode inst.inst_opcode /\
    u = update_var out x s /\ step_inst_base ti s = OK (update_var out y s)
Proof
  strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs(),
      operand_only_opcode_def, LENGTH_EQ_NUM_compute] >>
  simp[step_inst_base_opcode_eqs, exec_read1_def] >>
  fs[optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED

Triviality decode_abort_next:
  decode_abort_run (inst::rest) s /\ ~decode_fault_at inst s /\ inst_wf inst /\
  (ti = inst \/
   (inst.inst_opcode = MLOAD \/ inst.inst_opcode = SHA3) /\
   (?operands. ti = inst with inst_operands := operands /\
     LENGTH operands = LENGTH inst.inst_operands /\
     !op. MEM op operands /\ ~MEM op inst.inst_operands ==>
          IS_SOME (eval_operand op s))) ==>
  ?t'. step_inst k C ti s = OK t' /\ ~is_terminator ti.inst_opcode /\
       FDOM s.vs_vars SUBSET FDOM t'.vs_vars /\
       decode_abort_run rest (t' with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  fs[Once decode_abort_run_def] >>
  rename1 `step_inst_base inst s = OK u` >>
  imp_res_tac decode_prefix_step >>
  imp_res_tac step_inst_base_fdom >>
  Cases_on `ti = inst`
  >- (gvs[Once step_inst_def, SUBSET_DEF] >>
      Cases_on `inst.inst_outputs = [] \/ operand_only_opcode inst.inst_opcode` >>
      gvs[] >>
      rename1 `inst.inst_outputs = [out]` >>
      `?v. FLOOKUP u.vs_vars out = SOME v` by
        (simp[FLOOKUP_DEF] >> metis_tac[IN_INSERT, IN_UNION]) >>
      `u.vs_vars |+ (out,v) = u.vs_vars` by
        (irule FUPDATE_ELIM >> fs[FLOOKUP_DEF, AllCaseEqs()]) >>
      first_x_assum (qspec_then `v` mp_tac) >>
      simp[update_var_def])
  >> `?out x y.
        inst.inst_outputs = [out] /\ ~operand_only_opcode inst.inst_opcode /\
        u = update_var out x s /\ step_inst_base ti s = OK (update_var out y s)` by
       (irule redirected_read_step >> metis_tac[]) >>
  qexists_tac `update_var out y s` >>
  gvs[Once step_inst_def, update_var_def, SUBSET_DEF, FUPDATE_EQ] >>
  metis_tac[]
QED

Definition decode_read_rewrite_def:
  decode_read_rewrite bb tb start bound <=>
    LENGTH tb.bb_instructions = LENGTH bb.bb_instructions /\
    !i. start <= i /\ i < LENGTH bb.bb_instructions /\
        decode_prefix_opcode (EL i bb.bb_instructions).inst_opcode /\
        (!j. start <= j /\ j < i ==>
             decode_prefix_opcode (EL j bb.bb_instructions).inst_opcode) ==>
        EL i tb.bb_instructions = EL i bb.bb_instructions \/
        (EL i bb.bb_instructions).inst_opcode IN {MLOAD; SHA3} /\
        (?ops. EL i tb.bb_instructions =
                 (EL i bb.bb_instructions) with inst_operands := ops /\
               LENGTH ops = LENGTH (EL i bb.bb_instructions).inst_operands /\
               !op. MEM op ops /\ ~MEM op (EL i bb.bb_instructions).inst_operands ==>
                    ?v. op = Var v /\ v IN bound)
End

Triviality decoded_forwarding_read:
  decode_prefix_opcode opc /\ is_mem_addr_position opc pos ==>
  opc IN {MLOAD; SHA3}
Proof
  Cases_on `opc` >>
  simp[decode_prefix_opcode_def, is_mem_addr_position_def, write_effects_def,
       all_effects_def, is_terminator_def]
QED

Triviality decode_prefix_not_mcopy:
  decode_prefix_opcode opc ==> opc <> MCOPY
Proof
  rw[decode_prefix_opcode_def] >> CCONTR_TAC >> gvs[write_effects_def]
QED

(* Forwarding may edit a read in the prefix, but its copy precedes the stop. *)
Theorem decode_read_rewrite_from_forwarding:
  LENGTH tb.bb_instructions = LENGTH bb.bb_instructions /\
  (!i. i < LENGTH bb.bb_instructions /\
       (EL i bb.bb_instructions).inst_opcode <> MCOPY ==>
       EL i tb.bb_instructions =
         (EL i bb.bb_instructions) with inst_operands := (EL i tb.bb_instructions).inst_operands /\
       LENGTH (EL i tb.bb_instructions).inst_operands =
       LENGTH (EL i bb.bb_instructions).inst_operands) /\
  (!i p. i < LENGTH bb.bb_instructions /\
         (EL i bb.bb_instructions).inst_opcode <> MCOPY /\
         p < LENGTH (EL i bb.bb_instructions).inst_operands /\
         EL p (EL i tb.bb_instructions).inst_operands <>
         EL p (EL i bb.bb_instructions).inst_operands ==>
         is_mem_addr_position (EL i bb.bb_instructions).inst_opcode p /\
         ?k v. k < i /\ (EL k bb.bb_instructions).inst_opcode = MCOPY /\
               EL p (EL i tb.bb_instructions).inst_operands = Var v /\
               (k < start ==> v IN bound)) ==>
  decode_read_rewrite bb tb start bound
Proof
  rw[decode_read_rewrite_def] >>
  qabbrev_tac `inst = EL i bb.bb_instructions` >>
  qabbrev_tac `ti = EL i tb.bb_instructions` >>
  `inst.inst_opcode <> MCOPY` by metis_tac[decode_prefix_not_mcopy] >>
  `ti = inst with inst_operands := ti.inst_operands /\
   LENGTH ti.inst_operands = LENGTH inst.inst_operands` by fs[Abbr `inst`, Abbr `ti`] >>
  Cases_on `ti = inst` >> simp[] >>
  `!p. p < LENGTH inst.inst_operands /\
        EL p ti.inst_operands <> EL p inst.inst_operands ==>
        is_mem_addr_position inst.inst_opcode p /\
        ?k v. k < i /\ (EL k bb.bb_instructions).inst_opcode = MCOPY /\
              EL p ti.inst_operands = Var v /\ (k < start ==> v IN bound)` by
    (rpt strip_tac >> qpat_x_assum `!i p. _ ==> _` (qspecl_then [`i`, `p`] mp_tac) >>
     fs[Abbr `inst`, Abbr `ti`]) >>
  `?p. p < LENGTH inst.inst_operands /\ EL p ti.inst_operands <> EL p inst.inst_operands` by
    (spose_not_then assume_tac >>
     `ti.inst_operands = inst.inst_operands` by
       (irule LIST_EQ >> fs[]) >>
     gvs[]) >>
  `is_mem_addr_position inst.inst_opcode p` by metis_tac[] >>
  drule_all decoded_forwarding_read >> simp[] >> disch_tac >>
  qexists_tac `ti.inst_operands` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `MEM op ti.inst_operands` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `op = EL p' ti.inst_operands` >>
  `EL p' ti.inst_operands <> EL p' inst.inst_operands` by metis_tac[EL_MEM] >>
  qpat_x_assum `!p. _ ==> is_mem_addr_position _ _ /\ _`
    (qspec_then `p'` mp_tac) >> simp[] >> strip_tac >>
  `k < start` by
    (spose_not_then assume_tac >>
     `decode_prefix_opcode (EL k bb.bb_instructions).inst_opcode` by metis_tac[NOT_LESS] >>
     metis_tac[decode_prefix_not_mcopy]) >>
  metis_tac[]
QED

Theorem decode_abort_exec_rewritten:
  decode_read_rewrite bb tb start bound /\ EVERY inst_wf bb.bb_instructions /\
  start <= s.vs_inst_idx /\ bound SUBSET FDOM s.vs_vars /\
  (!j. start <= j /\ j < s.vs_inst_idx ==>
       decode_prefix_opcode (EL j bb.bb_instructions).inst_opcode) /\
  decode_abort_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  ?t'. exec_block k C tb s = Abort Revert_abort t'
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >> gvs[decode_read_rewrite_def] >>
  drule abort_rewrite_at >> strip_tac >>
  qabbrev_tac `i = s.vs_inst_idx` >>
  qabbrev_tac `inst = EL i bb.bb_instructions` >>
  qabbrev_tac `ti = EL i tb.bb_instructions` >>
  `get_instruction tb i = SOME ti` by simp[get_instruction_def, Abbr `ti`] >>
  `inst_wf inst` by fs[EVERY_EL, Abbr `inst`] >>
  `decode_prefix_opcode inst.inst_opcode` by
    (fs[Once decode_abort_run_def, decode_fault_at_def] >>
     fs[decode_prefix_opcode_def, write_effects_def, empty_effects_def,
        is_terminator_def, is_alloca_op_def, is_raw_fmp_opcode_def, is_pseudo_def]) >>
  Q.SUBGOAL_THEN `ti = inst \/ inst.inst_opcode IN {MLOAD; SHA3} /\
       (?ops. ti = inst with inst_operands := ops /\
              LENGTH ops = LENGTH inst.inst_operands /\
              !op. MEM op ops /\ ~MEM op inst.inst_operands ==>
                   ?v. op = Var v /\ v IN bound)` assume_tac
  >-
    (simp[Abbr `ti`, Abbr `inst`] >>
     qpat_x_assum `!n. _ ==> _ \/ _` (qspec_then `i` mp_tac) >> fs[]) >>
  Cases_on `decode_fault_at inst s`
  >- (`ti = inst` by gvs[decode_fault_at_def] >>
      gvs[] >> drule decode_fault_step >>
      simp[Once exec_block_def]) >>
  `?t'. step_inst k C ti s = OK t' /\ ~is_terminator ti.inst_opcode /\
       FDOM s.vs_vars SUBSET FDOM t'.vs_vars /\
       decode_abort_run (DROP (SUC i) bb.bb_instructions)
          (t' with vs_inst_idx := SUC i)` by
    (simp[Abbr `i`] >> irule decode_abort_next >> qexists_tac `inst` >> simp[] >>
     qpat_x_assum `ti = inst \/ _` strip_assume_tac >> simp[] >>
     disj2_tac >> rename1 `ti = inst with inst_operands := ops` >>
     conj_tac >- fs[] >>
     qexists_tac `ops` >> simp[] >> rpt strip_tac >>
     `?v. op = Var v /\ v IN FDOM s.vs_vars` by metis_tac[SUBSET_DEF] >>
     gvs[eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
  simp[Once exec_block_def] >>
  first_x_assum irule >> simp[] >>
  conj_tac >-
    (rpt strip_tac >> Cases_on `j = i`
     >- gvs[Abbr `inst`] >>
     `j < i` by decide_tac >> metis_tac[]) >>
  metis_tac[SUBSET_TRANS]
QED

Theorem decode_stop_identity_run:
  decode_stop G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!v. op_taint tn (Var v) = {} ==> lookup_var v t = lookup_var v s) /\
  FDOM t.vs_vars = FDOM s.vs_vars /\
  t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
  t.vs_data_section = s.vs_data_section ==>
  decode_abort_run (DROP s.vs_inst_idx bb.bb_instructions) t
Proof
  rw[decode_stop_def, decode_prefix_reloc_ok_def] >>
  qabbrev_tac `identity = \v. case FLOOKUP G v of NONE => 0 | SOME (b,sz) => b` >>
  `!v b sz. FLOOKUP G v = SOME (b,sz) ==> identity v = b` by simp[Abbr `identity`] >>
  `!v w. reloc_var_val G identity v w = w` by
    (rpt gen_tac >> Cases_on `FLOOKUP G v` >> simp[reloc_var_val_def] >>
     rename1 `FLOOKUP G v = SOME site` >> Cases_on `site` >>
     gvs[Abbr `identity`, WORD_ADD_SUB]) >>
  `!v. OPTION_MAP (reloc_var_val G identity v) (lookup_var v s) = lookup_var v s` by
    (gen_tac >> Cases_on `lookup_var v s` >> simp[]) >>
  `!v. IS_SOME (lookup_var v s) = IS_SOME (lookup_var v t)` by
    (gen_tac >> Cases_on `v IN FDOM s.vs_vars` >> simp[lookup_var_def, FLOOKUP_DEF]) >>
  qpat_x_assum `!reloc u. _ ==> decode_abort_run _ _` (qspecl_then
    [`identity`, `t`] mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> `identity v = b` by metis_tac[] >> simp[ADD_COMM]) >>
  gvs[]
QED

Theorem ircf_decode_stop_block_abort:
  decode_stop G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  EVERY inst_wf bb.bb_instructions /\
  decode_read_rewrite bb tb s.vs_inst_idx (FDOM t.vs_vars) /\
  t.vs_inst_idx = s.vs_inst_idx /\
  (!v. op_taint tn (Var v) = {} ==> lookup_var v t = lookup_var v s) /\
  FDOM t.vs_vars = FDOM s.vs_vars /\
  t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
  t.vs_data_section = s.vs_data_section ==>
  ?u v. exec_block k C bb s = Abort Revert_abort u /\
        exec_block m C' tb t = Abort Revert_abort v
Proof
  strip_tac >>
  `decode_abort_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
    fs[decode_stop_def, in_decode_abort_prefix_def] >>
  imp_res_tac decode_stop_identity_run >>
  `?u. exec_block k C bb s = Abort Revert_abort u` by
    (irule decode_abort_exec_rewritten >>
     qexistsl_tac [`bb`, `{}`, `s.vs_inst_idx`] >>
     simp[decode_read_rewrite_def]) >>
  `?v. exec_block m C' tb t = Abort Revert_abort v` by
    (irule decode_abort_exec_rewritten >>
     qexistsl_tac [`bb`, `FDOM t.vs_vars`, `t.vs_inst_idx`] >> fs[]) >>
  metis_tac[]
QED
