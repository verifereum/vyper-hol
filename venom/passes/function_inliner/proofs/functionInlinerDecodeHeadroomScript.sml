Theory functionInlinerDecodeHeadroom
Ancestors
  decodeAbortDefs dallocaBounds venomLayout venomInst venomState
  words arithmetic list rich_list finite_map pred_set
  readWindowTransport passSharedTransfer stateEquiv stateFrame venomWf ptrDiscipline functionInlinerContract venomExecProofs

Definition inl_decode_span_room_def:
  inl_decode_span_room b c z <=>
    (c = b \/ c + z < dimword (:256)) /\
    (b + z < 2 ** 254 ==> c + z < 2 ** 254)
End

Theorem inl_decode_span_room_pullback:
  inl_decode_span_room b c z /\ inl_decode_span_room c r z ==>
  inl_decode_span_room b r z
Proof
  simp_tac bool_ss [inl_decode_span_room_def] >> metis_tac[]
QED

Theorem inl_decode_span_room_small:
  c + z < 2 ** 254 ==> inl_decode_span_room b c z
Proof
  simp[inl_decode_span_room_def, dimword_def] >> decide_tac
QED

Theorem inl_decode_span_pullback_iff:
  (!r.
    (r = c \/ r + z < dimword (:256)) /\
    (c + z < 2 ** 254 ==> r + z < 2 ** 254) ==>
    (r = b \/ r + z < dimword (:256)) /\
    (b + z < 2 ** 254 ==> r + z < 2 ** 254)) <=>
  (c = b \/ c + z < dimword (:256)) /\
  (b + z < 2 ** 254 ==> c + z < 2 ** 254)
Proof
  eq_tac >> strip_tac
  >- (first_x_assum (qspec_then `c` mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem inl_decode_effect_barrier[local]:
  !xs s.
    EVERY (\i. i.inst_opcode <> ASSERT) xs /\
    ~pure_decode_opcode effect.inst_opcode /\ effect.inst_opcode <> ASSERT ==>
    ~pure_decode_run (xs ++ effect::ys) s
Proof
  Induct >> simp[pure_decode_run_def, decode_fault_at_def] >> metis_tac[]
QED

Theorem inl_decode_no_stop_before_effect:
  DROP s.vs_inst_idx bb.bb_instructions = xs ++ effect::ys /\
  EVERY (\i. ~MEM i.inst_opcode [ASSERT; MLOAD; ILOAD; SHA3]) xs /\
  MEM effect.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
  ~decode_abort_prefix_at bb s
Proof
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[] >> decide_tac) >>
  `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by
    (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``HD : instruction list -> instruction``) >>
     `HD (DROP s.vs_inst_idx bb.bb_instructions) =
       EL s.vs_inst_idx bb.bb_instructions` by
       metis_tac[HD_DROP] >>
     Cases_on `xs` >> simp[] >> fs[] >> metis_tac[]) >>
  simp[decode_abort_prefix_at_def] >>
  irule inl_decode_effect_barrier >>
  fs[EVERY_MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]
QED

Theorem inl_decode_no_stop_through_effect:
  DROP start bb.bb_instructions = xs ++ effect::ys /\
  s.vs_inst_idx = skipped + start /\ skipped <= LENGTH xs /\
  EVERY (\i. ~MEM i.inst_opcode [ASSERT; MLOAD; ILOAD; SHA3]) xs /\
  MEM effect.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
  ~decode_abort_prefix_at bb s
Proof
  strip_tac >>
  irule inl_decode_no_stop_before_effect >>
  qexistsl_tac [`effect`, `DROP skipped xs`, `ys`] >>
  simp[GSYM DROP_DROP_T, DROP_APPEND1, EVERY_DROP]
QED

Theorem inl_extend_scratch_ceil32_bound:
  len < 2 ** 64 /\ stride < 2 ** 64 ==>
  venomLayout$ceil32 (32 + len * stride) <= 2 ** 128
Proof
  strip_tac >>
  `len * stride <= (2 ** 64 - 1) * (2 ** 64 - 1)` by
    (irule LESS_MONO_MULT2 >> decide_tac) >>
  `32 + len * stride <= 2 ** 128` by
    (irule LESS_EQ_TRANS >>
     qexists_tac `32 + (2 ** 64 - 1) * (2 ** 64 - 1)` >>
     simp[EVAL ``32 + (2 ** 64 - 1) * (2 ** 64 - 1) <= 2 ** 128``]) >>
  `32 * (2 ** 123) = 2 ** 128:num` by
    (once_rewrite_tac [GSYM (DECIDE ``5 + 123 = 128:num``)] >>
     simp[EXP_ADD, EVAL ``2 ** 5:num``]) >>
  mp_tac (Q.INST [`k` |-> `2 ** 123`, `n` |-> `32 + len * stride`]
    dallocaBoundsTheory.ceil32_le_multiple) >>
  fs[] >> disch_then ACCEPT_TAC
QED

Theorem inl_decode_completed_and_extend_room:
  (seed:num) + 2 ** 129 < 2 ** 254 /\
  completed <= seed + 2 ** 128 /\ scratch <= 2 ** 128 /\
  endpoint <= completed + scratch ==>
  endpoint < 2 ** 254
Proof
  simp[] >> decide_tac
QED

Definition inl_decode_no_stale_reads_def:
  (inl_decode_no_stale_reads discarded [] <=> T) /\
  (inl_decode_no_stale_reads discarded (inst::rest) <=>
    (pure_decode_opcode inst.inst_opcode \/
     MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT] ==>
     (!v. MEM (Var v) inst.inst_operands ==> v NOTIN discarded) /\
     inl_decode_no_stale_reads (discarded DIFF set inst.inst_outputs) rest))
End

Triviality inl_decode_step_outputs:
  (pure_decode_opcode inst.inst_opcode \/ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]) ==>
  is_effect_free_op inst.inst_opcode /\ inst.inst_opcode <> NOP /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> PARAM /\
  inst.inst_opcode <> FMP_PARAM /\ inst.inst_opcode <> GETFMP /\
  inst.inst_opcode <> INITIAL_FMP /\ inst.inst_opcode <> RETPC_PARAM
Proof
  Cases_on `inst.inst_opcode` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, is_effect_free_op_def]
QED

Triviality inl_decode_equiv_advance:
  execution_equiv discarded s t ==>
  execution_equiv discarded (s with vs_inst_idx := i) (t with vs_inst_idx := j)
Proof
  simp[execution_equiv_def, execution_frame_def, lookup_var_def]
QED

Triviality inl_decode_equiv_write:
  execution_equiv discarded s t ==>
  execution_equiv (discarded DELETE out) (update_var out w s) (update_var out w t)
Proof
  simp[execution_equiv_def, execution_frame_def, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE] >> metis_tac[]
QED

Triviality inl_decode_step_shrinks:
  (pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  inst_wf inst /\ execution_equiv discarded s t /\
  (!v. MEM (Var v) inst.inst_operands ==> v NOTIN discarded) /\
  step_inst_base inst s = OK s' ==>
  ?t'. step_inst_base inst t = OK t' /\
    execution_equiv (discarded DIFF set inst.inst_outputs) s' t'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `?t'. step_inst_base inst t = OK t' /\ execution_equiv discarded s' t'` by
    (irule read_window_step_execution_equiv >> simp[] >> qexists_tac `s` >> simp[]) >>
  pop_assum strip_assume_tac >>
  qexists_tac `t'` >> asm_rewrite_tac[] >>
  Cases_on `inst.inst_opcode = ASSERT`
  >- (fs[inst_wf_def, LENGTH_NIL] >> gvs[]) >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    (Cases >> simp[eval_operand_def] >>
     fs[execution_equiv_def, execution_frame_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`inst` |-> `inst`] inl_decode_step_outputs) >>
  impl_tac >- fs[] >> strip_tac >>
  `!v. MEM v inst.inst_outputs ==> lookup_var v s' = lookup_var v t'` by
    (mp_tac (Q.SPECL [`inst`,`s`,`t`,`s'`,`t'`] step_inst_base_effect_free_output_determined_vars) >>
     fs[execution_equiv_def, execution_frame_def]) >>
  fs[execution_equiv_def] >> metis_tac[]
QED

Theorem inl_pure_decode_run_equiv_redefined:
  !code discarded s t.
    pure_decode_run code s /\ execution_equiv discarded s t /\
    EVERY inst_wf code /\ inl_decode_no_stale_reads discarded code ==>
    pure_decode_run code t
Proof
  Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `pure_decode_run (inst::code) s` >>
  qpat_x_assum `pure_decode_run (_::_) _`
    (DISJ_CASES_TAC o ONCE_REWRITE_RULE [pure_decode_run_def])
  >- (fs[decode_fault_at_def, inl_decode_no_stale_reads_def] >>
      `eval_operand c s = eval_operand c t` by
        (Cases_on `c` >> gvs[eval_operand_def, execution_equiv_def] >>
         metis_tac[]) >>
      once_rewrite_tac[pure_decode_run_def] >> disj1_tac >>
      gvs[decode_fault_at_def]) >>
  fs[inl_decode_no_stale_reads_def] >>
  `?u. step_inst_base inst t = OK u /\
    execution_equiv (discarded DIFF set inst.inst_outputs) s' u` by
    (irule inl_decode_step_shrinks >> fs[] >> qexists_tac `s` >> fs[]) >>
  once_rewrite_tac[pure_decode_run_def] >> disj2_tac >> simp[] >>
  first_x_assum irule >>
  metis_tac[inl_decode_equiv_advance]
QED

Triviality inl_decode_no_stale_reads_take:
  !xs discarded n. inl_decode_no_stale_reads discarded xs ==>
  inl_decode_no_stale_reads discarded (TAKE n xs)
Proof
  Induct >> simp[inl_decode_no_stale_reads_def] >>
  gen_tac >> gen_tac >> Cases_on `n` >>
  simp[inl_decode_no_stale_reads_def] >> metis_tac[]
QED

Definition inl_decode_prefix_test_def:
  inl_decode_prefix_test bb k (s:venom_state) <=>
    if k < LENGTH bb.bb_instructions /\
       MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
    then
      ?m s' out.
        read_window_anchored bb.bb_instructions k m /\
        step_inst_base (EL k bb.bb_instructions) s = OK s' /\
        (EL k bb.bb_instructions).inst_outputs = [out] /\
        !v. pure_decode_run
              (TAKE (m - k) (DROP (SUC k) bb.bb_instructions))
              (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)
    else pure_decode_run (DROP k bb.bb_instructions) s
End

Theorem inl_decode_prefix_test_equiv_redefined:
  inl_decode_prefix_test bb k s /\
  execution_equiv discarded s t /\
  EVERY inst_wf bb.bb_instructions /\
  inl_decode_no_stale_reads discarded (DROP k bb.bb_instructions) ==>
  inl_decode_prefix_test bb k t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `k < LENGTH bb.bb_instructions /\
    MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (qpat_x_assum `inl_decode_prefix_test _ _ s` mp_tac >>
      qpat_assum `_ < LENGTH _ /\ MEM _ _` (fn th =>
        simp_tac bool_ss [inl_decode_prefix_test_def, th]) >>
      strip_tac >>
      qabbrev_tac `inst = EL k bb.bb_instructions` >>
      qabbrev_tac `code = DROP (SUC k) bb.bb_instructions` >>
      `DROP k bb.bb_instructions = inst::code` by
        (simp[Abbr `inst`, Abbr `code`, ADD1, DROP_EL_CONS]) >>
      `inst_wf inst` by (fs[EVERY_EL, Abbr `inst`]) >>
      qpat_x_assum `inl_decode_no_stale_reads _ (DROP _ _)` mp_tac >>
      simp[inl_decode_no_stale_reads_def] >> strip_tac >>
      `?t'. step_inst_base inst t = OK t' /\
        execution_equiv discarded s' t'` by
        (irule read_window_step_execution_equiv >> fs[] >> metis_tac[]) >>
      qexistsl_tac [`m`, `t'`] >>
      asm_rewrite_tac[] >> gen_tac >>
      irule inl_pure_decode_run_equiv_redefined >> conj_tac
      >- fs[Abbr `code`, EVERY_TAKE, EVERY_DROP] >>
      qexistsl_tac [`discarded DELETE out`,
        `update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx`] >>
      simp[] >> conj_tac
      >- (irule inl_decode_no_stale_reads_take >>
          fs[DELETE_DEF] >> metis_tac[])
      >- (irule inl_decode_equiv_advance >> irule inl_decode_equiv_write >>
          fs[])) >>
  qpat_x_assum `inl_decode_prefix_test _ _ s` mp_tac >>
  qpat_assum `~(_ < LENGTH _ /\ MEM _ _)` (fn th =>
    simp_tac bool_ss [inl_decode_prefix_test_def, th]) >>
  strip_tac >>
  irule inl_pure_decode_run_equiv_redefined >> simp[EVERY_DROP] >>
  qexistsl_tac [`discarded`, `s`] >> simp[]
QED

Theorem inl_decode_reloc_extend:
  (!v b z. live v /\ FLOOKUP (G : string |-> num # num) v = SOME (b,z) ==>
    ((r : string -> num) v = b \/ r v + z < dimword (:256)) /\
    (b + z < 2 ** 254 ==> r v + z < 2 ** 254)) /\
  (!u v b z. live u /\ live v /\ FLOOKUP G u = SOME (b,z) /\
    FLOOKUP G v = SOME (b,z) /\ 0 < z ==> r u = r v) ==>
  ?src.
    (!v b z. FLOOKUP G v = SOME (b,z) ==>
      (src v = b \/ src v + z < dimword (:256)) /\
      (b + z < 2 ** 254 ==> src v + z < 2 ** 254)) /\
    (!u v b z. FLOOKUP G u = SOME (b,z) /\
      FLOOKUP G v = SOME (b,z) /\ 0 < z ==> src u = src v) /\
    (!v b z. live v /\ FLOOKUP G v = SOME (b,z) ==> src v = r v)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!b z. ?c. (c = b \/ c + z < dimword (:256)) /\
      (b + z < 2 ** 254 ==> c + z < 2 ** 254) /\
      (!v. 0 < z /\ live v /\ FLOOKUP G v = SOME (b,z) ==> c = r v)` by
    (rpt gen_tac >>
     Cases_on `?v. 0 < z /\ live v /\ FLOOKUP G v = SOME (b,z)`
     >- (pop_assum (qx_choose_then `u` strip_assume_tac) >>
         qexists_tac `r u` >> metis_tac[]) >>
     qexists_tac `b` >> metis_tac[]) >>
  pop_assum (qx_choose_then `choose` assume_tac o CONV_RULE SKOLEM_CONV) >>
  qexists_tac `\v. case FLOOKUP G v of
    NONE => 0
  | SOME (b,z) => if z = 0 then if live v then r v else b else choose b z` >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> asm_rewrite_tac[] >>
      Cases_on `z = 0`
      >- (Cases_on `live v` >> simp[] >>
          qpat_assum `!v b z. live v /\ _ ==> _`
            (qspecl_then [`v`, `b`, `0`] mp_tac) >> fs[]) >>
      qpat_assum `!b z. (choose b z = b \/ _) /\ _`
        (qspecl_then [`b`, `z`] mp_tac) >> strip_tac >> fs[] >> decide_tac) >>
  conj_tac
  >- (rpt strip_tac >> fs[arithmeticTheory.NOT_ZERO_LT_ZERO]) >>
  rpt gen_tac >> strip_tac >> Cases_on `z = 0` >> simp[] >>
  `0 < z` by decide_tac >> metis_tac[]
QED

Definition inl_decode_project_state_def:
  inl_decode_project_state discarded s =
    s with vs_vars := DRESTRICT s.vs_vars (COMPL discarded)
End

Theorem inl_decode_abort_prefix_project:
  decode_abort_prefix_at bb s /\ EVERY inst_wf bb.bb_instructions /\
  inl_decode_no_stale_reads discarded (DROP s.vs_inst_idx bb.bb_instructions) ==>
  decode_abort_prefix_at bb (inl_decode_project_state discarded s)
Proof
  `decode_abort_prefix_at bb s' <=> inl_decode_prefix_test bb s'.vs_inst_idx s'` by
    simp[decode_abort_prefix_at_def, inl_decode_prefix_test_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp[inl_decode_project_state_def, decode_abort_prefix_at_def,
       GSYM inl_decode_prefix_test_def] >>
  irule inl_decode_prefix_test_equiv_redefined >> simp[] >>
  qexistsl_tac [`discarded`, `s`] >>
  simp[execution_equiv_def, lookup_var_def, FLOOKUP_DRESTRICT] >>
  fs[decode_abort_prefix_at_def, inl_decode_prefix_test_def]
QED

Definition inl_decode_complete_def:
  inl_decode_complete discarded G r s t =
    t with vs_vars := FUNION (DRESTRICT t.vs_vars (COMPL discarded))
      (FUN_FMAP (\v. reloc_var_val G r v (s.vs_vars ' v))
         (FDOM s.vs_vars INTER discarded))
End

Triviality lookup_var_inl_decode_complete:
  lookup_var v (inl_decode_complete discarded G r s t) =
    if v IN discarded then OPTION_MAP (reloc_var_val G r v) (lookup_var v s)
    else lookup_var v t
Proof
  Cases_on `v IN discarded` >>
  simp[inl_decode_complete_def, lookup_var_def, FLOOKUP_FUNION,
       FLOOKUP_DRESTRICT, FLOOKUP_FUN_FMAP] >>
  simp[FLOOKUP_DEF, COND_RAND, COND_RATOR]
QED

Theorem inl_decode_prefix_reloc_project:
  decode_prefix_reloc_ok G tn fn s /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    EVERY inst_wf bb.bb_instructions /\
    inl_decode_no_stale_reads discarded (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  decode_prefix_reloc_ok (DRESTRICT G (COMPL discarded))
    (tn with t_var := DRESTRICT tn.t_var (COMPL discarded)) fn
    (inl_decode_project_state discarded s)
Proof
  simp_tac bool_ss [decode_prefix_reloc_ok_def, inl_decode_project_state_def] >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `bb` strip_assume_tac) assume_tac) >>
  qexists_tac `bb` >> simp[] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `t.vs_labels = s.vs_labels` >>
  mp_tac (Q.INST [`live` |-> `\v. v NOTIN discarded`, `r` |-> `reloc`]
    inl_decode_reloc_extend) >>
  impl_tac
  >- (fs[FLOOKUP_DRESTRICT, COND_RAND] >> metis_tac[]) >>
  disch_then (qx_choose_then `src` strip_assume_tac) >>
  qabbrev_tac `u = inl_decode_complete discarded G src s t` >>
  `!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
       lookup_var v u = OPTION_MAP (reloc_var_val G src v) (lookup_var v s)` by
    (rpt gen_tac >> strip_tac >> Cases_on `v IN discarded` >>
     simp[Abbr `u`, lookup_var_inl_decode_complete] >>
     `op_taint (tn with t_var := DRESTRICT tn.t_var (COMPL discarded)) (Var v) = {}` by
       fs[op_taint_def, FLOOKUP_DRESTRICT] >>
     qpat_assum `!v. ~retpc_var fn v /\ op_taint (_ with t_var := _) _ = {} ==> _`
       (qspec_then `v` mp_tac) >> simp[lookup_var_def, FLOOKUP_DRESTRICT] >>
     Cases_on `FLOOKUP s.vs_vars v` >> Cases_on `FLOOKUP G v` >> simp[reloc_var_val_def, FLOOKUP_DRESTRICT] >>
     rename1 `FLOOKUP G v = SOME span` >> PairCases_on `span` >>
     `src v = reloc v` by metis_tac[] >> simp[]) >>
  `!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v u)` by
    (rpt gen_tac >> strip_tac >> Cases_on `v IN discarded` >>
     simp[Abbr `u`, lookup_var_inl_decode_complete]
     >- (Cases_on `lookup_var v s` >> fs[]) >>
     qpat_assum `!v. ~retpc_var fn v /\ IS_SOME (lookup_var v (_ with vs_vars := _)) ==> _`
       (qspec_then `v` mp_tac) >> fs[lookup_var_def, FLOOKUP_DRESTRICT]) >>
  `inl_decode_prefix_test bb s.vs_inst_idx u` by
    (qpat_assum `!reloc t. _ ==> _`
       (qspecl_then [`src`, `u`] mp_tac) >>
     simp[inl_decode_prefix_test_def] >>
     simp[Abbr `u`, inl_decode_complete_def]) >>
  `execution_equiv discarded u t` by
    (simp[execution_equiv_def] >>
     simp[Abbr `u`, lookup_var_inl_decode_complete, inl_decode_complete_def]) >>
  `inl_decode_prefix_test bb s.vs_inst_idx t` suffices_by
    simp[inl_decode_prefix_test_def] >>
  irule inl_decode_prefix_test_equiv_redefined >> simp[] >>
  qexistsl_tac [`discarded`, `u`] >> simp[]
QED

Theorem inl_cut_safe_decode_stop_project:
  cut_safe_decode_stop G tn fn s /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    EVERY inst_wf bb.bb_instructions /\
    inl_decode_no_stale_reads discarded (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  cut_safe_decode_stop (DRESTRICT G (COMPL discarded))
    (tn with t_var := DRESTRICT tn.t_var (COMPL discarded)) fn
    (inl_decode_project_state discarded s)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `cut_safe_decode_stop _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [cut_safe_decode_stop_def, decode_stop_def]) >>
  simp_tac bool_ss [cut_safe_decode_stop_def, decode_stop_def] >>
  conj_tac
  >- (conj_tac
      >- (fs[in_decode_abort_prefix_def] >>
          qexists_tac `bb` >> conj_tac
          >- simp[inl_decode_project_state_def] >>
          irule inl_decode_abort_prefix_project >> simp[]) >>
      conj_tac
      >- (irule inl_decode_prefix_reloc_project >> simp[]) >>
      simp[inl_decode_project_state_def]) >>
  simp[LET_THM, inl_decode_project_state_def] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `cut_bb = bb with bb_instructions := DROP (c + 1) bb.bb_instructions` >>
  qabbrev_tac `cut_s = s with vs_inst_idx := s.vs_inst_idx - (c + 1)` >>
  `decode_abort_prefix_at cut_bb cut_s /\
   decode_prefix_reloc_ok G tn (fn with fn_blocks := cut_bb::fn.fn_blocks) cut_s` by
    (qpat_assum `!bb c. _ ==> _` (qspecl_then [`bb`, `c`] mp_tac) >>
     impl_tac >- simp[] >>
     simp_tac bool_ss [LET_THM, Abbr `cut_s`, Abbr `cut_bb`]) >>
  `cut_bb.bb_label = cut_s.vs_current_bb` by
    (fs[Abbr `cut_bb`, Abbr `cut_s`] >> metis_tac[lookup_block_label]) >>
  `EVERY inst_wf cut_bb.bb_instructions /\
   inl_decode_no_stale_reads discarded (DROP cut_s.vs_inst_idx cut_bb.bb_instructions)` by
    (`s.vs_inst_idx - (c + 1) + (c + 1) = s.vs_inst_idx` by decide_tac >>
     simp[Abbr `cut_s`, Abbr `cut_bb`, DROP_DROP_T, EVERY_DROP] >>
     metis_tac[]) >>
  `(cut_s with vs_vars := DRESTRICT s.vs_vars (COMPL discarded)) =
   inl_decode_project_state discarded cut_s` by
    simp[inl_decode_project_state_def, Abbr `cut_s`] >>
  asm_rewrite_tac[] >> conj_tac
  >- (irule inl_decode_abort_prefix_project >> simp[]) >>
  irule inl_decode_prefix_reloc_project >> simp[] >>
  simp[lookup_block_def, FIND_thm]
QED
