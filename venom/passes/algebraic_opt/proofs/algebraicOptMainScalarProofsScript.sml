Theory algebraicOptMainScalarProofs
Ancestors
  list algebraicOptComposeProofs algebraicOptDemandProofs
  algebraicOptChainAvailabilityProofs algebraicOptChainObservationProofs
  algebraicOptDefs algebraicOptShapeProofs venomWf venomInst venomState
  venomExecSemantics algebraicOptRelationProofs passSharedDefs

Theorem ao_source_resolved_operand_exact:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ trace <> [] /\
  ao_source_trace ctx fn trace /\ LAST trace = (h,F,s) /\
  (!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
    lookup_var x (SND (SND (HD trace))) = NONE) /\
  MEM inst (fn_insts fn) /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ inst.inst_opcode <> PHI /\
  ~is_truthy_inst inst.inst_opcode /\ inst.inst_opcode <> ISZERO /\
  MEM a inst.inst_operands /\ eval_operand a s = SOME w /\
  ao_main_observations fn V s r /\ s.vs_labels = r.vs_labels /\
  (!i x. MEM i (fn_insts fn) /\
     (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) ==>
  eval_operand (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn)
                inst.inst_opcode a) r = SOME w
Proof
  strip_tac >>
  `eval_operand a s = eval_operand a r` by
    (irule ao_nontruthy_operand_exact_read >> simp[] >> metis_tac[]) >>
  Cases_on `a`
  >- gvs[ao_resolve_iszero_op_def]
  >- (gvs[eval_operand_def] >>
      Cases_on `ALOOKUP (ao_compute_fn_iszero_targets fn) s'`
      >- simp[ao_resolve_iszero_op_def, eval_operand_def] >>
      rename1 `ALOOKUP (ao_compute_fn_iszero_targets fn) v = SOME chn` >>
      `def_available_at fn bb (SOME inst) v` by
        (gvs[wf_ssa_def, def_dominates_uses_def] >>
         `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
         `MEM inst bb.bb_instructions` by
           (gvs[get_instruction_def, AllCaseEqs()] >> metis_tac[MEM_EL]) >>
         metis_tac[]) >>
      `eval_operand (Var v) s = SOME w` by simp[eval_operand_def] >>
      `1 < LENGTH chn /\ LAST chn = Var v /\ ao_chain_edges (fn_insts fn) chn /\
       ?ws. LENGTH ws = LENGTH chn /\ ao_word_chain ws /\ LAST ws = w /\
         (!j. j < LENGTH chn ==> eval_operand (EL j chn) s = SOME (EL j ws))` by
        (irule ao_source_computed_chain_values >> simp[] >>
         conj_tac >- (qexistsl [`ctx`, `h`, `trace`] >> asm_rewrite_tac[]) >>
         qexists_tac `SOME inst` >> simp[]) >>
      `inst.inst_opcode <> JNZ /\ inst.inst_opcode <> ASSERT /\
       inst.inst_opcode <> ASSERT_UNREACHABLE` by
        gvs[is_truthy_inst_def] >>
      drule_all ao_main_resolve_chain_exact >> simp[eval_operand_def]) >>
  gvs[ao_resolve_iszero_op_def]
QED

Theorem ao_source_resolved_scalar_step:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ trace <> [] /\
  ao_source_trace ctx fn trace /\ LAST trace = (h,F,s) /\
  (!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
    lookup_var x (SND (SND (HD trace))) = NONE) /\
  MEM inst (fn_insts fn) /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  MEM inst.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT] /\
  step_inst_base inst s = OK t /\
  ao_main_observations fn V s r /\ s.vs_labels = r.vs_labels /\
  (!i x. MEM i (fn_insts fn) /\
     (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) ==>
  ?x v. inst.inst_outputs = [x] /\ t = update_var x v s /\
    step_inst_base (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) inst) r =
      OK (update_var x v r)
Proof
  strip_tac >>
  `inst.inst_opcode <> PHI /\ ~is_truthy_inst inst.inst_opcode /\
   inst.inst_opcode <> ISZERO` by gvs[MEM, is_truthy_inst_def] >>
  `!a w. MEM a inst.inst_operands /\ eval_operand a s = SOME w ==>
     eval_operand (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn)
                    inst.inst_opcode a) r = SOME w` by
    (rpt strip_tac >> irule ao_source_resolved_operand_exact >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  qpat_x_assum `MEM inst.inst_opcode _` mp_tac >>
  pure_rewrite_tac[MEM] >> strip_tac >>
  gvs[ao_resolve_iszero_inst_def, step_inst_base_opcode_eqs] >>
  gvs[exec_pure2_def, AllCaseEqs()] >>
  qpat_assum `!a w. _ ==> eval_operand (_ a) r = SOME w`
    (qspec_then `op1` assume_tac) >>
  qpat_x_assum `!a w. _ ==> eval_operand (_ a) r = SOME w`
    (qspec_then `op2` assume_tac) >>
  gvs[] >> metis_tac[]
QED

Theorem ao_post_flip_result_length[local]:
  LENGTH (ao_post_flip_result xs) = LENGTH xs
Proof
  qid_spec_tac `xs` >> ho_match_mp_tac ao_post_flip_result_ind >>
  simp[ao_post_flip_result_def]
QED

Theorem ao_pre_flip_or_opcode[local]:
  (ao_pre_flip_inst inst).inst_opcode = OR ==> inst.inst_opcode = OR
Proof
  Cases_on `is_comparator inst.inst_opcode`
  >- (`is_comparator (ao_pre_flip_inst inst).inst_opcode` by
        simp[ao_pre_flip_inst_shape] >>
      strip_tac >> fs[is_comparator_def]) >>
  simp[ao_pre_flip_inst_shape]
QED

Theorem ao_main_scalar_transform_chunk:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ trace <> [] /\
  ao_source_trace ctx fn trace /\ LAST trace = (h,F,s) /\
  (!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
    lookup_var x (SND (SND (HD trace))) = NONE) /\
  MEM inst (fn_insts fn) /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  MEM inst.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT] /\
  step_inst_base inst s = OK t /\
  ao_main_observations fn V s r /\ s.vs_labels = r.vs_labels /\
  (!i x. MEM i (fn_insts fn) /\
     (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  inst0 = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) inst /\
  p = ao_pre_flip_inst inst0 /\
  ao_opt_producer (dfg_build_function fn) inst0 = NONE /\
  SND (fr "not") <> SND (fr "iz") /\
  SND (fr "not") NOTIN V /\ SND (fr "iz") NOTIN V /\
  (!y. y = SND (fr "not") \/ y = SND (fr "iz") ==>
       ~MEM (Var y) p.inst_operands /\ ~MEM y p.inst_outputs) /\
  fr "xor" = fr "not" /\
  (!a w. MEM a p.inst_operands /\ eval_operand a r = SOME w ==>
       in_range (range_get_range ra lbl idx a) w) ==>
  ?u. ao_cmp_exec_chunk fuel ctx
        (ao_transform_inst (dfg_build_function fn) ra lbl idx
          (ao_compute_fn_iszero_targets fn) fr inst) r = OK u /\
      ao_main_observations fn V t u /\
      (u with <|vs_vars := r.vs_vars; vs_inst_idx := r.vs_inst_idx|>) = r /\
      u.vs_inst_idx = r.vs_inst_idx + LENGTH
        (ao_transform_inst (dfg_build_function fn) ra lbl idx
          (ao_compute_fn_iszero_targets fn) fr inst)
Proof
  strip_tac >>
  drule_all ao_source_resolved_scalar_step >> strip_tac >>
  `step_inst_base p r = OK (update_var x v r)` by
    metis_tac[ao_pre_flip_base_ok] >>
  `MEM p.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT] /\
   p.inst_outputs = [x] /\ inst0.inst_outputs = [x]` by
    gvs[ao_pre_flip_scalar_opcode, ao_pre_flip_inst_shape, ao_resolve_iszero_inst_fields] >>
  drule_all ao_peephole_scalar_write_chunk >>
  disch_then (qspecl_then [`dfg_build_function fn`, `fuel`, `ctx`] strip_assume_tac) >>
  drule ao_post_flip_result_chunk_ok >> strip_tac >>
  `ao_transform_inst (dfg_build_function fn) ra lbl idx
     (ao_compute_fn_iszero_targets fn) fr inst =
   ao_post_flip_result (ao_peephole_inst (dfg_build_function fn) ra lbl idx fr p)` by
    (`inst0.inst_opcode <> ASSIGN /\ inst0.inst_opcode <> PHI /\
      inst0.inst_opcode <> PARAM` by
       (simp[ao_resolve_iszero_inst_fields] >>
        qpat_x_assum `MEM inst.inst_opcode _` mp_tac >> simp[MEM, DISJ_IMP_THM]) >>
     pure_once_rewrite_tac[ao_transform_inst_def] >>
     qpat_x_assum `inst0 = _` (SUBST1_TAC o SYM) >>
     simp[]) >>
  `p.inst_opcode = OR /\ ao_all_truthy (dfg_build_function fn) p ==>
     !y. MEM y p.inst_outputs ==> ~ao_main_exact fn y` by
    (strip_tac >>
     `inst.inst_opcode = OR` by
       (`(ao_pre_flip_inst inst0).inst_opcode = OR` by
          (qpat_x_assum `p = _` (SUBST1_TAC o SYM) >> simp[]) >>
        drule ao_pre_flip_or_opcode >> simp[ao_resolve_iszero_inst_fields]) >>
     gen_tac >> disch_tac >> irule ao_all_truthy_output_inexact >>
     conj_tac >- gvs[wf_ssa_def] >>
     qexists_tac `inst` >>
     gvs[ao_all_truthy_def]) >>
  qpat_x_assum `inst0 = _` kall_tac >>
  qpat_x_assum `p = _` kall_tac >>
  qexists_tac `u` >> asm_rewrite_tac[ao_post_flip_result_length] >>
  irule (INST_TYPE [alpha |-> ``:num``] ao_scalar_chunk_observations) >>
  goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >>
  metis_tac[]
QED

Theorem ao_source_resolved_operand_truth:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ trace <> [] /\
  ao_source_trace ctx fn trace /\ LAST trace = (h,F,s) /\
  (!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
    lookup_var x (SND (SND (HD trace))) = NONE) /\
  MEM inst (fn_insts fn) /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ inst.inst_opcode <> PHI /\
  is_truthy_inst inst.inst_opcode /\
  MEM a inst.inst_operands /\ eval_operand a s = SOME w /\
  ao_main_observations fn V s r /\ s.vs_labels = r.vs_labels /\
  (!i x. MEM i (fn_insts fn) /\
     (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) ==>
  ?w'. eval_operand (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn)
                     inst.inst_opcode a) r = SOME w' /\ (w' = 0w <=> w = 0w)
Proof
  strip_tac >> Cases_on `a`
  >- (gvs[ao_resolve_iszero_op_def, eval_operand_def])
  >- (rename1 `MEM (Var v) inst.inst_operands` >>
      `?z. lookup_var v r = SOME z /\ (z = 0w <=> w = 0w)` by
        (`v IN V` by metis_tac[] >>
         qpat_x_assum `ao_main_observations fn V s r` mp_tac >>
         simp[ao_main_observations_def] >>
         disch_then (qspec_then `v` mp_tac) >>
         gvs[eval_operand_def, ao_main_lookup_def] >>
         Cases_on `ao_main_exact fn v` >> gvs[] >> metis_tac[]) >>
      Cases_on `inst.inst_opcode = ISZERO`
      >- gvs[algebraicOptIszeroPreservationProofsTheory.ao_resolve_iszero_self,
             eval_operand_def] >>
      Cases_on `ALOOKUP (ao_compute_fn_iszero_targets fn) v`
      >- gvs[ao_resolve_iszero_op_def, eval_operand_def] >>
      rename1 `ALOOKUP (ao_compute_fn_iszero_targets fn) v = SOME chn` >>
      `def_available_at fn bb (SOME inst) v` by
        (gvs[wf_ssa_def, def_dominates_uses_def] >>
         `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
         `MEM inst bb.bb_instructions` by
           (gvs[get_instruction_def, AllCaseEqs()] >> metis_tac[MEM_EL]) >>
         metis_tac[]) >>
      `1 < LENGTH chn /\ LAST chn = Var v /\ ao_chain_edges (fn_insts fn) chn /\
       ?ws. LENGTH ws = LENGTH chn /\ ao_word_chain ws /\ LAST ws = w /\
         (!j. j < LENGTH chn ==> eval_operand (EL j chn) s = SOME (EL j ws))` by
        (irule ao_source_computed_chain_values >> simp[] >>
         conj_tac >- (qexistsl [`ctx`, `h`, `trace`] >> asm_rewrite_tac[]) >>
         qexists_tac `SOME inst` >> simp[]) >>
      `inst.inst_opcode = JNZ \/ inst.inst_opcode = ASSERT \/
       inst.inst_opcode = ASSERT_UNREACHABLE` by gvs[is_truthy_inst_def] >>
      qpat_x_assum `LAST ws = w` (SUBST1_TAC o SYM) >>
      irule ao_main_resolve_chain_truth >> asm_rewrite_tac[] >>
      goal_assum (drule_at Any) >> asm_rewrite_tac[] >>
      goal_assum (drule_at Any) >> asm_rewrite_tac[] >>
      qexists_tac `V` >> asm_rewrite_tac[]) >>
  gvs[ao_resolve_iszero_op_def, eval_operand_def]
QED

Theorem ao_main_iszero_transform_chunk:
  !ctx fn trace h s inst bb V r t fr fuel.
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ trace <> [] /\
  ao_source_trace ctx fn trace /\ LAST trace = (h,F,s) /\
  (!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
    lookup_var x (SND (SND (HD trace))) = NONE) /\
  MEM inst (fn_insts fn) /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = ISZERO /\ step_inst_base inst s = OK t /\
  ao_main_observations fn V s r /\ s.vs_labels = r.vs_labels /\
  (!i x. MEM i (fn_insts fn) /\
    (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) ==>
  ?u. ao_cmp_exec_chunk fuel ctx
        (ao_transform_inst (dfg_build_function fn) (range_analyze fn)
          s.vs_current_bb s.vs_inst_idx (ao_compute_fn_iszero_targets fn) fr inst) r = OK u /\
      ao_main_observations fn V t u /\
      (u with <|vs_vars := r.vs_vars; vs_inst_idx := r.vs_inst_idx|>) = r /\
      u.vs_inst_idx = r.vs_inst_idx + 1
Proof
  rpt gen_tac >> strip_tac >>
  `?op out w. inst.inst_operands = [op] /\ inst.inst_outputs = [out] /\
     eval_operand op s = SOME w /\ t = update_var out (bool_to_word (w = 0w)) s` by
    (qpat_x_assum `step_inst_base inst s = OK t` mp_tac >>
     simp[step_inst_base_ISZERO, exec_pure1_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `inst.inst_opcode <> PHI /\ is_truthy_inst inst.inst_opcode /\
   MEM op inst.inst_operands` by simp[is_truthy_inst_def] >>
  drule_all ao_source_resolved_operand_truth >> strip_tac >>
  gvs[algebraicOptIszeroPreservationProofsTheory.ao_resolve_iszero_self] >>
  `ao_main_observations fn V
     (update_var out (bool_to_word (w = 0w)) s)
     (update_var out (bool_to_word (w = 0w)) r)` by
    (irule ao_main_observations_update >> simp[ao_main_lookup_def] >>
     metis_tac[]) >>
  `step_inst fuel ctx inst r = OK (update_var out (bool_to_word (w = 0w)) r)` by
    simp[step_inst_def, step_inst_base_ISZERO, exec_pure1_def] >>
  simp[algebraicOptIszeroPreservationProofsTheory.ao_transform_iszero,
       algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_single] >>
  reverse conj_tac >- simp[update_var_def] >>
  qpat_x_assum `ao_main_observations fn V (update_var _ _ _) _` mp_tac >>
  simp[ao_main_observations_def, lookup_var_def, update_var_def]
QED
