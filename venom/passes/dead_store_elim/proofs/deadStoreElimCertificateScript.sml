Theory deadStoreElimCertificate
Ancestors
  decoratedExecution decoratedClearing deadStoreElimExecution deadStoreElimSafety
  deadStoreElimDefs basePtrDefs venomMemDefs venomExecSemantics venomState
  finite_map words deadStoreElimStructure memLocDefs passSimulationDefs
  venomInst list passSharedDefs deadStoreElimStepSimulation deadStoreElimLocal
  deadStoreElimPending deadStoreElimContinuation deadStoreElimJumpSteps
  venomInstProps venomExecProofs venomExecProps stateEquiv deadStoreElimUnsupported deadStoreElimEquiv
  deadStoreElimFrame passTransform
Libs
  deadStoreElimFrameLib

val _ = augment_srw_ss [deadStoreElimFrameLib.frame_ss];

(* Concrete field-dependent decoration: caller safe_inv is used only in
   the initial construction, never asserted on transformed states. *)
Definition dse_occ_safe_def:
  dse_occ_safe fn inst s <=>
    ~s.vs_call_ctx.cc_static /\ ~s.vs_halted /\
    alloca_inv s /\
    (!aid base sz. FLOOKUP s.vs_allocas aid = SOME (base, sz) ==>
                   base + sz < dimword (:256)) /\
    bp_ptr_sound (bp_analyze (cfg_analyze fn) fn) s /\
    bp_ptrs_bounded (bp_analyze (cfg_analyze fn) fn) fn s /\
    bp_accesses_in_own_alloca (bp_analyze (cfg_analyze fn) fn) inst s
End

Definition dse_run_certificate_def:
  dse_run_certificate fn fuel ctx s r <=>
    decorated_run (dse_occ_safe fn) fuel ctx fn s r
End

Theorem eval_phis_preserves_call_ctx[local]:
  eval_phis s insts = OK s1 ==> s1.vs_call_ctx = s.vs_call_ctx
Proof
  strip_tac >> drule eval_phis_only_updates_vs_vars >>
  disch_then (mp_tac o AP_TERM ``\st:venom_state. st.vs_call_ctx``) >> simp[]
QED

Theorem step_inst_ok_preserves_call_ctx[local]:
  step_inst fuel ctx inst s = OK s1 ==> s1.vs_call_ctx = s.vs_call_ctx
Proof
  strip_tac >> Cases_on `is_terminator inst.inst_opcode`
  >- (`inst.inst_opcode IN {JMP; JNZ; DJMP}` by
        (drule_all step_inst_ok_terminator_jump >> simp[]) >>
      fs[] >> gvs[step_inst_non_invoke, step_inst_base_opcode_eqs,
                  AllCaseEqs(), jump_to_def]) >>
  metis_tac[step_preserves_call_ctx]
QED

Theorem step_inst_ok_preserves_halted[local]:
  step_inst fuel ctx inst s = OK s1 ==> s1.vs_halted = s.vs_halted
Proof
  strip_tac >> Cases_on `is_terminator inst.inst_opcode`
  >- (`inst.inst_opcode <> INVOKE` by
        (drule_all step_inst_ok_terminator_jump >> rw[] >> simp[]) >>
      gvs[step_inst_non_invoke] >>
      metis_tac[step_inst_base_OK_preserves_halted]) >>
  metis_tac[step_preserves_halted]
QED

Theorem dse_certificate_initial:
  s.vs_inst_idx = 0 /\ ~s.vs_call_ctx.cc_static /\ ~s.vs_halted /\ safe_inv s /\
  (!bb s0 s1.
    lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
    s0.vs_inst_idx = 0 /\ safe_inv s0 /\
    eval_phis s0 bb.bb_instructions = OK s1 ==>
    safe_inv (s1 with vs_inst_idx := phi_prefix_length bb.bb_instructions)) /\
  (!bb inst fuel' s0 s1.
    lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s0.vs_inst_idx = SOME inst /\ safe_inv s0 /\
    step_inst fuel' ctx inst s0 = OK s1 ==>
    safe_inv (if is_terminator inst.inst_opcode then s1
              else s1 with vs_inst_idx := SUC s0.vs_inst_idx)) /\
  (!s0. safe_inv s0 ==>
    alloca_inv s0 /\
    (!aid base sz. FLOOKUP s0.vs_allocas aid = SOME (base, sz) ==>
                   base + sz < dimword (:256)) /\
    bp_ptr_sound (bp_analyze (cfg_analyze fn) fn) s0 /\
    bp_ptrs_bounded (bp_analyze (cfg_analyze fn) fn) fn s0 /\
    (!bb inst. lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
       get_instruction bb s0.vs_inst_idx = SOME inst ==>
       bp_accesses_in_own_alloca (bp_analyze (cfg_analyze fn) fn) inst s0)) /\
  run_blocks fuel ctx fn s = r /\ ~(?e. r = Error e) ==>
  dse_run_certificate fn fuel ctx s r
Proof
  strip_tac >> gvs[dse_run_certificate_def] >>
  irule decorated_run_invariant >>
  reverse conj_tac >- metis_tac[] >>
  qexists_tac `\s0. ~s0.vs_call_ctx.cc_static /\ ~s0.vs_halted /\ safe_inv s0` >>
  simp[dse_occ_safe_def] >> rpt conj_tac
  >- (rpt strip_tac
      >- (drule step_inst_ok_preserves_call_ctx >> strip_tac >>
          Cases_on `is_terminator inst.inst_opcode` >> gvs[])
      >- (drule step_inst_ok_preserves_halted >> strip_tac >>
          Cases_on `is_terminator inst.inst_opcode` >> gvs[])
      >> first_x_assum irule >> simp[] >> metis_tac[])
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[] >> res_tac)
  >> rpt strip_tac
  >- (drule eval_phis_preserves_call_ctx >> strip_tac >> gvs[])
  >- (drule eval_phis_preserves_halted >> strip_tac >> gvs[])
  >> first_x_assum irule >> simp[] >> metis_tac[]
QED

(* NOP replacement introduces no new static access footprint. *)
Theorem dse_inst_mem_ops:
  (mem_write_ops (dse_inst ids sp inst) = SOME ops \/
   mem_read_ops (dse_inst ids sp inst) = SOME ops) ==>
  (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops)
Proof
  simp[dse_inst_def] >> IF_CASES_TAC >>
  simp[mk_nop_inst_def, mem_write_ops_def, mem_read_ops_def]
QED

Theorem bp_ptrs_bounded_dse:
  (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
             inst.inst_id IN ids ==> inst.inst_outputs = []) /\
  bp_ptrs_bounded bp fn s ==>
  bp_ptrs_bounded bp (dse_single_pass ids sp fn) s
Proof
  strip_tac >>
  `!vs d i. (dfg_add_uses d vs i).dfg_defs = d.dfg_defs` by
    (Induct >> simp[dfgDefsTheory.dfg_add_uses_def] >>
     simp[dfgDefsTheory.dfg_add_use_def] >> rpt gen_tac >> IF_CASES_TAC >> simp[]) >>
  `!vs d e i. d.dfg_defs = e.dfg_defs ==>
     (dfg_add_defs d vs i).dfg_defs =
     (dfg_add_defs e vs i).dfg_defs` by
    (Induct >> simp[dfgDefsTheory.dfg_add_defs_def] >> metis_tac[]) >>
  `!is d e.
     d.dfg_defs = e.dfg_defs /\
     (!i. MEM i is /\ i.inst_id IN ids ==> i.inst_outputs = []) ==>
     (dfg_build_insts_rev d (MAP (dse_inst ids sp) is)).dfg_defs =
     (dfg_build_insts_rev e is).dfg_defs` by
    (Induct >> simp[dfgDefsTheory.dfg_build_insts_rev_def] >> rpt strip_tac >>
     first_x_assum irule >> conj_tac
     >- metis_tac[] >>
     simp[dfgDefsTheory.dfg_add_inst_def, dse_inst_def] >> IF_CASES_TAC
     >- (`h.inst_outputs = []` by metis_tac[] >>
         simp[mk_nop_inst_def, dfgDefsTheory.dfg_add_defs_def]) >>
     metis_tac[]) >>
  `fn_insts (dse_single_pass ids sp fn) = MAP (dse_inst ids sp) (fn_insts fn)` by
    (simp[dse_single_pass_def, function_map_transform_def, fn_insts_def] >>
     qspec_tac (`fn.fn_blocks`, `bbs`) >> Induct >>
     simp[fn_insts_blocks_def, block_map_transform_def]) >>
  `(dfg_build_function (dse_single_pass ids sp fn)).dfg_defs =
   (dfg_build_function fn).dfg_defs` by
    (simp[dfgDefsTheory.dfg_build_function_def, dfgDefsTheory.dfg_build_insts_def,
          GSYM MAP_REVERSE] >>
     first_x_assum irule >> simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
                                MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  `!d e b. (!v i. dfg_get_def d v = SOME i ==> dfg_get_def e v = SOME i) ==>
     !seen v. ~bp_may_include_untracked_root d b seen v ==>
              ~bp_may_include_untracked_root e b seen v` by
    (rpt gen_tac >> disch_tac >>
     `!n seen v. n = CARD (FDOM d.dfg_defs DIFF set seen) ==>
        ~bp_may_include_untracked_root d b seen v ==>
        ~bp_may_include_untracked_root e b seen v` suffices_by metis_tac[] >>
     completeInduct_on `n` >> rpt gen_tac >> disch_tac >>
     once_rewrite_tac[bp_may_include_untracked_root_def] >>
     Cases_on `MEM v seen \/ bp_get_ptrs b v = []` >> simp[] >>
     Cases_on `dfg_get_def d v` >> simp[] >>
     rename1 `dfg_get_def d v = SOME i` >>
     `dfg_get_def e v = SOME i` by metis_tac[] >> simp[] >>
     `CARD (FDOM d.dfg_defs DIFF set (v::seen)) < n` by
       (qpat_x_assum `n = _` SUBST1_TAC >> simp[Excl "CARD_DIFF"] >>
        irule pred_setTheory.CARD_PSUBSET >>
        simp[pred_setTheory.FINITE_DIFF, pred_setTheory.PSUBSET_DEF,
             pred_setTheory.SUBSET_DEF, pred_setTheory.EXTENSION] >>
        qexists_tac `v` >> fs[dfgDefsTheory.dfg_get_def_def, FLOOKUP_DEF]) >>
     `!u. ~bp_may_include_untracked_root d b (v::seen) u ==>
          ~bp_may_include_untracked_root e b (v::seen) u` by metis_tac[] >>
     Cases_on `i.inst_opcode` >> simp[EXISTS_MEM] >>
     (qpat_assum `i.inst_opcode = ASSIGN`
        (K (Cases_on `i.inst_operands` >> simp[] >> Cases_on `h` >> simp[] >>
            Cases_on `t` >> simp[])) ORELSE metis_tac[])) >>
  `!ops. IS_SOME (bp_segment_from_ops (dfg_build_function (dse_single_pass ids sp fn)) bp ops).ml_alloca ==>
     bp_segment_from_ops (dfg_build_function (dse_single_pass ids sp fn)) bp ops =
     bp_segment_from_ops (dfg_build_function fn) bp ops` by
    (qabbrev_tac `d = dfg_build_function (dse_single_pass ids sp fn)` >>
     qabbrev_tac `e = dfg_build_function fn` >>
     `!v. ~bp_may_include_untracked_root d bp [] v ==>
          ~bp_may_include_untracked_root e bp [] v` by
       (`!v i. dfg_get_def d v = SOME i ==> dfg_get_def e v = SOME i` by
          simp[dfgDefsTheory.dfg_get_def_def] >> metis_tac[]) >>
     gen_tac >> Cases_on `ops.iao_ofst` >> simp[bp_segment_from_ops_def, ml_undefined_def] >>
     rename1 `ops.iao_ofst = Var v` >>
     Cases_on `bp_ptr_from_op bp (Var v)` >> simp[] >>
     Cases_on `x` >> Cases_on `bp_may_include_untracked_root d bp [] v` >> simp[]) >>
  fs[bp_ptrs_bounded_def] >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `MEM bb (dse_single_pass _ _ _).fn_blocks`
    (strip_assume_tac o SRULE [dse_single_pass_def, function_map_transform_def, MEM_MAP]) >>
  qpat_x_assum `bb = _` SUBST_ALL_TAC >>
  qpat_x_assum `MEM inst (block_map_transform _ _).bb_instructions`
    (strip_assume_tac o SRULE [block_map_transform_def, MEM_MAP]) >>
  qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  drule dse_inst_mem_ops >> strip_tac >>
  qpat_assum `!ops. IS_SOME _ ==> _ = _` drule >>
  disch_then SUBST_ALL_TAC >>
  qpat_x_assum `!bb inst ops. MEM bb fn.fn_blocks /\ _ ==> _` irule >>
  metis_tac[]
QED

Theorem dse_inst_accesses:
  bp_accesses_in_own_alloca bp inst s ==>
  bp_accesses_in_own_alloca bp (dse_inst ids sp inst) s
Proof
  simp[dse_inst_def] >> IF_CASES_TAC >> simp[] >>
  simp[bp_accesses_in_own_alloca_def, bp_access_ops_def,
       mk_nop_inst_def, mem_write_ops_def, mem_read_ops_def] >>
  rpt strip_tac >> Cases_on `sp'` >> gvs[]
QED

Theorem dse_occ_safe_agrees:
  dse_safety_agrees s t /\ s.vs_call_ctx = t.vs_call_ctx /\
  s.vs_halted = t.vs_halted /\ dse_occ_safe fn inst s ==>
  dse_occ_safe fn inst t
Proof
  strip_tac >> gvs[dse_occ_safe_def] >>
  metis_tac[dse_safety_agrees_alloca_inv,
    dse_safety_agrees_alloca_bounds, dse_safety_agrees_ptr_sound,
    dse_safety_agrees_ptrs_bounded, dse_safety_agrees_accesses]
QED

Theorem dse_occ_safe_single_pass:
  wf_function fn /\ all_dead_stores ids cfg aliases bp sp fn /\
  dse_safety_agrees s t /\ s.vs_call_ctx = t.vs_call_ctx /\
  s.vs_halted = t.vs_halted /\ dse_occ_safe fn inst s ==>
  dse_occ_safe (dse_single_pass ids sp fn) (dse_inst ids sp inst) t
Proof
  strip_tac >>
  `dse_occ_safe fn inst t` by (irule dse_occ_safe_agrees >> metis_tac[]) >>
  `bp_analyze (cfg_analyze fn) (dse_single_pass ids sp fn) =
   bp_analyze (cfg_analyze fn) fn` by
    (irule bp_analyze_dse_sound >> metis_tac[]) >>
  `!bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
           i.inst_id IN ids ==> i.inst_outputs = []` by
    (rpt strip_tac >>
     `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
     drule_all all_dead_stores_occurrence >> strip_tac >> simp[]) >>
  `bp_ptrs_bounded (bp_analyze (cfg_analyze fn) fn) (dse_single_pass ids sp fn) t` by
    (irule bp_ptrs_bounded_dse >> fs[dse_occ_safe_def] >> first_assum ACCEPT_TAC) >>
  gvs[dse_occ_safe_def, cfg_analyze_dse_single_pass] >>
  metis_tac[dse_inst_accesses]
QED

(* A successful block carries pending regions to any subsequently fetched
   block. Terminal results need only the public state relation. *)
Definition dse_block_post_def:
  dse_block_post sp fn u v <=>
    ?P. dse_local_agrees sp P u v /\
      (!bb. lookup_block u.vs_current_bb fn.fn_blocks = SOME bb ==>
        dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
          sp fn bb 0 P u)
End

Theorem dse_decorated_block:
  !Q fuel ctx bb s r. decorated_block Q fuel ctx bb s r ==>
  !fn ids sp P t.
    sp IN {AddrSp_Memory; AddrSp_Storage; AddrSp_Transient} /\
    wf_function fn /\
    all_dead_stores ids (cfg_analyze fn) FEMPTY
      (bp_analyze (cfg_analyze fn) fn) sp fn /\
    (!inst u. Q inst u ==> dse_occ_safe fn inst u) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    dse_local_agrees sp P s t /\
    dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
      sp fn bb s.vs_inst_idx P s ==>
    ?r'. decorated_block (dse_occ_safe (dse_single_pass ids sp fn)) fuel ctx
        (block_map_transform (dse_inst ids sp) bb) t r' /\
      lift_result (dse_block_post sp fn) dse_term_equiv (dse_equiv sp) r r'
Proof
  ho_match_mp_tac decorated_block_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `dse_occ_safe fn inst s` by metis_tac[] >>
  `dse_safety_agrees s t /\ s.vs_inst_idx = t.vs_inst_idx /\
   s.vs_call_ctx = t.vs_call_ctx /\ s.vs_halted = t.vs_halted` by
    fs[dse_local_agrees_def, dse_operational_agrees_def,
       dse_pending_space_def, dse_equiv_def] >>
  `dse_occ_safe (dse_single_pass ids sp fn) (dse_inst ids sp inst) t` by
    (irule dse_occ_safe_single_pass >> metis_tac[]) >>
  `get_instruction (block_map_transform (dse_inst ids sp) bb)
     t.vs_inst_idx = SOME (dse_inst ids sp inst)` by
    (simp[get_instruction_dse] >> qexists_tac `inst` >> metis_tac[])
  >- suspend "continue"
  >- suspend "jump"
  >- suspend "halt"
  >- suspend "abort" >>
  suspend "intret"
QED

Resume dse_decorated_block[continue]:
  `alloca_inv s /\ bp_ptr_sound (bp_analyze (cfg_analyze fn) fn) s /\
   bp_accesses_in_own_alloca (bp_analyze (cfg_analyze fn) fn) inst s` by
    fs[dse_occ_safe_def] >>
  drule_all dse_nonterminator_step >> strip_tac >>
  `s1.vs_current_bb = s.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  `dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
     sp fn bb (SUC s.vs_inst_idx) P1
       (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[dse_pending_at_inst_idx] >>
  `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb` by simp[] >>
  qpat_x_assum `!fn ids sp P t. _`
    (drule_at (Pat `dse_local_agrees _ _ _ _`)) >>
  simp_tac pure_ss [venom_state_accfupds, combinTheory.K_THM] >>
  disch_then drule_all >> strip_tac >>
  qexists_tac `r'` >> simp[] >>
  irule (cj 1 decorated_block_rules) >>
  qexistsl_tac [`dse_inst ids sp inst`, `t1`] >>
  simp[dse_inst_is_terminator]
QED

Resume dse_decorated_block[jump]:
  `inst.inst_opcode IN {JMP; JNZ; DJMP}` by
    (drule_all step_inst_ok_terminator_jump >> simp[]) >>
  `dse_inst ids sp inst = inst` by metis_tac[dse_jump_retained] >>
  drule_all dse_jump_local_step >> strip_tac >>
  `dse_equiv sp s1 t1` by
    fs[dse_local_agrees_def, dse_pending_space_def] >>
  `s1.vs_halted = t1.vs_halted` by
    fs[dse_equiv_def] >>
  `~s1.vs_halted` by
    (drule step_inst_ok_preserves_halted >> fs[dse_occ_safe_def]) >>
  qexists_tac `if t1.vs_halted then Halt t1 else OK t1` >>
  conj_tac
  >- (irule (cj 2 decorated_block_rules) >>
      qexists_tac `inst` >> simp[] >> metis_tac[]) >>
  `~t1.vs_halted` by metis_tac[] >>
  simp[lift_result_def, dse_block_post_def] >> qexists_tac `P` >> simp[] >>
  rpt strip_tac >> irule dse_jump_pending_step >>
  metis_tac[lookup_block_MEM]
QED
Resume dse_decorated_block[halt]:
  `~s.vs_call_ctx.cc_static /\ alloca_inv s /\
   bp_ptr_sound (bp_analyze (cfg_analyze fn) fn) s /\
   bp_accesses_in_own_alloca (bp_analyze (cfg_analyze fn) fn) inst s` by
    fs[dse_occ_safe_def] >>
  drule_all dse_halt_step >> strip_tac >>
  qexists_tac `Halt t1` >> simp[lift_result_def] >>
  irule (cj 3 decorated_block_rules) >> metis_tac[]
QED
Resume dse_decorated_block[abort]:
  `~s.vs_call_ctx.cc_static /\ alloca_inv s /\
   bp_ptr_sound (bp_analyze (cfg_analyze fn) fn) s /\
   bp_accesses_in_own_alloca (bp_analyze (cfg_analyze fn) fn) inst s` by
    fs[dse_occ_safe_def] >>
  drule_all dse_abort_step >> strip_tac >>
  qexists_tac `Abort a t1` >> simp[lift_result_def] >>
  irule (cj 4 decorated_block_rules) >> metis_tac[]
QED
Resume dse_decorated_block[intret]:
  `~s.vs_call_ctx.cc_static /\ alloca_inv s /\
   bp_ptr_sound (bp_analyze (cfg_analyze fn) fn) s /\
   bp_accesses_in_own_alloca (bp_analyze (cfg_analyze fn) fn) inst s` by
    fs[dse_occ_safe_def] >>
  drule_all dse_intret_step >> strip_tac >>
  qexists_tac `IntRet vals t1` >> simp[lift_result_def] >>
  irule (cj 5 decorated_block_rules) >> metis_tac[]
QED
Finalise dse_decorated_block

Theorem dse_decorated_run:
  !Q fuel ctx fn s r. decorated_run Q fuel ctx fn s r ==>
  !ids sp P t.
    sp IN {AddrSp_Memory; AddrSp_Storage; AddrSp_Transient} /\
    wf_function fn /\
    all_dead_stores ids (cfg_analyze fn) FEMPTY
      (bp_analyze (cfg_analyze fn) fn) sp fn /\
    (!inst u. Q inst u ==> dse_occ_safe fn inst u) /\
    s.vs_inst_idx = 0 /\ dse_local_agrees sp P s t /\
    (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
      dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
        sp fn bb 0 P s) ==>
    ?r'. decorated_run (dse_occ_safe (dse_single_pass ids sp fn)) fuel ctx
        (dse_single_pass ids sp fn) t r' /\
      lift_result (dse_equiv sp) dse_term_equiv (dse_equiv sp) r r'
Proof
  ho_match_mp_tac decorated_run_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
     sp fn bb 0 P s` by metis_tac[] >>
  drule_all dse_local_agrees_eval_phis >> strip_tac >>
  `s_phi.vs_current_bb = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
  `lookup_block s_phi.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  `dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
     sp fn bb (phi_prefix_length bb.bb_instructions) P
     (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    simp[dse_pending_at_inst_idx] >>
  drule dse_decorated_block >>
  disch_then (drule_at (Pat `dse_local_agrees _ _ _ _`)) >>
  simp_tac pure_ss [venom_state_accfupds, combinTheory.K_THM] >>
  disch_then drule_all >> strip_tac >>
  `lookup_block t.vs_current_bb (dse_single_pass ids sp fn).fn_blocks =
     SOME (block_map_transform (dse_inst ids sp) bb)` by
    (fs[dse_local_agrees_def, dse_operational_agrees_def] >>
     simp[lookup_block_dse_single_pass]) >>
  `eval_phis t (block_map_transform (dse_inst ids sp) bb).bb_instructions = OK t1` by
    simp[block_map_transform_def, eval_phis_dse] >>
  `phi_prefix_length (block_map_transform (dse_inst ids sp) bb).bb_instructions =
     phi_prefix_length bb.bb_instructions` by
    simp[block_map_transform_def, phi_prefix_length_dse]
  >- suspend "continue"
  >- suspend "halted"
  >- suspend "halt"
  >- suspend "abort" >>
  suspend "intret"
QED
Resume dse_decorated_run[continue]:
  rename1 `decorated_block Q fuel ctx bb _ (OK next)` >>
  `next.vs_inst_idx = 0` by
    metis_tac[decorated_block_erase, exec_block_OK_inst_idx_0] >>
  qpat_x_assum `lift_result _ _ _ (OK _) _` mp_tac >>
  Cases_on `r'` >> simp[lift_result_def] >> strip_tac >>
  rename1 `dse_block_post sp fn next target` >>
  qpat_x_assum `dse_block_post _ _ _ _`
    (strip_assume_tac o SRULE [dse_block_post_def]) >>
  `~target.vs_halted` by
    fs[dse_local_agrees_def, dse_pending_space_def, dse_equiv_def] >>
  qpat_x_assum `!ids sp P t. _` drule_all >> strip_tac >>
  qexists_tac `r'` >> simp[] >>
  irule (cj 1 decorated_run_rules) >>
  qexistsl_tac [`block_map_transform (dse_inst ids sp) bb`, `target`, `t1`] >>
  simp[]
QED
Resume dse_decorated_run[halted]:
  rename1 `decorated_block Q fuel ctx bb _ (OK next)` >>
  `~next.vs_halted` by
    metis_tac[decorated_block_erase, exec_block_OK_not_halted] >>
  gvs[]
QED
Resume dse_decorated_run[halt]:
  qpat_x_assum `lift_result _ _ _ (Halt _) _` mp_tac >>
  Cases_on `r'` >> simp[lift_result_def] >> strip_tac >>
  rename1 `dse_term_equiv source target` >>
  qexists_tac `Halt target` >> simp[lift_result_def] >>
  irule (cj 3 decorated_run_rules) >>
  qexistsl_tac [`block_map_transform (dse_inst ids sp) bb`, `t1`] >> simp[]
QED
Resume dse_decorated_run[abort]:
  qpat_x_assum `lift_result _ _ _ (Abort _ _) _` mp_tac >>
  Cases_on `r'` >> simp[lift_result_def] >> strip_tac >>
  rename1 `decorated_block _ fuel ctx _ _ (Abort reason target)` >>
  qexists_tac `Abort reason target` >> simp[lift_result_def] >>
  irule (cj 4 decorated_run_rules) >>
  qexistsl_tac [`block_map_transform (dse_inst ids sp) bb`, `t1`] >> simp[]
QED
Resume dse_decorated_run[intret]:
  qpat_x_assum `lift_result _ _ _ (IntRet _ _) _` mp_tac >>
  Cases_on `r'` >> simp[lift_result_def] >> strip_tac >>
  rename1 `decorated_block _ fuel ctx _ _ (IntRet values target)` >>
  qexists_tac `IntRet values target` >> simp[lift_result_def] >>
  irule (cj 5 decorated_run_rules) >>
  qexistsl_tac [`block_map_transform (dse_inst ids sp) bb`, `t1`] >> simp[]
QED
Finalise dse_decorated_run

Theorem dse_single_pass_unsupported:
  sp NOTIN {AddrSp_Memory; AddrSp_Storage; AddrSp_Transient} ==>
  dse_single_pass ids sp fn = fn
Proof
  strip_tac >>
  `!inst. dse_inst ids sp inst = inst` by
    (gen_tac >> simp[dse_inst_def] >>
     metis_tac[dse_unsupported_memory_def]) >>
  `dse_inst ids sp = I` by simp[FUN_EQ_THM] >>
  `block_map_transform (dse_inst ids sp) = I` by
    simp[FUN_EQ_THM, block_map_transform_def, MAP_ID] >>
  simp[dse_single_pass_def, function_map_transform_def, MAP_ID]
QED

Theorem dse_certificate_round:
  wf_function fn /\ s.vs_inst_idx = 0 /\
  all_dead_stores ids (cfg_analyze fn) FEMPTY
    (bp_analyze (cfg_analyze fn) fn) sp fn /\
  dse_run_certificate fn fuel ctx s r ==>
  ?r'. dse_run_certificate (dse_single_pass ids sp fn) fuel ctx s r' /\
    lift_result (dse_equiv sp) dse_term_equiv (dse_equiv sp) r r'
Proof
  strip_tac >>
  Cases_on `sp IN {AddrSp_Memory; AddrSp_Storage; AddrSp_Transient}`
  >- (gvs[dse_run_certificate_def] >>
      drule dse_decorated_run >>
      disch_then (drule_at (Pat `all_dead_stores _ _ _ _ _ _`)) >>
      disch_then (qspec_then `[]` mp_tac) >>
      simp[dse_local_agrees_refl, dse_pending_at_empty]) >>
  `dse_single_pass ids sp fn = fn` by metis_tac[dse_single_pass_unsupported] >>
  qexists_tac `r` >> simp[] >>
  Cases_on `r` >> simp[lift_result_def, dse_equiv_refl]
QED

Theorem bp_ptrs_bounded_clear_nops:
  ssa_form fn /\ bp_ptrs_bounded bp fn s ==>
  bp_ptrs_bounded bp (clear_nops_function fn) s
Proof
  strip_tac >>
  (* Only output lists affect producer lookups. *)
  `!vs d i. (dfg_add_uses d vs i).dfg_defs = d.dfg_defs` by
    (Induct >> simp[dfgDefsTheory.dfg_add_uses_def] >>
     simp[dfgDefsTheory.dfg_add_use_def] >> rpt gen_tac >> IF_CASES_TAC >> simp[]) >>
  `!vs d i v. dfg_get_def (dfg_add_defs d vs i) v =
      if MEM v vs then SOME i else dfg_get_def d v` by
    (Induct >> simp[dfgDefsTheory.dfg_add_defs_def] >> rpt gen_tac >>
     simp[dfgDefsTheory.dfg_get_def_def, FLOOKUP_UPDATE] >> rw[] >> fs[]) >>
  `!d i v. dfg_get_def (dfg_add_inst d i) v =
      if MEM v i.inst_outputs then SOME i else dfg_get_def d v` by
    fs[dfgDefsTheory.dfg_add_inst_def, dfgDefsTheory.dfg_get_def_def] >>
  `!is d v.
     (!i. dfg_get_def (dfg_build_insts_rev d is) v = SOME i ==>
          dfg_get_def d v = SOME i \/ (MEM i is /\ MEM v i.inst_outputs)) /\
     (dfg_get_def (dfg_build_insts_rev d is) v = NONE ==>
      dfg_get_def d v = NONE /\ ~(?i. MEM i is /\ MEM v i.inst_outputs))` by
    (Induct >> simp[dfgDefsTheory.dfg_build_insts_rev_def] >> rpt gen_tac >>
     first_x_assum (qspecl_then [`dfg_add_inst d h`, `v`] mp_tac) >>
     Cases_on `MEM v h.inst_outputs` >> simp[] >> metis_tac[]) >>
  `!f v.
     (!i. dfg_get_def (dfg_build_function f) v = SOME i ==>
          MEM i (fn_insts f) /\ MEM v i.inst_outputs) /\
     (dfg_get_def (dfg_build_function f) v = NONE ==>
      ~(?i. MEM i (fn_insts f) /\ MEM v i.inst_outputs))` by
    (rpt gen_tac >>
     qpat_x_assum `!is d v. _ /\ _`
       (qspecl_then [`REVERSE (fn_insts f)`, `dfg_empty`, `v`] mp_tac) >>
     simp[dfgDefsTheory.dfg_build_function_def, dfgDefsTheory.dfg_build_insts_def,
          dfgDefsTheory.dfg_get_def_def, dfgDefsTheory.dfg_empty_def]) >>
  `!is. ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) is)) ==>
     !i j v. MEM i is /\ MEM j is /\ MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> i = j` by
    (Induct >> simp[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  `!v i. dfg_get_def (dfg_build_function (clear_nops_function fn)) v = SOME i ==>
         dfg_get_def (dfg_build_function fn) v = SOME i` by
    (rpt strip_tac >>
     `MEM i (fn_insts fn) /\ MEM v i.inst_outputs` by
       metis_tac[passSharedPropsTheory.clear_nops_fn_insts_subset] >>
     Cases_on `dfg_get_def (dfg_build_function fn) v` >>
     fs[venomWfTheory.ssa_form_def] >> metis_tac[]) >>
  `!ops. IS_SOME (bp_segment_from_ops (dfg_build_function (clear_nops_function fn)) bp ops).ml_alloca ==>
     bp_segment_from_ops (dfg_build_function (clear_nops_function fn)) bp ops =
     bp_segment_from_ops (dfg_build_function fn) bp ops` by
    (qabbrev_tac `d = dfg_build_function (clear_nops_function fn)` >>
     qabbrev_tac `e = dfg_build_function fn` >>
     `!seen v. ~bp_may_include_untracked_root d bp seen v ==>
               ~bp_may_include_untracked_root e bp seen v` by
       (`!n seen v. n = CARD (FDOM d.dfg_defs DIFF set seen) ==>
          ~bp_may_include_untracked_root d bp seen v ==>
          ~bp_may_include_untracked_root e bp seen v` suffices_by metis_tac[] >>
        completeInduct_on `n` >> rpt gen_tac >> disch_tac >>
        once_rewrite_tac[bp_may_include_untracked_root_def] >>
        Cases_on `MEM v seen \/ bp_get_ptrs bp v = []` >> simp[] >>
        Cases_on `dfg_get_def d v` >> simp[] >>
        rename1 `dfg_get_def d v = SOME i` >>
        `dfg_get_def e v = SOME i` by metis_tac[] >> simp[] >>
        `CARD (FDOM d.dfg_defs DIFF set (v::seen)) < n` by
          (qpat_x_assum `n = _` SUBST1_TAC >> simp[Excl "CARD_DIFF"] >>
           irule pred_setTheory.CARD_PSUBSET >>
           simp[pred_setTheory.FINITE_DIFF, pred_setTheory.PSUBSET_DEF,
                pred_setTheory.SUBSET_DEF, pred_setTheory.EXTENSION] >>
           qexists_tac `v` >> fs[dfgDefsTheory.dfg_get_def_def, FLOOKUP_DEF]) >>
        `!u. ~bp_may_include_untracked_root d bp (v::seen) u ==>
             ~bp_may_include_untracked_root e bp (v::seen) u` by metis_tac[] >>
        Cases_on `i.inst_opcode` >> simp[EXISTS_MEM] >>
        (qpat_assum `i.inst_opcode = ASSIGN`
           (K (Cases_on `i.inst_operands` >> simp[] >> Cases_on `h` >> simp[] >>
               Cases_on `t` >> simp[])) ORELSE metis_tac[])) >>
     gen_tac >> Cases_on `ops.iao_ofst` >> simp[bp_segment_from_ops_def, ml_undefined_def] >>
     rename1 `ops.iao_ofst = Var v` >>
     Cases_on `bp_ptr_from_op bp (Var v)` >> simp[] >>
     Cases_on `x` >> Cases_on `bp_may_include_untracked_root d bp [] v` >> simp[]) >>
  fs[bp_ptrs_bounded_def] >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `MEM bb (clear_nops_function _).fn_blocks`
    (strip_assume_tac o SRULE [clear_nops_function_def, MEM_MAP]) >>
  qpat_x_assum `bb = _` SUBST_ALL_TAC >>
  qpat_x_assum `MEM inst (clear_nops_block _).bb_instructions`
    (strip_assume_tac o SRULE [clear_nops_block_def, MEM_FILTER]) >>
  qpat_assum `!ops. IS_SOME _ ==> _ = _` drule >>
  disch_then SUBST_ALL_TAC >>
  qpat_x_assum `!bb inst ops. MEM bb fn.fn_blocks /\ _ ==> _` irule >>
  metis_tac[]
QED

Theorem dse_occ_safe_clear_nops:
  wf_function fn /\ ssa_form fn /\ dse_safety_agrees s t /\ s.vs_call_ctx = t.vs_call_ctx /\
  s.vs_halted = t.vs_halted /\ dse_occ_safe fn inst s ==>
  dse_occ_safe (clear_nops_function fn) inst t
Proof
  strip_tac >>
  `dse_occ_safe fn inst t` by (irule dse_occ_safe_agrees >> metis_tac[]) >>
  drule cfg_analyze_clear_nops >> strip_tac >>
  gvs[dse_occ_safe_def, bp_analyze_clear_nops] >>
  conj_tac >- metis_tac[] >>
  irule bp_ptrs_bounded_clear_nops >> simp[]
QED

Theorem dse_certificate_clear_nops:
  wf_function fn /\ ssa_form fn /\ dse_run_certificate fn fuel ctx s r ==>
  ?r'. dse_run_certificate (clear_nops_function fn) fuel ctx s r' /\
    !sp. lift_result (dse_equiv sp) (dse_equiv sp) (dse_equiv sp) r r'
Proof
  simp[dse_run_certificate_def] >> strip_tac >>
  drule decorated_run_clear_nops >>
  disch_then (qspec_then `dse_occ_safe (clear_nops_function fn)` mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> irule dse_occ_safe_clear_nops >> simp[] >>
      qexists_tac `u` >> simp[dse_safety_agrees_def, lookup_var_def]) >>
  strip_tac >> goal_assum (drule_at Any) >>
  metis_tac[result_equiv_empty_implies_lift_result_dse_equiv]
QED
