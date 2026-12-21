(* One checked execution for the reason encoder's four-instruction head. *)
Theory bodyFullRaiseReasonHead
Ancestors
  stmtReasonMemory revertReasonPrefixBoundaryPtr entrySinkExtraction[qualified] revertReasonCopyPtr[qualified]
  revertReasonLayout revertReasonPrefixPtr
  fragGasSeqPtr instSeqPtrLo fragGasOriginPtrLoop
  venomInst venomState list rich_list arithmetic

Theorem reason_head_origin_ptr_path:
  MEM (mk_inst id ALLOCA [Lit (n2w (64 + M))] ["%" ++ toString v])
    (fn_insts func) /\
  MEM (mk_inst (id + 3) ALLOCA [Lit (n2w M)] ["%" ++ toString (v + 2)])
    (fn_insts func) /\
  64 + M < dimword (:256) /\
  alloca_room ctx func s /\ alloca_next_valid s /\
  (!x. FLOOKUP s.vs_allocas id = SOME x ==> SND x = 64 + M) /\
  (!x. FLOOKUP s.vs_allocas (id + 3) = SOME x ==> SND x = M) /\
  stmt_state_rel H0 ctx func cenv cx es s /\
  ~s.vs_halted /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  isPREFIX (reason_head id v M) (DROP s.vs_inst_idx bb.bb_instructions) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next ==>
  ?t Gf tnf B TP.
    run_inst_seq (reason_head id v M) s = OK t /\
    run_inst_seq_mem_ok (reason_head id v M) s /\
    (!D. inst_seq_ptr F D lo ctx func PG G tn (reason_head id v M) s Gf tnf /\
      gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
        (OK (t with vs_inst_idx := s.vs_inst_idx + 4),Gf,tnf)) /\
    lookup_var ("%" ++ toString v) t = SOME (n2w B) /\
    lookup_var ("%" ++ toString (v + 1)) t = SOME (n2w (B + 32)) /\
    lookup_var ("%" ++ toString (v + 2)) t = SOME (n2w TP) /\
    (!x. x <> "%" ++ toString v /\ x <> "%" ++ toString (v + 1) /\
         x <> "%" ++ toString (v + 2) ==> lookup_var x t = lookup_var x s) /\
    FLOOKUP t.vs_allocas id = SOME (B,64 + M) /\
    FLOOKUP t.vs_allocas (id + 3) = SOME (TP,M) /\
    (!a. a <> id /\ a <> id + 3 ==>
      FLOOKUP t.vs_allocas a = FLOOKUP s.vs_allocas a) /\
    (FLOOKUP s.vs_allocas id = NONE ==> B = s.vs_alloca_next) /\
    (FLOOKUP s.vs_allocas (id + 3) = NONE ==> s.vs_alloca_next <= TP) /\
    B + 64 + M <= t.vs_alloca_next /\ TP + M <= t.vs_alloca_next /\
    s.vs_alloca_next <= t.vs_alloca_next /\ alloca_room ctx func t /\
    (!i. B <= i /\ i < B + 32 ==> i NOTIN tnf.t_mem) /\
    (!a. a + 32 <= B \/ B + 32 <= a ==> mload a t = mload a s) /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx /\
    t.vs_halted = s.vs_halted /\
    (!x. FLOOKUP s.vs_allocas id = SOME x ==> B = FST x) /\
    (!x. FLOOKUP s.vs_allocas (id + 3) = SOME x ==> TP = FST x) /\
    (fn_inst_ids_distinct func /\
     (!k. k < 2 ==> not_local_ptr cenv es.scopes ("%" ++ toString (v+k))) ==>
     ptr_covers Gf tnf ("%" ++ toString v) t (64+M) /\
     ptr_covers Gf tnf ("%" ++ toString (v+1)) t (32+M) /\
     ptr_covers Gf tnf ("%" ++ toString (v+2)) t M)
Proof
  strip_tac >>
  drule_all reason_head_run_mem >>
  disch_then (qx_choosel_then [`B`,`TP`] strip_assume_tac) >>
  rename1 `run_inst_seq (reason_head id v M) s = OK t` >>
  `reason_head id v M = revert_reason_prefix id v M` by
    simp[reason_head_def, revert_reason_prefix_def] >>
  fs[] >>
  `?Gf tnf. inst_seq_ptr F ARB 0 ctx func PG G tn
     (reason_head id v M) s Gf tnf` by
    (drule_at (Pat `run_inst_seq _ _ = _`) revert_reason_prefix_checked_path >>
     simp[] >> metis_tac[]) >>
  `!D. inst_seq_ptr F D 0 ctx func PG G tn (reason_head id v M) s Gf tnf` by
    (gen_tac >>
     drule_at (Pat `run_inst_seq _ _ = _`) revert_reason_prefix_checked_path >>
     simp[] >> metis_tac[inst_seq_ptr_ghost_unique]) >>
  `!D. inst_seq_ptr F D lo ctx func PG G tn (reason_head id v M) s Gf tnf` by
    (gen_tac >> irule inst_seq_ptr_zero_to_lo >> simp[] >>
     qexists_tac `D` >> simp[]) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := s.vs_inst_idx+4),Gf,tnf)` by
    (gen_tac >>
     `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
        (reason_head id v M)` by
       simp[reason_head_def, revert_reason_prefix_def, mk_inst_def, is_terminator_def] >>
     qpat_assum `reason_head _ _ _ = _`
       (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
     `EVERY (\i. i.inst_opcode <> DALLOCA) (revert_reason_prefix id v M)` by
       simp[revert_reason_prefix_def, mk_inst_def] >>
     `(ctx_has_dalloca ctx ==>
       !pre i post u. revert_reason_prefix id v M = pre ++ i::post /\
         run_inst_seq pre s = OK u ==> dalloca_no_wrap i u /\
         (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u))` by
       (rpt strip_tac >> qsuff_tac `i.inst_opcode <> DALLOCA` >- simp[] >>
        fs[EVERY_APPEND]) >>
     first_assum (qspec_then `D` assume_tac) >>
     drule_all run_inst_seq_gas_origin_ptr_path >>
     simp[revert_reason_prefix_def, mk_inst_def]) >>
  qexistsl_tac [`Gf`,`tnf`] >>
  qpat_assum `reason_head _ _ _ = _`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  simp[] >> conj_tac >-
    (qpat_assum `run_inst_seq _ s = OK t`
       (assume_tac o REWRITE_RULE [revert_reason_prefix_def]) >>
     qmatch_asmsub_abbrev_tac `run_inst_seq [ia;im;ip;it] s` >>
     drule run_inst_seq_four_endpoint >> strip_tac >>
     `alloca_inv s` by
       (drule stateRelProjTheory.stmt_state_rel_local_ptrs_alloca >> simp[]) >>
     `alloca_inv t` by
       (drule_all abiPathAllocInvTheory.run_inst_seq_alloca_inv >> simp[]) >>
     `!i. B <= i /\ i < B + 32 ==> ~(TP <= i /\ i < TP+M)` by
       (qpat_assum `alloca_inv t` (mp_tac o REWRITE_RULE
          [venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.allocas_non_overlapping_def]) >>
        disch_then (qspecl_then [`id`,`id+3`,`B`,`M+64`,`TP`,`M`] mp_tac o CONJUNCT1) >>
        simp[] >> decide_tac) >>
     `?b. FLOOKUP s1.vs_allocas id = SOME (b,M+64) /\
          b + (M+64) < dimword (:256) /\
          eval_operand (Var ("%" ++ toString v)) s1 = SOME (n2w b)` by
       (fs[Abbr `ia`] >> drule_all allocationPtrTheory.alloca_step_site >>
        simp[AC ADD_ASSOC ADD_COMM]) >>
     `FLOOKUP t.vs_allocas id = SOME (b,M+64)` by
       (irule abiPathAllocRecordsTheory.run_inst_seq_lookup_old >>
        qexistsl_tac [`[im;ip;it]`,`s1`] >> simp[exprLoweringPropsTheory.run_inst_seq_def]) >>
     `b = B` by fs[] >>
     `w2n (n2w b : bytes32) = B` by
       (simp[wordsTheory.w2n_n2w] >> decide_tac) >>
     qabbrev_tac `tn1 = step_taint ia s s1 tn` >>
     qabbrev_tac `tn2 = step_taint im s1 s2 tn1` >>
     qabbrev_tac `tn3 = step_taint ip s2 s3 tn2` >>
     `tnf = step_taint it s3 t tn3` by
       (`inst_seq_ptr F ARB 0 ctx func PG G tn [ia;im;ip;it] s Gf tnf` by
           simp[Abbr `ia`, Abbr `im`, Abbr `ip`, Abbr `it`, GSYM revert_reason_prefix_def] >>
        irule (cj 2 inst_seq_ptr_four_endpoint) >>
        goal_assum (drule_at (Pat `inst_seq_ptr F _ _ _ _ _ _ _ _ _ _ _`)) >>
        simp[Abbr `ia`, Abbr `im`, Abbr `ip`, Abbr `it`, Abbr `tn1`,
             Abbr `tn2`, Abbr `tn3`, mk_inst_def, is_terminator_def] >>
        qexistsl_tac [`s2`,`s3`,`t`] >> fs[mk_inst_def, AC ADD_ASSOC ADD_COMM]) >>
     `tnf.t_mem SUBSET tn3.t_mem UNION {i | TP <= i /\ i < TP+M}` by
       (fs[Abbr `it`] >>
        drule_at (Pat `step_inst_base _ _ = _`)
          revertReasonPrefixFramePtrTheory.alloca_step_memory_taint_bound >>
        simp[] >> disch_then irule >> decide_tac) >>
     `tn3.t_mem = tn2.t_mem` by
       (simp[Abbr `tn3`, Abbr `ip`] >>
        irule revertReasonPrefixFramePtrTheory.add_step_memory_taint_frame >>
        first_assum ACCEPT_TAC) >>
     rpt strip_tac >>
     `i NOTIN tn2.t_mem` by
       (simp[Abbr `tn2`, Abbr `im`] >> irule fragExecPtrTheory.mstore_word_clean >>
        simp[ptrDisciplineTheory.op_taint_def] >>
        conj_tac >- (qexists_tac `n2w b : bytes32` >> gvs[]) >>
        simp[eval_operand_def]) >>
     `~(TP <= i /\ i < TP+M)` by
       (qpat_assum `!i. B <= i /\ _ ==> _` (qspec_then `i` mp_tac) >> simp[]) >>
     qpat_x_assum `_ SUBSET _` (mp_tac o REWRITE_RULE [pred_setTheory.SUBSET_DEF]) >>
     disch_then (qspec_then `i` mp_tac) >>
     gvs[pred_setTheory.IN_UNION, AC ADD_ASSOC ADD_COMM]) >>
  simp[] >> strip_tac >>
  drule_at (Pat `run_inst_seq _ _ = _`) revert_reason_prefix_covers >>
  simp[ADD_COMM] >> metis_tac[]
QED
