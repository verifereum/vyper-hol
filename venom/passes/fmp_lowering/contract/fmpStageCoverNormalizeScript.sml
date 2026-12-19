(* Advance source-only restores before recording a coverage endpoint. *)
Theory fmpStageCoverNormalize
Ancestors
  fmpStageCoverInv fmpStageCoverBack fmpStageOpBase fmpStageSourceRestore
  fmpStageRel fmpRestoreEraseProps fmpRestoreRuntime
  o1LowerDloadReadiness o1PassContract ptrDiscipline contextCodegenRel venomExecSemantics
  venomFnInstsProofs venomInst venomState finite_map words list

Theorem fmp_cov_from_endpoint:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C stk PG G tn fn inst s /\
  ~s.vs_halted /\
  (restored ==> MEM inst.inst_opcode [DALLOCA; INVOKE] \/ is_terminator inst.inst_opcode) /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom restored
    stk PG G tn fn s lo u ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_cov_stack C' stk ts stk' /\
  t.vs_current_bb = u.vs_current_bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  t.vs_inst_idx <= u.vs_inst_idx /\
  (!k. fmp_target_run k C' fn.fn_name t (u.vs_inst_idx - t.vs_inst_idx) u) /\
  (!i. t.vs_inst_idx <= i /\ i < u.vs_inst_idx ==>
       i < LENGTH bb'.bb_instructions /\
       fmp_inserted_op (EL i bb'.bb_instructions).inst_opcode) ==>
  fmp_cov D C C' vs vs' fmp eom stk' fn' t
Proof
  `!n G0 tn0 inst0 s0 sm0 restored0.
      n = LENGTH (fn_insts fn) - s0.vs_inst_idx /\
      fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
      frame_reachable F vs C stk PG G0 tn0 fn inst0 s0 /\
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C stk PG G0 tn0 fn inst0 s0 /\
      active_inst fn inst0 s0 /\ ~s0.vs_halted /\
      (restored0 ==> MEM inst0.inst_opcode [DALLOCA; INVOKE] \/
                     is_terminator inst0.inst_opcode) /\
      fmp_stage_rel D C' sm0 (w2n vs'.vs_initial_fmp)
        (w2n fmp) eom restored0 stk PG G0 tn0 fn s0 lo u ts ==>
      ?G1 tn1 inst1 s1 sm1 restored1.
        frame_reachable F vs C stk PG G1 tn1 fn inst1 s1 /\
        frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C stk PG G1 tn1 fn inst1 s1 /\
        active_inst fn inst1 s1 /\ ~s1.vs_halted /\
        inst1.inst_opcode <> SETFMP /\
        (restored1 ==> MEM inst1.inst_opcode [DALLOCA; INVOKE] \/
                       is_terminator inst1.inst_opcode) /\
        fmp_stage_rel D C' sm1 (w2n vs'.vs_initial_fmp)
          (w2n fmp) eom restored1 stk PG G1 tn1 fn s1 lo u ts`
    suffices_by
      (disch_then (qspecl_then [`LENGTH (fn_insts fn) - s.vs_inst_idx`,
                                 `G`,`tn`,`inst`,`s`,`sm`,`restored`]
                     assume_tac) >> strip_tac >>
       qpat_x_assum `_ ==> ?G1 tn1 inst1 s1 sm1 restored1. _` mp_tac >>
       simp[] >> strip_tac >>
       pure_rewrite_tac[fmp_cov_def] >> disj1_tac >>
       qexistsl_tac [`stk`,`PG`,`G1`,`tn1`,`fn`,`inst1`,`s1`,`sm1`,
                     `lo`,`u`,`ts`,`restored1`,`bb'`] >> simp[]) >>
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  Cases_on `inst0.inst_opcode = SETFMP` >-
    (`~restored0 /\ ~is_terminator inst0.inst_opcode /\
       inst0.inst_opcode <> INVOKE /\ inst0.inst_opcode <> PHI` by
       fs[is_terminator_def] >>
     drule_all fmp_stage_frame_facts >> strip_tac >>
     drule_all fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_restore >>
     strip_tac >>
     `MEM (Var v) inst0.inst_operands` by simp[] >>
     `?value. lookup_var v s0 = SOME value` by
       (imp_res_tac fmp_stage_src_defined >>
        Cases_on `lookup_var v s0` >> fs[]) >>
     pop_assum strip_assume_tac >>
     qabbrev_tac `post = s0 with vs_fmp := value` >>
     `step_inst 0 C inst0 s0 = OK post` by
       (simp[step_inst_non_invoke] >>
        drule_all fmpRestoreRuntimeTheory.setfmp_var_execution >>
        simp[Abbr `post`]) >>
     `wf_function fn` by fs[o1_fn_shape_def] >>
     `post.vs_current_bb = s0.vs_current_bb` by simp[Abbr `post`] >>
     drule_all ld_nonterminator_successor >> strip_tac >>
     `frame_reachable F vs C stk PG (step_prov PG G0 inst0 post)
       (step_taint inst0 s0 post tn0) fn inst2
       (post with vs_inst_idx := SUC s0.vs_inst_idx)` by
       metis_tac[(SIMP_RULE (srw_ss()) [] (Q.SPEC `F` frame_reachable_next))] >>
     `~decode_stop G0 tn0 fn s0` by
       (mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `s0`, `inst` |-> `inst0`, `G` |-> `G0`,
                         `tn` |-> `tn0`] decodeStopReachTheory.decode_frame_window) >>
        simp[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
     `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
       vs C stk PG (step_prov PG G0 inst0 post) (step_taint inst0 s0 post tn0) fn inst2
       (post with vs_inst_idx := SUC s0.vs_inst_idx)` by
       (irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `F` frame_reachable_while_next)) >> simp[] >> metis_tac[]) >>
     `~(post with vs_inst_idx := SUC s0.vs_inst_idx).vs_halted` by
       simp[Abbr `post`] >>
     `fmp_stage_rel D C' sm0 (w2n vs'.vs_initial_fmp)
       (w2n fmp) eom F stk PG G0 tn0 fn s0 lo u ts` by
       (qpat_assum `~restored0` (fn th =>
          qpat_assum `fmp_stage_rel _ _ _ _ _ _ restored0 _ _ _ _ _ _ _ _ _`
            (ACCEPT_TAC o PURE_REWRITE_RULE [EQF_INTRO th]))) >>
     drule_all (SRULE [] (Q.INST
       [`fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n fmp`]
       fmp_stage_source_restore_stutter)) >> strip_tac >>
     `SUC s0.vs_inst_idx < LENGTH (fn_insts fn)` by
       (qpat_assum `active_inst fn inst2 _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [active_inst_def]) >>
        qpat_assum `MEM bb fn.fn_blocks`
          (strip_assume_tac o MATCH_MP (iffLR MEM_SPLIT)) >>
        simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
             MAP_APPEND, FLAT_APPEND] >>
        decide_tac) >>
     qpat_x_assum `!m. m < n ==> _`
       (qspec_then `LENGTH (fn_insts fn) - SUC s0.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspecl_then
       [`step_prov PG G0 inst0 post`, `step_taint inst0 s0 post tn0`,
        `inst2`, `post with vs_inst_idx := SUC s0.vs_inst_idx`,
        `DRESTRICT sm0 {key | FST key + SND key <= w2n post.vs_fmp /\
                              sm0 ' key <> (r.fr_lo,r.fr_site)}`, `F`]
       mp_tac) >> simp[]) >>
  qexistsl_tac [`G0`,`tn0`,`inst0`,`s0`,`sm0`,`restored0`] >> simp[]
QED
