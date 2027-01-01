(*
 * The top frame of a function's run is a
 * frame_reach of the state the run enters with.  Cited by rows 42, 43, 47
 * and 52 for operand definedness at a visit.
 *)
Theory o2TraceFrameReach
Ancestors
  dftGasFromListTraceNames dftGasFromListTraceDefs o1PassLift
  contextCodegenRelProps contextCodegenRel venomExecProofs venomInstProps
  venomExecSemantics venomWf venomInst venomState list arithmetic fnBlockBodySteps

Theorem trace_block_frame_reach:
  !n s. n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
    (!i. get_instruction bb s.vs_inst_idx = SOME i ==> frame_reach ctx fn s0 i s) ==>
    EVERY (\((p,d,id),f,i,t). p = [] ==> f = fn /\ frame_reach ctx fn s0 i t /\
      (wf_function fn ==> i.inst_opcode <> PHI)) (trace_block [] d fuel ctx fn bb s) /\
    (!t. exec_block fuel ctx bb s = OK t ==> ?i u.
      frame_reach ctx fn s0 i u /\ is_terminator i.inst_opcode /\
      step_inst fuel ctx i u = OK t)
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >-
    simp[Once trace_defs, Once exec_block_def] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `frame_reach ctx fn s0 i s` by metis_tac[] >>
  `wf_function fn ==> i.inst_opcode <> PHI` by
    (strip_tac >>
     `bb_well_formed bb` by metis_tac[lookup_block_MEM,wf_function_bb_well_formed] >>
     fs[get_instruction_def,AllCaseEqs()] >>
     qpat_x_assum `EL _ _ = i` (SUBST1_TAC o SYM) >>
     irule phi_prefix_not_phi >> fs[bb_well_formed_def] >> metis_tac[]) >>
  `EVERY (\((p,d,id),f,i,t). p = [] ==> f = fn /\ frame_reach ctx fn s0 i t /\
      (wf_function fn ==> i.inst_opcode <> PHI)) (trace_step [] d fuel ctx fn i s)` by
    (mp_tac (Q.SPECL [`[]`,`d`,`fuel`,`ctx`,`fn`,`i`,`s`] (cj 1 trace_regions)) >>
     simp[EVERY_MEM,pairTheory.FORALL_PROD,frame_below_def] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  drule trace_block_visit >> disch_then (fn th => ONCE_REWRITE_TAC[th]) >>
  ONCE_REWRITE_TAC[exec_block_def] >> simp[] >>
  Cases_on `step_inst fuel ctx i s` >> simp[] >>
  rename1 `step_inst fuel ctx i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >-
    (Cases_on `u.vs_halted` >> simp[] >> metis_tac[]) >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  qabbrev_tac `v = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  first_x_assum (qspec_then `LENGTH bb.bb_instructions - v.vs_inst_idx` mp_tac) >>
  impl_tac >- (fs[Abbr`v`,get_instruction_def,AllCaseEqs()] >> decide_tac) >>
  disch_then (qspec_then `v` mp_tac) >> impl_tac
  >- (simp[Abbr`v`] >> rpt strip_tac >> irule (cj 2 frame_reach_rules) >>
      conj_tac >- (irule lookup_instruction_active >> qexists_tac `bb` >> simp[]) >>
      qexistsl_tac [`fuel`,`i`] >> simp[]) >> simp[]
QED

Theorem trace_blocks_frame_reach:
  !fuel d s.
    (!i t. enters_block fn s t /\ active_inst fn i t ==> frame_reach ctx fn s0 i t) ==>
    EVERY (\((p,d,id),f,i,t). p = [] ==> f = fn /\ frame_reach ctx fn s0 i t /\
      (wf_function fn ==> i.inst_opcode <> PHI)) (trace_blocks [] d fuel ctx fn s)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >- simp[Once trace_defs] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[Once trace_defs] >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  qabbrev_tac `v = u with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `lookup_block v.vs_current_bb fn.fn_blocks = SOME bb` by
    (simp[Abbr`v`] >> metis_tac[eval_phis_preserves_current_bb]) >>
  `enters_block fn s v` by (simp[enters_block_def,Abbr`v`] >> metis_tac[]) >>
  mp_tac (Q.INST [`d` |-> `SUC d`] trace_block_frame_reach) >>
  disch_then (qspecl_then [`LENGTH bb.bb_instructions - v.vs_inst_idx`,`v`] mp_tac) >>
  `v.vs_inst_idx = phi_prefix_length bb.bb_instructions` by simp[Abbr`v`] >>
  impl_tac >- (simp[] >> rpt strip_tac >>
    qpat_x_assum `!i t. enters_block _ _ _ /\ _ ==> _` irule >> simp[] >>
    irule lookup_instruction_active >> qexists_tac `bb` >> simp[]) >>
  strip_tac >> simp[] >> Cases_on `exec_block fuel ctx bb v` >> simp[] >>
  rename1 `exec_block fuel ctx bb v = OK w` >>
  Cases_on `w.vs_halted` >> simp[] >> first_x_assum irule >>
  rpt strip_tac >> irule (cj 3 frame_reach_rules) >> metis_tac[]
QED

(* Every top-frame visit of a function's run is a
   frame_reach of the state trace_function enters with.  Nothing is asked of
   s.  With scfg_frame_operand_defined (under fn_entry_state of that state) it
   gives each visited instruction's operands defined. *)
Theorem trace_function_frame_reach:
  fn_entry_label fn = SOME lbl ==>
  EVERY (\((p,d,id),f,i,t). p = [] ==>
           f = fn /\
           frame_reach ctx fn (s with <|vs_current_bb := lbl; vs_inst_idx := 0|>) i t /\
           (wf_function fn ==> i.inst_opcode <> PHI))
    (trace_function fuel ctx fn s)
Proof
  simp[trace_function_def] >> strip_tac >> irule trace_blocks_frame_reach >>
  metis_tac[cj 1 frame_reach_rules]
QED
