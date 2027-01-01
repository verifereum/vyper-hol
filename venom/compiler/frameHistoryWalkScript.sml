Theory frameHistoryWalk
Ancestors
  venomExecSemantics frameExecutionHistory o1ContractSimplifyCfgSrcFrame
  contextCodegenRel venomInst venomInstProofs venomExecProofs
  list rich_list arithmetic finite_map pred_set

Overload history_block_reach[local] =
  ``\vs C stk PG G tn fn s hs prefix.
    !s1 inst. enters_block fn s s1 /\ active_inst fn inst s1 ==>
      frame_history vs C stk PG G tn fn inst s1 hs (prefix ++ [(inst,s1)])``

(* tn2 is the taint record at a returning instruction of the callee whose
   caller waits at INVOKE i, in a state that agrees with s. *)
Definition scfg_ret_taint_def:
  scfg_ret_taint vs X i s PG G tn tn2 <=>
    ?s0 stk caller hs h fr PGc Gc callee rinst sr hr n ret s_end.
      scfg_data_agree s0 s /\
      frame_history vs X stk PG G tn caller i s0 hs h /\
      frame_history vs X (fr::stk) PGc Gc tn2 callee rinst sr (h::hs) hr /\
      fr.cf_fn = caller /\ fr.cf_inst = i /\ fr.cf_state = s0 /\
      fr.cf_params = PG /\ fr.cf_prov = G /\ fr.cf_tvar = tn.t_var /\
      step_inst n X rinst sr = IntRet ret s_end
End

(* The successful run induction retains each suspended history and appends
   the caller's next point after a completed invocation.  A step's ghosts are
   named: at an INVOKE the taints are the callee's at its return. *)
Theorem history_walk_mutual:
  (!fuel C inst s vs stk PG G tn fn hs h s'.
     frame_history vs C stk PG G tn fn inst s hs h /\
     active_inst fn inst s /\ ~is_terminator inst.inst_opcode /\
     step_inst fuel C inst s = OK s' ==>
     ?G' tn'.
       (if inst.inst_opcode = INVOKE then
          G' = DRESTRICT G (COMPL (set inst.inst_outputs)) /\
          ?tn2. scfg_ret_taint vs C inst s PG G tn tn2 /\
                tn' = tn2 with t_var :=
                        DRESTRICT tn.t_var (COMPL (set inst.inst_outputs))
        else G' = step_prov PG G inst s' /\ tn' = step_taint inst s s' tn) /\
       !inst'.
       active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
       frame_history vs C stk PG G' tn' fn inst'
         (s' with vs_inst_idx := SUC s.vs_inst_idx) hs
         (h ++ [(inst',s' with vs_inst_idx := SUC s.vs_inst_idx)])) /\
  (!fuel C bb s vs stk PG G tn fn hs h r.
     frame_history vs C stk PG G tn fn
       (EL s.vs_inst_idx bb.bb_instructions) s hs h /\
     MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
     s.vs_inst_idx < LENGTH bb.bb_instructions /\ exec_block fuel C bb s = r ==>
     (!s'. r = OK s' ==> ?G' tn' prefix.
       history_block_reach vs C stk PG G' tn' fn s' hs prefix) /\
     (!v se. r = IntRet v se ==>
       ?G' tn' rinst sr hr fuel'.
         frame_history vs C stk PG G' tn' fn rinst sr hs hr /\
         active_inst fn rinst sr /\ step_inst fuel' C rinst sr = IntRet v se)) /\
  (!fuel C fn s vs stk PG G tn hs prefix v se.
     history_block_reach vs C stk PG G tn fn s hs prefix /\
     run_blocks fuel C fn s = IntRet v se ==>
     ?G' tn' rinst sr hr fuel'.
       frame_history vs C stk PG G' tn' fn rinst sr hs hr /\
       active_inst fn rinst sr /\ step_inst fuel' C rinst sr = IntRet v se)
Proof
  ho_match_mp_tac run_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume history_walk_mutual[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
      simp[Once step_inst_def] >> strip_tac >>
      gvs[AllCaseEqs()] >>
      qabbrev_tac `saved = <|cf_fn := fn; cf_inst := inst; cf_state := s;
                            cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
      `history_block_reach vs C (saved::stk) (MAP (op_prov G) arg_ops)
        FEMPTY (tn with t_var := FEMPTY) callee_fn callee_s (h::hs) []` by
        (rpt strip_tac >> fs[Abbr `saved`] >>
         irule (cj 4 frame_history_rules) >> goal_assum (drule_at Any) >>
         simp[] >> metis_tac[]) >>
      first_x_assum drule >> strip_tac >>
      rename1 `step_inst fuel' C rinst sr = IntRet ret callee_final` >>
      qexists_tac `tn' with t_var := DRESTRICT tn.t_var (COMPL (set inst.inst_outputs))` >>
      conj_tac
      >- (qexists_tac `tn'` >> simp[] >> PURE_ONCE_REWRITE_TAC [scfg_ret_taint_def] >>
          qexistsl [`s`, `stk`, `fn`, `hs`, `h`, `saved`,
            `MAP (op_prov G) arg_ops`, `G'`, `callee_fn`,
            `rinst`, `sr`, `hr`, `fuel'`, `ret`, `callee_final`] >>
          simp[Abbr `saved`]) >>
      rpt strip_tac >>
      drule (cj 5 frame_history_rules) >> simp[Abbr `saved`] >>
      disch_then irule >> goal_assum (drule_at Any) >> simp[] >>
      metis_tac[])
  >> simp[] >> rpt strip_tac >> irule (cj 2 frame_history_rules) >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Resume history_walk_mutual[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `active_inst fn (EL s.vs_inst_idx bb.bb_instructions) s` by
    (simp[active_inst_def] >> metis_tac[]) >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def, get_instruction_def] >>
  Cases_on `step_inst fuel C (EL s.vs_inst_idx bb.bb_instructions) s` >>
  simp[] >> strip_tac >> gvs[]
  >- (Cases_on `is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode`
      >- (gvs[AllCaseEqs()] >> rpt strip_tac >>
          qexistsl [`entry_prov fn v G`, `entry_taint_vars fn v tn`, `h`] >>
          rpt strip_tac >> irule (cj 3 frame_history_rules) >>
          goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
      drule_all step_preserves_control_flow >> strip_tac >>
      Cases_on `SUC s.vs_inst_idx < LENGTH bb.bb_instructions`
      >- (gvs[get_instruction_def] >>
          qpat_x_assum `!vs stk PG G tn fn hs h. _ ==> ?G' tn'. _`
            drule_all >> strip_tac >>
          `active_inst fn (EL (SUC s.vs_inst_idx) bb.bb_instructions)
             (v with vs_inst_idx := SUC s.vs_inst_idx)` by
            (simp[active_inst_def] >> metis_tac[]) >>
          first_x_assum drule >> strip_tac >>
          first_x_assum drule_all >> simp[]) >>
      conj_tac >> simp[Once exec_block_def, get_instruction_def]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Resume history_walk_mutual[run]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `run_blocks _ _ _ _ = _` mp_tac >>
  simp[Once run_blocks_def] >>
  Cases_on `fuel` >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac
    eval_phis_ok_or_error_defs >> simp[] >> strip_tac >>
  gvs[AllCaseEqs()] >>
  rename1 `eval_phis s bb.bb_instructions = OK sphi` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = sphi.vs_current_bb` by
    (drule eval_phis_preserves_current_bb >>
     metis_tac[lookup_block_MEM, lookup_block_label]) >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >> gvs[Once exec_block_def, get_instruction_def]) >>
  (`active_inst fn (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
          (sphi with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
        (simp[active_inst_def] >> metis_tac[]) >>
      `frame_history vs C stk PG G tn fn
         (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
         (sphi with vs_inst_idx := phi_prefix_length bb.bb_instructions) hs
         (prefix ++ [(EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions,
                       sphi with vs_inst_idx := phi_prefix_length bb.bb_instructions)])` by
        (first_x_assum irule >> simp[enters_block_def] >> metis_tac[]) >>
      first_x_assum drule_all >> strip_tac >> metis_tac[])
QED

Finalise history_walk_mutual
