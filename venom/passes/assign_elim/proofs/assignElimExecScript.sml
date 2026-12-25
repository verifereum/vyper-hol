Theory assignElimExec
Ancestors
  venomInstructionLookup gasEvents tailMergeStep instIdxIndep
  assignElimStep assignElimReach assignElimMap
  assignElimDefs passSharedDefs passTransform o1PassLift contextCodegenRel
  venomInst venomFnInstsProofs venomWf venomExecSemantics venomExecProofs venomInstProofs venomState
  stateEquiv stateEquivProps execEquivProofs stateFrame runInstsExecBlockProps
  finite_map list rich_list arithmetic

Triviality exec_suffix_nil:
  DROP s.vs_inst_idx bb.bb_instructions = [] ==>
  exec_block fuel C bb s = Error "block not terminated"
Proof
  simp[Once exec_block_def, get_instruction_def, DROP_EQ_NIL]
QED

Triviality reached_suffix_next:
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  frame_reach C fn s0 i s /\ ~is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK u /\
  DROP (SUC s.vs_inst_idx) bb.bb_instructions = j::xs ==>
  frame_reach C fn s0 j (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> irule (cj 2 frame_reach_rules) >>
  reverse conj_tac >- metis_tac[] >> simp[active_inst_def] >>
  qexists_tac `bb` >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  drule get_instruction_drop >> simp[get_instruction_def, AllCaseEqs()]
QED

Triviality state_equiv_reindex_right:
  state_equiv vars s (t with vs_inst_idx := s.vs_inst_idx) ==>
  state_equiv vars (s with vs_inst_idx := n) (t with vs_inst_idx := n)
Proof
  simp[state_equiv_def, execution_equiv_def, lookup_var_def]
QED

Triviality execution_equiv_reindex_right:
  state_equiv vars s (t with vs_inst_idx := s.vs_inst_idx) ==>
  execution_equiv vars s t
Proof
  simp[state_equiv_def, execution_equiv_def, lookup_var_def]
QED

Triviality reached_head_member:
  DROP n bb.bb_instructions = h::xs ==> MEM h bb.bb_instructions
Proof
  strip_tac >> drule get_instruction_drop >> simp[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]
QED

(* The cursor in the transformed block counts retained instructions. *)
Triviality assign_elim_kept_step_events:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ fn_entry_state fn s0 /\
  frame_reach C fn s0 i s /\ inst_wf i /\ i.inst_opcode <> PHI /\
  state_equiv (FDOM (assign_elim_copy fn)) s (t with vs_inst_idx := s.vs_inst_idx) ==>
  gas_events_step fuel C owner (subst_operands_map (assign_elim_copies fn) i) t =
  gas_events_step fuel C owner i s
Proof
  strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (fs[inst_wf_def] >>
      rename1 `i.inst_operands = Label name :: ops` >>
      qabbrev_tac `mapped = MAP (subst_op_map (assign_elim_copies fn)) ops` >>
      `!op. MEM op ops ==>
        eval_operand (subst_op_map (assign_elim_copies fn) op) s = eval_operand op s /\
        (!v. subst_op_map (assign_elim_copies fn) op = Var v ==>
             v NOTIN FDOM (assign_elim_copy fn))` by
        (rpt strip_tac >>
         `i.inst_opcode <> PHI /\ MEM op i.inst_operands` by simp[] >>
         drule_all assignElimReachTheory.assign_elim_frame_subst_operand >> simp[]) >>
      `eval_operands mapped s = eval_operands ops s` by
        (irule eval_operands_match >> simp[Abbr`mapped`, EL_MAP] >> metis_tac[EL_MEM]) >>
      `!v. MEM (Var v) mapped ==> v NOTIN FDOM (assign_elim_copy fn)` by
        (simp[Abbr`mapped`, MEM_MAP] >> metis_tac[]) >>
      `eval_operands mapped t = eval_operands ops s` by
        metis_tac[stateEquivProofsTheory.eval_operands_state_equiv, eval_ops_inst_idx] >>
      `!callee args. setup_callee callee args t = setup_callee callee args s` by
        (rpt gen_tac >>
         drule (GEN_ALL stateEquivProofsTheory.setup_callee_state_equiv) >>
         simp[setup_callee_def]) >>
      simp[gas_events_step_def, decode_invoke_def, subst_operands_map_def,
           subst_op_map_def, GSYM markerTheory.Abbrev_def] >>
      Cases_on `lookup_function name C.ctx_functions` >> simp[] >>
      Cases_on `eval_operands ops s` >> simp[]) >>
  simp[gas_events_step_def, subst_operands_map_def]
QED

Theorem assign_elim_exec_suffix_events:
  !xs fn bb bb' s t C fuel s0.
    wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ fn_inst_wf fn /\
    fn_entry_state fn s0 /\ MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    DROP s.vs_inst_idx bb.bb_instructions = xs /\
    DROP t.vs_inst_idx bb'.bb_instructions =
      FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) xs) /\
    EVERY (\i. i.inst_opcode <> PHI) xs /\
    (!i rest. xs = i::rest ==> frame_reach C fn s0 i s) /\
    state_equiv (FDOM (assign_elim_copy fn)) s (t with vs_inst_idx := s.vs_inst_idx) ==>
    (?extra.
       gas_events_block fuel C owner bb' t = gas_events_block fuel C owner bb s ++ extra /\
       ((?e. exec_block fuel C bb s = Error e) \/ extra = [])) /\
    ((?e. exec_block fuel C bb s = Error e) \/
     lift_result (\u v. state_equiv (FDOM (assign_elim_copy fn)) u (v with vs_inst_idx := u.vs_inst_idx))
       (execution_equiv (FDOM (assign_elim_copy fn))) (execution_equiv (FDOM (assign_elim_copy fn)))
       (exec_block fuel C bb s) (exec_block fuel C bb' t)) /\
    (!u. exec_block fuel C bb s = OK u ==>
      ?i p. frame_reach C fn s0 i p /\ is_terminator i.inst_opcode /\ step_inst fuel C i p = OK u /\ ~u.vs_halted)
Proof
  Induct >-
    (rpt gen_tac >> strip_tac >>
     `exec_block fuel C bb s = Error "block not terminated"` by metis_tac[exec_suffix_nil] >>
     fs[DROP_EQ_NIL] >>
     simp[Once gas_events_block_def, get_instruction_def] >>
     simp[Once gas_events_block_def, get_instruction_def]) >>
  rpt gen_tac >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME h /\ DROP (SUC s.vs_inst_idx) bb.bb_instructions = xs` by
    metis_tac[get_instruction_drop] >>
  `MEM h bb.bb_instructions` by metis_tac[reached_head_member] >>
  `frame_reach C fn s0 h s /\ h.inst_opcode <> PHI /\ EVERY (\i. i.inst_opcode <> PHI) xs` by gvs[] >>
  `inst_wf h` by (gvs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `!u. step_inst fuel C h s = OK u /\ ~is_terminator h.inst_opcode ==>
       (~(xs = []) ==> !i rest. xs = i::rest ==> frame_reach C fn s0 i (u with vs_inst_idx := SUC s.vs_inst_idx))` by
    (rpt strip_tac >> irule reached_suffix_next >> metis_tac[]) >>
  Cases_on `is_forwardable_assign (phi_used_vars fn) h`
  >- (`MEM h (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
      `~is_terminator h.inst_opcode` by metis_tac[assign_elim_forwardable_shape, EVAL ``is_terminator ASSIGN``] >>
      `h.inst_opcode = ASSIGN` by metis_tac[assign_elim_forwardable_shape] >>
      drule_all assign_elim_forwardable_step >>
      disch_then (qspecl_then [`s`, `fuel`, `C`] strip_assume_tac)
      >- (`exec_block fuel C bb s = Error e` by simp[Once exec_block_def] >>
          `gas_events_block fuel C owner bb s = []` by
            simp[Once gas_events_block_def, gas_events_step_def] >>
          simp[]) >>
      rename1 `step_inst fuel C h s = OK u` >>
      `exec_block fuel C bb s = exec_block fuel C bb (u with vs_inst_idx := SUC s.vs_inst_idx)` by simp[Once exec_block_def] >>
      `gas_events_block fuel C owner bb s =
        gas_events_block fuel C owner bb (u with vs_inst_idx := SUC s.vs_inst_idx)` by
        simp[Once gas_events_block_def, gas_events_step_def] >>
      simp[] >>
      `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      `state_equiv (FDOM (assign_elim_copy fn)) u (t with vs_inst_idx := u.vs_inst_idx)` by
        metis_tac[state_equiv_sym, state_equiv_trans, state_equiv_def] >>
      `state_equiv (FDOM (assign_elim_copy fn)) (u with vs_inst_idx := SUC s.vs_inst_idx)
         (t with vs_inst_idx := SUC s.vs_inst_idx)` by metis_tac[state_equiv_reindex_right] >>
      first_x_assum (qspecl_then [`fn`,`bb`,`bb'`,`u with vs_inst_idx := SUC s.vs_inst_idx`,`t`,`C`,`fuel`,`s0`] mp_tac) >>
      simp[assign_elim_inst_def] >> metis_tac[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME (subst_operands_map (assign_elim_copies fn) h) /\
   DROP (SUC t.vs_inst_idx) bb'.bb_instructions = FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) xs)` by
    (irule get_instruction_drop >> gvs[assign_elim_inst_def]) >>
  drule_all assign_elim_reached_subst_step >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  `lift_result (\u v. state_equiv (FDOM (assign_elim_copy fn)) u (v with vs_inst_idx := u.vs_inst_idx))
    (execution_equiv (FDOM (assign_elim_copy fn))) (execution_equiv (FDOM (assign_elim_copy fn)))
    (step_inst fuel C h s) (step_inst fuel C (subst_operands_map (assign_elim_copies fn) h) t)` by
    (rewrite_tac[GSYM assign_elim_result_idx_equiv] >>
     qpat_x_assum `step_inst fuel C (subst_operands_map _ h) s = _` (REWRITE_TAC o single o SYM) >>
     irule assign_elim_step_idx_equiv >> simp[]) >>
  `gas_events_step fuel C owner (subst_operands_map (assign_elim_copies fn) h) t =
    gas_events_step fuel C owner h s` by metis_tac[assign_elim_kept_step_events] >>
  `(subst_operands_map (assign_elim_copies fn) h).inst_opcode = h.inst_opcode` by simp[subst_operands_map_def] >>
  once_rewrite_tac[exec_block_def, gas_events_block_def] >> simp[] >>
  Cases_on `step_inst fuel C h s` >>
  Cases_on `step_inst fuel C (subst_operands_map (assign_elim_copies fn) h) t` >>
  gvs[lift_result_def] >>
  rename1 `state_equiv _ post_src (post_tgt with vs_inst_idx := post_src.vs_inst_idx)` >>
  `post_src.vs_halted = post_tgt.vs_halted` by gvs[state_equiv_def, execution_equiv_def] >>
  Cases_on `is_terminator h.inst_opcode` >> simp[]
  >- (Cases_on `post_tgt.vs_halted` >> gvs[lift_result_def]
      >- metis_tac[execution_equiv_reindex_right] >>
      qexistsl [`h`,`s`] >> simp[]) >>
  `post_src.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `state_equiv (FDOM (assign_elim_copy fn)) (post_src with vs_inst_idx := SUC s.vs_inst_idx)
    ((post_tgt with vs_inst_idx := SUC t.vs_inst_idx) with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[state_equiv_reindex_right] >>
  first_x_assum (qspecl_then [`fn`,`bb`,`bb'`,`post_src with vs_inst_idx := SUC s.vs_inst_idx`,
    `post_tgt with vs_inst_idx := SUC t.vs_inst_idx`,`C`,`fuel`,`s0`] mp_tac) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- (rpt strip_tac >> irule reached_suffix_next >> metis_tac[]) >>
      irule state_equiv_reindex_right >> simp[]) >> simp[] >>
  metis_tac[APPEND_ASSOC]
QED

Theorem assign_elim_exec_suffix:
  !xs fn bb bb' s t C fuel s0.
    wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ fn_inst_wf fn /\
    fn_entry_state fn s0 /\ MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    DROP s.vs_inst_idx bb.bb_instructions = xs /\
    DROP t.vs_inst_idx bb'.bb_instructions =
      FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) xs) /\
    EVERY (\i. i.inst_opcode <> PHI) xs /\
    (!i rest. xs = i::rest ==> frame_reach C fn s0 i s) /\
    state_equiv (FDOM (assign_elim_copy fn)) s (t with vs_inst_idx := s.vs_inst_idx) ==>
    ((?e. exec_block fuel C bb s = Error e) \/
     lift_result (\u v. state_equiv (FDOM (assign_elim_copy fn)) u (v with vs_inst_idx := u.vs_inst_idx))
       (execution_equiv (FDOM (assign_elim_copy fn))) (execution_equiv (FDOM (assign_elim_copy fn)))
       (exec_block fuel C bb s) (exec_block fuel C bb' t)) /\
    (!u. exec_block fuel C bb s = OK u ==>
      ?i p. frame_reach C fn s0 i p /\ is_terminator i.inst_opcode /\ step_inst fuel C i p = OK u /\ ~u.vs_halted)
Proof
  metis_tac[assign_elim_exec_suffix_events]
QED
