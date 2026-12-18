Theory functionInlinerSiteReachBranch
Ancestors
  runtimeProvenanceSources
  functionInlinerSiteReachOrdinaryPost functionInlinerSiteReachOrdinaryPack
  functionInlinerSiteReachSync functionInlinerSiteReplayAdvance functionInlinerSiteRun
  functionInlinerPhiTransport functionInlinerSiteStep functionInlinerSiteRel functionInlinerContract
  lowerDloadNormalJump o1LowerDloadEntryFetch o1LowerDloadOccurrence frameOriginHistoryPreservation
  contextCodegenRel contextCodegenRelProps venomExecSemantics venomExecProofs
  ptrDiscipline ptrPhiUpdate simplifyCfgFragments venomWf venomState
  functionInlinerSiteGuard frameExecutionPrefix venomInst
  unitTransformDefs unitShapeDefs finite_map pred_set list words arithmetic

(* Even a well-formed default (non-label) DJMP operand list cannot make
   a successful dynamic jump: an in-range table has at least one label. *)
Theorem inl_reach_shaped_branch:
  is_terminator j.inst_opcode /\ label_positions_ok j /\
  step_inst fuel C j t = OK tp ==>
  j.inst_opcode = JMP \/ j.inst_opcode = JNZ
Proof
  strip_tac >> drule_all ld_successful_terminator_branch >> simp[] >>
  strip_tac >> fs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(), LET_THM] >>
  fs[label_positions_ok_def] >>
  Cases_on `label_ops`
  >- gvs[extract_labels_def] >>
  Cases_on `h` >> gvs[extract_labels_def, stackPlanTypesTheory.is_label_operand_def]
QED

(* A matched ordinary edge has the same selector value. Decode target
   success first, then use the existing forward branch simulator. *)
Theorem inl_reach_branch_edge:
  inl_R lo D tn sites dyn ids (f::fs) t /\
  (i.inst_opcode = JMP /\ i.inst_operands = [Label a] /\
     j.inst_operands = [Label (ren a)] \/
   i.inst_opcode = JNZ /\ ?sc tc b x.
     i.inst_operands = [sc; Label a; Label b] /\
     j.inst_operands = [tc; Label (ren a); Label (ren b)] /\
     eval_operand sc f.if_state = SOME x /\ eval_operand tc t = SOME x) /\
  i.inst_opcode = j.inst_opcode /\ step_inst fuel C' j t = OK tp ==>
  ?l. step_inst 0 C i f.if_state = OK (jump_to l f.if_state) /\
      tp = jump_to (ren l) t /\
      inl_R lo D tn sites dyn ids ((f with if_state := jump_to l f.if_state)::fs) tp
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i.inst_opcode <> INVOKE /\ j.inst_opcode <> INVOKE` by
    metis_tac[EVAL ``JMP <> INVOKE /\ JNZ <> INVOKE``] >>
  `?sp. step_inst_base i f.if_state = OK sp` by
    (qpat_assum `_ \/ _` strip_assume_tac >> simp[step_inst_base_opcode_eqs] >>
     TRY (IF_CASES_TAC >> simp[])) >>
  drule_all inl_branch_step >> fs[step_inst_non_invoke] >> metis_tac[]
QED

(* DJMP stays in the entry function, so its target labels are unchanged. *)
Theorem inl_reach_djmp_edge:
  inl_R lo D tn sites dyn ids (f::fs) t /\
  i.inst_opcode = DJMP /\ j.inst_opcode = DJMP /\
  i.inst_operands = sc :: label_ops /\ j.inst_operands = tc :: label_ops /\
  eval_operand sc f.if_state = eval_operand tc t /\
  ((?sp. step_inst_base i f.if_state = OK sp) \/
   (?tp. step_inst_base j t = OK tp)) ==>
  ?l. step_inst_base i f.if_state = OK (jump_to l f.if_state) /\
      step_inst_base j t = OK (jump_to l t) /\
      inl_R lo D tn sites dyn ids ((f with if_state := jump_to l f.if_state)::fs)
        (jump_to l t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then (assume_tac o CONJUNCT2) inl_R_vars_labels >>
  qpat_x_assum `(?sp. _) \/ (?tp. _)` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >> qexists_tac `lbl` >> simp[inl_R_jump_to]
QED

(* A PHI reads a pre-entry value; the frame/ghost update below does not
   read from the partially updated state of the other PHIs. *)
Definition inl_reach_phi_input_def:
  inl_reach_phi_input sites dyn f t tG tt i j <=>
    ?v x y. eval_one_phi f.if_state i = SOME (v,x) /\
      eval_one_phi t j = SOME (f.if_var v,y) /\
      (~retpc_var f.if_fn v ==>
        inl_value_agree_bounded sites dyn (w2n t.vs_fmp)
          (phi_prov f.if_state.vs_prev_bb f.if_occ i)
          (phi_prov f.if_state.vs_prev_bb f.if_prov i)
          (phi_taint f.if_state.vs_prev_bb (entry_taint with t_var := f.if_tvar) i) x y) /\
      (~retpc_var f.if_fn v /\
       phi_prov f.if_state.vs_prev_bb f.if_occ i = NONE ==>
       !b c. phi_prov f.if_state.vs_prev_bb f.if_prov i = SOME (b,0) /\
             phi_prov t.vs_prev_bb tG j = SOME (c,0) ==>
             x - n2w b = y - n2w c) /\
      inl_reach_prov sites dyn (phi_prov f.if_state.vs_prev_bb f.if_occ i)
        (phi_prov f.if_state.vs_prev_bb f.if_prov i) (phi_prov t.vs_prev_bb tG j) /\
      phi_taint t.vs_prev_bb tt j SUBSET
        phi_taint f.if_state.vs_prev_bb (entry_taint with t_var := f.if_tvar) i
End

Definition inl_reach_phi_frame_def:
  inl_reach_phi_frame f instrs s' =
    f with <|if_state := s';
       if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ instrs;
       if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov instrs;
       if_tvar := phis_taint f.if_state.vs_prev_bb
         (entry_taint with t_var := f.if_tvar) instrs|>
End

Theorem inl_reach_phi_ghost_write[local]:
  inl_reach_live_ghost discarded sites dyn f tG tv /\
  inl_reach_prov sites dyn h g tg /\ tm SUBSET m /\ INJ f.if_var UNIV UNIV ==>
  inl_reach_live_ghost (discarded DELETE v) sites dyn
    (f with <|if_state := update_var v x f.if_state;
      if_occ := set_prov f.if_occ [v] h; if_prov := set_prov f.if_prov [v] g;
      if_tvar := f.if_tvar |+ (v,m)|>)
    (set_prov tG [f.if_var v] tg) (tv |+ (f.if_var v,tm))
Proof
  simp[inl_reach_live_ghost_def, update_var_def, FDOM_FUPDATE, INJ_DEF] >>
  strip_tac >> qx_gen_tac `u` >> disch_tac >> Cases_on `u = v`
  >- (gvs[] >> Cases_on `h` >> Cases_on `g` >> Cases_on `tg` >>
      gvs[set_prov_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, op_taint_def]) >>
  `v <> u /\ f.if_var u <> f.if_var v /\ f.if_var v <> f.if_var u` by metis_tac[] >>
  Cases_on `h` >> Cases_on `g` >> Cases_on `tg` >>
  fs[set_prov_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, op_taint_def] >> metis_tac[]
QED

Theorem inl_reach_phi_ghost_other[local]:
  inl_reach_live_ghost discarded sites dyn g tG tv /\
  (!u. u IN FDOM g.if_state.vs_vars ==> g.if_var u <> v) ==>
  inl_reach_live_ghost discarded sites dyn g (set_prov tG [v] tg) (tv |+ (v,tm))
Proof
  simp[inl_reach_live_ghost_def, op_taint_def] >> strip_tac >> qx_gen_tac `u` >> strip_tac >>
  `g.if_var u <> v /\ v <> g.if_var u` by metis_tac[] >>
  Cases_on `tg` >> fs[set_prov_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >> metis_tac[]
QED

Theorem inl_reach_phi_available_other[local]:
  inl_available f s t ==> inl_available f s (update_var v x t)
Proof
  simp[inl_available_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  strip_tac >> qx_gen_tac `u` >> Cases_on `v = f u` >> simp[]
QED

Triviality inl_reach_phi_zero_write:
  inl_reach_zero_offsets f tG t /\ INJ f.if_var UNIV UNIV /\
  (!b c. ~retpc_var f.if_fn v /\ h = NONE /\ g = SOME (b,0) /\ tg = SOME (c,0) ==>
    x - n2w b = y - n2w c) ==>
  inl_reach_zero_offsets
    (f with <|if_state := update_var v x f.if_state;
       if_occ := set_prov f.if_occ [v] h; if_prov := set_prov f.if_prov [v] g;
       if_tvar := tv|>)
    (set_prov tG [f.if_var v] tg) (update_var (f.if_var v) y t)
Proof
  simp[inl_reach_zero_offsets_def, lookup_var_def, update_var_def, INJ_DEF] >>
  strip_tac >> qx_gen_tac `u` >> Cases_on `u = v`
  >- (gvs[] >> Cases_on `h` >> Cases_on `g` >> Cases_on `tg` >>
      gvs[set_prov_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >> metis_tac[]) >>
  `f.if_var u <> f.if_var v` by metis_tac[] >>
  fs[set_prov_non_output, FLOOKUP_UPDATE] >> metis_tac[]
QED

Triviality inl_reach_phi_zero_other:
  inl_reach_zero_offsets g tG t /\
  (!u. u IN FDOM g.if_state.vs_vars ==> g.if_var u <> v) ==>
  inl_reach_zero_offsets g (set_prov tG [v] tg) (update_var v y t)
Proof
  simp[inl_reach_zero_offsets_def, lookup_var_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  rename1 `FLOOKUP g.if_state.vs_vars u = SOME x` >>
  `g.if_var u <> v` by fs[FLOOKUP_DEF] >>
  fs[set_prov_non_output, update_var_def, FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem inl_reach_phi_prefix_live_ghost:
  !instrs tinstrs sp tp.
    EVERY (\i. i.inst_opcode = PHI) instrs /\
    LIST_REL (inl_reach_phi_input sites dyn f t tG tt) instrs tinstrs /\
    EVERY (\j. j.inst_opcode = PHI) tinstrs /\
    eval_phis f.if_state instrs = OK sp /\ eval_phis t tinstrs = OK tp /\
    INJ f.if_var UNIV UNIV /\
    (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
    inl_available f.if_var f.if_state t /\
    inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
    inl_reach_zero_offsets f tG t /\
    EVERY (\g. inl_available g.if_var g.if_state t /\
               inl_reach_live_ghost (saved_discarded g) sites dyn g tG tt.t_var /\
               inl_reach_zero_offsets g tG t) fs ==>
    inl_available f.if_var sp tp /\
    inl_reach_live_ghost (discarded DIFF set (FLAT (MAP (\i. i.inst_outputs) instrs))) sites dyn
      (inl_reach_phi_frame f instrs sp) (phis_prov t.vs_prev_bb tG tinstrs)
      (phis_taint t.vs_prev_bb tt tinstrs) /\
    inl_reach_zero_offsets (inl_reach_phi_frame f instrs sp)
      (phis_prov t.vs_prev_bb tG tinstrs) tp /\
    EVERY (\g. inl_available g.if_var g.if_state tp /\
      inl_reach_live_ghost (saved_discarded g) sites dyn g (phis_prov t.vs_prev_bb tG tinstrs)
        (phis_taint t.vs_prev_bb tt tinstrs) /\
      inl_reach_zero_offsets g (phis_prov t.vs_prev_bb tG tinstrs) tp) fs
Proof
  Induct >> Cases_on `tinstrs` >>
  simp[eval_phis_def, phis_prov_def, phis_taint_def, inl_reach_phi_frame_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `inl_reach_phi_input _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_reach_phi_input_def]) >>
  gvs[AllCaseEqs()] >>
  `h'.inst_outputs = [v] /\ h.inst_outputs = [f.if_var v]` by
    fs[eval_one_phi_def, AllCaseEqs()] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  simp[set_var_taint_def] >>
  rename1 `eval_phis f.if_state instrs = OK sp` >>
  rename1 `eval_phis t t' = OK tp` >>
  conj_tac >- (irule inl_available_update >> fs[inl_reach_phi_frame_def]) >>
  conj_tac
  >- (`discarded DIFF ({v} UNION set (FLAT (MAP (\i. i.inst_outputs) instrs))) =
       (discarded DIFF set (FLAT (MAP (\i. i.inst_outputs) instrs))) DELETE v` by
        (simp[EXTENSION] >> metis_tac[]) >>
      pop_assum (PURE_ONCE_REWRITE_TAC o single) >>
      qpat_assum `inl_reach_live_ghost _ _ _ (inl_reach_phi_frame _ _ _) _ _`
        (irule o SIMP_RULE (srw_ss()) [inl_reach_phi_frame_def] o
         MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_reach_phi_ghost_write)) >>
      simp[]) >>
  conj_tac
  >- (qpat_assum `inl_reach_zero_offsets (inl_reach_phi_frame _ _ _) _ _`
        (irule o SIMP_RULE (srw_ss()) [inl_reach_phi_frame_def] o
         MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_reach_phi_zero_write)) >>
      fs[inl_reach_phi_frame_def] >> metis_tac[]) >>
  fs[EVERY_MEM] >> rpt strip_tac
  >- (irule inl_reach_phi_available_other >> metis_tac[])
  >- (irule inl_reach_phi_ghost_other >> metis_tac[]) >>
  irule inl_reach_phi_zero_other >> metis_tac[]
QED

Theorem inl_reach_phi_prefix_ready[local]:
  !instrs tinstrs.
    EVERY (\i. i.inst_opcode = PHI) instrs /\
    LIST_REL (inl_reach_phi_input sites dyn f t tG tt) instrs tinstrs ==>
    ?sp. eval_phis f.if_state instrs = OK sp
Proof
  Induct >> simp[eval_phis_def] >> gen_tac >> Cases >> simp[] >>
  strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  fs[inl_reach_phi_input_def]
QED

Theorem inl_reach_phi_taint_var[local]:
  phi_taint prev (tn with t_var := tv) i =
  phi_taint prev (entry_taint with t_var := tv) i
Proof
  simp[phi_taint_def] >> Cases_on `prev` >> simp[] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[] >>
  Cases_on `x'` >> simp[op_taint_def]
QED

Theorem inl_reach_phis_taint_var:
  !instrs. phis_taint prev (tn with t_var := tv) instrs =
      phis_taint prev (entry_taint with t_var := tv) instrs
Proof
  Induct >> simp[phis_taint_def, inl_reach_phi_taint_var]
QED

Triviality inl_reach_phi_empty_mask:
  inl_reach_live_ghost {} sites dyn f tG tv = inl_reach_frame_ghost sites dyn f tG tv
Proof
  simp[inl_reach_live_ghost_def, inl_reach_frame_ghost_def]
QED

Theorem inl_reach_phi_batch:
  LIST_REL (inl_reach_phi_input sites dyn f t tG tt)
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
    (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) /\
  eval_phis t tb.bb_instructions = OK tp /\
  f.if_tvar = tn.t_var /\
  inl_R lo D tn sites dyn ids (f::fs) t /\ INJ f.if_var UNIV UNIV /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  EVERY (\g. inl_available g.if_var g.if_state t /\
             inl_reach_frame_ghost sites dyn g tG tt.t_var /\
             inl_reach_zero_offsets g tG t) (f::fs) ==>
  ?sp. eval_phis f.if_state sb.bb_instructions = OK sp /\
    inl_R lo D tn sites dyn ids (inl_reach_phi_frame f sb.bb_instructions sp :: fs) tp /\
    EVERY (\g. inl_available g.if_var g.if_state tp /\
       inl_reach_frame_ghost sites dyn g (phis_prov t.vs_prev_bb tG tb.bb_instructions)
         (phis_taint t.vs_prev_bb tt tb.bb_instructions) /\
       inl_reach_zero_offsets g (phis_prov t.vs_prev_bb tG tb.bb_instructions) tp)
      (inl_reach_phi_frame f sb.bb_instructions sp :: fs)
Proof
  simp[LET_THM] >> strip_tac >>
  qabbrev_tac `si = TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions` >>
  qabbrev_tac `tj = TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions` >>
  `EVERY (\i. i.inst_opcode = PHI) si /\ EVERY (\j. j.inst_opcode = PHI) tj` by
    simp[Abbr `si`, Abbr `tj`, analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
  `eval_phis t tj = OK tp` by
    (simp[Abbr `tj`] >>
     PURE_ONCE_REWRITE_TAC [GSYM (Q.SPECL [`tb.bb_instructions`, `t`] scfg_eval_phis_take_prefix)] >>
     asm_rewrite_tac[]) >>
  `EVERY (\g. inl_available g.if_var g.if_state t /\
              inl_reach_frame_ghost sites dyn g tG tt.t_var /\
             inl_reach_zero_offsets g tG t) (f::fs)` by simp[] >>
  drule_all inl_reach_phi_prefix_ready >> strip_tac >>
  mp_tac (Q.INST [`discarded` |-> `{}:string set`, `saved_discarded` |-> `K ({}:string set)`]
    (Q.SPECL [`si`, `tj`, `sp`, `tp`] inl_reach_phi_prefix_live_ghost)) >>
  simp[inl_reach_phi_empty_mask] >> strip_tac >>
  `f.if_tvar = tn.t_var` by simp[] >>
  `LIST_REL (\i j. (i.inst_opcode = PHI <=> j.inst_opcode = PHI) /\
        (i.inst_opcode = PHI ==> !v x. eval_one_phi f.if_state i = SOME (v,x) ==>
          ?y. eval_one_phi t j = SOME (f.if_var v,y) /\
            (~retpc_var f.if_fn v ==>
              inl_value_agree_bounded sites dyn (w2n t.vs_fmp)
          (phi_prov f.if_state.vs_prev_bb f.if_occ i)
                (phi_prov f.if_state.vs_prev_bb f.if_prov i)
                (phi_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) i) x y))) si tj` by
    (fs[LIST_REL_EL_EQN, EVERY_EL] >> rpt strip_tac >>
     `inl_reach_phi_input sites dyn f t tG tt (EL n si) (EL n tj)` by metis_tac[] >>
     gvs[inl_reach_phi_input_def] >>
     qpat_x_assum `~retpc_var _ _ ==> inl_value_agree_bounded _ _ _ _ _ _ _ _` mp_tac >>
     PURE_ONCE_REWRITE_TAC [GSYM inl_reach_phi_taint_var] >> simp[]) >>
  mp_tac (Q.INST [`rest` |-> `fs`, `clone_ids` |-> `ids`]
    (Q.SPECL [`si`, `tj`, `sp`] inl_parallel_phis)) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  qexists_tac `sp` >>
  gvs[inl_reach_phis_taint_var, GSYM inl_reach_phi_frame_def] >>
  simp[Once scfg_eval_phis_take_prefix] >>
  PURE_ONCE_REWRITE_TAC [inl_reach_phi_frame_def] >>
  PURE_ONCE_REWRITE_TAC [phis_prov_prefix, phis_taint_prefix] >>
  gvs[Abbr `si`, Abbr `tj`, inl_reach_phi_frame_def]
QED

Theorem inl_reach_entered_fields[local]:
  enters_block fn (jump_to l s) u ==>
  u = s with <|vs_vars := u.vs_vars; vs_prev_bb := SOME s.vs_current_bb;
                 vs_current_bb := l; vs_inst_idx := u.vs_inst_idx|>
Proof
  rw[enters_block_def] >> drule eval_phis_only_updates_vs_vars >>
  simp[jump_to_def, venom_state_component_equality]
QED

(* Local PHI syntax and readiness on the chosen predecessor edge. *)
Definition inl_reach_phi_selection_def:
  inl_reach_phi_selection f t i j <=>
    ?prev tprev v u.
      f.if_state.vs_prev_bb = SOME prev /\ t.vs_prev_bb = SOME tprev /\
      i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
      resolve_phi prev i.inst_operands = SOME (Var u) /\
      resolve_phi tprev j.inst_operands = SOME (Var (f.if_var u)) /\
      IS_SOME (lookup_var u f.if_state)
End

Theorem inl_reach_phi_selected_live:
  inl_reach_phi_selection f t i j /\ i.inst_opcode = PHI /\ MEM i (fn_insts f.if_fn) /\
  inl_available f.if_var f.if_state t /\ inl_vars_agree sites dyn f t /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_reach_zero_offsets f tG t ==>
  inl_reach_phi_input sites dyn f t tG tt i j
Proof
  simp[inl_reach_phi_selection_def, inl_reach_phi_input_def, eval_one_phi_def,
       phi_prov_def, phi_taint_def, eval_operand_def] >> strip_tac >>
  `?x. lookup_var u f.if_state = SOME x` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
  `?y. lookup_var (f.if_var u) t = SOME y` by
    (fs[inl_available_def] >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  simp[eval_operand_def] >>
  `u IN FDOM f.if_state.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF] >>
  conj_tac
  >- (strip_tac >>
      `~retpc_var f.if_fn u` by (irule frameRelocationPhiTheory.guarded_phi_classification >> metis_tac[MEM]) >>
      fs[inl_vars_agree_def] >> res_tac >> gvs[op_prov_def, lookup_var_def]) >>
  conj_tac
  >- (rpt strip_tac >>
      `~retpc_var f.if_fn u` by
        (irule frameRelocationPhiTheory.guarded_phi_classification >> metis_tac[MEM]) >>
      fs[inl_reach_zero_offsets_def, op_prov_def] >>
      first_x_assum (qspecl_then [`u`,`b`,`c`,`x`] mp_tac) >> simp[]) >>
  `u NOTIN discarded` by metis_tac[resolve_phi_MEM_el] >>
  fs[inl_reach_live_ghost_def, op_prov_def, op_taint_def] >> metis_tac[]
QED

Theorem inl_reach_phi_selected:
  inl_reach_phi_selection f t i j /\ i.inst_opcode = PHI /\ MEM i (fn_insts f.if_fn) /\
  inl_available f.if_var f.if_state t /\ inl_vars_agree sites dyn f t /\
  inl_reach_frame_ghost sites dyn f tG tt.t_var /\ inl_reach_zero_offsets f tG t ==>
  inl_reach_phi_input sites dyn f t tG tt i j
Proof
  strip_tac >>
  irule inl_reach_phi_selected_live >> simp[] >>
  qexists_tac `{}:string set` >> simp[inl_reach_phi_empty_mask]
QED

Triviality inl_reach_phi_prefix_writes:
  !is. set (FLAT (MAP (\i. i.inst_outputs) (TAKE (phi_prefix_length is) is))) =
    origin_phi_writes is
Proof
  Induct >> simp[phi_prefix_length_def, origin_phi_writes_def] >>
  gen_tac >> Cases_on `h.inst_opcode = PHI` >> simp[]
QED

Theorem inl_reach_entered_live_ghost:
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME sb /\
  lookup_block t.vs_current_bb tf.fn_blocks = SOME tb /\
  enters_block f.if_fn f.if_state sn /\ enters_block tf t tn /\
  LIST_REL (inl_reach_phi_selection f t)
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
    (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) /\
  (!v j. v IN discarded /\ MEM j sb.bb_instructions /\ j.inst_opcode = PHI ==>
    ~MEM (Var v) j.inst_operands) /\
  INJ f.if_var UNIV UNIV /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  inl_vars_agree sites dyn f t /\ inl_available f.if_var f.if_state t /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\ inl_reach_zero_offsets f tG t /\
  EVERY (\g. inl_available g.if_var g.if_state t /\
    inl_reach_live_ghost (saved_discarded g) sites dyn g tG tt.t_var /\
    inl_reach_zero_offsets g tG t) fs ==>
  inl_reach_live_ghost (discarded DIFF origin_entry_writes f.if_fn f.if_state) sites dyn
    (inl_reach_phi_frame f sb.bb_instructions sn) (entry_prov tf t tG)
    (entry_taint_vars tf t tt).t_var /\
  inl_reach_zero_offsets (inl_reach_phi_frame f sb.bb_instructions sn) (entry_prov tf t tG) tn /\
  EVERY (\g. inl_reach_live_ghost (saved_discarded g) sites dyn g (entry_prov tf t tG)
    (entry_taint_vars tf t tt).t_var /\ inl_reach_zero_offsets g (entry_prov tf t tG) tn) fs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `si = TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions` >>
  qabbrev_tac `tj = TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions` >>
  `EVERY (\i. i.inst_opcode = PHI) si /\ EVERY (\j. j.inst_opcode = PHI) tj` by
    simp[Abbr `si`, Abbr `tj`, analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
  `!i. MEM i si ==> MEM i sb.bb_instructions /\ MEM i (fn_insts f.if_fn)` by
    (rpt strip_tac >>
     `MEM i sb.bb_instructions` by metis_tac[rich_listTheory.MEM_TAKE] >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[lookup_block_MEM]) >>
  `LIST_REL (inl_reach_phi_input sites dyn f t tG tt) si tj` by
    (fs[LIST_REL_EL_EQN, EVERY_EL] >> rpt strip_tac >>
     `MEM (EL n si) si` by simp[EL_MEM] >>
     irule (Q.INST [`discarded` |-> `discarded:string set`] inl_reach_phi_selected_live) >>
     metis_tac[]) >>
  `?sp tp. eval_phis f.if_state si = OK sp /\ eval_phis t tj = OK tp /\
    sn = sp with vs_inst_idx := phi_prefix_length sb.bb_instructions /\
    tn = tp with vs_inst_idx := phi_prefix_length tb.bb_instructions` by
    (gvs[enters_block_def, Abbr `si`, Abbr `tj`, GSYM scfg_eval_phis_take_prefix] >> metis_tac[]) >>
  drule_all inl_reach_phi_prefix_live_ghost >> strip_tac >>
  `set (FLAT (MAP (\i. i.inst_outputs) si)) = origin_entry_writes f.if_fn f.if_state` by
    simp[Abbr `si`, origin_entry_writes_def, inl_reach_phi_prefix_writes] >>
  pop_assum (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
  simp_tac (srw_ss()) [inl_reach_phi_frame_def, entry_prov_def, entry_taint_vars_def] >>
  PURE_ONCE_REWRITE_TAC [phis_prov_prefix, phis_taint_prefix] >>
  gvs[Abbr `si`, Abbr `tj`, inl_reach_phi_frame_def,
      inl_reach_live_ghost_def, inl_reach_zero_offsets_def, lookup_var_def, EVERY_MEM] >>
  metis_tac[]
QED

Definition inl_reach_branch_match_def:
  inl_reach_branch_match rename i j s t <=>
    (?a. i.inst_opcode = JMP /\ j.inst_opcode = JMP /\
         i.inst_operands = [Label a] /\ j.inst_operands = [Label (rename a)]) \/
    (?sc tc a b x. i.inst_opcode = JNZ /\ j.inst_opcode = JNZ /\
         i.inst_operands = [sc; Label a; Label b] /\
         j.inst_operands = [tc; Label (rename a); Label (rename b)] /\
         eval_operand sc s = SOME x /\ eval_operand tc t = SOME x)
End

Theorem inl_reach_R_phi_taint[local]:
  inl_R lo D (entry_taint_vars fn sp tt) sites dyn ids fs t <=>
  inl_R lo D tt sites dyn ids fs t
Proof
  simp[inl_R_def, LET_THM, o1LowerDloadSharedTheory.ld_shared_agree_def,
       entryPrefixPtrTheory.entry_taint_vars_frame]
QED

Theorem inl_reach_phi_entered[local]:
  f.if_state = sp /\ lookup_block sp.vs_current_bb f.if_fn.fn_blocks = SOME sb /\
  lookup_block tp.vs_current_bb tf.fn_blocks = SOME tb /\
  eval_phis sp sb.bb_instructions = OK sphi /\ eval_phis tp tb.bb_instructions = OK tphi /\
  sn = sphi with vs_inst_idx := phi_prefix_length sb.bb_instructions /\
  tn = tphi with vs_inst_idx := phi_prefix_length tb.bb_instructions /\
  inl_R lo D st sites dyn ids (inl_reach_phi_frame f sb.bb_instructions sphi :: fs) tphi /\
  EVERY (\g. inl_available g.if_var g.if_state tphi /\
             inl_reach_frame_ghost sites dyn g (phis_prov tp.vs_prev_bb tG tb.bb_instructions)
               (phis_taint tp.vs_prev_bb tt tb.bb_instructions) /\
             inl_reach_zero_offsets g (phis_prov tp.vs_prev_bb tG tb.bb_instructions) tphi)
    (inl_reach_phi_frame f sb.bb_instructions sphi :: fs) /\ f.if_tvar = st.t_var ==>
  enters_block f.if_fn sp sn /\ enters_block tf tp tn /\
  inl_R lo D (entry_taint_vars f.if_fn sp st) sites dyn ids
    (inl_reach_phi_frame f sb.bb_instructions sn::fs) tn /\
  EVERY (\g. inl_available g.if_var g.if_state tn /\
             inl_reach_frame_ghost sites dyn g (entry_prov tf tp tG)
               (entry_taint_vars tf tp tt).t_var /\
             inl_reach_zero_offsets g (entry_prov tf tp tG) tn)
    (inl_reach_phi_frame f sb.bb_instructions sn::fs)
Proof
  strip_tac >> gvs[enters_block_def, LET_THM, inl_reach_R_phi_taint, entry_prov_def, entry_taint_vars_def] >>
  reverse conj_tac
  >- (fs[inl_reach_phi_frame_def, inl_available_def, inl_reach_frame_ghost_def,
         inl_reach_zero_offsets_def, lookup_var_def, EVERY_MEM] >> simp[]) >>
  qabbrev_tac `mid = inl_reach_phi_frame f sb.bb_instructions sphi` >>
  `mid.if_state = sphi` by simp[Abbr `mid`, inl_reach_phi_frame_def] >>
  drule inl_R_set_pc >>
  disch_then (qspecl_then [`tphi.vs_prev_bb`, `phi_prefix_length tb.bb_instructions`,
    `tphi.vs_current_bb`, `sphi.vs_prev_bb`, `phi_prefix_length sb.bb_instructions`,
    `sphi.vs_current_bb`] mp_tac) >>
  `!u k. u with <|vs_prev_bb := u.vs_prev_bb; vs_current_bb := u.vs_current_bb; vs_inst_idx := k|> =
         u with vs_inst_idx := k` by simp[venom_state_component_equality] >>
  simp[Abbr `mid`, inl_reach_phi_frame_def]
QED

Theorem inl_reach_matched_edge[local]:
  inl_R lo D st sites dyn ids (f::fs) t /\
  inl_reach_branch_match ren i j f.if_state t /\ step_inst fuel C' j t = OK tp ==>
  ?l. step_inst 0 C i f.if_state = OK (jump_to l f.if_state) /\
      tp = jump_to (ren l) t /\
      inl_R lo D st sites dyn ids ((f with if_state := jump_to l f.if_state)::fs) tp
Proof
  rw[inl_reach_branch_match_def] >> irule inl_reach_branch_edge >>
  simp[]
  >- (map_every qexists_tac [`C'`, `fuel`, `j`] >> simp[]) >>
  map_every qexists_tac [`C'`, `a`, `fuel`, `j`] >> simp[] >> metis_tac[]
QED

Theorem inl_reach_block_position[local]:
  inl_site_frame_position site f fs a /\ f'.if_fn = f.if_fn /\
  f'.if_var = f.if_var /\ f'.if_alloca_id = f.if_alloca_id /\
  f'.if_state.vs_current_bb = l /\
  tn.vs_current_bb = (if fs = [] then I else STRCAT site.site_prefix) l /\
  tn.vs_inst_idx = f'.if_state.vs_inst_idx /\
  (fs = [] /\ f.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
     f'.if_state.vs_inst_idx <= site.site_index) ==>
  inl_site_frame_position site f' fs (a with <|ia_state := tn; ia_inst := nj|>)
Proof
  Cases_on `fs` >> rw[inl_site_frame_position_def, inl_caller_pc_def, inl_clone_pc_def, LET_THM] >>
  fs[] >> simp[arithmeticTheory.NOT_LESS]
QED

Theorem inl_reach_phi_frame_entry[local]:
  lookup_block sp.vs_current_bb fn.fn_blocks = SOME sb /\ f.if_tvar = st.t_var ==>
  inl_reach_phi_frame (f with if_state := sp) sb.bb_instructions sn =
    f with <|if_state := sn; if_occ := entry_prov fn sp f.if_occ;
      if_prov := entry_prov fn sp f.if_prov; if_tvar := (entry_taint_vars fn sp st).t_var|>
Proof
  `!st:taint. st with t_var := st.t_var = st` by simp[] >>
  simp[inl_reach_phi_frame_def, entry_prov_def, entry_taint_vars_def, LET_THM] >> rw[] >>
  mp_tac (Q.INST [`tn` |-> `st`, `tv` |-> `st.t_var`, `prev` |-> `sp.vs_prev_bb`]
    inl_reach_phis_taint_var) >> simp[]
QED

(* Lift the checked PHI batch to entered states, without choosing a new
   alignment witness. Both prefixes read from the raw edge states. *)
Theorem inl_reach_selected_phi_entries[local]:
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME sb /\
  lookup_block tp.vs_current_bb tf.fn_blocks = SOME tb /\
  enters_block tf tp tn /\
  LIST_REL (inl_reach_phi_selection f tp)
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
    (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) /\
  f.if_tvar = st.t_var /\ INJ f.if_var UNIV UNIV /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  inl_R lo D st sites dyn ids (f::fs) tp /\
  EVERY (\g. inl_available g.if_var g.if_state tp /\
             inl_reach_frame_ghost sites dyn g tG tt.t_var /\
             inl_reach_zero_offsets g tG tp) (f::fs) ==>
  ?sn. enters_block f.if_fn f.if_state sn /\
       sn.vs_inst_idx = phi_prefix_length sb.bb_instructions /\
       tn.vs_inst_idx = sn.vs_inst_idx /\
       inl_R lo D (entry_taint_vars f.if_fn f.if_state st) sites dyn ids
         (inl_reach_phi_frame f sb.bb_instructions sn::fs) tn /\
       EVERY (\g. inl_available g.if_var g.if_state tn /\
         inl_reach_frame_ghost sites dyn g (entry_prov tf tp tG)
           (entry_taint_vars tf tp tt).t_var /\
         inl_reach_zero_offsets g (entry_prov tf tp tG) tn)
         (inl_reach_phi_frame f sb.bb_instructions sn::fs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `?tphi. eval_phis tp tb.bb_instructions = OK tphi /\
          tn = tphi with vs_inst_idx := phi_prefix_length tb.bb_instructions` by
    (fs[enters_block_def] >> (bossLib.gvs [])) >>
  `inl_available f.if_var f.if_state tp /\
   inl_vars_agree sites dyn f tp /\ inl_reach_frame_ghost sites dyn f tG tt.t_var /\
   inl_reach_zero_offsets f tG tp` by
    fs[inl_R_def, LET_THM] >>
  `EVERY (\i. i.inst_opcode = PHI) (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)` by
    simp[analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
  `LIST_REL (inl_reach_phi_input sites dyn f tp tG tt)
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
    (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions)` by
    (fs[LIST_REL_EL_EQN, EVERY_EL] >> rpt strip_tac >> irule inl_reach_phi_selected >>
     `MEM sb f.if_fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
     `MEM (EL n (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions))
          (fn_insts f.if_fn)` by
       (simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
        qexists_tac `sb` >> metis_tac[EL_MEM, rich_listTheory.MEM_TAKE]) >>
     simp[]) >>
  drule_all inl_reach_phi_batch >> strip_tac >>
  rename1 `eval_phis f.if_state sb.bb_instructions = OK sphi` >>
  qabbrev_tac `sn = sphi with vs_inst_idx := phi_prefix_length sb.bb_instructions` >>
  `sn = sphi with vs_inst_idx := phi_prefix_length sb.bb_instructions` by simp[Abbr `sn`] >>
  `f.if_state = f.if_state` by simp[] >>
  drule_all inl_reach_phi_entered >> strip_tac >>
  `phi_prefix_length sb.bb_instructions = phi_prefix_length tb.bb_instructions` by
    (qpat_x_assum `LIST_REL (inl_reach_phi_selection _ _) _ _` mp_tac >>
     simp[LIST_REL_EL_EQN, LENGTH_TAKE_EQ, phi_prefix_length_le]) >>
  qexists_tac `sn` >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  qpat_assum `sn = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  TRY (qpat_assum `tn = _` (fn th => PURE_ONCE_REWRITE_TAC [th])) >>
  simp_tac (srw_ss()) [] >> sym_tac >> first_assum ACCEPT_TAC
QED

(* Entry transitions advance the source occurrence annotation in place. The
   ordinary package records these exact ghosts before any saved-frame packing. *)
Theorem inl_reach_branch_post_facts[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\
  step_inst 0 C s.rc_inst s.rc_state = OK (jump_to l s.rc_state) /\
  is_terminator s.rc_inst.inst_opcode /\ ~s.rc_state.vs_halted /\
  is_terminator t.rc_inst.inst_opcode /\ ~t.rc_state.vs_halted /\
  step_inst fuel C' t.rc_inst t.rc_state = OK (jump_to tl t.rc_state) /\
  enters_block s.rc_fn (jump_to l s.rc_state) sn /\ active_inst s.rc_fn ni sn /\
  enters_block t.rc_fn (jump_to tl t.rc_state) tn /\ active_inst t.rc_fn nj tn /\
  (
     inl_site_frame_position site (w.rw_frame with <|if_state := sn; if_occ := entry_prov s.rc_fn (jump_to l s.rc_state) w.rw_occ; if_prov := entry_prov s.rc_fn (jump_to l s.rc_state) s.rc_prov; if_tvar := (entry_taint_vars s.rc_fn (jump_to l s.rc_state) s.rc_taint).t_var|>) w.rw_coframes (w.rw_activation with <|ia_state := tn; ia_inst := nj|>) /\
     inl_R lo D (entry_taint_vars s.rc_fn (jump_to l s.rc_state) s.rc_taint)
       w.rw_sites w.rw_dyn (inl_site_clone_ids site) ((w.rw_frame with <|if_state := sn; if_occ := entry_prov s.rc_fn (jump_to l s.rc_state) w.rw_occ; if_prov := entry_prov s.rc_fn (jump_to l s.rc_state) s.rc_prov; if_tvar := (entry_taint_vars s.rc_fn (jump_to l s.rc_state) s.rc_taint).t_var|>)::w.rw_coframes) tn /\
     EVERY (\g. inl_available g.if_var g.if_state tn /\
       inl_reach_frame_ghost w.rw_sites w.rw_dyn g
         (entry_prov t.rc_fn (jump_to tl t.rc_state) t.rc_prov)
         (entry_taint_vars t.rc_fn (jump_to tl t.rc_state) t.rc_taint).t_var /\
       inl_reach_zero_offsets g (entry_prov t.rc_fn (jump_to tl t.rc_state) t.rc_prov) tn) ((w.rw_frame with <|if_state := sn; if_occ := entry_prov s.rc_fn (jump_to l s.rc_state) w.rw_occ; if_prov := entry_prov s.rc_fn (jump_to l s.rc_state) s.rc_prov; if_tvar := (entry_taint_vars s.rc_fn (jump_to l s.rc_state) s.rc_taint).t_var|>)::w.rw_coframes)) ==>
  inl_reach_ordinary_post vs C C' lo D site s t w
    (s with <|rc_state := sn; rc_inst := ni;
      rc_prov := entry_prov s.rc_fn (jump_to l s.rc_state) s.rc_prov;
      rc_taint := entry_taint_vars s.rc_fn (jump_to l s.rc_state) s.rc_taint|>)
    (t with <|rc_state := tn; rc_inst := nj;
      rc_prov := entry_prov t.rc_fn (jump_to tl t.rc_state) t.rc_prov;
      rc_taint := entry_taint_vars t.rc_fn (jump_to tl t.rc_state) t.rc_taint|>)
    (entry_prov s.rc_fn (jump_to l s.rc_state) w.rw_occ)
Proof
  simp[inl_reach_ordinary_post_def, inl_reach_ordinary_witness_def,
       inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def, LET_THM] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `~(jump_to l s.rc_state).vs_halted /\ ~(jump_to tl t.rc_state).vs_halted` by simp[jump_to_def] >>
  `s.rc_inst.inst_opcode <> ALLOCA /\ s.rc_inst.inst_opcode <> DALLOCA` by
    (conj_tac >> disch_tac >> gvs[is_terminator_def]) >>
  `inliner_allocation_fits vs C s.rc_inst s.rc_state` by
    simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >>
  `inliner_checked_reachable vs C s.rc_stack s.rc_params
     (entry_prov s.rc_fn (jump_to l s.rc_state) s.rc_prov)
     (entry_taint_vars s.rc_fn (jump_to l s.rc_state) s.rc_taint) s.rc_fn ni sn` by
    (fs[inliner_checked_reachable_def] >>
     irule frame_reachable_while_block >> simp[] >>
     rpt (goal_assum (drule_at Any)) >> simp[]) >>
  drule_all guarded_frame_reachable_block >> strip_tac >>
  drule_all occ_frame_reachable_block >> strip_tac >>
  drule_all occurrence_annotation_block >> strip_tac >>
  `sn.vs_params = s.rc_state.vs_params /\ tn.vs_params = t.rc_state.vs_params /\
   sn.vs_fmp = s.rc_state.vs_fmp /\ tn.vs_fmp = t.rc_state.vs_fmp` by
    (qpat_assum `enters_block s.rc_fn _ sn` (mp_tac o MATCH_MP inl_reach_entered_fields) >>
     qpat_assum `enters_block t.rc_fn _ tn` (mp_tac o MATCH_MP inl_reach_entered_fields) >>
     simp[Once venom_state_component_equality] >> simp[Once venom_state_component_equality]) >>
  `inl_at_activation vs C' (w.rw_activation with <|ia_state := tn; ia_inst := nj|>)` by
    (fs[inl_at_activation_def] >>
     `execution_prefix C' t.rc_fn w.rw_activation.ia_entry t.rc_inst t.rc_state` by metis_tac[] >>
     simp[] >> conj_tac >- metis_tac[] >>
     irule execution_prefix_block >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`fuel`, `t.rc_inst`, `jump_to tl t.rc_state`, `t.rc_state`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp[jump_to_def]) >>
  fs[EVERY_MEM, inl_reach_shared_taint_def, inl_reach_mem_taint_def,
     entryPrefixPtrTheory.entry_taint_vars_frame] >> metis_tac[]
QED

Theorem inl_reach_next_branch_post:
  inl_reach_aligned vs C C' lo D site s t w /\ wf_function s.rc_fn /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\
  is_terminator t.rc_inst.inst_opcode /\ step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  ~tp.vs_halted /\ enters_block t.rc_fn tp tn /\ active_inst t.rc_fn nj tn /\
  (
     inl_reach_branch_match (if w.rw_coframes = [] then I else STRCAT site.site_prefix) s.rc_inst t.rc_inst s.rc_state t.rc_state /\
     (!g u v. MEM g w.rw_coframes /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> w.rw_frame.if_var v) /\
     (!l tb. tp = jump_to ((if w.rw_coframes = [] then I else STRCAT site.site_prefix) l) t.rc_state /\
       lookup_block ((if w.rw_coframes = [] then I else STRCAT site.site_prefix) l) t.rc_fn.fn_blocks = SOME tb /\
       step_inst 0 C s.rc_inst s.rc_state = OK (jump_to l s.rc_state) ==>
       ?sb. lookup_block l s.rc_fn.fn_blocks = SOME sb /\
         (w.rw_coframes = [] /\ w.rw_frame.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
           phi_prefix_length sb.bb_instructions <= site.site_index) /\
         LIST_REL (inl_reach_phi_selection (w.rw_frame with if_state := jump_to l s.rc_state) tp)
           (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
           (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions))) ==>
  ?l sn ni. step_inst 0 C s.rc_inst s.rc_state = OK (jump_to l s.rc_state) /\
    enters_block s.rc_fn (jump_to l s.rc_state) sn /\ active_inst s.rc_fn ni sn /\
    inl_reach_ordinary_post vs C C' lo D site s t w
      (s with <|rc_state := sn; rc_inst := ni;
         rc_prov := entry_prov s.rc_fn (jump_to l s.rc_state) s.rc_prov;
         rc_taint := entry_taint_vars s.rc_fn (jump_to l s.rc_state) s.rc_taint|>)
      (t with <|rc_state := tn; rc_inst := nj; rc_prov := entry_prov t.rc_fn tp t.rc_prov;
         rc_taint := entry_taint_vars t.rc_fn tp t.rc_taint|>)
      (entry_prov s.rc_fn (jump_to l s.rc_state) w.rw_occ)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_reach_aligned_def]) >>
  qpat_x_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  qabbrev_tac `f = w.rw_frame` >> qabbrev_tac `fs = w.rw_coframes` >>
  qabbrev_tac `sites = w.rw_sites` >> qabbrev_tac `dyn = w.rw_dyn` >>
  qabbrev_tac `ren = if fs = [] then I else STRCAT site.site_prefix` >>
  `f.if_var = ren /\ INJ f.if_var UNIV UNIV` by
    (Cases_on `fs` >> fs[inl_site_frame_position_def, Abbr `ren`, INJ_DEF, stringTheory.STRCAT_11] >>
     Cases_on `f.if_fn = site.site_caller` >> fs[]) >>
  `inl_R lo D s.rc_taint sites dyn (inl_site_clone_ids site) (f::fs) t.rc_state` by metis_tac[] >>
  `?l. step_inst 0 C s.rc_inst s.rc_state = OK (jump_to l s.rc_state) /\
       tp = jump_to (ren l) t.rc_state /\
       inl_R lo D s.rc_taint sites dyn (inl_site_clone_ids site)
           ((f with if_state := jump_to l s.rc_state)::fs) tp` by
    (`inl_reach_branch_match ren s.rc_inst t.rc_inst f.if_state t.rc_state` by metis_tac[] >>
     drule_all inl_reach_matched_edge >> simp[]) >>
  `is_terminator s.rc_inst.inst_opcode` by fs[inl_reach_branch_match_def, is_terminator_def] >>
  `~s.rc_state.vs_halted /\ ~t.rc_state.vs_halted` by
    (`~t.rc_state.vs_halted` by
       (qpat_assum `~tp.vs_halted` mp_tac >>
        qpat_assum `tp = jump_to _ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        simp[jump_to_def]) >>
     qpat_assum `inl_R _ _ _ _ _ _ (f::fs) t.rc_state` mp_tac >>
     simp_tac (srw_ss()) [inl_R_def, LET_THM] >> gvs[]) >>
  `?tb. lookup_block (ren l) t.rc_fn.fn_blocks = SOME tb` by
    (qpat_assum `enters_block t.rc_fn tp tn` mp_tac >>
     qpat_assum `tp = jump_to _ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[enters_block_def, jump_to_def] >> metis_tac[]) >>
  qpat_x_assum `!l tb. _ ==> ?sb. _` (qspecl_then [`l`, `tb`] mp_tac) >>
  simp[] >> strip_tac >>
  qabbrev_tac `sp = jump_to l s.rc_state` >>
  qabbrev_tac `fp = f with if_state := sp` >>
  qpat_x_assum `f.if_var = ren` kall_tac >>
  `lookup_block fp.if_state.vs_current_bb fp.if_fn.fn_blocks = SOME sb /\
   lookup_block tp.vs_current_bb t.rc_fn.fn_blocks = SOME tb /\
   fp.if_tvar = s.rc_taint.t_var /\ INJ fp.if_var UNIV UNIV /\
   (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> fp.if_var v)` by
    simp[Abbr `fp`, Abbr `sp`, jump_to_def] >>
  `EVERY (\g. inl_available g.if_var g.if_state tp /\
              inl_reach_frame_ghost sites dyn g t.rc_prov t.rc_taint.t_var /\
              inl_reach_zero_offsets g t.rc_prov tp) (fp::fs)` by
    (fs[Abbr `fp`, Abbr `sp`, inl_available_def, inl_reach_frame_ghost_def,
        inl_reach_zero_offsets_def, EVERY_MEM, lookup_var_def, jump_to_def] >> metis_tac[]) >>
  `LIST_REL (inl_reach_phi_selection fp tp)
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
    (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions)` by metis_tac[] >>
  drule_all inl_reach_selected_phi_entries >> strip_tac >>
  `enters_block s.rc_fn sp sn` by
    (qpat_assum `enters_block fp.if_fn fp.if_state sn` mp_tac >>
     simp_tac (srw_ss()) [Abbr `fp`] >> metis_tac[]) >>
  drule_all ld_wf_enters_block_fetch >> strip_tac >>
  `sn.vs_current_bb = l /\ tn.vs_current_bb = ren l` by
    (conj_tac
     >- (qpat_assum `enters_block s.rc_fn sp sn` mp_tac >>
         qpat_assum `Abbrev (sp = _)` (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
         disch_then (mp_tac o MATCH_MP inl_reach_entered_fields) >>
         simp_tac (srw_ss()) [Once venom_state_component_equality]) >>
     qpat_assum `enters_block t.rc_fn tp tn` mp_tac >>
     qpat_assum `tp = jump_to _ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     disch_then (mp_tac o MATCH_MP inl_reach_entered_fields) >>
     simp_tac (srw_ss()) [Once venom_state_component_equality]) >>
  qabbrev_tac `fnw = inl_reach_phi_frame fp sb.bb_instructions sn` >>
  `fnw.if_state = sn /\ fnw.if_var = f.if_var /\ fnw.if_alloca_id = f.if_alloca_id /\
   fnw.if_fn = f.if_fn` by simp[Abbr `fnw`, Abbr `fp`, inl_reach_phi_frame_def] >>
  `inl_site_frame_position site fnw fs (w.rw_activation with <|ia_state := tn; ia_inst := nj|>)` by
    (irule inl_reach_block_position >> conj_tac >- metis_tac[] >>
     qexistsl_tac [`f`, `l`] >> fs[Abbr `ren`] >> metis_tac[]) >>
  `fnw = f with <|if_state := sn; if_occ := entry_prov s.rc_fn sp w.rw_occ;
    if_prov := entry_prov s.rc_fn sp s.rc_prov;
    if_tvar := (entry_taint_vars s.rc_fn sp s.rc_taint).t_var|>` by
    (`lookup_block sp.vs_current_bb s.rc_fn.fn_blocks = SOME sb` by simp[Abbr `sp`, jump_to_def] >>
     drule_all inl_reach_phi_frame_entry >> simp[Abbr `fnw`, Abbr `fp`] >> metis_tac[]) >>
  qexistsl_tac [`l`, `sn`, `inst`] >>
  qpat_x_assum `Abbrev (sp = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `tp = jump_to _ _` SUBST_ALL_TAC >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  irule (SIMP_RULE (srw_ss()) [] inl_reach_branch_post_facts) >> simp[] >>
  conj_tac >- (qexists_tac `fuel` >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `fnw = _` SUBST_ALL_TAC >>
  fs[Abbr `fp`] >> metis_tac[]
QED

(* The alignment interface just packs the exact ordinary branch post. *)
