(*
 * Single-use expansion (the supply variant the O1 dispatcher runs)
 * against the O1 pass contract.
 *
 * The pass inserts ASSIGNs to fresh variables before ordinary uses and
 * before predecessor terminators for PHI inputs. Runs of the expanded
 * and original functions agree on values and state outside the frame's
 * variables. An inserted
 * ASSIGN of a variable fails only if the variable is undefined; the
 * original instruction may ignore that operand (CALLER [%x]), so the
 * expansion needs every read variable defined when read, which wf_ssa
 * gives (def_dominates_uses).
 *)
Theory o1ContractSue
Ancestors venomInstProofs[qualified,ignore_grammar]
  o1CtxShapeProps
  o1ContractSueStep o1PassContract venomRetProps o1ComposeSupport
  o1PassLift singleUseExpansionDefs singleUseExpansionSupplyProofs
  venomFnScheduleRunner venomWf venomInst irSupply singleUseExpansionSupplySim
  venomWfProps singleUseExpansionBlockSegments singleUseExpansionOperandSyntax
  sueReadWindow decodeAbortDefs

Theorem sue_run_blocks_supply_entry:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn supply fn /\ ir_supply_inst_ok supply /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  fn_entry_state fn st ==>
  sue_result_rel (set (fn_ir_vars fn)) (run_blocks fuel ctx fn st)
    (run_blocks fuel ctx fn' st)
Proof
  strip_tac >> irule sue_run_blocks_supply_sim >> simp[] >>
  fs[fn_entry_state_def] >>
  `strict_dom_vars_defined fn st` by
    metis_tac[venomWfPropsTheory.strict_dom_vars_defined_entry] >>
  simp[fn_reachable_def, sue_function_phi_ready_no_prev] >>
  qexistsl [`supply`, `supply'`] >> simp[]
QED

(* Original-frame definedness, independent of any transformed program. *)
Definition sue_frame_defined_def:
  sue_frame_defined fn st <=>
    fn_reachable fn st.vs_current_bb /\
    (!bb. MEM bb fn.fn_blocks /\ bb.bb_label = st.vs_current_bb ==>
      sue_boundary_defined fn bb st.vs_inst_idx st /\
      phi_prefix_length bb.bb_instructions <= st.vs_inst_idx)
End

Theorem sue_frame_defined_enter:
  wf_function fn /\ fn_reachable fn st.vs_current_bb /\
  strict_dom_vars_defined fn st /\ enters_block fn st st1 ==>
  sue_frame_defined fn st1
Proof
  rw[contextCodegenRelTheory.enters_block_def] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = st.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  `s_phi.vs_current_bb = st.vs_current_bb` by
    metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
  simp[sue_frame_defined_def] >> rpt strip_tac >>
  rename1 `MEM bb' fn.fn_blocks` >>
  `bb' = bb` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  gvs[] >> metis_tac[sue_boundary_defined_phis]
QED

Theorem sue_frame_defined_next:
  wf_function fn /\ fn_inst_wf fn /\ sue_frame_defined fn st /\
  active_inst fn inst st /\ ~is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst st = OK st' ==>
  sue_frame_defined fn (st' with vs_inst_idx := SUC st.vs_inst_idx)
Proof
  strip_tac >>
  `st'.vs_current_bb = st.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  fs[sue_frame_defined_def] >>
  simp[sue_frame_defined_def] >> rpt gen_tac >> strip_tac >>
  fs[contextCodegenRelTheory.active_inst_def] >>
  rename1 `MEM bb' fn.fn_blocks` >>
  `bb' = bb` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  gvs[] >>
  `bb_well_formed bb` by metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
  `inst_wf (EL st.vs_inst_idx bb.bb_instructions)` by
    metis_tac[venomExecProofsTheory.fn_inst_wf_every_bb, listTheory.EVERY_EL] >>
  `sue_boundary_defined fn bb st.vs_inst_idx st /\
   phi_prefix_length bb.bb_instructions <= st.vs_inst_idx` by metis_tac[] >>
  conj_tac >- (irule sue_boundary_defined_step >>
    metis_tac[sue_phi_suffix_nonphi]) >> decide_tac
QED

Theorem sue_frame_defined_block:
  wf_function fn /\ fn_inst_wf fn /\ sue_frame_defined fn st /\
  active_inst fn inst st /\ is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst st = OK st' /\ ~st'.vs_halted /\
  enters_block fn st' st1 ==>
  sue_frame_defined fn st1
Proof
  strip_tac >> irule sue_frame_defined_enter >>
  fs[contextCodegenRelTheory.active_inst_def, sue_frame_defined_def] >>
  `bb_well_formed bb` by
    metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
  `EVERY inst_wf bb.bb_instructions` by
    metis_tac[venomExecProofsTheory.fn_inst_wf_every_bb] >>
  `fn_cfg_edge fn st.vs_current_bb st'.vs_current_bb` by
    metis_tac[sue_terminator_cfg_edge] >>
  `FDOM st.vs_vars SUBSET FDOM st'.vs_vars` by
    metis_tac[sue_terminator_domain_mono] >>
  `strict_dom_vars_defined fn st'` by
    (irule sue_boundary_defined_exit >> metis_tac[]) >>
  metis_tac[venomExecProofsTheory.fn_reachable_step]
QED

Theorem sue_frame_reach_defined:
  !ctx fn s0 inst st. frame_reach ctx fn s0 inst st ==>
    active_inst fn inst st /\
    (wf_function fn /\ fn_inst_wf fn /\ fn_entry_state fn s0 ==>
     sue_frame_defined fn st)
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (conj_tac >- simp[] >> strip_tac >>
      irule sue_frame_defined_enter >> simp[] >> qexists_tac `s0` >>
      fs[fn_entry_state_def] >>
      `strict_dom_vars_defined fn s0` by
        metis_tac[venomWfPropsTheory.strict_dom_vars_defined_entry] >>
      simp[fn_reachable_def])
  >- (conj_tac >- simp[] >> strip_tac >>
      irule sue_frame_defined_next >> metis_tac[])
  >- (conj_tac >- simp[] >> strip_tac >>
      irule sue_frame_defined_block >> metis_tac[])
QED

Theorem sue_frame_reach_operand_defined:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  fn_entry_state fn s0 /\ frame_reach ctx fn s0 inst st /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
  v IN FDOM st.vs_vars
Proof
  strip_tac >> drule sue_frame_reach_defined >> strip_tac >>
  fs[contextCodegenRelTheory.active_inst_def, sue_frame_defined_def] >>
  irule sue_boundary_operand_defined >> metis_tac[]
QED

Definition sue_frame_align_def:
  sue_frame_align C C' fn fn' s0 inst' t <=>
    ?bb bb' bs segs i j u b.
      frame_reach C fn s0 (EL i bb.bb_instructions) u /\
      lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
      LIST_REL (sue_block_seg_rel (dfg_build_function fn) bs fn') bb.bb_instructions segs /\
      LIST_REL (sue_segment_copies fn bs) bb.bb_instructions segs /\
      sue_exec_split fn bs bb segs /\
      (?bt. sue_expand_function_supply bs fn = (fn',bt)) /\ ir_supply_covers_fn bs fn /\
      bb' = bb with bb_instructions := FLAT segs /\
      ir_supply_inst_ok bs /\ set (fn_ir_vars fn) SUBSET set bs.irs_used_vars /\
      i < LENGTH bb.bb_instructions /\ u.vs_inst_idx = i /\
      phi_prefix_length bb.bb_instructions <= i /\
      j < LENGTH (EL i segs) /\
      t.vs_inst_idx = sue_segment_offset segs i + j /\
      inst' = EL j (EL i segs) /\ b.vs_inst_idx = 0 /\
      sue_state_rel (set (fn_ir_vars fn)) u b /\
      run_insts 0 C' (TAKE j (BUTLAST (EL i segs))) b = OK (sue_idx0 t)
End

Theorem sue_expanded_active_lookup:
  wf_function fn /\ sue_expand_function_supply supply fn = (fn',supply') /\
  active_inst fn' inst t ==>
  ?bb. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
       t.vs_inst_idx < LENGTH bb.bb_instructions /\
       EL t.vs_inst_idx bb.bb_instructions = inst
Proof
  strip_tac >> drule sue_expand_function_supply_labels >> strip_tac >>
  fs[contextCodegenRelTheory.active_inst_def] >>
  qexists_tac `bb` >> simp[] >>
  irule venomExecProofsTheory.MEM_lookup_block >>
  fs[venomWfTheory.wf_function_def, venomInstTheory.fn_labels_def]
QED

Theorem sue_paired_block_entry:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks =
    SOME (bb with bb_instructions := FLAT segs) /\
  LIST_REL (sue_block_seg_rel dfg bs fn') bb.bb_instructions segs /\
  sue_phi_values_agree s t bb.bb_instructions segs /\
  sue_state_rel P s t /\ enters_block fn' t t1 ==>
  ?u. enters_block fn s u /\ sue_state_rel P u t1 /\
      u.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
      t1.vs_inst_idx = sue_segment_offset segs (phi_prefix_length bb.bb_instructions) /\
      u.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb
Proof
  strip_tac >> drule sue_block_segs_phi_prefix >> strip_tac >>
  drule_all sue_joined_phi_entry >> strip_tac >>
  fs[contextCodegenRelTheory.enters_block_def] >>
  Cases_on `eval_phis s bb.bb_instructions` >>
  gvs[sue_result_rel_def, stateEquivTheory.lift_result_def,sue_segment_offset_def] >>
  metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]
QED

Theorem sue_frame_align_enter:
  wf_function fn /\ fn_inst_wf fn /\
  ir_supply_covers_fn supply fn /\ ir_supply_inst_ok supply /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  sue_state_rel (set (fn_ir_vars fn)) s t /\ sue_function_phi_ready fn supply s t /\
  enters_block fn' t t1 /\ active_inst fn' inst' t1 /\
  (!u inst. enters_block fn s u /\ active_inst fn inst u ==>
      frame_reach C fn s0 inst u) ==>
  sue_frame_align C C' fn fn' s0 inst' t1
Proof
  strip_tac >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt` by
    fs[contextCodegenRelTheory.enters_block_def] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[sue_state_rel_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (drule_all sue_function_lookup_ready_back >> metis_tac[]) >>
  `?segs. lookup_block s.vs_current_bb fn'.fn_blocks =
       SOME (bb with bb_instructions := FLAT segs) /\
     LIST_REL (sue_block_seg_rel (dfg_build_function fn) supply fn') bb.bb_instructions segs /\
     LIST_REL (sue_segment_copies fn supply) bb.bb_instructions segs /\
     sue_exec_split fn supply bb segs` by
    (irule sue_function_exec_segments >> simp[] >> qexists_tac `supply'` >> simp[]) >>
  rename1 `sue_exec_split fn supply bb segs` >>
  `bt = bb with bb_instructions := FLAT segs` by gvs[] >>
  drule sue_block_segs_shape >> strip_tac >>
  `sue_phi_values_agree s t bb.bb_instructions segs` by fs[sue_function_phi_ready_def] >>
  `?u. enters_block fn s u /\ sue_state_rel (set (fn_ir_vars fn)) u t1 /\
       u.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
       t1.vs_inst_idx = sue_segment_offset segs (phi_prefix_length bb.bb_instructions) /\
       u.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb` by
    (irule sue_paired_block_entry >> simp[] >>
     qexistsl [`supply`, `dfg_build_function fn`, `fn'`] >> simp[]) >>
  drule_all sue_expanded_active_lookup >> strip_tac >>
  `bb' = bt` by gvs[] >>
  `u.vs_inst_idx < LENGTH segs` by
    (`u.vs_inst_idx <= LENGTH segs` by simp[venomExecProofsTheory.phi_prefix_length_le] >>
     spose_not_then assume_tac >>
     `u.vs_inst_idx = LENGTH segs` by decide_tac >>
     `t1.vs_inst_idx = LENGTH (FLAT segs)` by metis_tac[sue_segment_offset_end] >>
     gvs[]) >>
  `EL u.vs_inst_idx segs <> []` by fs[listTheory.EVERY_EL] >>
  `0 < LENGTH (EL u.vs_inst_idx segs)` by (Cases_on `EL u.vs_inst_idx segs` >> fs[]) >>
  `inst' = EL 0 (EL u.vs_inst_idx segs)` by
    (drule_all sue_segment_offset_el >> gvs[]) >>
  `active_inst fn (EL u.vs_inst_idx bb.bb_instructions) u` by
    (simp[contextCodegenRelTheory.active_inst_def] >> qexists_tac `bb` >>
     simp[] >> metis_tac[venomExecProofsTheory.lookup_block_label,
                         venomExecProofsTheory.lookup_block_MEM]) >>
  `frame_reach C fn s0 (EL u.vs_inst_idx bb.bb_instructions) u` by metis_tac[] >>
  pure_rewrite_tac[sue_frame_align_def] >>
  qexistsl [`bb`, `bt`, `supply`, `segs`, `u.vs_inst_idx`, `0`, `u`, `sue_idx0 t1`] >>
  simp[sue_idx0_def, sue_state_rel_def, stateFrameTheory.execution_frame_def,
       analysisSimDefsTheory.run_insts_def] >>
  gvs[ir_supply_covers_fn_def, list_subset_def, pred_setTheory.SUBSET_DEF,
      listTheory.EVERY_MEM]
QED

Theorem sue_frame_align_initial:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn supply fn /\ ir_supply_inst_ok supply /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  fn_entry_state fn s0 /\ enters_block fn' s0 t /\ active_inst fn' inst' t ==>
  sue_frame_align C C' fn fn' s0 inst' t
Proof
  strip_tac >> irule sue_frame_align_enter >> simp[] >>
  qexistsl [`s0`, `supply`, `supply'`, `s0`] >>
  fs[sue_state_rel_def, sue_function_phi_ready_no_prev, fn_entry_state_def] >>
  metis_tac[cj 1 frame_reach_rules]
QED

Theorem sue_expand_inst_supply_final_ok_back:
  ctx_bisim C C' /\ ir_supply_inst_ok supply /\
  sue_expand_inst_supply dfg supply inst = (segment,supply') /\
  P SUBSET set supply.irs_used_vars /\
  (!x. MEM (Var x) inst.inst_operands ==> x IN P) /\
  inst_wf inst /\ ~is_alloca_op inst.inst_opcode /\
  sue_state_rel P s b /\
  run_insts 0 C' (BUTLAST segment) b = OK (sue_idx0 t) /\
  step_inst fuel C' (LAST segment) t = OK v ==>
  ?fuel0 u. step_inst fuel0 C inst s = OK u /\ sue_state_rel P u v
Proof
  strip_tac >>
  `sue_result_rel P (step_inst fuel C' inst s) (OK v)` by
    metis_tac[sue_expand_inst_supply_final_step] >>
  `?u. step_inst fuel C' inst s = OK u /\ sue_state_rel P u v` by
    (Cases_on `step_inst fuel C' inst s` >>
     gvs[sue_result_rel_def, stateEquivTheory.lift_result_def]) >>
  drule (cj 2 ctx_bisim_step_inst) >>
  disch_then (qspecl_then [`fuel`, `inst`, `s`] mp_tac) >>
  simp[passSimulationDefsTheory.terminates_def] >> strip_tac >>
  Cases_on `step_inst fuel' C inst s` >>
  gvs[step_result_rel_def, frame_result_rel_def] >> metis_tac[]
QED

Theorem sue_frame_copy_var_covered[local]:
  MEM inst (fn_insts fn) /\ sue_copy_origin fn inst (Var v) ==> v IN set (fn_ir_vars fn)
Proof
  simp[sue_copy_origin_def] >> strip_tac
  >- metis_tac[venomInstTheory.fn_insts_def, venomFnInstsProofsTheory.mem_fn_insts_blocks_rev,
               sue_original_operand_covered] >>
  `MEM (Var v) p.inst_operands` by metis_tac[cfgNormBaseTheory.phi_pairs_mem_var] >>
  metis_tac[venomInstTheory.fn_insts_def, venomFnInstsProofsTheory.mem_fn_insts_blocks_rev,
            sue_original_operand_covered]
QED

Theorem sue_frame_executed_copies[local]:
  !xs b t.
    EVERY (\a. ?op dst. a.inst_opcode = ASSIGN /\
      a.inst_operands = [op] /\ a.inst_outputs = [dst] /\ ~(dst IN P) /\
      (!v. op = Var v ==> v IN P)) xs /\
    sue_state_rel P u b /\ run_insts fuel ctx xs b = OK t ==>
    sue_copies_ready P u xs
Proof
  Induct >- simp[sue_copies_ready_def] >>
  rpt gen_tac >> simp[listTheory.EVERY_DEF] >> strip_tac >>
  `eval_operand op b = eval_operand op u` by metis_tac[sue_state_rel_eval_operand] >>
  drule_all sue_assign_step_result >> simp[] >> strip_tac >>
  Cases_on `eval_operand op u` >>
  gvs[Once analysisSimDefsTheory.run_insts_def] >>
  `sue_state_rel P u (b with vs_vars := b.vs_vars |+ (dst,x))` by
    metis_tac[sue_state_rel_fresh_write] >>
  first_x_assum drule_all >> simp[sue_copies_ready_def]
QED

Theorem sue_frame_prefix_values:
  MEM inst (fn_insts fn) /\ sue_segment_copies fn bs inst seg /\
  set (fn_ir_vars fn) SUBSET set bs.irs_used_vars /\
  sue_state_rel (set (fn_ir_vars fn)) u b /\
  run_insts 0 ctx (TAKE j (FRONT seg)) b = OK (sue_idx0 t) ==>
  sue_state_rel (set (fn_ir_vars fn)) u t /\
  (!a op dst. MEM a (TAKE j (FRONT seg)) /\ a.inst_operands = [op] /\
    a.inst_outputs = [dst] ==> lookup_var dst t = eval_operand op u)
Proof
  strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) (TAKE j (FRONT seg))))` by
    (fs[sue_segment_copies_def] >>
     `FLAT (MAP (\a. a.inst_outputs) (TAKE j (FRONT seg))) ++
      FLAT (MAP (\a. a.inst_outputs) (DROP j (FRONT seg))) =
      FLAT (MAP (\a. a.inst_outputs) (FRONT seg))` by
       (pure_rewrite_tac[GSYM listTheory.FLAT_APPEND,GSYM listTheory.MAP_APPEND,listTheory.TAKE_DROP] >>
        REFL_TAC) >>
     metis_tac[listTheory.ALL_DISTINCT_APPEND]) >>
  `EVERY (\a. ?op dst. a.inst_opcode = ASSIGN /\
      a.inst_operands = [op] /\ a.inst_outputs = [dst] /\ ~(dst IN set (fn_ir_vars fn)) /\
      (!v. op = Var v ==> v IN set (fn_ir_vars fn))) (TAKE j (FRONT seg))` by
    (irule rich_listTheory.EVERY_TAKE >>
     fs[sue_segment_copies_def,listTheory.EVERY_MEM,pred_setTheory.SUBSET_DEF] >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >>
     qexistsl [`op`,`v`] >> simp[] >> metis_tac[sue_frame_copy_var_covered]) >>
  drule_all sue_frame_executed_copies >> strip_tac >>
  drule_all sue_run_insts_copies >>
  disch_then (qspecl_then [`0`,`ctx`] strip_assume_tac) >>
  gvs[] >>
  rpt strip_tac >> qpat_x_assum `!a op v. _ ==> lookup_var v _ = _` drule_all >>
  simp[venomStateTheory.lookup_var_def,sue_idx0_def]
QED

Theorem sue_frame_full_prefix_values[local]:
  MEM inst (fn_insts fn) /\ sue_segment_copies fn bs inst seg /\
  set (fn_ir_vars fn) SUBSET set bs.irs_used_vars /\
  sue_state_rel (set (fn_ir_vars fn)) u b /\
  run_insts 0 ctx (FRONT seg) b = OK (sue_idx0 t) ==>
  sue_state_rel (set (fn_ir_vars fn)) u t /\
  (!a op dst. MEM a (FRONT seg) /\ a.inst_operands = [op] /\
    a.inst_outputs = [dst] ==> lookup_var dst t = eval_operand op u)
Proof
  strip_tac >>
  `run_insts 0 ctx (TAKE (LENGTH (FRONT seg)) (FRONT seg)) b = OK (sue_idx0 t)` by simp[] >>
  drule_all sue_frame_prefix_values >> simp[] >> metis_tac[]
QED

Theorem sue_frame_final_operand_values[local]:
  inst.inst_opcode <> PHI /\ sue_block_seg_rel dfg bs fn' inst seg /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\ sue_state_rel P u t /\
  (!a op dst. MEM a (FRONT seg) /\ a.inst_operands = [op] /\ a.inst_outputs = [dst] ==>
    lookup_var dst t = eval_operand op u) ==>
  LIST_REL (\op nop. eval_operand nop t = eval_operand op u)
    inst.inst_operands (LAST seg).inst_operands
Proof
  strip_tac >> drule_all sue_block_seg_operand_provenance >>
  simp[listTheory.LIST_REL_EL_EQN] >> strip_tac >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!n. n < LENGTH _ ==> _ \/ _` (qspec_then `n` mp_tac) >>
  impl_tac >- decide_tac >> strip_tac
  >- (simp[] >> irule sue_state_rel_eval_operand >> qexists_tac `P` >>
      simp[] >> metis_tac[listTheory.EL_MEM]) >>
  simp[venomStateTheory.eval_operand_def] >> metis_tac[]
QED

Theorem sue_segment_final_ok_back:
  ctx_bisim C C' /\ fn_inst_wf fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  sue_block_seg_rel (dfg_build_function fn) bs fn' (EL i bb.bb_instructions) (EL i segs) /\
  sue_segment_copies fn bs (EL i bb.bb_instructions) (EL i segs) /\
  set (fn_ir_vars fn) SUBSET set bs.irs_used_vars /\
  (EL i bb.bb_instructions).inst_opcode <> PHI /\ i < LENGTH bb.bb_instructions /\
  sue_state_rel (set (fn_ir_vars fn)) u b /\
  run_insts 0 C' (BUTLAST (EL i segs)) b = OK (sue_idx0 t) /\
  step_inst fuel C' (LAST (EL i segs)) t = OK v ==>
  (LAST (EL i segs)).inst_opcode = (EL i bb.bb_instructions).inst_opcode /\
  (!a op dst. MEM a (FRONT (EL i segs)) /\ a.inst_operands = [op] /\ a.inst_outputs = [dst] ==>
    lookup_var dst t = eval_operand op u) /\
  ?fuel0 w. step_inst fuel0 C (EL i bb.bb_instructions) u = OK w /\
            sue_state_rel (set (fn_ir_vars fn)) w v
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `MEM (EL i bb.bb_instructions) bb.bb_instructions` by simp[listTheory.EL_MEM] >>
  `MEM (EL i bb.bb_instructions) (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  `inst_wf (EL i bb.bb_instructions)` by
    metis_tac[venomExecProofsTheory.fn_inst_wf_every_bb, listTheory.EVERY_EL] >>
  `(EL i bb.bb_instructions).inst_opcode <> ALLOCA` by fs[listTheory.EVERY_MEM] >>
  `~is_alloca_op (EL i bb.bb_instructions).inst_opcode` by
    (Cases_on `(EL i bb.bb_instructions).inst_opcode` >> fs[venomInstTheory.is_alloca_op_def]) >>
  `!x. MEM (Var x) (EL i bb.bb_instructions).inst_operands ==> x IN set (fn_ir_vars fn)` by
    metis_tac[sue_original_operand_covered] >>
  drule sue_block_seg_shape >> strip_tac >> simp[] >>
  drule_all sue_frame_full_prefix_values >> strip_tac >> simp[] >>
  drule_all sue_frame_final_operand_values >> strip_tac >>
  `sue_result_rel (set (fn_ir_vars fn)) (step_inst fuel C' (EL i bb.bb_instructions) u) (OK v)` by
    (qpat_x_assum `sue_block_seg_rel _ _ _ _ _` mp_tac >> simp[sue_block_seg_rel_def] >> strip_tac >>
     `LAST (EL i segs) = LAST out` by simp[rich_listTheory.LAST_APPEND_NOT_NIL] >>
     `LIST_REL (\op nop. eval_operand nop t = eval_operand op u)
       (EL i bb.bb_instructions).inst_operands (LAST out).inst_operands` by
        metis_tac[] >>
     `step_inst fuel C' (LAST out) t = OK v` by metis_tac[] >>
     drule_all sue_expand_inst_supply_step_values >>
     disch_then (qspecl_then [`fuel`,`C'`] mp_tac) >> simp[]) >>
  Cases_on `step_inst fuel C' (EL i bb.bb_instructions) u` >>
  gvs[sue_result_rel_def,stateEquivTheory.lift_result_def] >>
  drule (cj 2 ctx_bisim_step_inst) >>
  disch_then (qspecl_then [`fuel`, `EL i bb.bb_instructions`, `u`] mp_tac) >>
  simp[passSimulationDefsTheory.terminates_def] >> strip_tac >>
  Cases_on `step_inst fuel' C (EL i bb.bb_instructions) u` >>
  gvs[step_result_rel_def,frame_result_rel_def] >> metis_tac[]
QED

Theorem sue_frame_segment_at:
  LIST_REL (sue_block_seg_rel dfg bs fn') insts segs /\
  LIST_REL (sue_segment_copies fn bs) insts segs /\ i < LENGTH insts ==>
  i < LENGTH segs /\
  sue_block_seg_rel dfg bs fn' (EL i insts) (EL i segs) /\
  sue_segment_copies fn bs (EL i insts) (EL i segs)
Proof
  simp[listTheory.LIST_REL_EL_EQN]
QED

Theorem sue_frame_segment_prefix_index[local]:
  seg <> [] /\ j < LENGTH seg ==>
  (j < LENGTH (FRONT seg) ==> EL j seg = EL j (FRONT seg)) /\
  (~(j < LENGTH (FRONT seg)) ==>
   j = LENGTH (FRONT seg) /\ EL j seg = LAST seg)
Proof
  strip_tac >>
  conj_tac >> strip_tac
  >- (`j < LENGTH seg - 1` by
        (Cases_on `seg` >> fs[rich_listTheory.LENGTH_FRONT]) >>
      metis_tac[rich_listTheory.FRONT_BY_TAKE,listTheory.EL_TAKE]) >>
  Cases_on `seg` >> fs[rich_listTheory.LENGTH_FRONT, listTheory.LAST_EL] >>
  `j = LENGTH t` by decide_tac >> simp[]
QED

(* The explicit witnesses are the elimination interface of sue_frame_align.
   A copy advances only the target cursor, never the source reachability. *)
Theorem sue_frame_align_copy_advance:
  wf_function fn /\ sue_expand_function_supply supply fn = (fn',supply') /\
  frame_reach C fn s0 (EL i bb.bb_instructions) u /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  LIST_REL (sue_block_seg_rel (dfg_build_function fn) bs fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn bs) bb.bb_instructions segs /\
  sue_exec_split fn bs bb segs /\
  sue_expand_function_supply bs fn = (fn',bt) /\ ir_supply_covers_fn bs fn /\
  bb' = bb with bb_instructions := FLAT segs /\
  ir_supply_inst_ok bs /\ set (fn_ir_vars fn) SUBSET set bs.irs_used_vars /\
  i < LENGTH bb.bb_instructions /\ u.vs_inst_idx = i /\
  phi_prefix_length bb.bb_instructions <= i /\
  j < LENGTH (BUTLAST (EL i segs)) /\
  t.vs_inst_idx = sue_segment_offset segs i + j /\
  inst' = EL j (EL i segs) /\ b.vs_inst_idx = 0 /\
  sue_state_rel (set (fn_ir_vars fn)) u b /\
  run_insts 0 C' (TAKE j (BUTLAST (EL i segs))) b = OK (sue_idx0 t) /\
  step_inst fuel C' inst' t = OK v /\
  active_inst fn' next (v with vs_inst_idx := SUC t.vs_inst_idx) ==>
  sue_frame_align C C' fn fn' s0 next (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  drule_all sue_frame_segment_at >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  `j < LENGTH (EL i segs) /\ SUC j < LENGTH (EL i segs)` by
    (Cases_on `EL i segs` >> fs[rich_listTheory.LENGTH_FRONT]) >>
  `EL j (EL i segs) = EL j (FRONT (EL i segs))` by
    metis_tac[sue_frame_segment_prefix_index] >>
  `EVERY (\a. a.inst_opcode = ASSIGN) (FRONT (EL i segs))` by fs[listTheory.EVERY_MEM] >>
  `run_insts 0 C' (TAKE (SUC j) (BUTLAST (EL i segs))) b =
    OK (sue_idx0 (v with vs_inst_idx := SUC t.vs_inst_idx))` by
    (irule sue_assign_prefix_advance >>
     goal_assum (drule_at Any) >> fs[] >> metis_tac[]) >>
  `inst'.inst_opcode = ASSIGN` by fs[listTheory.EVERY_EL] >>
  `v.vs_current_bb = t.vs_current_bb` by
    (drule venomInstProofsTheory.step_preserves_control_flow >>
     simp[venomInstTheory.is_terminator_def]) >>
  drule_all sue_expanded_active_lookup >> strip_tac >>
  `bb'' = bb'` by gvs[] >>
  `next = EL (SUC j) (EL i segs)` by
    (drule_all sue_segment_offset_el >> strip_tac >>
     gvs[arithmeticTheory.ADD_CLAUSES]) >>
  pure_rewrite_tac[sue_frame_align_def] >>
  qexistsl [`bb`, `bb'`, `bs`, `segs`, `i`, `SUC j`, `u`, `b`] >>
  simp[] >> decide_tac
QED

Theorem sue_frame_align_next:
  ctx_bisim C C' /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  sue_frame_align C C' fn fn' s0 inst' t /\
  ~is_terminator inst'.inst_opcode /\ step_inst fuel C' inst' t = OK v /\
  active_inst fn' next (v with vs_inst_idx := SUC t.vs_inst_idx) ==>
  sue_frame_align C C' fn fn' s0 next (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> qpat_x_assum `sue_frame_align _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE[sue_frame_align_def]) >>
  Cases_on `j < LENGTH (BUTLAST (EL i segs))`
  >- (irule sue_frame_align_copy_advance >> goal_assum (drule_at Any) >>
      goal_assum (drule_at Any) >> metis_tac[]) >>
  drule_all sue_frame_segment_at >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  `j = LENGTH (BUTLAST (EL i segs)) /\ EL j (EL i segs) = LAST (EL i segs)` by
    metis_tac[sue_frame_segment_prefix_index] >>
  `bb_well_formed bb` by metis_tac[venomExecProofsTheory.lookup_block_MEM,
                                  venomExecProofsTheory.wf_function_bb_well_formed] >>
  `(EL i bb.bb_instructions).inst_opcode <> PHI` by metis_tac[sue_phi_suffix_nonphi] >>
  `run_insts 0 C' (BUTLAST (EL i segs)) b = OK (sue_idx0 t)` by fs[] >>
  `step_inst fuel C' (LAST (EL i segs)) t = OK v` by metis_tac[] >>
  drule_all sue_segment_final_ok_back >> strip_tac >>
  `~is_terminator (EL i bb.bb_instructions).inst_opcode` by metis_tac[] >>
  `w.vs_current_bb = u.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  `LENGTH segs = LENGTH bb.bb_instructions` by metis_tac[sue_block_segs_shape] >>
  `SUC t.vs_inst_idx = sue_segment_offset segs (SUC i)` by
    (qspec_then `segs` (qspec_then `i` mp_tac) sue_segment_offset_suc >>
     Cases_on `EL i segs` >> fs[rich_listTheory.LENGTH_BUTLAST] >> decide_tac) >>
  drule_all sue_expanded_active_lookup >> strip_tac >>
  `bb'' = bb'` by gvs[] >>
  `SUC i < LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >> `SUC i = LENGTH segs` by decide_tac >>
     `sue_segment_offset segs (SUC i) = LENGTH (FLAT segs)` by
       metis_tac[sue_segment_offset_end] >> gvs[]) >>
  `EL (SUC i) segs <> []` by
    (drule sue_block_segs_shape >> simp[listTheory.EVERY_EL] >> metis_tac[]) >>
  `next = EL 0 (EL (SUC i) segs)` by
    (qspec_then `segs` (qspec_then `SUC i` (qspec_then `0` mp_tac)) sue_segment_offset_el >>
     Cases_on `EL (SUC i) segs` >> gvs[]) >>
  `active_inst fn (EL (SUC i) bb.bb_instructions)
     (w with vs_inst_idx := SUC u.vs_inst_idx)` by
    (simp[contextCodegenRelTheory.active_inst_def] >> qexists_tac `bb` >>
     simp[] >> metis_tac[venomExecProofsTheory.lookup_block_label,
                            venomExecProofsTheory.lookup_block_MEM]) >>
  `frame_reach C fn s0 (EL (SUC i) bb.bb_instructions)
     (w with vs_inst_idx := SUC u.vs_inst_idx)` by metis_tac[frame_reach_rules] >>
  pure_rewrite_tac[sue_frame_align_def] >>
  qexistsl [`bb`, `bb'`, `bs`, `segs`, `SUC i`, `0`,
    `w with vs_inst_idx := SUC u.vs_inst_idx`, `sue_idx0 v`] >>
  simp[sue_state_rel_def, sue_idx0_def, stateFrameTheory.execution_frame_def,
       analysisSimDefsTheory.run_insts_def] >>
  conj_tac >- (Cases_on `EL (SUC i) segs` >> fs[]) >>
  fs[sue_state_rel_def, stateFrameTheory.execution_frame_def]
QED

Theorem sue_frame_align_block:
  ctx_bisim C C' /\ wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn supply fn /\ ir_supply_inst_ok supply /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  sue_frame_align C C' fn fn' s0 inst' t /\
  is_terminator inst'.inst_opcode /\ step_inst fuel C' inst' t = OK v /\
  ~v.vs_halted /\ enters_block fn' v t1 /\ active_inst fn' next t1 ==>
  sue_frame_align C C' fn fn' s0 next t1
Proof
  strip_tac >> qpat_x_assum `sue_frame_align _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE[sue_frame_align_def]) >>
  drule_all sue_frame_segment_at >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  `~(j < LENGTH (FRONT (EL i segs)))` by
    (strip_tac >>
     `EL j (EL i segs) = EL j (FRONT (EL i segs))` by
       metis_tac[sue_frame_segment_prefix_index] >>
     `inst'.inst_opcode = ASSIGN` by fs[listTheory.EVERY_EL] >>
     fs[venomInstTheory.is_terminator_def]) >>
  `j = LENGTH (FRONT (EL i segs)) /\ inst' = LAST (EL i segs)` by
    metis_tac[sue_frame_segment_prefix_index] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = u.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,venomExecProofsTheory.lookup_block_label] >>
  `bb_well_formed bb` by metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
  `is_terminator (EL i bb.bb_instructions).inst_opcode` by metis_tac[] >>
  `(EL i bb.bb_instructions).inst_opcode <> PHI` by metis_tac[sue_phi_suffix_nonphi] >>
  `run_insts 0 C' (FRONT (EL i segs)) b = OK (sue_idx0 t) /\
   step_inst fuel C' (LAST (EL i segs)) t = OK v` by fs[] >>
  drule_all sue_segment_final_ok_back >> strip_tac >>
  `~w.vs_halted` by fs[sue_state_rel_def, stateFrameTheory.execution_frame_def] >>
  `LAST segs = EL i segs` by
    (`i = PRE (LENGTH bb.bb_instructions)` by metis_tac[venomWfTheory.bb_well_formed_def] >>
     `LENGTH segs = LENGTH bb.bb_instructions` by metis_tac[sue_block_segs_shape] >>
     `segs <> []` by (Cases_on `segs` >> fs[]) >> simp[listTheory.LAST_EL]) >>
  `t.vs_current_bb = u.vs_current_bb` by
    (`MEM (EL i bb.bb_instructions) (fn_insts fn)` by
        metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,listTheory.EL_MEM] >>
     drule_all (cj 1 sue_frame_full_prefix_values) >> simp[sue_state_rel_def]) >>
  `(EL i bb.bb_instructions).inst_opcode <> INVOKE /\
   (LAST (EL i segs)).inst_opcode <> INVOKE` by
    (conj_tac >> strip_tac >> gvs[venomInstTheory.is_terminator_def]) >>
  `sue_block_exit_values bb segs w v` by
    (simp[sue_block_exit_values_def] >> rpt conj_tac
     >- metis_tac[venomExecSemanticsTheory.step_inst_non_invoke,
                  venomExecProofsTheory.step_inst_base_term_prev_bb]
     >- metis_tac[venomExecSemanticsTheory.step_inst_non_invoke,
                  venomExecProofsTheory.step_inst_base_term_prev_bb] >>
     rpt strip_tac >>
     `lookup_var dst v = lookup_var dst t /\ lookup_var w' w = lookup_var w' u` by
       metis_tac[venomExecProofsTheory.step_terminator_preserves_vars] >>
     qpat_assum `!a op dst. _ ==> lookup_var dst t = _`
       (qspecl_then [`a`,`Var w'`,`dst`] mp_tac) >>
     simp[venomStateTheory.eval_operand_def]) >>
  `sue_function_phi_ready fn bs w v` by
    (irule sue_block_exit_phi_ready >> simp[] >> qexistsl [`bb`,`segs`] >> simp[]) >>
  irule sue_frame_align_enter >> simp[] >>
  qexistsl [`w`, `bs`, `bt`, `v`] >> simp[] >> rpt gen_tac >> strip_tac >>
  irule (cj 3 frame_reach_rules) >> goal_assum (drule_at Any) >>
  goal_assum (drule_at Any) >> metis_tac[]
QED

Theorem sue_frame_align_state:
  sue_frame_align C C' fn fn' s0 inst' t ==>
  ?inst u. frame_reach C fn s0 inst u /\
           sue_state_rel (set (fn_ir_vars fn)) u t
Proof
  rw[sue_frame_align_def] >>
  drule_all sue_frame_segment_at >> strip_tac >>
  `MEM (EL u.vs_inst_idx bb.bb_instructions) (fn_insts fn)` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,venomFnInstsProofsTheory.MEM_fn_insts,listTheory.EL_MEM] >>
  drule_all (cj 1 sue_frame_prefix_values) >> strip_tac >> metis_tac[]
QED

Theorem sue_terminating_result_frame:
  terminates r /\ (!st. r <> OK st) /\ sue_result_rel P r r' ==>
  frame_result_rel r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[passSimulationDefsTheory.terminates_def, sue_result_rel_def,
       stateEquivTheory.lift_result_def, frame_result_rel_def, sue_term_rel_def] >>
  metis_tac[]
QED

Theorem sue_run_result_frame:
  terminates (run_blocks fuel ctx fn s) /\
  sue_result_rel P (run_blocks fuel ctx fn s) r' ==>
  frame_result_rel (run_blocks fuel ctx fn s) r'
Proof
  strip_tac >> irule sue_terminating_result_frame >>
  simp[run_blocks_not_OK] >> qexists_tac `P` >> simp[]
QED

Theorem sue_assign_observations:
  a.inst_opcode = ASSIGN /\ sue_state_rel P s t ==>
  mem_corr inst s a t /\ call_corr inst s a t
Proof
  strip_tac >>
  `t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas /\
   t.vs_gas_readings = s.vs_gas_readings /\
   t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_fmp = s.vs_fmp` by
    (fs[sue_state_rel_def] >>
     drule stateFrameTheory.execution_frame_projection >>
     simp[stateFrameTheory.execution_frame_def]) >>
  simp[mem_corr_def, call_corr_def, unitTransformDefsTheory.dalloca_no_wrap_def,
       unitMemInvTheory.inst_mem_ranges_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem sue_eval_operands_related:
  !xs ys. LIST_REL (\op newop. eval_operand newop t = eval_operand op s) xs ys ==>
    eval_operands ys t = eval_operands xs s
Proof
  Induct >> Cases_on `ys` >>
  simp[venomStateTheory.eval_operands_def] >>
  rpt strip_tac >> res_tac >> simp[]
QED

Theorem sue_rewritten_call_observation:
  inst_wf inst /\ execution_frame s = execution_frame t /\
  LIST_REL (\op newop. eval_operand newop t = eval_operand op s)
    inst.inst_operands ops /\
  (!i. i < LENGTH inst.inst_operands ==>
    !lbl. EL i inst.inst_operands = Label lbl ==> EL i ops = Label lbl) ==>
  call_corr inst s (inst with inst_operands := ops) t
Proof
  strip_tac >>
  `execution_frame t = execution_frame s` by metis_tac[] >>
  simp[call_corr_def] >> strip_tac >>
  gvs[inst_wf_def] >>
  `newop = Label lbl` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  gvs[venomExecSemanticsTheory.decode_invoke_def] >>
  irule sue_eval_operands_related >> simp[]
QED

Theorem sue_rewritten_read_ranges_plain[local]:
  inst.inst_opcode <> LOG /\ inst.inst_opcode <> DRET /\
  LIST_REL (\op newop. eval_operand newop t = eval_operand op s)
    inst.inst_operands ops ==>
  source_memory_read_ranges (inst with inst_operands := ops) t =
  source_memory_read_ranges inst s
Proof
  strip_tac >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; MCOPY; RETURN; REVERT; SHA3;
              CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
  >- (qpat_x_assum `MEM _ _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
      simp[contextCodegenRelTheory.source_memory_read_ranges_def] >>
      rpt (qmatch_asmsub_rename_tac `LIST_REL _ xs ys` >>
        Cases_on `xs` >> Cases_on `ys` >>
        gvs[contextCodegenRelTheory.memory_range_of_operands_def])) >>
  (* every other opcode reads no memory, whatever its operands *)
  `!vs (i:instruction). i.inst_opcode = inst.inst_opcode ==>
                        source_memory_read_ranges i vs = []` by
    (simp[contextCodegenRelTheory.source_memory_read_ranges_def] >>
     Cases_on `inst.inst_opcode` >> fs[]) >>
  simp[]
QED

Theorem sue_rewritten_write_ranges_plain[local]:
  inst.inst_opcode <> DRET /\
  LIST_REL (\op newop. eval_operand newop t = eval_operand op s)
    inst.inst_operands ops ==>
  source_memory_write_ranges (inst with inst_operands := ops) t =
  source_memory_write_ranges inst s
Proof
  strip_tac >>
  simp_tac (srw_ss()) [codegenRelTheory.source_memory_write_ranges_def] >>
  Cases_on `inst.inst_opcode` >> simp[] >>
  rpt (qmatch_asmsub_rename_tac `LIST_REL _ xs ys` >>
    Cases_on `xs` >> Cases_on `ys` >>
    gvs[codegenRelTheory.fixed_source_write_range_def,
        codegenRelTheory.sized_source_write_range_def])
QED

Theorem sue_rewritten_dret_ranges[local]:
  inst.inst_opcode = DRET /\ s.vs_call_entry_fmp = t.vs_call_entry_fmp /\
  parse_dret_shape (inst with inst_operands := ops) = parse_dret_shape inst /\
  LIST_REL (\op newop. eval_operand newop t = eval_operand op s)
    inst.inst_operands ops ==>
  inst_mem_ranges (inst with inst_operands := ops) t = inst_mem_ranges inst s
Proof
  strip_tac >> drule sue_eval_operands_related >> strip_tac >>
  simp[unitMemInvTheory.inst_mem_ranges_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       contextCodegenRelTheory.dret_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem sue_rewritten_log_ranges[local]:
  inst_wf inst /\ inst.inst_opcode = LOG /\
  HD ops = HD inst.inst_operands /\
  LIST_REL (\op newop. eval_operand newop t = eval_operand op s)
    inst.inst_operands ops ==>
  source_memory_read_ranges (inst with inst_operands := ops) t =
  source_memory_read_ranges inst s
Proof
  strip_tac >> gvs[inst_wf_def] >>
  rename1 `LIST_REL _ rest tail` >>
  `LENGTH tail = LENGTH rest` by metis_tac[listTheory.LIST_REL_LENGTH] >>
  `LIST_REL (\op newop. eval_operand newop t = eval_operand op s)
     (REVERSE rest) (REVERSE tail)` by
    metis_tac[listTheory.LIST_REL_REVERSE] >>
  `eval_operands (DROP 2 (REVERSE tail)) t =
   eval_operands (DROP 2 (REVERSE rest)) s` by
    (irule sue_eval_operands_related >>
     irule rich_listTheory.LIST_REL_DROP >> simp[]) >>
  `eval_operand (EL 0 (REVERSE tail)) t =
   eval_operand (EL 0 (REVERSE rest)) s /\
   eval_operand (EL 1 (REVERSE tail)) t =
   eval_operand (EL 1 (REVERSE rest)) s` by
    (qpat_x_assum `LIST_REL _ (REVERSE _) (REVERSE _)` mp_tac >>
     pure_rewrite_tac[listTheory.LIST_REL_EL_EQN, listTheory.LENGTH_REVERSE] >>
     strip_tac >> conj_tac
     >- (first_x_assum (qspec_then `0` mp_tac) >>
         BETA_TAC >> disch_then irule >> decide_tac) >>
     first_x_assum (qspec_then `1` mp_tac) >>
     BETA_TAC >> disch_then irule >> decide_tac) >>
  qpat_x_assum `eval_operand (EL 0 _) _ = _`
    (assume_tac o REWRITE_RULE[listTheory.EL]) >>
  simp[contextCodegenRelTheory.source_memory_read_ranges_def,
       contextCodegenRelTheory.memory_range_of_operands_def]
QED

Theorem sue_rewritten_mem_observation:
  inst_wf inst /\ execution_frame s = execution_frame t /\
  LIST_REL (\op newop. eval_operand newop t = eval_operand op s)
    inst.inst_operands ops /\
  (inst.inst_opcode = LOG ==> HD ops = HD inst.inst_operands) /\
  (inst.inst_opcode = DRET ==>
    parse_dret_shape (inst with inst_operands := ops) = parse_dret_shape inst) ==>
  mem_corr inst s (inst with inst_operands := ops) t
Proof
  strip_tac >>
  `t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas /\
   t.vs_gas_readings = s.vs_gas_readings /\
   t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_fmp = s.vs_fmp /\
   s.vs_call_entry_fmp = t.vs_call_entry_fmp` by
    (fs[stateFrameTheory.execution_frame_def,
        venomStateTheory.venom_state_component_equality]) >>
  `dalloca_no_wrap inst s ==>
   dalloca_no_wrap (inst with inst_operands := ops) t` by
    (simp[unitTransformDefsTheory.dalloca_no_wrap_def] >> rpt strip_tac >>
     gvs[listTheory.LIST_REL_CONS2] >> metis_tac[]) >>
  simp[mem_corr_def] >> disj2_tac >>
  Cases_on `inst.inst_opcode = DRET`
  >- (irule sue_rewritten_dret_ranges >> simp[]) >>
  simp[unitMemInvTheory.inst_mem_ranges_def] >>
  `source_memory_write_ranges (inst with inst_operands := ops) t =
   source_memory_write_ranges inst s` by
    (irule sue_rewritten_write_ranges_plain >> simp[]) >>
  simp[] >>
  Cases_on `inst.inst_opcode = LOG`
  >- (irule sue_rewritten_log_ranges >> simp[]) >>
  irule sue_rewritten_read_ranges_plain >> simp[]
QED

Theorem sue_expanded_final_syntax[local]:
  sue_expand_inst_supply dfg si inst = (out,sj) ==>
  LAST out = inst with inst_operands := (LAST out).inst_operands /\
  (!k lbl. k < LENGTH inst.inst_operands /\ EL k inst.inst_operands = Label lbl ==>
    EL k (LAST out).inst_operands = Label lbl) /\
  (inst.inst_opcode = LOG ==> HD (LAST out).inst_operands = HD inst.inst_operands) /\
  (inst.inst_opcode = DRET ==> parse_dret_shape (LAST out) = parse_dret_shape inst)
Proof
  strip_tac >> drule sue_expand_inst_supply_syntax >> strip_tac >>
  qpat_x_assum `out = _` SUBST_ALL_TAC >> simp[] >> rpt conj_tac
  >- (fs[listTheory.LIST_REL_EL_EQN] >> metis_tac[])
  >- (strip_tac >> Cases_on `inst.inst_operands` >- gvs[listTheory.LIST_REL_EL_EQN] >>
      `?rest. (LAST (pre ++ [inst with inst_operands := ops])).inst_operands = h::rest` by
        metis_tac[sue_expand_inst_supply_structural_head] >> gvs[]) >>
  strip_tac >> Cases_on `inst.inst_operands`
  >- gvs[listTheory.LIST_REL_EL_EQN,dretShapeDefsTheory.parse_dret_shape_def] >>
  `?rest. (LAST (pre ++ [inst with inst_operands := ops])).inst_operands = h::rest` by
    metis_tac[sue_expand_inst_supply_structural_head] >>
  Cases_on `h` >> gvs[dretShapeDefsTheory.parse_dret_shape_def,listTheory.LIST_REL_EL_EQN]
QED

Theorem sue_segment_operand_eval:
  ir_supply_inst_ok si /\
  sue_expand_inst_supply dfg si inst = (segment,sj) /\
  P SUBSET set si.irs_used_vars /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\
  sue_state_rel P u b /\ j < LENGTH segment /\
  run_insts 0 ctx (TAKE j (BUTLAST segment)) b = OK (sue_idx0 t) ==>
  sue_state_rel P u t /\
  ((EL j segment).inst_opcode = ASSIGN \/
   (EL j segment = LAST segment /\
    (EL j segment).inst_opcode = inst.inst_opcode /\
    LIST_REL (\op newop. eval_operand newop t = eval_operand op u)
      inst.inst_operands (EL j segment).inst_operands /\
    (!k. k < LENGTH inst.inst_operands ==>
      !lbl. EL k inst.inst_operands = Label lbl ==>
        EL k (EL j segment).inst_operands = Label lbl) /\
    (inst.inst_opcode = LOG ==>
      HD (EL j segment).inst_operands = HD inst.inst_operands) /\
    (inst.inst_opcode = DRET ==>
      parse_dret_shape (EL j segment) = parse_dret_shape inst)))
Proof
  strip_tac >> drule_all sue_expand_inst_supply_segment >> strip_tac >>
  `sue_state_rel P u t` by
    (irule sue_assign_prefix_normalized_rel >> goal_assum (drule_at Any) >>
     simp[] >> fs[rich_listTheory.FRONT_APPEND_NOT_NIL,
       listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP, pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `j < LENGTH assigns`
  >- (disj1_tac >> gvs[listTheory.EL_APPEND_EQN, listTheory.EVERY_EL]) >>
  disj2_tac >> `j = LENGTH assigns` by fs[] >>
  gvs[rich_listTheory.FRONT_APPEND_NOT_NIL, listTheory.EL_APPEND_EQN,
      listTheory.LAST_APPEND_CONS] >>
  Cases_on `sue_should_skip inst.inst_opcode`
  >- (drule sue_expand_inst_supply_skip >> strip_tac >>
      `inst with inst_operands := new_ops = inst` by
        (qpat_x_assum `sue_expand_inst_supply _ _ _ = _` mp_tac >>
         simp[] >> strip_tac >>
         pop_assum (mp_tac o AP_TERM ``LAST : instruction list -> instruction``) >>
         simp[listTheory.LAST_APPEND_CONS]) >>
      qpat_x_assum `inst with inst_operands := new_ops = inst` mp_tac >>
      simp[instruction_component_equality] >> strip_tac >>
      simp[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
      irule sue_state_rel_eval_operand >> qexists_tac `P` >>
      simp[] >> metis_tac[listTheory.MEM_EL]) >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  qabbrev_tac `ist = inst with inst_operands := stored` >>
  Cases_on `sue_expand_ops_supply dfg ist si stored 0` >> PairCases_on `r` >>
  rename1 `sue_expand_ops_supply dfg ist si stored 0 = (pre,ops,ts)` >>
  `stored = DROP 0 ist.inst_operands` by simp[Abbr `ist`] >>
  `!v. MEM (Var v) stored ==> v IN P` by simp[Abbr `stored`] >>
  `pre = assigns /\ ts = sj /\ python_stack_operands inst.inst_opcode ops = new_ops` by
    fs[sue_expand_inst_supply_def,Abbr `ist`,Abbr `stored`,instruction_component_equality] >>
  `LENGTH ops = LENGTH inst.inst_operands` by
    (drule sue_expand_ops_supply_length >> simp[Abbr `stored`]) >>
  drule sue_expanded_final_syntax >> simp[] >> strip_tac >> simp[] >>
  qpat_x_assum `pre = assigns` SUBST_ALL_TAC >>
  drule_all sue_expand_ops_supply_normalized_eval >>
  simp[Abbr `stored`,sue_stack_operands_rel] >> metis_tac[]
QED

Theorem sue_segment_observations:
  inst_wf inst /\ ir_supply_inst_ok si /\
  sue_expand_inst_supply dfg si inst = (segment,sj) /\
  P SUBSET set si.irs_used_vars /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\
  sue_state_rel P u b /\ j < LENGTH segment /\
  run_insts 0 ctx (TAKE j (BUTLAST segment)) b = OK (sue_idx0 t) ==>
  mem_corr inst u (EL j segment) t /\ call_corr inst u (EL j segment) t
Proof
  strip_tac >> drule_all sue_segment_operand_eval >> strip_tac
  >- (irule sue_assign_observations >> simp[] >> qexists_tac `P` >> simp[]) >>
  `(EL j segment) = inst with inst_operands := (EL j segment).inst_operands` by
    (drule_all sue_expand_inst_supply_segment >> strip_tac >>
     gvs[listTheory.LAST_APPEND_CONS]) >>
  `mem_corr inst u (inst with inst_operands := (EL j segment).inst_operands) t /\
   call_corr inst u (inst with inst_operands := (EL j segment).inst_operands) t` by
    (conj_tac
     >- (irule sue_rewritten_mem_observation >> fs[sue_state_rel_def] >> metis_tac[]) >>
     irule sue_rewritten_call_observation >> fs[sue_state_rel_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem sue_joined_final_syntax:
  sue_block_seg_rel dfg bs fn' inst segment ==>
  LAST segment = inst with inst_operands := (LAST segment).inst_operands /\
  (inst.inst_opcode <> PHI ==>
   (!k lbl. k < LENGTH inst.inst_operands /\ EL k inst.inst_operands = Label lbl ==>
      EL k (LAST segment).inst_operands = Label lbl) /\
   (inst.inst_opcode = LOG ==> HD (LAST segment).inst_operands = HD inst.inst_operands) /\
   (inst.inst_opcode = DRET ==> parse_dret_shape (LAST segment) = parse_dret_shape inst))
Proof
  Cases_on `inst.inst_opcode = PHI` >> simp[sue_block_seg_rel_def] >> strip_tac
  >- simp[] >>
  drule sue_expanded_final_syntax >> simp[rich_listTheory.LAST_APPEND_NOT_NIL]
QED

Theorem sue_joined_segment_operand_eval:
  sue_block_seg_rel dfg bs fn' inst segment /\ sue_segment_copies fn bs inst segment /\
  MEM inst (fn_insts fn) /\ set (fn_ir_vars fn) SUBSET set bs.irs_used_vars /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars fn)) /\
  sue_state_rel (set (fn_ir_vars fn)) u b /\ j < LENGTH segment /\
  run_insts 0 ctx (TAKE j (FRONT segment)) b = OK (sue_idx0 t) ==>
  sue_state_rel (set (fn_ir_vars fn)) u t /\
  ((EL j segment).inst_opcode = ASSIGN \/
   (j = LENGTH (FRONT segment) /\ EL j segment = LAST segment /\
    (EL j segment).inst_opcode = inst.inst_opcode /\
    (inst.inst_opcode <> PHI ==>
      LIST_REL (\op newop. eval_operand newop t = eval_operand op u)
        inst.inst_operands (EL j segment).inst_operands)))
Proof
  strip_tac >> drule sue_block_seg_shape >> strip_tac >>
  drule_all sue_frame_prefix_values >> strip_tac >> simp[] >>
  Cases_on `j < LENGTH (FRONT segment)`
  >- (`EL j segment = EL j (FRONT segment)` by metis_tac[sue_frame_segment_prefix_index] >>
      disj1_tac >> fs[listTheory.EVERY_EL]) >>
  `j = LENGTH (FRONT segment) /\ EL j segment = LAST segment` by
    metis_tac[sue_frame_segment_prefix_index] >>
  disj2_tac >> simp[] >> strip_tac >>
  `!a op dst. MEM a (FRONT segment) /\ a.inst_operands = [op] /\
      a.inst_outputs = [dst] ==> lookup_var dst t = eval_operand op u` by
    (fs[listTheory.TAKE_LENGTH_ID] >> metis_tac[]) >>
  drule_all sue_frame_final_operand_values >> simp[]
QED

Theorem sue_joined_segment_observations:
  inst_wf inst /\ sue_block_seg_rel dfg bs fn' inst segment /\ sue_segment_copies fn bs inst segment /\
  MEM inst (fn_insts fn) /\ set (fn_ir_vars fn) SUBSET set bs.irs_used_vars /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars fn)) /\
  sue_state_rel (set (fn_ir_vars fn)) u b /\ j < LENGTH segment /\
  run_insts 0 ctx (TAKE j (FRONT segment)) b = OK (sue_idx0 t) ==>
  mem_corr inst u (EL j segment) t /\ call_corr inst u (EL j segment) t
Proof
  strip_tac >> drule_all sue_joined_segment_operand_eval >> strip_tac
  >- (irule sue_assign_observations >> simp[] >> qexists_tac `set (fn_ir_vars fn)` >> simp[]) >>
  `execution_frame u = execution_frame t` by fs[sue_state_rel_def] >>
  Cases_on `inst.inst_opcode = PHI`
  >- fs[mem_corr_def,call_corr_def,unitTransformDefsTheory.dalloca_no_wrap_def,
        unitMemInvTheory.inst_mem_ranges_def,contextCodegenRelTheory.source_memory_read_ranges_def,
        codegenRelTheory.source_memory_write_ranges_def,stateFrameTheory.execution_frame_def] >>
  drule sue_joined_final_syntax >> simp[] >> strip_tac >>
  `(inst.inst_opcode = DRET ==> parse_dret_shape (inst with inst_operands := (LAST segment).inst_operands) =
      parse_dret_shape inst)` by
    (strip_tac >> qpat_assum `LAST segment = _` (fn th => pure_once_rewrite_tac[GSYM th]) >> simp[]) >>
  `LIST_REL (\op nop. eval_operand nop t = eval_operand op u)
     inst.inst_operands (LAST segment).inst_operands` by
    (qpat_assum `EL j segment = _` (fn th => pure_once_rewrite_tac[GSYM th]) >> fs[]) >>
  `mem_corr inst u (inst with inst_operands := (LAST segment).inst_operands) t /\
   call_corr inst u (inst with inst_operands := (LAST segment).inst_operands) t` by
    (conj_tac >- (irule sue_rewritten_mem_observation >> fs[]) >>
     irule sue_rewritten_call_observation >> fs[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem sue_frame_align_observations:
  fn_inst_wf fn /\ sue_frame_align C C' fn fn' s0 inst' t ==>
  ?inst u. frame_reach C fn s0 inst u /\
           mem_corr inst u inst' t /\ call_corr inst u inst' t
Proof
  rw[sue_frame_align_def] >>
  `MEM bb fn.fn_blocks` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `inst_wf (EL u.vs_inst_idx bb.bb_instructions)` by
    metis_tac[venomExecProofsTheory.fn_inst_wf_every_bb, listTheory.EVERY_EL] >>
  `!v. MEM (Var v) (EL u.vs_inst_idx bb.bb_instructions).inst_operands ==>
       v IN set (fn_ir_vars fn)` by
    metis_tac[sue_original_operand_covered, listTheory.MEM_EL] >>
  drule_all sue_frame_segment_at >> strip_tac >>
  `MEM (EL u.vs_inst_idx bb.bb_instructions) (fn_insts fn)` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,listTheory.EL_MEM] >>
  drule_all sue_joined_segment_observations >> strip_tac >>
  qexistsl [`EL u.vs_inst_idx bb.bb_instructions`, `u`] >> simp[]
QED

(* Static transport of revert forwarding.  The copies in a joined prefix
   write distinct fresh names, including the copies for outgoing PHI edges. *)
Theorem sue_joined_prefix_rf_shape[local]:
  sue_segment_copies fn bs inst seg /\ MEM inst (fn_insts fn) /\
  P = set (fn_ir_vars fn) /\ P SUBSET set bs.irs_used_vars ==>
  EVERY (\a. ?op v. a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
                  a.inst_outputs = [v] /\ v NOTIN P /\
                  (!w. op = Var w ==> w IN P)) (REVERSE (FRONT seg)) /\
  ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) (REVERSE (FRONT seg))))
Proof
  simp[sue_segment_copies_def,listTheory.MAP_REVERSE,listTheory.ALL_DISTINCT_FLAT_REVERSE,
       listTheory.EVERY_MEM,listTheory.MEM_REVERSE,pred_setTheory.SUBSET_DEF] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexistsl [`op`,`v`] >> simp[] >> metis_tac[sue_frame_copy_var_covered]
QED

Theorem sue_rf_fresh_prefix[local]:
  EVERY (\a. ?op v. a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
                   a.inst_outputs = [v] /\ v NOTIN P /\
                   (!w. op = Var w ==> w IN P)) xs ==>
  EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1 /\ LENGTH a.inst_operands = 1) xs /\
  (!op. (!v. op = Var v ==> v IN P) ==> resolve_block_assigns xs op = op)
Proof
  simp[listTheory.EVERY_MEM] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[]) >>
  rpt strip_tac >> irule contextCodegenRelPropsTheory.resolve_block_assigns_no_write >>
  simp[listTheory.EVERY_MEM] >> Cases_on `op` >> simp[] >>
  rpt strip_tac >> qpat_x_assum `!a. MEM a xs ==> _` drule >> strip_tac >> fs[]
QED

Theorem sue_rf_fresh_copy_value[local]:
  !xs. EVERY (\a. ?op v. a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
                   a.inst_outputs = [v] /\ v NOTIN P /\
                   (!w. op = Var w ==> w IN P)) xs /\
    ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) xs)) /\ MEM a xs /\
    a.inst_operands = [op] /\ a.inst_outputs = [v] ==>
    resolve_block_assigns xs (Var v) = op
Proof
  Induct >> simp[listTheory.ALL_DISTINCT_APPEND] >> rpt strip_tac >> gvs[]
  >- (drule_all contextCodegenRelPropsTheory.resolve_block_assigns_copy_cons >> simp[] >>
      drule sue_rf_fresh_prefix >> simp[]) >>
  `MEM v (FLAT (MAP (\a. a.inst_outputs) xs))` by
    (simp[listTheory.MEM_FLAT,listTheory.MEM_MAP] >> metis_tac[listTheory.MEM]) >>
  `~MEM v h.inst_outputs` by (simp[] >> metis_tac[]) >>
  simp[contextCodegenRelTheory.resolve_block_assigns_def]
QED

Theorem sue_joined_rf_segment_resolve[local]:
  sue_block_seg_rel dfg bs fn' inst seg /\ inst.inst_opcode <> PHI /\
  sue_segment_copies fn bs inst seg /\ MEM inst (fn_insts fn) /\
  P = set (fn_ir_vars fn) /\ P SUBSET set bs.irs_used_vars /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) ==>
  LIST_REL (\op nop. resolve_block_assigns (REVERSE (FRONT seg)) nop = op)
    inst.inst_operands (LAST seg).inst_operands
Proof
  strip_tac >> drule_all sue_joined_prefix_rf_shape >> strip_tac >>
  drule_all sue_block_seg_operand_provenance >>
  simp[listTheory.LIST_REL_EL_EQN] >> strip_tac >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!n. n < LENGTH _ ==> _ \/ _` (qspec_then `n` mp_tac) >>
  impl_tac >- decide_tac >> strip_tac
  >- (simp[] >> drule sue_rf_fresh_prefix >> strip_tac >> first_x_assum irule >>
      metis_tac[listTheory.EL_MEM]) >>
  simp[] >> irule sue_rf_fresh_copy_value >> simp[] >>
  conj_tac >- (qexists_tac `P` >> fs[]) >>
  qexists_tac `a` >> simp[listTheory.MEM_REVERSE]
QED

Theorem sue_joined_step_back[local]:
  sue_block_seg_rel dfg bs fn' inst seg ==>
  step_back_assign (LAST seg) op = step_back_assign inst op
Proof
  Cases_on `inst.inst_opcode = PHI` >> simp[sue_block_seg_rel_def] >> strip_tac
  >- (Cases_on `op` >> simp[contextCodegenRelTheory.step_back_assign_def]) >>
  simp[rich_listTheory.LAST_APPEND_NOT_NIL] >> metis_tac[sue_expand_inst_supply_step_back]
QED

Theorem sue_joined_rf_same_after[local]:
  !xs segs p q.
    LIST_REL (sue_block_seg_rel dfg bs fn') xs segs /\
    LIST_REL (sue_segment_copies fn bs) xs segs /\ EVERY (\i. MEM i (fn_insts fn)) xs /\
    (!i v. MEM i xs /\ MEM (Var v) i.inst_operands ==> v IN P) /\
    P = set (fn_ir_vars fn) /\ P SUBSET set bs.irs_used_vars /\
    (!v. p = Var v ==> v IN P) /\ (!v. q = Var v ==> v IN P) /\
    same_after_assigns (REVERSE xs) p q ==>
    same_after_assigns (REVERSE (FLAT segs)) p q
Proof
  Induct using listTheory.SNOC_INDUCT >- simp[] >>
  rpt gen_tac >> simp[listTheory.LIST_REL_SNOC,rich_listTheory.FLAT_SNOC] >> strip_tac >>
  Cases_on `p = q` >- simp[] >>
  rename1 `sue_block_seg_rel dfg bs fn' i seg` >>
  drule sue_block_seg_shape >> strip_tac >>
  `REVERSE seg = LAST seg :: REVERSE (FRONT seg)` by
    metis_tac[listTheory.APPEND_FRONT_LAST,listTheory.REVERSE_APPEND,listTheory.REVERSE_DEF,listTheory.APPEND] >>
  `!op. step_back_assign (LAST seg) op = step_back_assign i op` by
    metis_tac[sue_joined_step_back] >>
  Cases_on `step_back_assign i p` >> Cases_on `step_back_assign i q` >>
  gvs[rich_listTheory.FLAT_SNOC,listTheory.REVERSE_APPEND,listTheory.REVERSE_SNOC,
      contextCodegenRelTheory.same_after_assigns_def] >>
  rename1 `step_back_assign i p = SOME p0` >> rename1 `step_back_assign i q = SOME q0` >>
  `!v. MEM (Var v) i.inst_operands ==> v IN set (fn_ir_vars fn)` by metis_tac[listTheory.MEM] >>
  `(!v. p0 = Var v ==> v IN set (fn_ir_vars fn)) /\
   (!v. q0 = Var v ==> v IN set (fn_ir_vars fn))` by
    (qpat_x_assum `!segs p q. _` kall_tac >>
     metis_tac[contextCodegenRelPropsTheory.step_back_assign_preserves_vars]) >>
  irule contextCodegenRelPropsTheory.same_after_assigns_copy_prefix >>
  `set (fn_ir_vars fn) = set (fn_ir_vars fn)` by REFL_TAC >>
  drule_all sue_joined_prefix_rf_shape >> strip_tac >> drule sue_rf_fresh_prefix >> strip_tac >>
  simp[] >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem sue_joined_rf_gap[local]:
  !xs segs. LIST_REL (sue_block_seg_rel dfg bs fn') xs segs /\
    EVERY (\i. i.inst_opcode = ASSIGN) xs ==> FLAT segs = xs
Proof
  Induct >> Cases_on `segs` >> simp[] >> rpt strip_tac >>
  rename1 `sue_block_seg_rel dfg bs fn' inst seg` >>
  `inst.inst_opcode <> PHI` by simp[] >>
  `~is_terminator inst.inst_opcode` by simp[venomInstTheory.is_terminator_def] >>
  drule_all (iffLR sue_block_seg_ordinary_exact) >> strip_tac >>
  gvs[sue_expand_inst_supply_def,sue_should_skip_def]
QED

Theorem sue_joined_endpoint_lookup[local]:
  i < LENGTH segs /\ EL i segs <> [] ==>
  get_instruction (bb with bb_instructions := FLAT segs)
    (sue_segment_offset segs i + LENGTH (EL i segs) - 1) = SOME (LAST (EL i segs))
Proof
  strip_tac >>
  `LENGTH (EL i segs) > 0` by (Cases_on `EL i segs` >> fs[]) >>
  `sue_segment_offset segs i + LENGTH (EL i segs) - 1 =
   sue_segment_offset segs i + (LENGTH (EL i segs) - 1)` by decide_tac >>
  `sue_segment_offset segs (SUC i) <= LENGTH (FLAT segs)` by
    (irule sue_segment_offset_bound >> simp[]) >>
  `sue_segment_offset segs (SUC i) =
   sue_segment_offset segs i + LENGTH (EL i segs)` by
    (irule sue_segment_offset_suc >> simp[]) >>
  `sue_segment_offset segs i + (LENGTH (EL i segs) - 1) < LENGTH (FLAT segs)` by decide_tac >>
  `EL (sue_segment_offset segs i + (LENGTH (EL i segs) - 1)) (FLAT segs) =
   EL (LENGTH (EL i segs) - 1) (EL i segs)` by
    (irule sue_segment_offset_el >> simp[]) >>
  simp[venomInstTheory.get_instruction_def,listTheory.LAST_EL,arithmeticTheory.PRE_SUB1] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem sue_joined_rf_layout[local]:
  LIST_REL (sue_block_seg_rel dfg bs fn') xs segs /\
  i < j /\ j < LENGTH xs /\
  EVERY (\a. a.inst_opcode = ASSIGN) (TAKE (j-SUC i) (DROP (SUC i) xs)) ==>
  sue_segment_offset segs i + LENGTH (EL i segs) - 1 <
    sue_segment_offset segs j + LENGTH (EL j segs) - 1 /\
  TAKE ((sue_segment_offset segs j + LENGTH (EL j segs) - 1) -
        SUC (sue_segment_offset segs i + LENGTH (EL i segs) - 1))
    (DROP (SUC (sue_segment_offset segs i + LENGTH (EL i segs) - 1)) (FLAT segs)) =
    TAKE (j-SUC i) (DROP (SUC i) xs) ++ FRONT (EL j segs)
Proof
  strip_tac >> drule sue_block_segs_shape >> strip_tac >>
  `i < LENGTH segs /\ j < LENGTH segs /\ EL i segs <> [] /\ EL j segs <> []` by
    (fs[listTheory.EVERY_EL] >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
  `LENGTH (EL i segs) > 0 /\ LENGTH (EL j segs) > 0` by
    (Cases_on `EL i segs` >> Cases_on `EL j segs` >> gvs[]) >>
  `sue_segment_offset segs (SUC i) = sue_segment_offset segs i + LENGTH (EL i segs)` by
    (irule sue_segment_offset_suc >> simp[]) >>
  `sue_segment_offset segs (SUC i) <= sue_segment_offset segs j` by
    (irule sue_segment_offset_mono >> simp[]) >>
  `SUC (sue_segment_offset segs i + LENGTH (EL i segs) - 1) =
   sue_segment_offset segs (SUC i)` by decide_tac >>
  conj_tac >- decide_tac >>
  `FLAT (TAKE (j-SUC i) (DROP (SUC i) segs)) = TAKE (j-SUC i) (DROP (SUC i) xs)` by
    (irule sue_joined_rf_gap >> simp[] >> qexistsl [`bs`, `dfg`, `fn'`] >>
     irule rich_listTheory.LIST_REL_TAKE >> irule rich_listTheory.LIST_REL_DROP >> simp[]) >>
  qspecl_then [`segs : instruction list list`, `SUC i`, `j`] mp_tac sue_segment_endpoint_gap >> simp[]
QED

Theorem sue_joined_rf_endpoint[local]:
  LIST_REL (sue_block_seg_rel dfg bs fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn bs) bb.bb_instructions segs /\
  i < LENGTH bb.bb_instructions /\ MEM bb fn.fn_blocks /\
  P = set (fn_ir_vars fn) /\ P SUBSET set bs.irs_used_vars ==>
  i < LENGTH segs /\ EL i segs <> [] /\
  get_instruction (bb with bb_instructions := FLAT segs)
    (sue_segment_offset segs i + LENGTH (EL i segs) - 1) = SOME (LAST (EL i segs)) /\
  (LAST (EL i segs)).inst_opcode = (EL i bb.bb_instructions).inst_opcode /\
  EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1 /\ LENGTH a.inst_operands = 1)
    (REVERSE (FRONT (EL i segs))) /\
  (!op. (!v. op = Var v ==> v IN P) ==>
    resolve_block_assigns (REVERSE (FRONT (EL i segs))) op = op) /\
  ((EL i bb.bb_instructions).inst_opcode <> PHI ==>
   LIST_REL (\op nop. resolve_block_assigns (REVERSE (FRONT (EL i segs))) nop = op)
     (EL i bb.bb_instructions).inst_operands (LAST (EL i segs)).inst_operands)
Proof
  strip_tac >> drule_all sue_frame_segment_at >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  `MEM (EL i bb.bb_instructions) (fn_insts fn)` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,listTheory.EL_MEM] >>
  `!v. MEM (Var v) (EL i bb.bb_instructions).inst_operands ==> v IN P` by
    metis_tac[sue_original_operand_covered,listTheory.EL_MEM] >>
  drule_all sue_joined_endpoint_lookup >> strip_tac >>
  drule_all sue_joined_prefix_rf_shape >> strip_tac >>
  drule sue_rf_fresh_prefix >> strip_tac >> simp[] >> strip_tac >>
  drule_all sue_joined_rf_segment_resolve >> simp[]
QED

Theorem sue_joined_rf_endpoint_compare[local]:
  LIST_REL (sue_block_seg_rel dfg bs fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn bs) bb.bb_instructions segs /\
  i < LENGTH bb.bb_instructions /\ MEM bb fn.fn_blocks /\
  P = set (fn_ir_vars fn) /\ P SUBSET set bs.irs_used_vars /\
  (!v. p = Var v ==> v IN P) /\ (!v. q = Var v ==> v IN P) /\
  resolve_block_assigns (REVERSE (FRONT (EL i segs))) p' = p /\
  same_after_assigns (REVERSE (TAKE i bb.bb_instructions)) p q ==>
  same_after_assigns
    (REVERSE (TAKE (sue_segment_offset segs i + LENGTH (EL i segs) - 1) (FLAT segs))) p' q
Proof
  strip_tac >> drule_all sue_joined_rf_endpoint >> strip_tac >>
  qspecl_then [`segs : instruction list list`, `i`] mp_tac sue_segment_endpoint_prefix >>
  simp[] >> disch_then SUBST1_TAC >> simp[listTheory.REVERSE_APPEND] >>
  irule contextCodegenRelPropsTheory.same_after_assigns_copy_prefix >>
  `resolve_block_assigns (REVERSE (FRONT (EL i segs))) q = q` by metis_tac[] >>
  simp[] >>
  `LIST_REL (sue_block_seg_rel dfg bs fn') (TAKE i bb.bb_instructions) (TAKE i segs) /\
   LIST_REL (sue_segment_copies fn bs) (TAKE i bb.bb_instructions) (TAKE i segs)` by
    simp[rich_listTheory.LIST_REL_TAKE] >>
  irule sue_joined_rf_same_after >>
  goal_assum (drule_at Any) >> qexistsl [`P`, `dfg`, `fn'`] >>
  `!a. MEM a (TAKE i bb.bb_instructions) ==> MEM a bb.bb_instructions` by
    metis_tac[listTheory.MEM_APPEND,listTheory.TAKE_DROP] >>
  simp[listTheory.EVERY_MEM] >>
  metis_tac[sue_original_operand_covered,venomFnInstsProofsTheory.MEM_fn_insts]
QED

Theorem sue_rf_operands_two[local]:
  LIST_REL R [p;rds] xs <=> ?pb rb. xs = [pb;rb] /\ R p pb /\ R rds rb
Proof
  simp[listTheory.LIST_REL_CONS1] >> metis_tac[]
QED

Theorem sue_rf_operands_three[local]:
  LIST_REL R [p;src;rds] xs <=> ?pa sa ra. xs = [pa;sa;ra] /\ R p pa /\ R src sa /\ R rds ra
Proof
  simp[listTheory.LIST_REL_CONS1] >> metis_tac[]
QED

Theorem sue_joined_revert_forward_pair:
  LIST_REL (sue_block_seg_rel dfg bs fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn bs) bb.bb_instructions segs /\
  MEM bb fn.fn_blocks /\
  P = set (fn_ir_vars fn) /\ P SUBSET set bs.irs_used_vars /\
  revert_forward_pair bb i j ==>
  revert_forward_pair (bb with bb_instructions := FLAT segs)
    (sue_segment_offset segs i + LENGTH (EL i segs) - 1)
    (sue_segment_offset segs j + LENGTH (EL j segs) - 1)
Proof
  strip_tac >>
  qpat_x_assum `revert_forward_pair bb i j`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [contextCodegenRelTheory.revert_forward_pair_def,venomInstTheory.get_instruction_def]) >>
  `EVERY (\a. a.inst_opcode = ASSIGN)
     (TAKE (j-SUC i) (DROP (SUC i) bb.bb_instructions))` by
    (simp[listTheory.EVERY_EL,listTheory.EL_TAKE,listTheory.EL_DROP] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  drule_all sue_joined_rf_layout >> strip_tac >>
  qmatch_goalsub_abbrev_tac `revert_forward_pair _ ii jj` >>
  qmatch_asmsub_abbrev_tac `EVERY _ gap` >>
  qpat_x_assum `!k. _` kall_tac >>
  mp_tac sue_joined_rf_endpoint >> simp[sue_rf_operands_three] >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `j`] sue_joined_rf_endpoint) >> simp[sue_rf_operands_two] >> strip_tac >>
  rename1 `(LAST (EL i segs)).inst_operands = [pa;sa;ra]` >>
  rename1 `(LAST (EL j segs)).inst_operands = [pb;rb]` >>
  pure_rewrite_tac[contextCodegenRelTheory.revert_forward_pair_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- suspend "gap_assigns" >>
  qexistsl [`LAST (EL i segs)`,`LAST (EL j segs)`,`pa`,`sa`,`ra`,`pb`,`rb`] >>
  asm_rewrite_tac[] >> suspend "comparisons"
QED

Resume sue_joined_revert_forward_pair[comparisons]:
  asm_rewrite_tac[venomInstTheory.basic_block_accessors,listTheory.REVERSE_APPEND] >>
  `!op. resolve_block_assigns (REVERSE (FRONT (EL j segs)) ++ REVERSE gap) op =
    resolve_block_assigns (REVERSE gap) (resolve_block_assigns (REVERSE (FRONT (EL j segs))) op)` by
    (irule contextCodegenRelPropsTheory.resolve_block_assigns_copy_append >> simp[]) >>
  simp[listTheory.REVERSE_APPEND] >>
  `!op v. MEM op [p;src;rds;p';rds'] /\ op = Var v ==> v IN P` by
    (rpt strip_tac >>
     `MEM (EL i bb.bb_instructions) bb.bb_instructions /\
      MEM (EL j bb.bb_instructions) bb.bb_instructions` by simp[listTheory.EL_MEM] >>
     metis_tac[sue_original_operand_covered,listTheory.MEM]) >>
  `EVERY (\inst. !v. MEM (Var v) inst.inst_operands ==> v IN P) (REVERSE gap)` by
    (simp[listTheory.EVERY_MEM,listTheory.MEM_REVERSE,Abbr `gap`] >>
     metis_tac[sue_original_operand_covered,listTheory.MEM_APPEND,listTheory.TAKE_DROP]) >>
  `(!v. resolve_block_assigns (REVERSE gap) p' = Var v ==> v IN P) /\
   (!v. resolve_block_assigns (REVERSE gap) rds' = Var v ==> v IN P)` by
    metis_tac[contextCodegenRelPropsTheory.resolve_block_assigns_preserves_vars,listTheory.MEM] >>
  simp[Abbr `ii`] >> rpt conj_tac >>
  PURE_ONCE_REWRITE_TAC[arithmeticTheory.ADD_COMM] >>
  irule sue_joined_rf_endpoint_compare >>
  qexistsl [`P`,`bb`,`bs`,`dfg`,`fn`,`fn'`] >>
  simp[] >> metis_tac[listTheory.MEM,venomStateTheory.operand_distinct]
QED

Resume sue_joined_revert_forward_pair[gap_assigns]:
  `EVERY (\a. a.inst_opcode = ASSIGN)
    (TAKE (jj-SUC ii) (DROP (SUC ii) (FLAT segs)))` by
    (asm_rewrite_tac[listTheory.EVERY_APPEND] >>
     gvs[listTheory.EVERY_MEM,listTheory.MEM_REVERSE]) >>
  qpat_x_assum `TAKE _ _ = _` kall_tac >>
  rpt strip_tac >> gvs[venomInstTheory.get_instruction_def] >>
  qpat_x_assum `EVERY _ (TAKE _ _)` mp_tac >>
  simp[listTheory.EVERY_EL,listTheory.EL_TAKE,listTheory.EL_DROP] >>
  disch_then (qspec_then `k-SUC ii` mp_tac) >> simp[] >>
  `SUC ii + (k-SUC ii) = k /\ k-SUC ii < jj-SUC ii /\
   k-SUC ii < LENGTH (FLAT segs) - SUC ii` by decide_tac >> simp[]
QED

Finalise sue_joined_revert_forward_pair

Theorem sue_aligned_decode_read[local]:
  fn_inst_wf fn /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME (bb with bb_instructions := FLAT segs) /\
  LIST_REL (sue_block_seg_rel (dfg_build_function fn) bs fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn bs) bb.bb_instructions segs /\
  ir_supply_inst_ok bs /\ set (fn_ir_vars fn) SUBSET set bs.irs_used_vars /\
  i < LENGTH bb.bb_instructions /\ u.vs_inst_idx = i /\
  t.vs_inst_idx = sue_segment_offset segs i + LENGTH (EL i segs) - 1 /\
  sue_state_rel (set (fn_ir_vars fn)) u b /\
  run_insts 0 C' (BUTLAST (EL i segs)) b = OK (sue_idx0 t) /\
  decode_read_at fn (EL i bb.bb_instructions) u ==>
  decode_read_at fn' (LAST (EL i segs)) t
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `EVERY (\inst. inst_wf inst /\
       (!v. MEM (Var v) inst.inst_operands ==> v IN set (fn_ir_vars fn)))
       bb.bb_instructions` by
    (rw[listTheory.EVERY_MEM] >>
     metis_tac[sue_original_operand_covered, venomExecProofsTheory.fn_inst_wf_every_bb,
               listTheory.EVERY_MEM]) >>
  `MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3] /\
    decode_abort_prefix_at bb u` by
    (qpat_x_assum `decode_read_at fn _ u` mp_tac >>
     simp[decodeAbortDefsTheory.decode_read_at_def]) >>
  `?m u1 out. read_window_anchored bb.bb_instructions i m /\
    step_inst_base (EL i bb.bb_instructions) u = OK u1 /\
    (EL i bb.bb_instructions).inst_outputs = [out] /\
    !v. pure_decode_run (TAKE (m - i) (DROP (SUC i) bb.bb_instructions))
          (update_var out v u1 with vs_inst_idx := SUC i)` by
    (qpat_x_assum `decode_abort_prefix_at bb u` mp_tac >>
     fs[decodeAbortDefsTheory.decode_abort_prefix_at_def]) >>
  `inst_wf (EL i bb.bb_instructions) /\
   (!v. MEM (Var v) (EL i bb.bb_instructions).inst_operands ==> v IN set (fn_ir_vars fn))` by
    (qpat_assum `EVERY _ bb.bb_instructions`
      (mp_tac o Q.SPEC `i` o SRULE [listTheory.EVERY_EL]) >> simp[]) >>
  drule_all sue_frame_segment_at >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  `~is_terminator (EL i bb.bb_instructions).inst_opcode /\
    (EL i bb.bb_instructions).inst_opcode <> PHI /\
    (EL i bb.bb_instructions).inst_opcode <> INVOKE /\
    ~is_alloca_op (EL i bb.bb_instructions).inst_opcode` by
    gvs[is_alloca_op_def, is_terminator_def] >>
  drule_all (iffLR sue_block_seg_ordinary_exact) >> strip_tac >>
  `ir_supply_inst_ok si /\ set (fn_ir_vars fn) SUBSET set si.irs_used_vars` by
    fs[sue_supply_extends_def, pred_setTheory.SUBSET_DEF] >>
  `sue_result_rel (set (fn_ir_vars fn))
    (step_inst 0 C' (EL i bb.bb_instructions) u)
    (step_inst 0 C' (LAST (EL i segs)) t)` by
    (irule sue_expand_inst_supply_final_step >> metis_tac[]) >>
  `?t1. step_inst_base (LAST (EL i segs)) t = OK t1 /\
        sue_state_rel (set (fn_ir_vars fn)) u1 t1` by
    (Cases_on `step_inst_base (LAST (EL i segs)) t` >>
     gvs[venomExecSemanticsTheory.step_inst_non_invoke, sue_result_rel_def, stateEquivTheory.lift_result_def]) >>
  `sue_segment_offset segs (SUC i) = SUC t.vs_inst_idx` by
    (simp[sue_segment_offset_suc] >> Cases_on `EL i segs` >> fs[] >> decide_tac) >>
  `get_instruction (bb with bb_instructions := FLAT segs) t.vs_inst_idx =
    SOME (LAST (EL i segs))` by
    (qpat_assum `t.vs_inst_idx = _` (fn th => PURE_REWRITE_TAC [th]) >>
     irule sue_joined_endpoint_lookup >> simp[]) >>
  `t.vs_inst_idx < LENGTH (FLAT segs) /\
    EL t.vs_inst_idx (FLAT segs) = LAST (EL i segs)` by
    (qpat_x_assum `get_instruction _ t.vs_inst_idx = _` mp_tac >>
     simp[get_instruction_def] >> IF_CASES_TAC >> simp[]) >>
  `MEM (LAST (EL i segs)).inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[] >>
  `decode_abort_prefix_at (bb with bb_instructions := FLAT segs) t`
    suffices_by
    (REWRITE_TAC [decodeAbortDefsTheory.decode_read_at_def] >> metis_tac[]) >>
  drule_all sue_segments_read_window_anchored >> strip_tac >>
  `read_window_anchored (FLAT segs) t.vs_inst_idx
      (sue_segment_offset segs (SUC m) - 1)` by
    (`sue_segment_offset segs (SUC i) - 1 = t.vs_inst_idx` by decide_tac >>
     metis_tac[]) >>
  `t.vs_inst_idx < LENGTH (bb with bb_instructions := FLAT segs).bb_instructions /\
    MEM (EL t.vs_inst_idx (bb with bb_instructions := FLAT segs).bb_instructions)
        .inst_opcode [MLOAD; ILOAD; SHA3]` by
    (REWRITE_TAC [venomInstTheory.basic_block_accfupds, combinTheory.K_THM] >> metis_tac[]) >>
  pop_assum (fn th => PURE_REWRITE_TAC [decodeAbortDefsTheory.decode_abort_prefix_at_def,
                                       th, COND_CLAUSES]) >>
  REWRITE_TAC [venomInstTheory.basic_block_accfupds, combinTheory.K_THM] >>
  qpat_assum `EL t.vs_inst_idx (FLAT segs) = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `t.vs_inst_idx < LENGTH (FLAT segs)`
    (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >>
  qexistsl_tac [`sue_segment_offset segs (SUC m) - 1`, `t1`, `out`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[] >>
  gen_tac >>
  `sue_segment_offset segs (SUC m) - 1 - t.vs_inst_idx =
      sue_segment_offset segs (SUC m) - sue_segment_offset segs (SUC i)` by decide_tac >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `sue_segment_offset segs (SUC i) = SUC t.vs_inst_idx`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  `i < m /\ m < LENGTH bb.bb_instructions` by
    fs[decodeAbortDefsTheory.read_window_anchored_def] >>
  irule sue_decode_window_run >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`set (fn_ir_vars fn)`, `dfg_build_function fn`, `fn'`, `bs`,
     `update_var out v u1 with vs_inst_idx := SUC i`, `bb.bb_instructions`] >>
  simp[] >>
  fs[sue_state_rel_def, venomStateTheory.update_var_def, stateFrameTheory.execution_frame_updates,
     finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem sue_frame_align_memory_observations[local]:
  fn_inst_wf fn /\
  sue_frame_align C C' fn fn' s0 inst' t /\ inst_mem_ranges inst' t <> [] ==>
  ?inst u. frame_reach C fn s0 inst u /\ mem_corr inst u inst' t /\
    (in_revert_forward fn u ==> in_revert_forward fn' t) /\
    (decode_read_at fn inst u ==> decode_read_at fn' inst' t)
Proof
  rw[sue_frame_align_def] >>
  `MEM bb fn.fn_blocks` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `inst_wf (EL u.vs_inst_idx bb.bb_instructions)` by
    metis_tac[venomExecProofsTheory.fn_inst_wf_every_bb, listTheory.EVERY_EL] >>
  `!v. MEM (Var v) (EL u.vs_inst_idx bb.bb_instructions).inst_operands ==>
       v IN set (fn_ir_vars fn)` by
    metis_tac[sue_original_operand_covered,listTheory.MEM_EL] >>
  drule_all sue_frame_segment_at >> strip_tac >>
  `MEM (EL u.vs_inst_idx bb.bb_instructions) (fn_insts fn)` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,listTheory.EL_MEM] >>
  drule_all sue_joined_segment_observations >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  qmatch_asmsub_abbrev_tac `inst_mem_ranges (EL j seg) t <> []` >>
  `~(j < LENGTH (FRONT seg))` by
    (strip_tac >>
     `EL j seg = EL j (FRONT seg)` by metis_tac[sue_frame_segment_prefix_index] >>
     `(EL j seg).inst_opcode = ASSIGN` by fs[listTheory.EVERY_EL] >>
     fs[unitMemInvTheory.inst_mem_ranges_def,contextCodegenRelTheory.source_memory_read_ranges_def,
        codegenRelTheory.source_memory_write_ranges_def]) >>
  `j = LENGTH (FRONT seg)` by metis_tac[sue_frame_segment_prefix_index] >>
  `LENGTH seg = SUC j` by
    (fs[listTheory.LENGTH_FRONT] >> decide_tac) >>
  `sue_segment_offset segs u.vs_inst_idx + LENGTH (EL u.vs_inst_idx segs) - 1 =
   t.vs_inst_idx` by (fs[Abbr `seg`] >> decide_tac) >>
  `!a b. revert_forward_pair bb a b ==>
     revert_forward_pair (bb with bb_instructions := FLAT segs)
       (sue_segment_offset segs a + LENGTH (EL a segs) - 1)
       (sue_segment_offset segs b + LENGTH (EL b segs) - 1)` by
    (rpt strip_tac >> irule sue_joined_revert_forward_pair >>
     goal_assum (drule_at Any) >>
     qexistsl [`set (fn_ir_vars fn)`,`bs`,`dfg_build_function fn`,`fn`,`fn'`] >> simp[]) >>
  `EL j seg = LAST seg` by metis_tac[sue_frame_segment_prefix_index] >>
  `TAKE j (BUTLAST seg) = BUTLAST seg` by
    simp[listTheory.TAKE_LENGTH_ID_rwt2] >>
  qexistsl [`EL u.vs_inst_idx bb.bb_instructions`, `u`] >> simp[] >>
  conj_tac
  >- (simp[contextCodegenRelTheory.in_revert_forward_def,
            contextCodegenRelTheory.revert_forward_at_def] >> metis_tac[]) >>
  strip_tac >> simp[Abbr `seg`] >> irule sue_aligned_decode_read >>
  conj_tac >- metis_tac[] >>
  qexistsl [`C'`, `b`, `bb`, `bs`, `fn`, `u`] >> fs[]
QED

Theorem sue_frame_align_rf_observations:
  fn_inst_wf fn /\ sue_frame_align C C' fn fn' s0 inst' t /\
  inst_mem_ranges inst' t <> [] /\ ~in_revert_forward fn' t ==>
  ?inst u. frame_reach C fn s0 inst u /\ ~in_revert_forward fn u /\
           mem_corr inst u inst' t
Proof
  strip_tac >> drule_all sue_frame_align_memory_observations >> metis_tac[]
QED

Theorem sue_frame_reach_align:
  !C' fn' s0 inst' t. frame_reach C' fn' s0 inst' t ==>
  !C fn supply supply'.
    ctx_bisim C C' /\ wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
    EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
    ir_supply_covers_fn supply fn /\ ir_supply_inst_ok supply /\
    sue_expand_function_supply supply fn = (fn',supply') /\ fn_entry_state fn s0 ==>
    sue_frame_align C C' fn fn' s0 inst' t
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (rpt gen_tac >> strip_tac >> irule sue_frame_align_initial >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> irule sue_frame_align_next >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> irule sue_frame_align_block >> metis_tac[])
QED

(* Runs of the expanded function correspond to runs of the original, in
   any context. *)
Theorem sue_expand_function_supply_fn_bisim:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  sue_expand_function_supply s fn = (fn',s') ==>
  fn_bisim fn fn'
Proof
  strip_tac >> drule sue_expand_function_supply_identity >> strip_tac >>
  simp[fn_bisim_def] >> rpt gen_tac >> strip_tac >>
  `!fuel. sue_result_rel (set (fn_ir_vars fn))
    (run_blocks fuel ctx fn s'') (run_blocks fuel ctx fn' s'')` by
    (gen_tac >> irule sue_run_blocks_supply_entry >> metis_tac[]) >>
  conj_tac >> gen_tac >> strip_tac
  >- (qexists_tac `fuel` >> irule sue_run_result_frame >> metis_tac[]) >>
  qexists_tac `fuel'` >> irule sue_run_result_frame >>
  reverse conj_tac >- (qexists_tac `set (fn_ir_vars fn)` >> simp[]) >>
  first_x_assum (qspec_then `fuel'` mp_tac) >>
  Cases_on `run_blocks fuel' ctx fn s''` >>
  Cases_on `run_blocks fuel' ctx fn' s''` >>
  gvs[sue_result_rel_def, stateEquivTheory.lift_result_def,
      passSimulationDefsTheory.terminates_def]
QED


(* The forward half at the input's fuel. *)
Theorem sue_expand_function_supply_fn_bisim_fuel[local]:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  sue_expand_function_supply s fn = (fn',s') ==>
  fn_bisim_fuel I fn fn'
Proof
  strip_tac >> drule sue_expand_function_supply_identity >> strip_tac >>
  simp[fn_bisim_fuel_def] >> rpt strip_tac >>
  match_mp_tac (Q.INST [`P` |-> `set (fn_ir_vars fn)`] sue_run_result_frame) >>
  simp[] >>
  irule sue_run_blocks_supply_entry >> metis_tac[]
QED

(* Every state a frame of the expanded function reaches corresponds to one
   the original reaches: an inserted ASSIGN touches no memory, and every
   original instruction keeps its memory ranges and INVOKE arguments. *)
Theorem sue_expand_function_supply_frame_sim:
  ctx_bisim C C' /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  sue_expand_function_supply s fn = (fn',s') ==>
  frame_sim L C C' fn fn'
Proof
  strip_tac >> rw[frame_sim_def] >>
  drule_all sue_frame_reach_align >> strip_tac >>
  irule sue_frame_align_observations >> metis_tac[]
QED

Theorem sue_expand_function_supply_frame_sim_rf:
  ctx_bisim C C' /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  sue_expand_function_supply s fn = (fn',s') ==>
  frame_sim_rf L C C' fn fn'
Proof
  strip_tac >> rw[frame_sim_rf_def] >>
  drule_all sue_frame_reach_align >> strip_tac >>
  drule_all sue_frame_align_memory_observations >> strip_tac >>
  fs[contextCodegenRelTheory.mem_check_exempt_def] >> metis_tac[]
QED

(* ===== The stage contract (run 6) ===== *)

Theorem sue_pass_step_replay:
  fn_pass_step rpolicy (CFP_Simple VP_SingleUseExpansion) observed s fn out ==>
  ?t t'. ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    sue_expand_function_supply t fn = (out.fpo_function,t')
Proof
  simp[fn_pass_step_def] >> strip_tac >>
  drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_member >> strip_tac >>
  `ir_supply_covers_fn s fn` by
    (gvs[ir_supply_covers_unit_def, ir_supply_covers_fn_def, list_subset_def,
       unit_ir_inst_ids_def, unit_ir_vars_def, unit_ir_labels_def,
       listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP,
       PULL_EXISTS] >> metis_tac[]) >>
  irule sue_supply_replay >> goal_assum (drule_at Any) >>
  Cases_on `sue_expand_function_supply s fn` >> gvs[]
QED

Theorem sue_stage_functions:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' ==>
  C'.ctx_entry = C.ctx_entry /\
  C'.ctx_global_reserved = C.ctx_global_reserved /\
  LIST_REL (\fn fn'. ?t t'.
    ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    sue_expand_function_supply t fn = (fn',t'))
    C.ctx_functions C'.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >> simp[] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[] >> drule sue_pass_step_replay >> simp[]
QED

(* Row 6 (o1_ssa_inv: wf_ssa, no ALLOCA) to row 7. *)
Theorem sue_stage_bisim:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY (o1_fn_row 6) C.ctx_functions ==> ctx_bisim C C'
Proof
  strip_tac >> drule sue_stage_functions >> strip_tac >>
  irule fn_bisim_ctx_bisim >>
  gvs[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  irule sue_expand_function_supply_fn_bisim >>
  gvs[o1_ctx_shape_def, o1_fn_shape_def, o1_fn_row_def,
      listTheory.EVERY_EL] >> metis_tac[]
QED

(* SUE keeps the fuel: each function's output finishes on its input's
   fuel, lifted through calls by fn_bisim_fuel_run_context. *)
Theorem sue_stage_sim_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY (o1_fn_row 6) C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==> ctx_sim_fuel I D C C' vs vs
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule sue_stage_functions >> strip_tac >>
     gvs[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
     first_x_assum drule >> strip_tac >>
     irule sue_expand_function_supply_fn_bisim_fuel >>
     gvs[o1_ctx_shape_def, o1_fn_shape_def, o1_fn_row_def,
         listTheory.EVERY_EL] >> metis_tac[]) >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    metis_tac[o1_ctx_shape_no_intret] >>
  rw[ctx_sim_fuel_def] >>
  mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context) >>
  simp[lift_fuel_I]
QED



Theorem sue_stage_revert_payload:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY (o1_fn_row 6) C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  run_context fuel C vs = Abort Revert_abort s ==>
  ?t. run_context fuel C' vs = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule sue_stage_functions >> strip_tac >>
     gvs[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
     first_x_assum drule >> strip_tac >>
     irule sue_expand_function_supply_fn_bisim_fuel >>
     gvs[o1_ctx_shape_def, o1_fn_shape_def, o1_fn_row_def,
         listTheory.EVERY_EL] >> metis_tac[]) >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    metis_tac[o1_ctx_shape_no_intret] >>
  `frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I, passSimulationDefsTheory.terminates_def]) >>
  qpat_x_assum `frame_result_rel _ _` mp_tac >>
  qpat_x_assum `run_context fuel C vs = _` SUBST1_TAC >>
  disch_then (ACCEPT_TAC o MATCH_MP frame_result_rel_revert_payload)
QED

Theorem sue_stage_max_live_eom:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' ==>
  max_live_eom C' = max_live_eom C
Proof
  strip_tac >> drule ctx_pass_stage_max_live_eom >>
  simp[venomPassDispatcherTheory.fn_pass_static_layout_effect_def,
       venomPassScheduleTheory.fn_pass_tag_def]
QED

Theorem sue_stage_mem_inv_rf:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY (o1_fn_row 6) C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_corr_closed_rf M /\ mem_inv M C vs ==>
  mem_inv M C' vs
Proof
  strip_tac >>
  `ctx_bisim C C'` by (irule sue_stage_bisim >> metis_tac[]) >>
  drule sue_stage_functions >> strip_tac >>
  irule frame_sim_rf_mem_inv >> simp[] >>
  qexists_tac `C` >> simp[] >>
  gvs[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule sue_expand_function_supply_identity >> strip_tac >> simp[] >>
  `wf_ssa (EL n C.ctx_functions) /\ fn_inst_wf (EL n C.ctx_functions) /\
   wf_function (EL n C.ctx_functions) /\
   EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts (EL n C.ctx_functions))` by
    (gvs[o1_ctx_shape_def, o1_fn_shape_def, o1_fn_row_def,
         listTheory.EVERY_EL] >> metis_tac[]) >>
  metis_tac[sue_expand_function_supply_frame_sim,
            sue_expand_function_supply_frame_sim_rf]
QED

Theorem sue_stage_mem_inv:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY (o1_fn_row 6) C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv (static_mem_ok eom) C vs ==>
  mem_inv (static_mem_ok eom) C' vs
Proof
  metis_tac[sue_stage_mem_inv_rf, mem_corr_closed_rf_static_mem_ok]
QED

(* SUE's output is wf_ssa when every block of its input is reachable (row
   6). DFT's input row is to ask for it. *)
Theorem sue_stage_wf_ssa:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY all_reachable C.ctx_functions ==>
  EVERY wf_ssa C'.ctx_functions
Proof
  strip_tac >> drule sue_stage_functions >> strip_tac >>
  gvs[listTheory.LIST_REL_EL_EQN, listTheory.EVERY_EL] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  irule sue_expand_function_supply_wf_ssa >>
  gvs[o1_ctx_shape_def, o1_fn_shape_def, listTheory.EVERY_EL] >> metis_tac[]
QED

Theorem o1_static_stage_sue:
  !C C' vs.
    ctx_pass_stage rpolicy (EL 6 o1_fn_passes) (o1_walk_view rpolicy 6) C C' /\
    o1_pre 6 C C' /\ dead_wf D /\ o1_ctx_shape C /\
    o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ o1_inv D 6 C vs ==>
    ctx_sim_fuel (pass_fuel (EL 6 o1_fn_passes) C') D C C' vs vs /\
    o1_inv D (SUC 6) C' vs
Proof
  simp[venomPassScheduleTheory.o1_fn_passes_def, o1_inv_def, pass_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[o1_pre_def, o1_ssa_inv_def, o1_lowered_inv_def,
      unitTransformDefsTheory.o1_initial_state_ok_def] >>
  conj_tac >- (irule sue_stage_sim_fuel >> metis_tac[]) >>
  `EVERY wf_ssa C'.ctx_functions` by (irule sue_stage_wf_ssa >> metis_tac[]) >>
  simp[] >> qexists_tac `eom` >>
  conj_tac >- metis_tac[sue_stage_max_live_eom] >>
  irule sue_stage_mem_inv_rf >>
  metis_tac[mem_corr_closed_rf_lowered_mem_fact]
QED

Theorem sue_stage_walk:
  o1_run_contract rpolicy D 6
Proof
  simp[o1_run_contract_def, o1_stage_contract_def] >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`C`, `C'`, `vs`] o1_static_stage_sue) >>
  gvs[o1_run_state_ok_def]
QED

Theorem o1_contract_sue:
  o1_step_contract_at 6 rpolicy (CFP_Simple VP_SingleUseExpansion) /\
  o1_run_contract rpolicy D 6
Proof
  simp[sue_step_contract, sue_stage_walk]
QED
