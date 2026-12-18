Theory makeSsaOrder
Ancestors
  makeSsaDefs dftFrontEquiv simplifyCfgStruct venomWf venomInst list rich_list
  makeSsaOrderBasic makeSsaCurrentProps makeSsaCurrentInduct cfgTransformProps simplifyCfgDefs
  cfgNormSupplySim fmpStepChunk fmpStepList sorting venomWfProps

Theorem make_ssa_order_block_terminators[local]:
  bb_well_formed bb ==>
  FILTER (\i. is_terminator i.inst_opcode) bb.bb_instructions =
    [LAST bb.bb_instructions]
Proof
  strip_tac >>
  drule bb_well_formed_front_nonterminators >> strip_tac >>
  fs[bb_well_formed_def] >>
  CONV_TAC (LAND_CONV (RAND_CONV
    (REWR_CONV (GSYM (MATCH_MP APPEND_FRONT_LAST
      (ASSUME ``bb.bb_instructions <> []``)))))) >>
  simp[FILTER_APPEND_DISTRIB, FILTER_EQ_NIL, ETA_AX]
QED

Theorem make_ssa_order_block_id:
  bb_well_formed bb /\ pseudos_prefix bb ==> make_ssa_order_block bb = bb
Proof
  strip_tac >>
  drule_all pseudos_prefix_front_decomposition >> strip_tac >>
  drule make_ssa_order_block_terminators >> strip_tac >>
  fs[bb_well_formed_def] >>
  simp[make_ssa_order_block_def, venomInstTheory.basic_block_component_equality] >>
  metis_tac[APPEND_ASSOC, APPEND_FRONT_LAST]
QED

Theorem make_ssa_order_block_well_formed:
  bb_well_formed bb ==> bb_well_formed (make_ssa_order_block bb)
Proof
  strip_tac >> drule make_ssa_order_block_terminators >> strip_tac >>
  `is_terminator (LAST bb.bb_instructions).inst_opcode` by fs[bb_well_formed_def] >>
  `!op. is_terminator op ==> ~is_pseudo op` by
    (Cases >> simp[is_terminator_def, is_pseudo_def]) >>
  `!op. op = PHI ==> is_pseudo op` by simp[is_pseudo_def] >>
  simp[make_ssa_order_block_def, bb_well_formed_list, list_terminal_append,
       list_terminal_def, EVERY_MEM, MEM_FILTER] >>
  conj_tac >- metis_tac[] >>
  `bb.bb_instructions =
    FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions ++
    FILTER (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    (ho_match_mp_tac prefix_filter_partition >> fs[bb_well_formed_def]) >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions =
    FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions ++
    FILTER (\i. is_pseudo i.inst_opcode)
      (FILTER (\i. i.inst_opcode <> PHI) bb.bb_instructions)` by
    (qpat_x_assum `bb.bb_instructions = _` (fn th =>
      CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
     simp[FILTER_APPEND_DISTRIB, FILTER_EQ_ID, EVERY_MEM, MEM_FILTER]) >>
  pop_assum (fn th => simp[th, list_prefix_append, list_prefix_def,
    EVERY_MEM, MEM_FILTER]) >>
  rpt conj_tac
  >- (irule list_prefix_every >> simp[EVERY_MEM, MEM_FILTER])
  >- (irule list_prefix_none >> simp[EVERY_MEM, MEM_FILTER])
  >- (irule list_prefix_none >> simp[EVERY_MEM, MEM_FILTER] >> metis_tac[])
  >> metis_tac[]
QED

Theorem make_ssa_order_block_pseudos_prefix:
  pseudos_prefix (make_ssa_order_block bb)
Proof
  simp[pseudos_prefix_def, GSYM list_prefix_indexed,
       make_ssa_order_block_def, list_prefix_append] >>
  `!op. is_terminator op ==> ~is_pseudo op` by
    (Cases >> simp[is_terminator_def, is_pseudo_def]) >>
  simp[list_prefix_every, list_prefix_none, EVERY_MEM, MEM_FILTER] >>
  metis_tac[list_prefix_every, list_prefix_none, EVERY_MEM, MEM_FILTER]
QED

Theorem make_ssa_order_blocks_insts_mem[simp]:
  MEM i (fn_insts_blocks (MAP make_ssa_order_block bbs)) <=>
  MEM i (fn_insts_blocks bbs)
Proof
  Induct_on `bbs` >> simp[fn_insts_blocks_def] >>
  metis_tac[make_ssa_order_block_insts_perm, PERM_MEM_EQ]
QED

Theorem make_ssa_order_insts_perm:
  PERM (fn_insts_blocks bbs) (fn_insts_blocks (MAP make_ssa_order_block bbs))
Proof
  Induct_on `bbs` >> simp[fn_insts_blocks_def] >>
  gen_tac >> irule PERM_CONG >>
  metis_tac[make_ssa_order_block_insts_perm, PERM_SYM]
QED

Theorem make_ssa_order_ssa_form:
  ssa_form fn ==> ssa_form (fn with fn_blocks := MAP make_ssa_order_block fn.fn_blocks)
Proof
  simp[ssa_form_def, fn_insts_def] >> strip_tac >>
  assume_tac (Q.INST [`bbs` |-> `fn.fn_blocks`] make_ssa_order_insts_perm) >>
  drule (Q.ISPEC `instruction_inst_outputs` PERM_MAP) >> strip_tac >>
  drule PERM_FLAT >> metis_tac[ALL_DISTINCT_PERM]
QED

Theorem make_ssa_order_block_every_inst:
  EVERY P (make_ssa_order_block bb).bb_instructions <=>
  EVERY P bb.bb_instructions
Proof
  simp[EVERY_MEM] >>
  metis_tac[make_ssa_order_block_insts_perm, PERM_MEM_EQ]
QED

Theorem make_ssa_order_block_label:
  (make_ssa_order_block bb).bb_label = bb.bb_label
Proof
  simp[make_ssa_order_block_def]
QED

Theorem make_ssa_order_block_phi_free:
  bb_well_formed bb /\ EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions ==>
  (make_ssa_order_block bb).bb_instructions =
    FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions ++
    FILTER (\i. ~is_param_opcode i.inst_opcode) bb.bb_instructions
Proof
  strip_tac >>
  drule make_ssa_order_block_terminators >> strip_tac >>
  drule bb_well_formed_front_nonterminators >> strip_tac >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode`
    by fs[bb_well_formed_def] >>
  `!op. is_terminator op ==> ~is_param_opcode op` by
    (Cases >> simp[is_terminator_def, is_param_opcode_iff]) >>
  `!op. op <> PHI ==> (is_pseudo op <=> is_param_opcode op)` by
    (Cases >> simp[is_pseudo_def, is_param_opcode_iff]) >>
  simp[make_ssa_order_block_def] >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions =
   FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions` by
    fs[FILTER_EQ, EVERY_MEM] >>
  simp[] >>
  `bb.bb_instructions = FRONT bb.bb_instructions ++ [LAST bb.bb_instructions]`
    by metis_tac[APPEND_FRONT_LAST] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (LAND_CONV (RAND_CONV (REWR_CONV th))) THENC
                               RAND_CONV (RAND_CONV (REWR_CONV th)))) >>
  simp[FILTER_APPEND_DISTRIB] >>
  fs[FILTER_EQ, EVERY_MEM] >> metis_tac[MEM_FRONT_NOT_NIL]
QED

Theorem make_ssa_order_block_phi_split:
  bb_well_formed bb ==>
  ?phis rest.
    bb.bb_instructions = phis ++ rest /\
    EVERY (\i. i.inst_opcode = PHI) phis /\
    EVERY (\i. i.inst_opcode <> PHI) rest /\
    bb_well_formed (bb with bb_instructions := rest) /\
    (make_ssa_order_block bb).bb_instructions = phis ++
      (make_ssa_order_block (bb with bb_instructions := rest)).bb_instructions
Proof
  strip_tac >>
  `?phis rest. bb.bb_instructions = phis ++ rest /\
    EVERY (\i. i.inst_opcode = PHI) phis /\
    EVERY (\i. i.inst_opcode <> PHI) rest` by
    (qspecl_then [`\i. i.inst_opcode = PHI`, `bb.bb_instructions`] mp_tac every_prefix_split >>
     fs[bb_well_formed_def] >> metis_tac[]) >>
  qexistsl_tac [`phis`, `rest`] >> simp[] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) phis` by
    fs[EVERY_MEM, is_terminator_def] >>
  `rest <> []` by
    (strip_tac >> gvs[bb_well_formed_def] >>
     fs[EVERY_MEM] >> metis_tac[LAST_MEM]) >>
  conj_tac
  >- (fs[bb_well_formed_list, list_terminal_append] >>
      metis_tac[list_prefix_none]) >>
  `FILTER (\i. is_pseudo i.inst_opcode) phis = phis /\
   FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) phis = [] /\
   FILTER (\i. is_terminator i.inst_opcode) phis = []` by
    fs[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM, is_pseudo_def] >>
  simp[make_ssa_order_block_def, FILTER_APPEND_DISTRIB]
QED

(* Predicate-parametric insertion boundary: consumers choose a block-local
   structural invariant, and prove closure only for actual frontier targets. *)
Theorem process_frontiers_supply_invariant:
  !fs s var pm li bbs rest hp bbs' rest' hp' s' P.
    process_frontiers_supply s var pm li bbs rest hp fs =
      (bbs',rest',hp',s') /\ EVERY P bbs /\
    (!f id bb. MEM f fs /\ P bb ==>
      P (if bb.bb_label = f then
        insert_phi_at_block (build_phi_inst_supply id var
          (case ALOOKUP pm f of NONE => [] | SOME ps => ps)) bb
        else bb)) ==>
    EVERY P bbs'
Proof
  Induct >- simp[process_frontiers_supply_def] >>
  simp[process_frontiers_supply_def] >> rpt gen_tac >>
  IF_CASES_TAC >> gvs[]
  >- (strip_tac >> first_x_assum irule >> metis_tac[MEM]) >>
  IF_CASES_TAC >> gvs[]
  >- (strip_tac >> first_x_assum irule >> metis_tac[MEM]) >>
  rpt CASE_TAC >> gvs[] >> pairarg_tac >> gvs[] >> strip_tac >>
  first_x_assum drule >> disch_then irule >> conj_tac
  >- metis_tac[MEM] >>
  simp[EVERY_MAP, EVERY_MEM] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`h`, `id`, `bb`] mp_tac) >> simp[] >>
  metis_tac[EVERY_MEM]
QED

Theorem insert_phis_for_var_supply_invariant:
  !s var df pm li bbs wl hp bbs' s' P.
    insert_phis_for_var_supply s var df pm li bbs wl hp = (bbs',s') /\
    EVERY P bbs /\
    (!d fs f id bb. ALOOKUP df d = SOME fs /\ MEM f fs /\ P bb ==>
      P (if bb.bb_label = f then
        insert_phi_at_block (build_phi_inst_supply id var
          (case ALOOKUP pm f of NONE => [] | SOME ps => ps)) bb
        else bb)) ==>
    EVERY P bbs'
Proof
  recInduct insert_phis_for_var_supply_ind >>
  rw[insert_phis_for_var_supply_def] >> gvs[] >>
  rpt CASE_TAC >> gvs[] >> pairarg_tac >> gvs[] >>
  `EVERY P bbs''` by
    (drule process_frontiers_supply_invariant >> disch_then irule >>
     simp[] >> Cases_on `ALOOKUP dom_frontiers d` >> simp[] >>
     metis_tac[]) >>
  first_x_assum drule_all >> simp[]
QED

Theorem add_phi_nodes_supply_invariant:
  !defs s df pm li bbs bbs' s' P.
    add_phi_nodes_supply s df pm li bbs defs = (bbs',s') /\ EVERY P bbs /\
    (!var d fs f id bb. ALOOKUP df d = SOME fs /\ MEM f fs /\ P bb ==>
      P (if bb.bb_label = f then
        insert_phi_at_block (build_phi_inst_supply id var
          (case ALOOKUP pm f of NONE => [] | SOME ps => ps)) bb
        else bb)) ==>
    EVERY P bbs'
Proof
  Induct >- simp[add_phi_nodes_supply_def] >>
  rpt gen_tac >> PairCases_on `h` >> simp[add_phi_nodes_supply_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  first_x_assum drule >> disch_then irule >> conj_tac
  >- metis_tac[] >>
  drule insert_phis_for_var_supply_invariant >> disch_then irule >>
  simp[] >> metis_tac[]
QED

Theorem insert_phi_at_block_well_formed:
  bb_well_formed bb /\ phi.inst_opcode = PHI ==>
  bb_well_formed (insert_phi_at_block phi bb)
Proof
  simp[bb_well_formed_def, makeSsaDefsTheory.insert_phi_at_block_def] >>
  strip_tac >> simp[LAST_DEF] >> conj_tac
  >- (Cases >> simp[is_terminator_def] >> metis_tac[]) >>
  Cases >> Cases >> simp[] >> metis_tac[]
QED

Theorem add_phi_nodes_supply_well_formed:
  add_phi_nodes_supply s df pm li bbs defs = (bbs',s') /\
  EVERY bb_well_formed bbs ==> EVERY bb_well_formed bbs'
Proof
  strip_tac >> drule add_phi_nodes_supply_invariant >>
  disch_then irule >> simp[] >> rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  irule insert_phi_at_block_well_formed >> simp[build_phi_inst_supply_def]
QED

Theorem rename_current_inst_opcode:
  rename_current_inst s rs inst = (rs',s',inst') ==>
  inst'.inst_opcode = inst.inst_opcode
Proof
  simp[rename_current_inst_def] >> rpt CASE_TAC >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >> gvs[]
QED

Theorem rename_current_block_insts_opcodes:
  !insts s rs rs' s' insts'.
    rename_current_block_insts s rs insts = (rs',s',insts') ==>
    MAP (\i. i.inst_opcode) insts' = MAP (\i. i.inst_opcode) insts
Proof
  Induct >- simp[rename_current_block_insts_def] >>
  rpt gen_tac >> simp[rename_current_block_insts_def] >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >> rpt strip_tac >>
  drule rename_current_inst_opcode >> strip_tac >>
  first_x_assum drule >> strip_tac >> gvs[]
QED

Theorem rename_current_block_insts_well_formed:
  rename_current_block_insts s rs bb.bb_instructions = (rs',s',insts') /\
  bb_well_formed bb ==>
  bb_well_formed (bb with bb_instructions := insts')
Proof
  strip_tac >> irule supply_bb_well_formed_opcodes >>
  qexists `bb` >> simp[] >>
  drule rename_current_block_insts_opcodes >> simp[]
QED

Theorem update_current_succ_phis_well_formed:
  !succs bbs. EVERY bb_well_formed bbs ==>
    EVERY bb_well_formed (update_current_succ_phis rs lbl bbs succs)
Proof
  Induct >> gvs[update_current_succ_phis_def] >> rpt strip_tac >>
  first_x_assum irule >> Cases_on `lookup_block h bbs` >> simp[] >>
  irule EVERY_replace_block >> simp[] >>
  drule simplifyCfgDefsTheory.lookup_block_member_label >> strip_tac >>
  irule cfgTransformPropsTheory.bb_well_formed_map_classification >>
  conj_tac >- (gen_tac >> Cases_on `inst.inst_opcode = PHI` >> simp[]) >>
  metis_tac[EVERY_MEM]
QED

Theorem rename_current_blocks_well_formed:
  (!t s rs bbs sm ctrs s' bbs'.
    rename_current_blocks s rs bbs sm t = (ctrs,s',bbs') /\
    EVERY bb_well_formed bbs ==> EVERY bb_well_formed bbs') /\
  (!ts s ctrs stacks bbs sm ctrs' s' bbs'.
    rename_current_children s ctrs stacks bbs sm ts = (ctrs',s',bbs') /\
    EVERY bb_well_formed bbs ==> EVERY bb_well_formed bbs')
Proof
  ho_match_mp_tac makeSsaCurrentInductTheory.current_dom_tree_induction >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[rename_current_blocks_def, AllCaseEqs()] >>
      pairarg_tac >> gvs[] >> first_x_assum drule >> disch_then irule >>
      irule update_current_succ_phis_well_formed >>
      irule EVERY_replace_block >> simp[] >>
      drule simplifyCfgDefsTheory.lookup_block_member_label >> strip_tac >>
      irule rename_current_block_insts_well_formed >>
      conj_tac >- metis_tac[EVERY_MEM] >>
      goal_assum (drule_at Any))
  >- simp[rename_current_blocks_def] >>
  rpt strip_tac >> gvs[rename_current_blocks_def] >> pairarg_tac >> gvs[] >>
  first_x_assum drule >> disch_then irule >>
  first_x_assum drule_all >> simp[]
QED

Theorem simplify_current_phi_non_terminator:
  inst.inst_opcode = PHI ==>
  ~is_terminator (simplify_current_phi inst).inst_opcode
Proof
  rw[simplify_current_phi_def, keep_current_phi_vars_def,
     simplify_current_phi_raw_def] >>
  rpt CASE_TAC >> gvs[is_terminator_def]
QED

Theorem reassign_current_inst_ids_opcodes:
  !ids insts.
    MAP (\i. i.inst_opcode) (reassign_current_inst_ids ids insts) =
    MAP (\i. i.inst_opcode) insts
Proof
  Induct >> Cases_on `insts` >> simp[reassign_current_inst_ids_def]
QED

Theorem simplify_current_phi_prefix_parts_partition:
  !insts phis ordinary.
    simplify_current_phi_prefix_parts insts = (phis,ordinary) /\
    list_prefix (\i. i.inst_opcode = PHI) insts ==>
    EVERY (\i. i.inst_opcode = PHI) phis /\
    EVERY (\i. i.inst_opcode <> PHI) ordinary
Proof
  Induct >> simp[simplify_current_phi_prefix_parts_def] >> rpt gen_tac >>
  IF_CASES_TAC
  >- (strip_tac >> gvs[list_prefix_def] >> metis_tac[]) >>
  pairarg_tac >> gvs[] >> IF_CASES_TAC >> strip_tac >>
  gvs[list_prefix_def]
QED

Theorem simplify_current_phi_prefix_parts_terminal:
  !insts phis ordinary.
    simplify_current_phi_prefix_parts insts = (phis,ordinary) /\
    list_terminal (\i. is_terminator i.inst_opcode) insts ==>
    EVERY (\i. ~is_terminator i.inst_opcode) phis /\
    list_terminal (\i. is_terminator i.inst_opcode) ordinary
Proof
  Induct >> simp[simplify_current_phi_prefix_parts_def, list_terminal_def] >>
  rpt gen_tac >> IF_CASES_TAC
  >- (strip_tac >> gvs[list_terminal_def]) >>
  pairarg_tac >> gvs[] >> IF_CASES_TAC >> strip_tac >>
  gvs[list_terminal_def, is_terminator_def] >>
  `insts <> []` by (Cases_on `insts` >> gvs[list_terminal_def, is_terminator_def]) >>
  gvs[] >>
  `ordinary' <> []` by (Cases_on `ordinary'` >> gvs[list_terminal_def]) >>
  simp[list_terminal_def, simplify_current_phi_non_terminator]
QED

Theorem simplify_current_phi_prefix_well_formed:
  bb_well_formed bb ==>
  bb_well_formed (bb with bb_instructions :=
    simplify_current_phi_prefix bb.bb_instructions)
Proof
  strip_tac >> simp[simplify_current_phi_prefix_def] >> pairarg_tac >> gvs[] >>
  irule supply_bb_well_formed_opcodes >>
  qexists `bb with bb_instructions := phis ++ ordinary` >>
  simp[reassign_current_inst_ids_opcodes] >>
  qpat_x_assum `bb_well_formed bb` mp_tac >>
  simp[bb_well_formed_list] >> strip_tac >>
  drule_all simplify_current_phi_prefix_parts_partition >> strip_tac >>
  drule_all simplify_current_phi_prefix_parts_terminal >> strip_tac >>
  `ordinary <> []` by (Cases_on `ordinary` >> gvs[list_terminal_def]) >>
  simp[list_terminal_append, list_prefix_append, list_prefix_every,
       list_prefix_none] >>
  metis_tac[EVERY_MEM]
QED

Theorem simplify_current_phi_block_well_formed:
  bb_well_formed bb ==> bb_well_formed (simplify_current_phi_block bb)
Proof
  Cases_on `bb.bb_instructions` >> simp[simplify_current_phi_block_def] >>
  IF_CASES_TAC >> simp[] >>
  metis_tac[simplify_current_phi_prefix_well_formed]
QED

Theorem simplify_current_phis_if_well_formed:
  EVERY bb_well_formed bbs ==>
  EVERY bb_well_formed (simplify_current_phis_if enabled bbs)
Proof
  Cases_on `enabled` >> simp[simplify_current_phis_if_def] >>
  Cases_on `blocks_have_leading_phi bbs` >> simp[simplify_current_phis_def] >>
  simp[EVERY_MAP] >> strip_tac >>
  gvs[EVERY_MEM] >> metis_tac[simplify_current_phi_block_well_formed]
QED

Theorem rename_current_operands_length:
  !ops. LENGTH (rename_current_operands rs ops) = LENGTH ops
Proof
  Induct >> simp[rename_current_operands_def] >>
  Cases_on `h` >> simp[rename_current_operands_def]
QED

Theorem rf_add_phi_nodes_supply_wf:
  add_phi_nodes_supply s df pm li bbs defs = (bbs',s') /\
  EVERY (\bb. EVERY inst_wf bb.bb_instructions) bbs ==>
  EVERY (\bb. EVERY inst_wf bb.bb_instructions) bbs'
Proof
  strip_tac >> drule add_phi_nodes_supply_invariant >>
  disch_then irule >> simp[] >> rpt strip_tac >>
  IF_CASES_TAC >>
  simp[makeSsaDefsTheory.insert_phi_at_block_def, build_phi_inst_supply_def,
       inst_wf_def] >>
  qmatch_goalsub_abbrev_tac `MAP _ ps` >> pop_assum kall_tac >>
  Induct_on `ps` >> simp[phi_well_formed_def]
QED
