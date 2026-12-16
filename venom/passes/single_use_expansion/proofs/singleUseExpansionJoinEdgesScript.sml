(* Positional PHI provenance and predecessor placement in the join edit map. *)
Theory singleUseExpansionJoinEdges
Ancestors
  singleUseExpansionDefs singleUseExpansionJoinFold singleUseExpansionOperandSyntax
  singleUseExpansionSupplyProofs passSimulationProps irSupply
  venomWf venomInst venomFnInstsProofs list indexedLists rich_list finite_map arithmetic

Definition sue_join_edge_placed_def:
  sue_join_edge_placed fn edits l a <=>
    ?pred. lookup_block l fn.fn_blocks = SOME pred /\
      MEM a (FRONT (sue_join_segment edits (LAST pred.bb_instructions)))
End

Definition sue_join_front_mono_def:
  sue_join_front_mono edits edits' <=>
    !i a. MEM a (FRONT (sue_join_segment edits i)) ==>
          MEM a (FRONT (sue_join_segment edits' i))
End

Theorem sue_join_edge_placed_mono[local]:
  sue_join_front_mono edits edits' /\ sue_join_edge_placed fn edits l a ==>
  sue_join_edge_placed fn edits' l a
Proof
  simp[sue_join_front_mono_def, sue_join_edge_placed_def] >> metis_tac[]
QED

Theorem sue_join_front_mono_update[local]:
  (!a. MEM a (FRONT (sue_join_segment edits inst)) ==> MEM a (FRONT out)) ==>
  sue_join_front_mono edits (edits |+ (inst.inst_id,out))
Proof
  simp[sue_join_front_mono_def, sue_join_segment_update] >>
  strip_tac >> rpt gen_tac >> IF_CASES_TAC >> simp[] >>
  Cases_on `FLOOKUP edits inst.inst_id` >> fs[sue_join_segment_def]
QED

Theorem sue_join_edge_pred_term:
  wf_function fn /\ lookup_block l fn.fn_blocks = SOME pred ==>
  pred.bb_instructions <> [] /\ MEM (LAST pred.bb_instructions) (fn_insts fn) /\
  is_terminator (LAST pred.bb_instructions).inst_opcode
Proof
  strip_tac >>
  `MEM pred fn.fn_blocks` by metis_tac[selected_block_mem] >>
  `bb_well_formed pred` by fs[wf_function_def] >>
  fs[bb_well_formed_def] >>
  irule MEM_fn_insts >> qexists `pred` >> simp[MEM_LAST_NOT_NIL]
QED

Theorem sue_join_phi_update_pair[local]:
  !ops k l w v. phi_well_formed ops /\
    k < LENGTH (phi_pairs ops) /\ EL k (phi_pairs ops) = (l,w) ==>
    phi_well_formed (LUPDATE (Var v) (2 * k + 1) ops) /\
    phi_pairs (LUPDATE (Var v) (2 * k + 1) ops) =
      LUPDATE (l,v) k (phi_pairs ops)
Proof
  ho_match_mp_tac phi_pairs_ind >>
  simp[phi_well_formed_def, phi_pairs_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `k` >>
  gvs[phi_well_formed_def, phi_pairs_def, LUPDATE_def,
      arithmeticTheory.MULT_CLAUSES, arithmeticTheory.ADD_CLAUSES,
      arithmeticTheory.ADD_ASSOC]
  >- simp[LUPDATE_DEF, phi_well_formed_def, phi_pairs_def] >>
  rpt strip_tac >>
  `2 * n + 3 = SUC (SUC (2 * n + 1))` by decide_tac >>
  pop_assum (fn th => pure_once_rewrite_tac[th]) >>
  pure_rewrite_tac[LUPDATE_def] >>
  simp[phi_well_formed_def, phi_pairs_def] >> res_tac
QED

Definition sue_join_phi_alignment_def:
  sue_join_phi_alignment fn edits old ops <=>
    LIST_REL (\op nop. nop = op \/
      ?l a v. nop = Var v /\ sue_join_edge_placed fn edits l a /\
        a.inst_opcode = ASSIGN /\ a.inst_outputs = [v]) old ops /\
    (phi_well_formed old ==>
      phi_well_formed ops /\
      LIST_REL (\(l,w) (l',v). l' = l /\
        (v = w \/ ?a. sue_join_edge_placed fn edits l a /\
          a.inst_opcode = ASSIGN /\ a.inst_operands = [Var w] /\
          a.inst_outputs = [v])) (phi_pairs old) (phi_pairs ops))
End

Theorem sue_join_phi_alignment_refl[local]:
  sue_join_phi_alignment fn edits ops ops
Proof
  simp[sue_join_phi_alignment_def, LIST_REL_EL_EQN] >>
  rpt strip_tac >> Cases_on `EL n (phi_pairs ops)` >> simp[]
QED

Theorem sue_join_phi_alignment_mono[local]:
  sue_join_front_mono edits edits' /\ sue_join_phi_alignment fn edits old ops ==>
  sue_join_phi_alignment fn edits' old ops
Proof
  simp[sue_join_phi_alignment_def] >> strip_tac >> conj_tac
  >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >>
      metis_tac[sue_join_edge_placed_mono]) >>
  strip_tac >> gvs[] >> irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt gen_tac >> Cases_on `x` >> Cases_on `y` >>
  simp[] >> metis_tac[sue_join_edge_placed_mono]
QED

Theorem sue_join_phi_alignment_update[local]:
  sue_join_phi_alignment fn edits old ops /\
  k < LENGTH (phi_pairs old) /\ EL k (phi_pairs old) = (l,w) /\
  sue_join_edge_placed fn edits l a /\ a.inst_opcode = ASSIGN /\
  a.inst_operands = [Var w] /\ a.inst_outputs = [v] ==>
  sue_join_phi_alignment fn edits old (LUPDATE (Var v) (2 * k + 1) ops)
Proof
  simp[sue_join_phi_alignment_def, LIST_REL_EL_EQN, LENGTH_LUPDATE] >>
  strip_tac >> conj_tac
  >- (rpt strip_tac >> simp[EL_LUPDATE] >> IF_CASES_TAC >> simp[] >>
      metis_tac[]) >>
  strip_tac >> gvs[] >>
  Cases_on `EL k (phi_pairs ops)` >>
  `FST (EL k (phi_pairs ops)) = l` by
    (first_x_assum (qspec_then `k` mp_tac) >> simp[]) >>
  gvs[] >> drule_all sue_join_phi_update_pair >>
  disch_then (qspec_then `v` strip_assume_tac) >> simp[] >>
  rpt strip_tac >> simp[EL_LUPDATE] >> IF_CASES_TAC >> simp[] >>
  metis_tac[]
QED

(* The source of a prefix copy is either an ordinary operand at this key,
   or a source PHI pair on this predecessor edge. *)
Definition sue_prefix_copy_from_input_def[local]:
  sue_prefix_copy_from_input fn i a <=>
    ?op v. a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
      a.inst_outputs = [v] /\
      ((i.inst_opcode <> PHI /\ MEM op i.inst_operands /\
        ((?w. op = Var w) \/ (?c. op = Lit c))) \/
       (?l w pred p. op = Var w /\
         lookup_block l fn.fn_blocks = SOME pred /\ i = LAST pred.bb_instructions /\
         MEM p (fn_insts fn) /\ p.inst_opcode = PHI /\
         MEM (l,w) (phi_pairs p.inst_operands)))
End

Definition sue_join_map_edges_def[local]:
  sue_join_map_edges fn edits <=>
    !i. MEM i (fn_insts fn) ==>
      ?pre ops. sue_join_segment edits i = pre ++ [i with inst_operands := ops] /\
        (i.inst_opcode = PHI ==>
          pre = [] /\ sue_join_phi_alignment fn edits i.inst_operands ops) /\
        EVERY (sue_prefix_copy_from_input fn i) pre
End

Theorem sue_join_map_edges_empty[local]:
  sue_join_map_edges fn FEMPTY
Proof
  rw[sue_join_map_edges_def] >> qexistsl [`[]`, `i.inst_operands`] >>
  simp[sue_join_segment_def, sue_join_phi_alignment_refl]
QED

Theorem sue_join_map_edges_update[local]:
  fn_inst_ids_distinct fn /\ sue_join_map_edges fn edits /\ MEM i (fn_insts fn) /\
  sue_join_front_mono edits (edits |+ (i.inst_id,pre ++ [i with inst_operands := ops])) /\
  (i.inst_opcode = PHI ==> pre = [] /\
    sue_join_phi_alignment fn (edits |+ (i.inst_id,pre ++ [i with inst_operands := ops]))
      i.inst_operands ops) /\ EVERY (sue_prefix_copy_from_input fn i) pre ==>
  sue_join_map_edges fn (edits |+ (i.inst_id,pre ++ [i with inst_operands := ops]))
Proof
  strip_tac >> simp[sue_join_map_edges_def, sue_join_segment_update] >> rpt strip_tac >>
  Cases_on `i'.inst_id = i.inst_id`
  >- (`i' = i` by metis_tac[fn_insts_id_unique] >>
      qexistsl [`pre`, `ops`] >> simp[] >> strip_tac >> res_tac >> gvs[]) >>
  qpat_x_assum `sue_join_map_edges fn edits` (mp_tac o REWRITE_RULE [sue_join_map_edges_def]) >>
  disch_then drule >> strip_tac >> qexistsl [`pre'`, `ops'`] >> simp[] >>
  strip_tac >> res_tac >> metis_tac[sue_join_phi_alignment_mono]
QED

Theorem sue_join_map_edges_insert[local]:
  wf_function fn /\ sue_join_map_edges fn edits /\
  lookup_block l fn.fn_blocks = SOME pred /\ term = LAST pred.bb_instructions /\
  MEM p (fn_insts fn) /\ p.inst_opcode = PHI /\ MEM (l,w) (phi_pairs p.inst_operands) /\
  a.inst_opcode = ASSIGN /\ a.inst_operands = [Var w] /\ a.inst_outputs = [v] /\
  edits' = edits |+ (term.inst_id, FRONT (sue_join_segment edits term) ++
                                 [a; LAST (sue_join_segment edits term)]) ==>
  sue_join_map_edges fn edits' /\ sue_join_front_mono edits edits' /\
  sue_join_edge_placed fn edits' l a
Proof
  strip_tac >> drule_all sue_join_edge_pred_term >> strip_tac >>
  `is_terminator term.inst_opcode /\ MEM term (fn_insts fn)` by simp[] >>
  `term.inst_opcode <> PHI` by (strip_tac >> fs[is_terminator_def]) >>
  qpat_assum `sue_join_map_edges fn edits` (mp_tac o REWRITE_RULE [sue_join_map_edges_def]) >>
  disch_then drule >> strip_tac >>
  `sue_join_front_mono edits edits'` by
    (pure_once_asm_rewrite_tac[] >> irule sue_join_front_mono_update >>
     simp[FRONT_APPEND]) >>
  conj_tac
  >- (`edits' = edits |+ (term.inst_id, (pre ++ [a]) ++ [term with inst_operands := ops])` by
        (simp[FRONT_APPEND, LAST_APPEND] >> pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, APPEND] >> simp[]) >>
      pop_assum SUBST_ALL_TAC >> irule sue_join_map_edges_update >>
      fs[wf_function_def] >> simp[sue_prefix_copy_from_input_def] >> metis_tac[]) >>
  simp[sue_join_edge_placed_def, sue_join_segment_update, FRONT_APPEND, LAST_APPEND]
QED

Theorem sue_join_phi_edge_alignment[local]:
  wf_function fn /\ MEM p (fn_insts fn) /\ p.inst_opcode = PHI /\
  sue_join_phi_alignment fn edits p.inst_operands phi.inst_operands /\
  sue_join_map_edges fn edits /\
  MEM edge (MAPi (\k e. (k,e)) (phi_pairs p.inst_operands)) ==>
  case sue_expand_phi_edge_supply fn.fn_blocks ids live (phi,g,edits,s) edge of
    (phi',_,edits',_) =>
      (?ops. phi' = phi with inst_operands := ops) /\
      sue_join_phi_alignment fn edits' p.inst_operands phi'.inst_operands /\
      sue_join_map_edges fn edits'
Proof
  PairCases_on `edge` >> strip_tac >>
  fs[MEM_MAPi] >>
  qpat_x_assum `(edge1,edge2) = _` (fn th => SUBST1_TAC (SYM th) >> assume_tac (SYM th)) >>
  simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >> simp[]
  >- (qexists `phi.inst_operands` >> simp[]) >>
  Cases_on `lookup_block edge1 fn.fn_blocks` >> simp[]
  >- (qexists `phi.inst_operands` >> simp[]) >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[]
  >- (qexists `phi.inst_operands` >> simp[]) >>
  rename1 `REVERSE pred.bb_instructions = term::_` >>
  `term = LAST pred.bb_instructions` by
    (drule_all sue_join_edge_pred_term >> strip_tac >>
     drule HD_REVERSE >> simp[]) >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  rename1 `sue_alloc_assign_supply s (Var _) = (a,nop,s1)` >>
  drule sue_alloc_assign_supply_payload >> strip_tac >>
  simp[GSYM sue_join_segment_def] >>
  qpat_x_assum `term = LAST _` SUBST_ALL_TAC >>
  qmatch_goalsub_abbrev_tac `sue_join_map_edges fn m` >>
  `MEM (edge1,edge2) (phi_pairs p.inst_operands)` by metis_tac[EL_MEM] >>
  `sue_join_map_edges fn m /\ sue_join_front_mono edits m /\ sue_join_edge_placed fn m edge1 a` by
    (irule sue_join_map_edges_insert >> simp[Abbr `m`] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (qexists `LUPDATE (Var v) (2 * edge0 + 1) phi.inst_operands` >> simp[]) >>
  irule sue_join_phi_alignment_update >>
  `sue_join_phi_alignment fn m p.inst_operands phi.inst_operands` by
    metis_tac[sue_join_phi_alignment_mono] >>
  metis_tac[]
QED

Definition sue_join_phi_state_aligned_def[local]:
  sue_join_phi_state_aligned fn p
    (state : instruction # dfg_analysis # (num |-> instruction list) # ir_supply) <=>
    case state of (phi,_,edits,_) =>
      (?ops. phi = p with inst_operands := ops) /\
      sue_join_phi_alignment fn edits p.inst_operands phi.inst_operands /\
      sue_join_map_edges fn edits
End

Theorem sue_join_phi_edges_aligned[local]:
  wf_function fn /\ MEM p (fn_insts fn) /\ p.inst_opcode = PHI /\
  sue_join_map_edges fn edits ==>
  sue_join_phi_state_aligned fn p
    (FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live) (p,g,edits,s)
      (MAPi (\k e. (k,e)) (phi_pairs p.inst_operands)))
Proof
  strip_tac >> irule sue_join_foldl_preserves >> conj_tac
  >- (simp[sue_join_phi_state_aligned_def, sue_join_phi_alignment_refl] >>
      qexists `p.inst_operands` >> simp[]) >>
  rpt gen_tac >> PairCases_on `st` >> simp[sue_join_phi_state_aligned_def] >>
  strip_tac >> drule_all sue_join_phi_edge_alignment >>
  disch_then (qspecl_then [`st3`, `live`, `ids`, `st1`] mp_tac) >>
  Cases_on `sue_expand_phi_edge_supply fn.fn_blocks ids live (st0,st1,st2,st3) x` >>
  PairCases_on `r` >> pure_asm_rewrite_tac[] >> simp[]
QED

Theorem sue_join_segment_front_lookup:
  FRONT (sue_join_segment edits i) =
    case FLOOKUP edits i.inst_id of NONE => [] | SOME out => FRONT out
Proof
  Cases_on `FLOOKUP edits i.inst_id` >> simp[sue_join_segment_def]
QED

Theorem sue_join_ordinary_copy_source[local]:
  i.inst_opcode <> PHI /\ sue_expand_inst_supply g s i = (out,s') ==>
  ?pre ops. out = pre ++ [i with inst_operands := ops] /\
    EVERY (sue_prefix_copy_from_input fn i) pre
Proof
  Cases_on `sue_should_skip i.inst_opcode`
  >- (simp[sue_expand_inst_supply_def] >> strip_tac >>
      qexistsl [`[]`, `i.inst_operands`] >> simp[]) >>
  qabbrev_tac `stored = python_stack_operands i.inst_opcode i.inst_operands` >>
  Cases_on `sue_expand_ops_supply g (i with inst_operands := stored) s stored 0` >>
  PairCases_on `r` >>
  rename1 `sue_expand_ops_supply _ _ _ _ _ = (copies,nops,s1)` >>
  simp[sue_expand_inst_supply_def] >> strip_tac >>
  qexistsl [`copies`, `python_stack_operands i.inst_opcode nops`] >> simp[] >>
  drule sue_expand_ops_supply_syntax >> simp[] >> strip_tac >>
  fs[EVERY_MEM, sue_prefix_copy_from_input_def, Abbr `stored`, python_stack_operands_def] >>
  metis_tac[MEM_REVERSE]
QED

Theorem sue_join_map_edges_phi_update[local]:
  fn_inst_ids_distinct fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
  sue_join_phi_state_aligned fn i (phi,g,edits,s) ==>
  sue_join_map_edges fn (edits |+ (i.inst_id,[phi]))
Proof
  simp[sue_join_phi_state_aligned_def] >> strip_tac >>
  `sue_join_front_mono edits (edits |+ (i.inst_id,[phi]))` by
    (irule sue_join_front_mono_update >>
     qpat_assum `sue_join_map_edges fn edits` (mp_tac o REWRITE_RULE [sue_join_map_edges_def]) >>
     disch_then drule >> strip_tac >> fs[]) >>
  `sue_join_phi_alignment fn (edits |+ (i.inst_id,[phi])) i.inst_operands ops` by
    (drule_all sue_join_phi_alignment_mono >> simp[]) >>
  qpat_x_assum `phi = _` SUBST_ALL_TAC >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`pre` |-> `[]`] sue_join_map_edges_update)) >>
  simp[]
QED

Theorem sue_join_map_edges_ordinary_update[local]:
  fn_inst_ids_distinct fn /\ MEM i (fn_insts fn) /\ i.inst_opcode <> PHI /\
  sue_join_map_edges fn edits /\ sue_expand_inst_supply g s i = (out,s') ==>
  sue_join_map_edges fn
    (edits |+ (i.inst_id, FRONT (sue_join_segment edits i) ++ out))
Proof
  strip_tac >> drule_all sue_join_ordinary_copy_source >>
  disch_then (qspec_then `fn` strip_assume_tac) >>
  qpat_assum `sue_join_map_edges fn edits` (mp_tac o REWRITE_RULE [sue_join_map_edges_def]) >>
  disch_then drule >> strip_tac >>
  qpat_x_assum `out = _` SUBST_ALL_TAC >>
  simp[FRONT_APPEND, listTheory.APPEND_ASSOC] >>
  irule sue_join_map_edges_update >> simp[] >>
  irule sue_join_front_mono_update >> simp[FRONT_APPEND]
QED

Definition sue_join_state_edges_def[local]:
  sue_join_state_edges fn st <=> sue_join_map_edges fn (FST (SND st))
End

Theorem sue_join_inst_edges[local]:
  wf_function fn /\ MEM i (fn_insts fn) /\ sue_join_map_edges fn edits ==>
  sue_join_state_edges fn (sue_expand_join_inst_supply fn.fn_blocks ids live (g,edits,s) i)
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI` >> simp[sue_expand_join_inst_supply_def]
  >- (qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live) (i,g,edits,s) edges` >>
      PairCases_on `r` >> simp[sue_join_state_edges_def] >>
      irule sue_join_map_edges_phi_update >>
      `fn_inst_ids_distinct fn` by fs[wf_function_def] >> simp[] >>
      qexistsl [`r0`, `r2`] >>
      drule_all sue_join_phi_edges_aligned >>
      disch_then (qspecl_then [`s`, `live`, `ids`, `g`] mp_tac) >>
      qpat_x_assum `Abbrev (edges = _)`
        (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      simp[]) >>
  Cases_on `sue_should_skip i.inst_opcode` >> simp[sue_join_state_edges_def] >>
  Cases_on `sue_expand_inst_supply g s i` >> simp[GSYM sue_join_segment_front_lookup] >>
  fs[wf_function_def] >> metis_tac[sue_join_map_edges_ordinary_update]
QED

Theorem sue_join_fold_edges[local]:
  wf_function fn /\ sue_join_fold fn s = (g,edits,s') ==> sue_join_map_edges fn edits
Proof
  strip_tac >> `sue_join_state_edges fn (sue_join_fold fn s)` suffices_by simp[sue_join_state_edges_def] >>
  irule sue_join_fold_preserves >> conj_tac
  >- simp[sue_join_state_edges_def, sue_join_map_edges_empty] >>
  rpt gen_tac >> PairCases_on `st` >> simp[sue_join_state_edges_def] >>
  metis_tac[sue_join_inst_edges, sue_join_state_edges_def]
QED

Theorem sue_join_fold_phi_edge_copy:
  wf_function fn /\ sue_join_fold fn s = (g,edits,s') /\
  MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==>
  ?ops. sue_join_segment edits i = [i with inst_operands := ops] /\
        sue_join_phi_alignment fn edits i.inst_operands ops
Proof
  strip_tac >> drule_all sue_join_fold_edges >> rw[sue_join_map_edges_def] >>
  first_x_assum drule >> simp[]
QED

Theorem sue_join_fold_edge_copy_origin:
  wf_function fn /\ sue_join_fold fn s = (g,edits,s') /\
  MEM i (fn_insts fn) /\ MEM a (FRONT (sue_join_segment edits i)) ==>
  ?op v. a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\ a.inst_outputs = [v] /\
    ((i.inst_opcode <> PHI /\ MEM op i.inst_operands /\
      ((?w. op = Var w) \/ (?c. op = Lit c))) \/
     (?l w pred p. op = Var w /\
       lookup_block l fn.fn_blocks = SOME pred /\ i = LAST pred.bb_instructions /\
       MEM p (fn_insts fn) /\ p.inst_opcode = PHI /\
       MEM (l,w) (phi_pairs p.inst_operands)))
Proof
  strip_tac >> drule_all sue_join_fold_edges >> simp[sue_join_map_edges_def] >>
  disch_then drule >> strip_tac >> fs[FRONT_APPEND, EVERY_MEM] >>
  first_x_assum drule >> simp[sue_prefix_copy_from_input_def]
QED

Theorem sue_join_edge_placed_project:
  wf_function fn /\ sue_join_fold fn s = (g,edits,s') /\
  sue_join_edge_placed fn edits l a ==>
  ?bb. lookup_block l
    (MAP (\b. b with bb_instructions := FLAT (MAP (sue_join_segment edits) b.bb_instructions))
      fn.fn_blocks) = SOME bb /\
    MEM a (FRONT bb.bb_instructions)
Proof
  simp[sue_join_edge_placed_def, lookup_block_map] >> strip_tac >>
  drule_all sue_join_edge_pred_term >> strip_tac >>
  qexists `pred with bb_instructions := FLAT (MAP (sue_join_segment edits) pred.bb_instructions)` >>
  simp[] >>
  drule APPEND_FRONT_LAST >>
  disch_then (fn th => pure_once_rewrite_tac[GSYM th]) >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  drule_all singleUseExpansionJoinOriginTheory.sue_join_fold_segment_source >> strip_tac >>
  fs[MAP_APPEND, FLAT_APPEND, FRONT_APPEND, listTheory.APPEND_ASSOC]
QED

Theorem sue_join_edge_placed_expanded:
  wf_function fn /\ sue_join_fold fn s = (g,edits,s') /\
  ~EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') /\ sue_join_edge_placed fn edits l a ==>
  ?bb. lookup_block l fn'.fn_blocks = SOME bb /\ MEM a (FRONT bb.bb_instructions)
Proof
  strip_tac >> drule_all sue_expand_function_supply_join >> strip_tac >> gvs[] >>
  metis_tac[sue_join_edge_placed_project]
QED

Theorem sue_join_ops_outputs_fresh[local]:
  !ops s k copies ops' s'. ir_supply_inst_ok s /\
    sue_expand_ops_supply dfg i s ops k = (copies,ops',s') ==>
    EVERY (\a. EVERY (\v. ~MEM v s.irs_used_vars /\ MEM v s'.irs_used_vars)
      a.inst_outputs) copies
Proof
  Induct >- simp[sue_expand_ops_supply_def] >>
  rpt gen_tac >> simp[Once sue_expand_ops_supply_def] >>
  Cases_on `sue_needs_assign dfg i k` >> simp[]
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (a,nop,si)` >>
      Cases_on `sue_expand_ops_supply dfg i si ops (k + 1)` >> PairCases_on `r` >>
      strip_tac >> gvs[] >> drule_all sue_alloc_assign_supply_contract >> strip_tac >>
      drule_all sue_expand_ops_supply_extends >> strip_tac >>
      drule_all sue_supply_extends_members >> strip_tac >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      fs[EVERY_MEM] >> rpt strip_tac >>
      qpat_x_assum `!a. MEM a q ==> _` drule >>
      disch_then drule >> fs[]) >>
  Cases_on `sue_expand_ops_supply dfg i s ops (k + 1)` >> PairCases_on `r` >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem sue_join_inst_outputs_fresh[local]:
  ir_supply_inst_ok s /\ sue_expand_inst_supply dfg s i = (out,s') ==>
  EVERY (\a. EVERY (\v. ~MEM v s.irs_used_vars /\ MEM v s'.irs_used_vars)
    a.inst_outputs) (FRONT out)
Proof
  Cases_on `sue_should_skip i.inst_opcode`
  >- (simp[sue_expand_inst_supply_def] >> strip_tac >> gvs[]) >>
  qabbrev_tac `stored = python_stack_operands i.inst_opcode i.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (i with inst_operands := stored) s stored 0` >>
  PairCases_on `r` >> simp[sue_expand_inst_supply_def, FRONT_APPEND] >>
  strip_tac >> gvs[FRONT_APPEND] >> metis_tac[sue_join_ops_outputs_fresh]
QED

Definition sue_join_new_vars_def[local]:
  sue_join_new_vars s0 (g : dfg_analysis,edits,s) <=>
    sue_supply_extends s0 s /\
    !i a v. MEM a (FRONT (sue_join_segment edits i)) /\ MEM v a.inst_outputs ==>
      ~MEM v s0.irs_used_vars /\ MEM v s.irs_used_vars
End

Theorem sue_join_new_vars_store[local]:
  sue_join_new_vars s0 (g,edits,s) /\ sue_supply_extends s s' /\
  FRONT out = (if retain then FRONT (sue_join_segment edits i) else []) ++ copies /\
  EVERY (\a. EVERY (\v. ~MEM v s.irs_used_vars /\ MEM v s'.irs_used_vars) a.inst_outputs) copies ==>
  sue_join_new_vars s0 (g',edits |+ (i.inst_id,out),s')
Proof
  simp[sue_join_new_vars_def] >> strip_tac >>
  conj_tac >- metis_tac[sue_supply_extends_trans] >>
  rpt gen_tac >> simp[sue_join_segment_update] >> IF_CASES_TAC
  >- (Cases_on `retain` >> gvs[EVERY_MEM] >> metis_tac[sue_supply_extends_members]) >>
  metis_tac[sue_supply_extends_members]
QED

Theorem sue_join_phi_edge_new_vars[local]:
  sue_join_new_vars s0 (g,edits,s) ==>
  case sue_expand_phi_edge_supply bbs ids live (p,g,edits,s) edge of
    (_,g',m,s') => sue_join_new_vars s0 (g',m,s')
Proof
  PairCases_on `edge` >> strip_tac >> simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >> simp[] >> Cases_on `lookup_block edge1 bbs` >> simp[] >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[] >>
  rename1 `REVERSE pred.bb_instructions = i::_` >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  rename1 `sue_alloc_assign_supply s (Var _) = (a,nop,s')` >>
  `ir_supply_inst_ok s` by fs[sue_join_new_vars_def, sue_supply_extends_def] >>
  drule_all sue_alloc_assign_supply_contract >> strip_tac >>
  drule_all sue_alloc_assign_supply_extends >> strip_tac >>
  simp[GSYM sue_join_segment_def] >> irule sue_join_new_vars_store >>
  qexistsl [`[a]`, `g`, `T`, `s`] >> simp[FRONT_APPEND]
QED

Theorem sue_join_phi_edges_new_vars[local]:
  sue_join_new_vars s0 (g,edits,s) ==>
  case FOLDL (sue_expand_phi_edge_supply bbs ids live) (p,g,edits,s) edges of
    (_,g',m,s') => sue_join_new_vars s0 (g',m,s')
Proof
  strip_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.ISPEC
    `\st : instruction # dfg_analysis # (num |-> instruction list) # ir_supply.
       case st of (_,g',m,s') => sue_join_new_vars s0 (g',m,s')` sue_join_foldl_preserves)) >>
  simp[] >>
  rpt gen_tac >> PairCases_on `st` >> simp[] >>
  metis_tac[sue_join_phi_edge_new_vars]
QED

Theorem sue_join_inst_new_vars[local]:
  sue_join_new_vars s0 (g,edits,s) ==>
  sue_join_new_vars s0 (sue_expand_join_inst_supply bbs ids live (g,edits,s) i)
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI` >> simp[sue_expand_join_inst_supply_def]
  >- (qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply bbs ids live) (i,g,edits,s) edges` >>
      PairCases_on `r` >> simp[] >>
      rename1 `FOLDL _ _ edges = (p,g',m,s')` >>
      `sue_join_new_vars s0 (g',m,s')` by
        (drule sue_join_phi_edges_new_vars >>
         disch_then (qspecl_then [`i`, `live`, `ids`, `edges`, `bbs`] mp_tac) >> simp[]) >>
      `ir_supply_inst_ok s'` by fs[sue_join_new_vars_def, sue_supply_extends_def] >>
      irule sue_join_new_vars_store >>
      qexistsl [`[]`,`g'`,`F`,`s'`] >> simp[sue_supply_extends_refl]) >>
  Cases_on `sue_should_skip i.inst_opcode` >> simp[] >>
  Cases_on `sue_expand_inst_supply g s i` >>
  rename1 `sue_expand_inst_supply g s i = (out,s')` >>
  simp[GSYM sue_join_segment_front_lookup] >>
  `ir_supply_inst_ok s` by fs[sue_join_new_vars_def, sue_supply_extends_def] >>
  drule_all sue_expand_inst_supply_extends >> strip_tac >>
  drule_all sue_join_inst_outputs_fresh >> strip_tac >>
  `out <> []` by (drule sue_expand_inst_supply_syntax >> strip_tac >> simp[]) >>
  irule sue_join_new_vars_store >>
  qexistsl [`FRONT out`,`g`,`T`,`s`] >> simp[FRONT_APPEND_NOT_NIL]
QED

Theorem sue_join_fold_copy_fresh:
  ir_supply_inst_ok s /\ sue_join_fold fn s = (g,edits,s') /\
  MEM a (FRONT (sue_join_segment edits i)) /\ MEM v a.inst_outputs ==>
  ~MEM v s.irs_used_vars /\ MEM v s'.irs_used_vars
Proof
  strip_tac >> `sue_join_new_vars s (sue_join_fold fn s)` suffices_by
    (simp[sue_join_new_vars_def] >> metis_tac[]) >>
  irule sue_join_fold_preserves >> conj_tac
  >- simp[sue_join_new_vars_def, sue_supply_extends_refl, sue_join_segment_def] >>
  rpt gen_tac >> PairCases_on `st` >> simp[sue_join_inst_new_vars]
QED

Theorem sue_join_edge_placed_fresh:
  wf_function fn /\ ir_supply_inst_ok s /\ sue_join_fold fn s = (g,edits,s') /\
  sue_join_edge_placed fn edits l a /\ MEM v a.inst_outputs ==>
  ~MEM v s.irs_used_vars /\ MEM v s'.irs_used_vars
Proof
  simp[sue_join_edge_placed_def] >> metis_tac[sue_join_fold_copy_fresh]
QED

Theorem sue_join_phi_alignment_project:
  wf_function fn /\ ir_supply_inst_ok s /\ sue_join_fold fn s = (g,edits,s') /\
  ~EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') /\ sue_join_phi_alignment fn edits old ops ==>
  LIST_REL (\op nop. nop = op \/ ?v. nop = Var v /\ ~MEM v s.irs_used_vars) old ops /\
  (phi_well_formed old ==>
    phi_well_formed ops /\
    LIST_REL (\(l,w) (l',v). l' = l /\
      (v = w \/ ?bb a. lookup_block l fn'.fn_blocks = SOME bb /\
        MEM a (FRONT bb.bb_instructions) /\ a.inst_opcode = ASSIGN /\
        a.inst_operands = [Var w] /\ a.inst_outputs = [v])) (phi_pairs old) (phi_pairs ops))
Proof
  simp[Excl "NOT_EVERY", sue_join_phi_alignment_def] >> strip_tac >> conj_tac
  >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >> rpt strip_tac >>
      gvs[] >> metis_tac[sue_join_edge_placed_fresh, MEM]) >>
  strip_tac >> fs[Excl "NOT_EVERY"] >> irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt gen_tac >> Cases_on `x` >> Cases_on `y` >> simp[] >> rpt strip_tac
  >- simp[] >>
  drule_all_then strip_assume_tac sue_join_edge_placed_expanded >> metis_tac[]
QED

Theorem sue_join_fold_copy_id_fresh:
  ir_supply_inst_ok s /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (fn_ir_inst_ids fn) /\
  sue_join_fold fn s = (g,edits,s') /\ MEM a (FRONT (sue_join_segment edits i)) ==>
  ~MEM a.inst_id s.irs_used_inst_ids /\ MEM a.inst_id s'.irs_used_inst_ids
Proof
  strip_tac >> drule_all sue_join_fold_prefix_ids >>
  simp[sue_join_prefixes_ok_def] >>
  disch_then (qspec_then `i.inst_id` mp_tac o CONJUNCT1) >>
  simp[sue_join_prefix_ids_def, sue_ids_supply_ok_def, EVERY_MEM] >>
  qpat_x_assum `MEM a _` mp_tac >>
  Cases_on `FLOOKUP edits i.inst_id` >> simp[sue_join_segment_def, MEM_MAP] >>
  metis_tac[]
QED
