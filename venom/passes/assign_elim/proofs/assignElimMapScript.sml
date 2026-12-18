Theory assignElimMap
Ancestors
  assignElimDefs passSharedDefs venomInst venomWf venomWfProps
  venomFnInstsProofs venomExecProofs algebraicOptDominanceProofs
  finite_map list rich_list pred_set

Theorem assign_elim_forwardable_shape:
  is_forwardable_assign pv i ==>
  i.inst_opcode = ASSIGN /\ ?v op.
    i.inst_outputs = [v] /\ i.inst_operands = [op] /\ v NOTIN pv
Proof
  Cases_on `i.inst_operands` >> Cases_on `i.inst_outputs` >>
  gvs[is_forwardable_assign_def] >>
  rename1 `i.inst_operands = op::ops` >>
  rename1 `i.inst_outputs = out::outs` >>
  Cases_on `ops` >> Cases_on `outs` >> gvs[] >>
  Cases_on `op` >> gvs[]
QED

Triviality assign_elim_copy_list_lookup:
  !is fm v src.
    FLOOKUP (fm |++ FLAT (MAP (\i.
      if is_forwardable_assign pv i
      then ZIP (i.inst_outputs,i.inst_operands) else []) is)) v = SOME src ==>
    FLOOKUP fm v = SOME src \/
    ?i. MEM i is /\ is_forwardable_assign pv i /\
        i.inst_outputs = [v] /\ i.inst_operands = [src]
Proof
  Induct >- simp[FUPDATE_LIST_THM] >>
  rpt gen_tac >> Cases_on `is_forwardable_assign pv h` >> simp[]
  >- (drule assign_elim_forwardable_shape >> strip_tac >>
      simp[FUPDATE_LIST_APPEND, FUPDATE_LIST_THM] >> strip_tac >>
      first_x_assum drule >> simp[FLOOKUP_UPDATE] >>
      strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]) >>
  simp[FUPDATE_LIST_THM] >> metis_tac[]
QED

Theorem assign_elim_copy_lookup:
  FLOOKUP (assign_elim_copy fn) v = SOME src ==>
  ?bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
    is_forwardable_assign (phi_used_vars fn) i /\
    i.inst_outputs = [v] /\ i.inst_operands = [src]
Proof
  simp[assign_elim_copy_def] >> strip_tac >>
  drule assign_elim_copy_list_lookup >> simp[] >>
  metis_tac[fn_insts_mem_block]
QED

Theorem assign_elim_copy_domain:
  v IN FDOM (assign_elim_copy fn) <=>
  ?i. MEM i (fn_insts fn) /\ is_forwardable_assign (phi_used_vars fn) i /\
      i.inst_outputs = [v]
Proof
  eq_tac >> strip_tac
  >- (`?src. FLOOKUP (assign_elim_copy fn) v = SOME src` by
        simp[FLOOKUP_DEF] >> drule assign_elim_copy_lookup >>
      metis_tac[MEM_fn_insts]) >>
  simp[assign_elim_copy_def, FDOM_FUPDATE_LIST, MEM_MAP, MEM_FLAT] >>
  rename1 `is_forwardable_assign (phi_used_vars fn) i` >>
  drule assign_elim_forwardable_shape >> strip_tac >>
  qexists_tac `(v,op)` >> simp[] >>
  qexists_tac `[(v,op)]` >> simp[] >> qexists_tac `i` >> gvs[]
QED

Theorem assign_elim_copies_domain[simp]:
  FDOM (assign_elim_copies fn) = FDOM (assign_elim_copy fn)
Proof
  simp[assign_elim_copies_def]
QED

Theorem assign_elim_copy_not_phi_used:
  v IN FDOM (assign_elim_copy fn) ==> v NOTIN phi_used_vars fn
Proof
  simp[assign_elim_copy_domain] >> strip_tac >>
  drule assign_elim_forwardable_shape >> simp[] >> metis_tac[]
QED

Theorem assign_elim_available_trans:
  wf_function fn /\ ssa_form fn /\ MEM db fn.fn_blocks /\
  MEM di db.bb_instructions /\ MEM v di.inst_outputs /\
  def_available_at fn db (SOME di) w /\ def_available_at fn bb point v ==>
  def_available_at fn bb point w
Proof
  strip_tac >>
  qpat_x_assum `def_available_at fn bb point v` mp_tac >>
  simp[def_available_at_def] >> strip_tac >>
  `def_inst = di` by metis_tac[ssa_form_output_unique] >>
  `def_bb = db` by metis_tac[wf_function_instruction_block] >> gvs[] >>
  qpat_x_assum `def_available_at fn db (SOME di) w` mp_tac >>
  simp[def_available_at_def] >> strip_tac >>
  rename1 `MEM w wi.inst_outputs` >> rename1 `MEM wi wb.bb_instructions` >>
  qexistsl [`wb`,`wi`] >> simp[] >>
  conj_tac >- metis_tac[ao_fn_dominates_trans] >>
  strip_tac >>
  `db.bb_label = wb.bb_label` by metis_tac[ao_fn_dominates_antisym] >>
  `db = wb` by metis_tac[same_label_same_block] >> gvs[] >>
  Cases_on `point` >> gvs[] >>
  rename1 `EL copy_idx b.bb_instructions = EL copy_idx2 b.bb_instructions` >>
  rename1 `src_idx < copy_idx2` >> rename1 `copy_idx < use_idx` >>
  `copy_idx = copy_idx2` by
    (irule inst_ids_el_eq >> qexistsl [`b`,`fn`] >>
     simp[wf_function_def] >> fs[wf_function_def] >> decide_tac) >>
  qexistsl [`src_idx`,`use_idx`] >> simp[] >> decide_tac
QED

Theorem assign_elim_available_not_self:
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  MEM inst bb.bb_instructions /\ MEM v inst.inst_outputs ==>
  ~def_available_at fn bb (SOME inst) v
Proof
  strip_tac >> spose_not_then assume_tac >>
  fs[def_available_at_def] >>
  `def_inst = inst` by metis_tac[ssa_form_output_unique] >>
  `def_bb = bb` by metis_tac[wf_function_instruction_block] >> gvs[] >>
  `i = j` by
    (irule inst_ids_el_eq >> qexistsl [`bb`,`fn`] >>
     gvs[wf_function_def] >> decide_tac) >> decide_tac
QED

Theorem assign_elim_copy_available:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  def_available_at fn bb point v /\
  FLOOKUP (assign_elim_copy fn) v = SOME (Var w) ==>
  ?db di. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
    di.inst_outputs = [v] /\ di.inst_operands = [Var w] /\
    is_forwardable_assign (phi_used_vars fn) di /\
    def_available_at fn db (SOME di) w /\
    def_available_at fn bb point w
Proof
  strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
  rename1 `is_forwardable_assign (phi_used_vars fn) di` >>
  rename1 `MEM di db.bb_instructions` >>
  `fn_dominates fn db.bb_label bb.bb_label` by
    (gvs[def_available_at_def] >>
     `MEM v def_inst.inst_outputs` by metis_tac[] >>
     `def_inst = di` by metis_tac[ssa_form_output_unique, MEM] >>
     metis_tac[wf_function_instruction_block]) >>
  `fn_reachable fn db.bb_label` by metis_tac[fn_dominates_dom_reachable] >>
  `di.inst_opcode = ASSIGN` by fs[is_forwardable_assign_def] >>
  `def_on_all_paths fn db (SOME di) w` by
    (fs[fn_defs_reach_uses_def] >> first_x_assum drule_all >> simp[]) >>
  `def_available_at fn db (SOME di) w` by metis_tac[def_on_all_paths_available] >>
  qexistsl [`db`,`di`] >> simp[] >>
  metis_tac[assign_elim_available_trans, MEM]
QED

Theorem assign_elim_copy_domain_bound:
  CARD (FDOM (assign_elim_copy fn)) <= LENGTH (fn_insts fn)
Proof
  `FDOM (assign_elim_copy fn) SUBSET
   set (MAP (\i. HD i.inst_outputs) (fn_insts fn))` by
    (simp[SUBSET_DEF, assign_elim_copy_domain, MEM_MAP] >>
     rpt strip_tac >> qexists_tac `i` >> simp[]) >>
  drule (MATCH_MP (SPEC_ALL CARD_SUBSET) (SPEC_ALL FINITE_LIST_TO_SET)) >>
  strip_tac >>
  qspec_then `MAP (\i. HD i.inst_outputs) (fn_insts fn)` mp_tac (GEN_ALL CARD_LIST_TO_SET) >>
  simp[] >> decide_tac
QED

Triviality assign_elim_available_keys_decrease:
  wf_function fn /\ ssa_form fn /\ MEM db fn.fn_blocks /\
  MEM di db.bb_instructions /\ MEM v di.inst_outputs /\
  v IN FDOM (assign_elim_copy fn) /\ def_available_at fn bb point v ==>
  CARD (FDOM (assign_elim_copy fn) INTER {w | def_available_at fn db (SOME di) w}) <
  CARD (FDOM (assign_elim_copy fn) INTER {w | def_available_at fn bb point w})
Proof
  strip_tac >> irule CARD_PSUBSET >> simp[PSUBSET_DEF, SUBSET_DEF] >>
  conj_tac >- metis_tac[assign_elim_available_trans] >>
  simp[EXTENSION] >> qexists_tac `v` >> simp[] >>
  metis_tac[assign_elim_available_not_self]
QED

Theorem assign_elim_resolve_nonvar[simp]:
  assign_elim_resolve m n (Lit c) = Lit c /\
  assign_elim_resolve m n (Label l) = Label l
Proof
  Cases_on `n` >> simp[assign_elim_resolve_def]
QED

Theorem assign_elim_resolve_available:
  !n bb point op.
    wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
    (!v. op = Var v ==> def_available_at fn bb point v) /\
    CARD (FDOM (assign_elim_copy fn) INTER {w | def_available_at fn bb point w}) <= n ==>
    !w. assign_elim_resolve (assign_elim_copy fn) n op = Var w ==>
      w NOTIN FDOM (assign_elim_copy fn) /\ def_available_at fn bb point w
Proof
  Induct >- (
    simp[assign_elim_resolve_def] >> rpt strip_tac >> gvs[] >>
    `FDOM (assign_elim_copy fn) INTER {w | def_available_at fn bb point w} = {}` by
      metis_tac[CARD_EQ_0, FINITE_INTER, FDOM_FINITE] >>
    `w NOTIN FDOM (assign_elim_copy fn)` suffices_by simp[] >>
    fs[EXTENSION] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> Cases_on `op` >>
  simp[assign_elim_resolve_def] >> rename1 `FLOOKUP _ v` >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[]
  >- fs[FLOOKUP_DEF] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v = SOME src` >>
  Cases_on `src` >> simp[assign_elim_resolve_def] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v = SOME (Var w)` >>
  `def_available_at fn bb point v` by metis_tac[] >>
  drule_all assign_elim_copy_available >> strip_tac >>
  `v IN FDOM (assign_elim_copy fn)` by fs[FLOOKUP_DEF] >>
  `MEM v di.inst_outputs` by simp[] >>
  drule_all assign_elim_available_keys_decrease >> strip_tac >>
  qpat_x_assum `!bb point op. _` (qspecl_then [`db`,`SOME di`,`Var w`] mp_tac) >>
  simp[] >> strip_tac >> rpt strip_tac >> res_tac >>
  metis_tac[assign_elim_available_trans, MEM]
QED

Theorem assign_elim_subst_available:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  def_available_at fn bb point v /\
  subst_op_map (assign_elim_copies fn) (Var v) = Var w ==>
  w NOTIN FDOM (assign_elim_copy fn) /\ def_available_at fn bb point w
Proof
  simp[subst_op_map_def, assign_elim_copies_def, FLOOKUP_o_f] >>
  strip_tac >> Cases_on `FLOOKUP (assign_elim_copy fn) v` >> gvs[]
  >- fs[FLOOKUP_DEF] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v = SOME src` >>
  `CARD (FDOM (assign_elim_copy fn) INTER {w | def_available_at fn bb point w}) <=
   LENGTH (fn_insts fn)` by
    (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `CARD (FDOM (assign_elim_copy fn))` >>
     simp[assign_elim_copy_domain_bound, CARD_SUBSET]) >>
  irule assign_elim_resolve_available >> simp[] >>
  Cases_on `src` >> gvs[] >> metis_tac[assign_elim_copy_available]
QED

Theorem assign_elim_available_writer:
  wf_function fn /\ ssa_form fn /\ MEM db fn.fn_blocks /\
  MEM di db.bb_instructions /\ MEM v di.inst_outputs ==>
  (def_available_at fn bb point v <=>
    fn_dominates fn db.bb_label bb.bb_label /\
    (db = bb ==> case point of NONE => T | SOME use =>
      ?i j. i < j /\ j < LENGTH bb.bb_instructions /\
            EL i bb.bb_instructions = di /\ EL j bb.bb_instructions = use))
Proof
  strip_tac >> simp[def_available_at_def] >> eq_tac >> strip_tac
  >- (`def_inst = di` by metis_tac[ssa_form_output_unique] >>
      `def_bb = db` by metis_tac[wf_function_instruction_block] >> gvs[]) >>
  qexistsl [`db`,`di`] >> simp[]
QED
