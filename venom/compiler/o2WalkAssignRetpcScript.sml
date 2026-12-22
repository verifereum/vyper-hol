Theory o2WalkAssignRetpc
Ancestors
  assignElimDefs assignElimMap assignElimStructure assignElimPassProofs assignElimStep
  passSharedDefs unitShapeDefs copyPhiVarOrigin venomState venomInst venomWf
  venomWfProps venomWeakSsaDefs venomFnInstsProofs functionInlinerSiteShape
  list rich_list arithmetic pred_set finite_map

Triviality assign_retpc_copy_operand:
  ssa_form fn /\ retpc_shape_ok fn /\ FLOOKUP (assign_elim_copy fn) x = SOME op ==>
  (retpc_var fn x <=> ?y. op = Var y /\ retpc_var fn y)
Proof
  strip_tac >> drule assign_elim_copy_lookup >>
  disch_then (qx_choose_then `bb` (qx_choose_then `i` strip_assume_tac)) >>
  `i.inst_opcode = ASSIGN` by metis_tac[assign_elim_forwardable_shape] >>
  `MEM i (fn_insts fn) /\ MEM x i.inst_outputs` by metis_tac[MEM_fn_insts, MEM] >>
  eq_tac
  >- (strip_tac >>
      qpat_assum `retpc_shape_ok fn` (mp_tac o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >>
      disch_then (qspecl_then [`i`, `x`] mp_tac) >> simp[]) >>
  strip_tac >> fs[retpc_var_def] >> metis_tac[cj 2 copy_phi_var_rules]
QED

Triviality assign_retpc_raw_step:
  ssa_form fn /\ retpc_shape_ok fn ==>
  !n op. ((?y. assign_elim_resolve (assign_elim_copy fn) n op = Var y /\ retpc_var fn y)
          <=> (?x. op = Var x /\ retpc_var fn x))
Proof
  strip_tac >> Induct >> simp[assign_elim_resolve_def] >>
  Cases >> simp[] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v` >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  metis_tac[assign_retpc_copy_operand]
QED

Triviality assign_retpc_copy_writer:
  ssa_form fn /\ MEM i (fn_insts fn) /\ MEM x i.inst_outputs /\
  FLOOKUP (assign_elim_copy fn) x = SOME op ==>
  is_forwardable_assign (phi_used_vars fn) i /\ i.inst_operands = [op]
Proof
  strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
  `i = i'` by
    metis_tac[ssa_outputs_same_inst, fn_insts_def, MEM_fn_insts, MEM] >>
  gvs[]
QED

Triviality assign_retpc_reaches_end:
  ssa_form fn ==>
  !x. retpc_var fn x ==>
    ?n y. assign_elim_resolve (assign_elim_copy fn) n (Var x) = Var y /\
          FLOOKUP (assign_elim_copy fn) y = NONE
Proof
  strip_tac >> simp_tac bool_ss [retpc_var_def] >>
  `!origin g x. copy_phi_var origin g x ==> origin = RETPC_PARAM /\ g = fn ==>
    ?n y. assign_elim_resolve (assign_elim_copy fn) n (Var x) = Var y /\
          FLOOKUP (assign_elim_copy fn) y = NONE`
    suffices_by metis_tac[] >>
  Induct_on `copy_phi_var` >> rpt strip_tac >> gvs[] >>
  Cases_on `FLOOKUP (assign_elim_copy fn) x` >>
  TRY (qexistsl_tac [`0`, `x`] >> simp[assign_elim_resolve_def] >> NO_TAC) >>
  drule_all assign_retpc_copy_writer >> strip_tac >>
  TRY (drule assign_elim_forwardable_shape >> simp[] >> NO_TAC) >>
  gvs[] >>
  rename1 `FLOOKUP (assign_elim_copy fn) root = NONE` >>
  rename1 `assign_elim_resolve (assign_elim_copy fn) n _ = Var root` >>
  qexistsl_tac [`SUC n`, `root`] >> simp[assign_elim_resolve_def]
QED

val assign_funpow_fixed =
  Q.SPECL [`n`, `x`] arithmeticTheory.FUNPOW_invariant
  |> Q.INST [`P` |-> `\y. y = x`]
  |> BETA_RULE |> SIMP_RULE (srw_ss()) [] |> GEN_ALL

Overload assign_copy_step[local] =
  ``\m op. case op of Var x => (case FLOOKUP m x of NONE => op | SOME src => src) | _ => op``

Triviality assign_resolve_funpow:
  !n op. assign_elim_resolve m n op = FUNPOW (assign_copy_step m) n op
Proof
  Induct >> simp[Once assign_elim_resolve_def, FUNPOW] >>
  Cases >> simp[assign_funpow_fixed] >>
  rename1 `FLOOKUP m v` >>
  Cases_on `FLOOKUP m v` >> simp[assign_funpow_fixed]
QED

Triviality assign_finite_orbit:
  FINITE live /\ (?n. FUNPOW f n x NOTIN live) ==>
  ?n. n <= CARD live /\ FUNPOW f n x NOTIN live
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  qspec_then `\n. FUNPOW f n x NOTIN live` (fn th =>
    disch_then (mp_tac o MATCH_MP (BETA_RULE th))) WOP >>
  disch_then (qx_choose_then `n` strip_assume_tac) >>
  qexists_tac `n` >> simp[] >>
  `ALL_DISTINCT (GENLIST (\j. FUNPOW f j x) n)` by
    (simp[ALL_DISTINCT_GENLIST] >> rpt strip_tac >>
     CCONTR_TAC >>
     `?lo hi. lo < hi /\ hi < n /\ FUNPOW f lo x = FUNPOW f hi x` by
       metis_tac[LESS_CASES, LESS_OR_EQ] >>
     `n - hi + hi = n /\ n - hi + lo < n` by decide_tac >>
     `FUNPOW f (n - hi + lo) x = FUNPOW f n x` by
       (simp[FUNPOW_ADD] >>
        qpat_x_assum `n - hi + hi = n`
          (fn th => GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) empty_rewrites [GSYM th]) >>
        simp[FUNPOW_ADD]) >>
     metis_tac[]) >>
  `set (GENLIST (\j. FUNPOW f j x) n) SUBSET live` by
    (simp[SUBSET_DEF, MEM_GENLIST] >> metis_tac[]) >>
  `CARD (set (GENLIST (\j. FUNPOW f j x) n)) <= CARD live` by
    metis_tac[CARD_SUBSET] >>
  drule ALL_DISTINCT_CARD_LIST_TO_SET >> simp[]
QED

Triviality assign_retpc_resolve_end:
  ssa_form fn /\ retpc_shape_ok fn /\ retpc_var fn x ==>
  ?root. assign_elim_resolve (assign_elim_copy fn) (LENGTH (fn_insts fn)) (Var x) = Var root /\
         retpc_var fn root /\ FLOOKUP (assign_elim_copy fn) root = NONE
Proof
  strip_tac >>
  drule assign_retpc_reaches_end >> disch_then drule >>
  simp[assign_resolve_funpow] >> strip_tac >>
  `FINITE (IMAGE Var (FDOM (assign_elim_copy fn))) /\
    (?n. FUNPOW (assign_copy_step (assign_elim_copy fn)) n (Var x)
         NOTIN IMAGE Var (FDOM (assign_elim_copy fn)))` by
    (simp[] >> qexists_tac `n` >> simp[] >> fs[FLOOKUP_DEF]) >>
  drule assign_finite_orbit >>
  disch_then (qspecl_then [`Var x`, `assign_copy_step (assign_elim_copy fn)`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  rename1 `k <= CARD (IMAGE Var (FDOM (assign_elim_copy fn)))` >>
  `CARD (IMAGE Var (FDOM (assign_elim_copy fn))) =
    CARD (FDOM (assign_elim_copy fn))` by
    (irule CARD_IMAGE_INJ >> simp[]) >>
  `k <= LENGTH (fn_insts fn)` by metis_tac[LESS_EQ_TRANS, assign_elim_copy_domain_bound] >>
  `?root. FUNPOW (assign_copy_step (assign_elim_copy fn)) k (Var x) = Var root /\
          retpc_var fn root` by metis_tac[assign_retpc_raw_step, assign_resolve_funpow] >>
  `FLOOKUP (assign_elim_copy fn) root = NONE` by fs[FLOOKUP_DEF] >>
  qexists_tac `root` >> simp[assign_resolve_funpow] >>
  `LENGTH (fn_insts fn) - k + k = LENGTH (fn_insts fn)` by simp[] >>
  pop_assum (fn th => GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) empty_rewrites [GSYM th]) >>
  simp[FUNPOW_ADD, assign_funpow_fixed]
QED

Overload pin_operand[local] =
  ``\fn. subst_op_map (assign_elim_copies fn)``

Overload pin_instruction[local] =
  ``\fn i. if i.inst_opcode = PHI then i
           else subst_operands_map (assign_elim_copies fn) i``

Triviality pin_operand_unmapped:
  FLOOKUP (assign_elim_copy fn) x = NONE ==>
  pin_operand fn (Var x) = Var x
Proof
  simp[subst_op_map_def, assign_elim_copies_def, FLOOKUP_o_f]
QED

Triviality pin_retpc_operand:
  ssa_form fn /\ retpc_shape_ok fn ==>
  ((?y. pin_operand fn op = Var y /\ retpc_var fn y) <=>
   (?x. op = Var x /\ retpc_var fn x))
Proof
  strip_tac >> Cases_on `op` >>
  simp[subst_op_map_def, assign_elim_copies_def, FLOOKUP_o_f] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v` >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  metis_tac[assign_retpc_raw_step, assign_retpc_copy_operand]
QED

Triviality pin_retpc_operand_chain:
  ssa_form fn /\ retpc_shape_ok fn /\ retpc_var fn x /\
  FLOOKUP (assign_elim_copy fn) x = SOME (Var y) ==>
  pin_operand fn (Var x) = pin_operand fn (Var y)
Proof
  strip_tac >>
  `retpc_var fn y` by metis_tac[assign_retpc_copy_operand, operand_11] >>
  drule_all (Q.INST [`x` |-> `y`] assign_retpc_resolve_end) >> strip_tac >>
  simp[subst_op_map_def, assign_elim_copies_def, FLOOKUP_o_f] >>
  Cases_on `FLOOKUP (assign_elim_copy fn) y`
  >- (gvs[assign_resolve_funpow, assign_funpow_fixed]) >>
  rename1 `FLOOKUP (assign_elim_copy fn) y = SOME src` >>
  `assign_elim_resolve (assign_elim_copy fn) (SUC (LENGTH (fn_insts fn))) (Var y) =
    Var root` by fs[assign_resolve_funpow, FUNPOW_SUC] >>
  gvs[assign_elim_resolve_def]
QED

Triviality pin_kept_writer:
  MEM i (fn_insts fn) /\ MEM x i.inst_outputs /\
  FLOOKUP (assign_elim_copy fn) x = NONE ==>
  MEM (pin_instruction fn i) (fn_insts (assign_elim_function fn))
Proof
  strip_tac >> drule fn_insts_mem_block >> strip_tac >>
  `x NOTIN FDOM (assign_elim_copy fn)` by fs[FLOOKUP_DEF] >>
  `~is_forwardable_assign (phi_used_vars fn) i` by metis_tac[pin_writer_kept] >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, pin_block_mem, PULL_EXISTS] >>
  metis_tac[pin_list_mem, basic_block_component_equality]
QED

Triviality pin_retpc_forward:
  ssa_form fn /\ fn_inst_wf fn /\ retpc_shape_ok fn ==>
  !x. retpc_var fn x ==> ?y. pin_operand fn (Var x) = Var y /\
                             retpc_var (assign_elim_function fn) y
Proof
  strip_tac >> simp_tac bool_ss [retpc_var_def] >>
  `!origin g x. copy_phi_var origin g x ==> origin = RETPC_PARAM /\ g = fn ==>
      ?y. pin_operand fn (Var x) = Var y /\ copy_phi_var origin (assign_elim_function fn) y`
    suffices_by metis_tac[] >>
  Induct_on `copy_phi_var` >> rpt strip_tac >> gvs[] >>
  Cases_on `FLOOKUP (assign_elim_copy fn) x`
  >- (qexists_tac `x` >> simp[pin_operand_unmapped] >>
      drule_all pin_kept_writer >> strip_tac >>
      irule (cj 1 copy_phi_var_rules) >> qexists_tac `pin_instruction fn inst` >> simp[])
  >- (drule_all assign_retpc_copy_writer >> strip_tac >>
      drule assign_elim_forwardable_shape >> simp[])
  >- (qexists_tac `x` >> simp[pin_operand_unmapped] >>
      drule_all pin_kept_writer >> strip_tac >>
      irule (cj 2 copy_phi_var_rules) >>
      qexistsl_tac [`pin_instruction fn inst`, `y`] >>
      simp[subst_operands_map_def])
  >- (drule_all assign_retpc_copy_writer >> strip_tac >> gvs[] >>
      `retpc_var fn x` by metis_tac[retpc_var_def, cj 2 copy_phi_var_rules] >>
      drule_all pin_retpc_operand_chain >> simp[])
  >- (qexists_tac `x` >> simp[pin_operand_unmapped] >>
      drule_all pin_kept_writer >> simp[] >> strip_tac >>
      rename1 `MEM (Var src) inst.inst_operands` >>
      `FLOOKUP (assign_elim_copy fn) src = NONE` by
        (simp[FLOOKUP_DEF] >> metis_tac[assign_elim_phi_operand_kept, fn_insts_mem_block]) >>
      fs[pin_operand_unmapped] >>
      irule (cj 3 copy_phi_var_rules) >> metis_tac[])
  >> drule_all assign_retpc_copy_writer >> strip_tac >>
  drule assign_elim_forwardable_shape >> simp[]
QED

Triviality pin_retpc_backward:
  ssa_form fn /\ retpc_shape_ok fn ==>
  !x. retpc_var (assign_elim_function fn) x ==> retpc_var fn x
Proof
  strip_tac >> simp_tac bool_ss [retpc_var_def] >>
  `!origin g x. copy_phi_var origin g x ==>
      origin = RETPC_PARAM /\ g = assign_elim_function fn ==> copy_phi_var origin fn x`
    suffices_by metis_tac[] >>
  Induct_on `copy_phi_var` >> rpt strip_tac >> gvs[] >>
  drule assign_elim_output_inst >> strip_tac >>
  rename1 `MEM i (fn_insts fn)` >>
  `pin_instruction fn i = inst` by simp[] >>
  `i.inst_opcode = inst.inst_opcode /\ i.inst_outputs = inst.inst_outputs` by metis_tac[pin_kept_fields] >>
  qpat_x_assum `inst = if _ then _ else _` kall_tac >>
  gvs[]
  >- metis_tac[cj 1 copy_phi_var_rules]
  >- (qpat_x_assum `i.inst_outputs = _` kall_tac >>
      fs[subst_operands_map_def] >>
      Cases_on `i.inst_operands` >> gvs[] >>
      `?z. h = Var z /\ retpc_var fn z` by metis_tac[pin_retpc_operand, retpc_var_def] >>
      metis_tac[retpc_var_def, cj 2 copy_phi_var_rules])
  >> metis_tac[cj 3 copy_phi_var_rules]
QED

Triviality pin_retpc_phi_operand:
  fn_inst_wf fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
  MEM (Var x) i.inst_operands ==>
  pin_operand fn (Var x) = Var x
Proof
  strip_tac >> irule pin_operand_unmapped >>
  simp[FLOOKUP_DEF] >> metis_tac[assign_elim_phi_operand_kept, fn_insts_mem_block]
QED

Triviality pin_retpc_writer:
  ssa_form fn /\ fn_inst_wf fn /\ retpc_shape_ok fn /\
  MEM j (fn_insts (assign_elim_function fn)) /\ MEM x j.inst_outputs /\
  retpc_var (assign_elim_function fn) x ==>
    j.inst_opcode = RETPC_PARAM \/
    (j.inst_opcode = ASSIGN /\ ?y. j.inst_operands = [Var y] /\
      retpc_var (assign_elim_function fn) y) \/
    (j.inst_opcode = PHI /\
     (?y. MEM (Var y) j.inst_operands /\ retpc_var (assign_elim_function fn) y) /\
     (!y. MEM (Var y) j.inst_operands ==> retpc_var (assign_elim_function fn) y))
Proof
  strip_tac >>
  `retpc_var fn x` by metis_tac[pin_retpc_backward] >>
  drule assign_elim_output_inst >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  `MEM x i.inst_outputs` by metis_tac[pin_kept_fields] >>
  qpat_assum `retpc_shape_ok fn` (mp_tac o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >>
  disch_then (qspecl_then [`i`, `x`] mp_tac) >>
  simp[] >> strip_tac >> gvs[subst_operands_map_def]
  >- metis_tac[pin_retpc_forward] >>
  `!y. MEM (Var y) i.inst_operands ==> retpc_var (assign_elim_function fn) y` by
    (rpt strip_tac >>
     `pin_operand fn (Var y') = Var y'` by metis_tac[pin_retpc_phi_operand] >>
     metis_tac[pin_retpc_forward, operand_11]) >>
  metis_tac[]
QED

Triviality pin_retpc_reachable_return:
  fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn /\
  MEM j (fn_insts (reachable_fn (assign_elim_function fn))) /\
  MEM j.inst_opcode [RET; RETFMP; DRET] ==>
  ?i. MEM i (fn_insts (reachable_fn fn)) /\
      MEM i.inst_opcode [RET; RETFMP; DRET] /\
      j = subst_operands_map (assign_elim_copies fn) i
Proof
  strip_tac >>
  qpat_x_assum `MEM j _` (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
  `j.inst_opcode <> PHI` by fs[] >>
  `j = i` by metis_tac[reachable_inst_fields] >>
  qpat_x_assum `j = reachable_inst _ _ _` kall_tac >>
  qpat_x_assum `MEM bb (assign_elim_function fn).fn_blocks`
    (strip_assume_tac o REWRITE_RULE [pin_block_mem]) >>
  gvs[] >>
  `fn_reachable (assign_elim_function fn) = fn_reachable fn` by
    simp[FUN_EQ_THM, fn_reachable_def, pin_entry_label] >>
  fs[pin_list_mem] >>
  rename1 `MEM src bb.bb_instructions` >>
  Cases_on `src.inst_opcode = PHI` >> fs[] >>
  qexists_tac `src` >>
  gvs[subst_operands_map_def] >>
  irule reachable_fn_mem_inst >> simp[] >> metis_tac[]
QED

Triviality pin_retpc_opaque:
  ssa_form fn /\ retpc_shape_ok fn /\ opaque_use_ok fn ==>
  opaque_use_ok (assign_elim_function fn)
Proof
  strip_tac >> simp[opaque_use_ok_def] >> rpt strip_tac >>
  `retpc_var fn x` by metis_tac[pin_retpc_backward] >>
  drule assign_elim_output_inst >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[retpc_use_ok_def] >>
  Cases_on `i.inst_opcode = ASSIGN` >> gvs[subst_operands_map_def] >>
  fs[MEM_MAP] >>
  rename1 `MEM op i.inst_operands` >>
  `?y. op = Var y /\ retpc_var fn y` by metis_tac[pin_retpc_operand] >>
  gvs[] >>
  drule_all opaque_use_ok_retpc_use >>
  simp[retpc_use_ok_def] >> strip_tac >>
  qexists_tac `MAP (pin_operand fn) front` >>
  simp[MAP_APPEND, MEM_MAP] >> CCONTR_TAC >> gvs[] >>
  rename1 `MEM other front` >>
  `?z. other = Var z /\ retpc_var fn z` by metis_tac[pin_retpc_operand] >>
  gvs[] >>
  `MEM (Var z) i.inst_operands` by simp[MEM_APPEND] >>
  drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def] >>
  strip_tac >>
  `LAST (front ++ [Var y]) = LAST (front' ++ [Var z])` by metis_tac[] >>
  fs[LAST_APPEND_NOT_NIL]
QED

Theorem assign_elim_retpc_shape_transport:
  ssa_weak fn /\ ssa_weak (assign_elim_function fn) /\ fn_inst_wf fn /\
  wf_function (assign_elim_function fn) /\ fn_inst_wf (assign_elim_function fn) /\
  first_block_no_phi (assign_elim_function fn) /\
  fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn /\
  retpc_shape_ok fn /\ opaque_use_ok fn ==>
  retpc_shape_ok (assign_elim_function fn) /\ opaque_use_ok (assign_elim_function fn)
Proof
  simp[ssa_weak_def] >> strip_tac >> conj_tac
  >- (irule inline_retpc_pruning_from_writers >> asm_simp_tac bool_ss [] >>
      rpt conj_tac
      >- metis_tac[ssa_outputs_same_inst, fn_insts_def]
      >- metis_tac[pin_retpc_writer] >>
      gen_tac >> strip_tac >> drule_all pin_retpc_reachable_return >> strip_tac >>
      qpat_assum `retpc_shape_ok fn` (mp_tac o cj 1 o REWRITE_RULE [retpc_shape_ok_def]) >>
      rename1 `MEM src (fn_insts (reachable_fn fn))` >>
      disch_then (qspec_then `src` mp_tac) >> simp[] >> strip_tac >>
      `retpc_var fn x` by metis_tac[reachable_retpc_var] >>
      drule_all pin_retpc_forward >> strip_tac >>
      qexistsl_tac [`MAP (pin_operand fn) front`, `y`] >>
      gvs[subst_operands_map_def, MAP_APPEND]) >>
  metis_tac[pin_retpc_opaque]
QED
