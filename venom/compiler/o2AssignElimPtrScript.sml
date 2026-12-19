Theory o2AssignElimPtr
Ancestors
  o2PtrRow o2PtrRowBase assignElimDefs assignElimMap assignElimPassProofs venomWeakSsaDefs
  ptrDiscipline venomWf venomInst passSharedDefs finite_map pred_set
  list alist arithmetic o1ContractMakeSsaPtrOk pointerConfinedDefs
  passTransform venomWfProps unitShapeDefs basePtrConvergenceOrbit
  allocaRemapSSA While memLocDefs venomExecSemantics fmpRestoreCheck
  o2UnitShapeDefs rich_list option makeSsaCurrentCfg venomState

Overload assign_elim_pin_function[local] = ``assign_elim_function``
Overload assign_elim_pin_inst[local] = ``assign_elim_inst``

val assign_elim_pin_function_def = assign_elim_function_def
val assign_elim_pin_inst_def = assign_elim_inst_def

Definition ptr_assigns_protected_def:
  ptr_assigns_protected P fn <=>
    !inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = ASSIGN /\
             MEM v inst.inst_outputs /\ v IN fn_pv P fn /\ v IN fn_obs fn ==>
             ~is_forwardable_assign (phi_used_vars fn) inst
End

Triviality pin_forwardable_shape:
  is_forwardable_assign pv i <=>
  ?d op. i.inst_opcode = ASSIGN /\ i.inst_outputs = [d] /\
         i.inst_operands = [op] /\ d NOTIN pv /\
         (!u. op = Var u ==> u NOTIN pv)
Proof
  simp[is_forwardable_assign_def] >>
  Cases_on `i.inst_operands` >> Cases_on `i.inst_outputs` >> simp[] >>
  rename1 `i.inst_operands = op::ops` >>
  rename1 `i.inst_outputs = d::ds` >>
  Cases_on `ops` >> Cases_on `ds` >> Cases_on `op` >> simp[] >> metis_tac[]
QED

Triviality pin_copy_pairs:
  MEM (d,op) (FLAT (MAP (\i.
    if is_forwardable_assign (phi_used_vars fn) i
    then ZIP (i.inst_outputs,i.inst_operands) else []) (fn_insts fn))) <=>
  ?i. MEM i (fn_insts fn) /\ is_forwardable_assign (phi_used_vars fn) i /\
      i.inst_outputs = [d] /\ i.inst_operands = [op]
Proof
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> eq_tac >> rpt strip_tac
  >- (rename1 `MEM i (fn_insts fn)` >>
      Cases_on `is_forwardable_assign (phi_used_vars fn) i` >> gvs[] >>
      drule (iffLR pin_forwardable_shape) >> strip_tac >> gvs[] >>
      goal_assum (drule_at Any) >> simp[]) >>
  goal_assum (drule_at Any) >> simp[]
QED

Triviality pin_copy_origin:
  FLOOKUP (assign_elim_copy fn) d = SOME op ==>
  ?i. MEM i (fn_insts fn) /\ is_forwardable_assign (phi_used_vars fn) i /\
      i.inst_outputs = [d] /\ i.inst_operands = [op]
Proof
  simp[assign_elim_copy_def, FLOOKUP_FUPDATE_LIST, AllCaseEqs()] >>
  metis_tac[ALOOKUP_MEM, MEM_REVERSE, pin_copy_pairs]
QED

Triviality pin_copy_domain:
  d IN FDOM (assign_elim_copy fn) <=>
  ?i. MEM i (fn_insts fn) /\ is_forwardable_assign (phi_used_vars fn) i /\
      MEM d i.inst_outputs
Proof
  simp[assign_elim_copy_def, FDOM_FUPDATE_LIST, MEM_MAP, PULL_EXISTS,
       pairTheory.EXISTS_PROD, pin_copy_pairs] >>
  metis_tac[pin_forwardable_shape, MEM]
QED

Triviality pin_copy_lookup:
  ssa_form fn /\ MEM i (fn_insts fn) /\
  is_forwardable_assign (phi_used_vars fn) i /\
  i.inst_outputs = [d] /\ i.inst_operands = [op] ==>
  FLOOKUP (assign_elim_copy fn) d = SOME op
Proof
  strip_tac >>
  Cases_on `FLOOKUP (assign_elim_copy fn) d`
  >- (fs[FLOOKUP_DEF, pin_copy_domain] >> metis_tac[MEM]) >>
  drule pin_copy_origin >> strip_tac >>
  rename1 `j.inst_operands = [x]` >>
  `i = j` by (irule ssa_unique_output >> metis_tac[MEM]) >>
  gvs[]
QED

Triviality pin_funpow_fixed:
  f x = x ==> !n. FUNPOW f n x = x
Proof
  strip_tac >> Induct >> simp[FUNPOW]
QED

Triviality pin_resolve_funpow:
  !n op. assign_elim_resolve m n op = FUNPOW (subst_op_map m) n op
Proof
  Induct >> simp[assign_elim_resolve_def, FUNPOW] >>
  Cases >> simp[assign_elim_resolve_def, subst_op_map_def, FUNPOW,
                pin_funpow_fixed] >>
  CASE_TAC >> simp[subst_op_map_def, pin_funpow_fixed]
QED

Triviality pin_subst_resolve:
  subst_op_map (assign_elim_copies fn) op =
  assign_elim_resolve (assign_elim_copy fn) (SUC (LENGTH (fn_insts fn))) op
Proof
  Cases_on `op` >>
  simp[assign_elim_copies_def, FLOOKUP_o_f, subst_op_map_def,
       assign_elim_resolve_def] >> CASE_TAC >> simp[]
QED

Triviality pin_subst_fixed:
  subst_op_map m op = op \/ ?w. op = Var w /\ w IN FDOM m
Proof
  Cases_on `op` >> simp[subst_op_map_def] >>
  CASE_TAC >> simp[FLOOKUP_DEF] >> fs[FLOOKUP_DEF]
QED

Triviality pin_funpow_extend:
  FUNPOW f k x = y /\ f y = y /\ k <= n ==> FUNPOW f n x = y
Proof
  strip_tac >> `n = (n - k) + k` by decide_tac >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[FUNPOW_ADD] >> metis_tac[pin_funpow_fixed]
QED

Triviality pin_funpow_before_end:
  (!j. j < k ==> FUNPOW f j x <> y) /\ FUNPOW f k x = y ==>
  (!i j. i < k /\ j < k /\ FUNPOW f i x = FUNPOW f j x ==> i = j) /\
  (!i. i < k ==> f (FUNPOW f i x) <> FUNPOW f i x)
Proof
  strip_tac >> conj_tac
  >- (`!a b. a < b /\ b < k ==> FUNPOW f a x <> FUNPOW f b x` suffices_by
        (rpt strip_tac >> Cases_on `i < j`
         >- metis_tac[] >>
         Cases_on `j < i` >- metis_tac[] >> decide_tac) >>
      rpt strip_tac >>
      qpat_x_assum `!j. j < k ==> _` (qspec_then `(k - b) + a` mp_tac) >>
      `(k - b) + a < k /\ (k - b) + b = k` by decide_tac >>
      asm_rewrite_tac[] >>
      `FUNPOW f ((k - b) + a) x = FUNPOW f ((k - b) + b) x` by
        simp[FUNPOW_ADD] >>
      simp[]) >>
  rpt strip_tac >>
  `FUNPOW f k x = FUNPOW f i x` by
    (irule pin_funpow_extend >> simp[] >> qexists_tac `i` >> simp[]) >>
  metis_tac[]
QED

Triviality pin_resolve_terminal_bound:
  (!n. n < k ==> assign_elim_resolve m n op <> Var w) /\
  assign_elim_resolve m k op = Var w ==>
  k <= CARD (FDOM m)
Proof
  simp[pin_resolve_funpow] >> strip_tac >>
  drule_all pin_funpow_before_end >> strip_tac >>
  qabbrev_tac `visit = \j. FUNPOW (subst_op_map m) j op` >>
  `CARD (IMAGE visit (count k)) = CARD (count k)` by
    (irule CARD_IMAGE_INJ >> simp[IN_COUNT, Abbr `visit`]) >>
  `IMAGE visit (count k) SUBSET IMAGE Var (FDOM m)` by
    (simp[SUBSET_DEF, IN_IMAGE, IN_COUNT, PULL_EXISTS, Abbr `visit`] >>
     metis_tac[pin_subst_fixed]) >>
  drule_at Any CARD_SUBSET >> simp[CARD_INJ_IMAGE]
QED

Triviality pin_terminal_subst:
  (?k. assign_elim_resolve (assign_elim_copy fn) k op = Var w) /\
  w NOTIN FDOM (assign_elim_copy fn) ==>
  subst_op_map (assign_elim_copies fn) op = Var w
Proof
  disch_then (CONJUNCTS_THEN2
    (strip_assume_tac o MATCH_MP (BETA_RULE (Q.ISPEC
       `\k. assign_elim_resolve (assign_elim_copy fn) k op = Var w`
       LEAST_EXISTS_IMP))) assume_tac) >>
  drule_all pin_resolve_terminal_bound >> strip_tac >>
  assume_tac (Q.INST [`fn` |-> `fn`] assign_elim_copy_domain_bound) >>
  fs[pin_subst_resolve, pin_resolve_funpow] >>
  irule pin_funpow_extend >> simp[subst_op_map_def, FLOOKUP_DEF] >>
  goal_assum (drule_at Any) >> decide_tac
QED

Triviality pin_inst_members:
  MEM j (fn_insts (assign_elim_pin_function fn)) <=>
  ?i. MEM i (fn_insts fn) /\
      ~is_forwardable_assign (phi_used_vars fn) i /\
      j = if i.inst_opcode = PHI then i
          else subst_operands_map (assign_elim_copies fn) i
Proof
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, assign_elim_pin_function_def,
       function_map_transform_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  eq_tac >> rpt strip_tac
  >- (gvs[] >>
      rename1 `MEM i bb.bb_instructions` >>
      qexistsl_tac [`i`, `bb`] >>
      Cases_on `is_forwardable_assign (phi_used_vars fn) i` >>
      Cases_on `i.inst_opcode = PHI` >> gvs[assign_elim_pin_inst_def]) >>
  qexistsl_tac [`bb`, `i`] >>
  simp[assign_elim_pin_inst_def] >> CASE_TAC >> gvs[]
QED

Triviality pin_inst_fields:
  MEM j (fn_insts (assign_elim_pin_function fn)) ==>
  ?i. MEM i (fn_insts fn) /\
      ~is_forwardable_assign (phi_used_vars fn) i /\
      j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
      (i.inst_opcode = PHI /\ j = i \/
       i.inst_opcode <> PHI /\
       j.inst_operands =
         MAP (subst_op_map (assign_elim_copies fn)) i.inst_operands)
Proof
  rw[pin_inst_members] >> qexists_tac `i` >>
  Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def]
QED

Triviality pin_phi_not_key:
  fn_inst_wf fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
  MEM (Var v) i.inst_operands ==>
  v NOTIN FDOM (assign_elim_copy fn)
Proof
  `!ops. phi_value_vars ops = MAP SND (phi_pairs ops)` by
    (ho_match_mp_tac phi_pairs_ind >> rw[phi_value_vars_def, phi_pairs_def]) >>
  strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `phi_well_formed i.inst_operands` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  drule_all phi_well_formed_var_pair >> strip_tac >>
  `v IN phi_used_vars fn` by
    (simp[phi_used_vars_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
       (qpat_x_assum `MEM i (fn_insts fn)` mp_tac >>
        simp[fn_insts_def, MEM_fn_insts_blocks_iff]) >>
     pop_assum strip_assume_tac >> qexistsl_tac [`bb`, `i`] >> simp[] >>
     simp[MEM_MAP] >> qexists_tac `(lbl,v)` >> simp[]) >>
  metis_tac[assign_elim_copy_not_phi_used]
QED

Triviality pin_kept_operand:
  fn_inst_wf fn /\ MEM i (fn_insts fn) /\
  ~is_forwardable_assign (phi_used_vars fn) i /\
  MEM (Var u) i.inst_operands /\
  subst_op_map (assign_elim_copies fn) (Var u) = Var w ==>
  ?j. MEM j (fn_insts (assign_elim_pin_function fn)) /\
      j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
      MEM (Var w) j.inst_operands
Proof
  strip_tac >> simp[pin_inst_members, PULL_EXISTS] >> qexists_tac `i` >>
  Cases_on `i.inst_opcode = PHI` >> simp[subst_operands_map_def]
  >- (drule_all pin_phi_not_key >> strip_tac >> gvs[subst_op_map_def, FLOOKUP_DEF]) >>
  simp[MEM_MAP] >> metis_tac[]
QED

Triviality pin_kept_root_inst:
  MEM i (fn_insts fn) /\
  (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM) ==>
  MEM (subst_operands_map (assign_elim_copies fn) i)
      (fn_insts (assign_elim_pin_function fn))
Proof
  strip_tac >> simp[pin_inst_members] >> qexists_tac `i` >>
  simp[is_forwardable_assign_def]
QED

Triviality pin_inst_nondomain:
  ssa_form fn /\ MEM i (fn_insts fn) /\
  ~is_forwardable_assign (phi_used_vars fn) i /\ MEM v i.inst_outputs ==>
  v NOTIN FDOM (assign_elim_copy fn)
Proof
  simp[pin_copy_domain] >> metis_tac[ssa_unique_output]
QED

Triviality pin_root_transport:
  ssa_form fn /\ v IN ptr_roots P fn ==>
  v NOTIN FDOM (assign_elim_copy fn) /\
  v IN ptr_roots P (assign_elim_pin_function fn)
Proof
  simp[ptr_roots_def, alloca_roots_def] >> strip_tac >>
  `v NOTIN FDOM (assign_elim_copy fn)` by
    (irule pin_inst_nondomain >> simp[] >> qexists_tac `inst` >>
     simp[is_forwardable_assign_def] >> metis_tac[inst_output_member]) >>
  simp[] >>
  `MEM (subst_operands_map (assign_elim_copies fn) inst)
       (fn_insts (assign_elim_pin_function fn))` by
    (irule pin_kept_root_inst >> simp[]) >>
  `(assign_elim_pin_function fn).fn_name = fn.fn_name` by
    simp[assign_elim_pin_function_def, function_map_transform_def] >>
  `inst_output (subst_operands_map (assign_elim_copies fn) inst) =
   inst_output inst` by fs[subst_operands_map_def, inst_output_def]
  >| [DISJ1_TAC >> DISJ1_TAC >>
      qexists_tac `subst_operands_map (assign_elim_copies fn) inst` >>
      simp[subst_operands_map_def],
      DISJ1_TAC >> DISJ2_TAC >>
      qexists_tac `subst_operands_map (assign_elim_copies fn) inst` >>
      simp[subst_operands_map_def],
      DISJ2_TAC >>
      qexistsl_tac [`subst_operands_map (assign_elim_copies fn) inst`, `idx`] >>
      simp[subst_operands_map_def, subst_op_map_def]]
QED

Triviality pin_pointer_terminal:
  fn_inst_wf fn /\ ssa_form fn /\ v IN fn_pv P fn ==>
  ?k w. assign_elim_resolve (assign_elim_copy fn) k (Var v) = Var w /\
        w NOTIN FDOM (assign_elim_copy fn) /\
        w IN fn_pv P (assign_elim_pin_function fn)
Proof
  strip_tac >>
  qabbrev_tac `good = {v | ?k w.
    assign_elim_resolve (assign_elim_copy fn) k (Var v) = Var w /\
    w NOTIN FDOM (assign_elim_copy fn) /\
    w IN fn_pv P (assign_elim_pin_function fn)}` >>
  `fn_pv P fn SUBSET good` suffices_by
    (simp[SUBSET_DEF, Abbr `good`] >> metis_tac[]) >>
  simp[fn_pv_def] >> irule mssa_derived_least >>
  simp[mssa_ptr_roots_finite, SUBSET_DEF, Abbr `good`] >>
  reverse conj_tac
  >- (rpt strip_tac >> drule_all pin_root_transport >> strip_tac >>
      rename1 `r IN ptr_roots P fn` >>
      qexistsl_tac [`0`, `r`] >>
      simp[assign_elim_resolve_def, fn_pv_def, mssa_derived_initial,
           mssa_ptr_roots_finite]) >>
  rpt strip_tac >> rename1 `MEM dst inst.inst_outputs` >>
  Cases_on `is_forwardable_assign (phi_used_vars fn) inst`
  >- (drule (iffLR pin_forwardable_shape) >> strip_tac >> gvs[] >>
      drule_all pin_copy_lookup >> strip_tac >>
      qexistsl_tac [`SUC k`, `w`] >> simp[assign_elim_resolve_def]) >>
  drule_all pin_inst_nondomain >> strip_tac >>
  qexistsl_tac [`0`, `dst`] >> simp[assign_elim_resolve_def] >>
  `subst_op_map (assign_elim_copies fn) (Var u) = Var w` by
    (irule pin_terminal_subst >> simp[] >> metis_tac[]) >>
  drule_all pin_kept_operand >> strip_tac >>
  fs[fn_pv_def] >> irule mssa_derived_closed >>
  goal_assum (drule_at Any) >> simp[]
QED

Triviality pin_pointer_subst_terminal:
  fn_inst_wf fn /\ ssa_form fn /\ v IN fn_pv P fn ==>
  ?w. subst_op_map (assign_elim_copies fn) (Var v) = Var w /\
      w NOTIN FDOM (assign_elim_copy fn) /\
      w IN fn_pv P (assign_elim_pin_function fn)
Proof
  strip_tac >> drule_all pin_pointer_terminal >> strip_tac >>
  qexists_tac `w` >> simp[] >> irule pin_terminal_subst >> metis_tac[]
QED

Triviality pin_raw_copy_class_roots:
  FINITE roots /\ ssa_form fn /\ roots SUBSET ptr_roots P fn /\
  FLOOKUP (assign_elim_copy fn) d = SOME op ==>
  (d IN pointer_derived_vars fn roots <=>
   ?u. op = Var u /\ u IN pointer_derived_vars fn roots)
Proof
  strip_tac >> drule pin_copy_origin >> strip_tac >>
  `d NOTIN ptr_roots P fn` by
    (strip_tac >> drule_all pin_root_transport >>
     simp[FLOOKUP_DEF] >> gvs[FLOOKUP_DEF]) >>
  `d NOTIN roots` by metis_tac[SUBSET_DEF] >>
  drule (iffLR pin_forwardable_shape) >> strip_tac >> gvs[] >>
  eq_tac >> strip_tac
  >- (mp_tac (Q.INST [`v` |-> `d`, `inst` |-> `i`] mssa_derived_definition) >>
      simp[] >> metis_tac[]) >>
  irule mssa_derived_closed >> qexistsl_tac [`i`, `u`] >>
  simp[is_pointer_preserving_op_def]
QED

Triviality pin_subst_class_roots:
  FINITE roots /\ ssa_form fn /\ roots SUBSET ptr_roots P fn ==>
  ((?v. subst_op_map (assign_elim_copies fn) op = Var v /\
        v IN pointer_derived_vars fn roots)
   <=> (?v. op = Var v /\ v IN pointer_derived_vars fn roots))
Proof
  strip_tac >> simp[pin_subst_resolve] >>
  `!n op. ((?v. assign_elim_resolve (assign_elim_copy fn) n op = Var v /\
                 v IN pointer_derived_vars fn roots)
      <=> (?v. op = Var v /\ v IN pointer_derived_vars fn roots))` suffices_by
    simp[] >>
  Induct >> simp[assign_elim_resolve_def] >>
  Cases >> simp[assign_elim_resolve_def] >>
  CASE_TAC >> simp[] >> metis_tac[pin_raw_copy_class_roots]
QED

Triviality pin_subst_class:
  ssa_form fn ==>
  ((?v. subst_op_map (assign_elim_copies fn) op = Var v /\ v IN fn_pv P fn)
   <=> (?v. op = Var v /\ v IN fn_pv P fn))
Proof
  simp[fn_pv_def] >> strip_tac >>
  mp_tac (Q.INST [`roots` |-> `ptr_roots P fn`] pin_subst_class_roots) >>
  simp[mssa_ptr_roots_finite] >> disch_then irule >>
  qexists_tac `P` >> simp[]
QED

Triviality pin_no_elim_observed:
  fn_inst_wf fn /\ ssa_form fn /\ w IN fn_pv P fn /\
  w IN fn_obs (assign_elim_pin_function fn) ==>
  w NOTIN FDOM (assign_elim_copy fn)
Proof
  strip_tac >>
  `(?j. MEM j (fn_insts (assign_elim_pin_function fn)) /\
        MEM (Var w) j.inst_operands) \/
   (?j. MEM j (fn_insts (assign_elim_pin_function fn)) /\
        j.inst_opcode = DALLOCA /\ MEM w j.inst_outputs)` by
    (qpat_x_assum `w IN fn_obs _` mp_tac >>
     simp[IN_DEF, Once fn_obs_cases] >> metis_tac[]) >>
  CCONTR_TAC >> gvs[] >>
  drule pin_inst_fields >> strip_tac >>
  gvs[MEM_MAP]
  >- metis_tac[pin_phi_not_key]
  >- (rename1 `Var w = subst_op_map _ op` >>
      `?u. op = Var u /\ u IN fn_pv P fn` by
        (mp_tac (Q.INST [`op` |-> `op`] pin_subst_class) >>
         simp[] >> disch_then (irule o iffLR) >> qexists_tac `w` >> simp[]) >>
      pop_assum strip_assume_tac >> gvs[] >>
      drule_all pin_pointer_subst_terminal >> strip_tac >> gvs[]) >>
  metis_tac[pin_inst_nondomain]
QED

Theorem assign_elim_pin_obs_reverse[local]:
  fn_inst_wf fn /\ ssa_form fn /\ v IN fn_pv P fn /\
  v IN fn_obs (assign_elim_pin_function fn) ==>
  v IN fn_pv P (assign_elim_pin_function fn)
Proof
  strip_tac >>
  drule_all pin_no_elim_observed >> strip_tac >>
  drule_all pin_pointer_subst_terminal >> strip_tac >>
  gvs[subst_op_map_def, FLOOKUP_DEF]
QED

Triviality pin_roots_subset:
  fn_inst_wf fn ==>
  ptr_roots P (assign_elim_pin_function fn) SUBSET ptr_roots P fn
Proof
  strip_tac >> simp[ptr_roots_def, alloca_roots_def, SUBSET_DEF] >>
  rpt strip_tac >> drule pin_inst_fields >> strip_tac >> gvs[] >>
  `inst_output i = SOME x` by fs[inst_output_def] >>
  `(assign_elim_pin_function fn).fn_name = fn.fn_name` by
    simp[assign_elim_pin_function_def, function_map_transform_def] >>
  `i.inst_opcode = PARAM ==> i.inst_operands = [Lit idx]` by
    (strip_tac >>
     `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def] >>
     strip_tac >> gvs[subst_op_map_def]) >>
  metis_tac[]
QED

Triviality pin_alloca_roots_subset:
  alloca_roots (assign_elim_pin_function fn) SUBSET alloca_roots fn
Proof
  simp[alloca_roots_def, SUBSET_DEF] >> rpt strip_tac >>
  drule pin_inst_fields >> strip_tac >> gvs[] >>
  `inst_output i = SOME x` by fs[inst_output_def] >>
  metis_tac[]
QED

Triviality pin_alloca_roots_eq:
  alloca_roots (assign_elim_pin_function fn) = alloca_roots fn
Proof
  irule SUBSET_ANTISYM >> simp[pin_alloca_roots_subset] >>
  simp[alloca_roots_def, SUBSET_DEF] >> rpt strip_tac >>
  qexists_tac `subst_operands_map (assign_elim_copies fn) inst` >>
  conj_tac >- (irule pin_kept_root_inst >> simp[]) >>
  fs[subst_operands_map_def, inst_output_def]
QED

Triviality pin_derived_subset:
  ssa_form fn /\ FINITE roots' /\ FINITE roots /\
  roots' SUBSET roots /\ roots SUBSET ptr_roots P fn ==>
  pointer_derived_vars (assign_elim_pin_function fn) roots' SUBSET
  pointer_derived_vars fn roots
Proof
  strip_tac >> irule mssa_derived_least >> simp[] >>
  reverse conj_tac
  >- metis_tac[SUBSET_DEF, mssa_derived_initial] >>
  rpt strip_tac >> drule pin_inst_fields >> strip_tac >> gvs[]
  >- metis_tac[mssa_derived_closed] >>
  fs[MEM_MAP] >> rename1 `Var u = subst_op_map _ op` >>
  `?w. op = Var w /\ w IN pointer_derived_vars fn roots` by
    (mp_tac (Q.INST [`op` |-> `op`] pin_subst_class_roots) >>
     simp[] >> disch_then (irule o iffLR) >> qexists_tac `u` >> simp[]) >>
  metis_tac[mssa_derived_closed]
QED

Theorem assign_elim_pin_pointer_subset[local]:
  fn_inst_wf fn /\ ssa_form fn ==>
  fn_pv P (assign_elim_pin_function fn) SUBSET fn_pv P fn
Proof
  simp[fn_pv_def] >> strip_tac >> irule pin_derived_subset >>
  simp[mssa_ptr_roots_finite, pin_roots_subset] >> qexists_tac `P` >> simp[]
QED

Triviality pin_agreement:
  fn_inst_wf fn /\ ssa_form fn ==>
  pv_obs_agree P fn (assign_elim_pin_function fn)
Proof
  simp[pv_obs_agree_def] >>
  metis_tac[assign_elim_pin_pointer_subset, SUBSET_DEF, assign_elim_pin_obs_reverse]
QED

Triviality pin_phi_same:
  MEM j (fn_insts (assign_elim_pin_function fn)) /\ j.inst_opcode = PHI <=>
  MEM j (fn_insts fn) /\ j.inst_opcode = PHI
Proof
  eq_tac >> rpt strip_tac
  >- (drule pin_inst_fields >> strip_tac >> gvs[]) >>
  simp[pin_inst_members] >> qexists_tac `j` >> simp[is_forwardable_assign_def]
QED

Triviality pin_phi_used_vars:
  phi_used_vars (assign_elim_pin_function fn) = phi_used_vars fn
Proof
  `!fn. phi_used_vars fn =
     {x | ?i. MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
              MEM x (phi_value_vars i.inst_operands)}` by
    (simp[phi_used_vars_def, fn_insts_def, MEM_fn_insts_blocks_iff,
          EXTENSION, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     rpt gen_tac >> eq_tac >> rpt strip_tac
     >- (Cases_on `inst.inst_opcode = PHI` >> gvs[] >> metis_tac[]) >>
     metis_tac[]) >>
  simp[EXTENSION] >> metis_tac[pin_phi_same]
QED

Triviality pin_phi_var_fixed:
  u IN phi_used_vars fn ==>
  subst_op_map (assign_elim_copies fn) (Var u) = Var u
Proof
  strip_tac >> `u NOTIN FDOM (assign_elim_copy fn)` by metis_tac[assign_elim_copy_not_phi_used] >>
  simp[subst_op_map_def, FLOOKUP_DEF]
QED

Triviality pin_forwardable_after_subst:
  is_forwardable_assign (phi_used_vars fn)
    (subst_operands_map (assign_elim_copies fn) i) ==>
  is_forwardable_assign (phi_used_vars fn) i
Proof
  simp[pin_forwardable_shape, subst_operands_map_def, MAP_EQ_CONS, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> metis_tac[pin_phi_var_fixed]
QED

Theorem assign_elim_pin_assigns_protected[local]:
  ptr_assigns_protected P (assign_elim_pin_function fn)
Proof
  simp[ptr_assigns_protected_def, pin_phi_used_vars] >>
  rpt strip_tac >>
  drule (iffLR pin_inst_members) >> strip_tac >>
  gvs[subst_operands_map_def, AllCaseEqs()] >>
  metis_tac[pin_forwardable_after_subst, subst_operands_map_def]
QED

Triviality pin_resolve_obs:
  !n u v. u IN fn_obs fn /\
    assign_elim_resolve (assign_elim_copy fn) n (Var u) = Var v ==>
    v IN fn_obs fn
Proof
  Induct >> simp[assign_elim_resolve_def] >> rpt gen_tac >>
  Cases_on `FLOOKUP (assign_elim_copy fn) u` >> simp[]
  >- (strip_tac >> gvs[]) >>
  rename1 `FLOOKUP _ u = SOME op` >>
  `(!c. assign_elim_resolve (assign_elim_copy fn) n (Lit c) = Lit c) /\
   (!l. assign_elim_resolve (assign_elim_copy fn) n (Label l) = Label l)` by
    (Cases_on `n` >> simp[assign_elim_resolve_def]) >>
  Cases_on `op` >> simp[] >> rpt strip_tac >>
  drule pin_copy_origin >> strip_tac >>
  `?src. FLOOKUP (assign_elim_copy fn) u = SOME (Var src) /\
         src IN fn_obs fn` by metis_tac[fn_obs_output_operand, MEM] >>
  metis_tac[optionTheory.SOME_11]
QED

Triviality pin_subst_obs:
  subst_op_map (assign_elim_copies fn) op = Var v /\
  (!u. op = Var u ==> u IN fn_obs fn) ==>
  v IN fn_obs fn
Proof
  Cases_on `op` >- simp[subst_op_map_def]
  >- (simp[pin_subst_resolve] >> metis_tac[pin_resolve_obs]) >>
  simp[subst_op_map_def]
QED

Triviality pin_obs_subset:
  fn_obs (assign_elim_pin_function fn) SUBSET fn_obs fn
Proof
  `!out v. fn_obs out v ==>
    !fn. out = assign_elim_pin_function fn ==> v IN fn_obs fn` suffices_by
    (simp[SUBSET_DEF, IN_DEF] >> metis_tac[]) >>
  ho_match_mp_tac fn_obs_ind >> rpt strip_tac >> gvs[] >>
  drule pin_inst_fields >> strip_tac >> gvs[MEM_MAP]
  >- (rename1 `Var v = subst_op_map _ src` >>
      irule pin_subst_obs >> qexists_tac `src` >> simp[] >>
      simp[IN_DEF] >> metis_tac[fn_obs_rules])
  >- (simp[IN_DEF] >> metis_tac[fn_obs_rules])
  >- (qpat_x_assum `!func. _` (qspec_then `fn` mp_tac) >> simp[] >>
      strip_tac >> rename1 `Var v = subst_op_map _ src` >>
      irule pin_subst_obs >> qexists_tac `src` >> simp[] >>
      metis_tac[fn_obs_output_operand]) >>
  qpat_x_assum `!func. _` (qspec_then `fn` mp_tac) >> simp[] >>
  strip_tac >> metis_tac[fn_obs_output_operand, IN_DEF]
QED

Triviality pin_phi_ptr:
  fn_inst_wf fn /\ ssa_form fn /\ phi_ptr_ok P fn ==>
  phi_ptr_ok P (assign_elim_pin_function fn)
Proof
  strip_tac >> drule_all pin_agreement >> strip_tac >>
  drule_all assign_elim_pin_pointer_subset >> strip_tac >>
  simp[phi_ptr_ok_def] >> rpt gen_tac >> strip_tac >>
  `MEM inst (fn_insts (assign_elim_pin_function fn))` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `?ib. MEM ib fn.fn_blocks /\ MEM inst ib.bb_instructions` by
    metis_tac[pin_phi_same, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  qpat_x_assum `phi_ptr_ok P fn`
    (mp_tac o Q.SPECL [`ib`,`inst`] o REWRITE_RULE [phi_ptr_ok_def]) >>
  impl_tac >- metis_tac[SUBSET_DEF] >>
  strip_tac >> simp[] >> rpt strip_tac >>
  fs[pv_obs_agree_def] >>
  metis_tac[pin_obs_subset, SUBSET_DEF, fn_obs_output_operand]
QED

Triviality pin_address_maps:
  inst_wf i ==>
  OPTION_MAP (\ops. ops.iao_ofst)
    (mem_write_ops (i with inst_operands := MAP f i.inst_operands)) =
  OPTION_MAP (\ops. f ops.iao_ofst) (mem_write_ops i) /\
  OPTION_MAP (\ops. ops.iao_ofst)
    (mem_read_ops (i with inst_operands := MAP f i.inst_operands)) =
  OPTION_MAP (\ops. f ops.iao_ofst) (mem_read_ops i)
Proof
  Cases_on `i.inst_opcode` >> simp[mem_write_ops_def, mem_read_ops_def] >>
  rw[inst_wf_def, LENGTH_EQ_NUM_compute] >> gvs[GSYM MAP_REVERSE] >>
  simp[REVERSE_APPEND] >> Cases_on `REVERSE l1` >> simp[]
QED

Triviality pin_addr_only_count:
  ptr_addr_only v i <=>
  (LENGTH (FILTER ($= (Var v)) i.inst_operands) = 1 /\
   (OPTION_MAP (\ops. ops.iao_ofst) (mem_write_ops i) = SOME (Var v) \/
    OPTION_MAP (\ops. ops.iao_ofst) (mem_read_ops i) = SOME (Var v))) \/
  (LENGTH (FILTER ($= (Var v)) i.inst_operands) = 2 /\
   OPTION_MAP (\ops. ops.iao_ofst) (mem_write_ops i) = SOME (Var v) /\
   OPTION_MAP (\ops. ops.iao_ofst) (mem_read_ops i) = SOME (Var v))
Proof
  simp[ptr_addr_only_def, LENGTH_EQ_NUM_compute, AllCaseEqs()] >>
  `!xs. (?a. FILTER ($= (Var v)) xs = [a]) <=>
         FILTER ($= (Var v)) xs = [Var v]` by
    (strip_tac >> eq_tac >> strip_tac
     >- (`MEM a (FILTER ($= (Var v)) xs)` by simp[] >> gvs[MEM_FILTER]) >>
     metis_tac[]) >>
  metis_tac[]
QED

Triviality pin_filter_count_one:
  q a /\ (!b. MEM b xs /\ q b ==> b = a) ==>
  FILTER q xs = FILTER ($= a) xs
Proof
  strip_tac >> simp[FILTER_EQ] >> metis_tac[]
QED

Triviality pin_filter_count_two:
  a <> b /\ q a /\ q b /\ (!c. MEM c xs /\ q c ==> c = a \/ c = b) ==>
  LENGTH (FILTER q xs) =
    LENGTH (FILTER ($= a) xs) + LENGTH (FILTER ($= b) xs)
Proof
  strip_tac >> Induct_on `xs` >> simp[] >>
  gen_tac >> strip_tac >>
  Cases_on `h = a` >> Cases_on `h = b` >> gvs[] >>
  Cases_on `q h` >> gvs[] >> metis_tac[]
QED

Triviality pin_addr_count_forward:
  MEM a xs /\ q a /\
  (!c. MEM c xs /\ q c ==>
    (LENGTH (FILTER ($= c) xs) = 1 /\ (w = SOME c \/ r = SOME c)) \/
    (LENGTH (FILTER ($= c) xs) = 2 /\ w = SOME c /\ r = SOME c)) ==>
  (LENGTH (FILTER q xs) = 1 /\
    ((?c. w = SOME c /\ q c) \/ (?c. r = SOME c /\ q c))) \/
  (LENGTH (FILTER q xs) = 2 /\
    (?c. w = SOME c /\ q c) /\ (?c. r = SOME c /\ q c))
Proof
  strip_tac >>
  Cases_on `?b. MEM b xs /\ q b /\ b <> a`
  >- (gvs[] >>
      `(w = SOME a /\ r = SOME b) \/ (w = SOME b /\ r = SOME a)` by
        (qpat_x_assum `!c. _` (fn th =>
           qspec_then `a` mp_tac th >> qspec_then `b` mp_tac th) >>
         simp[] >> metis_tac[optionTheory.SOME_11]) >>
      `!c. MEM c xs /\ q c ==> c = a \/ c = b` by metis_tac[optionTheory.SOME_11] >>
      `LENGTH (FILTER q xs) =
       LENGTH (FILTER ($= a) xs) + LENGTH (FILTER ($= b) xs)` by
        metis_tac[pin_filter_count_two] >>
      `LENGTH (FILTER ($= a) xs) = 1 /\ LENGTH (FILTER ($= b) xs) = 1` by
        metis_tac[optionTheory.SOME_11] >>
      fs[] >> metis_tac[]) >>
  `FILTER q xs = FILTER ($= a) xs` by
    (irule pin_filter_count_one >> gvs[] >> metis_tac[]) >>
  first_x_assum (qspec_then `a` mp_tac) >> simp[] >> metis_tac[]
QED

Triviality pin_filter_map_count:
  LENGTH (FILTER p (MAP f xs)) = LENGTH (FILTER (p o f) xs)
Proof
  Induct_on `xs` >> simp[] >> gen_tac >> CASE_TAC >> simp[]
QED

Triviality pin_addr_only_forward:
  inst_wf i /\ MEM (Var v) (MAP f i.inst_operands) /\
  (!op. MEM op i.inst_operands /\ f op = Var v ==>
        ?u. op = Var u /\ ptr_addr_only u i) ==>
  ptr_addr_only v (i with inst_operands := MAP f i.inst_operands)
Proof
  strip_tac >>
  drule pin_address_maps >> disch_then (qspec_then `f` strip_assume_tac) >>
  qabbrev_tac `w = OPTION_MAP (\ops. ops.iao_ofst) (mem_write_ops i)` >>
  qabbrev_tac `r = OPTION_MAP (\ops. ops.iao_ofst) (mem_read_ops i)` >>
  `?a. MEM a i.inst_operands /\ f a = Var v` by
    (qpat_x_assum `MEM _ (MAP _ _)` mp_tac >> simp[MEM_MAP] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`q` |-> `\op:operand. Var v = f op`, `a` |-> `a`,
     `xs` |-> `i.inst_operands`, `w` |-> `w`, `r` |-> `r`]
     (INST_TYPE [alpha |-> Type `:operand`] pin_addr_count_forward)) >>
  simp[] >> impl_tac
  >- (rpt strip_tac >> qpat_x_assum `!op. _` (qspec_then `c` mp_tac) >>
      simp[] >> strip_tac >> gvs[pin_addr_only_count, Abbr `w`, Abbr `r`]) >>
  simp[pin_addr_only_count, pin_filter_map_count, GSYM OPTION_MAP_COMPOSE,
       combinTheory.o_DEF] >>
  Cases_on `mem_write_ops i` >> Cases_on `mem_read_ops i` >>
  gvs[Abbr `w`, Abbr `r`, AllCaseEqs()]
QED

Triviality pin_operand_pointer_back:
  fn_inst_wf fn /\ ssa_form fn /\
  subst_op_map (assign_elim_copies fn) op = Var v /\
  v IN fn_pv P (assign_elim_pin_function fn) ==>
  ?u. op = Var u /\ u IN fn_pv P fn
Proof
  strip_tac >>
  drule_all assign_elim_pin_pointer_subset >> strip_tac >>
  mp_tac (Q.INST [`op` |-> `op`] pin_subst_class) >>
  simp[] >> disch_then (irule o iffLR) >> metis_tac[SUBSET_DEF]
QED

Triviality pin_pointer_invoke:
  fn_inst_wf fn /\ ssa_form fn /\
  ptr_use_o2_ok P (fn_pv P fn) i /\ i.inst_opcode = INVOKE ==>
  ?nm args. decode_invoke (subst_operands_map (assign_elim_copies fn) i) =
                SOME (nm,args) /\
            !k v. k < LENGTH args /\ EL k args = Var v /\
                  v IN fn_pv P (assign_elim_pin_function fn) ==> k IN P nm
Proof
  strip_tac >> fs[ptr_use_o2_ok_def] >> res_tac >>
  gvs[decode_invoke_def, AllCaseEqs(),
      subst_operands_map_def, subst_op_map_def] >>
  rpt strip_tac >> first_x_assum irule >>
  simp[EL_MAP] >> metis_tac[pin_operand_pointer_back, EL_MAP]
QED

Triviality pin_pointer_compare:
  fn_inst_wf fn /\ ssa_form fn /\
  i.inst_operands = [Var u; Var w] /\ u IN fn_pv P fn /\ w IN fn_pv P fn ==>
  ?u' w'. (subst_operands_map (assign_elim_copies fn) i).inst_operands =
             [Var u'; Var w'] /\
          u' IN fn_pv P (assign_elim_pin_function fn) /\
          w' IN fn_pv P (assign_elim_pin_function fn)
Proof
  simp[subst_operands_map_def] >>
  metis_tac[pin_pointer_subst_terminal]
QED

Triviality pin_pointer_inst_use:
  fn_inst_wf fn /\ ssa_form fn /\ MEM i (fn_insts fn) /\
  ptr_use_o2_ok P (fn_pv P fn) i ==>
  ptr_use_o2_ok P (fn_pv P (assign_elim_pin_function fn))
    (subst_operands_map (assign_elim_copies fn) i)
Proof
  strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  simp[ptr_use_o2_ok_def, subst_operands_map_def] >>
  conj_tac
  >- (strip_tac >> drule_all pin_pointer_invoke >> simp[subst_operands_map_def]) >>
  rpt strip_tac >>
  `~((i.inst_opcode = LT \/ i.inst_opcode = GT) /\
     ?u w. i.inst_operands = [Var u; Var w] /\ u IN fn_pv P fn /\ w IN fn_pv P fn)` by
    (strip_tac >> drule_all pin_pointer_compare >>
     simp[subst_operands_map_def] >> metis_tac[]) >>
  irule pin_addr_only_forward >> simp[] >>
  rpt strip_tac >> drule_all pin_operand_pointer_back >> strip_tac >> gvs[] >>
  fs[ptr_use_o2_ok_def] >> metis_tac[]
QED

Triviality pin_pointer_affine:
  fn_inst_wf fn /\ ssa_form fn /\ affine_pointer_ops fn (ptr_roots P fn) ==>
  affine_pointer_ops (assign_elim_pin_function fn)
    (ptr_roots P (assign_elim_pin_function fn))
Proof
  simp[affine_pointer_ops_def, GSYM fn_pv_def] >>
  rpt strip_tac >>
  `MEM inst (fn_insts (assign_elim_pin_function fn))` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  drule pin_inst_fields >> strip_tac >> gvs[MAP_EQ_CONS] >>
  `?ib. MEM ib fn.fn_blocks /\ MEM i ib.bb_instructions` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  pop_assum strip_assume_tac >> rename1 `i.inst_operands = [a;b]` >>
  qpat_x_assum `!bb inst op1 op2. _`
    (qspecl_then [`ib`,`i`,`a`,`b`] mp_tac) >>
  simp[] >> metis_tac[pin_operand_pointer_back]
QED

Triviality pin_pointer_write:
  fn_inst_wf fn /\ ssa_form fn /\ o2_ptr_ok P fn /\
  MEM j (fn_insts (assign_elim_pin_function fn)) /\
  mem_write_ops j = SOME ops /\ ops.iao_ofst = Var v ==>
  ~(v IN pointer_derived_vars (assign_elim_pin_function fn)
          (alloca_roots (assign_elim_pin_function fn)) /\
    v IN pointer_derived_vars (assign_elim_pin_function fn)
          (ptr_roots P (assign_elim_pin_function fn) DIFF
           alloca_roots (assign_elim_pin_function fn)))
Proof
  strip_tac >>
  `alloca_roots fn SUBSET ptr_roots P fn` by simp[ptr_roots_def, SUBSET_DEF] >>
  `ptr_roots P fn DIFF alloca_roots fn SUBSET ptr_roots P fn` by simp[SUBSET_DEF] >>
  `FINITE (alloca_roots fn) /\ FINITE (ptr_roots P fn DIFF alloca_roots fn)` by
    simp[pointerConfinedPropsTheory.FINITE_alloca_roots, mssa_nonalloca_roots_finite] >>
  `pointer_derived_vars (assign_elim_pin_function fn)
       (alloca_roots (assign_elim_pin_function fn)) SUBSET
     pointer_derived_vars fn (alloca_roots fn)` by
    (simp[pin_alloca_roots_eq] >> irule pin_derived_subset >> simp[] >>
     qexists_tac `P` >> simp[]) >>
  `pointer_derived_vars (assign_elim_pin_function fn)
      (ptr_roots P (assign_elim_pin_function fn) DIFF
       alloca_roots (assign_elim_pin_function fn)) SUBSET
    pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)` by
    (irule pin_derived_subset >> simp[mssa_nonalloca_roots_finite] >>
     conj_tac >- (qexists_tac `P` >> simp[]) >>
     simp[pin_alloca_roots_eq, SUBSET_DEF] >>
     metis_tac[pin_roots_subset, SUBSET_DEF]) >>
  drule (iffLR pin_inst_members) >> strip_tac >> gvs[AllCaseEqs()]
  >- fs[mem_write_ops_def] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  drule pin_address_maps >>
  disch_then (qspec_then `subst_op_map (assign_elim_copies fn)` mp_tac) >>
  simp[GSYM subst_operands_map_def] >> Cases_on `mem_write_ops i` >>
  gvs[] >> strip_tac >>
  rename1 `mem_write_ops i = SOME old` >>
  CCONTR_TAC >> gvs[] >>
  `v IN pointer_derived_vars fn (alloca_roots fn) /\
   v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)` by
     metis_tac[SUBSET_DEF] >>
  `?u. old.iao_ofst = Var u /\
       u IN pointer_derived_vars fn (alloca_roots fn) /\
       u IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)` by
    (mp_tac (Q.INST [`op` |-> `old.iao_ofst`, `roots` |-> `alloca_roots fn`]
             pin_subst_class_roots) >>
     mp_tac (Q.INST [`op` |-> `old.iao_ofst`,
       `roots` |-> `ptr_roots P fn DIFF alloca_roots fn`] pin_subst_class_roots) >>
     simp[] >> disch_then (assume_tac o iffLR) >>
     disch_then (assume_tac o iffLR) >>
     `?u. old.iao_ofst = Var u /\
          u IN pointer_derived_vars fn (alloca_roots fn)` by metis_tac[] >>
     `?u. old.iao_ofst = Var u /\
          u IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)` by
       metis_tac[] >>
     pop_assum strip_assume_tac >> pop_assum strip_assume_tac >> gvs[]) >>
  qpat_x_assum `o2_ptr_ok P fn` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  metis_tac[]
QED

Triviality pin_inst_list:
  fn_insts (assign_elim_pin_function fn) =
  FLAT (MAP (assign_elim_pin_inst (phi_used_vars fn) (assign_elim_copies fn))
            (fn_insts fn))
Proof
  simp[assign_elim_pin_function_def, function_map_transform_def, fn_insts_def] >>
  `!bs f. fn_insts_blocks
    (MAP (\bb. bb with bb_instructions := FLAT (MAP f bb.bb_instructions)) bs) =
    FLAT (MAP f (fn_insts_blocks bs))` suffices_by simp[] >>
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND]
QED

Triviality pin_ssa_form:
  ssa_form fn ==> ssa_form (assign_elim_pin_function fn)
Proof
  simp[ssa_form_def, pin_inst_list] >>
  `!is pv m.
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) is)) ==>
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs)
                            (FLAT (MAP (assign_elim_pin_inst pv m) is))))`
     suffices_by simp[] >>
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `is_forwardable_assign pv h` >> Cases_on `h.inst_opcode = PHI` >>
  simp[assign_elim_pin_inst_def, MAP_APPEND, FLAT_APPEND,
       subst_operands_map_def, ALL_DISTINCT_APPEND] >>
  rpt strip_tac >> gvs[] >>
  fs[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rename1 `MEM target (assign_elim_pin_inst _ _ source)` >>
  Cases_on `is_forwardable_assign pv source` >> Cases_on `source.inst_opcode = PHI` >>
  gvs[assign_elim_pin_inst_def, subst_operands_map_def] >> metis_tac[]
QED

Triviality pin_pre_fmp_origin:
  pre_fmp_syntax_ok fn /\ MEM i (fn_insts fn) /\ ~pre_fmp_opcode i.inst_opcode ==>
  i.inst_opcode = SETFMP /\ i.inst_outputs = [] /\ ?v a.
      i.inst_operands = [Var v] /\ MEM a (fn_insts fn) /\
      a.inst_opcode = DALLOCA /\ a.inst_outputs = [v]
Proof
  rw[pre_fmp_syntax_ok_def, EVERY_MEM] >>
  first_x_assum drule >> simp[] >>
  rpt (CASE_TAC >> gvs[]) >>
  rename1 `FILTER _ _ = [allocation]` >>
  qpat_x_assum `FILTER _ _ = [_]` (mp_tac o AP_TERM (Term `MEM (allocation:instruction)`)) >>
  simp[MEM_FILTER] >> metis_tac[]
QED

Triviality pin_pre_fmp:
  ssa_form fn /\ pre_fmp_syntax_ok fn ==>
  pre_fmp_syntax_ok (assign_elim_pin_function fn)
Proof
  strip_tac >> drule pin_ssa_form >> strip_tac >>
  simp[pre_fmp_syntax_ok_def, EVERY_MEM] >> rpt strip_tac >>
  drule (iffLR pin_inst_members) >> strip_tac >> gvs[AllCaseEqs()]
  >- simp[pre_fmp_opcode_def] >>
  simp[subst_operands_map_def] >>
  Cases_on `pre_fmp_opcode i.inst_opcode` >> simp[] >>
  drule_all pin_pre_fmp_origin >> strip_tac >>
  `v NOTIN FDOM (assign_elim_copy fn)` by
    (irule pin_inst_nondomain >> simp[] >> qexists_tac `a` >>
     simp[is_forwardable_assign_def]) >>
  gvs[subst_op_map_def, FLOOKUP_DEF] >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs)
      (fn_insts (assign_elim_pin_function fn))) <= 1` by
    (irule ssa_outputs_single_def >> fs[ssa_form_def]) >>
  `MEM (subst_operands_map (assign_elim_copies fn) a)
        (fn_insts (assign_elim_pin_function fn))` by
     (irule pin_kept_root_inst >> simp[]) >>
  `MEM (subst_operands_map (assign_elim_copies fn) a)
       (FILTER (\i. MEM v i.inst_outputs) (fn_insts (assign_elim_pin_function fn)))` by
     simp[MEM_FILTER, subst_operands_map_def] >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts (assign_elim_pin_function fn))` >>
  gvs[subst_operands_map_def, LENGTH_EQ_NUM_compute] >> Cases_on `t` >> gvs[]
QED

Triviality pin_o2_point:
  fn_inst_wf fn /\ ssa_form fn /\ o2_ptr_ok P fn /\
  MEM j (fn_insts (assign_elim_pin_function fn)) ==>
  j.inst_opcode <> BUMP /\
  ((j.inst_opcode = SETFMP /\ pre_fmp_syntax_ok (assign_elim_pin_function fn)) \/
   j.inst_opcode <> MEMTOP /\ j.inst_opcode <> DRET /\
   j.inst_opcode <> GETFMP /\ j.inst_opcode <> SETFMP /\
   j.inst_opcode <> RETFMP /\ j.inst_opcode <> FMP_PARAM /\
   ((j.inst_opcode = ISTORE \/ j.inst_opcode = ILOAD) ==>
    !v. MEM (Var v) j.inst_operands ==> v NOTIN fn_pv P (assign_elim_pin_function fn)) /\
   ptr_use_o2_ok P (fn_pv P (assign_elim_pin_function fn)) j)
Proof
  strip_tac >> drule (iffLR pin_inst_members) >> strip_tac >>
  qpat_x_assum `o2_ptr_ok P fn` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `i` mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >> gvs[]
  >- (simp[subst_operands_map_def] >> metis_tac[pin_pre_fmp])
  >- simp[ptr_use_o2_ok_def, is_pointer_preserving_op_def] >>
  simp[subst_operands_map_def] >> conj_tac
  >- (rpt strip_tac >> gvs[MEM_MAP] >>
      rename1 `Var v = subst_op_map _ src` >>
      `?u. src = Var u /\ u IN fn_pv P fn` by
        metis_tac[pin_operand_pointer_back] >>
      metis_tac[]) >>
  mp_tac (Q.INST [`i` |-> `i`] pin_pointer_inst_use) >>
  simp[subst_operands_map_def]
QED

Triviality pin_o2:
  fn_inst_wf fn /\ ssa_form fn /\ o2_ptr_ok P fn ==>
  o2_ptr_ok P (assign_elim_pin_function fn)
Proof
  strip_tac >>
  `(assign_elim_pin_function fn).fn_forced_alloc_positions = FEMPTY` by
    fs[o2_ptr_ok_def, assign_elim_pin_function_def, function_map_transform_def] >>
  simp[o2_ptr_ok_def] >>
  rpt conj_tac
  >- (gen_tac >> strip_tac >> irule pin_o2_point >> simp[])
  >- (irule pin_pointer_affine >> fs[o2_ptr_ok_def])
  >- (irule pin_phi_ptr >> fs[o2_ptr_ok_def]) >>
  rpt gen_tac >> strip_tac >> drule_all pin_pointer_write >> simp[]
QED

Theorem assign_elim_pin_pointer_conjuncts[local]:
  fn_inst_wf fn /\ ssa_form fn /\ o2_ptr_ok P fn ==>
  o2_ptr_ok P (assign_elim_pin_function fn) /\
  pv_obs_agree P fn (assign_elim_pin_function fn) /\
  ptr_assigns_protected P (assign_elim_pin_function fn)
Proof
  simp[pin_o2, pin_agreement, assign_elim_pin_assigns_protected]
QED

Theorem assign_elim_pin_ptr_carry:
  wf_function fn /\ fn_inst_wf fn /\ ssa_weak fn /\ o2_ptr_ok P fn /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) ==>
  o2_ptr_ok P (assign_elim_pin_function fn) /\
  pv_obs_agree P fn (assign_elim_pin_function fn) /\
  ptr_assigns_protected P (assign_elim_pin_function fn) /\
  ssa_weak (assign_elim_pin_function fn)
Proof
  strip_tac >>
  `ssa_form fn` by fs[ssa_weak_def] >>
  drule_all assign_elim_pin_pointer_conjuncts >> strip_tac >>
  metis_tac[assign_elim_pin_preserves_ssa_weak, assign_elim_pin_shape_o2_label_safe]
QED
