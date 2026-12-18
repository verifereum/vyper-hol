(*
 * Block structure preservation for the supply-threaded MemMerge phases.
 *)

Theory mmSupplyWfProofs
Ancestors
  passSharedList mmSupplySsaProofs mmWfProofs mmTransform mmTransformSupply irSupply venomFnScheduleRunner venomWf venomInst
  mmScan mmDfgProofs mmLocalPrefix sorting list rich_list arithmetic
  venomFnInstsProofs dfgAnalysisProps venomInstIdsProps

(* Every input instruction becomes a list holding exactly one instruction
   with its own id (kept, NOP'd, or rewritten in place), plus at most one
   inserted instruction (the load in front of a downsized 32-byte copy, the
   calldatasize in front of a memzero calldatacopy) whose id comes from
   fresh_inst_id. ir_supply_covers_fn bounds the input's ids below
   irs_next_inst, which fresh_inst_id hands out and increments, so ids stay
   distinct. PHIs and terminators are never in a nop set or rep map (group
   ids are scanned loads/stores/copies, plus dfg_get_def of a load's output,
   which ssa_form makes that load), and the inserted opcodes are neither, so
   bb_well_formed holds; LAST is kept, so labels and successors don't change. *)

Theorem apply_memzero_inst_supply_opcodes:
  !nops reps s i out t.
    apply_memzero_inst_supply nops reps s i = (out,t) ==>
    MAP (\j. j.inst_opcode) out =
    MAP (\j. j.inst_opcode) (apply_memzero_inst nops reps i)
Proof
  rpt gen_tac >>
  simp[apply_memzero_inst_supply_def, apply_memzero_inst_def] >>
  Cases_on `MEM i.inst_id nops` >> simp[] >>
  Cases_on `ALOOKUP reps i.inst_id` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  gvs[fresh_inst_id_def, fresh_ir_var_def, AllCaseEqs(),
      mk_calldatasize_inst_def, mk_memzero_calldatacopy_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem apply_groups_inst_supply_identity:
  !mode nops reps s i out t.
    apply_groups_inst_supply mode nops reps s i = (out,t) /\
    apply_groups_inst mode nops reps i = [i] ==> out = [i]
Proof
  rpt gen_tac >>
  simp[apply_groups_inst_supply_def, apply_groups_inst_def] >>
  Cases_on `MEM i.inst_id nops` >> simp[] >>
  Cases_on `ALOOKUP reps i.inst_id` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[]
QED

Theorem apply_memzero_inst_supply_identity:
  !nops reps s i out t.
    apply_memzero_inst_supply nops reps s i = (out,t) /\
    apply_memzero_inst nops reps i = [i] ==> out = [i]
Proof
  rpt gen_tac >>
  simp[apply_memzero_inst_supply_def, apply_memzero_inst_def] >>
  Cases_on `MEM i.inst_id nops` >> simp[] >>
  Cases_on `ALOOKUP reps i.inst_id` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[]
QED

Theorem apply_memzero_inst_supply_load_origin:
  !nops reps s i out t j mode.
    apply_memzero_inst_supply nops reps s i = (out,t) /\
    MEM j out /\ j.inst_opcode = mode_load_opcode mode ==> j = i
Proof
  rpt gen_tac >> simp[apply_memzero_inst_supply_def] >>
  Cases_on `MEM i.inst_id nops` >> simp[] >>
  Cases_on `ALOOKUP reps i.inst_id` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  gvs[fresh_inst_id_def, fresh_ir_var_def, AllCaseEqs(),
      mk_nop_from_def, mk_zero_store_inst_def, mk_memzero_calldatacopy_def] >>
  Cases_on `mode` >> simp[mode_load_opcode_def] >> rpt strip_tac >> gvs[]
QED

Theorem apply_groups_inst_supply_other_load_origin:
  !mode nops reps s i out t j other.
    apply_groups_inst_supply mode nops reps s i = (out,t) /\
    MEM j out /\ j.inst_opcode = mode_load_opcode other /\ other <> mode ==>
    j = i
Proof
  rpt gen_tac >> simp[apply_groups_inst_supply_def] >>
  Cases_on `MEM i.inst_id nops` >> simp[] >>
  Cases_on `ALOOKUP reps i.inst_id` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  gvs[fresh_inst_id_def, fresh_ir_var_def, AllCaseEqs(),
      mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
      mk_mstore_from_load_def] >>
  Cases_on `other` >>
  simp[mode_load_opcode_def, mode_copy_opcode_def] >> rpt strip_tac >> gvs[] >>
  Cases_on `mode` >> gvs[mode_load_opcode_def, mode_copy_opcode_def]
QED

Theorem apply_groups_inst_supply_phi_origin:
  !mode nops reps s i out t j.
    apply_groups_inst_supply mode nops reps s i = (out,t) /\
    MEM j out /\ j.inst_opcode = PHI ==> j = i
Proof
  rpt gen_tac >> simp[apply_groups_inst_supply_def] >>
  Cases_on `MEM i.inst_id nops` >> simp[] >>
  Cases_on `ALOOKUP reps i.inst_id` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  gvs[fresh_inst_id_def, fresh_ir_var_def, AllCaseEqs(),
      mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
      mk_mstore_from_load_def] >> rpt strip_tac >>
  gvs[mode_load_opcode_def, mode_copy_opcode_def] >>
  Cases_on `mode` >> gvs[mode_load_opcode_def, mode_copy_opcode_def]
QED

Theorem apply_memzero_inst_supply_phi_origin:
  !nops reps s i out t j.
    apply_memzero_inst_supply nops reps s i = (out,t) /\
    MEM j out /\ j.inst_opcode = PHI ==> j = i
Proof
  rpt gen_tac >> simp[apply_memzero_inst_supply_def] >>
  Cases_on `MEM i.inst_id nops` >> simp[] >>
  Cases_on `ALOOKUP reps i.inst_id` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  gvs[fresh_inst_id_def, fresh_ir_var_def, AllCaseEqs(),
      mk_nop_from_def, mk_zero_store_inst_def, mk_memzero_calldatacopy_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem mm_flat_map_supply_opcodes:
  !f g xs s ys t.
    (!u i out v. f u i = (out,v) ==>
       MAP (\j. j.inst_opcode) out = MAP (\j. j.inst_opcode) (g i)) /\
    mm_flat_map_supply f s xs = (ys,t) ==>
    MAP (\j. j.inst_opcode) ys =
      MAP (\j. j.inst_opcode) (FLAT (MAP g xs))
Proof
  gen_tac >> gen_tac >> Induct >> simp[mm_flat_map_supply_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[AllCaseEqs()] >> simp[] >> metis_tac[]
QED

Theorem mm_flat_map_supply_origin:
  !f P xs s ys t.
    (!u i out v j. f u i = (out,v) /\ MEM j out /\ P j ==> j = i) /\
    mm_flat_map_supply f s xs = (ys,t) ==>
    !j. MEM j ys /\ P j ==> MEM j xs
Proof
  gen_tac >> gen_tac >> Induct >> simp[mm_flat_map_supply_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[AllCaseEqs()] >> metis_tac[MEM_APPEND]
QED

Theorem mm_flat_map_supply_last:
  !f xs s ys t.
    (!u i out v. f u i = (out,v) ==> out <> []) /\
    (!u out v. f u (LAST xs) = (out,v) ==> out = [LAST xs]) /\
    xs <> [] /\ mm_flat_map_supply f s xs = (ys,t) ==>
    ys <> [] /\ LAST ys = LAST xs
Proof
  gen_tac >> Induct >> simp[mm_flat_map_supply_def] >>
  rpt gen_tac >> strip_tac >> gvs[AllCaseEqs()] >>
  Cases_on `xs = []`
  >- (gvs[mm_flat_map_supply_def] >> metis_tac[LAST_DEF, NOT_NIL_CONS]) >>
  gvs[LAST_DEF] >>
  qpat_x_assum `!s ys t. _ ==> ys <> [] /\ LAST ys = LAST xs`
    (qspecl_then [`s1`, `outs`, `t`] mp_tac) >>
  simp[] >> metis_tac[LAST_APPEND_NOT_NIL]
QED

Theorem bb_well_formed_opcodes:
  !bb cc.
    MAP (\i. i.inst_opcode) bb.bb_instructions =
    MAP (\i. i.inst_opcode) cc.bb_instructions ==>
    (bb_well_formed bb <=> bb_well_formed cc)
Proof
  rpt gen_tac >> strip_tac >>
  `LENGTH bb.bb_instructions = LENGTH cc.bb_instructions` by
    metis_tac[LENGTH_MAP] >>
  Cases_on `bb.bb_instructions = []`
  >- (gvs[bb_well_formed_def] >> Cases_on `cc.bb_instructions` >> gvs[]) >>
  `cc.bb_instructions <> []` by
    (Cases_on `cc.bb_instructions` >> gvs[]) >>
  `!n. n < LENGTH bb.bb_instructions ==>
    (EL n bb.bb_instructions).inst_opcode =
    (EL n cc.bb_instructions).inst_opcode` by
    (rpt strip_tac >>
     qpat_x_assum `MAP _ _ = MAP _ _`
       (mp_tac o ONCE_REWRITE_RULE [LIST_EQ_REWRITE]) >>
     simp[EL_MAP]) >>
  `LAST bb.bb_instructions = EL (PRE (LENGTH bb.bb_instructions)) bb.bb_instructions` by
    metis_tac[LAST_EL] >>
  `LAST cc.bb_instructions = EL (PRE (LENGTH cc.bb_instructions)) cc.bb_instructions` by
    metis_tac[LAST_EL] >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  simp[bb_well_formed_def] >> metis_tac[]
QED

Theorem transform_block_memzero_supply_opcodes:
  !dfg s bb cc t.
    transform_block_memzero_supply dfg s bb = (cc,t) ==>
    MAP (\i. i.inst_opcode) cc.bb_instructions =
    MAP (\i. i.inst_opcode) (transform_block_memzero dfg bb).bb_instructions
Proof
  rpt gen_tac >>
  simp[transform_block_memzero_supply_def, transform_block_memzero_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  metis_tac[mm_flat_map_supply_opcodes, apply_memzero_inst_supply_opcodes]
QED

Theorem transform_block_memzero_supply_wf:
  !dfg s bb cc t.
    ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    bb_well_formed bb /\
    transform_block_memzero_supply dfg s bb = (cc,t) ==>
    bb_well_formed cc
Proof
  rpt strip_tac >> drule transform_block_memzero_supply_opcodes >>
  disch_then (mp_tac o MATCH_MP bb_well_formed_opcodes) >>
  metis_tac[transform_block_memzero_wf]
QED

Theorem mm_mode_group_opcode[local]:
  mm_dfg_matches dfg (bb.bb_instructions ++ rest) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM i bb.bb_instructions /\
  MEM cg (scan_block dfg mode bb).ss_flushed /\
  MEM i.inst_id cg.cg_inst_ids ==>
  i.inst_opcode = MSTORE \/ i.inst_opcode = mode_copy_opcode mode \/
    i.inst_opcode = mode_load_opcode mode
Proof
  strip_tac >>
  `!j. MEM j bb.bb_instructions /\ j.inst_id = i.inst_id ==> j = i` by
    metis_tac[all_distinct_map_inv] >>
  drule_all mm_scan_group_id_source >> strip_tac
  >- metis_tac[]
  >- metis_tac[] >>
  `dfg_get_def dfg v = SOME load` by fs[mm_dfg_matches_def, MEM_APPEND] >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem mm_mode_groups_protected[local]:
  mm_dfg_matches dfg (bb.bb_instructions ++ rest) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM i bb.bb_instructions /\ (i.inst_opcode = PHI \/ is_terminator i.inst_opcode) /\
  MEM cg (scan_block dfg mode bb).ss_flushed ==>
  ~MEM i.inst_id cg.cg_inst_ids
Proof
  rpt strip_tac >> drule_all mm_mode_group_opcode >> strip_tac >>
  Cases_on `mode` >> gvs[mode_copy_opcode_def, mode_load_opcode_def, is_terminator_def]
QED

Theorem transform_block_mode_supply_wf:
  mm_dfg_matches dfg (bb.bb_instructions ++ rest) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  bb_well_formed bb /\
  transform_block_mode_supply dfg mode s bb = (cc,t) ==>
  bb_well_formed cc /\ LAST cc.bb_instructions = LAST bb.bb_instructions
Proof
  strip_tac >>
  `is_terminator (LAST bb.bb_instructions).inst_opcode` by fs[bb_well_formed_def] >>
  `!i. MEM i bb.bb_instructions /\ (i.inst_opcode = PHI \/ i = LAST bb.bb_instructions) ==>
    !cg. MEM cg (scan_block dfg mode bb).ss_flushed ==> ~MEM i.inst_id cg.cg_inst_ids` by
    metis_tac[mm_mode_groups_protected] >>
  `!cg st rep out u.
    apply_groups_inst_supply mode [] [(rep.inst_id,cg)] st rep = (out,u) /\
    rep.inst_opcode <> PHI /\ ~is_terminator rep.inst_opcode ==>
    out <> [] /\ EVERY (\i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) out` by
    (rpt gen_tac >> Cases_on `mode` >>
     simp[apply_groups_inst_supply_def, AllCaseEqs()] >> rpt strip_tac >>
     gvs[mk_bulk_copy_inst_def, mk_load_inst_def, mk_mstore_from_load_def,
         mode_copy_opcode_def, mode_load_opcode_def, is_terminator_def]) >>
  qpat_x_assum `transform_block_mode_supply _ _ _ _ = _` mp_tac >>
  simp[transform_block_mode_supply_def, mm_transform_mode_def] >>
  Cases_on `FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (bb.bb_instructions,dfg,s) (scan_block dfg mode bb).ss_flushed` >>
  rename1 `FOLDL _ _ _ = (insts,tail)` >> Cases_on `tail` >>
  simp[] >> strip_tac >> gvs[] >>
  drule_at (Pat `FOLDL _ _ _ = _`) mm_copy_groups_block_wf >>
  disch_then irule >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem apply_memzero_inst_supply_nonempty:
  !nops reps s i out t.
    apply_memzero_inst_supply nops reps s i = (out,t) ==> out <> []
Proof
  rpt strip_tac >> drule apply_memzero_inst_supply_opcodes >>
  metis_tac[MAP_EQ_NIL, apply_memzero_inst_nonempty]
QED

Theorem transform_block_memzero_supply_last:
  !dfg s bb cc t.
    bb_well_formed bb /\
    (!i. MEM i bb.bb_instructions /\
         i.inst_id = (LAST bb.bb_instructions).inst_id ==>
         i = LAST bb.bb_instructions) /\
    transform_block_memzero_supply dfg s bb = (cc,t) ==>
    cc.bb_instructions <> [] /\
    LAST cc.bb_instructions = LAST bb.bb_instructions
Proof
  rpt gen_tac >> strip_tac >>
  `bb.bb_instructions <> [] /\
   is_terminator (LAST bb.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  qpat_x_assum `transform_block_memzero_supply _ _ _ = _` mp_tac >>
  simp[transform_block_memzero_supply_def] >> pairarg_tac >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `mm_flat_map_supply f s _ = _` >>
  irule (INST_TYPE [``:'a`` |-> ``:ir_supply``] mm_flat_map_supply_last) >> simp[] >>
  qexistsl_tac [`f`, `s`, `t`] >>
  simp[Abbr `f`] >> conj_tac
  >- metis_tac[apply_memzero_inst_supply_nonempty] >>
  rpt strip_tac >>
  `MEM (LAST bb.bb_instructions) bb.bb_instructions` by metis_tac[MEM_LAST_NOT_NIL] >>
  `~MEM (LAST bb.bb_instructions).inst_id nop_set /\
    ALOOKUP rep_map (LAST bb.bb_instructions).inst_id = NONE` by
    (irule mm_memzero_group_edits_avoids >> goal_assum (drule_at Any) >>
     metis_tac[mm_memzero_groups_protected]) >>
  gvs[apply_memzero_inst_supply_def]
QED

Theorem transform_block_memzero_supply_label:
  !dfg s bb cc t.
    transform_block_memzero_supply dfg s bb = (cc,t) ==> cc.bb_label = bb.bb_label
Proof
  rpt gen_tac >> simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[]
QED

Theorem transform_block_mode_supply_label:
  !dfg mode s bb cc t.
    transform_block_mode_supply dfg mode s bb = (cc,t) ==> cc.bb_label = bb.bb_label
Proof
  rpt gen_tac >> simp[transform_block_mode_supply_def] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`apply` |-> `\m reps. apply_groups_inst_supply m [] reps`,
                  `dfg` |-> `dfg`, `mode` |-> `mode`, `bb` |-> `bb`,
                  `s` |-> `s`] (INST_TYPE [alpha |-> ``:ir_supply``] mm_transform_mode_label)) >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem transform_block_memzero_supply_phi_origin:
  !dfg s bb cc t i.
    transform_block_memzero_supply dfg s bb = (cc,t) /\
    MEM i cc.bb_instructions /\ i.inst_opcode = PHI ==> MEM i bb.bb_instructions
Proof
  rpt gen_tac >> simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_flat_map_supply_origin >>
  disch_then (qspec_then `\j. j.inst_opcode = PHI` mp_tac) >>
  disch_then (qspec_then `i` mp_tac) >> simp[] >>
  (impl_tac >- metis_tac[apply_memzero_inst_supply_phi_origin]) >> simp[]
QED

Theorem mm_copy_groups_supply_every[local]:
  (!i. P i ==> P (mk_nop_from i)) /\
  (!cg s i out t. apply_groups_inst_supply mode [] [(i.inst_id,cg)] s i = (out,t) /\
                  P i ==> EVERY P out) ==>
  !groups xs dfg s ys g t.
    EVERY P xs /\
    FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (xs,dfg,s) groups = (ys,g,t) ==> EVERY P ys
Proof
  strip_tac >> Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) h` >>
  PairCases_on `mid` >> fs[markerTheory.Abbrev_def] >>
  first_x_assum (qspecl_then [`mid0`,`mid1`,`mid2`,`ys`,`g`,`t`] mp_tac) >>
  simp[] >>
  qpat_x_assum `(_,_,_) = mm_apply_copy_group _ _ _ _` (mp_tac o SYM) >>
  simp[mm_apply_copy_group_def] >>
  Cases_on `FIND (\i. MEM i.inst_id h.cg_inst_ids) (REVERSE xs)` >> simp[]
  >- (strip_tac >> gvs[]) >>
  rename1 `FIND _ _ = SOME rep` >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  `P rep` by metis_tac[FIND_MEM, MEM_REVERSE, EVERY_MEM] >>
  `EVERY P replacement` by metis_tac[] >>
  impl_tac >-
    (simp[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >>
     gen_tac >> strip_tac >> rpt IF_CASES_TAC >> simp[] >> metis_tac[EVERY_MEM]) >>
  simp[]
QED

Theorem transform_block_mode_supply_every[local]:
  (!i. P i ==> P (mk_nop_from i)) /\
  (!cg s i out t. apply_groups_inst_supply mode [] [(i.inst_id,cg)] s i = (out,t) /\
                  P i ==> EVERY P out) /\
  transform_block_mode_supply dfg mode s bb = (cc,t) /\
  EVERY P bb.bb_instructions ==> EVERY P cc.bb_instructions
Proof
  simp[transform_block_mode_supply_def, mm_transform_mode_def] >>
  Cases_on `FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (bb.bb_instructions,dfg,s) (scan_block dfg mode bb).ss_flushed` >>
  rename1 `FOLDL _ _ _ = (insts,tail)` >> Cases_on `tail` >>
  simp[] >> strip_tac >> gvs[] >>
  irule mm_copy_groups_supply_every >> metis_tac[]
QED

Theorem transform_block_mode_supply_phi_origin:
  !dfg mode s bb cc t i.
    transform_block_mode_supply dfg mode s bb = (cc,t) /\
    MEM i cc.bb_instructions /\ i.inst_opcode = PHI ==> MEM i bb.bb_instructions
Proof
  rpt strip_tac >>
  `EVERY (\j. j.inst_opcode = PHI ==> MEM j bb.bb_instructions)
    cc.bb_instructions` by
    (irule transform_block_mode_supply_every >> conj_tac
     >- simp[mk_nop_from_def] >>
     qexistsl_tac [`bb`,`dfg`,`mode`,`s`,`t`] >> simp[EVERY_MEM] >>
     metis_tac[apply_groups_inst_supply_phi_origin]) >>
  fs[EVERY_MEM]
QED

Theorem transform_block_memzero_supply_load_origin:
  !dfg s bb cc t i mode.
    transform_block_memzero_supply dfg s bb = (cc,t) /\
    MEM i cc.bb_instructions /\ i.inst_opcode = mode_load_opcode mode ==>
    MEM i bb.bb_instructions
Proof
  rpt gen_tac >> simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_flat_map_supply_origin >>
  disch_then (qspec_then `\j. j.inst_opcode = mode_load_opcode mode` mp_tac) >>
  disch_then (qspec_then `i` mp_tac) >> simp[] >>
  (impl_tac >- metis_tac[apply_memzero_inst_supply_load_origin]) >> simp[]
QED

Theorem transform_block_mode_supply_other_load_origin:
  !dfg mode s bb cc t i other.
    transform_block_mode_supply dfg mode s bb = (cc,t) /\
    MEM i cc.bb_instructions /\ i.inst_opcode = mode_load_opcode other /\
    other <> mode ==> MEM i bb.bb_instructions
Proof
  rpt strip_tac >>
  `EVERY (\j. j.inst_opcode = mode_load_opcode other ==> MEM j bb.bb_instructions)
    cc.bb_instructions` by
    (irule transform_block_mode_supply_every >> conj_tac
     >- (Cases_on `other` >> simp[mode_load_opcode_def, mk_nop_from_def]) >>
     qexistsl_tac [`bb`,`dfg`,`mode`,`s`,`t`] >> simp[EVERY_MEM] >>
     metis_tac[apply_groups_inst_supply_other_load_origin]) >>
  fs[EVERY_MEM]
QED

Theorem mm_local_phase_supply_wf_last[local]:
  mm_supply_dfg_inv rest (bb.bb_instructions,dfg,s) /\ bb_well_formed bb /\
  mm_local_phase_step (bb,dfg,s) phase = (cc,g,t) ==>
  bb_well_formed cc /\ LAST cc.bb_instructions = LAST bb.bb_instructions
Proof
  Cases_on `phase` >> simp[mm_local_phase_step_def] >>
  simp[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND]
  >- (pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
      drule_all transform_block_memzero_supply_wf >> strip_tac >>
      `!i. MEM i bb.bb_instructions /\
        i.inst_id = (LAST bb.bb_instructions).inst_id ==> i = LAST bb.bb_instructions` by
        (fs[bb_well_formed_def] >> metis_tac[all_distinct_map_inv, MEM_LAST_NOT_NIL]) >>
      drule_all transform_block_memzero_supply_last >> simp[]) >>
  strip_tac >>
  `transform_block_mode_supply dfg x s bb = (cc,t)` by
    simp[transform_block_mode_supply_def] >>
  drule_all transform_block_mode_supply_wf >> simp[]
QED

Theorem mm_local_phases_supply_wf_last[local]:
  !phases bb dfg s cc g t.
    mm_supply_dfg_inv rest (bb.bb_instructions,dfg,s) /\ bb_well_formed bb /\
    FOLDL mm_local_phase_step (bb,dfg,s) phases = (cc,g,t) ==>
    bb_well_formed cc /\ LAST cc.bb_instructions = LAST bb.bb_instructions
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_local_phase_step (bb,dfg,s) h` >>
  PairCases_on `mid` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `(_,_,_) = mm_local_phase_step _ _` (assume_tac o SYM) >>
  drule_all mm_local_phase_supply_dfg >> strip_tac >>
  drule_all mm_local_phase_supply_wf_last >> strip_tac >>
  qpat_assum `mm_local_phase_step _ _ = _` (fn eq =>
    qpat_x_assum `FOLDL _ _ _ = _` (assume_tac o REWRITE_RULE [eq])) >>
  first_x_assum drule_all >> simp[]
QED

Theorem mm_initial_block_supply_dfg[local]:
  MEM bb fn.fn_blocks /\ wf_function fn /\ ssa_form fn /\
  EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
  list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars ==>
  ?rest. mm_supply_dfg_inv rest (bb.bb_instructions,dfg_build_function fn,s)
Proof
  strip_tac >>
  qpat_x_assum `MEM bb _` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
  rename1 `fn.fn_blocks = pre ++ bb::post` >>
  qexists_tac `fn_insts_blocks pre ++ fn_insts_blocks post` >>
  irule mm_supply_dfg_inv_init >> simp[] >>
  simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[PERM_APPEND_IFF, PERM_APPEND]
QED

Theorem mm_local_prefix_supply_wf_last:
  wf_function fn /\ ssa_form fn /\
  EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
  list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars /\
  n < LENGTH fn.fn_blocks /\ mm_local_prefix fn s n k = (cc,t) ==>
  bb_well_formed cc /\ LAST cc.bb_instructions = LAST (EL n fn.fn_blocks).bb_instructions
Proof
  strip_tac >>
  `MEM (EL n fn.fn_blocks) fn.fn_blocks` by metis_tac[MEM_EL] >>
  `bb_well_formed (EL n fn.fn_blocks)` by metis_tac[wf_function_def] >>
  drule_all mm_initial_block_supply_dfg >> strip_tac >>
  qpat_x_assum `mm_local_prefix _ _ _ _ = _` mp_tac >>
  qabbrev_tac `state = mm_local_prefix_state fn s n k` >>
  PairCases_on `state` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  asm_simp_tac std_ss [mm_local_prefix_def, pairTheory.pair_case_thm, pairTheory.PAIR_EQ] >>
  strip_tac >> gvs[mm_local_prefix_state_def] >>
  drule_all mm_local_phases_supply_wf_last >> simp[]
QED

Theorem transform_block_supply_wf_last:
  !fn s bb cc t.
    wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
    EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
    list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars /\
    transform_block_supply (dfg_build_function fn) s bb = (cc,t) ==>
    bb_well_formed cc /\ LAST cc.bb_instructions = LAST bb.bb_instructions
Proof
  rpt strip_tac >>
  qpat_x_assum `MEM bb _` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  gvs[mm_local_supply_prefix] >>
  drule_all mm_local_prefix_supply_wf_last >> simp[]
QED

Theorem transform_block_supply_label:
  !dfg s bb cc t.
    transform_block_supply dfg s bb = (cc,t) ==> cc.bb_label = bb.bb_label
Proof
  rpt gen_tac >>
  simp[transform_block_supply_def, mm_transform_block_def, Excl "FOLDL"] >>
  pairarg_tac >> rename1 `transform_block_memzero_supply dfg s bb = (zeroed,s1)` >>
  drule transform_block_memzero_supply_label >> strip_tac >>
  Cases_on `FOLDL (\acc mode. mm_transform_mode
      (\m reps. apply_groups_inst_supply m [] reps) mode acc)
    (zeroed,mm_replace_dfg_insts dfg bb.bb_instructions zeroed.bb_instructions,s1)
    [CalldataMerge; DloadMerge; Mem2Mem]` >>
  rename1 `FOLDL _ _ _ = (out,tail)` >> Cases_on `tail` >>
  simp[Excl "FOLDL"] >> strip_tac >> gvs[Excl "FOLDL"] >>
  qpat_assum `FOLDL _ _ _ = _`
    (mp_tac o Q.AP_TERM `\tr:basic_block # dfg_analysis # ir_supply. (FST tr).bb_label`) >>
  asm_simp_tac (srw_ss() -* ["FOLDL"]) [mm_transform_modes_label]
QED

Theorem transform_block_supply_succs:
  !fn s bb cc t.
    wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
    EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
    list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars /\
    transform_block_supply (dfg_build_function fn) s bb = (cc,t) ==>
    bb_succs cc = bb_succs bb
Proof
  rpt gen_tac >> strip_tac >>
  drule_all transform_block_supply_wf_last >> strip_tac >>
  `bb.bb_instructions <> [] /\ cc.bb_instructions <> []` by
    fs[wf_function_def, bb_well_formed_def] >>
  Cases_on `bb.bb_instructions` >> Cases_on `cc.bb_instructions` >>
  gvs[bb_succs_def]
QED

Theorem apply_groups_inst_supply_inst_wf:
  apply_groups_inst_supply mode ns rm s i = (out,t) /\ inst_wf i ==>
  EVERY inst_wf out
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[]
QED

Theorem apply_memzero_inst_supply_inst_wf:
  apply_memzero_inst_supply ns rm s i = (out,t) /\ inst_wf i ==>
  EVERY inst_wf out
Proof
  rw[apply_memzero_inst_supply_def, AllCaseEqs()] >>
  gvs[inst_wf_def]
QED

Theorem mm_flat_map_supply_every:
  (!s i out t. f s i = (out,t) /\ P i ==> EVERY P out) ==>
  !xs s ys t. EVERY P xs /\ mm_flat_map_supply f s xs = (ys,t) ==> EVERY P ys
Proof
  strip_tac >> Induct >> simp[mm_flat_map_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem transform_block_mode_supply_inst_wf:
  transform_block_mode_supply dfg mode s bb = (cc,t) /\
  EVERY inst_wf bb.bb_instructions ==> EVERY inst_wf cc.bb_instructions
Proof
  strip_tac >>
  irule transform_block_mode_supply_every >> conj_tac
  >- simp[inst_wf_def, mk_nop_from_def] >>
  qexistsl_tac [`bb`,`dfg`,`mode`,`s`,`t`] >> simp[] >>
  metis_tac[apply_groups_inst_supply_inst_wf]
QED

Theorem transform_block_memzero_supply_inst_wf:
  transform_block_memzero_supply dfg s bb = (cc,t) /\
  EVERY inst_wf bb.bb_instructions ==> EVERY inst_wf cc.bb_instructions
Proof
  simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_flat_map_supply_every >>
  simp[] >> disch_then irule >> metis_tac[apply_memzero_inst_supply_inst_wf]
QED

Theorem mm_transform_modes_inst_wf[local]:
  !modes bb dfg s cc g t.
    EVERY inst_wf bb.bb_instructions /\
    FOLDL (\acc mode. mm_transform_mode
          (\m reps. apply_groups_inst_supply m [] reps) mode acc)
          (bb,dfg,s) modes = (cc,g,t) ==> EVERY inst_wf cc.bb_instructions
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_transform_mode
    (\m reps. apply_groups_inst_supply m [] reps) h (bb,dfg,s)` >>
  PairCases_on `mid` >> fs[markerTheory.Abbrev_def] >>
  `transform_block_mode_supply dfg h s bb = (mid0,mid2)` by
    (simp[transform_block_mode_supply_def] >>
     qpat_assum `(_,_,_) = mm_transform_mode _ _ _` (SUBST1_TAC o SYM) >>
     simp[]) >>
  drule_all transform_block_mode_supply_inst_wf >> strip_tac >>
  qpat_assum `(_,_,_) = mm_transform_mode _ _ _` (fn eq =>
    qpat_x_assum `FOLDL _ _ _ = _` (assume_tac o REWRITE_RULE [GSYM eq])) >>
  first_x_assum drule_all >> simp[]
QED

Theorem transform_block_supply_inst_wf:
  transform_block_supply dfg s bb = (cc,t) /\
  EVERY inst_wf bb.bb_instructions ==> EVERY inst_wf cc.bb_instructions
Proof
  simp[transform_block_supply_def, mm_transform_block_def, Excl "FOLDL"] >>
  pairarg_tac >> simp[Excl "FOLDL"] >>
  rename1 `transform_block_memzero_supply dfg s bb = (zeroed,s1)` >>
  Cases_on `FOLDL (\acc mode. mm_transform_mode
      (\m reps. apply_groups_inst_supply m [] reps) mode acc)
    (zeroed,mm_replace_dfg_insts dfg bb.bb_instructions zeroed.bb_instructions,s1)
    [CalldataMerge; DloadMerge; Mem2Mem]` >>
  rename1 `FOLDL _ _ _ = (out,tail)` >> Cases_on `tail` >>
  simp[Excl "FOLDL"] >> strip_tac >> gvs[Excl "FOLDL"] >>
  drule_all transform_block_memzero_supply_inst_wf >> strip_tac >>
  drule_all mm_transform_modes_inst_wf >> simp[]
QED

(* Supply invariant: only output names need coverage for later SSA freshness. *)
Definition mm_supply_wf_inv_def:
  mm_supply_wf_inv s fn <=>
    fn_inst_wf fn /\ wf_function fn /\ ssa_form fn /\
    EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
    list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars
End

Theorem indexed_supply_outputs:
  wf_function fn /\
  EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
  n < LENGTH fn.fn_blocks /\ ssa_form fn /\
  list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars /\
  transform_block_supply (dfg_build_function fn) s (EL n fn.fn_blocks) = (cc,t) ==>
  ssa_form (fn with fn_blocks := LUPDATE cc n fn.fn_blocks) /\
  list_subset (FLAT (MAP (\i. i.inst_outputs)
    (fn_insts (fn with fn_blocks := LUPDATE cc n fn.fn_blocks)))) t.irs_used_vars
Proof
  simp[ssa_form_def, fn_insts_def] >> strip_tac >>
  drule_at (Pat `transform_block_supply _ _ _ = _`) mm_index_supply_block_context >>
  fs[mm_supply_context_def, wf_function_def, fn_inst_ids_distinct_def,
     venomFnInstsProofsTheory.fn_insts_blocks_map_id,
     SIMP_RULE std_ss [lambdify block_ir_inst_ids_def] fn_ir_inst_ids_def]
QED

Theorem selected_dload_supply_inv:
  mm_supply_wf_inv s fn /\ MEM src fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i src.bb_instructions) ==>
  mm_supply_wf_inv s (fn with fn_blocks := MAP (transform_block_dload
    (find_dload_pairs (dfg_build_function fn) insts)) fn.fn_blocks)
Proof
  simp[mm_supply_wf_inv_def] >> strip_tac >>
  drule_all selected_dload_function_wf >> strip_tac >>
  fs[dload_function_inst_wf, dload_function_ssa,
     (SIMP_RULE std_ss [lambdify block_ir_inst_ids_def] fn_ir_inst_ids_def),
     MAP_MAP_o, combinTheory.o_DEF, dload_preserves_ids] >>
  fs[list_subset_def, EVERY_MEM] >> metis_tac[dload_function_output_mem]
QED

Definition supply_step_def:
  supply_step (fn,s) n =
    if n < LENGTH fn.fn_blocks then
      let bb = EL n fn.fn_blocks in
      let ids = MAP (\i. i.inst_id)
                  (FILTER (\i. i.inst_opcode = DLOAD) bb.bb_instructions) in
      let (updated,s1) =
        FOLDL (mm_merge_dload
                 (\_ st. let (id,st') = fresh_inst_id st in
                         let (var,st'') = fresh_ir_var st' in (id,var,st''))
                 n) (fn,s) ids in
      case transform_block_supply (dfg_build_function updated) s1
             (EL n updated.fn_blocks) of
        (cc,t) => (updated with fn_blocks := LUPDATE cc n updated.fn_blocks,t)
    else (fn,s)
End
