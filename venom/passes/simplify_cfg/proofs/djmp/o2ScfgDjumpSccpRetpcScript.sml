Theory o2ScfgDjumpSccpRetpc
Ancestors
  o2ScfgDjumpSccpLiteral o2ScfgDjumpSccpShape unitShapeDefs
  sccpDefs sccpProofsBase sccpConvergence dfAnalyzeDefs venomInst venomWf
  venomFnInstsProofs o2ScfgDjumpSelectorTransport simplifyCfgRetpc
  o2ScfgDjumpSccp simplifyCfgShape simplifyCfgLabelProps venomExecProofs
  passSharedDefs indexedLists finite_map list option pair
  o2ScfgDjumpSccpRetpcPath sccpWeakSsa venomWeakSsaDefs venomWfProps
  simplifyCfgPhiRepair simplifyCfgStruct

Overload retpc_lattice[local] = ``\f (lat:sccp_lattice).
  !v w. retpc_var f v ==> const_lookup lat.sl_vals v <> CL_Const w``

Triviality sccp_retpc_writer:
  retpc_shape_ok f /\ MEM i (fn_insts f) /\ MEM v i.inst_outputs /\ retpc_var f v ==>
  i.inst_opcode = RETPC_PARAM \/
  (i.inst_opcode = ASSIGN /\ ?y. i.inst_operands = [Var y] /\ retpc_var f y) \/
  (i.inst_opcode = PHI /\
   (?y. MEM (Var y) i.inst_operands /\ retpc_var f y) /\
   (!y. MEM (Var y) i.inst_operands ==> retpc_var f y))
Proof
  simp[retpc_shape_ok_def] >> metis_tac[]
QED

Triviality sccp_retpc_lattice_join:
  retpc_lattice f a /\ retpc_lattice f b ==> retpc_lattice f (sccp_join a b)
Proof
  simp[] >> rpt strip_tac >>
  fs[const_lookup_sccp_join] >>
  Cases_on `const_lookup a.sl_vals v` >>
  Cases_on `const_lookup b.sl_vals v` >>
  gvs[const_meet_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality sccp_retpc_lattice_update:
  retpc_lattice f lat /\ (retpc_var f v ==> !w. cv <> CL_Const w) ==>
  retpc_lattice f (lat with sl_vals := lat.sl_vals |+ (v,cv))
Proof
  simp[const_lookup_def, FLOOKUP_UPDATE] >> rpt strip_tac >>
  Cases_on `v = v'` >> fs[] >> metis_tac[]
QED

Triviality sccp_retpc_lattice_updates:
  !outs lat. retpc_lattice f lat ==>
    retpc_lattice f (lat with sl_vals := FOLDL (\l v. l |+ (v,CL_Bottom)) lat.sl_vals outs)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `lat with sl_vals := lat.sl_vals |+ (h,CL_Bottom)` mp_tac) >>
  simp[] >> impl_tac
  >- (mp_tac (Q.INST [`v` |-> `h`, `cv` |-> `CL_Bottom`] sccp_retpc_lattice_update) >> simp[]) >>
  simp[]
QED

Triviality sccp_retpc_lattice_transfer:
  retpc_shape_ok f /\ MEM i (fn_insts f) /\ retpc_lattice f lat ==>
  retpc_lattice f (sccp_transfer_inst f i lat)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM v i.inst_outputs`
  >- (`retpc_lattice f
        (lat with sl_vals := FOLDL (\l v. l |+ (v,CL_Bottom)) lat.sl_vals i.inst_outputs)` by
        metis_tac[sccp_retpc_lattice_updates] >>
      `i.inst_opcode = RETPC_PARAM \/
        (i.inst_opcode = ASSIGN /\ ?y. i.inst_operands = [Var y] /\ retpc_var f y) \/
        i.inst_opcode = PHI` by metis_tac[sccp_retpc_writer] >>
      Cases_on `lat.sl_executable` >>
      simp[sccp_transfer_inst_def, is_terminator_def] >>
      Cases_on `i.inst_outputs` >> fs[] >>
      Cases_on `t` >> fs[] >>
      fs[is_sccp_foldable_def, const_lookup_def, FLOOKUP_UPDATE, const_eval_operand_def] >>
      metis_tac[]) >>
  fs[const_lookup_def, sccp_transfer_non_output_flookup] >> metis_tac[]
QED

Triviality sccp_retpc_phi_for_edge:
  retpc_shape_ok f /\ fn_inst_wf f /\ MEM i (fn_insts f) /\ i.inst_opcode = PHI /\
  retpc_lattice f lat /\ sccp_eval_phi_for_edge src lat.sl_vals i = SOME (v,cv) /\
  retpc_var f v ==>
  !w. cv <> CL_Const w
Proof
  simp[sccp_eval_phi_for_edge_def, AllCaseEqs()] >> strip_tac >> gvs[] >> rename1 `i.inst_outputs = [v]` >>
  rename1 `FIND _ _ = SOME (lbl,op)` >>
  `inst_wf i` by (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[fn_inst_wf_def]) >>
  `phi_well_formed i.inst_operands` by gvs[inst_wf_def] >>
  `MEM (lbl,op) (sccp_phi_pairs i.inst_operands)` by metis_tac[venomInstTheory.FIND_MEM] >>
  `?y. op = Var y /\ MEM (lbl,y) (phi_pairs i.inst_operands)` by
    (qpat_x_assum `MEM (lbl,op) (sccp_phi_pairs _)` mp_tac >>
     simp[sccp_phi_pairs_well_formed, MEM_MAP, EXISTS_PROD] >> metis_tac[]) >>
  `retpc_var f y` by
    (`MEM (Var y) i.inst_operands` by metis_tac[retpc_phi_var_pair] >>
     mp_tac (SPEC_ALL sccp_retpc_writer) >> simp[] >> metis_tac[MEM_fn_insts]) >>
  fs[const_eval_operand_def] >> metis_tac[]
QED

Triviality sccp_retpc_phi_fold:
  !instrs a.
    retpc_shape_ok f /\ fn_inst_wf f /\
    EVERY (\i. MEM i (fn_insts f)) instrs /\ retpc_lattice f lat /\ retpc_lattice f a ==>
    retpc_lattice f (sccp_eval_phis_for_edge src lat.sl_vals instrs a)
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [sccp_eval_phis_for_edge_def]) >>
  rpt gen_tac >> strip_tac >>
  qmatch_goalsub_abbrev_tac `FOLDL _ next instrs` >>
  qpat_x_assum `!a. _ ==> _` (qspec_then `next` mp_tac) >> simp[] >>
  impl_tac
  >- (simp[Abbr `next`] >> IF_CASES_TAC >> asm_rewrite_tac[] >>
      CASE_TAC >> asm_rewrite_tac[] >> Cases_on `x` >> simp[] >>
      mp_tac (Q.INST [`lat` |-> `a`, `v` |-> `q`, `cv` |-> `r`] sccp_retpc_lattice_update) >> simp[] >>
      metis_tac[sccp_retpc_phi_for_edge]) >>
  simp[]
QED

Triviality sccp_retpc_lattice_edge:
  retpc_shape_ok f /\ fn_inst_wf f /\ retpc_lattice f lat ==>
  retpc_lattice f (sccp_edge_transfer f src dst lat)
Proof
  strip_tac >> simp[sccp_edge_transfer_def] >> IF_CASES_TAC
  >- simp[sccp_bottom_def, const_lookup_def] >>
  asm_rewrite_tac[] >>
  mp_tac (Q.SPECL [`case lookup_block dst f.fn_blocks of
                         NONE => [] | SOME bb => bb.bb_instructions`,
                  `lat with sl_targets := FEMPTY`] sccp_retpc_phi_fold) >>
  simp[] >> impl_tac
  >- (Cases_on `lookup_block dst f.fn_blocks` >> simp[EVERY_MEM] >>
      metis_tac[MEM_fn_insts, venomExecProofsTheory.lookup_block_MEM]) >>
  simp[]
QED

Theorem scfg_sccp_retpc_operand:
  wf_function f /\ fn_inst_wf f /\ retpc_shape_ok f /\ retpc_var f v ==>
  const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals (Var v) = Var v
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `retpc_lattice f`] sccp_analysis_property) >>
  simp[sccp_bottom_def, const_lookup_def] >>
  impl_tac
  >- (rpt conj_tac >> rpt gen_tac >> strip_tac
      >- (mp_tac (SPEC_ALL sccp_retpc_lattice_join) >>
          simp[const_lookup_def])
      >- (mp_tac (Q.INST [`lat` |-> `a`, `src` |-> `x`, `dst` |-> `y`]
           sccp_retpc_lattice_edge) >> simp[const_lookup_def]) >>
      mp_tac (Q.INST [`lat` |-> `a`] sccp_retpc_lattice_transfer) >>
      simp[const_lookup_def]) >>
  disch_then (qspecl_then [`b`,`n`,`v`] mp_tac) >> simp[] >>
  simp[const_subst_op_def, const_lookup_def] >>
  CASE_TAC >> simp[] >> CASE_TAC >> simp[]
QED

Overload sccp_ins_image[local] = ``\f b n i.
  if (df_at sccp_bottom (sccp_df_analyze f) b n).sl_executable then
    sccp_inst (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals i
  else i``

Triviality sccp_mem_source:
  sccp_function f = SOME g /\ MEM gb g.fn_blocks /\ MEM j gb.bb_instructions ==>
  ?bb n i. MEM bb f.fn_blocks /\ n < LENGTH bb.bb_instructions /\
    i = EL n bb.bb_instructions /\ j = sccp_ins_image f bb.bb_label n i /\
    gb = sccp_transform_block f bb
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  gvs[MEM_MAP, scfg_sccp_block_image, MEM_MAPi] >>
  metis_tac[]
QED

Triviality sccp_mem_image:
  sccp_function f = SOME g /\ MEM i (fn_insts f) ==>
  ?b n. MEM (sccp_ins_image f b n i) (fn_insts g)
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  rename1 `MEM i bb.bb_instructions` >>
  qpat_x_assum `MEM i bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  qexistsl_tac [`bb.bb_label`, `n`, `sccp_transform_block f bb`] >>
  simp[MEM_MAP, scfg_sccp_block_image, MEM_MAPi] >> metis_tac[]
QED

Triviality sccp_var_subst_inverse:
  const_subst_op vals op = Var x ==> op = Var x
Proof
  Cases_on `op` >> simp[const_subst_op_def] >>
  CASE_TAC >> simp[]
QED

Triviality sccp_image_src_fields:
  inst_wf i /\ j = sccp_ins_image f b n i ==>
  j.inst_outputs = i.inst_outputs /\
  (!x. MEM (Var x) j.inst_operands ==> MEM (Var x) i.inst_operands) /\
  (j.inst_opcode <> JMP /\ j.inst_opcode <> NOP ==>
    j.inst_opcode = i.inst_opcode /\
    (j = i \/ j.inst_operands =
      MAP (const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals) i.inst_operands)) /\
  (j.inst_opcode = PHI ==> j = i)
Proof
  strip_tac >> mp_tac (SPEC_ALL scfg_sccp_inst_form) >>
  simp[] >> strip_tac >> gvs[mk_nop_inst_def, MEM_MAP] >>
  rpt strip_tac >> fs[sccp_inst_phi_identity] >> metis_tac[sccp_var_subst_inverse]
QED

Triviality sccp_copy_source:
  inst_wf i /\ j = sccp_ins_image f b n i /\
  (j.inst_opcode = ASSIGN /\ j.inst_operands = [Var y] \/
   j.inst_opcode = PHI /\ MEM (Var y) j.inst_operands) ==>
  j = i
Proof
  Cases_on `j.inst_opcode = PHI` >> simp[]
  >- metis_tac[sccp_image_src_fields] >>
  strip_tac >> mp_tac (SPEC_ALL scfg_sccp_inst_form) >>
  simp[] >> strip_tac >> gvs[mk_nop_inst_def] >>
  Cases_on `i.inst_operands` >> fs[] >>
  `h = Var y` by metis_tac[sccp_var_subst_inverse] >>
  gvs[instruction_component_equality]
QED

Triviality sccp_copy_image:
  wf_function f /\ fn_inst_wf f /\ retpc_shape_ok f /\ retpc_var f y /\
  (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var y] \/ i.inst_opcode = PHI) ==>
  sccp_ins_image f b n i = i
Proof
  strip_tac >> simp[sccp_inst_phi_identity] >>
  `const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals (Var y) = Var y` by
    metis_tac[scfg_sccp_retpc_operand] >>
  IF_CASES_TAC >> simp[sccp_inst_def, instruction_component_equality]
QED

Theorem scfg_sccp_retpc_full:
  wf_function f /\ fn_inst_wf f /\ retpc_shape_ok f /\ sccp_function f = SOME g ==>
  (retpc_var g x <=> retpc_var f x)
Proof
  strip_tac >> eq_tac
  >- (simp[retpc_var_def] >> strip_tac >>
      drule copy_phi_var_transport >> disch_then irule >> conj_tac
      >- (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> rpt strip_tac >>
          drule_all sccp_mem_source >> strip_tac >>
          rename1 `MEM fb f.fn_blocks` >>
          `inst_wf i` by metis_tac[fn_inst_wf_def, EL_MEM] >>
          `inst = i` by
            (mp_tac (Q.INST [`j` |-> `inst`, `b` |-> `fb.bb_label`, `y` |-> `w`] sccp_copy_source) >>
             simp[]) >>
          qexists_tac `i` >> simp[] >> metis_tac[EL_MEM]) >>
      simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> rpt strip_tac >>
      drule_all sccp_mem_source >> strip_tac >>
      rename1 `MEM fb f.fn_blocks` >>
      `inst_wf i` by metis_tac[fn_inst_wf_def, EL_MEM] >>
      `inst.inst_opcode = i.inst_opcode /\ inst.inst_outputs = i.inst_outputs` by
        (mp_tac (Q.INST [`j` |-> `inst`, `b` |-> `fb.bb_label`] sccp_image_src_fields) >>
         simp[]) >>
      qexists_tac `i` >> simp[] >> metis_tac[EL_MEM]) >>
  simp[retpc_var_def] >> strip_tac >>
  mp_tac (Q.SPEC `\origin ff v. origin = RETPC_PARAM /\ ff = f ==>
    copy_phi_var RETPC_PARAM g v` copy_phi_var_strongind) >>
  simp[] >> impl_tac >- (rpt conj_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all sccp_mem_image >> strip_tac
  >- (strip_tac >> irule copy_phi_var_seed >>
      rename1 `MEM (sccp_ins_image f b n i) (fn_insts g)` >>
      qexists_tac `sccp_ins_image f b n i` >>
      simp[] >> IF_CASES_TAC >> simp[sccp_inst_def])
  >- (irule copy_phi_var_assign >> rename1 `i.inst_operands = [Var y]` >>
      rename1 `MEM (sccp_ins_image f b n i) (fn_insts g)` >>
      `sccp_ins_image f b n i = i` by metis_tac[sccp_copy_image, retpc_var_def] >>
      qexistsl_tac [`i`, `y`] >> fs[]) >>
  irule copy_phi_var_phi >> rename1 `MEM (Var y) i.inst_operands` >>
  rename1 `MEM (sccp_ins_image f b n i) (fn_insts g)` >>
  `sccp_ins_image f b n i = i` by metis_tac[sccp_copy_image, retpc_var_def] >>
  qexistsl_tac [`i`, `y`] >> fs[]) >>
  metis_tac[]
QED

Theorem scfg_sccp_retpc_writer:
  wf_function f /\ fn_inst_wf f /\ retpc_shape_ok f /\ sccp_function f = SOME g ==>
  !j v. MEM j (fn_insts g) /\ MEM v j.inst_outputs /\ retpc_var f v ==>
    j.inst_opcode = RETPC_PARAM \/
    (j.inst_opcode = ASSIGN /\ ?y. j.inst_operands = [Var y] /\ retpc_var f y) \/
    (j.inst_opcode = PHI /\
     (?y. MEM (Var y) j.inst_operands /\ retpc_var f y) /\
     (!y. MEM (Var y) j.inst_operands ==> retpc_var f y))
Proof
  strip_tac >> simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> rpt strip_tac >>
  drule_all sccp_mem_source >> strip_tac >>
  rename1 `MEM fb f.fn_blocks` >>
  `inst_wf i /\ MEM i (fn_insts f)` by
    metis_tac[EL_MEM, fn_inst_wf_def, MEM_fn_insts] >>
  `j.inst_outputs = i.inst_outputs` by
    (mp_tac (Q.INST [`b` |-> `fb.bb_label`] (DISCH_ALL (CONJUNCT2 (UNDISCH scfg_sccp_inst_form)))) >>
     simp[]) >>
  `MEM v i.inst_outputs` by metis_tac[] >>
  qpat_x_assum `i = EL n fb.bb_instructions` kall_tac >>
  mp_tac (SPEC_ALL sccp_retpc_writer) >> simp[] >> strip_tac
  >- (disj1_tac >> asm_rewrite_tac[] >> IF_CASES_TAC >> simp[sccp_inst_def])
  >- (`sccp_ins_image f fb.bb_label n i = i` by metis_tac[sccp_copy_image] >> fs[]) >>
  `sccp_ins_image f fb.bb_label n i = i` by metis_tac[sccp_copy_image] >> fs[] >>
  qexists_tac `y` >> simp[]
QED

Theorem scfg_sccp_opaque_use:
  wf_function f /\ fn_inst_wf f /\ retpc_shape_ok f /\ opaque_use_ok f /\
  sccp_function f = SOME g ==> opaque_use_ok g
Proof
  strip_tac >> simp[opaque_use_ok_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule_all sccp_mem_source >> strip_tac >>
  rename1 `MEM fb f.fn_blocks` >>
  `inst_wf i /\ MEM i (fn_insts f)` by
    metis_tac[EL_MEM, fn_inst_wf_def, MEM_fn_insts] >>
  `retpc_var f x` by metis_tac[scfg_sccp_retpc_full] >>
  `MEM (Var x) i.inst_operands` by
    (mp_tac (Q.INST [`j` |-> `inst`, `b` |-> `fb.bb_label`] sccp_image_src_fields) >>
     simp[] >> metis_tac[]) >>
  `retpc_use_ok i x` by metis_tac[opaque_use_ok_retpc_use] >>
  qpat_x_assum `i = EL n fb.bb_instructions` kall_tac >>
  mp_tac (Q.INST [`b` |-> `fb.bb_label`] scfg_sccp_inst_form) >>
  simp[] >> disch_then (strip_assume_tac o CONJUNCT1)
  >- fs[]
  >- (fs[retpc_use_ok_def] >>
      `const_subst_op (df_at sccp_bottom (sccp_df_analyze f) fb.bb_label n).sl_vals (Var x) = Var x` by
        metis_tac[scfg_sccp_retpc_operand] >>
      simp[MAP_APPEND, MEM_MAP] >> metis_tac[sccp_var_subst_inverse]) >>
  gvs[mk_nop_inst_def]
QED

Triviality sccp_reachable_return_operand:
  wf_function f /\ fn_inst_wf f /\ retpc_shape_ok f /\ sccp_function f = SOME g /\
  MEM gb g.fn_blocks /\ fn_reachable g gb.bb_label /\ MEM j gb.bb_instructions /\
  MEM j.inst_opcode [RET; RETFMP; DRET] ==>
  ?front x. j.inst_operands = front ++ [Var x] /\ retpc_var f x
Proof
  strip_tac >> drule_all sccp_mem_source >> strip_tac >>
  `inst_wf i /\ MEM i bb.bb_instructions` by metis_tac[EL_MEM, fn_inst_wf_def] >>
  `gb.bb_label = bb.bb_label` by simp[scfg_sccp_block_image] >>
  `fn_reachable f bb.bb_label` by
    metis_tac[scfg_sccp_reachable_subset, fn_reachable_iff_reachable, wf_function_def, scfg_sccp_wf] >>
  qpat_x_assum `i = EL n bb.bb_instructions` kall_tac >>
  `j.inst_opcode = i.inst_opcode /\
    (j = i \/ j.inst_operands =
      MAP (const_subst_op (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals)
        i.inst_operands)` by
    (mp_tac (Q.INST [`b` |-> `bb.bb_label`] sccp_image_src_fields) >> fs[] >> metis_tac[]) >>
  `MEM i (fn_insts (reachable_fn f))` by
    (irule reachable_fn_mem_inst >> conj_tac >- fs[] >> qexists_tac `bb` >> simp[]) >>
  `?front x. i.inst_operands = front ++ [Var x] /\ retpc_var f x` by
    (qpat_x_assum `retpc_shape_ok f`
       (mp_tac o Q.SPEC `i` o CONJUNCT1 o REWRITE_RULE [retpc_shape_ok_def]) >>
     fs[] >> metis_tac[reachable_retpc_var]) >>
  gvs[] >>
  `const_subst_op (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals (Var x) = Var x` by
    metis_tac[scfg_sccp_retpc_operand] >>
  qexists_tac `x` >> simp[]
QED

Triviality sccp_reachable_phi_use:
  wf_function g /\ fn_inst_wf g /\ ssa_weak g /\
  MEM gb g.fn_blocks /\ MEM i gb.bb_instructions /\ i.inst_opcode = PHI /\
  MEM (Var y) (reachable_inst g gb.bb_label i).inst_operands ==>
  ?pb. MEM pb g.fn_blocks /\ fn_reachable g pb.bb_label /\ def_on_all_paths g pb NONE y
Proof
  strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `phi_well_formed i.inst_operands` by gvs[inst_wf_def] >>
  `?l. MEM (l,y) (phi_pairs i.inst_operands) /\
       fn_reachable g l /\ fn_cfg_edge g l gb.bb_label` by
    (qpat_x_assum `MEM (Var y) _` mp_tac >>
     simp[reachable_inst_def, retpc_phi_var_pair, filter_phi_ops_well_formed,
          filter_phi_ops_pairs, MEM_FILTER, reachable_preds_def] >>
     metis_tac[]) >>
  `?pb. lookup_block l g.fn_blocks = SOME pb` by metis_tac[fn_reachable_has_block] >>
  `MEM pb g.fn_blocks /\ pb.bb_label = l` by metis_tac[lookup_block_MEM, lookup_block_label] >>
  qexists_tac `pb` >> simp[] >>
  `fn_defs_reach_uses g` by metis_tac[ssa_weak_def] >>
  qpat_x_assum `fn_defs_reach_uses g`
    (mp_tac o Q.SPECL [`gb`, `i`] o REWRITE_RULE [fn_defs_reach_uses_def]) >>
  simp[] >> disch_then (qspecl_then [`l`, `y`, `pb`] mp_tac) >> simp[]
QED

Theorem scfg_sccp_retpc_shape:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ first_block_no_phi f /\
  retpc_shape_ok f /\ sccp_function f = SOME g ==> retpc_shape_ok g
Proof
  strip_tac >>
  `wf_function g /\ fn_inst_wf g /\ ssa_weak g /\ first_block_no_phi g` by
    metis_tac[scfg_sccp_wf, scfg_sccp_entry_facts, sccp_ssa_weak] >>
  `!x. retpc_var g x <=> retpc_var f x` by metis_tac[scfg_sccp_retpc_full] >>
  `!bb use v. MEM bb g.fn_blocks /\ fn_reachable g bb.bb_label /\
    def_on_all_paths g bb use v /\ retpc_var f v ==> retpc_var (reachable_fn g) v` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`f` |-> `g`, `P` |-> `retpc_var f`] scfg_retpc_def_on_paths) >>
     simp[] >> rpt strip_tac >>
     mp_tac (SPEC_ALL scfg_sccp_retpc_writer) >> simp[] >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  simp[retpc_shape_ok_def] >> rpt conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `MEM inst (fn_insts (reachable_fn g))`
        (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
      `i.inst_opcode <> PHI` by fs[reachable_inst_fields] >>
      `inst = i` by metis_tac[reachable_inst_fields] >>
      `?front x. i.inst_operands = front ++ [Var x] /\ retpc_var f x` by
        (mp_tac (Q.INST [`gb` |-> `bb`, `j` |-> `i`] sccp_reachable_return_operand) >> fs[]) >>
      qexistsl_tac [`front`, `x`] >> simp[] >>
      `fn_defs_reach_uses g` by metis_tac[ssa_weak_def] >>
      qpat_x_assum `fn_defs_reach_uses g`
        (mp_tac o Q.SPECL [`bb`, `i`] o REWRITE_RULE [fn_defs_reach_uses_def]) >>
      simp[] >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `MEM inst (fn_insts (reachable_fn g))`
        (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
      `i.inst_opcode = PHI /\ MEM (Var x) i.inst_operands /\ MEM (Var y) i.inst_operands` by
        metis_tac[reachable_inst_fields] >>
      `inst_wf i /\ MEM i (fn_insts g)` by metis_tac[fn_inst_wf_def, MEM_fn_insts] >>
      `?v. i.inst_outputs = [v]` by gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      `retpc_var g v` by
        (REWRITE_TAC [retpc_var_def] >> irule copy_phi_var_phi >>
         qexistsl_tac [`i`, `x`] >> simp[GSYM retpc_var_def] >>
         metis_tac[reachable_retpc_var]) >>
      `retpc_var f y` by
        (mp_tac (SPEC_ALL scfg_sccp_retpc_writer) >> simp[] >>
         disch_then (qspecl_then [`i`, `v`] mp_tac) >>
         fs[GSYM retpc_var_def] >> metis_tac[]) >>
      metis_tac[sccp_reachable_phi_use])
  >- (mp_tac (SPEC_ALL scfg_sccp_retpc_writer) >> simp[]) >>
  `ssa_form g` by metis_tac[ssa_weak_def] >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[ssa_form_output_unique]
QED
