Theory affineFoldingBoundary
Ancestors
  affineFoldingProofs affineFoldingDefs ssaBoundaryState dfgAnalysisProps dfgDefs
  loadElimNormalizeAvailability venomExecProofs venomExecProps ssaAvailablePred venomWf venomWfProps venomFnInstsProofs
  venomInst venomState venomExecSemantics list rich_list alist finite_map
Libs
  BasicProvers

Theorem transfer_add_base[local]:
  !lhs rhs out b.
    vi_base (transfer_add lhs rhs out) = SOME (Var b) ==>
    out = Var b \/ vi_base lhs = SOME (Var b) \/ vi_base rhs = SOME (Var b)
Proof
  Cases >> Cases >> simp[transfer_add_def, vi_base_def] >>
  rpt gen_tac >> every_case_tac >> gvs[vi_base_def]
QED

Theorem transfer_sub_base[local]:
  !lhs rhs out b.
    vi_base (transfer_sub lhs rhs out) = SOME (Var b) ==>
    out = Var b \/ vi_base lhs = SOME (Var b)
Proof
  Cases >> Cases >> simp[transfer_sub_def, vi_base_def] >>
  rpt gen_tac >> every_case_tac >> gvs[vi_base_def]
QED

Theorem vi_lookup_base_var[local]:
  !op. vi_base (vi_lookup info op) = SOME (Var b) ==>
       ?u. Var u = op /\ vi_base (vi_lookup info (Var u)) = SOME (Var b)
Proof
  Cases >> simp[vi_lookup_def, vi_base_def]
QED

Theorem af_compute_info_step_base[local]:
  ALOOKUP (af_compute_info_step info inst) v = SOME vi /\
  vi_base vi = SOME (Var b) /\ b <> v ==>
  ALOOKUP info v = SOME vi \/
  (inst.inst_outputs = [v] /\ inst.inst_opcode <> PHI /\
   ?u. MEM (Var u) inst.inst_operands /\
       vi_base (vi_lookup info (Var u)) = SOME (Var b))
Proof
  simp[af_compute_info_step_def] >>
  Cases_on ‘inst.inst_outputs’ >> simp[] >>
  Cases_on ‘t’ >> simp[] >>
  rename1 ‘inst.inst_outputs = [out]’ >>
  Cases_on ‘out = v’ >>
  every_case_tac >> rw[LET_THM, transfer_assign_def] >> gvs[vi_base_def] >>
  disj2_tac
  >- (drule vi_lookup_base_var >> simp[])
  >- (drule transfer_sub_base >> simp[] >> strip_tac >>
      drule vi_lookup_base_var >> metis_tac[]) >>
  drule transfer_add_base >> simp[] >> strip_tac >>
  drule vi_lookup_base_var >> metis_tac[]
QED

Definition af_info_bases_ok_def:
  af_info_bases_ok fn info <=>
    !bb inst v vi b.
      MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
      MEM v inst.inst_outputs /\ ALOOKUP info v = SOME vi /\
      vi_base vi = SOME (Var b) ==>
      b = v \/ def_available_at fn bb (SOME inst) b
End

Theorem af_operand_base_available[local]:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  MEM inst bb.bb_instructions /\ inst.inst_opcode <> PHI /\
  af_info_bases_ok fn info /\ MEM (Var u) inst.inst_operands /\
  vi_base (vi_lookup info (Var u)) = SOME (Var b) ==>
  def_available_at fn bb (SOME inst) b
Proof
  strip_tac >>
  ‘def_available_at fn bb (SOME inst) u’ by
    (fs[wf_ssa_def, def_dominates_uses_def] >> first_x_assum drule_all >> simp[]) >>
  Cases_on ‘b = u’ >> gvs[] >>
  Cases_on ‘ALOOKUP info u’ >> gvs[vi_lookup_def, vi_base_def] >>
  ‘?db di. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\ MEM u di.inst_outputs’
    by metis_tac[def_available_at_def] >>
  fs[af_info_bases_ok_def, wf_ssa_def] >>
  metis_tac[le_available_via_definition]
QED

Theorem af_info_bases_step[local]:
  wf_ssa fn /\ wf_function fn /\ af_info_bases_ok fn info /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions ==>
  af_info_bases_ok fn (af_compute_info_step info inst)
Proof
  strip_tac >> simp[af_info_bases_ok_def] >> rpt strip_tac >>
  Cases_on ‘b = v’ >> simp[] >>
  drule_all af_compute_info_step_base >> strip_tac
  >- metis_tac[af_info_bases_ok_def] >>
  ‘MEM v inst.inst_outputs’ by simp[] >>
  ‘inst' = inst /\ bb' = bb’ by metis_tac[wf_ssa_def, ssa_unique_output_block] >>
  gvs[] >> metis_tac[af_operand_base_available]
QED

Theorem af_info_bases_fold[local]:
  !insts info.
    wf_ssa fn /\ wf_function fn /\ af_info_bases_ok fn info /\
    (!inst. MEM inst insts ==> MEM inst (fn_insts fn)) ==>
    af_info_bases_ok fn (FOLDL af_compute_info_step info insts)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  metis_tac[af_info_bases_step, fn_insts_mem_block]
QED

Theorem af_var_info_base_available:
  wf_ssa fn /\ wf_function fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM v inst.inst_outputs /\ ALOOKUP (af_compute_fn_var_info fn) v = SOME vi /\
  vi_base vi = SOME (Var b) ==>
  b = v \/ def_available_at fn bb (SOME inst) b
Proof
  strip_tac >>
  ‘af_info_bases_ok fn (af_compute_fn_var_info fn)’ by
    (simp[af_compute_fn_var_info_def, af_compute_var_info_def] >>
     irule af_info_bases_fold >> simp[af_info_bases_ok_def]) >>
  metis_tac[af_info_bases_ok_def]
QED

Theorem af_info_step_other[local]:
  ~MEM v inst.inst_outputs ==>
  ALOOKUP (af_compute_info_step info inst) v = ALOOKUP info v
Proof
  simp[af_compute_info_step_def] >>
  Cases_on ‘inst.inst_outputs’ >> simp[] >>
  Cases_on ‘t’ >> simp[] >>
  every_case_tac >> simp[]
QED

Theorem af_info_fold_other[local]:
  !insts info.
    ~MEM v (FLAT (MAP (\i. i.inst_outputs) insts)) ==>
    ALOOKUP (FOLDL af_compute_info_step info insts) v = ALOOKUP info v
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum drule >> simp[af_info_step_other]
QED

Theorem af_info_prefix_agrees[local]:
  !pre info.
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (pre ++ tail))) /\
    ALOOKUP (FOLDL af_compute_info_step [] pre) v = SOME info ==>
    ALOOKUP (FOLDL af_compute_info_step [] (pre ++ tail)) v = SOME info
Proof
  simp[MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND, FOLDL_APPEND] >>
  rpt strip_tac >>
  ‘MEM v (FLAT (MAP (\i. i.inst_outputs) pre))’ by
    (CCONTR_TAC >> drule af_info_fold_other >>
     disch_then (qspec_then ‘[]’ mp_tac) >> simp[]) >>
  ‘~MEM v (FLAT (MAP (\i. i.inst_outputs) tail))’ by metis_tac[] >>
  drule af_info_fold_other >>
  disch_then (qspec_then ‘FOLDL af_compute_info_step [] pre’ mp_tac) >> simp[]
QED

Theorem af_info_at_definition[local]:
  wf_ssa fn /\ fn_insts fn = pre ++ inst::tail /\ MEM v inst.inst_outputs ==>
  ALOOKUP (af_compute_fn_var_info fn) v =
  ALOOKUP (af_compute_info_step (FOLDL af_compute_info_step [] pre) inst) v
Proof
  strip_tac >> simp[af_compute_fn_var_info_def, af_compute_var_info_def, FOLDL_APPEND] >>
  irule af_info_fold_other >>
  fs[wf_ssa_def, ssa_form_def, MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND] >>
  metis_tac[]
QED

Theorem af_phi_or_multi_sound[local]:
  wf_ssa fn /\ MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM v inst.inst_outputs /\
  (inst.inst_opcode = PHI \/ LENGTH inst.inst_outputs <> 1) /\
  ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
  vi_sound vi v s
Proof
  strip_tac >>
  ‘?pre tail. fn_insts fn = pre ++ inst::tail’ by metis_tac[MEM_fn_insts, MEM_SPLIT] >>
  ‘~MEM v (FLAT (MAP (\i. i.inst_outputs) pre))’ by
    (fs[wf_ssa_def, ssa_form_def, MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND] >>
     metis_tac[]) >>
  ‘ALOOKUP (FOLDL af_compute_info_step [] pre) v = NONE’ by
    (drule af_info_fold_other >>
     disch_then (qspec_then ‘[]’ mp_tac) >> simp[]) >>
  ‘ALOOKUP (af_compute_info_step (FOLDL af_compute_info_step [] pre) inst) v =
    SOME vi’ by metis_tac[af_info_at_definition] >>
  qpat_x_assum ‘ALOOKUP (af_compute_info_step _ _) _ = _’ mp_tac >>
  simp[af_compute_info_step_def] >>
  Cases_on ‘inst.inst_outputs’ >> gvs[] >>
  Cases_on ‘t’ >> gvs[LET_THM] >>
  rpt strip_tac >> gvs[] >>
  rename1 ‘ALOOKUP _ v = SOME (VarInfo (SOME (Var v)) 0w)’ >>
  Cases_on ‘FLOOKUP s.vs_vars v’ >>
  simp[vi_sound_def, eval_operand_def, lookup_var_def, wordsTheory.WORD_ADD_0]
QED

Theorem af_fact_frame[local]:
  wf_ssa fn /\ wf_function fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM v inst.inst_outputs /\ s'.vs_labels = s.vs_labels /\
  lookup_var v s' = lookup_var v s /\
  (!u. def_available_at fn bb (SOME inst) u ==>
       lookup_var u s' = lookup_var u s) /\
  ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
  (vi_sound vi v s' <=> vi_sound vi v s)
Proof
  strip_tac >> Cases_on ‘vi’ >>
  rename1 ‘ALOOKUP _ _ = SOME (VarInfo vb voff)’ >>
  Cases_on ‘vb’ >> gvs[vi_sound_def, GSYM lookup_var_def] >>
  Cases_on ‘x’ >> gvs[eval_operand_def, GSYM lookup_var_def] >>
  rename1 ‘ALOOKUP _ _ = SOME (VarInfo (SOME (Var b)) voff)’ >>
  ‘vi_base (VarInfo (SOME (Var b)) voff) = SOME (Var b)’ by
    simp[vi_base_def] >>
  drule_all af_var_info_base_available >> metis_tac[]
QED

Theorem output_unavailable_at_definition:
  wf_ssa fn /\ wf_function fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM v inst.inst_outputs ==>
  ~def_available_at fn bb (SOME inst) v
Proof
  strip_tac >> CCONTR_TAC >> gvs[wf_ssa_def, wf_function_def, def_available_at_def] >>
  ‘def_bb = bb /\ def_inst = inst’ by metis_tac[ssa_unique_output_block] >>
  gvs[] >>
  ‘i < LENGTH bb.bb_instructions’ by decide_tac >>
  ‘i = j’ by metis_tac[inst_ids_el_eq] >> decide_tac
QED

Definition af_vi_value_def:
  af_vi_value (VarInfo vb voff) s val <=>
    case vb of
      NONE => val = voff
    | SOME op => ?n. eval_operand op s = SOME n /\ val = n + voff
End

Theorem vi_sound_value:
  vi_sound vi v s <=>
  !val. lookup_var v s = SOME val ==> af_vi_value vi s val
Proof
  Cases_on ‘vi’ >> simp[vi_sound_def, af_vi_value_def, GSYM lookup_var_def] >>
  Cases_on ‘lookup_var v s’ >> simp[]
QED

Theorem af_prefix_operand_value[local]:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  inst = EL n bb.bb_instructions /\ inst.inst_opcode <> PHI /\
  fn_insts fn = pre ++ inst::tail /\
  boundary_pred fn bb n
    (\u. !vi. ALOOKUP (af_compute_fn_var_info fn) u = SOME vi ==> vi_sound vi u s) /\
  MEM op inst.inst_operands /\ eval_operand op s = SOME val ==>
  af_vi_value (vi_lookup (FOLDL af_compute_info_step [] pre) op) s val
Proof
  strip_tac >> Cases_on ‘op’ >>
  gvs[vi_lookup_def, af_vi_value_def, eval_operand_def, wordsTheory.WORD_ADD_0] >>
  rename1 ‘lookup_var v s = SOME val’ >>
  Cases_on ‘ALOOKUP (FOLDL af_compute_info_step [] pre) v’ >>
  gvs[af_vi_value_def, eval_operand_def, wordsTheory.WORD_ADD_0] >>
  rename1 ‘ALOOKUP _ v = SOME vi’ >>
  ‘ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs)
       (pre ++ EL n bb.bb_instructions::tail)))’ by gvs[wf_ssa_def, ssa_form_def] >>
  ‘ALOOKUP (af_compute_fn_var_info fn) v = SOME vi’ by
    (simp[af_compute_fn_var_info_def, af_compute_var_info_def] >>
     ONCE_REWRITE_TAC[GSYM APPEND_ASSOC] >> REWRITE_TAC[APPEND] >>
     irule af_info_prefix_agrees >> metis_tac[]) >>
  drule_all boundary_pred_operand >> simp[vi_sound_value] >>
  fs[vi_sound_value] >> metis_tac[]
QED

Theorem af_prefix_operand_update[local]:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  inst = EL n bb.bb_instructions /\ inst.inst_opcode <> PHI /\
  MEM v inst.inst_outputs /\ fn_insts fn = pre ++ inst::tail /\
  af_info_bases_ok fn (FOLDL af_compute_info_step [] pre) /\
  boundary_pred fn bb n
    (\u. !vi. ALOOKUP (af_compute_fn_var_info fn) u = SOME vi ==> vi_sound vi u s) /\
  MEM op inst.inst_operands /\ eval_operand op s = SOME val ==>
  af_vi_value (vi_lookup (FOLDL af_compute_info_step [] pre) op)
    (update_var v result s) val
Proof
  strip_tac >>
  drule_all af_prefix_operand_value >> strip_tac >>
  Cases_on ‘vi_lookup (FOLDL af_compute_info_step [] pre) op’ >>
  rename1 ‘vi_lookup _ op = VarInfo vb voff’ >>
  Cases_on ‘vb’ >> gvs[af_vi_value_def] >>
  Cases_on ‘x’ >> gvs[eval_operand_def, update_var_def] >>
  rename1 ‘vi_lookup _ op = VarInfo (SOME (Var b)) voff’ >>
  ‘b <> v’ by
    (CCONTR_TAC >> gvs[] >>
     ‘vi_base (vi_lookup (FOLDL af_compute_info_step [] pre) op) = SOME (Var b)’
        by simp[vi_base_def] >>
     drule vi_lookup_base_var >> strip_tac >> gvs[] >>
     metis_tac[af_operand_base_available, output_unavailable_at_definition, EL_MEM]) >>
  gvs[lookup_var_def, FLOOKUP_UPDATE]
QED

Theorem af_sound_add[local]:
  af_vi_value lhs s l /\ af_vi_value rhs s r /\ lookup_var v s = SOME (l + r) ==>
  vi_sound (transfer_add lhs rhs (Var v)) v s
Proof
  Cases_on ‘lhs’ >> Cases_on ‘rhs’ >>
  rename1 ‘transfer_add (VarInfo lbase loff) (VarInfo rbase roff) (Var v)’ >>
  Cases_on ‘lbase’ >> Cases_on ‘rbase’ >>
  gvs[af_vi_value_def, transfer_add_def, vi_sound_value, eval_operand_def,
      wordsTheory.WORD_ADD_0] >>
  metis_tac[wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_COMM]
QED

Theorem af_sound_sub[local]:
  af_vi_value lhs s l /\ af_vi_value rhs s r /\ lookup_var v s = SOME (l - r) ==>
  vi_sound (transfer_sub lhs rhs (Var v)) v s
Proof
  Cases_on ‘lhs’ >> Cases_on ‘rhs’ >>
  rename1 ‘transfer_sub (VarInfo lbase loff) (VarInfo rbase roff) (Var v)’ >>
  Cases_on ‘rbase’ >> Cases_on ‘lbase’ >>
  gvs[af_vi_value_def, transfer_sub_def, vi_sound_value, eval_operand_def,
      wordsTheory.WORD_ADD_0] >>
  metis_tac[wordsTheory.WORD_ADD_SUB_ASSOC]
QED

Theorem af_sound_assign[local]:
  af_vi_value src s val /\ lookup_var v s = SOME val ==>
  vi_sound (transfer_assign src) v s
Proof
  simp[transfer_assign_def, vi_sound_value]
QED

Theorem af_info_step_sound[local]:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  inst = EL n bb.bb_instructions /\ inst.inst_opcode <> PHI /\
  fn_insts fn = pre ++ inst::tail /\ MEM v inst.inst_outputs /\
  boundary_pred fn bb n
    (\u. !vi. ALOOKUP (af_compute_fn_var_info fn) u = SOME vi ==> vi_sound vi u s) /\
  ALOOKUP (af_compute_fn_var_info fn) v = SOME vi /\
  step_inst fuel ctx inst s = OK s' ==>
  vi_sound vi v s'
Proof
  strip_tac >>
  Cases_on ‘inst.inst_outputs <> [v]’
  >- (‘LENGTH inst.inst_outputs <> 1’ by
        (Cases_on ‘inst.inst_outputs’ >> gvs[] >> Cases_on ‘t’ >> gvs[]) >>
      metis_tac[af_phi_or_multi_sound, EL_MEM]) >>
  ‘ALOOKUP (af_compute_info_step (FOLDL af_compute_info_step [] pre) inst) v =
    SOME vi’ by metis_tac[af_info_at_definition] >>
  ‘af_info_bases_ok fn (FOLDL af_compute_info_step [] pre)’ by
    (irule af_info_bases_fold >> simp[af_info_bases_ok_def] >>
     fs[MEM_APPEND]) >>
  ‘inst_wf inst’ by metis_tac[fn_inst_wf_def, EL_MEM] >>
  (let
     fun binary_step execution soundness =
       qpat_x_assum ‘step_inst _ _ _ _ = _’ mp_tac >>
       simp[step_inst_non_invoke, execution] >>
       gvs[inst_wf_def, af_compute_info_step_def, exec_pure2_def, AllCaseEqs()] >>
       strip_tac >> gvs[] >>
       irule soundness >>
       simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
       qexistsl [‘v1’, ‘v2’] >> simp[] >>
       REWRITE_TAC[GSYM update_var_def] >>
       conj_tac >> irule af_prefix_operand_update >> gvs[] >>
       qexistsl [‘bb’, ‘fn’, ‘n’, ‘tail’] >> simp[]
   in
     Cases_on ‘inst.inst_opcode = ADD’
     >- binary_step step_inst_base_ADD af_sound_add >>
     Cases_on ‘inst.inst_opcode = SUB’
     >- binary_step step_inst_base_SUB af_sound_sub
   end) >>
  Cases_on ‘inst.inst_opcode = ASSIGN’
  >- (qpat_x_assum ‘step_inst _ _ _ _ = _’ mp_tac >>
      simp[step_inst_non_invoke, step_inst_base_ASSIGN] >>
      gvs[inst_wf_def, af_compute_info_step_def, AllCaseEqs()] >>
      strip_tac >> gvs[] >>
      irule af_sound_assign >>
      simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      REWRITE_TAC[GSYM update_var_def] >>
      irule af_prefix_operand_update >> gvs[] >>
      qexistsl [‘bb’, ‘fn’, ‘n’, ‘tail’] >> simp[]) >>
  gvs[af_compute_info_step_def, vi_sound_value, af_vi_value_def, eval_operand_def,
      wordsTheory.WORD_ADD_0]
QED

Theorem af_local_fact:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn ==>
  fn_local_fact fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s)
Proof
  simp[fn_local_fact_def] >> rpt strip_tac
  >- metis_tac[af_fact_frame]
  >- ( ‘lookup_block bb.bb_label fn.fn_blocks = SOME bb’
        by metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def] >>
      ‘?pre tail. fn_insts fn = pre ++ EL s.vs_inst_idx bb.bb_instructions::tail’
        by metis_tac[MEM_fn_insts, MEM_SPLIT, EL_MEM] >>
      irule (Q.INST [‘fn’ |-> ‘fn’, ‘bb’ |-> ‘bb’, ‘n’ |-> ‘s.vs_inst_idx’,
                      ‘inst’ |-> ‘EL s.vs_inst_idx bb.bb_instructions’,
                      ‘s’ |-> ‘s’, ‘pre’ |-> ‘pre’, ‘tail’ |-> ‘tail’,
                      ‘fuel’ |-> ‘fuel’, ‘ctx’ |-> ‘ctx’] af_info_step_sound) >>
      simp[] >> fs[fn_boundary_def] >> metis_tac[]) >>
  metis_tac[af_phi_or_multi_sound]
QED

Theorem af_producer_operand_available[local]:
  wf_ssa fn /\ wf_function fn /\
  dfg_get_def (dfg_build_function fn) v = SOME prod /\
  prod.inst_opcode <> PHI /\ MEM (Var u) prod.inst_operands /\
  def_available_at fn bb (SOME inst) v ==>
  def_available_at fn bb (SOME inst) u
Proof
  strip_tac >>
  ‘MEM v prod.inst_outputs /\ MEM prod (fn_insts fn)’
    by metis_tac[dfg_build_function_correct] >>
  ‘?db. MEM db fn.fn_blocks /\ MEM prod db.bb_instructions’
    by metis_tac[fn_insts_mem_block] >>
  ‘def_available_at fn db (SOME prod) u’
    by metis_tac[wf_ssa_def, def_dominates_uses_def] >>
  metis_tac[le_available_via_definition, wf_ssa_def]
QED

Theorem af_extract_operand_member[local]:
  af_extract_val_lit inst = SOME (op, lit) \/
  af_extract_sub_val_lit inst = SOME (op, lit) ==>
  MEM op inst.inst_operands
Proof
  rw[af_extract_val_lit_def, af_extract_sub_val_lit_def, AllCaseEqs()] >> simp[]
QED

Theorem af_effective_base_available[local]:
  !dfg visited cur target.
    wf_ssa fn /\ wf_function fn /\ dfg = dfg_build_function fn /\
    (!v. cur = Var v ==> def_available_at fn bb (SOME inst) v) ==>
    !v. af_effective_base dfg visited cur target = Var v ==>
        def_available_at fn bb (SOME inst) v
Proof
  ho_match_mp_tac af_effective_base_ind >> rpt gen_tac >> strip_tac >>
  strip_tac >>
  ONCE_REWRITE_TAC[af_effective_base_def] >>
  Cases_on ‘cur = target’ >> ASM_REWRITE_TAC[]
  >- metis_tac[] >>
  Cases_on ‘cur’ >>
  PURE_ASM_REWRITE_TAC[operand_case_def, operand_distinct, operand_11] >>
  BETA_TAC
  >- FIRST_ASSUM ACCEPT_TAC
  >- (rpt gen_tac >>
      rename1 ‘Var u <> target’ >>
      Cases_on ‘LENGTH (dfg_get_uses (dfg_build_function fn) u) > 1’ >>
      ASM_REWRITE_TAC[] >> TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) >>
      Cases_on ‘dfg_get_def (dfg_build_function fn) u’ >>
      ASM_REWRITE_TAC[optionTheory.option_case_def] >> BETA_TAC >>
      TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) >>
      rename1 ‘dfg_get_def (dfg_build_function fn) u = SOME prod’ >>
      Cases_on ‘prod.inst_id IN visited’ >>
      ASM_REWRITE_TAC[] >> TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) >>
      Cases_on ‘prod.inst_opcode = ASSIGN’ >> ASM_REWRITE_TAC[]
      >- (Cases_on ‘prod.inst_operands’ >> ASM_REWRITE_TAC[list_case_def] >> BETA_TAC >>
          TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) >>
          Cases_on ‘t’ >> ASM_REWRITE_TAC[list_case_def] >> BETA_TAC >>
          TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) >>
          qpat_x_assum ‘!k p src rest. _ ==> _’
            (qspecl_then [‘u’, ‘prod’, ‘h’, ‘[]’] mp_tac) >>
          ASM_REWRITE_TAC[operand_11] >>
          ‘def_available_at fn bb (SOME inst) u’ by metis_tac[operand_11] >>
          ‘prod.inst_opcode <> PHI’ by simp[] >>
          metis_tac[af_producer_operand_available, MEM]) >>
      Cases_on ‘prod.inst_opcode = ADD’ >>
      ASM_REWRITE_TAC[] >> TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) >>
      Cases_on ‘af_extract_val_lit prod’ >>
      ASM_REWRITE_TAC[optionTheory.option_case_def] >> BETA_TAC >>
      TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) >>
      PairCases_on ‘x’ >> ASM_REWRITE_TAC[pairTheory.pair_case_thm] >> BETA_TAC >>
      rename1 ‘af_extract_val_lit prod = SOME (src, lit)’ >>
      qpat_x_assum ‘!k p prodpair src lit. _ ==> _’
        (qspecl_then [‘u’, ‘prod’, ‘(src,lit)’, ‘src’, ‘lit’] mp_tac) >>
      ASM_REWRITE_TAC[operand_11] >>
      ‘MEM src prod.inst_operands’ by metis_tac[af_extract_operand_member] >>
      ‘def_available_at fn bb (SOME inst) u’ by metis_tac[operand_11] >>
      ‘prod.inst_opcode <> PHI’ by simp[] >>
      metis_tac[af_producer_operand_available]) >>
  FIRST_ASSUM ACCEPT_TAC
QED

Theorem af_rewrite_operands_available:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  MEM inst bb.bb_instructions /\
  af_rewrite_inst (dfg_build_function fn) info inst = SOME result /\
  MEM (Var v) result.inst_operands ==>
  def_available_at fn bb (SOME inst) v
Proof
  strip_tac >>
  qpat_x_assum ‘af_rewrite_inst _ _ _ = _’ mp_tac >>
  simp[af_rewrite_inst_def, AllCaseEqs(), LET_THM] >>
  strip_tac >> gvs[] >>
  ‘!u. imm_base = Var u ==> def_available_at fn bb (SOME inst) u’ by
    (rpt strip_tac >>
     ‘MEM (Var u) inst.inst_operands’ by metis_tac[af_extract_operand_member] >>
     fs[wf_ssa_def, def_dominates_uses_def] >> first_x_assum drule_all >> simp[]) >>
  metis_tac[af_effective_base_available]
QED

Theorem af_available_fact:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  n < LENGTH bb.bb_instructions /\
  def_available_at fn bb (SOME (EL n bb.bb_instructions)) v /\
  boundary_pred fn bb n P ==>
  P v
Proof
  simp[def_available_at_def, boundary_pred_def, dom_pred_def, prefix_pred_def] >>
  rpt strip_tac >>
  Cases_on ‘def_bb = bb’
  >- (gvs[] >>
      ‘j = n’ by metis_tac[inst_ids_el_eq, wf_function_def] >>
      ‘i < n /\ i < LENGTH bb.bb_instructions’ by decide_tac >>
      metis_tac[]) >>
  ‘def_bb.bb_label <> bb.bb_label’ by metis_tac[same_label_same_block] >>
  metis_tac[]
QED
