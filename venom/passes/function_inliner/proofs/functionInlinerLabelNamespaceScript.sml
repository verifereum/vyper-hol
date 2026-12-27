Theory functionInlinerLabelNamespace
Ancestors
  functionInlinerSnapshotFoldShape functionInlinerSiteShape functionInlinerSiteLayout
  functionInlinerOrigin functionInlinerWf functionInlinerDefs
  o2FunctionInlinerContract o2UnitShapeDefs o2DataLabelRefs o2DataLayout o1ComposeSupport
  icfOutputsSingle ctxLookupAgree functionInlinerContract fcgDefs stackPlanTypes venomWf venomInst unitShapeDefs
  list rich_list string arithmetic

Triviality inline_one_site_labels_append:
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  fn_labels out = fn_labels caller ++
    [return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter] ++
    MAP (STRCAT (inline_prefix ist.is_inline_count)) (fn_labels callee)
Proof
  strip_tac >> drule inline_one_site_cases >>
  disch_then (REPEAT_TCL CHOOSE_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  `fn_labels raw = fn_labels caller ++
    [return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter] ++
    MAP (STRCAT (inline_prefix ist.is_inline_count)) (fn_labels callee)` by
    (qpat_assum `inline_call_site _ _ _ _ _ _ _ = (next,raw)`
       (fn th => pure_once_rewrite_tac[GSYM (AP_TERM ``SND : num # ir_function -> ir_function`` th
         |> SIMP_RULE bool_ss [pairTheory.SND])]) >>
     irule inline_call_site_labels >> simp[]) >>
  qpat_x_assum `(_ /\ out = raw) \/ _` strip_assume_tac >>
  gvs[fix_inline_phis_structure]
QED

Theorem function_inliner_ctx_distinct_labels_o2:
  inliner_shape_ok_at ShapeO2 C /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx C).ctx_functions /\
  ALL_DISTINCT (FLAT (MAP fn_labels C.ctx_functions)) /\
  EVERY (\l. ~isPREFIX "inl" l) (FLAT (MAP fn_labels C.ctx_functions)) ==>
  ALL_DISTINCT (FLAT (MAP fn_labels (function_inliner_ctx threshold C).ctx_functions))
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\A j.
    ALL_DISTINCT (FLAT (MAP fn_labels A.ctx_functions)) /\
    EVERY (\l. ~isPREFIX "inl" l \/
        ?k. k < j.is_inline_count /\ isPREFIX (inline_prefix k) l)
      (FLAT (MAP fn_labels A.ctx_functions))`]
    function_inliner_ctx_invariant_o2)) >>
  asm_simp_tac bool_ss [] >>
  impl_tac
  >- (rpt conj_tac
      >- simp[Excl "isPREFIX", Excl "isPREFIX_def"]
      >- (rpt gen_tac >> strip_tac >>
          drule_all inline_at_site_shape_ok_o2 >> strip_tac >>
          drule inline_at_site_split >> strip_tac >- gvs[] >>
          drule inline_one_site_counter >> strip_tac >>
          qmatch_goalsub_abbrev_tac `c'.ctx_functions` >>
          qabbrev_tac `old = FLAT (MAP fn_labels A.ctx_functions)` >>
          `EVERY (\l. ~isPREFIX "inl" l \/
            ?k. k < SUC j.is_inline_count /\ isPREFIX (inline_prefix k) l) old` by
            (qpat_assum `EVERY (\l. ~isPREFIX "inl" l \/
              ?n. n < j.is_inline_count /\ isPREFIX (inline_prefix n) l) old` mp_tac >>
             simp_tac bool_ss [EVERY_MEM] >> strip_tac >> rpt strip_tac >>
             irule inline_label_bound_mono >> qexists_tac `j.is_inline_count` >>
             asm_simp_tac bool_ss [LESS_EQ_SUC_REFL]) >>
          `!l. MEM l old ==> ~isPREFIX (inline_prefix j.is_inline_count) l` by
            (qpat_assum `EVERY (\l. ~isPREFIX "inl" l \/
              ?n. n < j.is_inline_count /\ isPREFIX (inline_prefix n) l) old` mp_tac >>
             simp_tac bool_ss [EVERY_MEM] >>
             metis_tac[inline_label_bound_fresh]) >>
          drule inline_one_site_labels_append >> strip_tac >>
          `ALL_DISTINCT (fn_labels caller')` by
            (fs[Abbr `c'`, inliner_shape_ok_at_def, EVERY_MEM, MEM_APPEND] >>
             metis_tac[wf_function_def, MEM]) >>
          `!l. MEM l (fn_labels caller') ==>
              MEM l (fn_labels caller) \/ isPREFIX (inline_prefix j.is_inline_count) l` by
            (simp[MEM_MAP, return_block_label_def, STRCAT_ASSOC, isPREFIX_STRCAT] >> metis_tac[STRCAT_ASSOC]) >>
          qpat_x_assum `fn_labels caller' = _` kall_tac >>
          qabbrev_tac `left = FLAT (MAP fn_labels before)` >>
          qabbrev_tac `right = FLAT (MAP fn_labels after)` >>
          `old = left ++ fn_labels caller ++ right` by
            fs[Abbr `old`, Abbr `left`, Abbr `right`, FLAT_APPEND, MAP_APPEND] >>
          `FLAT (MAP fn_labels c'.ctx_functions) = left ++ fn_labels caller' ++ right` by
            simp[Abbr `c'`, Abbr `left`, Abbr `right`, FLAT_APPEND, MAP_APPEND] >>
          `ALL_DISTINCT (left ++ fn_labels caller' ++ right)` by
            (qpat_assum `ALL_DISTINCT old` mp_tac >>
             qpat_assum `old = _` (fn th =>
               PURE_ONCE_REWRITE_TAC [th] >>
               qpat_assum `!l. MEM l old ==> _`
                 (assume_tac o PURE_REWRITE_RULE [th, MEM_APPEND])) >>
             simp_tac bool_ss [ALL_DISTINCT_APPEND, MEM_APPEND] >>
             metis_tac[]) >>
          asm_simp_tac bool_ss [] >>
          simp_tac bool_ss [EVERY_MEM, MEM_APPEND] >>
          gen_tac >> strip_tac >>
          `MEM l old \/ isPREFIX (inline_prefix j.is_inline_count) l` by
            (qpat_assum `old = _` (fn th => simp_tac bool_ss [th, MEM_APPEND]) >>
             metis_tac[]) >>
          qpat_assum `EVERY (\l. ~isPREFIX "inl" l \/
              ?n. n < SUC j.is_inline_count /\ isPREFIX (inline_prefix n) l) old` mp_tac >>
          simp_tac bool_ss [EVERY_MEM] >>
          `j.is_inline_count < SUC j.is_inline_count` by simp[] >> metis_tac[])
      >- (rpt gen_tac >> simp[remove_function_def] >> strip_tac >>
          conj_tac >- (irule namespace_filter_distinct >> simp[]) >>
          fs[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF] >>
          irule EVERY_FILTER_IMP >> simp[])) >>
  simp[] >> metis_tac[]
QED

Theorem function_inliner_ctx_preserves_entry_label_o2:
  inliner_shape_ok_at ShapeO2 C /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx C).ctx_functions /\
  C.ctx_entry = SOME entry /\
  (?fn. MEM fn C.ctx_functions /\ fn.fn_name = entry /\ MEM l (fn_labels fn)) ==>
  (function_inliner_ctx threshold C).ctx_entry = SOME entry /\
  ?fn. MEM fn (function_inliner_ctx threshold C).ctx_functions /\
       fn.fn_name = entry /\ MEM l (fn_labels fn)
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\A (j:inline_state).
    A.ctx_entry = SOME entry /\
    ?fn. MEM fn A.ctx_functions /\ fn.fn_name = entry /\ MEM l (fn_labels fn)`]
    function_inliner_ctx_invariant_o2)) >>
  asm_simp_tac bool_ss [] >>
  impl_tac
  >- (rpt conj_tac
      >- metis_tac[]
      >- (rpt gen_tac >> strip_tac >>
          drule inline_at_site_split >> strip_tac >- (gvs[] >> metis_tac[]) >>
          drule inline_one_site_name >> strip_tac >>
          drule inline_one_site_labels_append >> strip_tac >>
          fs[MEM_APPEND] >> simp[MEM_APPEND] >> metis_tac[MEM_APPEND]) >>
      rpt gen_tac >> strip_tac >>
      `name <> entry` by metis_tac[fcg_analyze_entry_reachable] >>
      simp[remove_function_def, MEM_FILTER] >> metis_tac[]) >>
  simp[]
QED

Triviality phi_value_operands_no_label:
  !ops. phi_well_formed ops ==> ~MEM (Label l) (phi_value_operands ops)
Proof
  ho_match_mp_tac phi_well_formed_ind >>
  simp[phi_well_formed_def, phi_value_operands_def]
QED

Triviality shaped_value_reads_nonsynth:
  inst_wf i /\ inst_shape_ok_at ShapeO2 i /\
  MEM (Label l) (inst_value_operands i) ==>
  i.inst_opcode <> ASSIGN /\ i.inst_opcode <> JMP /\ i.inst_opcode <> PHI
Proof
  strip_tac >> rpt conj_tac >> strip_tac
  >- (fs[inst_shape_ok_at_def, o2_label_positions_ok_def, unitShapeDefsTheory.label_positions_ok_def,
         inst_value_operands_def] >>
      Cases_on `i.inst_operands` >> fs[CasePreds ["list"], EVERY_MEM, is_label_operand_def] >>
      gvs[is_label_operand_def] >> res_tac >> gvs[is_label_operand_def])
  >- fs[inst_value_operands_def] >>
  qpat_x_assum `inst_wf i` mp_tac >>
  fs[inst_wf_def, inst_value_operands_def] >> metis_tac[phi_value_operands_no_label]
QED

Triviality clone_value_operands_fields:
  src.inst_opcode = i.inst_opcode /\ i.inst_opcode <> PHI /\
  i.inst_operands = MAP (clone_operand p labs) src.inst_operands ==>
  inst_value_operands i = MAP (clone_operand p labs) (inst_value_operands src)
Proof
  strip_tac >>
  qpat_assum `src.inst_opcode = i.inst_opcode` (fn opcode =>
    qpat_assum `i.inst_operands = _` (fn operands =>
      PURE_REWRITE_TAC [inst_value_operands_def, GSYM opcode, operands, pairTheory.pair_case_def])) >>
  Cases_on `src.inst_opcode` >>
  PURE_REWRITE_TAC [opcode_case_def] >> simp[]
  >~ [`phi_value_operands _`] >- fs[] >>
  Cases_on `src.inst_operands` >> simp[]
QED

Triviality inline_one_site_value_label_origin:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  MEM i (fn_insts out) /\ inst_wf i /\ inst_shape_ok_at ShapeO2 i /\
  MEM (Label l) (inst_value_operands i) /\
  (!src name. MEM src (fn_insts callee) /\ MEM (Label name) (inst_value_operands src) ==>
    ~MEM name (fn_labels callee)) ==>
  MEM i (fn_insts caller) \/
  ?src. MEM src (fn_insts callee) /\ MEM (Label l) (inst_value_operands src)
Proof
  strip_tac >> drule_all shaped_value_reads_nonsynth >> strip_tac >>
  drule_all inline_one_site_nonsynth_origin >> strip_tac >- simp[] >>
  drule_all clone_value_operands_fields >> strip_tac >>
  fs[MEM_MAP] >>
  rename1 `MEM value (inst_value_operands j)` >>
  Cases_on `value` >> fs[clone_operand_def] >>
  rename1 `MEM (Label name) (inst_value_operands j)` >>
  `~MEM name (fn_labels callee)` by metis_tac[] >>
  gvs[] >> metis_tac[]
QED

Theorem function_inliner_ctx_value_labels_o2:
  inliner_shape_ok_at ShapeO2 C /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx C).ctx_functions /\
  (!l. P l ==> ~isPREFIX "inl" l /\ ~MEM l (FLAT (MAP fn_labels C.ctx_functions))) /\
  (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
            MEM (Label l) (inst_value_operands i) ==> P l) ==>
  (!l. P l ==> ~MEM l (FLAT (MAP fn_labels (function_inliner_ctx threshold C).ctx_functions))) /\
  (!fn i l. MEM fn (function_inliner_ctx threshold C).ctx_functions /\
            MEM i (fn_insts fn) /\ MEM (Label l) (inst_value_operands i) ==> P l)
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\A (j:inline_state).
    (!l. P l ==> ~MEM l (FLAT (MAP fn_labels A.ctx_functions))) /\
    (!fn i l. MEM fn A.ctx_functions /\ MEM i (fn_insts fn) /\
              MEM (Label l) (inst_value_operands i) ==> P l)`]
    function_inliner_ctx_invariant_o2)) >>
  asm_simp_tac bool_ss [] >>
  impl_tac
  >- (rpt conj_tac
      >- metis_tac[]
      >- (rpt gen_tac >> strip_tac >>
          drule inline_at_site_split >> strip_tac >- (gvs[] >> metis_tac[]) >>
          `MEM caller (reachable_ctx A).ctx_functions` by
            (fs[reachable_ctx_def, EVERY_MEM, MEM_FILTER, MEM_APPEND] >> metis_tac[]) >>
          `MEM callee A.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
          `MEM caller A.ctx_functions` by simp[MEM_APPEND] >>
          drule_all inline_one_site_local_shape_at >> strip_tac >>
          drule inline_one_site_labels_append >> strip_tac >>
          simp[FLAT_APPEND, MAP_APPEND, MEM_APPEND] >>
          conj_tac
          >- (`!suffix. isPREFIX "inl" (STRCAT (inline_prefix j.is_inline_count) suffix)` by
                simp[inline_prefix_def, STRCAT_ASSOC] >>
              rpt strip_tac >> gvs[MEM_MAP, return_block_label_def,
                Excl "isPREFIX", Excl "isPREFIX_def"] >>
              metis_tac[MEM_FLAT, MEM_MAP, MEM_APPEND, STRCAT_ASSOC]) >>
          rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
          Cases_on `fn = caller'`
          >| [qpat_x_assum `fn = caller'` SUBST_ALL_TAC,
              `MEM fn A.ctx_functions` by (simp[MEM_APPEND] >> metis_tac[]) >>
              metis_tac[]] >>
          `inst_wf i /\ inst_shape_ok_at ShapeO2 i` by
            (conj_tac
             >- (qpat_assum `MEM i (fn_insts caller')`
                   (strip_assume_tac o REWRITE_RULE [fn_insts_def, MEM_fn_insts_blocks_iff]) >>
                 metis_tac[fn_inst_wf_def]) >>
             qpat_assum `fn_shape_ok_at ShapeO2 caller'`
               (mp_tac o REWRITE_RULE [fn_shape_ok_at_def, EVERY_MEM]) >>
             simp[]) >>
          `!src name. MEM src (fn_insts callee) /\ MEM (Label name) (inst_value_operands src) ==>
            ~MEM name (fn_labels callee)` by
            (rpt strip_tac >> `P name` by metis_tac[] >>
             `MEM name (FLAT (MAP fn_labels A.ctx_functions))` by
               (simp_tac bool_ss [MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
             metis_tac[]) >>
          drule_all inline_one_site_value_label_origin >> metis_tac[])
      >- (rpt gen_tac >> simp[remove_function_def, MEM_FILTER, MEM_FLAT, MEM_MAP] >>
          metis_tac[])) >>
  disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)
QED
