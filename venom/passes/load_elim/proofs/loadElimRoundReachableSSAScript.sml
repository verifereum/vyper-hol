Theory loadElimRoundReachableSSA
Ancestors
  loadElimStaticPointClosure loadElimStaticPhiClosure loadElimRoundUniqueness
  loadElimRoundStructure
  loadElimStaticAvailability loadElimStaticPhiPlacement loadElimReachableSSA
  loadElimTargetWrites loadElimOriginHelpers loadElimDefs loadElimKeyShapeInvariant
  passSharedDefs venomWf venomInst venomExecSemantics venomExecProofs
  codegenReadyCompute list rich_list finite_map pred_set

Triviality le_round_unchanged_ordinary_available:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ le_configured_context ctx /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ fn_reachable fn lbl /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  n < LENGTH bb.bb_instructions /\ (EL n bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL n bb.bb_instructions).inst_operands ==>
  def_available_at (FST (load_elim_one su ctx g result original fn)) tb
    (SOME (EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n)
      tb.bb_instructions)) v
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by metis_tac[lookup_block_MEM, lookup_block_label] >>
  irule le_round_point_available >> simp[] >>
  irule le_reachable_ssa_ordinary_available >> simp[EL_MEM]
QED

Theorem le_round_mapped_ordinary_available:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context snapshot /\ le_configured_context ctx /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  (!b ob. MEM b fn.fn_blocks /\ lookup_block b.bb_label original.fn_blocks = SOME ob ==>
    LENGTH ob.bb_instructions <= LENGTH b.bb_instructions) /\
  lookup_block lbl original.fn_blocks = SOME orig /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ fn_reachable fn lbl /\
  out = FST (load_elim_one su ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn) /\
  lookup_block lbl out.fn_blocks = SOME tb /\
  actions = FST (collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx (cfg_analyze original) (load_analyze snapshot original) original fn) /\
  k < LENGTH orig.bb_instructions /\
  n = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + k /\
  (!w. def_available_at original orig (SOME (EL k orig.bb_instructions)) w ==>
    def_available_at fn bb (SOME (EL n bb.bb_instructions)) w) /\
  set selected SUBSET set actions /\
  j = load_elim_inst (ctx with lctx_dfg := graph) selected
    (df_at NONE (load_analyze snapshot original) lbl k) (EL n bb.bb_instructions) /\
  j.inst_opcode <> PHI /\ MEM (Var v) j.inst_operands ==>
  def_available_at out tb
    (SOME (EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n)
      tb.bb_instructions)) v
Proof
  strip_tac >>
  qpat_x_assum `out = FST _` SUBST_ALL_TAC >>
  `MEM bb fn.fn_blocks /\ MEM orig original.fn_blocks /\
   bb.bb_label = lbl /\ orig.bb_label = lbl` by metis_tac[lookup_block_MEM, lookup_block_label] >>
  `LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  `n < LENGTH bb.bb_instructions` by decide_tac >>
  qabbrev_tac `i = EL n bb.bb_instructions` >>
  qabbrev_tac `visit = ctx with lctx_dfg := graph` >>
  qabbrev_tac `ll = df_at NONE (load_analyze snapshot original) lbl k` >>
  Cases_on `j = i`
  >- (irule le_round_unchanged_ordinary_available >> fs[Abbr `i`] >> metis_tac[]) >>
  `load_elim_inst visit selected ll i = j` by metis_tac[] >>
  drule_all load_elim_inst_changed >> strip_tac
  >- (rename1 `j = mk_assign_inst i copied` >>
      `copied = Var v` by fs[mk_assign_inst_def] >>
      `fn_reachable original lbl` by metis_tac[fn_reachable_cfg_analyze] >>
      `def_available_at original orig (SOME (EL k orig.bb_instructions)) v` by
        (irule le_static_singleton_point_available >> simp[] >>
         fs[Abbr `ll`] >> metis_tac[]) >>
      irule le_round_point_available >> simp[] >> metis_tac[])
  >- (`v = phi_out` by fs[mk_assign_inst_def] >>
      `MEM i bb.bb_instructions` by simp[Abbr `i`, EL_MEM] >>
      `?pa. MEM pa actions /\ pa.pa_phi_out = v /\
        fn_dominates fn pa.pa_join_lbl lbl` by
        metis_tac[le_selected_phi_join_dominates] >>
      `?phi. MEM phi (phis_for_block actions pa.pa_join_lbl) /\ MEM v phi.inst_outputs` by
        (simp[phis_for_block_def, MEM_MAP, MEM_FILTER] >>
         qexists `<|inst_id := pa.pa_phi_id; inst_opcode := PHI;
           inst_operands := pa.pa_phi_ops; inst_outputs := [pa.pa_phi_out];
           inst_error_msg := NONE; inst_alloc_pin := NONE|>` >>
         simp[] >> metis_tac[]) >>
      irule le_round_generated_output_available >> simp[] >> metis_tac[]) >>
  fs[mk_nop_inst_def]
QED

Theorem le_round_preserves_reachable_ssa:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context snapshot /\ le_configured_context ctx /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  (!b ob. MEM b fn.fn_blocks /\ lookup_block b.bb_label original.fn_blocks = SOME ob ==>
    LENGTH ob.bb_instructions <= LENGTH b.bb_instructions) /\
  (!lbl orig bb n v.
    lookup_block lbl original.fn_blocks = SOME orig /\
    lookup_block lbl fn.fn_blocks = SOME bb /\
    n < LENGTH orig.bb_instructions /\
    def_available_at original orig (SOME (EL n orig.bb_instructions)) v ==>
    def_available_at fn bb (SOME (EL (LENGTH bb.bb_instructions -
      LENGTH orig.bb_instructions + n) bb.bb_instructions)) v) /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
      def_available_at fn pb' NONE v) /\
  (!pa i. MEM pa (FST (collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
      ctx (cfg_analyze original) (load_analyze snapshot original) original fn)) /\
    MEM i (fn_insts fn) ==> ~MEM pa.pa_phi_out i.inst_outputs) ==>
  le_reachable_ssa (FST (load_elim_one su ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn))
Proof
  strip_tac >>
  qabbrev_tac `result = load_analyze snapshot original` >>
  qabbrev_tac `out = FST (load_elim_one su ctx (cfg_analyze original) result original fn)` >>
  qabbrev_tac `actions = FST (collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx (cfg_analyze original) result original fn)` >>
  simp[le_reachable_ssa_def] >> conj_tac
  >- (simp[Abbr `out`] >> irule le_round_preserves_ssa_form >>
      metis_tac[le_reachable_ssa_unique]) >>
  `wf_function out` by metis_tac[le_round_preserves_wf_function] >>
  `!tb. MEM tb out.fn_blocks ==> ?bb orig.
    lookup_block tb.bb_label out.fn_blocks = SOME tb /\
    lookup_block tb.bb_label fn.fn_blocks = SOME bb /\
    lookup_block tb.bb_label original.fn_blocks = SOME orig /\ bb.bb_label = tb.bb_label` by
    (rpt strip_tac >>
     `MEM tb.bb_label (fn_labels fn)` by
       (qpat_assum `Abbrev (out = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        metis_tac[le_round_labels, fn_labels_def, MEM_MAP]) >>
     `?bb. MEM bb fn.fn_blocks /\ bb.bb_label = tb.bb_label` by
       (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     `?orig. lookup_block bb.bb_label original.fn_blocks = SOME orig` by
       metis_tac[le_round_current_label_lookup] >>
     qexistsl [`bb`, `orig`] >> gvs[] >>
     metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def]) >>
  `!tb j. MEM tb out.fn_blocks /\ MEM j tb.bb_instructions ==>
    MEM j (phis_for_block actions tb.bb_label) \/
    ?bb orig n.
      lookup_block tb.bb_label out.fn_blocks = SOME tb /\
      lookup_block tb.bb_label fn.fn_blocks = SOME bb /\
      lookup_block tb.bb_label original.fn_blocks = SOME orig /\
      bb.bb_label = tb.bb_label /\
      n < LENGTH bb.bb_instructions /\
      j = EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n) tb.bb_instructions /\
      (j = EL n bb.bb_instructions \/
       ?k graph selected. n = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + k /\
         k < LENGTH orig.bb_instructions /\ set selected SUBSET set actions /\
         j = load_elim_inst (ctx with lctx_dfg := graph) selected
                (df_at NONE result tb.bb_label k) (EL n bb.bb_instructions))` by
    (rpt strip_tac >> first_x_assum drule >> strip_tac >>
     mp_tac (Q.INST [`lbl` |-> `tb.bb_label`, `g` |-> `cfg_analyze original`]
       le_round_member_coordinates) >>
     impl_tac >- metis_tac[] >> strip_tac >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule_all >> strip_tac
      >- (drule phis_for_block_member >> strip_tac >> gvs[]) >>
      rename1 `lookup_block tb.bb_label fn.fn_blocks = SOME live` >>
      `fn_reachable fn tb.bb_label` by
        (unabbrev_all_tac >> metis_tac[le_round_reachable]) >>
      qpat_assum `inst = EL (LENGTH tb.bb_instructions - LENGTH live.bb_instructions + n)
        tb.bb_instructions` SUBST1_TAC >>
      unabbrev_all_tac
      >- (irule le_round_unchanged_ordinary_available >> metis_tac[]) >>
      irule le_round_mapped_ordinary_available >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rename1 `MEM inst tb.bb_instructions` >>
  first_x_assum drule_all >> strip_tac >> unabbrev_all_tac
  >- (`phi_edge_uses_wf (FST (load_elim_one su ctx (cfg_analyze original)
        (load_analyze snapshot original) original fn)) tb inst` by
        (irule le_generated_phi_edge_uses_wf >> metis_tac[]) >>
      fs[phi_edge_uses_wf_def] >> metis_tac[]) >>
  rename1 `lookup_block tb.bb_label fn.fn_blocks = SOME live` >>
  `!d. le_configured_context (ctx with lctx_dfg := d)` by fs[le_configured_context_def] >>
  `inst = EL n live.bb_instructions` by
    metis_tac[le_configured_phi_classification, le_configured_phi_unchanged] >>
  `MEM live fn.fn_blocks /\ MEM inst live.bb_instructions` by
    metis_tac[lookup_block_MEM, EL_MEM] >>
  (conj_tac >- metis_tac[le_reachable_ssa_phi_shape] >>
   conj_tac >- metis_tac[le_reachable_ssa_phi_distinct] >>
   conj_tac >- metis_tac[le_reachable_ssa_phi_edges, le_round_cfg_edge] >>
   rpt strip_tac >>
   drule_all le_round_original_phi_reachable_input_available >> strip_tac >>
   metis_tac[])
QED
