Theory ssaBlockTransport
Ancestors
  venomWf cfgWf list

Theorem block_transport_def_dominates_uses:
  def_dominates_uses fn /\ all_reachable fn /\
  fn_entry_label fn' = fn_entry_label fn /\ fn_cfg_edge fn' = fn_cfg_edge fn /\
  LIST_REL (\bb bb'.
    bb'.bb_label = bb.bb_label /\
    (!i v. MEM i bb.bb_instructions /\ MEM v i.inst_outputs ==>
      ?j. MEM j bb'.bb_instructions /\ MEM v j.inst_outputs) /\
    (!i. MEM i bb'.bb_instructions /\ i.inst_opcode = PHI ==> MEM i bb.bb_instructions) /\
    (!n v. n < LENGTH bb'.bb_instructions /\
      (EL n bb'.bb_instructions).inst_opcode <> PHI /\
      MEM (Var v) (EL n bb'.bb_instructions).inst_operands ==>
      (?db di. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
        MEM v di.inst_outputs /\ db.bb_label <> bb.bb_label /\
        fn_dominates fn db.bb_label bb.bb_label) \/
      (?j. j < n /\ MEM v (EL j bb'.bb_instructions).inst_outputs)))
    fn.fn_blocks fn'.fn_blocks ==>
  def_dominates_uses fn'
Proof
  strip_tac >>
  `!path. is_fn_path fn' path <=> is_fn_path fn path` by
    (Induct >> simp[is_fn_path_def] >>
     Cases_on `path` >> simp[is_fn_path_def]) >>
  `!d n. fn_dominates fn' d n <=> fn_dominates fn d n` by
    simp[fn_dominates_def, fn_reachable_def] >>
  `!db di v. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\ MEM v di.inst_outputs ==>
    ?db' dj. MEM db' fn'.fn_blocks /\ db'.bb_label = db.bb_label /\
      MEM dj db'.bb_instructions /\ MEM v dj.inst_outputs` by
    (rpt strip_tac >> drule_all LIST_REL_MEM_IMP >> simp[] >> metis_tac[]) >>
  simp[def_dominates_uses_def] >> rpt gen_tac >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  Cases_on `inst.inst_opcode = PHI` >> simp[]
  >- (`phi_edge_uses_wf fn x inst` by metis_tac[def_dominates_uses_def] >>
      fs[phi_edge_uses_wf_def] >> rpt strip_tac >>
      first_x_assum drule >> strip_tac >>
      `?pred'. MEM pred' fn'.fn_blocks /\ pred'.bb_label = pred` by
        (qpat_assum `LIST_REL _ _ _` (fn rel =>
           qpat_assum `MEM pred_bb fn.fn_blocks` (fn mem =>
             mp_tac (MATCH_MP LIST_REL_MEM_IMP (CONJ rel mem)))) >>
         simp[] >> metis_tac[]) >>
      qexists_tac `pred'` >> simp[] >>
      fs[def_available_at_def] >>
      qpat_x_assum `!db di v. _` drule_all >> strip_tac >>
      conj_tac >- (qexists_tac `(pred,v)` >> simp[]) >>
      qexistsl [`db'`,`dj`] >> gvs[]) >>
  rpt strip_tac >> qpat_x_assum `MEM inst bb.bb_instructions`
    (strip_assume_tac o REWRITE_RULE [MEM_EL]) >> gvs[] >>
  first_x_assum drule_all >> strip_tac
  >- (simp[def_available_at_def] >>
      `?db' dj. MEM db' fn'.fn_blocks /\ db'.bb_label = db.bb_label /\
        MEM dj db'.bb_instructions /\ MEM v dj.inst_outputs` by metis_tac[] >>
      qexistsl [`db'`,`dj`] >> simp[] >> metis_tac[]) >>
  simp[def_available_at_def] >> rename1 `j < n` >>
  qexistsl [`bb`,`EL j bb.bb_instructions`] >> simp[] >>
  conj_tac >- (simp[MEM_EL] >> qexists_tac `j` >> simp[]) >>
  conj_tac
  >- (`fn_reachable fn x.bb_label` by metis_tac[all_reachable_def] >>
      simp[fn_dominates_def] >> rpt strip_tac >>
      qspec_then `path` strip_assume_tac SNOC_CASES >>
      gvs[SNOC_APPEND]) >>
  qexistsl [`j`,`n`] >> simp[]
QED
