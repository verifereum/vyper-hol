Theory wfSsaPhiFacts
Ancestors
  venomWf venomInst list

(* In SSA form every variable has at most one writer. *)
Theorem ssa_outputs_single_def:
  !l. ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) l)) ==>
      LENGTH (FILTER (\i. MEM v i.inst_outputs) l) <= 1
Proof
  Induct >> rw[ALL_DISTINCT_APPEND] >>
  `FILTER (\i. MEM v i.inst_outputs) l = []` suffices_by simp[] >>
  simp[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >>
  gvs[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem wf_ssa_phi_input_facts:
  wf_ssa fn ==>
  fn_phi_operands_single_def fn /\ fn_phis_cover_preds fn /\
  fn_phi_outputs_single_def fn /\
  (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
     !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
       fn_cfg_edge fn l bb.bb_label)
Proof
  strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))` by
    fs[wf_ssa_def, ssa_form_def] >>
  `!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==> phi_edge_uses_wf fn bb inst` by
    (fs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
  simp[fn_phi_operands_single_def_def, fn_phi_outputs_single_def_def,
       ssa_outputs_single_def] >>
  simp[fn_phis_cover_preds_def] >> rpt strip_tac >>
  first_x_assum drule_all >> simp[phi_edge_uses_wf_def] >> strip_tac
  >- (qpat_x_assum `!pred. _ <=> _` (qspec_then `pred` mp_tac) >>
      simp[pairTheory.EXISTS_PROD])
  >> metis_tac[]
QED
