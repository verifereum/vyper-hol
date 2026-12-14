Theory ssaAvailabilityOrder
Ancestors
  list pred_set venomWf venomWfProps venomInst venomExecProofs
  venomFnInstsProofs loadElimNormalizeAvailability

Theorem ssa_non_phi_operand_available:
  wf_ssa func /\ MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
  def_available_at func bb (SOME inst) v
Proof
  simp[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]
QED

Theorem def_output_not_available_at_own_inst:
  wf_function func /\ ssa_form func /\
  MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM v inst.inst_outputs ==>
  ~def_available_at func bb (SOME inst) v
Proof
  strip_tac >> spose_not_then strip_assume_tac >>
  fs[def_available_at_def] >>
  `def_bb = bb /\ def_inst = inst` by metis_tac[ssa_unique_output_block] >>
  gvs[] >>
  `fn_inst_ids_distinct func` by fs[wf_function_def] >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  `i = j` by metis_tac[inst_ids_el_eq] >> decide_tac
QED

Theorem def_available_at_rank:
  wf_function func /\ ssa_form func /\
  MEM db func.fn_blocks /\ MEM di db.bb_instructions /\
  MEM v di.inst_outputs /\ def_available_at func bb (SOME inst) v ==>
  CARD {u | def_available_at func db (SOME di) u} <
  CARD {u | def_available_at func bb (SOME inst) u}
Proof
  strip_tac >> irule CARD_PSUBSET >>
  conj_tac
  >- (irule SUBSET_FINITE >>
      qexists_tac `set (FLAT (MAP (\i. i.inst_outputs) (fn_insts func)))` >>
      simp[SUBSET_DEF, def_available_at_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
      metis_tac[MEM_fn_insts]) >>
  rw[PSUBSET_DEF, SUBSET_DEF, EXTENSION]
  >- metis_tac[le_available_via_definition] >>
  qexists_tac `v` >>
  metis_tac[def_output_not_available_at_own_inst]
QED

Theorem ssa_instruction_availability_ind:
  wf_function func /\ ssa_form func /\
  (!bb inst. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions /\
    (!db di v. MEM db func.fn_blocks /\ MEM di db.bb_instructions /\
      MEM v di.inst_outputs /\ def_available_at func bb (SOME inst) v ==>
      P db di) ==> P bb inst) ==>
  !bb inst. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions ==> P bb inst
Proof
  strip_tac >>
  sg `!n bb inst. CARD {u | def_available_at func bb (SOME inst) u} = n /\
      MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions ==> P bb inst`
  >- (completeInduct_on `n` >> rpt strip_tac >>
      qpat_assum `!bb inst. _ ==> P bb inst` irule >>
      simp[] >> rpt strip_tac >>
      `CARD {u | def_available_at func db (SOME di) u} < n` by
        metis_tac[def_available_at_rank] >>
      first_x_assum drule >>
      disch_then (qspecl_then [`db`,`di`] mp_tac) >> simp[]) >>
  metis_tac[]
QED
