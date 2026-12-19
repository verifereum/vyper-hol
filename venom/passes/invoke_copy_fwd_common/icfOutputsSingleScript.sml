Theory icfOutputsSingle
Ancestors
  invokeCopyFwdCommonDefs readonlyMemoryArgsOrigin finite_map list pred_set venomInst

(* Every output of an instruction whose opcode is in ops has one definition
   in fn. *)
Definition icf_outputs_single_def_def:
  icf_outputs_single_def ops fn <=>
    !inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode IN ops /\
      MEM v inst.inst_outputs ==> v NOTIN icf_multi_defined_vars fn
End

Theorem icf_outputs_single_def_lookup:
  icf_outputs_single_def ops fn <=>
  !inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode IN ops /\
    MEM v inst.inst_outputs ==> FLOOKUP (fn_var_defs fn) v = SOME [inst]
Proof
  simp[icf_outputs_single_def_def, icf_multi_defined_vars_def] >>
  eq_tac >> rpt strip_tac
  >- (drule_all fn_var_defs_mem >> strip_tac >>
      Cases_on `insts` >> gvs[] >> Cases_on `t` >> gvs[] >>
      res_tac >> gvs[]) >>
  res_tac >> gvs[]
QED

Theorem icf_outputs_single_def_writer:
  icf_outputs_single_def ops fn /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode IN ops /\ MEM v inst.inst_outputs /\
  MEM other (fn_insts fn) /\ MEM v other.inst_outputs ==>
  other = inst
Proof
  rw[icf_outputs_single_def_lookup] >>
  `?defs. FLOOKUP (fn_var_defs fn) v = SOME defs /\ MEM other defs` by
    metis_tac[fn_var_defs_mem] >>
  first_x_assum (qspecl_then [`inst`, `v`] mp_tac) >> simp[] >>
  strip_tac >> gvs[]
QED

Triviality no_writer_output_occurrences:
  FILTER (\i. MEM v i.inst_outputs) code = [] ==>
  FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) code) = []
Proof
  simp[FILTER_EQ_NIL, FLAT_EQ_NIL, EVERY_MAP, EVERY_MEM]
QED

Theorem icf_outputs_single_def_from_singletons:
  (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode IN ops /\
    MEM v inst.inst_outputs ==>
    FILTER (\i. MEM v i.inst_outputs) (fn_insts fn) = [inst] /\
    inst.inst_outputs = [v]) ==>
  icf_outputs_single_def ops fn
Proof
  strip_tac >> simp[icf_outputs_single_def_lookup] >> rpt strip_tac >>
  first_x_assum drule_all >> rewrite_tac[FILTER_EQ_CONS] >> strip_tac >>
  mp_tac (Q.SPECL [`fn`, `v`] (GENL [``fn : ir_function``, ``v : string``]
    fn_var_defs_producers)) >>
  imp_res_tac no_writer_output_occurrences >>
  simp[MAP_APPEND, FLAT_APPEND] >> CASE_TAC >> gvs[]
QED
