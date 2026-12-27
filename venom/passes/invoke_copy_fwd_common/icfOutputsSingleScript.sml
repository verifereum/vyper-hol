Theory icfOutputsSingle
Ancestors
  invokeCopyFwdCommonDefs readonlyMemoryArgsOrigin finite_map list rich_list pred_set
  combin passSharedDefs venomInst venomFnInstsProofs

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

Triviality writer_count_le_occurrences:
  !code.
  LENGTH (FILTER (\i. MEM v i.inst_outputs) code) <=
  LENGTH (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) code))
Proof
  Induct >> simp[LENGTH_APPEND] >> gen_tac >>
  Cases_on `FILTER ($= v) h.inst_outputs` >>
  gvs[GSYM MEM_FILTER, FILTER_EQ_NIL, EVERY_MEM] >> rw[] >>
  gvs[EVERY_MEM] >> decide_tac
QED

Theorem icf_outputs_single_def_writer_filter:
  icf_outputs_single_def ops fn /\ MEM i (fn_insts fn) /\
  i.inst_opcode IN ops /\ MEM v i.inst_outputs ==>
  FILTER (\j. MEM v j.inst_outputs) (fn_insts fn) = [i]
Proof
  simp[icf_outputs_single_def_lookup] >> strip_tac >>
  `FLOOKUP (fn_var_defs fn) v = SOME [i]` by metis_tac[] >>
  mp_tac (Q.SPEC `fn_insts fn` (Q.INST [`v` |-> `v`] writer_count_le_occurrences)) >>
  simp[GSYM fn_var_defs_producers] >>
  qabbrev_tac `writers = FILTER (\j. MEM v j.inst_outputs) (fn_insts fn)` >>
  `MEM i writers` by simp[Abbr `writers`, MEM_FILTER] >>
  Cases_on `writers` >> gvs[] >> Cases_on `t` >> gvs[]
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

Triviality writer_occurrences_rel_length:
  !old new.
    LIST_REL (\a b. b.inst_outputs = [] \/ b.inst_outputs = a.inst_outputs)
      old new ==>
    LENGTH (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) new)) <=
    LENGTH (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) old))
Proof
  Induct >> Cases_on `new` >> simp[LENGTH_APPEND] >> rpt strip_tac >>
  first_x_assum drule >> simp[] >> decide_tac
QED

Theorem icf_outputs_single_def_list_rel:
  icf_outputs_single_def ops fn /\
  LIST_REL (\a b. b.inst_outputs = [] \/ (b.inst_outputs = a.inst_outputs /\
     (b.inst_opcode IN ops ==> b.inst_opcode = a.inst_opcode)))
    (fn_insts fn) (fn_insts fn') ==>
  icf_outputs_single_def ops fn'
Proof
  simp[icf_outputs_single_def_lookup, icf_outputs_single_def_def,
       icf_multi_defined_vars_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  `?old. MEM old (fn_insts fn) /\ old.inst_opcode = inst.inst_opcode /\
         old.inst_outputs = inst.inst_outputs` by
    (qpat_x_assum `MEM inst (fn_insts fn')`
       (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     fs[LIST_REL_EL_EQN] >>
     rename1 `n < LENGTH (fn_insts fn')` >>
     qexists_tac `EL n (fn_insts fn)` >> conj_tac >- metis_tac[EL_MEM] >>
     qpat_x_assum `!n. _` (qspec_then `n` mp_tac) >> simp[] >>
     strip_tac >> gvs[]) >>
  `FLOOKUP (fn_var_defs fn) v = SOME [old]` by metis_tac[] >>
  `LIST_REL (\a b. b.inst_outputs = [] \/ b.inst_outputs = a.inst_outputs)
    (fn_insts fn) (fn_insts fn')` by (fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  `?defs. FLOOKUP (fn_var_defs fn') v = SOME defs /\ MEM inst defs` by
    metis_tac[fn_var_defs_mem] >>
  mp_tac (Q.SPECL [`fn_insts fn`, `fn_insts fn'`]
    (Q.INST [`v` |-> `v`] writer_occurrences_rel_length)) >>
  simp[GSYM fn_var_defs_producers] >> Cases_on `defs` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

Triviality writer_occurrences_filter_length:
  !code.
  LENGTH (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) (FILTER p code))) <=
  LENGTH (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) code))
Proof
  Induct >> simp[LENGTH_APPEND] >> rw[] >> simp[LENGTH_APPEND] >> decide_tac
QED

Theorem fn_insts_clear_nops_filter:
  fn_insts (clear_nops_function fn) =
    FILTER (\i. i.inst_opcode <> NOP) (fn_insts fn)
Proof
  simp[clear_nops_function_def, clear_nops_block_def, fn_insts_def,
       fn_insts_blocks_flat, FILTER_FLAT, MAP_MAP_o, o_DEF]
QED

Theorem icf_outputs_single_def_clear_nops:
  icf_outputs_single_def ops fn ==>
  icf_outputs_single_def ops (clear_nops_function fn)
Proof
  assume_tac (GSYM fn_insts_clear_nops_filter) >>
  simp[icf_outputs_single_def_lookup] >> strip_tac >> rpt gen_tac >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[MEM_FILTER] >>
  first_x_assum drule_all >> strip_tac >>
  `?defs. FLOOKUP (fn_var_defs (clear_nops_function fn)) v = SOME defs /\ MEM inst defs` by
    metis_tac[fn_var_defs_mem] >>
  mp_tac (Q.SPEC `fn_insts fn` (Q.INST [`p` |-> `\i. i.inst_opcode <> NOP`,
    `v` |-> `v`] writer_occurrences_filter_length)) >>
  simp[GSYM fn_var_defs_producers] >> Cases_on `defs` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

Theorem singleton_output_definition:
  FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst] /\
  MEM j (fn_insts func) /\ MEM v j.inst_outputs ==> j = inst
Proof
  strip_tac >>
  `MEM j (FILTER (\i. MEM v i.inst_outputs) (fn_insts func))` by simp[MEM_FILTER] >>
  qpat_assum `FILTER _ _ = [inst]` (fn eq => pop_assum (mp_tac o REWRITE_RULE [eq])) >>
  simp[]
QED
