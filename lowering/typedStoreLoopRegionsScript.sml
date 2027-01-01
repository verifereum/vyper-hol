Theory typedStoreLoopRegions
Ancestors
  typedArrayFirstRepeat typedSArrayLoop typedArrayLoopCode typedDynLoopCode typedDynLoopStructure
  loweringCopyLoopRegions loweringFirstRepeatFragments loweringFirstRepeatCompose runtimePeakMemoryCode
  context compileEnv emitHelper loweringStateRelDefs venomInst venomState
  list rich_list pred_set arithmetic alist

val compose = rpt (FIRST [
  irule lowering_copy_region_action_bind >> simp[] >> rpt gen_tac,
  irule lowering_copy_region_action_ignore_bind >> simp[]]) >> simp[];

Triviality typed_copy_primitives[simp]:
  lowering_copy_region_action (compile_copy_memory dst src n) /\
  lowering_copy_region_action (compile_copy_memory_dynamic dst src len) /\
  lowering_copy_region_action (compile_with_byte_offset base_op off) /\
  lowering_copy_region_action (compile_store_bytestring src dst)
Proof
  conj_tac >- (Cases_on `n` >> simp[compile_copy_memory_def]) >>
  conj_tac >- simp[compile_copy_memory_dynamic_def] >>
  conj_tac >- (Cases_on `off = 0` >> simp[compile_with_byte_offset_def]) >>
  simp[compile_store_bytestring_def, compile_bytestring_copy_len_def,
      contextTheory.compile_bytestring_rounded_len_def] >>
  rpt (FIRST [irule lowering_copy_region_action_bind,
              irule lowering_copy_region_action_ignore_bind,
              conj_tac, gen_tac, CHANGED_TAC (simp[pairTheory.ELIM_UNCURRY])])
QED

Triviality typed_sarray_slow_region_action:
  ~(type_memory_bytes ce dt = type_memory_bytes ce st /\
    ~is_abi_dynamic ce.ce_struct_fields dt) /\
  (!x y. lowering_copy_region_action (compile_store_memory_typed ce x dt y st)) ==>
  lowering_copy_region_action (compile_copy_sarray_typed ce dst dt src st elems)
Proof
  strip_tac >> simp[lowering_copy_region_action_def] >> gen_tac >> strip_tac >>
  Cases_on `compile_copy_sarray_typed ce dst dt src st elems a` >>
  rename1 `compile_copy_sarray_typed ce dst dt src st elems a = (ret_val,out)` >>
  drule_all compile_copy_sarray_loop_split >> strip_tac >>
  `peak_emit_step {} a out` by metis_tac[cj 2 peak_typed_copy_helper_steps, peak_copy_step_def, pairTheory.SND] >>
  simp_tac bool_ss [pairTheory.SND] >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- simp[sarray_copy_finish_def, typed_array_loop_finish_def, bb_succs_def] >>
  gen_tac >> irule compile_copy_sarray_slow_loop_regions >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`sarray_copy_start ce dst dt src st elems a`,`ce`,`dst`,`dt`,`elems`,`src`,`st`] >>
  gvs[] >> rpt strip_tac >>
  qpat_x_assum `!x y. lowering_copy_region_action _`
    (mp_tac o Q.SPECL [`Var (compiler_var_name a.cs_next_var 6)`,
                       `Var (compiler_var_name a.cs_next_var 5)`]) >>
  simp[lowering_copy_region_action_def] >>
  disch_then (qspec_then `sarray_copy_start ce dst dt src st elems a` mp_tac) >>
  fs[sarray_copy_start_def, typed_array_loop_start_def, typed_array_loop_addresses_def,
     bb_succs_def, mk_inst_def, get_successors_def, is_terminator_def]
QED

Triviality typed_dynarray_slow_region_action:
  ~(type_memory_bytes ce dt = type_memory_bytes ce st /\ dt = st) /\
  (!x y. lowering_copy_region_action (compile_store_memory_typed ce x dt y st)) ==>
  lowering_copy_region_action (compile_copy_dynarray_typed ce dst dt cap src st)
Proof
  strip_tac >> simp[lowering_copy_region_action_def] >> gen_tac >> strip_tac >>
  Cases_on `compile_copy_dynarray_typed ce dst dt cap src st a` >>
  rename1 `compile_copy_dynarray_typed ce dst dt cap src st a = (ret_val,out)` >>
  drule_all compile_copy_dynarray_loop_split >> strip_tac >>
  `peak_emit_step {} a out` by metis_tac[cj 3 peak_typed_copy_helper_steps, peak_copy_step_def, pairTheory.SND] >>
  simp_tac bool_ss [pairTheory.SND] >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- simp[dynarray_copy_finish_def, typed_array_loop_finish_def, bb_succs_def] >>
  gen_tac >> irule compile_copy_dynarray_slow_loop_regions >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`dynarray_copy_start ce dst dt cap src st a`,`cap`,`ce`,`dst`,`dt`,`src`,`st`] >>
  gvs[] >> rpt strip_tac >>
  qpat_x_assum `!x y. lowering_copy_region_action _`
    (mp_tac o Q.SPECL [`Var (compiler_var_name a.cs_next_var 11)`,
                       `Var (compiler_var_name a.cs_next_var 10)`]) >>
  simp[lowering_copy_region_action_def] >>
  disch_then (qspec_then `dynarray_copy_start ce dst dt cap src st a` mp_tac) >>
  fs[dynarray_copy_start_def, typed_array_loop_start_def, typed_array_loop_addresses_def,
     bb_succs_def, mk_inst_def, get_successors_def, is_terminator_def]
QED

Theorem typed_store_loop_region_actions:
  (!ce dst dt src st.
    lowering_copy_region_action (compile_store_memory_typed ce dst dt src st)) /\
  (!ce dst src dts sts doff soff.
    lowering_copy_region_action (compile_typed_copy_fields ce dst src dts sts doff soff)) /\
  (!ce dst dt src st n.
    lowering_copy_region_action (compile_copy_sarray_typed ce dst dt src st n)) /\
  (!ce dst dt cap src st.
    lowering_copy_region_action (compile_copy_dynarray_typed ce dst dt cap src st)) /\
  (!ce dst src dfs sfs doff soff.
    lowering_copy_region_action (compile_struct_typed_copy ce dst src dfs sfs doff soff))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once compile_store_memory_typed_def]
  >- simp[Once compile_store_memory_typed_def]
  >- suspend "fields"
  >- suspend "fixed"
  >- suspend "dynamic"
  >- simp[Once compile_store_memory_typed_def]
  >> suspend "struct"
QED

Resume typed_store_loop_region_actions[dispatch]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  Cases_on `is_word_type dt` >- (simp[] >> compose) >>
  Cases_on `is_bytestring_type dt /\ is_bytestring_type st` >> simp[] >>
  Cases_on `acyclic_struct_metadata ce.ce_struct_fields` >> simp[] >>
  Cases_on `dt` >> Cases_on `st` >> gvs[] >>
  Cases_on `b` >> Cases_on `b'` >> gvs[]
QED

Resume typed_store_loop_region_actions[fields]:
  rpt gen_tac >> strip_tac >>
  simp[Once compile_store_memory_typed_def] >> compose >> gvs[]
QED

Resume typed_store_loop_region_actions[fixed]:
  rpt gen_tac >> strip_tac >>
  Cases_on `type_memory_bytes ce dt = type_memory_bytes ce st /\
    ~is_abi_dynamic ce.ce_struct_fields dt` >-
    simp[Once compile_store_memory_typed_def] >>
  irule typed_sarray_slow_region_action >> gvs[] >>
  rpt gen_tac >> first_x_assum irule >> gvs[]
QED

Resume typed_store_loop_region_actions[dynamic]:
  rpt gen_tac >> strip_tac >>
  Cases_on `type_memory_bytes ce dt = type_memory_bytes ce st /\ dt = st` >-
    (simp[Once compile_store_memory_typed_def] >> compose) >>
  irule typed_dynarray_slow_region_action >> gvs[] >>
  rpt gen_tac >> first_x_assum irule >> gvs[]
QED

Resume typed_store_loop_region_actions[struct]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  Cases_on `ALOOKUP sfs name` >> gvs[] >- (compose >> gvs[]) >>
  rename1 `SOME pair` >> PairCases_on `pair` >> gvs[] >> compose >> gvs[]
QED

Finalise typed_store_loop_region_actions
