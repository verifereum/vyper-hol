Theory typedArrayFirstRepeat
Ancestors
  typedArrayLoopCode typedSArrayLoop typedNormalizeDynarrayLoop
  typedDynLoopStructure typedDynLoopCode loweringFirstRepeatFragments loweringFirstRepeatCompose
  firstRepeatTargetScope runtimePeakMemoryCode
  context compileEnv emitHelper emitHelperProps fragExec loweringStateRelDefs
  venomInst venomState list rich_list pred_set arithmetic

Theorem typed_array_loop_boundary_edges:
  body_label <> exit_label ==>
  MAP (\bb. (bb.bb_label,bb_succs bb))
    (REVERSE (emitted_blocks sa
      (typed_array_loop_start sa header body_label exit_label len dst src dsz ssz))) =
    [(sa.cs_current_bb,[header]); (header,[body_label;exit_label])] /\
  MAP (\bb. (bb.bb_label,bb_succs bb))
    (emitted_blocks sc (typed_array_loop_finish ctr header exit_label sc)) =
    [(sc.cs_current_bb,[header])]
Proof
  strip_tac >> Cases_on `sa.cs_current_insts` >> Cases_on `sc.cs_current_insts` >>
  simp[typed_array_loop_start_def, typed_array_loop_finish_def, typed_array_loop_entry_def,
       typed_array_loop_header_def, typed_array_loop_counter_def, emitted_blocks_def,
       TAKE_APPEND, TAKE_LENGTH_TOO_LONG, bb_succs_def, get_successors_def,
       mk_inst_def, is_terminator_def, get_label_def, nub_def, LAST_APPEND, LAST_CONS_cond]
QED

Triviality typed_store_body_avoids_old_label:
  compile_state_ok sa /\
  compile_store_memory_typed ce dst dt src st sa = ((),sb) /\
  lbl NOTIN compiler_labels_future sa.cs_next_label /\
  EVERY (\i. ~is_terminator i.inst_opcode) sa.cs_current_insts ==>
  !bb. MEM bb (emitted_blocks sa sb) ==> ~MEM lbl (bb_succs bb)
Proof
  rpt strip_tac >>
  drule_all peak_typed_copy_step >>
  disch_then (strip_assume_tac o REWRITE_RULE [peak_copy_step_def]) >>
  `!i. MEM i sa.cs_current_insts ==> ~MEM lbl (get_successors i)` by
    fs[EVERY_MEM, get_successors_def] >>
  drule_all emitted_block_targets_of_peak_emit_step >> simp[]
QED

Triviality typed_sarray_body_no_header_edge:
  sa = sarray_copy_start ce dst dt src st elems entry /\
  compile_state_ok sa /\
  compile_store_memory_typed ce dst_elem dt src_elem st sa = ((),sb) ==>
  !bb. MEM bb (emitted_blocks sa sb) ==>
    ~MEM (fresh_label_output "typed_sa_cond" entry.cs_next_label) (bb_succs bb)
Proof
  strip_tac >>
  `fresh_label_output "typed_sa_cond" entry.cs_next_label NOTIN
     compiler_labels_future sa.cs_next_label /\
   EVERY (\i. ~is_terminator i.inst_opcode) sa.cs_current_insts` by
    simp[sarray_copy_start_def, typed_array_loop_start_def, typed_array_loop_addresses_def,
         fresh_label_output_in_future, mk_inst_def, is_terminator_def] >>
  metis_tac[typed_store_body_avoids_old_label]
QED

Theorem typed_sarray_loop_child:
  ~(type_memory_bytes ce dt = type_memory_bytes ce st /\
    ~is_abi_dynamic ce.ce_struct_fields dt) /\
  compile_copy_sarray_typed ce dst dt src st elems sa = ((),sb) /\
  compile_state_ok sa ==>
  ?sc ec.
    sc = sarray_copy_start ce dst dt src st elems sa /\
    compile_store_memory_typed ce (Var (compiler_var_name sa.cs_next_var 6)) dt
      (Var (compiler_var_name sa.cs_next_var 5)) st sc = ((),ec) /\
    sb = sarray_copy_finish sa ec /\
    (!bb. MEM bb (emitted_blocks sc ec) ==>
      ~MEM (fresh_label_output "typed_sa_cond" sa.cs_next_label) (bb_succs bb))
Proof
  strip_tac >> drule_all compile_copy_sarray_loop_split >> strip_tac >>
  qexistsl [`sarray_copy_start ce dst dt src st elems sa`, `after`] >> simp[] >>
  `fresh_label_output "typed_sa_body" (sa.cs_next_label + 1) <>
   fresh_label_output "typed_sa_cond" sa.cs_next_label` by
    (strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  `DISJOINT (bound_labels sa) (compiler_labels_future sa.cs_next_label)` by
    fs[compile_state_ok_def] >>
  `DISJOINT (bound_labels sa) (compiler_labels_future (sa.cs_next_label + 3))` by
    (irule DISJOINT_SUBSET >> goal_assum (drule_at Any) >>
     simp[compiler_labels_future_antimono]) >>
  `fresh_label_output "typed_sa_body" (sa.cs_next_label + 1) NOTIN bound_labels sa /\
   fresh_label_output "typed_sa_cond" sa.cs_next_label NOTIN bound_labels sa` by
    (qpat_x_assum `DISJOINT _ (compiler_labels_future sa.cs_next_label)` mp_tac >>
     pure_rewrite_tac[DISJOINT_ALT'] >> strip_tac >>
     conj_tac >> first_x_assum irule >> simp[fresh_label_output_in_future]) >>
  `compile_state_ok (sarray_copy_start ce dst dt src st elems sa)` by
    fs[sarray_copy_start_def, typed_array_loop_start_def, compile_state_ok_def,
       bound_labels_def, fresh_label_output_in_future] >>
  metis_tac[typed_sarray_body_no_header_edge]
QED

Theorem typed_dynarray_body_no_header_edge:
  ~(type_memory_bytes ce dt = type_memory_bytes ce st /\ dt = st) /\
  compile_copy_dynarray_typed ce dst dt cap src st sa = ((),sb) /\
  fn_has_code sa sb func ==>
  ?sc ec.
    compile_store_memory_typed ce
      (Var ("%" ++ toString (sa.cs_next_var + 11))) dt
      (Var ("%" ++ toString (sa.cs_next_var + 10))) st sc = ((),ec) /\
    sc.cs_current_bb = fresh_label_output "typed_dyn_body" (sa.cs_next_label + 1) /\
    fn_has_code sc ec func /\
    (compile_state_ok sc ==>
      !bb. MEM bb (emitted_blocks sc ec) ==>
        ~MEM (fresh_label_output "typed_dyn_cond" sa.cs_next_label) (bb_succs bb))
Proof
  strip_tac >> drule_all typed_dynarray_child_states >> strip_tac >>
  qexistsl [`sc`,`ec`] >> simp[] >> strip_tac >>
  `fresh_label_output "typed_dyn_cond" sa.cs_next_label NOTIN
     compiler_labels_future sc.cs_next_label /\
   EVERY (\i. ~is_terminator i.inst_opcode) sc.cs_current_insts` by
    simp[fresh_label_output_in_future, mk_inst_def, is_terminator_def] >>
  metis_tac[typed_store_body_avoids_old_label]
QED

Triviality typed_array_start_ok:
  compile_state_ok a /\
  co = fresh_label_output co_name a.cs_next_label /\
  bo = fresh_label_output bo_name (a.cs_next_label + 1) /\
  ex = fresh_label_output ex_name (a.cs_next_label + 2) /\
  b = typed_array_loop_start a co bo ex len dst src ds ss ==>
  compile_state_ok b /\ ex NOTIN bound_labels b
Proof
  strip_tac >>
  `!name k. a.cs_next_label <= k ==> fresh_label_output name k NOTIN bound_labels a` by
    (fs[compile_state_ok_def, DISJOINT_ALT] >>
     metis_tac[fresh_label_output_in_future]) >>
  `co <> bo /\ co <> ex /\ bo <> ex` by
    (rpt conj_tac >> strip_tac >> gvs[] >> drule fresh_label_output_inj >> simp[]) >>
  `DISJOINT (bound_labels a) (compiler_labels_future (a.cs_next_label + 3))` by
    (irule DISJOINT_SUBSET >> qexists_tac `compiler_labels_future a.cs_next_label` >>
     fs[compiler_labels_future_antimono, compile_state_ok_def]) >>
  fs[typed_array_loop_start_def, compile_state_ok_def, bound_labels_def,
     fresh_label_output_in_future, DISJOINT_INSERT] >> metis_tac[]
QED

Triviality typed_array_finish_ok:
  compile_state_ok b /\ peak_emit_step {} b c /\
  ex NOTIN bound_labels b /\ ex NOTIN compiler_labels_future b.cs_next_label ==>
  compile_state_ok (typed_array_loop_finish ctr co ex c)
Proof
  strip_tac >>
  `cs_extends b c /\ b.cs_next_label <= c.cs_next_label /\ compile_state_ok c` by
    fs[peak_emit_step_def] >>
  `ex NOTIN bound_labels c` by
    (drule lowering_bound_labels_append >> fs[peak_emit_step_def, EVERY_MEM] >>
     metis_tac[]) >>
  `ex NOTIN compiler_labels_future c.cs_next_label` by
    metis_tac[compiler_labels_future_antimono, SUBSET_DEF] >>
  fs[typed_array_loop_finish_def, compile_state_ok_def, bound_labels_def, DISJOINT_INSERT]
QED

Triviality typed_array_loop_regions:
  compile_state_ok a /\
  co = fresh_label_output co_name a.cs_next_label /\
  bo = fresh_label_output bo_name (a.cs_next_label + 1) /\
  ex = fresh_label_output ex_name (a.cs_next_label + 2) /\
  b = typed_array_loop_start a co bo ex len dst src ds ss /\
  d = typed_array_loop_finish ctr co ex c /\
  peak_emit_step {} b c /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a d)
Proof
  strip_tac >>
  `compile_state_ok b /\ ex NOTIN bound_labels b` by
    (irule typed_array_start_ok >> metis_tac[]) >>
  `ex NOTIN compiler_labels_future b.cs_next_label` by
    simp[typed_array_loop_start_def, fresh_label_output_in_future] >>
  `compile_state_ok d` by metis_tac[typed_array_finish_ok] >>
  `ex <> bo` by
    (strip_tac >> gvs[] >> drule fresh_label_output_inj >> simp[]) >>
  qabbrev_tac `header = <|bb_label := co; bb_instructions :=
    typed_array_loop_header a.cs_next_id a.cs_next_var bo ex len|>` >>
  qabbrev_tac `preheader = <|bb_label := a.cs_current_bb; bb_instructions :=
    a.cs_current_insts ++ typed_array_loop_entry a.cs_next_id a.cs_next_var co|>` >>
  qabbrev_tac `latch = <|bb_label := c.cs_current_bb; bb_instructions :=
    c.cs_current_insts ++ typed_array_loop_counter c.cs_next_id c.cs_next_var ctr co|>` >>
  `bb_succs preheader = [co] /\ bb_succs header = [bo;ex] /\ bb_succs latch = [co]` by
    (Cases_on `a.cs_current_insts` >> Cases_on `c.cs_current_insts` >>
     gvs[Abbr `preheader`, Abbr `header`, Abbr `latch`,
          typed_array_loop_entry_def, typed_array_loop_header_def, typed_array_loop_counter_def,
          bb_succs_def, get_successors_def, mk_inst_def, is_terminator_def, get_label_def,
          nub_def, LAST_APPEND, LAST_CONS_cond]) >>
  mp_tac (Q.INST [`allowed` |-> `{} : string -> bool`] lowering_counted_loop_regions_scoped) >>
  qpat_x_assum `b = typed_array_loop_start _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  qpat_x_assum `d = typed_array_loop_finish _ _ _ _` SUBST_ALL_TAC >>
  simp[Abbr `preheader`, Abbr `header`, Abbr `latch`, typed_array_loop_start_def,
       typed_array_loop_finish_def, typed_array_loop_addresses_def, bb_succs_def,
       mk_inst_def, get_successors_def, is_terminator_def, fresh_label_output_in_future]
QED

Theorem compile_copy_sarray_slow_loop_regions:
  compile_state_ok a /\
  ~(type_memory_bytes ce dt = type_memory_bytes ce st /\
    ~is_abi_dynamic ce.ce_struct_fields dt) /\
  compile_copy_sarray_typed ce dst dt src st elems a = ((),out) /\
  b = sarray_copy_start ce dst dt src st elems a /\
  (!c. compile_store_memory_typed ce (Var (compiler_var_name a.cs_next_var 6)) dt
    (Var (compiler_var_name a.cs_next_var 5)) st b = ((),c) /\ compile_state_ok b ==>
    lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks b c)) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a out)
Proof
  strip_tac >> drule_all compile_copy_sarray_loop_split >> strip_tac >>
  `compile_state_ok b` by
    (mp_tac (Q.INST [`ex_name` |-> `"typed_sa_exit"`, `co_name` |-> `"typed_sa_cond"`,
       `bo_name` |-> `"typed_sa_body"`, `len` |-> `Lit (n2w elems)`,
       `ds` |-> `type_memory_bytes ce dt`, `ss` |-> `type_memory_bytes ce st`,
       `co` |-> `fresh_label_output "typed_sa_cond" a.cs_next_label`,
       `bo` |-> `fresh_label_output "typed_sa_body" (a.cs_next_label + 1)`,
       `ex` |-> `fresh_label_output "typed_sa_exit" (a.cs_next_label + 2)`] typed_array_start_ok) >>
     fs[sarray_copy_start_def]) >>
  `compile_store_memory_typed ce (Var (compiler_var_name a.cs_next_var 6)) dt
    (Var (compiler_var_name a.cs_next_var 5)) st b = ((),after)` by fs[] >>
  `peak_emit_step {} b after` by
    (drule_all peak_typed_copy_step >> simp[peak_copy_step_def]) >>
  `lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b after)` by metis_tac[] >>
  mp_tac (Q.INST [`ex_name` |-> `"typed_sa_exit"`, `co_name` |-> `"typed_sa_cond"`,
    `bo_name` |-> `"typed_sa_body"`, `c` |-> `after`, `d` |-> `out`,
    `len` |-> `Lit (n2w elems)`, `ds` |-> `type_memory_bytes ce dt`,
    `ss` |-> `type_memory_bytes ce st`, `ctr` |-> `compiler_var_name a.cs_next_var 0`,
    `co` |-> `fresh_label_output "typed_sa_cond" a.cs_next_label`,
    `bo` |-> `fresh_label_output "typed_sa_body" (a.cs_next_label + 1)`,
    `ex` |-> `fresh_label_output "typed_sa_exit" (a.cs_next_label + 2)`] typed_array_loop_regions) >>
  fs[sarray_copy_start_def, sarray_copy_finish_def]
QED

Theorem compile_copy_dynarray_slow_loop_regions:
  compile_state_ok a /\
  ~(type_memory_bytes ce dt = type_memory_bytes ce st /\ dt = st) /\
  compile_copy_dynarray_typed ce dst dt cap src st a = ((),out) /\
  b = dynarray_copy_start ce dst dt cap src st a /\
  (!c. compile_store_memory_typed ce (Var (compiler_var_name a.cs_next_var 11)) dt
    (Var (compiler_var_name a.cs_next_var 10)) st b = ((),c) /\ compile_state_ok b ==>
    lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks b c)) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a out)
Proof
  strip_tac >> drule_all compile_copy_dynarray_loop_split >> strip_tac >>
  qabbrev_tac `prefix = dyn_copy_prefix_state a dst src cap` >>
  `compile_state_ok prefix` by
    fs[Abbr `prefix`, compile_state_ok_def, bound_labels_def] >>
  `b = typed_array_loop_start prefix
    (fresh_label_output "typed_dyn_cond" prefix.cs_next_label)
    (fresh_label_output "typed_dyn_body" (prefix.cs_next_label + 1))
    (fresh_label_output "typed_dyn_exit" (prefix.cs_next_label + 2))
    (Var (compiler_var_name a.cs_next_var 0)) (Var (compiler_var_name a.cs_next_var 4))
    (Var (compiler_var_name a.cs_next_var 3))
    (type_memory_bytes ce dt) (type_memory_bytes ce st)` by
    fs[Abbr `prefix`, dynarray_copy_start_def] >>
  `compile_state_ok b` by
    (mp_tac (Q.INST [`a` |-> `prefix`,
       `dst` |-> `Var (compiler_var_name a.cs_next_var 4)`,
       `src` |-> `Var (compiler_var_name a.cs_next_var 3)`,
       `len` |-> `Var (compiler_var_name a.cs_next_var 0)`,
       `ds` |-> `type_memory_bytes ce dt`, `ss` |-> `type_memory_bytes ce st`,
       `co_name` |-> `"typed_dyn_cond"`, `bo_name` |-> `"typed_dyn_body"`,
       `ex_name` |-> `"typed_dyn_exit"`,
       `co` |-> `fresh_label_output "typed_dyn_cond" prefix.cs_next_label`,
       `bo` |-> `fresh_label_output "typed_dyn_body" (prefix.cs_next_label + 1)`,
       `ex` |-> `fresh_label_output "typed_dyn_exit" (prefix.cs_next_label + 2)`] typed_array_start_ok) >>
     simp[]) >>
  `compile_store_memory_typed ce (Var (compiler_var_name a.cs_next_var 11)) dt
    (Var (compiler_var_name a.cs_next_var 10)) st b = ((),after)` by fs[] >>
  `peak_emit_step {} b after` by
    (drule_all peak_typed_copy_step >> simp[peak_copy_step_def]) >>
  `lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b after)` by metis_tac[] >>
  mp_tac (Q.INST [`a` |-> `prefix`, `c` |-> `after`, `d` |-> `out`,
    `dst` |-> `Var (compiler_var_name a.cs_next_var 4)`,
    `src` |-> `Var (compiler_var_name a.cs_next_var 3)`,
    `len` |-> `Var (compiler_var_name a.cs_next_var 0)`,
    `ds` |-> `type_memory_bytes ce dt`, `ss` |-> `type_memory_bytes ce st`,
    `ctr` |-> `compiler_var_name a.cs_next_var 5`,
    `co_name` |-> `"typed_dyn_cond"`, `bo_name` |-> `"typed_dyn_body"`, `ex_name` |-> `"typed_dyn_exit"`,
    `co` |-> `fresh_label_output "typed_dyn_cond" prefix.cs_next_label`,
    `bo` |-> `fresh_label_output "typed_dyn_body" (prefix.cs_next_label + 1)`,
    `ex` |-> `fresh_label_output "typed_dyn_exit" (prefix.cs_next_label + 2)`] typed_array_loop_regions) >>
  impl_tac >- fs[Abbr `prefix`, dynarray_copy_finish_def] >>
  simp[Abbr `prefix`, lowering_fragment_blocks_def, emitted_blocks_def]
QED
