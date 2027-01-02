Theory groupedEntryCommon
Ancestors
  valueInfMemory[qualified]
  fragGasOriginPtrLoop fragFuel fragExec emitHelperProps venomExecSemantics
  venomState venomInst loweringStateRelDefs selectedAcceptedFold
  entryStateRel moduleLowering bodyPtrDefs valueEncoding valueEncodingTyping ptrDiscipline exprSimProps exprLoweringProps allocaFrontierBound
  finite_map alist list words groupedEntryResources moduleLoweringProps
  fragGasOriginPtr fragGasPathPtr fragGasPath venomMemDefs

Theorem grouped_entry_jump_to_common:
  emit_inst JMP [Label st.cs_current_bb] [] cut = ((),term) /\
  fn_has_code cut term fn /\ at_point cut s /\
  st.cs_current_insts = [] /\
  ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  at_point st (jump_to st.cs_current_bb s) /\
  !D exp. gas_origin_ptr_path F (D,lo,exp,ctx,fn,PG)
    (s,G,tn) [] (OK (jump_to st.cs_current_bb s),G,tn)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- simp[at_point_def, jump_to_def] >>
  drule emit_inst_extends >> strip_tac >>
  mp_tac (Q.SPECL [`cut`,`term`,`fn`,
    `[mk_inst cut.cs_next_id JMP [Label st.cs_current_bb] []]`] fn_has_code_same_block) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `bb` strip_assume_tac) >>
  qpat_assum `!i. i < _ ==> _` (qspec_then `0` mp_tac) >>
  fs[at_point_def] >> strip_tac >>
  rpt gen_tac >> irule jmp_origin_ptr_path >> asm_rewrite_tac[] >>
  qexistsl_tac [`bb`,`cut.cs_next_id`] >> simp[]
QED

Theorem grouped_jump_registration_owners:
  selected_registration_owners fn names tvs vals i ce cut s G tn /\
  cut.cs_next_id <= st.cs_next_id ==>
  selected_registration_owners fn names tvs vals i ce st
    (jump_to st.cs_current_bb s) G tn
Proof
  simp[selected_registration_owners_def, jump_to_def, lookup_var_def, ptr_covers_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  gen_tac >> strip_tac >>
  qpat_assum `!j. j < i ==> _` (drule_then strip_assume_tac) >>
  qexistsl_tac [`aid`,`q`,`p`] >> asm_rewrite_tac[] >>
  conj_tac >- decide_tac >>
  metis_tac[]
QED

Theorem grouped_initialized_keyword_owners:
  ALL_DISTINCT (MAP (\(name,_,_,_). name) vars) /\
  LIST_REL (\(name,dst,ty,e) (aid,q,p,tv).
    dst = Var q /\ type_memory_bytes ce ty = type_memory_size tv /\
    MEM (mk_inst aid ALLOCA [Lit (n2w (type_memory_size tv))] [q]) (fn_insts fn))
    vars slots /\
  LIST_REL (\(aid,q,p,tv) v.
    aid < st.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (p,type_memory_size tv) /\
    lookup_var q s = SOME (n2w p) /\ ptr_covers G tn q s (type_memory_size tv) /\
    value_has_type tv v /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory tv v p mem)) slots vals ==>
  selected_registration_owners fn
    (MAP (\(name,_,_,_). name) vars) (MAP (\(_,_,_,tv). tv) slots)
    vals (LENGTH vars) (compile_register_kwarg_vars ce vars) st s G tn
Proof
  simp_tac bool_ss [selected_registration_owners_def, LIST_REL_EL_EQN] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  gen_tac >> strip_tac >>
  `j < LENGTH slots` by decide_tac >>
  `?name dst ty e. EL j vars = (name,dst,ty,e)` by metis_tac[pairTheory.PAIR] >>
  `?aid q p tv. EL j slots = (aid,q,p,tv)` by metis_tac[pairTheory.PAIR] >>
  `j < LENGTH vars` by decide_tac >>
  qpat_assum `EL j vars = _` (fn vars_eq =>
    qpat_assum `EL j slots = _` (fn slots_eq =>
      qpat_assum `j < LENGTH vars` (fn bound =>
        qpat_assum `!n. n < LENGTH vars ==> _`
          (map_every assume_tac o CONJUNCTS o
           SIMP_RULE (srw_ss()) [vars_eq,slots_eq] o
           (fn th => MATCH_MP th bound))))) >>
  qpat_assum `EL j slots = _` (fn slots_eq =>
    qpat_assum `j < LENGTH slots` (fn bound =>
      qpat_assum `!n. n < LENGTH slots ==> _`
        (map_every assume_tac o CONJUNCTS o
         SIMP_RULE (srw_ss()) [slots_eq] o
         (fn th => MATCH_MP th bound)))) >>
  `value_has_type tv (EL j vals)` by first_assum ACCEPT_TAC >>
  `val_in_memory tv (EL j vals) p s.vs_memory` by
    (first_x_assum irule >> simp[bodyPtrDefsTheory.mem_agree_outside_def]) >>
  drule_all_then strip_assume_tac (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >>
  drule exprSimPropsTheory.typed_value_layout_bounds >> strip_tac >>
  qexistsl_tac [`aid`,`q`,`p`] >>
  asm_simp_tac (srw_ss()) [EL_MAP, val_footprint_le] >>
  simp[cj 2 compile_register_kwarg_vars_cenv] >>
  `ALOOKUP (MAP (\(id,op,ty,e). (id,PtrVar op (type_memory_bytes ce ty)))
    (REVERSE vars)) name = SOME (PtrVar (Var q) (type_memory_size tv))` suffices_by simp[] >>
  irule ALOOKUP_ALL_DISTINCT_MEM >>
  conj_tac
  >- (qpat_assum `ALL_DISTINCT _` mp_tac >>
      simp[MAP_MAP_o, combinTheory.o_DEF, LIST_EQ_REWRITE, EL_MAP, MAP_REVERSE,
        pairTheory.LAMBDA_PROD]) >>
  simp[MEM_MAP, MEM_REVERSE, pairTheory.EXISTS_PROD] >>
  qexistsl_tac [`ty`,`e`] >>
  asm_rewrite_tac[] >>
  metis_tac[MEM_EL]
QED

Theorem grouped_initializer_registration_start:
  selected_registration_resources ctx fn site 0 sa s /\
  gas_origin_ptr_path F (D,0,explicit,ctx,fn,PG) (s,G,tn) marks (OK t,J,tz) /\
  stmt_state_rel source_horizon ctx fn ce cx es t /\
  fn_inst_ids_distinct fn /\
  at_point cut t /\ fresh_vars_wrt entry t /\
  (!id pair. FLOOKUP t.vs_allocas id = SOME pair ==> id < entry.cs_next_id) /\
  emit_inst JMP [Label entry.cs_current_bb] [] cut = ((),term) /\
  fn_has_code cut term fn /\ entry.cs_current_insts = [] /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) ==>
  selected_registration_resources ctx fn site 0 entry (jump_to entry.cs_current_bb t) /\
  stmt_state_rel source_horizon ctx fn ce cx es (jump_to entry.cs_current_bb t) /\
  selected_registration_frame t tz (jump_to entry.cs_current_bb t) tz /\
  !D exp. gas_origin_ptr_path F (D,0,exp,ctx,fn,PG)
    (t,J,tz) [] (OK (jump_to entry.cs_current_bb t),J,tz)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~t.vs_halted /\ allocas_from 0 t` by
    (drule gas_origin_ptr_path_projections >> strip_tac >>
     drule gas_path_ptr_erase >> disch_tac >>
     drule gas_path_normal >> simp[allocas_from_def]) >>
  mp_tac (Q.INST [`st` |-> `entry`, `s` |-> `t`, `lo` |-> `0`,
    `G` |-> `J`, `tn` |-> `tz`]
    (SPEC_ALL grouped_entry_jump_to_common)) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `landed = jump_to entry.cs_current_bb t` >>
  `!D explicit. gas_origin_ptr_path F (D,0,explicit,ctx,fn,PG)
     (t,J,tz) [] (OK landed,J,tz)` by fs[Abbr `landed`] >>
  `gas_origin_ptr_path F (D,0,explicit,ctx,fn,PG) (s,G,tn) marks (OK landed,J,tz)` by
    metis_tac[gas_origin_ptr_path_append, APPEND_NIL] >>
  `at_point entry landed /\ fresh_vars_wrt entry landed /\
    (!id pair. FLOOKUP landed.vs_allocas id = SOME pair ==> id < entry.cs_next_id)` by
    fs[Abbr `landed`, at_point_def, jump_to_def, fresh_vars_wrt_def, lookup_var_def] >>
  `stmt_state_rel source_horizon ctx fn ce cx es landed /\ selected_registration_frame t tz landed tz` by
    simp[Abbr `landed`, stmt_state_rel_jump_to, selected_registration_frame_def, jump_to_def] >>
  `selected_registration_resources ctx fn site 0 entry landed` by
    (mp_tac (Q.INST [`sb` |-> `entry`,`t` |-> `landed`,`H` |-> `J`,
       `u` |-> `tz`,`horizon` |-> `source_horizon`,`ee` |-> `es`]
       (SPEC_ALL grouped_entry_resources_path)) >>
     impl_tac >- fs[at_point_def] >>
     disch_then ACCEPT_TAC) >>
  fs[Abbr `landed`]
QED
