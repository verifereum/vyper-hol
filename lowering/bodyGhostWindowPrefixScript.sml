(* Transport local pointer windows when a store changes the dead prefix. *)
Theory bodyGhostWindowPrefix
Ancestors
  bodyPtrBytestringBuiltinsWindowGhost bodyPtrDefs ptrDiscipline
  compileEnv valueEncodingDefs pred_set venomState loweringStateRelDefs

Theorem ghost_inv_at_local_window_with_dead_prefix:
  ghost_inv_at D lo d ce cx es G tn s /\ local_ptrs_rel fn ce es.scopes s /\
  local_ptrs_reserved ce sa /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x w. not_fresh_at sa x /\ lookup_var x s = SOME w ==> lookup_var x q = SOME w) /\
  (!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G x /\
    op_taint tf (Var x) = op_taint tn (Var x)) /\
  (!name b len. local_region ce es.scopes s name b len ==>
     mem_bytes_at b len q.vs_memory = mem_bytes_at b len s.vs_memory) /\
  tf.t_mem SUBSET tn.t_mem /\ ee.scopes = es.scopes /\
  stor_taint_ok_at D tf q /\
  (!i. i < lo /\ i IN tf.t_mem ==>
    imm_section_dead_mods ce (mem_bytes_at 0 lo q.vs_memory) i) /\
  allocas_from lo q /\ lo <= q.vs_alloca_next ==>
  ghost_inv_at D lo d ce cx ee Gf tf q
Proof
  strip_tac >>
  `ghost_inv_at D 0 d ce cx es G tn s` by
    (fs[ghost_inv_at_def, allocas_from_def] >> metis_tac[]) >>
  `ghost_inv_at D 0 d ce cx ee Gf tf q` by
    (irule (Q.INST [`lo` |-> `0`] ghost_inv_at_local_window_transport) >>
     simp[allocas_from_def] >>
     qexistsl_tac [`G`,`es`,`fn`,`s`,`sa`,`tn`] >>
     simp[SUBSET_DEF] >>
     reverse conj_tac >- simp[mem_bytes_at_def] >>
     rpt strip_tac >> fs[SUBSET_DEF] >> metis_tac[]) >>
  fs[ghost_inv_at_def] >> metis_tac[local_ptrs_reserved_def]
QED
