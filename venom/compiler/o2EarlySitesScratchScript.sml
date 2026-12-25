(*
 * Scratch statement: step 0 of the early separation adapter, over the
 * definitions on main and concluding the sites fact at every frame entry,
 * the form LoadElimination's early row takes (inputs of 17 and 26).  The
 * proof is `cheat`: a statement only, not a result.
 *)
Theory o2EarlySitesScratch
Ancestors
  o2DseStale o2PtrRunDriver o2PtrRow unitMemInv o2PassContract o1PassContract
  ptrDiscipline o2DynRootsDefs loadElimSites venomWf list

(* Suppliers, all at the pass input.  Pointer run, raw memory and o2_ptr_ok:
   src_inv_of retaint o2_ptr_ok.  Stale run: the early stale row.  wf_ssa: row
   o2_fn_row at 16 and 25.  The three clauses on vs: o1_run_state_ok, of
   which only ~cc_static is left out. *)
Theorem o2_early_le_sites_ok:
  o1_ctx_shape_at ShapeO2 C /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  ptr_run_ok retaint lo C vs /\ mem_inv raw_mem_ok C vs /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ o2_stale_run_ok C vs /\
  EVERY wf_ssa C.ctx_functions /\
  frame_reachable_while retaint (\G tn fn inst u. T) vs C stk PG G tn fn inst u /\
  fn_entry_state fn u ==>
  le_sites_ok C fn u
Proof
  cheat
QED
