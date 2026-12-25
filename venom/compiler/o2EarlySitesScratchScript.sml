(*
 * Scratch statements: step 0 of the early separation adapter, over the
 * definitions on main and concluding the sites fact at every frame entry,
 * the form LoadElimination's early row takes (inputs of 17 and 26) and, at
 * the state CSE's input runs from, the form CSE takes (input of 34); before
 * them the facts between their premises and that conclusion.  Each proof is
 * `cheat`: statements only, not results.
 *)
Theory o2EarlySitesScratch
Ancestors
  o2DseStale o2PtrRunDriver o2PtrRow unitMemInv o2PassContract o1PassContract
  ptrDiscipline o2DynRootsDefs o2FmpLoweringHandoffDefs loadElimSites
  contextRawReachable venomWf venomExecSemantics venomState list

val visits = ``frame_visits [] (trace_function fuel C fn u)``;

(* The premises of both sites texts but the start state's: the shape, the
   functions' rows and the three run facts, at the state the run starts
   from. *)
val rows = ``
  o1_ctx_shape_at ShapeO2 C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY (o2_ptr_ok P) C.ctx_functions``;

(* ===== From the premises to the visits ===== *)

(* A visit of the frame entered at u is a state of the same frame: in the raw
   relation, the one mem_inv reads, and in the relation with any Q, unless the
   run comes to a state where Q fails.  At Q = ~decode_stop it is the relation
   ptr_run_ok reads.  The converse is frame_history_trace_prefix
   (o2HistoryTraceBridge). *)
Theorem o2_frame_visit_reachable:
  o1_ctx_shape_at ShapeO2 C /\
  frame_reachable_while retaint Q vs C stk PG G tn fn inst u /\
  fn_entry_state fn u /\ MEM (e,f,i,t) ^visits ==>
  f = fn /\ raw_reachable vs C fn i t /\
  ((?G' tn'. frame_reachable_while retaint Q vs C stk PG G' tn' fn i t) \/
   ?stk' PG' G' tn' f' i' t'.
     frame_reachable_while retaint Q vs C stk' PG' G' tn' f' i' t' /\
     ~Q G' tn' f' i' t')
Proof
  cheat
QED

(* The one allocation the analysis gives an operand variable is the site the
   run's provenance gives it and the region the state's table has under that
   id.  The analysis's result is a term here and is not unfolded.  Reader:
   le_static_access_ok, whose hypotheses on v these are; access_ok then puts
   the access inside the site. *)
Theorem o2_visit_allocation_region:
  ^rows /\ o1_initial_state_ok vs /\ ptr_run_ok retaint lo C vs /\
  frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  MEM (Var v) inst.inst_operands /\ IS_SOME (eval_operand (Var v) s) /\
  bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) delta] /\
  ~bp_may_include_untracked_root (dfg_build_function fn)
    (bp_analyze (cfg_analyze fn) fn) [] v /\
  ~allocation_is_dynamic (dfg_build_function fn) (Allocation aid) ==>
  ?b z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP s.vs_allocas aid = SOME (b,z)
Proof
  cheat
QED

(* The site of every generation is at or above the initial free memory pointer.
   o2_ptr_ok leaves out BUMP, so each is a DALLOCA's, at the free memory
   pointer of its visit, which raw_mem_ok keeps above the initial one.  Reader:
   the last clause of le_static_sites_ok, with allocas_below_fmp. *)
Theorem o2_dalloca_sites_above_initial_fmp:
  ^rows /\ mem_inv raw_mem_ok C vs /\
  frame_reachable_while retaint (\G tn fn inst u. T) vs C stk PG G tn fn inst u /\
  fn_entry_state fn u /\ k < LENGTH ^visits /\
  EL k ^visits = (e,f,i,t) /\
  FLOOKUP (roots_at ^visits k).re_sites (a,n) = SOME (b,z) ==>
  w2n t.vs_initial_fmp <= b
Proof
  cheat
QED

(* Generated accesses stay in their sites, and two generations with later
   accesses have disjoint ones: the first clause of le_sites_ok at a frame
   entry of the run. *)
(* o2_stale_run_ok is at retaint F, the reached frame at any: hold it at F. *)
Theorem o2_early_dyn_sep:
  ^rows /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  ptr_run_ok retaint lo C vs /\ mem_inv raw_mem_ok C vs /\
  o2_stale_run_ok C vs /\
  frame_reachable_while retaint (\G tn fn inst u. T) vs C stk PG G tn fn inst u /\
  fn_entry_state fn u ==>
  dyn_sep ^visits
Proof
  cheat
QED

(* ===== The sites facts ===== *)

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

(* The same at CSE's input, 33.  RemoveUnused before 28 and 33 deletes GAS, so the run
   there starts from w, which is vs with other readings.  The start state's
   clauses are vs's, as the walk has them; the run facts are w's.  The premise
   is the one cse_whole_context_sim asks, at retaint = F. *)
Theorem o2_cse_le_sites_ok:
  ^rows /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\ gas_variant vs w /\
  ptr_run_ok F lo C w /\ mem_inv raw_mem_ok C w /\ o2_stale_run_ok C w /\
  frame_reachable_while F (\G tn fn inst u. T) w C stk PG G tn fn inst u /\
  fn_entry_state fn u ==>
  le_sites_ok C fn u
Proof
  cheat
QED
