(*
 * Scratch statements: a run aborts exactly when an instruction it reaches
 * does.  Every Theorem whose proof is `cheat` is a statement only.
 *)
Theory o2AbortLift
Ancestors
  simplifyCfgFragments simplifyCfgFramePrefixes venomExecProofs
  requestCutAbortBound dftFinitePacketReachability dftGasFromListTraceDefs
  contextRawReachable contextCodegenRel loadElimOccurrence o1PassContract venomWf
  venomExecSemantics venomInst venomState list

(* ===== Aborts of a run ===== *)

(* From any function's start, for an instruction reached there or inside a
   function it calls.  The reached instruction may itself be an INVOKE. *)
Theorem run_blocks_abort_iff_reached:
  EVERY wf_function C.ctx_functions /\ MEM g C.ctx_functions /\
  s0.vs_inst_idx = 0 /\ s0.vs_prev_bb = NONE ==>
  ((?k. run_blocks k C g s0 = Abort a u) <=>
   ?fn i s k. frag_reachable C g s0 fn i s /\ step_inst k C i s = Abort a u)
Proof
  cheat
QED

(* Right to left inside one function: the reached instruction is in g itself,
   and only g has to be well formed.  An INVOKE that aborts counts as the
   aborting instruction. *)
Theorem le_occ_prefix_abort_run_blocks:
  wf_function g /\ le_occ_prefix C g s0 es i s /\ step_inst k C i s = Abort a u ==>
  ?n. run_blocks n C g s0 = Abort a u
Proof
  strip_tac >>
  `frame_reach C g s0 i s` by metis_tac[le_occ_prefix_forget] >>
  drule_all scfg_frame_reach_decompose >> strip_tac >>
  rename1 `scfg_bprefix C g s0 entry` >>
  rename1 `scfg_iprefix C bb post_phi s` >>
  `exec_block k C bb s = Abort a u` by simp[Once exec_block_def] >>
  `?m. exec_block m C bb post_phi = Abort a u` by
    metis_tac[scfg_iprefix_continue, exec_result_distinct] >>
  `run_blocks (SUC m) C g entry = Abort a u` by
    (gvs[] >> simp[run_blocks_unfold, run_block_def]) >>
  metis_tac[scfg_bprefix_continue, exec_result_distinct]
QED

(* An instruction reached from the entry of the context is reached from the
   start of its entry function.  The converse is raw_reachable_frag_reachable,
   proved and local in runtimeDynamicPeakMemory. *)
Theorem raw_reachable_entry_frag_reachable:
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME g /\
  fn_entry_label g = SOME lbl /\ raw_reachable vs C fn i s ==>
  frag_reachable C g
    (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
    fn i s
Proof
  `!vs C fn i s. raw_reachable vs C fn i s ==>
     !name g lbl. C.ctx_entry = SOME name /\
       lookup_function name C.ctx_functions = SOME g /\ fn_entry_label g = SOME lbl ==>
       frag_reachable C g
         (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
         fn i s` suffices_by metis_tac[] >>
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (gvs[enters_block_def] >> drule_at Any eval_phis_no_prev >>
      simp[] >> strip_tac >> gvs[] >> metis_tac[frag_reachable_start]) >>
  metis_tac[frag_reachable_rules]
QED

(* From the context's run to a function it enters, the entry function or a
   callee: if the context's run never halts exceptionally, neither does the
   function's.  The functions entered are those fn_entry_inv admits, from the
   entry and callee rules of raw_reachable. *)
Theorem run_context_no_exceptional_halt_entry:
  EVERY wf_function C.ctx_functions /\ MEM g C.ctx_functions /\
  fn_entry_state g s0 /\ fn_entry_inv (raw_reachable vs) C g s0 /\
  (!fuel u. run_context fuel C vs <> Abort ExHalt_abort u) ==>
  !fuel u. run_blocks fuel C g s0 <> Abort ExHalt_abort u
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `run_blocks _ _ _ _ = Abort ExHalt_abort _`
    (strip_assume_tac o Q.SPECL [`[]`, `0`] o MATCH_MP (cj 3 shadow_abort_visit_exists)) >>
  rename1 `i.inst_opcode <> INVOKE` >>
  rename1 `step_inst_base i s = Abort ExHalt_abort u` >>
  `raw_reachable vs C fn i s` by metis_tac[cj 3 trace_raw_reachable] >>
  `step_inst 0 C i s = Abort ExHalt_abort u` by simp[step_inst_non_invoke] >>
  drule_all raw_reachable_abort_run_context >> metis_tac[]
QED
