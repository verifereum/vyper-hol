(*
 * Scratch statements: the SimplifyCFG run legs at rows 6, 12 and 22 over
 * the visit pair, and the bridges between visits and frames.  Every Theorem
 * here is a statement only, its proof is `cheat`.
 *)
Theory o2ScfgVisitLegsScratch
Ancestors
  o2ScfgVisitRunScratch o2RunStagesScratch o2DynSepTransport
  frameExecutionHistory o1ContractSimplifyCfgSrcFrame
  o2PtrRunDriver o2PtrRow o1PassContract
  o2PassContract ptrDiscipline o1PassLift venomInst venomState
  venomExecSemantics list rich_list finite_map

val scfg_in = mk_conj (``MEM j [6; 12; 22:num]``,
  fst (dest_imp (concl (SPEC_ALL scfg_run_stage))));

fun visits fuel X f s = ``frame_visits [] (trace_function ^fuel ^X ^f ^s)``;

(* ===== F3: source visits are frames ===== *)

(* Along one activation: once its first visit is a frame under stk, every
   later one is.  The callees in between return, so the ghosts at k exist but
   are not read off the visits. *)
Theorem visit_frame_along:
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  visit_frame vs C stk PG G0 tn0 fn i0 u0 0 ^(visits ``fuel:num`` ``C:venom_context`` ``fn:ir_function`` ``s0:venom_state``) /\
  k < LENGTH ^(visits ``fuel:num`` ``C:venom_context`` ``fn:ir_function`` ``s0:venom_state``) ==>
  ?G tn i s. visit_frame vs C stk PG G tn fn i s k
    ^(visits ``fuel:num`` ``C:venom_context`` ``fn:ir_function`` ``s0:venom_state``)
Proof
  cheat
QED

(* Into a callee: the first visit of the callee is a frame whose stack is the
   caller's visit pushed on the caller's stack. *)
Theorem visit_frame_call:
  o1_ctx_shape_at ShapeO2 C /\
  visit_frame vs C stk PG G tn caller call s k L /\
  call.inst_opcode = INVOKE /\ decode_invoke call = SOME (nm,ops) /\
  lookup_function nm C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
  ^(visits ``fuel:num`` ``C:venom_context`` ``callee:ir_function`` ``cs:venom_state``) <> [] ==>
  ?i u. visit_frame vs C
    (<|cf_fn := caller; cf_inst := call; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|> :: stk)
    (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee i u 0
    ^(visits ``fuel:num`` ``C:venom_context`` ``callee:ir_function`` ``cs:venom_state``)
Proof
  cheat
QED

(* A target frame's source frame: matched, or the partner of a repaired
   PHI. *)
Definition scfg_run_frame_def:
  scfg_run_frame stk PG G tn f i s stk' PG' G' tn' f' i' s' <=>
    scfg_run_pair stk PG G tn f i s stk' PG' G' tn' f' i' s' \/
    scfg_run_partner stk PG G tn f i s stk' PG' G' tn' f' i' s'
End

val frames_back = ``
  !stk' PG' G' tn' f' i' s'.
    frame_reachable F vs C' stk' PG' G' tn' f' i' s' ==>
    ?stk PG G tn f i s.
      frame_reachable F vs C stk PG G tn f i s /\
      scfg_run_frame stk PG G tn f i s stk' PG' G' tn' f' i' s'``;

(* scfg_run_visit_sim_stage read at frames. *)
Theorem scfg_run_frames_back:
  ^scfg_in ==> ^frames_back
Proof
  cheat
QED

(* SimplifyCFG keeps the entry label, under the run stage's fn_ok, which
   scfg_fn_ok_weak_ssa gives at 6, 12 and 22.  simplify_cfg_fn_correct through
   fn_bisim_def asks fn_shape_ok, which ShapeO2 does not give; the landed
   o2_simplify_cfg_structural gives the output's shape, whose entry label is
   the function's name. *)
Theorem simplify_cfg_fn_entry_label_o2:
  o1_fn_shape_at ShapeO2 ctx fn /\ simplify_cfg_fn_ok fn ==>
  fn_entry_label (simplify_cfg_fn fn) = fn_entry_label fn
Proof
  cheat
QED

(* Admitted, by statement only; the supplier's proof is the glue from the visit
   simulation to a plainly reachable source frame in scfg_run_frame, then one
   citation of this text. *)
Theorem scfg_run_frame_pullback_or_stopped:
  ^scfg_in /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C'
    stk' PG' G' tn' f' i' s' /\
  frame_reachable F vs C stk PG G tn f i s /\
  scfg_run_frame stk PG G tn f i s stk' PG' G' tn' f' i' s' ==>
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    scfg_run_frame stk' PG' G' tn' f' i' s'
Proof
  cheat
QED

(* The same simulation read at the frames before a stop: the two legs'
   pulls_back, as ru_keep_pulls_back gives RemoveUnused's.  The simulation is
   scfg_run_visit_sim_stage's conclusion.

   o1_ctx_shape_at ShapeO2 C' is the input shape of the following position.
   At each of the three it is the shape conjunct of the landed
   o2_schedule_stages, at the stage after the pass:
   - after 6: stage 7, which ae_run_stage_same asks at 7;
   - after 12: stage 13, which ae_run_stage_same asks at 13;
   - after 22: stage 23, the input of InternalReturnCopyForwarding, which has
     no run stage in o2_run_stage_family. *)
Theorem scfg_run_pulls_back:
  o1_ctx_shape_at ShapeO2 C' /\ ^scfg_in /\
  (!nm f f' s.
     lookup_function nm C.ctx_functions = SOME f /\
     lookup_function nm C'.ctx_functions = SOME f' /\ fn_entry_state f s ==>
     !fuel'. ?fuel St m.
       scfg_run_visit_sim vs C C' St m
         ^(visits ``fuel:num`` ``C:venom_context`` ``f:ir_function`` ``s:venom_state``)
         ^(visits ``fuel':num`` ``C':venom_context`` ``f':ir_function`` ``s:venom_state``)) ==>
  pulls_back F vs vs C C' scfg_run_frame
Proof
  cheat
QED

(* ===== F2: the run legs ===== *)

(* src_inv_of F's pointer conjunct at C'.  pulls_back is
   driver_ptr_run_carry's, over the frames before a stop: scfg_run_pulls_back.
   frames_back speaks of all frames and does not give it. *)
Theorem scfg_run_ptr_leg:
  ^scfg_in /\ pulls_back F vs vs C C' scfg_run_frame ==>
  ?lo. fixed_region_reserved lo C' /\ ptr_discipline_of F o2_ptr_ok lo C' vs
Proof
  cheat
QED

val (taint_frames, _) =
  dest_conj (rhs (concl (Q.SPECL [`F`,`D`,`C'`,`vs`] taint_within_def)));

(* taint_within F D C' vs, its frame conjunct. *)
Theorem scfg_run_taint_leg:
  ^scfg_in /\ ^frames_back ==> ^taint_frames
Proof
  cheat
QED

(* What gives its final_taint conjunct: the source halts too, with the same
   taints, in an agreeing state.  O1's is scfg_context_trace_final_taint_back. *)
Theorem scfg_run_final_taint_back:
  ^scfg_in /\ ^frames_back /\ final_taint F vs C' t_h tn R ==>
  ?s_h. final_taint F vs C s_h tn R /\ scfg_data_agree s_h t_h
Proof
  cheat
QED

(* src_inv_of F's three memory rows at C'. *)
Theorem scfg_run_mem_leg:
  ^scfg_in /\ pulls_back F vs vs C C' scfg_run_frame ==>
  mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  cheat
QED
