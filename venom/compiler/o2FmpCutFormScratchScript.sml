(*
 * Scratch, statements only: FmpLowering at position 38 with the static
 * invariant known only until the source run has read n gas readings.  Every
 * Theorem whose proof is `cheat` is a statement, not a result.
 *
 * The texts follow fmp_stretch_fn_rel, per function with the callees at
 * form 56.  The pointer clause is the weaker one of o2FmpCallScalarScratch.
 *)
Theory o2FmpCutFormScratch
Ancestors
  o2LoweredRowScratch o2FmpCallScalarScratch o2FmpBlockEntry
  fmpStageOpBase fmpStageTermSimJump decodeStopReach decodeAbortDefs
  ptrStaticDiscipline contextActiveInstProps unitShapeDefs o2UnitShapeDefs
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs
  o2PassContract o1PassContract o1SafeUpto o1PassLift fmpStageRel
  gasEventPadding gasCount gasEvents contextRawReachable contextCodegenRel
  o2FnRowCheck paramLayout callLayoutDefs fcgDefs loadElimSites
  unitMemInv ptrDiscipline passSimulationDefs o1LowerDloadRelocationKernel
  venomPassSchedule venomExecSemantics venomWf venomInst venomState list

val form = ``form : num -> string -> ir_function``;

(* ===== The premises ===== *)

(* fmp_stage_input with each run fact asked only inside the cut, and with
   the weaker pointer clause. *)
val input_cut = ``
  \D (X:venom_context) (vs:venom_state).
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
                all_reachable fn /\ fn_defs_reach_uses fn /\
                fn_phis_cover_preds fn /\ ssa_form fn) X.ctx_functions /\
    fmp_free_ctx X /\ (?names. callee_first names X.ctx_functions) /\
    taint_within_upto F D n X vs /\
    mem_inv (\ctx fn inst s. gas_cut n vs s ==> static_mem_ok eom ctx fn inst s)
      X vs /\
    (!entry out.
       X.ctx_entry = SOME entry /\ lookup_function entry X.ctx_functions = SOME out ==>
       (!lbl bound. FLOOKUP out.fn_bb_eom lbl = SOME bound ==> bound <= eom) /\
       (!stk PG G tn fn inst s bound.
          frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
            vs X stk PG G tn fn inst s /\ gas_cut n vs s /\
          FLOOKUP out.fn_bb_eom
            (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) =
            SOME bound ==>
          decode_stop G tn fn s \/ access_ok bound G fn inst s)) /\
    ?P. EVERY (fn_static_o2_ptr_ok P) X.ctx_functions /\
        !stk PG G tn fn inst s.
          frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
            vs X stk PG G tn fn inst s /\ gas_cut n vs s ==>
          ptr_state_ok eom G tn fn inst s \/ decode_stop G tn fn s``;

(* fmp_stretch_root over input_cut. *)
val root_cut = ``
  \D (X:venom_context) (X':venom_context) gs.
    dead_wf D /\ o1_ctx_shape_at ShapeO2 X /\ X'.ctx_entry = X.ctx_entry /\
    o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
    code_layout_valid vs' /\
    ^input_cut D X (fmp_src_root vs' fmp gs) /\
    fmp_variant_room (SOME fmp) X' vs' /\
    max_live_eom X = SOME eom /\ max_live_eom X' = SOME eom``;

(* A source and a target entry of g, related as the stretch relates them.
   The two fillings agree on the readings inside the cut: p was read before
   the entry. *)
val entry_cut = ``
  \del X X' g g' D gs sm lo stk PG G tn p fl ei s t.
    ^root_cut D X X' gs /\
    fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
      sm lo stk PG G tn p fl g g' ei s t /\
    (!fuel. gas_event_pad del (TAKE (n - LENGTH p) (gas_events_blocks fuel X g s))
              s.vs_gas_readings t.vs_gas_readings)``;

(* ===== The two conclusions, for one function ===== *)

(* A run that never reaches the cut is related as in fmp_stretch_fn_rel.
   Up to the cut, the target's gas events are the source's without the
   deleted ones. *)
fun fn_rel_cut del X X' g g' = ``
  !D gs sm lo stk PG G tn p fl ei s t.
    ^(list_mk_comb (entry_cut, [del, X, X', g, g']))
      D gs sm lo stk PG G tn p fl ei s t ==>
    ((!fuel. LENGTH p + LENGTH (gas_events_blocks fuel ^X ^g s) < n) /\
     (!fuel. (?ir u. run_blocks fuel ^X ^g s = IntRet ir u) \/
             (?u. run_blocks fuel ^X ^g s = Halt u) ==>
        DROP (gas_count_blocks fuel ^X ^g s) s.vs_gas_readings =
        DROP (LENGTH (FILTER (\e. ~^del e) (gas_events_blocks fuel ^X ^g s)))
          t.vs_gas_readings) ==>
     runs_rel
       (fmp_stretch_res D ^X (fmp_src_root vs' fmp (p ++ s.vs_gas_readings))
          eom sm fl stk ^g)
       (\fuel. run_blocks fuel ^X ^g s) (\fuel. run_blocks fuel ^X' ^g' t) /\
     !fuel fuel'.
       ((?ir u. run_blocks fuel ^X ^g s = IntRet ir u) \/
        (?u. run_blocks fuel ^X ^g s = Halt u)) /\
       ((?ir u. run_blocks fuel' ^X' ^g' t = IntRet ir u) \/
        (?u. run_blocks fuel' ^X' ^g' t = Halt u)) ==>
       gas_events_blocks fuel' ^X' ^g' t =
         FILTER (\e. ~^del e) (gas_events_blocks fuel ^X ^g s)) /\
    !fuel k.
      k <= LENGTH (gas_events_blocks fuel ^X ^g s) /\ LENGTH p + k <= n ==>
      ?fuel' extra.
        gas_events_blocks fuel' ^X' ^g' t =
          FILTER (\e. ~^del e) (TAKE k (gas_events_blocks fuel ^X ^g s)) ++ extra``;

(* A state v of the target run inside its cut.  If the source run reaches the
   cut, the target's cut is the number of events kept before it; else every
   state is inside. *)
fun inside_cut del X g v = ``
  !fuel. n <= LENGTH (p:bytes32 list) + LENGTH (gas_events_blocks fuel ^X ^g s) ==>
    LENGTH (FILTER (\e. ~^del e)
      (TAKE (n - LENGTH p) (gas_events_blocks fuel ^X ^g s))) <=
      LENGTH t.vs_gas_readings /\
    gas_cut (LENGTH (FILTER (\e. ~^del e)
      (TAKE (n - LENGTH p) (gas_events_blocks fuel ^X ^g s)))) t ^v``;

(* The lowered memory fact at every state reached inside the target's cut,
   callees included. *)
fun row_cut del X X' g g' = ``
  !D gs sm lo stk PG G tn p fl ei s t.
    ^(list_mk_comb (entry_cut, [del, X, X', g, g']))
      D gs sm lo stk PG G tn p fl ei s t ==>
    !s1 fn inst v.
      enters_block ^g' t s1 /\ frag_reachable ^X' ^g' s1 fn inst v /\
      (^(inside_cut del X g ``v:venom_state``)) ==>
      lowered_mem_fact eom ^X' fn inst v``;

(* ===== A visit inside the cut ===== *)

(* p is what the source run has read before the visit and zs0 what is left of
   the filling gf there, as in fmp_handoff_reach_fixed. *)
Theorem fmp_cut_variant_visit:
  (gf = p ++ zs0 \/ zs0 = [] /\ isPREFIX gf p) /\ LENGTH p < n ==>
  gas_cut n (fmp_src_root vs' fmp gf) (s with vs_gas_readings := zs0)
Proof
  rw[gas_cut_def, fmp_src_root_def] >>
  imp_res_tac rich_listTheory.IS_PREFIX_LENGTH >> fs[LENGTH_APPEND] >> decide_tac
QED

(* fmp_stretch_jump_operands over root_cut, at a visit inside the cut. *)
Theorem fmp_stretch_jump_operands_cut:
  ^root_cut D X X' gf /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn g bi sb /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       g bi (sb with vs_gas_readings := zs0)) /\
  gas_cut n (fmp_src_root vs' fmp gf) (sb with vs_gas_readings := zs0) /\
  active_inst g bi sb /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) (fmp_frame_base (w2n fmp) stk) elo lo restored g g' PG G tn.t_var sb tb /\
  MEM op bi.inst_operands /\ eval_operand op sb = SOME x ==>
  eval_operand op tb = SOME x
Proof
  BETA_TAC >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `wf_function g /\ opaque_use_ok g` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def, fn_shape_ok_at_def]) >>
  `frame_reachable_while F (\G tn g i s. ~decode_stop G tn g s)
     (fmp_src_root vs' fmp gf) X stk1 PG G tn g bi (sb with vs_gas_readings := zs0) /\
     ~decode_stop G tn g (sb with vs_gas_readings := zs0)` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `all_reachable g` by fs[EVERY_MEM] >>
  rename1 `EVERY (fn_static_o2_ptr_ok P) X.ctx_functions` >>
  `taint_ok g tn bi (sb with vs_gas_readings := zs0)` by metis_tac[ptr_state_ok_def] >>
  `taint_ok g tn bi sb` by (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> fs[MEM] >> gvs[taint_ok_def,source_memory_read_ranges_def]) >>
  `FDOM G SUBSET fn_pv P g` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  `ptr_use_static_o2_ok P (fn_pv P g) bi` by
    (mp_tac (Q.INST [`inst` |-> `bi`, `fn` |-> `g`, `P` |-> `P`]
       fmp_static_use_retained) >>
     impl_tac >- (fs[EVERY_MEM, MEM] >> metis_tac[active_inst_mem_fn_insts]) >>
     simp[]) >>
  drule_all fmp_frame_jump_operand >> simp[]
QED

(* ===== Position 38 ===== *)

val del = ``del : string # num -> bool``;
val own = ``\e:string # num. FST e <> g /\ ^del e``;
val X = ``all_at C ^form 37``;
val X' = ``stretch_ctx C ^form 38 g``;

(* The FmpLowering step of g, as in fmp_handoff, with the callees' summaries
   at the same cut. *)
val step_cut = ``
  MEM g (ctx_fn_names C) /\
  (form 37 g).fn_name = g /\ (form 38 g).fn_name = g /\
  lookup_function g ^X.ctx_functions = SOME (form 37 g) /\
  lookup_function g ^X'.ctx_functions = SOME (form 38 g) /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp (form 37 g) out /\
  out.fpo_function = form 38 g /\
  fmp_lowering_view ^X' (form 37 g) observed /\
  (!nm h. MEM nm (fn_invoke_targets (form 37 g)) /\
          lookup_function nm ^X.ctx_functions = SOME h ==>
     ?h'. lookup_function nm ^X'.ctx_functions = SOME h' /\
          LENGTH (fn_user_param_insts h') = LENGTH (fn_user_param_insts h) /\
          (?sig. h'.fn_fmp_signature = SOME sig /\ ~sig.fms_publishes) /\
          ^(fn_rel_cut del X X' ``h:ir_function`` ``h':ir_function``))``;

Theorem fmp_handoff_cut:
  ^step_cut ==> ^(fn_rel_cut own X X' ``^form 37 g`` ``^form 38 g``)
Proof
  cheat
QED

Theorem fmp_lowering_lowered_row_cut:
  ^step_cut /\
  (!nm h h'. MEM nm (fn_invoke_targets (form 37 g)) /\
             lookup_function nm ^X.ctx_functions = SOME h /\
             lookup_function nm ^X'.ctx_functions = SOME h' ==>
     ^(row_cut del X X' ``h:ir_function`` ``h':ir_function``)) ==>
  ^(row_cut own X X' ``^form 37 g`` ``^form 38 g``)
Proof
  cheat
QED

(* ===== Position 56 ===== *)

(* The deletion set of o2_stretch_stage, as in o2LoweredRowScratch. *)
val removed_gas = ``
  \e:string # num.
     ?p. MEM p [45n; 50; 55] /\
         ~?i. MEM i (fn_insts (^form p (FST e))) /\ i.inst_id = SND e``;

(* fmp_prune_lowered_row over row_cut, at the same n: FmpPrune deletes no
   GAS, so both sides keep the same events.  Generalises that text, which is
   not on main.  Read by the callees' premise of fmp_lowering_lowered_row_cut,
   whose callees are at form 56. *)
Theorem fmp_prune_lowered_row_cut:
  MEM g (ctx_fn_names C) /\
  (!q h. 37 <= q /\ q <= 56 /\ MEM h (ctx_fn_names C) ==>
     (form q h).fn_name = h) /\
  (!q. 37 <= q /\ q <= 56 ==>
     callee_first names (MAP (form q) (ctx_fn_names C))) /\
  fn_pass_step rpolicy (EL 55 o2_fn_passes) observed sp (form 55 g) out /\
  out.fpo_function = form 56 g /\
  (!q. 55 <= q /\ q <= 56 ==>
     o1_fn_shape_at ShapeO2 (stretch_ctx C form q g) (form q g) /\
     o2_fn_row_djmp_inv q (form q g)) /\
  (!h. MEM h (ctx_fn_names C) ==> o2_fn_row_djmp_inv 56 (form 56 h)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form 55 g).ctx_functions /\
  param_layout_ok (form 55 g) /\
  (!nm. MEM nm (ctx_fn_names C) /\ MEM g (fn_invoke_targets (form 37 nm)) ==>
     LENGTH (fn_user_param_insts (form 56 g)) =
       LENGTH (fn_user_param_insts (form 37 g))) /\
  ^(row_cut removed_gas X ``stretch_ctx C ^form 55 g`` ``^form 37 g`` ``^form 55 g``) ==>
  ^(row_cut removed_gas X ``stretch_ctx C ^form 56 g`` ``^form 37 g`` ``^form 56 g``)
Proof
  cheat
QED

(* ===== The stretch's conclusion ===== *)

(* The premises of o2_stretch_lowered_row, read off that text, without its
   last one, the site fact on whole runs. *)
val (stretch, gap) =
  dest_conj (#1 (dest_imp (concl (SPEC_ALL o2_stretch_lowered_row))));
val static_stretch = list_mk_conj (#1 (front_last (strip_conj stretch)));

(* removed_gas with g's own readings counted at form q. *)
val removed_upto = ``
  \e:string # num.
     if FST e = g then ~?i. MEM i (fn_insts (^form q g)) /\ i.inst_id = SND e
     else ^removed_gas e``;

(* o2_stretch_lowered_row at a cut.  The site fact at LoadElimination's and
   CSE's inputs is asked on the visits inside the cut, from the entries related
   at that cut; its supplier is the filter step from the whole-run fact, as in
   mid_lowered_row_cut. *)
Theorem o2_stretch_lowered_row_cut:
  ^static_stretch /\ ^gap /\
  (!q g. MEM q [43; 52] /\ MEM g (ctx_fn_names C) ==>
     !D gs sm lo stk PG G tn p fl ei s t.
       ^(list_mk_comb (entry_cut,
           [removed_upto, X, ``stretch_ctx C ^form q g``,
            ``^form 37 g``, ``^form q g``]))
         D gs sm lo stk PG G tn p fl ei s t ==>
       !fuel vs.
         vs = FILTER (\(e,fn,inst,v).
                        ^(inside_cut removed_upto X ``^form 37 g`` ``v:venom_state``))
                (o2DynRootsDefs$frame_visits []
                   (dftGasFromListTraceDefs$trace_function fuel
                      (stretch_ctx C form q g) (form q g) t)) ==>
         dyn_sep vs /\
         (!k. k < LENGTH vs ==> le_static_sites_ok (form q g) vs k) /\
         EVERY (\(e,fn,inst,v). le_static_access_ok (form q g) inst v) vs) ==>
  !g. MEM g (ctx_fn_names C) ==>
      ^(row_cut removed_gas X ``stretch_ctx C ^form 56 g``
          ``^form 37 g`` ``^form 56 g``)
Proof
  cheat
QED
