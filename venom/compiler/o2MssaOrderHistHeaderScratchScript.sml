(* Scratch, statement only: MakeSSA's parameter reorder as its own instance of
   the history bundle, from the pre-sort context C0 to ordered_ctx C0.  The
   obligations are hist_thread_walk's own antecedent, instantiated.  The
   Theorem is admitted. *)
Theory o2MssaOrderHistHeaderScratch
Ancestors
  o2RunStagesScratch o1ContractMakeSsaPresortDefs paramLayout o2UnitShapeDefs
  makeSsaOrderCtx makeSsaOrderCuts makeSsaOrderFrame decodeAbortDefs
  frameExecutionHistory o2DseStale ptrDiscipline decodeStopReach
  contextCodegenRel venomWf venomInst venomState list
  makeSsaOrder makeSsaOrderControl venomInstIdsProps sorting

Theorem make_ssa_order_wf_function:
  wf_function fn ==> wf_function (ordered_fn fn)
Proof
  simp[wf_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       make_ssa_order_block_label, fn_has_entry_def, MEM_MAP, PULL_EXISTS] >>
  strip_tac >> conj_tac >- metis_tac[make_ssa_order_block_well_formed] >>
  conj_tac
  >- (fs[fn_succs_closed_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
         make_ssa_order_block_label, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> rename1 `MEM succ (bb_succs (make_ssa_order_block bb))` >>
      `bb_well_formed bb` by metis_tac[] >>
      `bb_succs (make_ssa_order_block bb) = bb_succs bb` by
        metis_tac[bb_well_formed_def, bb_succs_make_ssa_order_block] >>
      metis_tac[]) >>
  fs[fn_inst_ids_distinct_def, GSYM fn_insts_blocks_map_id] >>
  mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`] make_ssa_order_insts_perm) >>
  metis_tac[PERM_MAP, ALL_DISTINCT_PERM]
QED

val (hist_obligations, _) = dest_imp (concl hist_thread_walk);

fun hist_inst pairs =
  let
    val fvs = free_vars hist_obligations
    fun bind (n, r) =
      case List.filter (fn v => fst (dest_var v) = n) fvs of
        [v] => v |-> Term.inst (match_type (type_of r) (type_of v)) r
      | _ => raise mk_HOL_ERR "o2MssaOrderHistHeaderScratch" "hist_inst" n
  in
    rhs (concl (QCONV (DEPTH_CONV BETA_CONV)
      (subst (map bind pairs) hist_obligations)))
  end;

val no_stop = ``\G tn fn (i:instruction) s. ~decode_stop G tn fn s``;

(* The earlier-stop arm of the other bundles, by name. *)
val prior_stop = ``\stk PG G tn fn j t hs (h:(instruction # venom_state) list).
  ?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))``;

(* ps: the parameters the target has run and the source has not. *)
val order_pair_B = ``\stk PG G tn fn (i:instruction) s
    stk' PG' G' tn' fn' (j:instruction) t.
  PG' = PG /\ MEM fn C0.ctx_functions /\ fn' = ordered_fn fn /\
  (?ps. make_ssa_order_cut fn s t ps /\
        G' = make_ssa_param_provenance ps PG G /\
        tn' = make_ssa_param_taint ps tn) /\
  LIST_REL (make_ssa_order_suspended C0) stk stk'``;

(* The pair with histories: equal stale sets in the frame and at every saved
   caller, empty while the two orders differ. *)
val order_pair_P = ``\stk PG G tn fn (i:instruction) s hs h
    stk' PG' G' tn' fn' (j:instruction) t hs' h'.
  (PG' = PG /\ MEM fn C0.ctx_functions /\ fn' = ordered_fn fn) /\
  (?ps. make_ssa_order_cut fn s t ps /\
        G' = make_ssa_param_provenance ps PG G /\
        tn' = make_ssa_param_taint ps tn /\
        (ps <> [] \/ is_param_opcode j.inst_opcode ==>
         dse_stale_vars fn PG h = {})) /\
  dse_stale_vars fn' PG' h' = dse_stale_vars fn PG h /\
  LIST_REL (\(f,h0) (f',h0').
      make_ssa_order_suspended C0 f f' /\
      dse_stale_vars f'.cf_fn f'.cf_params h0' =
      dse_stale_vars f.cf_fn f.cf_params h0)
    (ZIP (stk,hs)) (ZIP (stk',hs'))``;

val order_steps = hist_inst
  [("C", ``C0:venom_context``), ("C'", ``ordered_ctx C0``),
   ("vs'", ``vs:venom_state``), ("Qsrc", no_stop), ("Qtgt", no_stop),
   ("B", order_pair_B),
   ("X", ``\G tn fn (j:instruction) (t:venom_state). F``),
   ("Ex", prior_stop), ("P", order_pair_P)];

(* The premises are make_ssa_presort_param_layout's: C0's layout, its
   well-formedness and its once-visited entry block come from them. *)
Theorem make_ssa_order_hist_thread_steps:
  o1_ctx_shape_at ShapeO2 C /\ EVERY param_layout_ok C.ctx_functions /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  ^order_steps
Proof
  cheat
QED

(* Instance line: matching the walk's antecedent against the conclusion gives
   back the choices above. *)
val () =
  let
    val tm = snd (dest_imp (concl make_ssa_order_hist_thread_steps))
  in
    if aconv tm order_steps then
      print ("INSTANCE make_ssa_order_hist_thread_steps\n" ^
             term_to_string (concl make_ssa_order_hist_thread_steps) ^ "\n")
    else raise mk_HOL_ERR "o2MssaOrderHistHeaderScratch"
           "make_ssa_order_hist_thread_steps" "not the bundle's term"
  end;
