(*
 * Scratch statement: an access of the readonly pass's own input that overlaps
 * a located copy's source read is a write the pass's alias analysis pairs with
 * that read.  STATED, NOT PROVED.
 *
 * C is the context the readonly pass observes at one name.  Its shape, its
 * reachability, mem_inv raw_mem_ok and the pointer row are conclusions of
 * o2_ircf_name_src_run (o2WalkSrcInv), the row through
 * ptr_discipline_of_run_ok and fn_ptr_ok_o2.  Position 24 has the last two
 * from o2_prefix_forwarding.  The conclusion is the alias premise of
 * ricf_event_intervening_endpoint_exclusion.
 *)
Theory o2RicfAlignmentScratch
Ancestors
  readonlyInvokeCopyFwdProtectionLifetime readonlyInvokeCopyFwdProtection
  readonlyInvokeCopyFwdHistory readonlyInvokeCopyFwdPlan
  invokeCopyFwdCommonDefs
  o2PtrRow taintAgreeReadWindow ptrDiscipline o2PassContract o1PassContract
  unitMemInv contextCodegenRel codegenRel cfgWf venomWf
  memAliasDefs basePtrDefs venomEffects venomExecSemantics venomState venomInst
  list pred_set finite_map

(* The states a visit prefix passes from a reachable copy are reachable in the
   same frame.  STATED, NOT PROVED. *)
Theorem ricf_visit_prefix_reachable:
  frame_reachable F vs C stk PG G0 tn0 fn copy t /\
  ~is_terminator copy.inst_opcode /\ copy.inst_opcode <> INVOKE /\
  step_inst fuel C copy t = OK t' /\
  ricf_visit_prefix C fn PG (step_prov PG G0 copy t') (step_taint copy t t' tn0)
    (t' with vs_inst_idx := SUC t.vs_inst_idx) [] PG G tn fn s /\
  active_inst fn inst s ==>
  frame_reachable F vs C stk PG G tn fn inst s
Proof
  cheat
QED

Theorem ricf_intervening_write_aliased:
  ricf_located_event ctx0 fn log round b es prefix e current /\
  ctx0 = icf_build_ctx fn_meta fns rma fn /\
  copy = ricf_event_copy e (EL b fn.fn_blocks) /\
  o1_ctx_shape_at ShapeO2 C /\ all_reachable fn /\ fn_inst_ids_distinct fn /\
  vs.vs_allocas = FEMPTY /\ mem_inv raw_mem_ok C vs /\
  ptr_discipline_of F (\P fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn) lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    stk PG G0 tn0 fn copy t /\
  t.vs_current_bb = (EL b fn.fn_blocks).bb_label /\
  t.vs_inst_idx = e.rfe_index /\
  step_inst fuel C copy t = OK t' /\
  ricf_visit_prefix C fn PG (step_prov PG G0 copy t') (step_taint copy t t' tn0)
    (t' with vs_inst_idx := SUC t.vs_inst_idx) [] PG G tn fn s /\
  active_inst fn inst s /\
  access_ok lo G0 fn copy t /\ ~in_revert_forward fn t /\
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  Eff_MEMORY IN
    write_effects (EL s.vs_inst_idx current.bb_instructions).inst_opcode /\
  MEM (roff,rlen) (source_memory_read_ranges copy t) /\
  MEM (off,len) (source_memory_write_ranges inst s) /\
  roff <= byte /\ byte < roff + rlen /\ off <= byte /\ byte < off + len ==>
  ma_may_alias e.rfe_ctx.icf_aliases
    (bp_get_read_location e.rfe_ctx.icf_dfg e.rfe_ctx.icf_bp
      (ricf_event_copy e current) AddrSp_Memory)
    (bp_get_write_location e.rfe_ctx.icf_dfg e.rfe_ctx.icf_bp
      (EL s.vs_inst_idx current.bb_instructions) AddrSp_Memory)
Proof
  cheat
QED
