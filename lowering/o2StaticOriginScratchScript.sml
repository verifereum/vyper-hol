(*
 * Scratch statements: the static-write carry of the two passes that owe
 * their own, DeadStoreElimination (positions 29, 30, 31) and
 * LoadElimination (17, 26, 44).  For each, the origin of a state write
 * (every one the output executes, the input executes) at any state the
 * stage contracts quantify over, and the carry at the non-static shadow,
 * which is the origin at vs := static_shadow vs.  Every Theorem whose
 * proof is `cheat` is a statement only, not a result.
 *
 * The origins hold outright: no run of the input needs to terminate, and
 * the halting disjunct of static_shadow_carry is not used.
 *)
Theory o2StaticOriginScratch
Ancestors
  o2StaticStageLift o2PassContract o1PassContract o1PassLift staticShadowDefs
  o2FnRowCheck o2PtrRow o2LateRow o2DseStale loadElimSites ptrDiscipline
  contextRawReachable venomPassSchedule passSimulationDefs
  venomExecSemantics venomState venomInst venomWf list

(* A state write the run of C' from vs comes to is one the run of C from vs
   comes to: the same instruction, in the function of the same name, with
   its operands defined and, for a CALL, the same value operand. *)
val origin = ``
  !g inst t.
    raw_reachable vs C' g inst t /\ static_write_op inst t ==>
    ?fn s.
      raw_reachable vs C fn inst s /\ static_write_op inst s /\
      fn.fn_name = g.fn_name /\
      (inst.inst_opcode = CALL ==>
       eval_operand (EL 2 inst.inst_operands) s =
       eval_operand (EL 2 inst.inst_operands) t)``

fun applied inv =
  rhs (concl (LIST_BETA_CONV
    (list_mk_comb (inv, [``C:venom_context``, ``vs:venom_state``]))))

(* ===== DeadStoreElimination, positions 29, 30 and 31 ===== *)

(* The rows of dse_store_stage_run, and at the memory space the stale row.
   Suppliers: o2_fn_row at 28, 29 and 30 (wf_ssa, no DLOAD or DLOADBYTES);
   the previous stage (src_inv_of, o2_stale_run_ok, labels). *)
val dse_inv = ``\C vs.
  dead_wf D /\ src_inv_of F o2_ptr_ok D C vs /\
  EVERY wf_ssa C.ctx_functions /\
  (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
     i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
  (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
     MEM (Label l) (inst_value_operands i) ==>
     IS_SOME (FLOOKUP vs.vs_labels l)) /\
  (sp = AddrSp_Memory ==> o2_stale_run_ok C vs)``

Theorem dse_state_write_origin:
  MEM sp [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] /\
  ctx_pass_stage rpolicy (CFP_DeadStoreElimination sp) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  ^(applied dse_inv) ==>
  ^origin
Proof
  cheat
QED

Theorem dse_static_shadow_carry:
  MEM sp [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] ==>
  static_shadow_pass_carry rpolicy (CFP_DeadStoreElimination sp) view
    (\C C'. T) ^dse_inv
Proof
  cheat
QED

(* ===== LoadElimination, positions 17 and 26 ===== *)

(* The rows of the typed run stage at 17 and 26.  The last clause is le_run of
   the gas chain (o2PrefixStageFold, scratch), so one supplier serves both. *)
val le_early_inv = ``\C vs.
  dead_wf D /\ src_inv_of F o2_ptr_ok D C vs /\
  EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\ o2_stale_run_ok C vs /\
  !stk PG G tn fn inst u.
    frame_reachable_while F (\G tn fn inst u. T) vs C stk PG G tn fn inst u /\
    fn_entry_state fn u ==> le_sites_ok C fn u``

Theorem le_early_state_write_origin:
  MEM j [16; 25] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_LoadElimination) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  ^(applied le_early_inv) ==>
  ^origin
Proof
  cheat
QED

Theorem le_early_static_shadow_carry:
  MEM j [16; 25] ==>
  static_shadow_pass_carry rpolicy (CFP_Simple VP_LoadElimination) view
    (\C C'. T) ^le_early_inv
Proof
  cheat
QED

(* ===== LoadElimination, position 44 ===== *)

(* After FmpLowering src_inv_of is gone: the late pointer row, and the
   sites fact at each function's entry state.  A visit at which
   fn_entry_state holds is the first of its frame. *)
val le_late_inv = ``\C vs.
  EVERY wf_ssa C.ctx_functions /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    C.ctx_functions /\
  o2_late_ptr_row C /\
  (!fn i s. raw_reachable vs C fn i s /\ fn_entry_state fn s ==>
     le_sites_ok C fn s)``

Theorem le_late_state_write_origin:
  ctx_pass_stage rpolicy (CFP_Simple VP_LoadElimination) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  ^(applied le_late_inv) ==>
  ^origin
Proof
  cheat
QED

Theorem le_late_static_shadow_carry:
  static_shadow_pass_carry rpolicy (CFP_Simple VP_LoadElimination) view
    (\C C'. T) ^le_late_inv
Proof
  cheat
QED
