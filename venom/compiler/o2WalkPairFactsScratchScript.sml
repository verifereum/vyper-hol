(*
 * Scratch, statements only: the walk caller o2_walk_src_inv_from_lowering
 * (o2WalkSrcInv) with the facts it needs after the forwarding pair as
 * hypotheses, their two suppliers and the two callers.  Every text here is
 * admitted.
 *
 * The premises and the conclusion of today's caller are read off its theorem,
 * so they are the same terms.
 *)
Theory o2WalkPairFactsScratch
Ancestors
  o2WalkSrcInv
  o2DallocaRootIsolationDefs o2PtrRow o2PassContract o1PassContract
  ptrDiscipline unitMemInv unitTransformDefs compileUnit venomCompilerWf
  venomPipelineRunner venomWf venomInst callLayoutDefs
  readonlyMemoryArgsDefs functionInlinerContract

(* ===== Copies of o2WalkSrcInv's quotations, dropped when the texts move there ===== *)

val lowered_pmap = ``\nm. set (ctx_ptr_param_list (unit : compilation_unit).cu_context nm)``

fun run_conj C = ``
  mem_inv raw_mem_ok ^C vs /\ ptr_run_ok F lo ^C vs /\ taint_within F D ^C vs /\
  mem_inv dload_offset_ok ^C vs /\ mem_inv dload_headroom_ok ^C vs``

fun every_both pred C = ``
  EVERY (\fn. ^pred P fn /\ ^pred P (reachable_fn fn)) (^C).ctx_functions``

fun ptr_eq_row C = ``
  ^(every_both ``fn_ptr_ok`` C) /\ ^(every_both ``no_ptr_eq`` C)``

fun fn_ptr_ok_carry C C' = ``
  !P. ^(every_both ``fn_ptr_ok`` C) ==> ^(every_both ``fn_ptr_ok`` C')``

fun reach_fns C = ``functionInlinerContract$reachable_ctx ^C with ctx_functions updated_by MAP reachable_fn``

val lowered_w =
  ``\nm. ctx_write_param_set ^(reach_fns ``unit.cu_context``) nm INTER ^lowered_pmap nm``

fun iso_row C = ``
  !fn. MEM fn (^C).ctx_functions /\
       ((^C).ctx_entry = SOME fn.fn_name \/
        ?g inst args. MEM g (^C).ctx_functions /\ MEM inst (fn_insts g) /\
                      inst.inst_opcode = INVOKE /\
                      inst.inst_operands = Label fn.fn_name :: args) ==>
       dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn``

fun inst_count_bound C = ``
  !fn. MEM fn (^C).ctx_functions ==> LENGTH (fn_insts fn) < dimword (:256)``

val pair_stage = ``
  PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

(* ===== Shared pieces ===== *)

val (caller_premises, caller_conclusion) =
  dest_imp (snd (strip_forall (concl o2_walk_src_inv_from_lowering)))

(* u1 leaves SimplifyCFG and u2 the pair.  The caller's whole-list run already
   determines both; these equations only name them. *)
val pair_runs = ``
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit (init_ir_supply unit) = SOME (u1,s1) /\
  run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2)``

(* What the caller needs after the pair, at pointer map P and write set Wp, one
   conjunct per conclusion of a pair text and in its wording: o2_pair_src_code
   (two), o2_pair_no_ptr_eq, o2_pair_src_run, o2_pair_fn_eom,
   o2_pair_fn_fmp_signature, o2_pair_global_reserved, o2_pair_inline_ptr_ok,
   and the count bound that o2_pair_inst_count_le gives.  The run facts are a
   carry at every lo because the caller has lo only under an existential. *)
val pair_facts = ``
  EVERY pre_fmp_syntax_ok u2.cu_context.ctx_functions /\
  ^(fn_ptr_ok_carry ``u1.cu_context`` ``u2.cu_context``) /\
  ^(every_both ``no_ptr_eq`` ``u2.cu_context``) /\
  (!lo. ^(run_conj ``u1.cu_context``) ==> ^(run_conj ``u2.cu_context``)) /\
  EVERY (\fn. fn.fn_eom = NONE) u2.cu_context.ctx_functions /\
  EVERY (\fn. fn.fn_fmp_signature = NONE) u2.cu_context.ctx_functions /\
  u2.cu_context.ctx_global_reserved = u1.cu_context.ctx_global_reserved /\
  inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx u2.cu_context) /\
  ^(inst_count_bound ``u2.cu_context``)``

val lowered_pair_facts =
  subst [``P : string -> num set`` |-> lowered_pmap,
         ``Wp : string -> num set`` |-> lowered_w] pair_facts

(* ===== 1. The body ===== *)

Theorem o2_walk_src_inv_from_pair_facts:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs u1 s1 u2 s2.
    ^caller_premises /\ ^pair_runs /\ ^lowered_pair_facts ==>
    ^caller_conclusion
Proof
  cheat
QED

(* ===== 2. The first path's supplier ===== *)

(* No pair run and no pair text: the equation and facts at u1. *)
Theorem o2_pair_facts_from_context_eq:
  !u1 u2 P Wp D vs.
    u2.cu_context = u1.cu_context /\
    EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions /\
    ^(every_both ``no_ptr_eq`` ``u1.cu_context``) /\
    EVERY (\fn. fn.fn_eom = NONE) u1.cu_context.ctx_functions /\
    EVERY (\fn. fn.fn_fmp_signature = NONE) u1.cu_context.ctx_functions /\
    inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx u1.cu_context) /\
    ^(inst_count_bound ``u1.cu_context``) ==>
    ^pair_facts
Proof
  cheat
QED

(* ===== 3. The strong supplier ===== *)

(* The hypotheses are the union of the pair texts' own, at u1. *)
Theorem o2_pair_facts_from_pair_texts:
  !rp u1 s1 u2 s2 P Wp D vs.
    run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
    o1_ctx_shape_at ShapeO2 u1.cu_context /\
    dead_wf D /\ o1_run_state_ok vs /\ o1_src_inv D u1.cu_context vs /\
    ^(ptr_eq_row ``u1.cu_context``) /\
    EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions /\
    EVERY (\fn. fn.fn_eom = NONE) u1.cu_context.ctx_functions /\
    EVERY (\fn. fn.fn_fmp_signature = NONE) u1.cu_context.ctx_functions /\
    EVERY all_reachable u1.cu_context.ctx_functions /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
                scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn /\ fn_inst_wf fn)
      u1.cu_context.ctx_functions /\
    ^(iso_row ``u1.cu_context``) /\
    (!nm k. rma_is_readonly (readonly_mem_analyze u1.cu_context) nm k ==>
            k NOTIN Wp nm) /\
    inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx u1.cu_context) /\
    ^(inst_count_bound ``u1.cu_context``) ==>
    ^pair_facts
Proof
  cheat
QED

(* ===== 4. The two callers ===== *)

(* Today's statement, from 1 and 3. *)
Theorem o2_walk_src_inv_from_lowering_by_pair_texts:
  ^(concl o2_walk_src_inv_from_lowering)
Proof
  cheat
QED

(* The first path, from 1 and 2.  o2_idle_fwd_pre_walk_context
   (o2IdleFwdTexts) concludes the equation. *)
Theorem o2_walk_src_inv_from_lowering_context_eq:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs u1 s1 u2 s2.
    ^caller_premises /\ ^pair_runs /\
    u2.cu_context = u1.cu_context ==>
    ^caller_conclusion
Proof
  cheat
QED
