(*
 * Scratch, statements only: four texts of o2WalkSrcInv that take a general run
 * of the forwarding pair, each stated over facts at the pair's output (u2),
 * with its first-path supplier from u2.cu_context = u1.cu_context.  The
 * general-pair supplier of each is today's text itself: o2_pre_walk_stage_code,
 * o2_pre_walk_stage_inputs, o2_pre_inline_restore_geometry and
 * o2_pre_inline_defs_reach_uses.  Every text here is admitted.
 *
 * The conclusions are read off today's theorems, so they are the same terms.
 *)
Theory o2WalkStageFactsScratch
Ancestors
  o2WalkSrcInv
  o2FunctionInlinerContract functionInlinerContract functionInlinerDefs
  o2PassContract o1PassContract ptrDiscipline unitMemInv compileUnit cfgWf
  lowerDloadDefs venomPipelineRunner venomWf venomInst callLayoutDefs

(* ===== Copies of o2WalkSrcInv's quotations, dropped when the texts move there ===== *)

val lowered_pmap = ``\nm. set (ctx_ptr_param_list (unit : compilation_unit).cu_context nm)``

fun every_both pred C = ``
  EVERY (\fn. ^pred P fn /\ ^pred P (reachable_fn fn)) (^C).ctx_functions``

fun guard_parts C = ``
  EVERY (\fn.
    ~isPREFIX "inl" fn.fn_name /\
    EVERY (\bb. ~isPREFIX "inl" bb.bb_label /\
      !i inst. get_instruction bb i = SOME inst /\
               inst.inst_opcode = RETURNDATACOPY ==>
               ?p rds inst'. inst.inst_operands = [p; Lit 0w; rds] /\
                 get_instruction bb (SUC i) = SOME inst' /\
                 inst'.inst_opcode = REVERT /\ inst'.inst_operands = [p; rds])
      fn.fn_blocks /\
    EVERY (\inst.
      EVERY (\v. ~isPREFIX "inl" v) inst.inst_outputs /\
      EVERY (\op. case op of Var v => ~isPREFIX "inl" v | _ => T)
        inst.inst_operands) (fn_insts fn))
    (^C).ctx_functions``

fun inst_count_bound C = ``
  !fn. MEM fn (^C).ctx_functions ==> LENGTH (fn_insts fn) < dimword (:256)``

val pair_stage = ``
  PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

(* ===== Shared pieces ===== *)

fun premises_and_conclusion th = dest_imp (snd (strip_forall (concl th)))

val pair_run = ``run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2)``

val dret_run = ``
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u2 s2 =
    SOME (u3,s3)``

(* DretDesugar returns its input context under this row (o2_dret_identity). *)
fun no_dret_row C = ``EVERY (fn_ptr_ok P) (^C).ctx_functions``

(* ===== 1. o2_pre_walk_stage_code ===== *)

(* inliner_input_guard is asked by its parts: guard_parts, the SETFMP line that
   guard_parts leaves out, and the count bound for the entry length. *)
fun stage_code_facts C = ``
  inliner_shape_ok_at ShapeO2 ^C /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts fn))
    (functionInlinerContract$reachable_ctx ^C).ctx_functions /\
  ^(guard_parts C) /\
  ^(every_both ``fn_ptr_ok`` C) /\
  fmp_free_ctx ^C /\
  ^(inst_count_bound C)``

val (code_premises, code_conclusion) =
  premises_and_conclusion o2_pre_walk_stage_code

(* Today's premises less the pair run and the count bound at u2, which is one
   of the facts. *)
val ([_, _], code_kept) =
  partition (fn c => aconv c pair_run orelse
                     aconv c (inst_count_bound ``u2.cu_context``))
    (strip_conj code_premises)

Theorem o2_pre_walk_stage_code_from_facts:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 u2 s2 u3 s3.
    ^(list_mk_conj code_kept) /\
    ^(subst [``P : string -> num set`` |-> lowered_pmap]
        (stage_code_facts ``u2.cu_context``)) ==>
    ^code_conclusion
Proof
  cheat
QED

Theorem o2_stage_code_facts_from_context_eq:
  !u1 u2 P.
    u2.cu_context = u1.cu_context /\ ^(stage_code_facts ``u1.cu_context``) ==>
    ^(stage_code_facts ``u2.cu_context``)
Proof
  cheat
QED

(* ===== 2. o2_pre_walk_stage_inputs ===== *)

(* Three of today's four conclusions are about the inliner's output, so they
   are asked of the inliner applied to the pair's output. *)
fun stage_input_facts C = ``
  inliner_input_memory_ok ^C vs /\
  inlined_allocas_fit vs (function_inliner_ctx threshold ^C) /\
  inlined_dallocas_fit vs (function_inliner_ctx threshold ^C) /\
  mem_inv (\ctx fn inst s.
    s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
    (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254))
    (function_inliner_ctx threshold ^C) vs /\
  ^(no_dret_row C)``

val (_, inputs_conclusion) = premises_and_conclusion o2_pre_walk_stage_inputs

Theorem o2_pre_walk_stage_inputs_from_facts:
  !rp threshold u2 s2 u3 s3 u4 s4 P vs.
    ^dret_run /\
    run_pipeline_stage rp (PS_InlineFunctions threshold) u3 s3 = SOME (u4,s4) /\
    ^(stage_input_facts ``u2.cu_context``) ==>
    ^inputs_conclusion
Proof
  cheat
QED

Theorem o2_stage_input_facts_from_context_eq:
  !u1 u2 threshold P vs.
    u2.cu_context = u1.cu_context /\ ^(stage_input_facts ``u1.cu_context``) ==>
    ^(stage_input_facts ``u2.cu_context``)
Proof
  cheat
QED

(* ===== 3. o2_pre_inline_restore_geometry ===== *)

(* The count bound is what o2_pre_walk_stage_code asks before it gives the
   shape; today's text lacks it. *)
fun restore_geometry_facts C = ``
  o1_ctx_shape_at ShapeO2 ^C /\
  EVERY all_reachable (^C).ctx_functions /\
  EVERY (scfg_opcode_outputs_single {ALLOCA; DALLOCA}) (^C).ctx_functions /\
  ^(no_dret_row C) /\
  ^(inst_count_bound C)``

val (_, geometry_conclusion) =
  premises_and_conclusion o2_pre_inline_restore_geometry

Theorem o2_pre_inline_restore_geometry_from_facts:
  !rp u2 s2 u3 s3 P.
    ^dret_run /\ ^(restore_geometry_facts ``u2.cu_context``) ==>
    ^geometry_conclusion
Proof
  cheat
QED

Theorem o2_restore_geometry_facts_from_context_eq:
  !u1 u2 P.
    u2.cu_context = u1.cu_context /\
    ^(restore_geometry_facts ``u1.cu_context``) ==>
    ^(restore_geometry_facts ``u2.cu_context``)
Proof
  cheat
QED

(* ===== 4. o2_pre_inline_defs_reach_uses ===== *)

fun defs_reach_facts C = ``
  EVERY fn_defs_reach_uses (^C).ctx_functions /\ ^(no_dret_row C)``

val (_, defs_reach_conclusion) =
  premises_and_conclusion o2_pre_inline_defs_reach_uses

Theorem o2_pre_inline_defs_reach_uses_from_facts:
  !rp u2 s2 u3 s3 P.
    ^dret_run /\ ^(defs_reach_facts ``u2.cu_context``) ==>
    ^defs_reach_conclusion
Proof
  cheat
QED

Theorem o2_defs_reach_facts_from_context_eq:
  !u1 u2 P.
    u2.cu_context = u1.cu_context /\ ^(defs_reach_facts ``u1.cu_context``) ==>
    ^(defs_reach_facts ``u2.cu_context``)
Proof
  cheat
QED
