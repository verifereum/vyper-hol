(*
 * Scratch statements: the late pointer row over a whole context, from the
 * input of ConcretizeMemLoc (index 36) to LoadElimination's input (43).
 *)
Theory o2LateRowJoinScratch
Ancestors
  o2DynRootsDefs o2LateRow o2PtrRow o2FnRowCheck o1PassContract o2PassContract unitShapeDefs
  venomPassSchedule venomPassDispatcher venomFnScheduleRunner irSupply
  fmpRestoreCheck pointerConfinedDefs ptrDiscipline venomInst list

(* What fmp_lower_late_ptr_row_fn asks of one function, over ptr_roots. *)
val entry_facts = ``\(fn:ir_function).
  affine_pointer_ops fn (ptr_roots P fn) /\
  non_mem_addr_ok fn (ptr_roots P fn) /\
  non_ptr_store_ok fn (ptr_roots P fn) /\
  (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
            MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn)``;

(* Per-function steps with the supply fact o2_schedule_stages_supply gives. *)
fun supplied_steps pass C C' = ``
  LIST_REL
    (\fn fn'. ?observed s out.
       fn_pass_step rp ^pass observed s fn out /\ ir_supply_inst_ok s /\
       out.fpo_function = fn')
    (^C).ctx_functions (^C').ctx_functions``;

(* The steps at 38 to 42: only MakeSSA at 38 asks the supply fact. *)
fun late_steps k C C' = ``
  LIST_REL
    (\fn fn'. ?observed s out.
       fn_pass_step rp (EL ^k o2_fn_passes) observed s fn out /\
       (^k = 38 ==> ir_supply_inst_ok s) /\ out.fpo_function = fn')
    (^C).ctx_functions (^C').ctx_functions``;

(* supplied_steps from the per-index steps and the equal names that
   o2_schedule_stages_supply gives at each k. *)
Theorem supplied_steps_of_indexed:
  ctx_fn_names C' = ctx_fn_names C /\
  (!i. i < LENGTH C.ctx_functions ==>
     ?observed s out.
       fn_pass_step rp pass observed s (EL i C.ctx_functions) out /\
       ir_supply_inst_ok s /\ out.fpo_function = EL i C'.ctx_functions) ==>
  ^(supplied_steps ``pass:configured_fn_pass`` ``C:venom_context`` ``C':venom_context``)
Proof
  cheat
QED

Theorem concretize_late_ptr_entry:
  ctx_pass_stage rp (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  EVERY (o2_ptr_ok P) C.ctx_functions ==>
  EVERY ^entry_facts C'.ctx_functions
Proof
  cheat
QED

Theorem fmp_lower_late_ptr_row:
  ctx_pass_stage rp (CFP_Simple VP_FmpLowering) view C C' /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ^entry_facts C.ctx_functions ==>
  o2_late_ptr_row C'
Proof
  cheat
QED

Theorem o2_late_ptr_row_step:
  MEM k [38; 39; 40; 41; 42] /\
  ^(late_steps ``k:num`` ``C:venom_context`` ``C':venom_context``) /\
  EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions /\
  EVERY (o2_fn_row k) C.ctx_functions /\
  o2_late_ptr_row C ==>
  o2_late_ptr_row C'
Proof
  cheat
QED

Theorem o2_late_ptr_row_entry:
  (!k. MEM k [36; 37] ==>
     ctx_pass_stage rp (EL k o2_fn_passes) any_view (stage k) (stage (SUC k)) /\
     o1_ctx_shape_at ShapeO2 (stage k) /\
     EVERY (o2_fn_row k) (stage k).ctx_functions) /\
  (?P. EVERY (o2_ptr_ok P) (stage 36).ctx_functions) ==>
  o2_late_ptr_row (stage 38)
Proof
  cheat
QED

(* The antecedents of the entry text at 36 and 37 and of the step at 38 to 42. *)
Theorem o2_late_ptr_row_stages:
  (!k. MEM k [36; 37] ==>
     ctx_pass_stage rp (EL k o2_fn_passes) any_view (stage k) (stage (SUC k)) /\
     o1_ctx_shape_at ShapeO2 (stage k) /\
     EVERY (o2_fn_row k) (stage k).ctx_functions) /\
  (!k. MEM k [38; 39; 40; 41; 42] ==>
     ^(late_steps ``k:num`` ``(stage:num -> venom_context) k``
         ``(stage:num -> venom_context) (SUC k)``) /\
     EVERY (o1_fn_shape_at ShapeO2 (stage k)) (stage k).ctx_functions /\
     EVERY (o2_fn_row k) (stage k).ctx_functions) /\
  (?P. EVERY (o2_ptr_ok P) (stage 36).ctx_functions) ==>
  !k. 38 <= k /\ k <= 43 ==> o2_late_ptr_row (stage k)
Proof
  cheat
QED
