(*
 * Scratch statements: the late pointer row over a whole context, from the
 * input of ConcretizeMemLoc (index 36) to LoadElimination's input (43).
 *)
Theory o2LateRowJoinScratch
Ancestors
  o2DynRootsDefs o2LateRow o2PtrRow o2FnRowCheck o1PassContract o2PassContract unitShapeDefs
  venomPassSchedule venomPassDispatcher venomFnScheduleRunner irSupply
  fmpRestoreCheck pointerConfinedDefs ptrDiscipline venomInst list

Theorem concretize_late_ptr_entry:
  ctx_pass_stage rp (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  EVERY (o2_ptr_ok P) C.ctx_functions ==>
  EVERY (\fn. affine_pointer_ops fn (ptr_roots P fn) /\
              non_mem_addr_ok fn (ptr_roots P fn) /\
              non_ptr_store_ok fn (ptr_roots P fn) /\
              (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
                        MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn)) C'.ctx_functions
Proof
  cheat
QED

Theorem fmp_lower_late_ptr_row:
  LIST_REL
    (\fn fn'. ?observed s out.
       fn_pass_step rp (CFP_Simple VP_FmpLowering) observed s fn out /\
       out.fpo_function = fn')
    C.ctx_functions C'.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY (\fn. affine_pointer_ops fn (ptr_roots P fn) /\
              non_mem_addr_ok fn (ptr_roots P fn) /\
              non_ptr_store_ok fn (ptr_roots P fn) /\
              (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
                        MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn)) C.ctx_functions ==>
  o2_late_ptr_row C'
Proof
  cheat
QED

(* Of the five passes only MakeSSA, at 38, asks the supply fact. *)
Theorem o2_late_ptr_row_step:
  MEM k [38; 39; 40; 41; 42] /\
  LIST_REL
    (\fn fn'. ?observed s out.
       fn_pass_step rp (EL k o2_fn_passes) observed s fn out /\
       (k = 38 ==> ir_supply_inst_ok s) /\ out.fpo_function = fn')
    C.ctx_functions C'.ctx_functions /\
  EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions /\
  EVERY (o2_fn_row k) C.ctx_functions /\
  o2_late_ptr_row C ==>
  o2_late_ptr_row C'
Proof
  cheat
QED

(* The step at 37 is per function: o2_stretch_stage holds it in that form. *)
Theorem o2_late_ptr_row_entry:
  ctx_pass_stage rp (EL 36 o2_fn_passes) view (stage 36) (stage 37) /\
  LIST_REL
    (\fn fn'. ?observed s out.
       fn_pass_step rp (EL 37 o2_fn_passes) observed s fn out /\
       out.fpo_function = fn')
    (stage 37).ctx_functions (stage 38).ctx_functions /\
  (!k. MEM k [36; 37] ==>
     o1_ctx_shape_at ShapeO2 (stage k) /\
     EVERY (o2_fn_row k) (stage k).ctx_functions) /\
  (?P. EVERY (o2_ptr_ok P) (stage 36).ctx_functions) ==>
  o2_late_ptr_row (stage 38)
Proof
  cheat
QED
