Theory o2StretchStageStatement
Ancestors
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs dftRunRel ctxLookupAgree
  venomFnScheduleRunner venomPassSchedule venomWf venomInst list
  cseDefs availExprDefs paramLayout o2ScfgDjumpInvariantDefs
  o2FnRowCheck invokeCopyFwdCommonDefs o1PassContract pred_set finite_map

fun check name tm =
  (if type_of tm = bool then print (name ^ ": bool\n")
   else raise Fail (name ^ " has wrong type");
   print (name ^ " free: " ^
     String.concatWith ", " (Lib.sort (fn a => fn b => String.compare (a, b) = LESS)
       (map (#1 o dest_var) (free_vars tm))) ^ "\n"));

val _ = print ("positions: " ^ term_to_string (rhs (concl (EVAL
  ``MAP (\p. EL (p - 1) o2_fn_passes) [38; 44; 45; 48; 49; 50; 55; 56]``))) ^ "\n");

val mid_ao48_fixed_filling = ``
    MEM g (ctx_fn_names C) /\
    lookup_function g (stretch_ctx C form 47 g).ctx_functions = SOME (form 47 g) /\
    lookup_function g (stretch_ctx C form 48 g).ctx_functions = SOME (form 48 g) /\
    fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization)
      observed sp (form 47 g) out /\
    out.fpo_function = form 48 g /\ ir_supply_inst_ok sp /\
    o1_fn_shape_at ShapeO2 (stretch_ctx C form 47 g) (form 47 g) /\
    o2_fn_row_djmp_inv 47 (form 47 g) /\
    fn_calls_within (\h. list_precedes h g names) (form 47 g) /\
    callee_first names (MAP (form 56) (ctx_fn_names C)) /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
      (stretch_ctx C form 47 g).ctx_functions /\
    (!s. Guard (stretch_ctx C form 47 g) (form 47 g) s ==>
         ctx_labels_bound (stretch_ctx C form 47 g) s.vs_labels) ==>
    mid_fn_rel Guard (\e. F) (stretch_ctx C form 47 g) (stretch_ctx C form 48 g)
      (form 47 g) (form 48 g)
``;
val _ = check "mid_ao48_fixed_filling" mid_ao48_fixed_filling;

val mid_ac49_fixed_filling = ``
    MEM g (ctx_fn_names C) /\
    lookup_function g (stretch_ctx C form 48 g).ctx_functions = SOME (form 48 g) /\
    lookup_function g (stretch_ctx C form 49 g).ctx_functions = SOME (form 49 g) /\
    fn_pass_step rpolicy (CFP_Simple VP_AssertCombiner) observed sp (form 48 g) out /\
    out.fpo_function = form 49 g /\
    o1_fn_shape_at ShapeO2 (stretch_ctx C form 48 g) (form 48 g) /\
    wf_ssa (form 48 g) /\
    fn_calls_within (\h. list_precedes h g names) (form 48 g) /\
    callee_first names (MAP (form 56) (ctx_fn_names C)) /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
      (stretch_ctx C form 48 g).ctx_functions /\
    (!s. Guard (stretch_ctx C form 48 g) (form 48 g) s ==>
         ctx_labels_bound (stretch_ctx C form 48 g) s.vs_labels) ==>
    mid_fn_rel Guard (\e. F) (stretch_ctx C form 48 g) (stretch_ctx C form 49 g)
      (form 48 g) (form 49 g)
``;
val _ = check "mid_ac49_fixed_filling" mid_ac49_fixed_filling;

val mid_ru50_fixed_filling = ``
    MEM g (ctx_fn_names C) /\
    lookup_function g (stretch_ctx C form 49 g).ctx_functions = SOME (form 49 g) /\
    lookup_function g (stretch_ctx C form 50 g).ctx_functions = SOME (form 50 g) /\
    fn_pass_step rpolicy (CFP_Simple VP_RemoveUnusedVariables)
      observed sp (form 49 g) out /\
    out.fpo_function = form 50 g /\
    o1_fn_shape_at ShapeO2 (stretch_ctx C form 49 g) (form 49 g) /\
    wf_ssa (form 49 g) /\
    EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form 49 g)) /\
    fn_calls_within (\h. list_precedes h g names) (form 49 g) /\
    callee_first names (MAP (form 56) (ctx_fn_names C)) /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
      (stretch_ctx C form 49 g).ctx_functions /\
    (!s. Guard (stretch_ctx C form 49 g) (form 49 g) s ==>
         ctx_labels_bound (stretch_ctx C form 49 g) s.vs_labels) ==>
    mid_fn_rel Guard
      (\e. FST e = g /\ ~?i. MEM i (fn_insts (form 50 g)) /\ i.inst_id = SND e)
      (stretch_ctx C form 49 g) (stretch_ctx C form 50 g) (form 49 g) (form 50 g)
``;
val _ = check "mid_ru50_fixed_filling" mid_ru50_fixed_filling;

val o2_stretch_stage = ``
    ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names C)) /\
    (!p g. 37 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
    (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
       ?observed sp out.
         fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
           (form (p - 1) g) out /\
         out.fpo_function = form p g /\
         (p = 38 ==>
          fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed) /\
         (MEM p [39; 48] ==> ir_supply_inst_ok sp)) /\
    (!p. 37 <= p /\ p <= 56 ==>
       callee_first names (MAP (form p) (ctx_fn_names C))) /\
    (!p g. 38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) ==>
       o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\
       o2_fn_row_djmp_inv p (form p g) /\
       EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
         (stretch_ctx C form p g).ctx_functions) /\
    (!g. MEM g (ctx_fn_names C) ==>
       EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
         (fn_insts (form 42 g))) /\
    (!g nm. MEM g (ctx_fn_names C) /\ MEM nm (ctx_fn_names C) /\
            MEM nm (fn_invoke_targets (form 37 g)) ==>
       LENGTH (fn_user_param_insts (form 56 nm)) =
         LENGTH (fn_user_param_insts (form 37 nm)) /\
       ?sig. (form 56 nm).fn_fmp_signature = SOME sig /\ ~sig.fms_publishes) /\
    (!p g. 38 <= p /\ p <= 55 /\ MEM g (ctx_fn_names C) ==>
       (form p g).fn_fmp_signature = (form 55 g).fn_fmp_signature) /\
    (!g. MEM g (ctx_fn_names C) ==>
       ?runner.
         DISJOINT (COMPL {runner}) (icf_multi_defined_vars (form 38 g)) /\
         !i. MEM i (fn_insts (form 38 g)) /\ MEM (Var runner) i.inst_operands ==>
             (i.inst_opcode = BUMP /\
              ?size. i.inst_operands = [Var runner; size] /\ size <> Var runner) \/
             (i.inst_opcode = INVOKE /\
              ?front. i.inst_operands = front ++ [Var runner] /\
                      ~MEM (Var runner) front)) /\
    (!p g (L:string |-> bytes32). 38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) /\
       "code_end" IN FDOM L /\
       (!ds. MEM ds (sections:data_section list) ==> ds.ds_label IN FDOM L) ==>
       ctx_labels_bound (stretch_ctx C form p g) L) /\
    ctx_invoke_param_arity_ok (all_at C form 38) ==>
    !g vs'. MEM g (ctx_fn_names C) /\
            "code_end" IN FDOM vs'.vs_labels /\
            (!ds. MEM ds sections ==> ds.ds_label IN FDOM vs'.vs_labels) /\
            ~vs'.vs_call_ctx.cc_static /\
            LENGTH vs'.vs_call_ctx.cc_calldata < dimword (:256) ==>
      fmp_stretch_fn_rel
        (\e. ?p. MEM p [45; 50; 55] /\
                 ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e)
        (all_at C form 37) (stretch_ctx C form 56 g) vs' fmp eom
        (form 37 g) (form 56 g)
``;
val _ = check "o2_stretch_stage" o2_stretch_stage;

val _ = print ("cse at 53: " ^ term_to_string (rhs (concl (EVAL
  ``(EL 52 o2_fn_passes, avail_nonidempotent BUMP, cse_skip_opcode BUMP)``))) ^ "\n");

val mid_cse53_fixed_filling = ``
    MEM g (ctx_fn_names C) /\
    lookup_function g (stretch_ctx C form 52 g).ctx_functions = SOME (form 52 g) /\
    lookup_function g (stretch_ctx C form 53 g).ctx_functions = SOME (form 53 g) /\
    fn_pass_step rpolicy (CFP_CSE 20) observed sp (form 52 g) out /\
    out.fpo_function = form 53 g /\
    o1_fn_shape_at ShapeO2 (stretch_ctx C form 52 g) (form 52 g) /\
    wf_ssa (form 52 g) /\
    fn_calls_within (\h. list_precedes h g names) (form 52 g) /\
    callee_first names (MAP (form 56) (ctx_fn_names C)) /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
      (stretch_ctx C form 52 g).ctx_functions /\
    MEM bump (fn_insts (form 52 g)) /\ bump.inst_opcode = BUMP /\
    (!s. Guard (stretch_ctx C form 52 g) (form 52 g) s ==>
         ctx_labels_bound (stretch_ctx C form 52 g) s.vs_labels) ==>
    mid_fn_rel Guard (\e. F) (stretch_ctx C form 52 g) (stretch_ctx C form 53 g)
      (form 52 g) (form 53 g)
``;
val _ = check "mid_cse53_fixed_filling" mid_cse53_fixed_filling;
