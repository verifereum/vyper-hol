(*
 * Scratch statements: the gas stretch stage at 38 to 56 for a run whose call
 * context is static, and the composition step its position 44 needs.
 * Statements only, each proof is `cheat`.
 *)
Theory o2StretchStaticStageScratch
Ancestors
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs o2LateRow o2FnRowCheck
  o1PassContract o2PassContract o1PassLift o2UnitShapeDefs unitShapeDefs
  paramLayout invokeCopyFwdCommonDefs fcgDefs ctxLookupAgree dftRunRel
  venomFnScheduleRunner venomPassSchedule venomPassDispatcher irSupply venomWf
  gasEventPadding gasEvents gasCount
  venomExecSemantics venomInst venomState pred_set finite_map list

(* fmp_stretch_mid_compose with both conditions on the gas readings handed to
   the Guard premise, as fmp_stretch_static_guard asks them. *)
Theorem fmp_stretch_mid_compose_readings:
  fmp_stretch_fn_rel del X X1 vs' fmp eom g g1 /\
  mid_fn_rel Guard d X1 X2 g1 g2 /\
  X2.ctx_entry = X1.ctx_entry /\
  max_live_eom X2 = max_live_eom X1 /\
  g2.fn_fmp_signature = g1.fn_fmp_signature /\
  wf_function g1 /\
  (!gs sm lo stk PG G tn p fl ei s u D.
     u.vs_labels = vs'.vs_labels /\
     fmp_stretch_root D X X1 vs' fmp eom gs /\
     fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
       sm lo stk PG G tn p fl g g1 ei s u /\
     (!fuel. gas_event_pad del (gas_events_blocks fuel X g s)
               s.vs_gas_readings u.vs_gas_readings) /\
     (!fuel. (?ir v. run_blocks fuel X g s = IntRet ir v) \/
             (?v. run_blocks fuel X g s = Halt v) ==>
        DROP (gas_count_blocks fuel X g s) s.vs_gas_readings =
        DROP (LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g s)))
          u.vs_gas_readings) ==>
     Guard X1 g1 u) ==>
  fmp_stretch_fn_rel (\e. del e \/ d e) X X2 vs' fmp eom g g2
Proof
  cheat
QED

(* o2_stretch_stage with a static call context in place of a non-static one.
   fmp_stretch_root, inside the conclusion, asks that a static source run does
   not halt exceptionally. *)
Theorem o2_stretch_stage_static:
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
  ctx_invoke_param_arity_ok (all_at C form 38) /\
  o2_late_ptr_row (all_at C form 38) ==>
  !g vs'. MEM g (ctx_fn_names C) /\
          "code_end" IN FDOM vs'.vs_labels /\
          (!ds. MEM ds sections ==> ds.ds_label IN FDOM vs'.vs_labels) /\
          vs'.vs_call_ctx.cc_static /\
          LENGTH vs'.vs_call_ctx.cc_calldata < dimword (:256) ==>
    fmp_stretch_fn_rel
      (\e. ?p. MEM p [45; 50; 55] /\
               ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e)
      (all_at C form 37) (stretch_ctx C form 56 g) vs' fmp eom
      (form 37 g) (form 56 g)
Proof
  cheat
QED
