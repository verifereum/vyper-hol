(* Trial: the code generator's stack plan for the scheduled two-create block,
   from a plan state that holds one CREATE operand (raw_size) in a spill
   slot.  Only the block's plan is evaluated, never the whole unit. *)
Theory createAbortCertTrialPlan
Ancestors
  createAbortCertTrialSchedule createAbortBlockTrial fnPlanPrefix
  stackPlanGen stackPlanOps stackPlanTypes planExec livenessDefs dfgDefs
  cfgDefs venomInst finite_map list sorting
Libs
  wordsLib

Definition cert_param_def:
  cert_param n v = mk_inst n PARAM [] [v]
End

Definition cert_params_def:
  cert_params =
    [cert_param 10 "proxy_buf"; cert_param 11 "raw_buf";
     cert_param 12 "raw_size"; cert_param 13 "load_ptr";
     cert_param 14 "bound"]
End

Definition cert_bb_def:
  cert_bb = <| bb_label := "entry";
               bb_instructions := cert_params ++ cert_scheduled |>
End

Definition cert_fn_def:
  cert_fn = (ARB : ir_function) with fn_blocks := [cert_bb]
End

(* The plan state at the hoisted read: raw_size sits in a spill slot. *)
Definition cert_spill_off_def:
  cert_spill_off = 1024n
End

Definition cert_alloc_def:
  cert_alloc = <| sa_free_slots := []; sa_next_offset := 1056;
                  sa_spill_base := 1024 |>
End

Definition cert_ps_def:
  cert_ps =
    <| ps_stack := [Var "bound"; Var "raw_buf"; Var "proxy_buf";
                    Var "load_ptr"];
       ps_spilled := FEMPTY |+ (Var "raw_size", cert_spill_off);
       ps_alloc := cert_alloc;
       ps_label_counter := 0;
       ps_cleanup_height := NONE;
       ps_cleanup_growth := [];
       ps_cleanup_promised := F |>
End

Theorem cert_live_probe =
  EVAL ``MAP (live_vars_at (liveness_analyze cert_fn) "entry") [5;6;7;8;9;10;11]``;

(* ===== The block's plan from the hoisted read to the faulting CREATE ===== *)

(* Plain evaluation of the planner needs three more rewrites: membership in
   a predicate set of operands, a nonempty finite map is not FEMPTY, and the
   list partition behind QSORT. *)
Theorem cert_in_operand_set[local]:
  !x (P:operand -> bool). x IN P <=> P x
Proof
  simp[pred_setTheory.SPECIFICATION]
QED

Theorem cert_fupdate_neq_femepty[local]:
  !(f:'a |-> 'b) kv. (f |+ kv = FEMPTY) <=> F
Proof
  Cases_on `kv` >> metis_tac[NOT_EQ_FEMPTY_FUPDATE]
QED

val () = computeLib.add_funs [cert_in_operand_set, cert_fupdate_neq_femepty,
                              PARTITION_DEF, PART_DEF, QSORT_DEF];

(* The five instructions from the hoisted read to the faulting CREATE,
   planned from cert_ps: the second CREATE's size comes back from the spill
   slot by SORestore 1024. *)
Theorem cert_block_prefix_plan =
  EVAL ``generate_block_insts_prefix (liveness_analyze cert_fn)
           (dfg_build_function cert_fn) (cfg_analyze cert_fn) cert_fn "entry"
           (bb_is_halting cert_bb) 5 11 0 5 cert_scheduled cert_ps``;

Definition cert_prefix_ops_def:
  cert_prefix_ops =
    [SOEmit "MLOAD";
     SOSwap 3; SOSwap 1; SOSwap 3; SOEmit "GT";
     SOEmit "ISZERO"; SOPushLabel "revert"; SOEmit "JUMPI";
     SOPush (Lit 54w); SOPush (Lit 0w); SOSwap 1; SOSwap 2; SOSwap 3;
     SOSwap 1; SOEmit "CREATE";
     SORestore 1024; SOSwap 2; SOSwap 1; SOEmit "CREATE"]
End

Theorem cert_block_prefix_ops:
  ?ps'. generate_block_insts_prefix (liveness_analyze cert_fn)
          (dfg_build_function cert_fn) (cfg_analyze cert_fn) cert_fn "entry"
          (bb_is_halting cert_bb) 5 11 0 5 cert_scheduled cert_ps =
        SOME (cert_prefix_ops, ps')
Proof
  simp[cert_block_prefix_plan, cert_prefix_ops_def]
QED

(* The assembly the plan lowers to. *)
Theorem cert_prefix_asm =
  EVAL ``execute_plan fmp cert_prefix_ops``;
