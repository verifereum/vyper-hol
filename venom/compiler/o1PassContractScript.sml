(*
 * The per-pass contract of the O1 pipeline.
 *
 * The pipeline runs its passes function by function, callee first, and a
 * function's passes observe a unit in which its callees are finished and
 * its callers are still raw.  Such a unit has no meaning of its own:
 * FmpLowering gives a finished callee a hidden FMP parameter that a raw
 * caller does not pass.  So the contract is not stated on the units the
 * walk builds but on STAGE CONTEXTS: for the k-th pass of the schedule,
 * the context in which every function has been through the passes before
 * it.  The walk's intermediate functions are exactly these contexts'
 * functions (o1FnScheduleDecomp, o1ScheduleDecomp), so one contract
 * theorem per pass tag, stated between consecutive stage contexts,
 * composes to the pipeline stage theorems S4 and S6 (o1PipelineCorrect).
 *
 * A pass run is a fn_pass_step: the dispatched pass applied to one
 * function on the unit it observed, with the checks the schedule runner
 * makes.  ctx_pass_stage relates two contexts function by function through
 * such steps; the VIEW says what the observed unit's callees are relative
 * to the output context (FmpLowering reads callee signatures,
 * ConcretizeMemLoc reads callee layouts): a callee is observed in its
 * final form, reached from its stage form by the later passes.
 *
 * The contract of a pass tag has two parts.  The step part is structural
 * and per run: it keeps the shape facts S6 needs, draws fresh names from
 * the supply, and (SimplifyCFG) maps only its own merged labels; these
 * make the walk's label-map applications the identity on code.  The stage
 * part is semantic: a forward simulation of terminating runs between
 * consecutive stage contexts from one initial state, equal up to a set D
 * of dead bytes (dead_result_rel D), with the shared memory invariant
 * (unitMemInv) transported.  D is the bytes nothing reads, such as the
 * unwritten capacity of a buffer the lowering stores whole: ConcretizeMemLoc
 * moves buffers, so those bytes differ after it.  Every contract holds for
 * any D; a pass that keeps every byte proves the exact unit_result_rel and
 * lifts it (unit_result_rel_dead_result_rel), and the stages compose when
 * D is well formed (dead_wf, dead_result_rel_trans).  GAS reads the call context's gas, which the planned gas
 * oracle will supply, so a pass that reorders or drops GAS reads (DFT)
 * gets the forall-out exists-in form o1_stage_contract_gas: every initial
 * state of the output has a gas variant from which the input's terminating
 * runs are matched; gas_variant is the hook the oracle instantiates,
 * equality until then.
 *
 * The stage part fixes the output's fuel as a function of the input's
 * (ctx_sim_fuel, pass_fuel): every pass but CFGNormalization keeps it, and
 * CFGNormalization's split blocks multiply it by at most cfg_norm_fuel, so
 * the pipeline's output fuel bound is a function of the input's alone.
 *
 * The contract theorems of the pass runs proved one by one are in
 * o1ContractTheorems; o1PipelineCompose proves the other runs in place.
 *)
Theory o1PassContract
Ancestors
  unitTransformDefs unitShapeDefs unitMemInv venomPipelineDriver
  venomPassSchedule venomFnScheduleRunner venomPassDispatcher venomWf
  venomExecSemantics venomInst irSupply contextCodegenRel stackPlanGen
  lowerDloadDefs ptrDiscipline ptrStaticDiscipline staticLayoutDefs venomState stateEquiv
  passSimulationDefs vfmState extCallOracle finite_map cfgWf dretDesugarDefs
  fcgDefs callLayoutDefs list rich_list
  venomLayout fmpRestoreCheck arithmetic

(* ===== Equivalence up to dead bytes ===== *)

(* An exact match is a match up to any dead bytes. *)
Theorem unit_result_rel_dead_result_rel:
  unit_result_rel r r' ==> dead_result_rel D r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[unit_result_rel_def, dead_result_rel_def, observable_equiv_def] >>
  rw[accounts_agree_except_def, transient_agree_except_def,
     imms_agree_except_def, storage_agree_except_def,
     word_agree_except_def, vfmStateTheory.account_state_component_equality] >>
  irule EVERY2_refl >>
  simp[request_agree_except_def, accounts_agree_except_def,
       transient_agree_except_def, storage_agree_except_def,
       word_agree_except_def, vfmStateTheory.account_state_component_equality,
       extCallOracleTheory.call_request_component_equality]
QED

Theorem dead_result_rel_terminates:
  dead_result_rel D res res' ==> terminates res /\ terminates res'
Proof
  Cases_on `res` >> Cases_on `res'` >>
  simp[dead_result_rel_def, terminates_def]
QED

Theorem storage_agree_except_trans:
  storage_agree_except X st1 st2 /\ storage_agree_except X st2 st3 ==>
  storage_agree_except X st1 st3
Proof
  rw[storage_agree_except_def, word_agree_except_def] >> metis_tac[]
QED

Theorem accounts_agree_except_trans:
  dead_wf D /\ accounts_agree_except D a1 a2 /\
  accounts_agree_except D a2 a3 ==>
  accounts_agree_except D a1 a3
Proof
  rw[accounts_agree_except_def, dead_wf_def] >>
  first_x_assum (qspec_then `a` strip_assume_tac) >>
  first_x_assum (qspec_then `a` strip_assume_tac) >>
  gvs[vfmStateTheory.account_state_component_equality] >>
  metis_tac[storage_agree_except_trans]
QED

(* Deleting the same accounts on both sides keeps them equal up to dead
   bytes: a deleted account is empty on both. *)
Theorem accounts_agree_except_process_deletions:
  !ds a1 a2. accounts_agree_except D a1 a2 ==>
    accounts_agree_except D (vfmExecution$process_deletions ds a1)
      (vfmExecution$process_deletions ds a2)
Proof
  Induct >> simp[vfmExecutionTheory.process_deletions_def] >>
  rpt strip_tac >> first_x_assum irule >>
  gvs[accounts_agree_except_def, vfmStateTheory.update_account_def,
      combinTheory.APPLY_UPDATE_THM] >>
  rw[] >> simp[storage_agree_except_def, word_agree_except_def]
QED

Theorem transient_agree_except_trans:
  dead_wf D /\ transient_agree_except D t1 t2 /\
  transient_agree_except D t2 t3 ==>
  transient_agree_except D t1 t3
Proof
  rw[transient_agree_except_def, dead_wf_def] >>
  metis_tac[storage_agree_except_trans]
QED

Theorem imms_agree_except_trans:
  dead_wf D /\ imms_agree_except D i1 i2 /\ imms_agree_except D i2 i3 ==>
  imms_agree_except D i1 i3
Proof
  rw[dead_wf_def] >>
  `D.d_imm i2 = D.d_imm i1` by metis_tac[] >>
  gvs[imms_agree_except_def, word_agree_except_def] >> metis_tac[]
QED

Theorem request_agree_except_trans:
  dead_wf D /\ request_agree_except D r1 r2 /\
  request_agree_except D r2 r3 ==>
  request_agree_except D r1 r3
Proof
  rw[request_agree_except_def]
  >- gvs[extCallOracleTheory.call_request_component_equality]
  >- metis_tac[accounts_agree_except_trans]
  >> metis_tac[transient_agree_except_trans]
QED

Theorem dead_result_rel_trans:
  dead_wf D /\ dead_result_rel D r1 r2 /\ dead_result_rel D r2 r3 ==>
  dead_result_rel D r1 r3
Proof
  Cases_on `r1` >> Cases_on `r2` >> Cases_on `r3` >>
  simp[dead_result_rel_def] >> rpt strip_tac >> gvs[]
  >- metis_tac[accounts_agree_except_trans]
  >- metis_tac[transient_agree_except_trans]
  >- metis_tac[imms_agree_except_trans]
  >- (`D.d_ret v'.vs_returndata = D.d_ret v.vs_returndata` by
        metis_tac[dead_wf_def] >> metis_tac[])
  >> irule LIST_REL_trans >> qexists_tac `v'.vs_requests` >>
     metis_tac[request_agree_except_trans]
QED

(* ===== Simulation between two initial states ===== *)

Definition ctx_sim_def:
  ctx_sim D ctx ctx' s s' <=>
    !fuel. terminates (run_context fuel ctx s) ==>
      ?fuel'. dead_result_rel D (run_context fuel ctx s)
                                (run_context fuel' ctx' s')
End

(* ctx_sim with the output fuel a fixed function f of the input fuel. *)
Definition ctx_sim_fuel_def:
  ctx_sim_fuel f D ctx ctx' s s' <=>
    !fuel. terminates (run_context fuel ctx s) ==>
      dead_result_rel D (run_context fuel ctx s) (run_context (f fuel) ctx' s')
End

Theorem ctx_sim_fuel_imp_ctx_sim:
  ctx_sim_fuel f D ctx ctx' s s' ==> ctx_sim D ctx ctx' s s'
Proof
  rw[ctx_sim_fuel_def, ctx_sim_def] >> metis_tac[]
QED

Theorem ctx_sim_fuel_trans:
  dead_wf D /\ ctx_sim_fuel f D C1 C2 s1 s2 /\
  ctx_sim_fuel g D C2 C3 s2 s3 ==>
  ctx_sim_fuel (g o f) D C1 C3 s1 s3
Proof
  rw[ctx_sim_fuel_def] >> first_x_assum drule >> strip_tac >>
  `terminates (run_context (f fuel) C2 s2)` by
    metis_tac[dead_result_rel_terminates] >>
  first_x_assum drule >> strip_tac >>
  metis_tac[dead_result_rel_trans]
QED

(* A per-function fuel map f lifted through calls: a callee runs on the
   fuel its caller has left, so n units of caller fuel become
   lift_fuel f n (o1PassLift's fn_bisim_fuel_run_context). *)
Definition lift_fuel_def:
  lift_fuel f 0 = 0 /\
  lift_fuel f (SUC n) = f (SUC (lift_fuel f n))
End

Theorem lift_fuel_I:
  lift_fuel I = I
Proof
  simp[FUN_EQ_THM] >> Induct >> simp[lift_fuel_def]
QED

(* CFGNormalization's fuel map on its output C': each split block at most
   doubles a function's fuel, and a function gains at most as many blocks
   as the largest function of C' has. *)
Definition cfg_norm_fuel_def:
  cfg_norm_fuel C' =
    lift_fuel (\n. 2 ** MAX_LIST (MAP (\fn. LENGTH fn.fn_blocks)
                                    C'.ctx_functions) * n)
End

(* The output fuel map of one pass run, on its output context C'. *)
Definition pass_fuel_def:
  pass_fuel pass C' =
    if pass = CFP_Simple VP_CFGNormalization then cfg_norm_fuel C' else I
End

Theorem ctx_transform_correct_ctx_sim:
  ctx_transform_correct ctx ctx' s ==> ctx_sim D ctx ctx' s s
Proof
  rw[ctx_transform_correct_def, ctx_sim_def] >>
  metis_tac[unit_result_rel_dead_result_rel]
QED

(* Initial states may differ only in their GAS-reading oracle. *)
Definition gas_variant_def:
  gas_variant (s : venom_state) s' <=>
    s' = (s with vs_gas_readings := s'.vs_gas_readings)
End

Theorem gas_variant_refl:
  gas_variant s s
Proof
  simp[gas_variant_def]
QED

Theorem gas_variant_trans:
  gas_variant s1 s2 /\ gas_variant s2 s3 ==> gas_variant s1 s3
Proof
  rw[gas_variant_def] >>
  qpat_x_assum `s3 = _` SUBST1_TAC >>
  qpat_x_assum `s2 = _` SUBST1_TAC >> simp[]
QED

(* The raw input of FmpLowering runs with its free-memory pointer, and its
   initial one, at fmp; the real state the lowered code runs from has its
   own, and otherwise the two differ only in their GAS-reading oracle. *)
Definition raw_variant_def:
  raw_variant (fmp : bytes32) (s : venom_state) s' <=>
    gas_variant s (s' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>)
End

(* ===== One pass run ===== *)

(* What run_configured_fn_pass_fold does for one pass on one function:
   the pass sees the observed unit with the function current, from a
   supply that covers it (so its fresh names are fresh), and the result
   passes the runner's checks. *)
Definition fn_pass_step_def:
  fn_pass_step rpolicy pass observed s fn out <=>
    lookup_unique_function fn.fn_name observed.cu_context.ctx_functions =
      SOME fn /\
    execute_configured_fn_pass rpolicy pass observed s fn = SOME out /\
    out.fpo_function.fn_name = fn.fn_name /\
    fn_pass_effects_hold (fn_pass_tag pass) fn out /\
    introduces_no_invoke_edges fn out.fpo_function /\
    ir_supply_covers_unit s observed /\
    ir_supply_extends s out.fpo_supply /\
    ir_supply_covers_fn out.fpo_supply out.fpo_function /\
    ir_supply_covers_unit out.fpo_supply observed
End

(* A function taken through a list of passes by such steps. *)
Definition fn_steps_def:
  (fn_steps rpolicy [] fn fn' <=> fn' = fn) /\
  (fn_steps rpolicy (pass::passes) fn fn' <=>
    ?observed s out.
      fn_pass_step rpolicy pass observed s fn out /\
      fn_steps rpolicy passes out.fpo_function fn')
End

(* The same, from the k-th run on, with R m of the m-th function along
   the way, the last included. *)
Definition fn_steps_from_def:
  (fn_steps_from R rpolicy k [] fn fn' <=> fn' = fn /\ R k fn) /\
  (fn_steps_from R rpolicy k (pass::passes) fn fn' <=>
    R k fn /\
    ?observed s out.
      fn_pass_step rpolicy pass observed s fn out /\
      fn_steps_from R rpolicy (SUC k) passes out.fpo_function fn')
End

Theorem fn_steps_from_fn_steps:
  !passes k fn fn'.
    fn_steps_from R rpolicy k passes fn fn' ==> fn_steps rpolicy passes fn fn'
Proof
  Induct >> simp[fn_steps_from_def, fn_steps_def] >> metis_tac[]
QED

Theorem fn_steps_from_mono:
  !passes k fn fn'.
    (!m h. R m h ==> R' m h) /\ fn_steps_from R rpolicy k passes fn fn' ==>
    fn_steps_from R' rpolicy k passes fn fn'
Proof
  Induct >> simp[fn_steps_from_def] >> metis_tac[]
QED

(* ===== Stage contexts ===== *)

(* C' is C with every function taken through pass by one step, each on an
   observed unit with C's entry, reservations and function names, related
   to C' by view. *)
Definition ctx_pass_stage_def:
  ctx_pass_stage rpolicy pass view C C' <=>
    C'.ctx_entry = C.ctx_entry /\
    C'.ctx_global_reserved = C.ctx_global_reserved /\
    LIST_REL
      (\fn fn'. ?observed s out.
         fn_pass_step rpolicy pass observed s fn out /\
         out.fpo_function = fn' /\
         observed.cu_context.ctx_entry = C.ctx_entry /\
         observed.cu_context.ctx_global_reserved = C.ctx_global_reserved /\
         ctx_fn_names observed.cu_context = ctx_fn_names C /\
         view C' fn observed)
      C.ctx_functions C'.ctx_functions
End

(* ===== Shape facts carried through every stage ===== *)

(* The entry function ends the unit's run itself: no return of any kind
   (RET, or the RETFMP and DRET the later passes and the desugaring use),
   which run_context would report as IntRet; and no parameter
   instruction anywhere, so that no pass can move one into its first
   block. *)
Definition entry_fn_no_return_def:
  entry_fn_no_return fn <=>
    EVERY (\inst. ~MEM inst.inst_opcode [RET; RETFMP; DRET]) (fn_insts fn)
End

Definition entry_fn_no_params_def:
  entry_fn_no_params fn <=>
    EVERY (\inst. ~is_param_opcode inst.inst_opcode) (fn_insts fn)
End

Theorem fn_insts_blocks_MEM:
  !bbs. MEM inst (fn_insts_blocks bbs) <=>
        ?bb. MEM bb bbs /\ MEM inst bb.bb_instructions
Proof
  Induct >> simp[fn_insts_blocks_def] >> metis_tac[]
QED

Theorem entry_fn_no_return_no_ret:
  entry_fn_no_return fn ==> entry_fn_no_ret fn
Proof
  simp[entry_fn_no_return_def, entry_fn_no_ret_def, EVERY_MEM, fn_insts_def,
       fn_insts_blocks_MEM] >>
  metis_tac[]
QED

Theorem get_params_no_param:
  EVERY (\inst. ~is_param_opcode inst.inst_opcode) insts ==>
  get_params insts = []
Proof
  Cases_on `insts` >> simp[get_params_def]
QED

Theorem entry_fn_no_params_get_params:
  entry_fn_no_params fn /\ fn.fn_blocks <> [] ==>
  get_params (HD fn.fn_blocks).bb_instructions = []
Proof
  Cases_on `fn.fn_blocks` >>
  gvs[entry_fn_no_params_def, fn_insts_def, fn_insts_blocks_def,
      get_params_no_param]
QED

(* Every INVOKE names a function of the context in its first operand. *)
Definition fn_invoke_ok_def:
  fn_invoke_ok names fn <=>
    !inst. MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
      ?lbl rest. inst.inst_operands = Label lbl :: rest /\ MEM lbl names
End

(* Every other label operand names a block of its own function or a
   reserved label: INVOKE targets are the only cross-function references,
   so one function's label map never touches another function's code. *)
Definition fn_label_refs_ok_def:
  fn_label_refs_ok fn <=>
    !inst l. MEM inst (fn_insts fn) /\ MEM (Label l) inst.inst_operands /\
             inst.inst_opcode <> INVOKE ==>
      MEM l (fn_labels fn) \/ reserved_label l
End

(* Section ownership, namespace disjointness and the resolved OFFSET sum
   are unit-level obligations. This only recognizes their operand sites. *)
Definition fn_data_label_operand_def:
  fn_data_label_operand inst l <=>
    ~reserved_label l /\
    ((inst.inst_opcode = OFFSET /\ ?delta. inst.inst_operands = [Lit delta; Label l]) \/
     (inst.inst_opcode = CODECOPY /\
      ?dst sz. inst.inst_operands = [dst; Label l; sz]))
End

Definition fn_label_refs_ok_at_def:
  fn_label_refs_ok_at shape fn <=>
    !inst l. MEM inst (fn_insts fn) /\ MEM (Label l) inst.inst_operands /\
             inst.inst_opcode <> INVOKE ==>
      MEM l (fn_labels fn) \/ reserved_label l \/
      (shape = ShapeO2 /\ fn_data_label_operand inst l)
End

Definition unit_label_refs_ok_def:
  unit_label_refs_ok unit <=>
    EVERY fn_label_refs_ok unit.cu_context.ctx_functions
End

(* No PHI in the first block: it has no predecessors (first_block_no_preds),
   so a PHI there is dead, and a pass that inserts a prologue there
   (FmpLowering's INITIAL_FMP, DretDesugar after the PARAMs) would put it
   before a PHI, which bb_well_formed forbids. *)
Definition first_block_no_phi_def:
  first_block_no_phi fn <=>
    EVERY (\inst. inst.inst_opcode <> PHI) (HD fn.fn_blocks).bb_instructions
End

Definition unit_first_block_no_phi_def:
  unit_first_block_no_phi unit <=>
    EVERY first_block_no_phi unit.cu_context.ctx_functions
End

(* Definite assignment of the source: every variable a use reads is
   written on every path to it.  SimplifyCFG's pre-walk needs it, and S3
   owes it (S2b). *)
Definition unit_defs_reach_uses_def:
  unit_defs_reach_uses unit <=>
    EVERY fn_defs_reach_uses unit.cu_context.ctx_functions
End

(* The lowering leaves every function's FMP convention unset; only
   FmpLowering sets it. *)
Definition unit_fmp_unsealed_def:
  unit_fmp_unsealed unit <=>
    EVERY (\fn. fn.fn_fmp_signature = NONE) unit.cu_context.ctx_functions
End

(* The unit's entry function has no parameter instruction (the lowering's
   entry function reads calldata, never PARAMs). *)
Definition unit_entry_no_params_def:
  unit_entry_no_params unit <=>
    !fn. MEM fn unit.cu_context.ctx_functions /\
         unit.cu_context.ctx_entry = SOME fn.fn_name ==>
         entry_fn_no_params fn
End

(* The per-function shape facts of o1_source_unit_ok that every pass keeps,
   with the well-formedness every pass keeps.  Of the raw-opcode
   restriction only no DRET is kept, which no pass introduces (the source
   never has one, so DretDesugar is the identity); the passes introduce
   the other opcodes it excludes.  No DALLOCA result is a gas or return-pc
   value: FmpLowering copies a DALLOCA result into its pointer variable,
   which opaque_use_ok would then forbid it to use. *)
Definition o1_fn_shape_def:
  o1_fn_shape ctx fn <=>
    wf_function fn /\ fn_inst_wf fn /\
    fn_shape_ok fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
    fn_invoke_ok (ctx_fn_names ctx) fn /\ fn_label_refs_ok fn /\
    no_dret fn /\
    (!inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
              MEM x inst.inst_outputs ==> ~gas_var fn x /\ ~retpc_var fn x) /\
    (ctx.ctx_entry = SOME fn.fn_name ==>
       entry_fn_no_return fn /\ entry_fn_no_params fn) /\
    (ctx.ctx_entry <> SOME fn.fn_name ==>
       EVERY (\inst. ~MEM inst.inst_opcode [STOP; RETURN]) (fn_insts fn))
End

Definition o1_fn_shape_at_def:
  o1_fn_shape_at shape ctx fn <=>
    wf_function fn /\ fn_inst_wf fn /\
    fn_shape_ok_at shape fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
    fn_invoke_ok (ctx_fn_names ctx) fn /\ fn_label_refs_ok_at shape fn /\
    no_dret fn /\
    (!inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
              MEM x inst.inst_outputs ==> ~gas_var fn x /\ ~retpc_var fn x) /\
    (ctx.ctx_entry = SOME fn.fn_name ==>
       entry_fn_no_return fn /\ entry_fn_no_params fn) /\
    (ctx.ctx_entry <> SOME fn.fn_name ==>
       EVERY (\inst. ~MEM inst.inst_opcode [STOP; RETURN]) (fn_insts fn))
End

(* At each DJMP that SimplifyCFG merges away, its selector must name the
   successor in the source state. The DFT schedule has its own relation. *)
Definition simplify_cfg_djmp_selects_def:
  simplify_cfg_djmp_selects inst vs lbl <=>
    ?sel targets addr.
      inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: targets /\
      targets <> [] /\ EVERY ($= (Label lbl)) targets /\
      eval_operand sel vs = SOME addr /\
      resolve_label_addr vs.vs_labels addr = SOME lbl
End

(* Passes that keep the entry block's opcodes keep the user PARAM count. *)
Theorem fn_user_param_count_entry_ops:
  fn.fn_blocks <> [] /\ fn'.fn_blocks <> [] /\
  MAP (\i. i.inst_opcode) (HD fn'.fn_blocks).bb_instructions =
    MAP (\i. i.inst_opcode) (HD fn.fn_blocks).bb_instructions ==>
  LENGTH (fn_user_param_insts fn') = LENGTH (fn_user_param_insts fn)
Proof
  rw[fn_user_param_insts_def, fn_entry_insts_def, entry_block_def, NULL_EQ] >>
  `!l. LENGTH (FILTER (\i. i.inst_opcode = PARAM) l) =
       LENGTH (FILTER (\op. op = PARAM) (MAP (\i. i.inst_opcode) l))` by
    (Induct >> rw[]) >>
  simp[]
QED

(* The observed unit's callees of fn are finished: each is reached from
   its form in the output context C', at row k, by the passes still to
   come, through functions with the shape facts of C' and rows R. *)
Definition walk_view_def:
  walk_view R rpolicy k later C' fn observed <=>
    !name g'.
      MEM name (fn_invoke_targets fn) /\
      lookup_function name C'.ctx_functions = SOME g' ==>
      ?g. lookup_function name observed.cu_context.ctx_functions = SOME g /\
          fn_steps_from (\m h. o1_fn_shape C' h /\ R m h) rpolicy k later g' g
End

Definition walk_view_at_def:
  walk_view_at shape R rpolicy k later C' fn observed <=>
    !name g'.
      MEM name (fn_invoke_targets fn) /\
      lookup_function name C'.ctx_functions = SOME g' ==>
      ?g. lookup_function name observed.cu_context.ctx_functions = SOME g /\
          fn_steps_from (\m h. o1_fn_shape_at shape C' h /\ R m h) rpolicy k later g' g
End

Theorem walk_view_fn_steps:
  walk_view R rpolicy k later C' fn observed /\
  MEM name (fn_invoke_targets fn) /\
  lookup_function name C'.ctx_functions = SOME g' ==>
  ?g. lookup_function name observed.cu_context.ctx_functions = SOME g /\
      fn_steps rpolicy later g' g
Proof
  rw[walk_view_def] >> first_x_assum drule_all >>
  metis_tac[fn_steps_from_fn_steps]
QED

(* Instruction ids are distinct across the context, as Python's global
   counter makes them: ConcretizeMemLoc keys imported callee allocations
   by ALLOCA id.  A pass keeps ids distinct within its function
   (wf_function); across functions the IR supply keeps them apart. *)
Definition o1_ctx_shape_def:
  o1_ctx_shape ctx <=>
    ctx_wf ctx /\ ctx_inst_ids_distinct ctx /\
    EVERY (o1_fn_shape ctx) ctx.ctx_functions
End

Definition o1_ctx_shape_at_def:
  o1_ctx_shape_at shape ctx <=>
    ctx_wf ctx /\ ctx_inst_ids_distinct ctx /\
    EVERY (o1_fn_shape_at shape ctx) ctx.ctx_functions
End

(* ===== Step contract: structural, per run ===== *)

(* New block labels and instruction ids come from the supply, so they are
   unused anywhere in the observed unit. *)
Definition fresh_names_ok_def:
  fresh_names_ok s fn fn' <=>
    (!l. MEM l (fn_labels fn') ==>
         MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels) /\
    (!id. MEM id (fn_ir_inst_ids fn') ==>
          MEM id (fn_ir_inst_ids fn) \/ ~MEM id s.irs_used_inst_ids)
End

(* A label map renames only block labels of the input that the output no
   longer has, never the entry label (the function's name). *)
Definition label_map_sources_ok_def:
  label_map_sources_ok fn fn' label_map <=>
    EVERY (\e. MEM (FST e) (fn_labels fn) /\ FST e <> fn.fn_name /\
               ~MEM (FST e) (fn_labels fn')) label_map
End

(* The supply's used instruction ids are below its next one
   (ir_supply_inst_ok): true of the initial supply, and what makes a fresh
   id fresh; every run keeps it. *)
Definition o1_step_contract_def:
  o1_step_contract rpolicy pass <=>
    !observed s fn out.
      fn_pass_step rpolicy pass observed s fn out /\
      o1_ctx_shape observed.cu_context /\ ir_supply_inst_ok s ==>
      o1_fn_shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply
End

Definition o1_step_contract_with_shape_def:
  o1_step_contract_with_shape shape rpolicy pass <=>
    !observed s fn out.
      fn_pass_step rpolicy pass observed s fn out /\
      o1_ctx_shape_at shape observed.cu_context /\ ir_supply_inst_ok s ==>
      o1_fn_shape_at shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply
End

(* What MakeSSA needs of a function it is run on: every block reachable,
   definitions reaching their uses, and the PHIs already present (none on
   the first run) single-defined, covering their predecessors along CFG
   edges, and non-degenerate. *)
Definition make_ssa_input_ok_def:
  make_ssa_input_ok fn <=>
    all_reachable fn /\ fn_defs_reach_uses fn /\
    fn_phi_operands_single_def fn /\ fn_phis_cover_preds fn /\
    fn_phi_outputs_single_def fn /\ fn_phis_non_degenerate fn /\
    (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
       inst.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
       !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
         fn_cfg_edge fn l bb.bb_label)
End

(* make_ssa_input_ok reads only the blocks, so sealing a function's fmp
   signature keeps it. *)
Theorem make_ssa_input_ok_fmp_signature[simp]:
  make_ssa_input_ok (fn with fn_fmp_signature := x) <=> make_ssa_input_ok fn
Proof
  `!f p. is_fn_path (f with fn_fmp_signature := x) p = is_fn_path f p` by
    (recInduct is_fn_path_ind >> simp[is_fn_path_def, fn_cfg_edge_def]) >>
  `fn_cfg_edge (fn with fn_fmp_signature := x) = fn_cfg_edge fn` by
    simp[FUN_EQ_THM, fn_cfg_edge_def] >>
  `fn_entry_label (fn with fn_fmp_signature := x) = fn_entry_label fn` by
    simp[fn_entry_label_def, entry_block_def] >>
  simp[make_ssa_input_ok_def, all_reachable_def, fn_reachable_def,
       fn_defs_reach_uses_def, def_on_all_paths_def,
       fn_phi_operands_single_def_def, fn_phis_cover_preds_def,
       fn_phi_outputs_single_def_def, fn_phis_non_degenerate_def, fn_insts_def]
QED

(* A function's FMP convention, if set, has no hidden FMP parameter.  The
   lowering leaves every convention unset and every pass but FmpLowering
   keeps it (fn_pass_step_fmp_sig_no_param). *)
Definition fmp_sig_no_param_def:
  fmp_sig_no_param fn <=>
    !sig. fn.fn_fmp_signature = SOME sig ==> ~sig.fms_has_fmp_param
End

(* Every pass but FmpLowering keeps the FMP convention, so it keeps
   fmp_sig_no_param. *)
Theorem fn_pass_step_fmp_sig_no_param:
  fn_pass_step rpolicy pass observed s fn out /\
  fn_pass_tag pass <> VP_FmpLowering /\
  fmp_sig_no_param fn ==>
  fmp_sig_no_param out.fpo_function
Proof
  rw[fn_pass_step_def, fn_pass_effects_hold_def, fn_abi_effect_holds_def,
     fn_fmp_convention_eq_def, fmp_sig_no_param_def] >>
  Cases_on `fn_pass_tag pass` >> gvs[fn_pass_abi_effect_def]
QED

(* The per-function stage rows: what a run may assume of the function it
   is given and must establish of the one it returns, where the stage
   table o1_inv below cannot reach, since the walk runs each pass on one
   function at a time in a mixed context.  Row k holds of a function that
   has been through the first k walk passes; from row 3 on (after
   ConcretizeMemLoc) the function has no ALLOCA, which SingleUseExpansion
   needs, since it would expand the literal operand of one.  From row 4
   (after FmpLowering, which puts the parameters first) to row 7 every
   block's pseudo-instructions come first, and only the entry block has
   parameter instructions: DFT keeps the pseudo-instructions in front of
   the instructions it reschedules, so a PHI it found after another
   instruction would move, and MakeSSA and SimplifyCFG keep the prefix
   only because the blocks they rewrite or merge have no parameters.
   From row 5 (after MakeSSA's second run) to row 7 the function is in
   SSA form, as the stage rows 5 to 7 say of every function: off SSA, DFT
   can schedule a use after a redefinition of its variable, which breaks
   the call-check shape it owes.  Row 8 is DFT's output, and
   CFGNormalization needs none of these of it.  Row 6 also has every block reachable,
   as stage row 6 does: SingleUseExpansion keeps SSA only then.  Up to
   row 4 (MakeSSA's second run) the function is a valid MakeSSA input,
   and up to row 3 (FmpLowering) it satisfies pre_fmp_syntax_ok. *)
Definition o1_fn_row_def:
  o1_fn_row (k : num) fn <=>
    (3 <= k ==> EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn)) /\
    (4 <= k /\ k <= 7 ==>
       fn_pseudos_prefix fn /\
       EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks)) /\
    (5 <= k /\ k <= 7 ==> wf_ssa fn) /\
    (k = 6 ==> all_reachable fn) /\
    (k <= 4 ==> make_ssa_input_ok fn) /\
    (k <= 3 ==> pre_fmp_syntax_ok fn)
End

(* The step contract of the k-th walk run: the step contract, with row k
   of the function rows assumed of the input and row k+1 owed of the
   output. *)
Definition o1_step_contract_at_def:
  o1_step_contract_at k rpolicy pass <=>
    !observed s fn out.
      fn_pass_step rpolicy pass observed s fn out /\
      o1_ctx_shape observed.cu_context /\ ir_supply_inst_ok s /\
      o1_fn_row k fn ==>
      o1_fn_shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply /\
      o1_fn_row (SUC k) out.fpo_function
End

Definition o1_step_contract_at_with_shape_def:
  o1_step_contract_at_with_shape shape k rpolicy pass <=>
    !observed s fn out.
      fn_pass_step rpolicy pass observed s fn out /\
      o1_ctx_shape_at shape observed.cu_context /\ ir_supply_inst_ok s /\
      o1_fn_row k fn ==>
      o1_fn_shape_at shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply /\
      o1_fn_row (SUC k) out.fpo_function
End

(* The step contracts of a pass list whose first pass is the k-th run. *)
Definition o1_step_contracts_from_def:
  (o1_step_contracts_from rpolicy k [] <=> T) /\
  (o1_step_contracts_from rpolicy k (pass::passes) <=>
     o1_step_contract_at k rpolicy pass /\
     o1_step_contracts_from rpolicy (SUC k) passes)
End

Definition o1_step_contracts_from_with_shape_def:
  (o1_step_contracts_from_with_shape shape rpolicy k [] <=> T) /\
  (o1_step_contracts_from_with_shape shape rpolicy k (pass::passes) <=>
     o1_step_contract_at_with_shape shape k rpolicy pass /\
     o1_step_contracts_from_with_shape shape rpolicy (SUC k) passes)
End

(* A pass with the plain step contract that takes row k to row k+1 has
   the k-th step contract. *)
Theorem o1_step_contract_at_preserve:
  o1_step_contract rpolicy pass /\
  (!observed s fn out.
     fn_pass_step rpolicy pass observed s fn out /\
     o1_ctx_shape observed.cu_context /\ ir_supply_inst_ok s /\
     o1_fn_row k fn ==>
     o1_fn_row (SUC k) out.fpo_function) ==>
  o1_step_contract_at k rpolicy pass
Proof
  simp[o1_step_contract_at_def, o1_step_contract_def] >> metis_tac[]
QED

(* ===== Stage contract: semantic, between stage contexts ===== *)

(* The initial state of a stage run: the pipeline's initial state, with
   the dynamic-memory pointer at the run's initial free-memory pointer,
   as the entry state has it (FmpLowering seeds its pointer variable from
   vs_initial_fmp), and "code_end" bound to the code/data boundary
   (code_layout_valid), which LowerDload's ADD [_; Label "code_end"]
   reads.  The call is not static, as the entry state's call is
   (call_state_rel): under a static call SSTORE and the other state
   writes abort, and DFT, which does not order them against the reads
   after them, could then run a read the original run never reaches. *)
Definition o1_run_state_ok_def:
  o1_run_state_ok vs <=>
    o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ ~vs.vs_call_ctx.cc_static
End

(* The lowered-phase fact with the frame pointer read off the state: the
   semantics never writes vs_initial_fmp, so this is lowered_mem_ok at the
   initial state's fmp along every run. *)
Definition lowered_mem_fact_def:
  lowered_mem_fact eom ctx fn inst s <=>
    lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s
End

(* The stage contract of one pass run, between consecutive stage contexts
   C and C' and one initial state: every terminating run of C is matched
   by a run of C' up to a well-formed set D of dead bytes, and the stage
   invariant I of C becomes I' of C'.  pre
   relates the input to the output (an ordering the pass keeps, say); a
   fact about the input alone belongs in I. *)
Definition o1_stage_contract_def:
  o1_stage_contract rpolicy D pass view pre I I' <=>
    !C C' vs.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\ dead_wf D /\
      o1_ctx_shape C /\ o1_run_state_ok vs /\ I C vs ==>
      ctx_sim_fuel (pass_fuel pass C') D C C' vs vs /\ I' C' vs
End

Definition o1_stage_contract_at_shape_def:
  o1_stage_contract_at_shape shape rpolicy D pass view pre I I' <=>
    !C C' vs.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\ dead_wf D /\
      o1_ctx_shape_at shape C /\ o1_run_state_ok vs /\ I C vs ==>
      ctx_sim_fuel (pass_fuel pass C') D C C' vs vs /\ I' C' vs
End

(* How a stage run's input state may differ from its output state: in the
   GAS-reading oracle (NONE), and for FmpLowering (SOME fmp) also in the
   free-memory pointers, which are fmp before the lowering.  Every output
   state starts its free memory at or above the output's static layout
   end (ConcretizeMemLoc's DALLOCA region needs it); FmpLowering's is
   also at most fmp. *)
Definition fmp_variant_def:
  fmp_variant NONE s s' = gas_variant s s' /\
  fmp_variant (SOME fmp) s s' = raw_variant fmp s s'
End

Definition fmp_variant_room_def:
  fmp_variant_room NONE (C : venom_context) (s : venom_state) =
    (!eom. max_live_eom C = SOME eom ==> eom <= w2n s.vs_initial_fmp /\ eom < 2 ** 254) /\
  fmp_variant_room (SOME fmp) C s =
    (w2n s.vs_initial_fmp <= w2n (fmp : bytes32) /\
     !eom. max_live_eom C = SOME eom ==>
       initial_fmp_value (w2n s.vs_initial_fmp) eom <= w2n fmp /\ eom < 2 ** 254)
End

Theorem fmp_variant_room_raw_eom:
  fmp_variant_room (SOME fmp) C s /\ max_live_eom C = SOME eom ==>
  eom <= w2n fmp
Proof
  simp[fmp_variant_room_def] >> strip_tac >>
  `eom <= initial_fmp_value (w2n s.vs_initial_fmp) eom` by
    (simp[initial_fmp_value_def] >>
     mp_tac (Q.INST [`n` |-> `MAX eom (w2n s.vs_initial_fmp)`] ceil32_ge) >>
     simp[MAX_DEF]) >>
  qpat_x_assum `!n. max_live_eom C = SOME n ==> _` (drule_then assume_tac) >>
  decide_tac
QED

Theorem fmp_variant_room_transport:
  fmp_variant_room (SOME fmp) C target /\
  max_live_eom C' = max_live_eom C /\
  target'.vs_initial_fmp = target.vs_initial_fmp /\
  raw.vs_initial_fmp = fmp ==>
  fmp_variant_room (SOME fmp) C' target' /\ fmp_variant_room NONE C' raw
Proof
  strip_tac >> conj_tac
  >- fs[fmp_variant_room_def] >>
  simp[fmp_variant_room_def] >> rpt strip_tac
  >- metis_tac[fmp_variant_room_raw_eom] >>
  fs[fmp_variant_room_def]
QED

(* Choose the input oracle before testing its invariant. Reachability-based
   memory invariants can depend on GAS values. At the lowering boundary the
   source producer supplies the invariant for the chosen input. *)
Definition o1_stage_contract_gas_def:
  o1_stage_contract_gas rpolicy D fo pass view pre I I' <=>
    !C C' vs'.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\ dead_wf D /\
      o1_ctx_shape C /\ o1_run_state_ok vs' ==>
      ?vs. fmp_variant fo vs vs' /\
           (I C vs /\ fmp_variant_room fo C' vs' ==>
            ctx_sim_fuel (pass_fuel pass C') D C C' vs vs' /\ I' C' vs')
End

Definition o1_stage_contract_gas_at_shape_def:
  o1_stage_contract_gas_at_shape shape rpolicy D fo pass view pre I I' <=>
    !C C' vs'.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\ dead_wf D /\
      o1_ctx_shape_at shape C /\ o1_run_state_ok vs' ==>
      ?vs. fmp_variant fo vs vs' /\
           (I C vs /\ fmp_variant_room fo C' vs' ==>
            ctx_sim_fuel (pass_fuel pass C') D C C' vs vs' /\ I' C' vs')
End

Theorem gas_variant_run_state_ok:
  gas_variant vs_in vs_out /\ o1_run_state_ok vs_out ==>
  o1_run_state_ok vs_in
Proof
  rw[gas_variant_def] >>
  qpat_x_assum `vs_out = _` mp_tac >>
  disch_then (fn th => RULE_ASSUM_TAC (ONCE_REWRITE_RULE [th])) >>
  gvs[o1_run_state_ok_def, o1_initial_state_ok_def, code_layout_valid_def]
QED

Definition any_view_def:
  any_view (C' : venom_context) (fn : ir_function)
           (observed : compilation_unit) <=> T
End

Definition no_pre_def:
  no_pre (C : venom_context) (C' : venom_context) <=> T
End

(* ===== The stage invariants ===== *)

(* Until FmpLowering, no function has its FMP convention set or an FMP
   operation but DALLOCA: the source has none (raw_opcode_ok,
   unit_fmp_unsealed) and no earlier pass adds one. *)
Definition fmp_free_ctx_def:
  fmp_free_ctx C <=>
    EVERY (\fn. fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn)
      C.ctx_functions
End

(* Every function comes after its callees in names: the walk's order. *)
Definition callee_first_def:
  callee_first names fns <=>
    !g callee. MEM g fns /\ MEM callee (fn_invoke_targets g) ==>
      list_precedes callee g.fn_name names
End

(* Before ConcretizeMemLoc: the raw phase of the shared memory invariant,
   and what ConcretizeMemLoc needs of its input: no static layout yet,
   the pointer discipline above a reserved fixed region, and
   taint reaching only the dead bytes D.  S3's conclusion, with
   well-formed global reservations, which max_live_eom (row 3 on)
   requires and the walk never changes; the lowering reserves nothing in
   the runtime unit and one interval in the deploy unit.  Also the no-wrap
   bound on DLOAD/DLOADBYTES source offsets that LowerDload's expansion
   needs (dload_offset_ok), and the alloca frontier headroom its new
   scratch sites need (dload_headroom_ok). *)
Definition o1_src_inv_def:
  o1_src_inv D C vs <=>
    reserved_intervals_wf C.ctx_global_reserved /\ mem_inv raw_mem_ok C vs /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    (?lo. fixed_region_reserved lo C /\ ptr_discipline lo C vs) /\
    taint_within D C vs /\ fmp_free_ctx C /\
    mem_inv dload_offset_ok C vs /\ mem_inv dload_headroom_ok C vs
End

(* The pre-walk's input, the lowering's output: no PHI, and every variable
   a use reads is written on every path to it (S3 owes the latter; the
   source shape gives the former).  SimplifyCFG needs both: they make its
   PHI fix-up and its dropped JNZ conditions invisible. *)
Definition o1_pre_walk_inv_def:
  o1_pre_walk_inv D C vs <=>
    o1_src_inv D C vs /\
    EVERY (\fn. fn_defs_reach_uses fn /\
                EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
      C.ctx_functions
End

(* The walk's input (row 0), SimplifyCFG's pre-walk output: every block
   reachable, definite assignment, and no PHI reading a variable written
   twice (vacuous here, with no PHI yet), which MakeSSA needs. *)
Definition o1_walk_src_inv_def:
  o1_walk_src_inv D C vs <=>
    o1_src_inv D C vs /\
    EVERY (\fn. all_reachable fn /\ fn_defs_reach_uses fn /\
                fn_phi_operands_single_def fn /\ fn_phis_cover_preds fn)
      C.ctx_functions /\
    EVERY make_ssa_input_ok C.ctx_functions
End

(* After ConcretizeMemLoc: every access below the context's layout end,
   max_live_eom (the largest function layout end and global reserved end),
   where codegen's spill regions start, or in the dynamic region.  The
   bound is the context's, not existential over any upper bound, so it is
   not satisfiable by a large eom.  FmpLowering, which relocates the
   dynamic allocations, also needs their pointers used only as addresses
   within their site (ptr_discipline's facts at eom, with the syntactic
   part weakened to fn_static_ptr_ok, which survives ALLOCA becoming a
   literal) and taint reaching only the dead bytes D. *)
Definition o1_static_inv_def:
  o1_static_inv D C vs <=>
    (?eom. max_live_eom C = SOME eom /\ mem_inv (static_mem_ok eom) C vs /\
           (!entry out.
              C.ctx_entry = SOME entry /\ lookup_function entry C.ctx_functions = SOME out ==>
              (!lbl bound. FLOOKUP out.fn_bb_eom lbl = SOME bound ==> bound <= eom) /\
              (!stk PG G tn fn inst s bound.
                 frame_reachable vs C stk PG G tn fn inst s /\
                 FLOOKUP out.fn_bb_eom
                   (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) =
                   SOME bound ==>
                 access_ok bound G fn inst s)) /\
           ?P. EVERY (fn_static_ptr_ok P) C.ctx_functions /\
               !stk PG G tn fn inst s.
                 frame_reachable vs C stk PG G tn fn inst s ==>
                 access_ok eom G fn inst s /\ taint_ok fn tn inst s) /\
    taint_within D C vs /\ fmp_free_ctx C
End

(* After FmpLowering: static, or dynamic at or above the initial fmp. *)
Definition o1_lowered_inv_def:
  o1_lowered_inv C vs <=>
    ?eom. max_live_eom C = SOME eom /\ mem_inv (lowered_mem_fact eom) C vs
End

(* Rows 5 to 8 (SimplifyCFG's, SUE's, DFT's and the next run's input) add
   wf_ssa: MakeSSA's second run establishes it and the later runs keep it.
   Row 6 also has every block reachable, which SimplifyCFG establishes:
   SUE's copies of literals keep wf_ssa only in reachable blocks. *)
Definition o1_ssa_inv_def:
  o1_ssa_inv C vs <=> o1_lowered_inv C vs /\ EVERY wf_ssa C.ctx_functions
End

(* The invariant of the k-th stage context of the walk (k = 0 its input,
   k = 9 its output).  A pass run's contract takes row k to row k+1; a
   fact a run needs of its input is a conjunct of its row, put there by
   the run that establishes it, and a conjunct of row 0 is a premise of
   S4 that the lowering stage owes.  A row may speak of the dead bytes D
   the runs are matched up to.  Up to FmpLowering, which seals a
   function after its callees, the functions are in a callee-first
   order.  Rows 1 to 3 are in SSA form (MakeSSA's first run establishes
   it, LowerDload's fresh variables and ConcretizeMemLoc keep it), which
   the pointer provenance of ConcretizeMemLoc and FmpLowering needs. *)
Definition o1_inv_def:
  o1_inv (D : dead) (k : num) =
    if k = 0 then
      (\C vs. o1_walk_src_inv D C vs /\ ?names. callee_first names C.ctx_functions)
    else if k <= 2 then
      (\C vs. o1_src_inv D C vs /\ EVERY make_ssa_input_ok C.ctx_functions /\
               EVERY ssa_form C.ctx_functions /\
               ?names. callee_first names C.ctx_functions)
    else if k = 3 then
      (\C vs. o1_static_inv D C vs /\ EVERY make_ssa_input_ok C.ctx_functions /\
               EVERY ssa_form C.ctx_functions /\
               ?names. callee_first names C.ctx_functions)
    else if k = 4 then
      (\C vs. o1_lowered_inv C vs /\ EVERY make_ssa_input_ok C.ctx_functions)
    else if k = 5 \/ k = 7 \/ k = 8 then o1_ssa_inv
    else if k = 6 then
      (\C vs. o1_ssa_inv C vs /\ EVERY all_reachable C.ctx_functions)
    else o1_lowered_inv
End

(* What the k-th run's contract may assume of its stage contexts besides
   the rows of o1_inv: the function rows, row k of the input's functions
   and row k+1 of the output's, which the step contracts establish along
   the walk. *)
Definition o1_pre_def:
  o1_pre k (C : venom_context) (C' : venom_context) <=>
    EVERY (o1_fn_row k) C.ctx_functions /\
    EVERY (o1_fn_row (SUC k)) C'.ctx_functions
End

(* ===== The schedule ===== *)

(* The view of the k-th walk pass: callees are observed after the passes
   that follow it. *)
Definition o1_walk_view_def:
  o1_walk_view rpolicy k =
    walk_view o1_fn_row rpolicy (SUC k) (DROP (SUC k) o1_fn_passes)
End

Definition o1_walk_view_at_def:
  o1_walk_view_at shape rpolicy k =
    walk_view_at shape o1_fn_row rpolicy (SUC k) (DROP (SUC k) o1_fn_passes)
End

(* The stage contract of the k-th run of the walk. *)
Definition o1_run_contract_def:
  o1_run_contract rpolicy D k <=>
    o1_stage_contract rpolicy D (EL k o1_fn_passes) (o1_walk_view rpolicy k)
      (o1_pre k) (o1_inv D k) (o1_inv D (SUC k))
End

Definition o1_run_contract_at_shape_def:
  o1_run_contract_at_shape shape rpolicy D k <=>
    o1_stage_contract_at_shape shape rpolicy D (EL k o1_fn_passes) (o1_walk_view_at shape rpolicy k)
      (o1_pre k) (o1_inv D k) (o1_inv D (SUC k))
End

(* The k-th run's contract with its input state chosen from its output
   state: FmpLowering's raw input runs at the free-memory pointer fmp. *)
Definition o1_run_contract_gas_def:
  o1_run_contract_gas rpolicy D fmp k <=>
    o1_stage_contract_gas rpolicy D (if k = 3 then SOME fmp else NONE)
      (EL k o1_fn_passes)
      (o1_walk_view rpolicy k) (o1_pre k) (o1_inv D k) (o1_inv D (SUC k))
End

Definition o1_run_contract_gas_at_shape_def:
  o1_run_contract_gas_at_shape shape rpolicy D fmp k <=>
    o1_stage_contract_gas_at_shape shape rpolicy D (if k = 3 then SOME fmp else NONE)
      (EL k o1_fn_passes)
      (o1_walk_view_at shape rpolicy k) (o1_pre k) (o1_inv D k) (o1_inv D (SUC k))
End

Theorem o1_fn_shape_at_o1[simp]:
  o1_fn_shape_at ShapeO1 ctx fn <=> o1_fn_shape ctx fn
Proof
  simp[o1_fn_shape_at_def, o1_fn_shape_def, fn_label_refs_ok_at_def, fn_label_refs_ok_def]
QED

Theorem o1_ctx_shape_at_o1[simp]:
  o1_ctx_shape_at ShapeO1 ctx <=> o1_ctx_shape ctx
Proof
  simp[o1_ctx_shape_at_def, o1_ctx_shape_def, EVERY_MEM]
QED

Theorem walk_view_at_o1[simp]:
  walk_view_at ShapeO1 R rpolicy k later C' fn observed <=>
  walk_view R rpolicy k later C' fn observed
Proof
  simp[walk_view_at_def, walk_view_def]
QED

Theorem o1_stage_contract_at_shape_o1[simp]:
  o1_stage_contract_at_shape ShapeO1 rpolicy D pass view pre stage_inv stage_inv' <=>
  o1_stage_contract rpolicy D pass view pre stage_inv stage_inv'
Proof
  simp[o1_stage_contract_at_shape_def, o1_stage_contract_def]
QED

Theorem o1_stage_contract_gas_at_shape_o1[simp]:
  o1_stage_contract_gas_at_shape ShapeO1 rpolicy D fo pass view pre stage_inv stage_inv' <=>
  o1_stage_contract_gas rpolicy D fo pass view pre stage_inv stage_inv'
Proof
  simp[o1_stage_contract_gas_at_shape_def, o1_stage_contract_gas_def]
QED

Theorem o1_step_contract_with_shape_o1[simp]:
  o1_step_contract_with_shape ShapeO1 rpolicy pass <=> o1_step_contract rpolicy pass
Proof
  simp[o1_step_contract_with_shape_def, o1_step_contract_def]
QED

Theorem o1_step_contract_at_with_shape_o1[simp]:
  o1_step_contract_at_with_shape ShapeO1 k rpolicy pass <=>
  o1_step_contract_at k rpolicy pass
Proof
  simp[o1_step_contract_at_with_shape_def, o1_step_contract_at_def]
QED

Theorem o1_step_contracts_from_with_shape_o1[simp]:
  !passes k. o1_step_contracts_from_with_shape ShapeO1 rpolicy k passes <=>
             o1_step_contracts_from rpolicy k passes
Proof
  Induct >> simp[o1_step_contracts_from_with_shape_def, o1_step_contracts_from_def]
QED

Theorem o1_walk_view_at_o1[simp]:
  o1_walk_view_at ShapeO1 rpolicy k = o1_walk_view rpolicy k
Proof
  simp[FUN_EQ_THM, o1_walk_view_at_def, o1_walk_view_def]
QED

Theorem o1_run_contract_at_shape_o1:
  o1_run_contract_at_shape ShapeO1 rpolicy D k <=> o1_run_contract rpolicy D k
Proof
  simp[o1_run_contract_at_shape_def, o1_run_contract_def]
QED

Theorem o1_run_contract_gas_at_shape_o1:
  o1_run_contract_gas_at_shape ShapeO1 rpolicy D fmp k <=>
  o1_run_contract_gas rpolicy D fmp k
Proof
  simp[o1_run_contract_gas_at_shape_def, o1_run_contract_gas_def]
QED
