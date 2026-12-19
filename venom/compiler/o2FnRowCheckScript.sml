Theory o2FnRowCheck
Ancestors
  o2PassContract o1PassContract fnScheduleRowContract
  o2UnitShapeDefs unitShapeDefs venomPassSchedule venomPassDispatcher
  venomFnScheduleRunner irSupply venomWeakSsaDefs callLayoutDefs
  fmpRestoreCheck cfgWf venomWf venomInst list o2ScfgDjumpInvariantDefs

Definition o2_fn_row_def:
  o2_fn_row (k : num) fn <=>
    (* R1 opcode absence, every row *)
    EVERY (\inst. inst.inst_opcode <> MEMTOP) (fn_insts fn) /\
    (* R2 pre-SSA input of the first SimplifyCFG and MakeSSA *)
    (k <= 1 ==> EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn)) /\
    (* R3 parameter instructions only in the entry block, up to the
       SimplifyCFG at position 13 *)
    (k <= 12 ==>
       EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks)) /\
    (* R4 pre-FMP syntax up to FmpLowering's input *)
    (k <= 37 ==> pre_fmp_syntax_ok fn) /\
    (* R5 definite assignment: row zero, and MakeSSA's three inputs *)
    (MEM k [0; 1; 9; 38] ==> fn_defs_reach_uses fn) /\
    (* R6 PHI input facts at the second and third MakeSSA inputs *)
    (MEM k [9; 38] ==>
       fn_phi_operands_single_def fn /\ fn_phis_cover_preds fn /\
       fn_phi_outputs_single_def fn /\
       (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
          inst.inst_opcode = PHI ==>
          ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
          !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
            fn_cfg_edge fn l bb.bb_label)) /\
    (* R7 every block reachable, where a reader asks it *)
    ((1 <= k /\ k <= 4) \/ (7 <= k /\ k <= 9) \/ (13 <= k /\ k <= 18) \/
     (23 <= k /\ k <= 38) \/ (42 <= k /\ k <= 57) ==> all_reachable fn) /\
    (* R8 full SSA *)
    (2 <= k /\ k <= 59 /\ ~MEM k [6; 9; 12; 20; 21; 22; 38; 41] ==>
       wf_ssa fn) /\
    (* R9 weak SSA after each SCCP until the next SimplifyCFG *)
    (MEM k [6; 12; 20; 21; 22; 41] ==> ssa_weak fn) /\
    (* R10 pseudo-instructions first in every block *)
    (k = 2 \/ (10 <= k /\ k <= 17) \/ (39 <= k /\ k <= 58) ==>
       fn_pseudos_prefix fn) /\
    (* R11 no ALLOCA after ConcretizeMemLoc, up to SingleUseExpansion *)
    (37 <= k /\ k <= 57 ==>
       EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn)) /\
    (* R12 canonical parameter prefix from FmpLowering to FmpPrune *)
    (38 <= k /\ k <= 55 ==> canonical_param_prefix fn) /\
    (* R13 no ADD with a label second, up to AlgebraicOptimization's last input *)
    (k <= 47 ==>
       EVERY (\inst. inst.inst_opcode = ADD ==>
                ~?op l. inst.inst_operands = [op; Label l]) (fn_insts fn)) /\
    (k <= 8 ==> EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn))
End

Definition o2_fn_row_no_djmp_def:
  o2_fn_row_no_djmp k fn <=>
    o2_fn_row k fn /\ EVERY (\inst. inst.inst_opcode <> DJMP) (fn_insts fn)
End

Definition o2_fn_row_djmp_inv_def:
  o2_fn_row_djmp_inv k fn <=>
    o2_fn_row k fn /\ (k <= 41 ==> scfg_djmp_inv (k <= 16) fn)
End

Definition inst_label_refs_ok_at_def:
  (inst_label_refs_ok_at ShapeO1 labels inst <=>
     !l. MEM (Label l) inst.inst_operands /\ inst.inst_opcode <> INVOKE ==>
         MEM l labels \/ reserved_label l) /\
  (inst_label_refs_ok_at ShapeO2 labels inst <=>
     !l. MEM (Label l) inst.inst_operands /\ inst.inst_opcode <> INVOKE ==>
         MEM l labels \/ reserved_label l \/ fn_data_label_operand inst l)
End

Definition walk_cert_inst_def:
  walk_cert_inst sh ctx fn s oi <=>
    inst_wf oi /\ inst_shape_ok_at sh oi /\
    inst_label_refs_ok_at sh (fn_labels fn) oi /\
    (oi.inst_opcode = INVOKE ==>
       ?l rest. oi.inst_operands = Label l :: rest /\ MEM l (ctx_fn_names ctx)) /\
    oi.inst_opcode <> DRET /\
    (oi.inst_opcode = DALLOCA ==> MEM oi (fn_insts fn)) /\
    (ctx.ctx_entry = SOME fn.fn_name ==>
       ~is_param_opcode oi.inst_opcode /\ ~MEM oi.inst_opcode [RET; RETFMP; DRET]) /\
    (ctx.ctx_entry <> SOME fn.fn_name ==> ~MEM oi.inst_opcode [STOP; RETURN]) /\
    (MEM oi.inst_id (fn_ir_inst_ids fn) \/ ~MEM oi.inst_id s.irs_used_inst_ids)
End

Definition walk_cert_def:
  walk_cert sh px ctx s fn out <=>
    let fn' = out.fpo_function in
    (* blocks: same labels in the same order, no label map *)
    MAP (\bb. bb.bb_label) fn'.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks /\
    out.fpo_label_map = [] /\
    (* CFG edges only shrink *)
    (!a b. fn_cfg_edge fn' a b ==> fn_cfg_edge fn a b) /\
    (* block form and ids: carried per pass *)
    EVERY bb_well_formed fn'.fn_blocks /\
    fn_inst_ids_distinct fn' /\
    first_block_no_phi fn' /\
    (* the opaque variables: none gained, their shape kept *)
    (!x. retpc_var fn' x ==> retpc_var fn x) /\
    (!x. gas_var fn' x ==> gas_var fn x) /\
    (retpc_shape_ok fn /\ opaque_use_ok fn ==>
       retpc_shape_ok fn' /\ opaque_use_ok fn') /\
    (* every output instruction *)
    EVERY (walk_cert_inst sh ctx fn s) (fn_insts fn') /\
    (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn) \/ isPREFIX px v) /\
    (* supply: an id it newly marks used is below its next id *)
    (!id. MEM id out.fpo_supply.irs_used_inst_ids ==>
          MEM id s.irs_used_inst_ids \/ id < out.fpo_supply.irs_next_inst)
End

val walk_cert_structural_statement = ``
  !sh px rp pass observed s fn out.
    fn_pass_step rp pass observed s fn out /\
    o1_ctx_shape_at sh observed.cu_context /\ ir_supply_inst_ok s /\
    walk_cert sh px observed.cu_context s fn out ==>
    o1_fn_shape_at sh observed.cu_context out.fpo_function /\
    fresh_names_ok s fn out.fpo_function /\
    label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
    ir_supply_inst_ok out.fpo_supply
``;

val walk_cert_no_alloca_names_statement = ``
  !sh ctx s fn out.
    walk_cert sh "formal_var_" ctx s fn out /\
    EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn) ==>
    EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars out.fpo_function)
``;

val o2_phi_elimination_walk_step_statement = ``
  !R rp k.
    MEM R [o2_fn_row_no_djmp; o2_fn_row_djmp_inv] /\
    MEM k [2; 10; 17; 39; 50] ==>
    rows_step_contract_with_shape ShapeO2 R k rp
      (CFP_Simple VP_PhiElimination)
``;

val o2_sccp_walk_step_statement = ``
  !rp k.
    MEM k [5; 11; 19; 40] ==>
    rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv k rp
      (CFP_Simple VP_SCCP)
``;

val _ =
  List.app
    (fn (name, statement) =>
      if List.null (Term.free_vars statement) andalso Term.type_of statement = bool
      then print (name ^ " is a closed proposition\n")
      else raise Fail (name ^ " is not a closed proposition"))
    [("o2_fn_row_def", Thm.concl o2_fn_row_def),
     ("o2_fn_row_no_djmp_def", Thm.concl o2_fn_row_no_djmp_def),
     ("o2_fn_row_djmp_inv_def", Thm.concl o2_fn_row_djmp_inv_def),
     ("inst_label_refs_ok_at_def", Thm.concl inst_label_refs_ok_at_def),
     ("walk_cert_inst_def", Thm.concl walk_cert_inst_def),
     ("walk_cert_def", Thm.concl walk_cert_def),
     ("walk_cert_structural", walk_cert_structural_statement),
     ("walk_cert_no_alloca_names", walk_cert_no_alloca_names_statement),
     ("o2_phi_elimination_walk_step", o2_phi_elimination_walk_step_statement),
     ("o2_sccp_walk_step", o2_sccp_walk_step_statement)];

val _ =
  List.app
    (fn (name, application) =>
      if List.null (Term.free_vars application)
      then print (name ^ " fits rows_step_contract_with_shape ShapeO2\n")
      else raise Fail (name ^ " left free variables in the row application"))
    [("o2_fn_row_no_djmp", ``rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp``),
     ("o2_fn_row_djmp_inv", ``rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv``)];
