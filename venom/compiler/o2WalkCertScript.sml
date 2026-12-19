Theory o2WalkCert
Ancestors
  o2PassContract o1PassContract fnScheduleRowContract
  o2UnitShapeDefs unitShapeDefs venomPassSchedule venomPassDispatcher
  venomFnScheduleRunner irSupply venomWeakSsaDefs callLayoutDefs
  fmpRestoreCheck cfgWf venomWf venomInst list rich_list

(* The label part of fn_label_refs_ok_at, for one instruction against the
   input's label list.  Since the certificate keeps block labels, the input's
   list is also the output's. *)
Definition inst_label_refs_ok_at_def:
  (inst_label_refs_ok_at ShapeO1 labels inst <=>
     !l. MEM (Label l) inst.inst_operands /\ inst.inst_opcode <> INVOKE ==>
         MEM l labels \/ reserved_label l) /\
  (inst_label_refs_ok_at ShapeO2 labels inst <=>
     !l. MEM (Label l) inst.inst_operands /\ inst.inst_opcode <> INVOKE ==>
         MEM l labels \/ reserved_label l \/ fn_data_label_operand inst l)
End

(* One output instruction.  ctx is the observed context, fn the input
   function, s the input supply. *)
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
    (* New variable names have the pass's mint prefix. *)
    (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn) \/ isPREFIX px v) /\
    (* supply: an id it newly marks used is below its next id *)
    (!id. MEM id out.fpo_supply.irs_used_inst_ids ==>
          MEM id s.irs_used_inst_ids \/ id < out.fpo_supply.irs_next_inst)
End

(* The generic lemma.  Its premises are those of rows_step_contract_with_shape
   less the row, plus the certificate.  The row step R k ==> R (SUC k) stays
   with the per-conjunct lemmas (row-table.md).  For sh = ShapeO1 it is the
   structural half of the landed O1 contracts for the passes that keep
   their blocks: LowerDload, ConcretizeMemLoc, FmpLowering, MakeSSA, SUE
   and DFT. *)
Theorem walk_cert_structural:
  !sh px rp pass observed s fn out.
    fn_pass_step rp pass observed s fn out /\
    o1_ctx_shape_at sh observed.cu_context /\ ir_supply_inst_ok s /\
    walk_cert sh px observed.cu_context s fn out ==>
    o1_fn_shape_at sh observed.cu_context out.fpo_function /\
    fresh_names_ok s fn out.fpo_function /\
    label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
    ir_supply_inst_ok out.fpo_supply
Proof
  cheat (* scratch statement typecheck *)
QED
