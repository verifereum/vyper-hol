(*
 * Scratch statements: what the margin of the compiled O2 seed asks of the
 * walk, and the start state it serves.
 *
 * The margin itself, seed + 2 ** 128 < 2 ** 254, is o2_compiled_seed_margin
 * (o2StaticWalkEntry at 49ff9570a3), not yet over the current entry.  Its
 * antecedents on the walk's input are in o2_walk_input_current_entry, those at
 * the prefix points of the walk in o2_walk_prefix_facts.  Neither is a premise
 * of a text here.
 *)
Theory o2SeedRowsScratch
Ancestors
  o2FunctionInlinerContract functionInlinerPtrCheck ptrDiscipline callLayoutDefs
  o2IdleFwdTexts o2StepFactSchedule o2CompileEntry o2PolicySpec compileUnit
  linkedOutputLayout[qualified]
  vyperTypeContract vyperCompiler immSectionDead e2eEntry callRawVariant
  functionInlinerContract functionInlinerRestoreContract o1PassContract
  o2PassContract o2PassDataRefs
  o2FnRowCheck unitShapeDefs lowerDloadDefs staticLayoutDefs stackPlanGen
  codegen codegenO2Vars codegenSymO2Rel fcgDefs irSupply venomCompilerTypes venomFnScheduleRunner
  venomPassDispatcher venomPassSchedule venomPipelineRunner venomPolicyTypes
  venomLayout venomWf venomInst venomState rich_list list
  o1PartialSchedule o1FnScheduleDecomp o1FnScheduleDecompHelpers
  venomFnScheduleRunnerProps venomPipelineRunnerProps o2PassLabelRefs
  bodyFullIntCallReturnLayout[qualified] linkedStructMemorySize[qualified]
  vyperTypeContractContext[qualified] valueEncodingProps[qualified]
  bodyIntCallRegisterCount[qualified] bodyIntCallArgMetadataMods[qualified]
  loweringParamPrefix[qualified] loweringShapeProps[qualified]
  ctorDeployDefs[qualified] alist[qualified]

val _ = Parse.hide "tops";

(* ===== The first room check ===== *)

(* o2_lowered_budget_room_exclusion concludes the right side, with the DLOADs
   counted over the concatenated instructions.  The reserved end r is 0 at
   runtime and the immutables' length at deploy, by
   lower_vyper_runtime_unit_global_reserved_mods and its deploy twin. *)
Theorem o2_lowered_room_check_link:
  !C r.
    global_reserved_end C.ctx_global_reserved 0 = SOME r ==>
    (o2_fmp_room_check (2 ** 128) (unit_alloca_budget C) C <=>
     r + unit_alloca_budget C +
       32 * LENGTH (FILTER (\i. i.inst_opcode = DLOAD)
                      (FLAT (MAP fn_insts C.ctx_functions))) +
       2 ** 128 < 2 ** 254)
Proof
  rpt strip_tac >>
  simp[o2_fmp_room_check_def, ctx_dload_count_def, FILTER_FLAT, LENGTH_FLAT, MAP_MAP_o,
       combinTheory.o_DEF]
QED

(* ===== The walk's input ===== *)

(* check_contract and exports_ok are in the typing predicates of the tops. *)
val lowered = ``
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``;

val compiled = ``
  ^lowered /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps``;

val pre_walk = ``
  run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply)``;

val walk_start =
  ``(pre : compilation_unit) with cu_context := reachable_ctx pre.cu_context``;

(* o2_pin_walk_input and o2_pin_walk_input_row at the current entry.
   The run's success gives their other premises: unit_wf of the lowered unit, an entry
   and an acyclic call graph.  The names clause asks no well-formedness of the
   whole pre-walk output, which can fail it.
   The shape and row clauses are o1_pre_walk_stage and o1_pre_walk_rows
   (o1PipelineCompose) over the five O2 pre-walk stages.  The inliner can leave
   an unreachable function that names a removed one, so they are of the
   reachable part.  The copy forwarding stage carries them by
   o2_pair_inliner_shape and o2_pair_row_0, its pointer judgment by
   o2_pair_inline_ptr_ok (o2WalkSrcInv).  The inliner's shape at the lowered
   unit is o2_lowered_inliner_shape_ok, no data label with its prefix
   o2_lowered_data_labels_not_inl. *)
Theorem o2_walk_input_current_entry:
  !deploy mods exps rp runtime_bc unit layouts addr art out pre supply.
    ^compiled /\
    o2_unit_pipeline rp unit = SOME out /\
    ^pre_walk ==>
    ?entry.
      pre.cu_context.ctx_entry = SOME entry /\
      o1_ctx_shape_at ShapeO2 (reachable_ctx pre.cu_context) /\
      ALL_DISTINCT (fcg_postorder (fcg_analyze pre.cu_context) entry) /\
      (!n. MEM n (fcg_postorder (fcg_analyze pre.cu_context) entry) <=>
           MEM n (ctx_fn_names (reachable_ctx pre.cu_context))) /\
      unit_labels_wf (^walk_start) /\ unit_data_refs_ok (^walk_start) /\
      ir_supply_inst_ok supply /\
      EVERY (o2_fn_row_no_djmp 0) (reachable_ctx pre.cu_context).ctx_functions
Proof
  cheat
QED

(* No variable holds a label pointer at the walk's input: the lowering emits no
   OFFSET and adds to no label, and no pre-walk pass makes either.  This is the
   start of the static half of the CODECOPY bound (o2_no_label_pointer_step). *)
Theorem o2_walk_input_no_label_pointer:
  !deploy mods exps rp runtime_bc unit layouts addr art out pre supply.
    ^compiled /\
    o2_unit_pipeline rp unit = SOME out /\
    ^pre_walk ==>
    label_flow_own_ok_at ShapeO2 (reachable_ctx pre.cu_context) /\
    !fn l z x. MEM fn (reachable_ctx pre.cu_context).ctx_functions ==>
               ~data_ptr_var fn l z x
Proof
  cheat
QED

(* The walk starts from the pruned unit, which is the unit cut to its reachable
   part.  By the two definitions. *)
Theorem prune_unit_fcg_unreachable_reachable_ctx:
  !unit. prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context) =
         unit with cu_context := reachable_ctx unit.cu_context
Proof
  cheat
QED

(* ===== The inliner's shape at the lowered unit ===== *)

val ran = ``^compiled /\ o2_unit_pipeline rp unit = SOME out``;

val reachable = ``reachable_ctx unit.cu_context``;

(* The eight clauses of inliner_shape_ok_at ShapeO2 with no landed text at the
   lowered unit.  A text of the lowering is over the reachable part, in its
   clause's own words. *)

Theorem o1_ctx_shape_reachable_o2:
  !C. o1_ctx_shape C ==> o1_ctx_shape_at ShapeO2 (reachable_ctx C)
Proof
  cheat
QED

Theorem lowered_param_outputs_single_writer:
  !deploy mods exps rp runtime_bc unit.
    ^lowered ==>
    EVERY (\fn.
      EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts fn)) = 1)
        (FLAT (MAP (\i. i.inst_outputs)
           (FILTER (\i. i.inst_opcode = PARAM) (fn_insts fn)))))
      (^reachable).ctx_functions
Proof
  cheat
QED

Theorem lowered_invoke_outputs_fresh:
  !deploy mods exps rp runtime_bc unit.
    ^lowered ==>
    EVERY (\fn. EVERY (\inst.
      inst.inst_opcode = INVOKE ==>
      ALL_DISTINCT inst.inst_outputs /\
      EVERY (\op. !v. op = Var v ==> ~MEM v inst.inst_outputs)
        (TL inst.inst_operands)) (fn_insts fn))
      (^reachable).ctx_functions
Proof
  cheat
QED

(* The four facts under lowered_invoke_matches_callee, over the lowered unit.
   src and f name a source function that is compiled as an internal one: the
   internal functions, and at deploy the imported constructors. *)
val mods = ``mods : (num option # toplevel list) list``;

val internal_source =
  ``MEM (src,f) (unit_internal_fns ^mods ++ imported_ctors ^mods)``;

val fn_key = ``nsid_to_string (src, fn_decl_name f)``;

val param_types = ``build_func_param_types_mods ^mods ^fn_key``;

val internal_label = ``
  internal_fn_label (build_func_ids_mods 0 ^mods ^fn_key) ^fn_key ^param_types
    deploy``;

val struct_types = ``get_struct_fields (make_struct_fields_map_mods ^mods)``;

(* The callee takes a return buffer: has_ret_buf of package_internal_fn_unit. *)
val callee_buffer = ``
  returns_stack_count (\n. MAP (FST o SND) (^struct_types n))
    (build_func_return_type_mods ^mods ^fn_key) = 0 /\
  build_func_return_type_mods ^mods ^fn_key <> NoneT``;

(* The call site passes one: buf_prefix of compile_call. *)
val call_buffer = ``
  FST (build_func_info_mods ^struct_types ^mods ^fn_key) = 0 /\
  0 < FST (SND (build_func_info_mods ^struct_types ^mods ^fn_key))``;

(* The call site's register count: the outputs compile_call gives the INVOKE. *)
val return_count = ``FST (build_func_info_mods ^struct_types ^mods ^fn_key)``;

(* What the lowering emits as an INVOKE: its target is the label of a packaged
   internal function, and against that function's declaration the operands
   number the buffer and the parameters, the outputs the registers returned. *)
val invoke_form = ``\inst.
  inst.inst_opcode = INVOKE ==>
  (?src f args.
     ^internal_source /\ inst.inst_operands = Label ^internal_label :: args) /\
  !src f args.
    ^internal_source /\ inst.inst_operands = Label ^internal_label :: args ==>
    LENGTH args = (if ^call_buffer then 1 else 0) + LENGTH ^param_types /\
    LENGTH inst.inst_outputs = ^return_count``;

(* Forward from the one emitter, compile_call's IntCall case
   (compile_call_intcall_shape), over every generator. *)
Theorem lowered_invoke_form:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^compiled ==>
    EVERY (\fn. EVERY ^invoke_form (fn_insts fn)) unit.cu_context.ctx_functions
Proof
  cheat
QED

Triviality raw_internal_callee_decl:
  !mods src mut nr rr name args dflts ret body.
    MEM (src,(mut,nr,rr,name,args,dflts,ret,body))
      (unit_internal_fns mods ++ imported_ctors mods) ==>
    ?decls vis. MEM (src,decls) mods /\ vis <> External /\
      MEM (FunctionDecl vis mut nr rr name args dflts ret body) decls
Proof
  Induct >- simp[unit_internal_fns_def, imported_ctors_def] >>
  qx_gen_tac `entry` >> PairCases_on `entry` >>
  rename1 `(owner,decls)::mods` >>
  Cases_on `FOLDR classify_function ([],[],NONE,NONE) decls` >>
  rename1 `FOLDR classify_function ([],[],NONE,NONE) decls = classified` >>
  PairCases_on `classified` >>
  gvs[unit_internal_fns_def, imported_ctors_def, MEM_APPEND, MEM_MAP] >>
  rpt gen_tac >> strip_tac
  >- (gvs[] >> qexistsl_tac [`decls`, `Internal`] >> simp[] >>
      qspec_then `decls` mp_tac loweringShapePropsTheory.classify_fold_internal >>
      simp[] >> metis_tac[])
  >- metis_tac[]
  >- (Cases_on `owner` >> Cases_on `classified3` >> gvs[] >>
      qexistsl_tac [`decls`, `Deploy`] >> simp[] >>
      qspec_then `decls` mp_tac ctorDeployDefsTheory.classify_fold_ctor_mem >>
      simp[] >> metis_tac[]) >>
  metis_tac[]
QED

(* The selected declaration supplies the label and entry parameter layout. *)
Theorem lowered_internal_callee_params:
  !deploy mods exps rp runtime_bc unit layouts addr art src f callee.
    ^compiled /\ ^internal_source /\
    MEM callee (^reachable).ctx_functions /\ callee.fn_name = ^internal_label ==>
    MAP (\i. i.inst_opcode)
      (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) =
    REPLICATE ((if ^callee_buffer then 1 else 0) + LENGTH ^param_types)
      PARAM ++ [RETPC_PARAM]
Proof
  rpt gen_tac >> PairCases_on `f` >> strip_tac >>
  drule_then assume_tac vyperTypeContractContextTheory.check_contract_namespaces_ok >>
  drule_then strip_assume_tac raw_internal_callee_decl >>
  rename1 `MEM (src,decls) mods` >>
  `ALOOKUP mods src = SOME decls` by
    (irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >>
     fs[contract_namespaces_ok_def]) >>
  drule_all_then (strip_assume_tac o Q.SPEC `^struct_types`)
    bodyIntCallArgMetadataModsTheory.selected_function_tables >>
  `MEM callee unit.cu_context.ctx_functions` by
    fs[reachable_ctx_def, MEM_FILTER] >>
  qspecl_then [`deploy`, `mods`, `exps`, `rp`, `runtime_bc`, `unit`,
    `src`, `f0`, `f1`, `f2`, `f3`, `f4`, `f5`, `f6`, `f7`, `callee`] mp_tac
    loweringParamPrefixTheory.lower_vyper_unit_internal_entry_params >>
  impl_tac >- (fs[fn_decl_name_def, MEM_APPEND] >> metis_tac[]) >>
  simp[fn_decl_name_def]
QED

(* Every return of that callee carries the declared register count. *)
Theorem lowered_internal_callee_returns:
  !deploy mods exps rp runtime_bc unit layouts addr art src f callee.
    ^compiled /\ ^internal_source /\
    MEM callee (^reachable).ctx_functions /\ callee.fn_name = ^internal_label ==>
    EVERY (\r. raw_return_user_arity r = SOME ^return_count)
      (fn_return_insts callee)
Proof
  cheat
QED

(* Every INVOKE is the internal call's, and its target opens with the internal
   prologue.  Intended suppliers: compile_call_intcall_shape (intCallStep) and
   compile_internal_entry_prefix_shape (intCallCallee). *)
Theorem lowered_invoke_target_internal:
  !deploy mods exps rp runtime_bc unit layouts addr art caller inst.
    ^compiled /\
    MEM caller (^reachable).ctx_functions /\ MEM inst (fn_insts caller) /\
    inst.inst_opcode = INVOKE ==>
    ?src f args.
      ^internal_source /\ inst.inst_operands = Label ^internal_label :: args /\
      !callee.
        MEM callee (^reachable).ctx_functions /\
        callee.fn_name = ^internal_label ==>
        MAP (\i. i.inst_opcode)
          (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) =
        REPLICATE ((if ^callee_buffer then 1 else 0) + LENGTH ^param_types)
          PARAM ++ [RETPC_PARAM]
Proof
  cheat
QED

(* Supplied and defaulted operands number the declared parameters, after the
   buffer the call site passes.  Intended supplier: compile_call_intcall_shape. *)
Theorem lowered_invoke_arg_count:
  !deploy mods exps rp runtime_bc unit layouts addr art caller inst src f args.
    ^compiled /\
    MEM caller (^reachable).ctx_functions /\ MEM inst (fn_insts caller) /\
    inst.inst_opcode = INVOKE /\ ^internal_source /\
    inst.inst_operands = Label ^internal_label :: args ==>
    LENGTH args = (if ^call_buffer then 1 else 0) + LENGTH ^param_types
Proof
  cheat
QED

Triviality lowered_return_type_src_checked:
  !tops returns.
    (returns key = NoneT \/ assignable_type tenv (returns key)) /\
    (!vis mut nr rr name args dflts ret body.
      MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops ==>
      ret = NoneT \/ assignable_type tenv ret) ==>
    (build_func_return_type_src src tops returns key = NoneT \/
     assignable_type tenv (build_func_return_type_src src tops returns key))
Proof
  Induct_on `tops` >- simp[build_func_return_type_src_def] >>
  Cases_on `h` >> simp[build_func_return_type_src_def] >>
  rpt strip_tac >> rpt (COND_CASES_TAC >> gvs[]) >> metis_tac[]
QED

Triviality lowered_return_type_mods_checked:
  !mods.
    (!src tops vis mut nr rr name args dflts ret body.
      MEM (src,tops) mods /\
      MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops ==>
      ret = NoneT \/ assignable_type tenv ret) ==>
    (build_func_return_type_mods mods key = NoneT \/
     assignable_type tenv (build_func_return_type_mods mods key))
Proof
  Induct_on `mods` >- simp[build_func_return_type_mods_def] >>
  Cases_on `h` >> simp[build_func_return_type_mods_def] >>
  strip_tac >> irule lowered_return_type_src_checked >> metis_tac[]
QED

(* check_contract makes a declared return type assignable, so it has a size. *)
Theorem lowered_invoke_buffer_agrees:
  !deploy mods exps rp runtime_bc unit layouts addr art caller inst src f args.
    ^compiled /\
    MEM caller (^reachable).ctx_functions /\ MEM inst (fn_insts caller) /\
    inst.inst_opcode = INVOKE /\ ^internal_source /\
    inst.inst_operands = Label ^internal_label :: args ==>
    (^call_buffer <=> ^callee_buffer)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac vyperTypeContractContextTheory.check_contract_namespaces_ok >>
  `!src0 tops vis mut nr rr name params dflts ret body.
     MEM (src0,tops) mods /\
     MEM (FunctionDecl vis mut nr rr name params dflts ret body) tops ==>
     ret = NoneT \/ assignable_type (type_env_all_modules mods) ret` by
    (rpt strip_tac >>
     `ALOOKUP mods src0 = SOME tops` by
       (irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >> fs[contract_namespaces_ok_def]) >>
     drule_all_then mp_tac
       vyperTypeContractStaticMapsTheory.check_contract_toplevel_decl_MEM_checked >>
     simp[check_toplevel_decl_def]) >>
  qabbrev_tac `key = ^fn_key` >>
  qabbrev_tac `sft = ^struct_types` >>
  mp_tac (Q.SPEC `mods` (Q.INST
    [`key` |-> `key`, `tenv` |-> `type_env_all_modules mods`]
    lowered_return_type_mods_checked)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then assume_tac >>
  assume_tac (Q.SPEC `mods` (Q.INST [`sft` |-> `sft`, `key` |-> `key`]
    bodyIntCallRegisterCountTheory.register_count_mods)) >>
  mp_tac (Q.SPEC `mods` (Q.INST [`sft` |-> `sft`, `key` |-> `key`]
    bodyFullIntCallReturnLayoutTheory.return_layout_mods)) >>
  disch_then SUBST1_TAC >>
  qabbrev_tac `ret = build_func_return_type_mods mods key` >>
  Cases_on `ret = NoneT` >- simp[] >>
  `assignable_type (type_env_all_modules mods) ret` by metis_tac[] >>
  `?tv. evaluate_type (type_env_all_modules mods) ret = SOME tv` by
    (drule_then mp_tac vyperTypeSystemTheory.assignable_type_well_formed >>
     simp[vyperTypeSystemTheory.well_formed_type_def, optionTheory.IS_SOME_EXISTS]) >>
  qabbrev_tac `ce = (ARB:compile_env) with ce_struct_fields := make_struct_fields_map_mods mods` >>
  `type_memory_bytes ce ret = type_memory_size tv` by
    (mp_tac (Q.INST [`dep` |-> `deploy`, `env` |-> `type_env_all_modules mods`,
                     `ce` |-> `ce`, `ty` |-> `ret`, `tv` |-> `tv`]
       (SPEC_ALL linkedStructMemorySizeTheory.make_struct_fields_map_mods_memory_size)) >>
     simp[Abbr `ce`]) >>
  `type_mem_bytes sft ret = type_memory_size tv` by
    (qspecl_then [`ce`, `ret`] mp_tac structFieldsPropsTheory.type_mem_bytes_type_memory_bytes >>
     simp[Abbr `ce`, Abbr `sft`]) >>
  `0 < type_memory_size tv` by
    metis_tac[vyperTypeSystemTheory.assignable_type_slot_size_pos,
              cj 1 valueEncodingPropsTheory.type_memory_size_pos] >>
  Cases_on `returns_stack_count (\n. MAP (FST o SND) (sft n)) ret = 0` >> fs[]
QED

(* The third conjunct of the clause.  Intended supplier that the returns are RET
   and not DRET: inl_lowered_units_no_dret. *)
Theorem lowered_return_arity:
  !deploy mods exps rp runtime_bc unit layouts addr art caller inst callee args.
    ^compiled /\
    MEM caller (^reachable).ctx_functions /\ MEM inst (fn_insts caller) /\
    MEM callee (^reachable).ctx_functions /\ inst.inst_opcode = INVOKE /\
    inst.inst_operands = Label callee.fn_name :: args ==>
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts callee)
Proof
  cheat
QED

(* The return PC parameter, the argument count and the return arity. *)
Theorem lowered_invoke_matches_callee:
  !deploy mods exps rp runtime_bc unit layouts addr art caller inst callee args.
    ^compiled /\
    MEM caller (^reachable).ctx_functions /\ MEM inst (fn_insts caller) /\
    MEM callee (^reachable).ctx_functions /\ inst.inst_opcode = INVOKE /\
    inst.inst_operands = Label callee.fn_name :: args ==>
    IS_SOME (fn_retpc_param callee) /\
    LENGTH (rotate_invoke_ops inst.inst_operands) =
      LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts callee)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac lowered_return_arity >>
  drule_all_then
    (qx_choosel_then [`src`, `f`, `actual_args`]
       (MAP_EVERY assume_tac o CONJUNCTS)) lowered_invoke_target_internal >>
  drule_all_then assume_tac lowered_invoke_arg_count >>
  drule_all_then assume_tac lowered_invoke_buffer_agrees >>
  qpat_x_assum `!g. _ ==> MAP _ _ = _` (qspec_then `callee` mp_tac) >>
  gvs[Excl "MEM_APPEND"] >> disch_tac >>
  (conj_tac
   >- (`MEM RETPC_PARAM
           (MAP (\i. i.inst_opcode)
              (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)))` by
         (qpat_assum `MAP _ _ = _` (fn th => simp[th])) >>
       fs[MEM_MAP, MEM_FILTER, fn_retpc_param_def,
          mem2varBlockSimHelpersTheory.FIND_NONE_EVERY, EVERY_MEM, combinTheory.o_DEF,
          optionTheory.IS_SOME_EQ_NOT_NONE] >>
       metis_tac[]) >>
   qpat_x_assum `MAP _ _ = _` (mp_tac o AP_TERM ``LENGTH : opcode list -> num``) >>
   fs[functionInlinerDefsTheory.rotate_invoke_ops_def])
QED

(* The restore discipline at the walk's input, over the five pre-walk stages:
   lowered_inl_restore_discipline, prewalk_inl_restore_discipline at each stage
   but the inliner and inliner_inl_restore_discipline there (all three in
   o2RunStagesScratch).  The inliner's shape is o2_lowered_inliner_shape_ok's,
   carried to it by o2_pair_inliner_shape. *)
Theorem o2_walk_input_restore_discipline:
  !deploy mods exps rp runtime_bc unit layouts addr art out pre supply.
    ^ran /\ ^pre_walk ==>
    EVERY inl_restore_discipline (reachable_ctx pre.cu_context).ctx_functions
Proof
  cheat
QED

Theorem lowered_no_invoke_of_entry:
  !deploy mods exps rp runtime_bc unit entry fn inst args.
    ^lowered /\
    (^reachable).ctx_entry = SOME entry /\ MEM fn (^reachable).ctx_functions /\
    MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
    inst.inst_operands <> Label entry :: args
Proof
  cheat
QED

(* lowering_context_ok_ctx_wf (fragFuelCtx) concludes the premises. *)
Theorem acyclic_calls_rank:
  !C. ctx_wf C /\ wf_invoke_targets C /\
      reachable_fcg_acyclic C (fcg_analyze C) ==>
      ?rank : string -> num.
        !caller callee. fn_directly_calls (reachable_ctx C) caller callee ==>
                        rank callee < rank caller
Proof
  cheat
QED

Theorem lowered_djmp_only_in_entry:
  !deploy mods exps rp runtime_bc unit fn inst.
    ^lowered /\
    MEM fn (^reachable).ctx_functions /\ MEM inst (fn_insts fn) /\
    inst.inst_opcode = DJMP ==>
    (^reachable).ctx_entry = SOME fn.fn_name
Proof
  cheat
QED

Theorem lowered_data_label_operands_apart:
  !deploy mods exps rp runtime_bc unit fn g inst l.
    ^lowered /\
    MEM fn (^reachable).ctx_functions /\ MEM g (^reachable).ctx_functions /\
    MEM inst (fn_insts fn) /\ fn_data_label_operand inst l ==>
    ~MEM l (fn_labels g) /\ ~isPREFIX "inl" l
Proof
  cheat
QED

(* From the eight texts above.  The run's success gives unit_wf of the lowered
   unit, by o2_unit_pipeline_success and checked_pipeline_input_wf;
   param_layout_ok is lower_vyper_unit_param_layout_ok. *)
Theorem o2_lowered_inliner_shape_ok:
  !deploy mods exps rp runtime_bc unit layouts addr art out.
    ^ran ==> inliner_shape_ok_at ShapeO2 unit.cu_context
Proof
  cheat
QED

(* By lower_vyper_runtime_unit_data_empty_mods and
   lower_vyper_deploy_unit_runtime_data_mods. *)
Theorem o2_lowered_data_labels_not_inl:
  !deploy mods exps rp runtime_bc unit.
    ^lowered ==>
    EVERY (\ds. ~isPREFIX "inl" ds.ds_label) unit.cu_data_segment
Proof
  Cases >> simp[] >> rpt strip_tac >>
  FIRST
    [drule_then SUBST1_TAC linkedOutputLayoutTheory.lower_vyper_deploy_unit_runtime_data_mods,
     drule_then SUBST1_TAC linkedOutputLayoutTheory.lower_vyper_runtime_unit_data_empty_mods] >>
  simp[]
QED

(* ===== The copy forwarding stage of the pre-walk ===== *)

val pair_run = ``
  run_pipeline_stage rp
    (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]) unit s =
    SOME (unit',s')``;

(* Owed of the two passes: the inliner's shape at the stage's output. *)
Theorem o2_pair_inliner_shape:
  !rp unit s unit' s'.
    ^pair_run /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    unit_labels_wf unit /\ unit_data_refs_ok unit /\ ir_supply_inst_ok s /\
    inliner_shape_ok_at ShapeO2 unit.cu_context ==>
    inliner_shape_ok_at ShapeO2 unit'.cu_context
Proof
  cheat
QED

(* Owed of the two passes: row 0 at the stage's output. *)
Theorem o2_pair_row_0:
  !rp unit s unit' s'.
    ^pair_run /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    unit_labels_wf unit /\ unit_data_refs_ok unit /\ ir_supply_inst_ok s /\
    EVERY (o2_fn_row_no_djmp 0) unit.cu_context.ctx_functions ==>
    EVERY (o2_fn_row_no_djmp 0) unit'.cu_context.ctx_functions
Proof
  cheat
QED

(* ===== The prefix points of the walk ===== *)

Triviality rows_step_contracts_from_if_prefix:
  !prefix k. rows_step_contracts_from_if fact shape R rp k (prefix ++ rest) ==>
    rows_step_contracts_from_if fact shape R rp k prefix
Proof
  Induct >> simp[rows_step_contracts_from_if_def] >> metis_tac[]
QED

Triviality schedule_done_shape_if:
  !done todo cur su.
    step_runner_gives fact runner rp /\
    rows_step_contracts_from_if fact ShapeO2 R rp 0 passes /\
    EVERY (pass_data_refs_ok rp) passes /\
    EVERY (R 0) u.cu_context.ctx_functions /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    unit_labels_wf u /\ unit_data_refs_ok u /\ ir_supply_inst_ok s /\
    ALL_DISTINCT (done ++ todo) /\
    (!n. MEM n (done ++ todo) <=> MEM n (ctx_fn_names u.cu_context)) /\
    run_named_fn_schedules runner rp passes done u s = SOME (cur,su) ==>
    ?chains. partial_schedule_at ShapeO2 R rp passes u (done ++ todo) done chains cur /\
      unit_labels_wf cur /\ unit_data_refs_ok cur /\ ir_supply_inst_ok su /\
      chains_ids_used u.cu_context done chains su
Proof
  Induct using SNOC_INDUCT
  >- (simp[run_named_fn_schedules_def] >> rpt strip_tac >>
      qexists_tac `MAP (\f. ([f],[])) u.cu_context.ctx_functions` >>
      simp[partial_schedule_initial_at, chains_ids_used_def]) >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  pure_rewrite_tac[SNOC_APPEND, GSYM APPEND_ASSOC, APPEND] >>
  qpat_x_assum `step_runner_gives _ _ _ /\ _` (
    strip_assume_tac o PURE_REWRITE_RULE [SNOC_APPEND, GSYM APPEND_ASSOC, APPEND]) >>
  rename1 `run_named_fn_schedules runner rp passes (done ++ [name]) u s = SOME (cur,su)` >>
  qpat_x_assum `run_named_fn_schedules _ _ _ (done ++ [name]) _ _ = _` mp_tac >>
  simp[run_named_fn_schedules_append, run_named_fn_schedules_def, AllCaseEqs()] >>
  disch_then (qx_choosel_then [`prev`,`sv`] strip_assume_tac) >>
  first_x_assum (qspecl_then [`name::todo`,`prev`,`sv`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `chains` strip_assume_tac) >>
  `ALL_DISTINCT (unit_label_namespace prev)` by fs[venomCompilerWfTheory.unit_labels_wf_def] >>
  mp_tac (BETA_RULE (Q.INST [`shape` |-> `ShapeO2`, `n` |-> `name`,
    `original` |-> `u`, `current` |-> `prev`, `rpolicy` |-> `rp`, `s` |-> `sv`,
    `next` |-> `cur`, `s'` |-> `su`, `P` |-> `\f:ir_function. T`]
    partial_schedule_step_witness_at_if)) >>
  simp[] >> disch_then (qx_choosel_then [`i`,`fs`,`obs`] strip_assume_tac) >>
  qexists_tac `LUPDATE (fs,obs) i chains` >> simp[] >> metis_tac[]
QED

(* A schedule that succeeds has the shape, the row and a good supply at every
   point inside it: after the functions named in done, and after the passes in
   prefix on the next one.  The induction over done is
   partial_schedule_step_witness_at_if from partial_schedule_initial_at, the
   last function run_configured_fn_pass_fold_chain_at_if at prefix. *)
Theorem schedule_prefix_shape_if:
  !fact runner R rp passes u s u' s' done name todo cur su fn prefix rest
   f0 ls ds s0.
    step_runner_gives fact runner rp /\
    rows_step_contracts_from_if fact ShapeO2 R rp 0 passes /\
    EVERY (pass_data_refs_ok rp) passes /\
    EVERY (R 0) u.cu_context.ctx_functions /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    unit_labels_wf u /\ unit_data_refs_ok u /\ ir_supply_inst_ok s /\
    ALL_DISTINCT (done ++ name::todo) /\
    (!n. MEM n (done ++ name::todo) <=> MEM n (ctx_fn_names u.cu_context)) /\
    run_named_fn_schedules runner rp passes (done ++ name::todo) u s =
      SOME (u',s') /\
    run_named_fn_schedules runner rp passes done u s = SOME (cur,su) /\
    lookup_unique_function name cur.cu_context.ctx_functions = SOME fn /\
    passes = prefix ++ rest /\
    run_configured_fn_pass_fold runner rp prefix cur su fn [] [] =
      SOME (f0,ls,ds,s0) ==>
    o1_fn_shape_at ShapeO2 u.cu_context f0 /\ R (LENGTH prefix) f0 /\
    ir_supply_inst_ok s0
Proof
  rpt gen_tac >> strip_tac >>
  drule_all schedule_done_shape_if >> disch_then (qx_choose_then `chains` strip_assume_tac) >>
  `?post sp. run_configured_fn_passes runner rp passes name cur su = SOME (post,sp)` by
    (qpat_x_assum `run_named_fn_schedules _ _ _ (_ ++ _) _ _ = _` mp_tac >>
     simp[run_named_fn_schedules_append, run_named_fn_schedules_def, AllCaseEqs()] >> metis_tac[]) >>
  `ir_supply_covers_unit su cur` by metis_tac[run_configured_fn_passes_success] >>
  `MEM name (ctx_fn_names u.cu_context) /\ ~MEM name done` by
    (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `?i. i < LENGTH u.cu_context.ctx_functions /\
       (EL i u.cu_context.ctx_functions).fn_name = name` by
    (qpat_x_assum `MEM name (ctx_fn_names _)` mp_tac >> simp[ctx_fn_names_def, MEM_EL] >>
     disch_then (qx_choose_then `idx` strip_assume_tac) >> qexists_tac `idx` >> gvs[EL_MAP]) >>
  `MEM fn u.cu_context.ctx_functions` by
    metis_tac[partial_schedule_pending_lookup_at, EL_MEM, optionTheory.SOME_11] >>
  `R 0 fn` by fs[EVERY_MEM] >>
  `EVERY (\g. ?j. R j g) cur.cu_context.ctx_functions` by metis_tac[partial_schedule_rows_at] >>
  `o1_ctx_shape_at ShapeO2 cur.cu_context` by fs[partial_schedule_at_def] >>
  drule lookup_unique_function_member >> strip_tac >>
  `o1_fn_shape_at ShapeO2 cur.cu_context fn` by fs[o1_ctx_shape_at_def, EVERY_MEM] >>
  `MEM fn.fn_name (ctx_fn_names cur.cu_context)` by
    (simp[ctx_fn_names_def, MEM_MAP] >> qexists_tac `fn` >> simp[]) >>
  `rows_step_contracts_from_if fact ShapeO2 R rp 0 prefix` by
    metis_tac[rows_step_contracts_from_if_prefix] >>
  `!h id. MEM h cur.cu_context.ctx_functions /\ h.fn_name <> fn.fn_name /\
          MEM id (fn_ir_inst_ids fn) ==> ~MEM id (fn_ir_inst_ids h)` by
    (rpt strip_tac >>
     `ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids cur.cu_context.ctx_functions))` by
       fs[o1_ctx_shape_at_def, ctx_inst_ids_distinct_ir_ids] >>
     `fn <> h` by metis_tac[] >>
     metis_tac[distinct_flat_map_members_disjoint]) >>
  `replace_fn fn.fn_name fn cur.cu_context.ctx_functions = cur.cu_context.ctx_functions` by
    metis_tac[replace_fn_unique_id] >>
  mp_tac (Q.INST [`unit` |-> `cur`, `shape` |-> `ShapeO2`, `rpolicy` |-> `rp`]
    run_configured_fn_pass_fold_chain_at_if) >>
  disch_then (qspecl_then [`prefix`,`0`,`su`,`fn`,`[]`,`[]`,`f0`,`ls`,`ds`,`s0`,`su`,`fn`] mp_tac) >>
  (impl_tac >- simp[list_subset_def, unit_with_fns_id, EVERY_MEM]) >>
  disch_then (qx_choosel_then [`fs`,`obs`,`new`,`rs`] strip_assume_tac) >>
  drule fn_chain_length >> strip_tac >>
  `fs <> []` by (strip_tac >> gvs[]) >>
  `MEM f0 fs` by metis_tac[MEM_LAST_NOT_NIL] >>
  drule_all partial_schedule_shapes_at >> strip_tac >>
  fs[EVERY_MEM, LAST_EL] >>
  `LENGTH prefix < SUC (LENGTH prefix)` by decide_tac >>
  qpat_assum `!j. j < SUC (LENGTH prefix) ==> R j (EL j fs)`
    (qspec_then `LENGTH prefix` mp_tac) >> metis_tac[]
QED

Triviality idle_fwd_fold_prefix:
  !prefix u su fn ls ds final cut.
    run_configured_fn_pass_fold idle_fwd_runner rp (prefix ++ suffix)
      u su fn ls ds = SOME final /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp prefix
      u su fn ls ds = SOME cut ==>
    run_configured_fn_pass_fold idle_fwd_runner rp prefix
      u su fn ls ds = SOME cut
Proof
  Induct >- simp[run_configured_fn_pass_fold_def] >>
  rpt gen_tac >> simp[APPEND] >> strip_tac >>
  qpat_x_assum `run_configured_fn_pass_fold idle_fwd_runner _ (_::_) _ _ _ _ _ = _`
    (strip_assume_tac o SIMP_RULE (srw_ss())
       [Once run_configured_fn_pass_fold_def, AllCaseEqs()]) >>
  rename1 `idle_fwd_runner rp pass observed su fn = SOME out` >>
  `execute_configured_fn_pass rp pass observed su fn = SOME out` by
    fs[idle_fwd_runner_some] >>
  fs[Once run_configured_fn_pass_fold_def] >> metis_tac[]
QED

(* The antecedent of o2_compiled_seed_margin at the prefix points, for every
   pass and not only the five it names.  From schedule_prefix_shape_if at
   first_o2_step_fact and idle_fwd_runner, with o2_walk_input_current_entry,
   o2_walk_rows_linear_if and idle_fwd_step_runner_gives.  The guarded run
   succeeds, so the ordinary run agrees with it at every prefix point.  Without
   the guard the rows after Mem2Var have no contract. *)
Theorem o2_walk_prefix_facts:
  !deploy mods exps policy rp runtime_bc unit layouts addr art out pre supply
   entry done name todo cur su fn prefix pass rest f0 ls ds s0.
    resolve_o1_policy policy = SOME rp /\
    ^compiled /\
    o2_unit_pipeline_with idle_fwd_runner rp unit = SOME out /\
    ^pre_walk /\
    pre.cu_context.ctx_entry = SOME entry /\
    fcg_postorder (fcg_analyze pre.cu_context) entry = done ++ name::todo /\
    run_named_fn_schedules execute_configured_fn_pass rp o2_fn_passes done
      (^walk_start) supply = SOME (cur,su) /\
    lookup_unique_function name cur.cu_context.ctx_functions = SOME fn /\
    TAKE 36 o2_fn_passes = prefix ++ pass::rest /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp prefix cur su fn
      [] [] = SOME (f0,ls,ds,s0) ==>
    wf_function f0 /\ fn_inst_wf f0 /\ ir_supply_inst_ok s0
Proof
  rpt gen_tac >> strip_tac >>
  drule o2_unit_pipeline_idle_fwd_same >> strip_tac >>
  drule_all o2_walk_input_current_entry >>
  disch_then (qx_choose_then `entry'` strip_assume_tac) >>
  `entry' = entry` by gvs[] >>
  drule o2_walk_rows_linear_if >> strip_tac >>
  `run_venom_pipeline_with idle_fwd_runner (K T) (K T) (K T) rp
     o2_pipeline_spec unit = SOME out` by
    fs[o2_unit_pipeline_with_def, AllCaseEqs()] >>
  drule run_venom_pipeline_idle_fwd_walk >>
  disch_then (qx_choosel_then [`pre0`,`supply0`,`entry0`,`sf`] strip_assume_tac) >>
  qabbrev_tac `start = pre with cu_context := reachable_ctx pre.cu_context` >>
  `run_named_fn_schedules idle_fwd_runner rp o2_fn_passes
     (done ++ name::todo) start supply = SOME (out.po_unit,sf)` by
    (gvs[Abbr `start`, prune_unit_fcg_unreachable_def, reachable_ctx_def] >>
     metis_tac[APPEND, APPEND_ASSOC]) >>
  `?mid sm.
     run_named_fn_schedules idle_fwd_runner rp o2_fn_passes done start supply =
       SOME (mid,sm) /\
     run_named_fn_schedules idle_fwd_runner rp o2_fn_passes (name::todo) mid sm =
       SOME (out.po_unit,sf)` by metis_tac[run_named_fn_schedules_append] >>
  `run_named_fn_schedules execute_configured_fn_pass rp o2_fn_passes done
     start supply = SOME (mid,sm)` by
    (irule run_named_fn_schedules_runner_mono >>
     qexists_tac `idle_fwd_runner` >> simp[idle_fwd_runner_some]) >>
  `mid = cur /\ sm = su` by gvs[] >>
  `?next sn. run_configured_fn_passes idle_fwd_runner rp o2_fn_passes
       name cur su = SOME (next,sn)` by
    (qpat_x_assum `run_named_fn_schedules idle_fwd_runner _ _ (_::_) _ _ = _` mp_tac >>
     simp[run_named_fn_schedules_def, AllCaseEqs()] >> metis_tac[]) >>
  `?final. run_configured_fn_pass_fold idle_fwd_runner rp o2_fn_passes
       cur su fn [] [] = SOME final` by
    (qpat_x_assum `run_configured_fn_passes idle_fwd_runner _ _ _ _ _ = _` mp_tac >>
     simp[run_configured_fn_passes_def, AllCaseEqs(), LET_THM] >> metis_tac[]) >>
  qabbrev_tac `suffix = pass::rest ++ DROP 36 o2_fn_passes` >>
  `prefix ++ suffix = o2_fn_passes` by
    (qunabbrev_tac `suffix` >>
     mp_tac (Q.ISPECL [`36`,`o2_fn_passes`] TAKE_DROP) >>
     qpat_assum `TAKE 36 o2_fn_passes = _`
       (fn th => pure_rewrite_tac[th, GSYM APPEND_ASSOC, APPEND]) >>
     simp[]) >>
  `run_configured_fn_pass_fold idle_fwd_runner rp prefix cur su fn [] [] =
     SOME (f0,ls,ds,s0)` by metis_tac[idle_fwd_fold_prefix] >>
  mp_tac (Q.SPECL [`first_o2_step_fact`,`idle_fwd_runner`,`o2_fn_row_no_djmp`,
          `rp`,`o2_fn_passes`,`start`,`supply`,`out.po_unit`,`sf`,
          `done`,`name`,`todo`,`cur`,`su`,`fn`,`prefix`,`suffix`,
          `f0`,`ls`,`ds`,`s0`] schedule_prefix_shape_if) >>
  impl_tac
  >- (gvs[Abbr `start`, idle_fwd_step_runner_gives, o2_fn_passes_data_refs_ok] >>
      fs[ALL_DISTINCT_APPEND, DISJ_ASSOC] >> metis_tac[]) >>
  simp[o1_fn_shape_at_def]
QED

(* ===== The start state ===== *)

(* generated_context_raw_fmp with a margin; that theorem is the instance at 0,
   where generate_context_plan's own test gives the premise on the seed. *)
Theorem generated_context_raw_fmp_margin:
  !C cplan s budget margin.
    generate_context_plan C = SOME cplan /\
    s.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
    initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom + margin <
      2 ** 254 /\
    budget + margin < 2 ** 254 ==>
    ?fmp. fmp_variant_room (SOME fmp) C s /\
          w2n fmp + margin < 2 ** 254 /\ budget <= w2n fmp
Proof
  rpt strip_tac >>
  `max_live_eom C = SOME cplan.cp_max_static_eom` by
    (qpat_x_assum `generate_context_plan C = SOME cplan` mp_tac >>
     simp[generate_context_plan_def, generate_context_plan_with_def, AllCaseEqs()] >>
     strip_tac >> gvs[finish_context_plan_def]) >>
  qabbrev_tac `seed = initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom` >>
  `cplan.cp_initial_fmp <= seed /\ cplan.cp_max_static_eom <= seed` by
    (simp[Abbr `seed`, initial_fmp_value_def] >>
     mp_tac (Q.INST [`n` |-> `MAX cplan.cp_max_static_eom cplan.cp_initial_fmp`] ceil32_ge) >>
     simp[arithmeticTheory.MAX_DEF] >> decide_tac) >>
  `MAX seed budget + margin < 2 ** 254` by
    (rw[arithmeticTheory.MAX_DEF] >> fs[] >> intLib.ARITH_TAC) >>
  `cplan.cp_initial_fmp < dimword (:256) /\ MAX seed budget < dimword (:256)` by
    (fs[wordsTheory.dimword_def, dimindex_256] >> intLib.ARITH_TAC) >>
  qexists_tac `n2w (MAX seed budget)` >>
  simp[fmp_variant_room_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  Cases_on `seed < budget` >> fs[arithmeticTheory.MAX_DEF, Abbr `seed`] >> intLib.ARITH_TAC
QED
