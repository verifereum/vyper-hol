(*
 * The function-level statements of the label-discipline proof at one fixed
 * fuel: fnSimSpec's gen_fn_sim_at_simple and gen_fn_frame_sim_at_simple with the symbolic
 * run added.  The symbolic run starts from a state related to the concrete
 * one and takes the same n steps to a terminal result or internal return.
 * A decoder abort can instead carry a paired prefix to the protected read.
 * An internal return holds the returned words above the caller's stack.
 *
 * TOP-LEVEL:
 *   sym_fn_sim_at        - gen_fn_sim_at_simple with the symbolic run
 *   sym_fn_frame_sim_at  - gen_fn_frame_sim_at_simple with the symbolic run
 *)

Theory symFnSimSpec
Ancestors
  asmOwnProtectedWithin asmOwnProtectedTrace asmSymWithin stackOpSim
  asmSymOwnStep codegenSymOwnRel fnPlanPlaceRevertPostamble fnPlanPlaceDfsBlock
  codeJumpMap codegenSymO2Mode codegenSymO2Rel codegenSymStaticAt asmSymTable
  o2UnitShapeDefs o2DataLabelRefs venomCompilerWf
  fnSimSpec codegenSymRel asmSymBridge asmSymSem frameRel codegenRel
  contextCodegenRelProps fnPlanLineage codegen venomExecSemantics venomState
  venomInst fcgDefs livenessDefs dfgDefs cfgDefs

(* The symbolic run's static premises are those of the top theorem: the
   label-flow facts of the unit, the code_end offset bound at every
   invariant point, the data segment's shape, the program's static
   well-formedness, and every data label of the program in env.  The entry
   symbolic state holds the return label ret (Lab ret 0, ret a code label of
   the program) and the parameters as words above the caller's symbolic
   stack srest; its memory labels lie in spill regions. *)
Definition focus_s7_symbolic_context_own_at_def:
  (focus_s7_symbolic_context_own_at ShapeO1 allow_own unit prog <=>
    (if allow_own then label_flow_own_ok unit.cu_context
     else label_flow_ok unit.cu_context) /\ sym_unit_static_ok unit /\
    asm_static_wf prog) /\
  (focus_s7_symbolic_context_own_at ShapeO2 allow_own unit prog <=>
    allow_own /\ label_flow_own_ok_at ShapeO2 unit.cu_context /\
    sym_unit_static_ok_at ShapeO2 unit /\ asm_static_wf_tbl prog /\
    unit_data_refs_ok unit)
End

Definition sym_decode_abort_def:
  sym_decode_abort allow_own lo o2pc prog env own ctx as ss a vs' <=>
    a = Revert_abort /\ vs'.vs_returndata = [] /\
    ?nc cut scut.
      asm_steps lo o2pc prog nc as = AsmOK cut /\
      sym_steps_mode allow_own prog env own nc ss = SymOK scut /\
      cut.as_requests = vs'.vs_requests /\
      !target_code. (~allow_own \/ target_code = own) ==>
        asm_own_protected_trace prog env target_code vs'.vs_requests 1 scut /\
        sym_protected_within (sym_gas_ok (2 * dimword (:256))) prog env target_code 1
          (SUC (SUC (LENGTH (FLAT (MAP fn_insts ctx.ctx_functions))) *
            (LENGTH prog + 8))) scut
End

Definition sym_decode_abort_at_def:
  (sym_decode_abort_at ShapeO1 allow_own lo o2pc prog env own ctx as ss a vs' <=>
    sym_decode_abort allow_own lo o2pc prog env own ctx as ss a vs') /\
  (sym_decode_abort_at ShapeO2 allow_own lo o2pc prog env own ctx as ss a vs' <=>
    a = Revert_abort /\ vs'.vs_returndata = [] /\
    ?nc cut scut.
      asm_steps lo o2pc prog nc as = AsmOK cut /\
      sym_steps_mode_at ShapeO2 allow_own prog env own nc ss = SymOK scut /\
      cut.as_requests = vs'.vs_requests /\
      !target_code. (~allow_own \/ target_code = own) ==>
        asm_own_protected_trace prog env target_code vs'.vs_requests 1 scut /\
        sym_protected_within (sym_gas_ok (2 * dimword (:256))) prog env target_code 1
          (SUC (SUC (LENGTH (FLAT (MAP fn_insts ctx.ctx_functions))) *
            (LENGTH prog + 8))) scut)
End

Theorem sym_decode_abort_at_o1[simp]:
  sym_decode_abort_at ShapeO1 = sym_decode_abort
Proof
  simp[FUN_EQ_THM, sym_decode_abort_at_def]
QED

Theorem sym_decode_abort_prepend_at:
  asm_steps lo o2pc prog n as = AsmOK as1 /\
  sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
  sym_decode_abort_at sh allow_own lo o2pc prog env own ctx as1 ss1 a vs' ==>
  sym_decode_abort_at sh allow_own lo o2pc prog env own ctx as ss a vs'
Proof
  Cases_on `sh` >>
  simp[sym_decode_abort_at_def, sym_decode_abort_def] >> strip_tac >> simp[] >>
  qexistsl_tac [`n + nc`,`cut`,`scut`] >>
  simp[asm_steps_add, sym_steps_mode_add, sym_steps_mode_at_add] >>
  first_assum ACCEPT_TAC
QED

Theorem sym_decode_abort_canonical[simp]:
  sym_decode_abort F lo o2pc prog env own ctx as ss a vs' <=>
  sym_decode_abort F lo o2pc prog env [] ctx as ss a vs'
Proof
  simp[sym_decode_abort_def, sym_steps_mode_def]
QED

Theorem sym_decode_abort_prepend:
  asm_steps lo o2pc prog n as = AsmOK as1 /\
  sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
  sym_decode_abort allow_own lo o2pc prog env own ctx as1 ss1 a vs' ==>
  sym_decode_abort allow_own lo o2pc prog env own ctx as ss a vs'
Proof
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
    (Q.INST [`sh` |-> `ShapeO1`] sym_decode_abort_prepend_at))
QED

Theorem sym_decode_abort_prepend_canonical:
  asm_steps lo o2pc prog n as = AsmOK as1 /\
  sym_steps prog env n ss = SymOK ss1 /\
  sym_decode_abort F lo o2pc prog env [] ctx as1 ss1 a vs' ==>
  sym_decode_abort F lo o2pc prog env [] ctx as ss a vs'
Proof
  MATCH_ACCEPT_TAC (SRULE [sym_steps_mode_def]
    (Q.INST [`allow_own` |-> `F`, `own` |-> `[]`] sym_decode_abort_prepend))
QED

Definition sym_fn_sim_at_def:
  sym_fn_sim_at fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i r fn vs as Inv ra pc_ret rest
     env ret srest ss.
      ctx = unit.cu_context /\
      lo = SND (compute_label_offsets prog) /\
      o2pc = build_offset_to_pc prog /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations Inv ctx cp /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp r.sr_plan) /\
      LENGTH (get_params (HD fn.fn_blocks).bb_instructions) < dimword (:256) /\
      fn_entry_state_rel cp fn vs as ra rest /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\
      (* ----- The symbolic side ----- *)
      label_flow_ok ctx /\ code_end_offset_ok Inv ctx /\
      sym_unit_static_ok unit /\ asm_static_wf prog /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      asm_sym_rel prog env as ss /\
      ss.sym_stack =
        (if fn_has_retpc fn then [Lab ret 0] else []) ++
        MAP Val (REVERSE vs.vs_params) ++ srest /\
      (fn_has_retpc fn ==> MEM (AsmLabel ret) prog) /\
      (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cp b)
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as' /\
                 sym_terminal (sym_steps prog env n ss)) /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
                  (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
                 venom_asm_terminal_rel vs' as' /\
                 (sym_terminal (sym_steps prog env n ss) \/
                  sym_decode_abort F lo o2pc prog env [] ctx as ss a vs')) /\
      (!rv vs'. run_blocks fuel ctx fn vs = IntRet rv vs' ==>
         ?n as' ss'. asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE rv.iret_values ++ rest /\
                 fn_return_state_rel ctx cp fn vs' as as' /\
                 sym_steps prog env n ss = SymOK ss' /\
                 asm_sym_rel prog env as' ss' /\
                 ss'.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b) /\
                 (!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte cp b))
End

(* Symbolic execution at supplied label offsets and own-code bytes. *)
Definition sym_fn_sim_at_own_def:
  sym_fn_sim_at_own sh allow_own fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i r fn vs as Inv ra pc_ret rest
     env own ret srest ss.
      ctx = unit.cu_context /\
      code_jump_map_ok prog lo o2pc /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok_at sh unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations Inv ctx cp /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp r.sr_plan) /\
      LENGTH (get_params (HD fn.fn_blocks).bb_instructions) < dimword (:256) /\
      fn_entry_state_rel cp fn vs as ra rest /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\
      (* ----- The symbolic side ----- *)
      focus_s7_symbolic_context_own_at sh allow_own unit prog /\
      code_end_offset_ok_at sh Inv ctx /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      asm_sym_rel_own_at sh lo prog env own as ss /\
      ss.sym_stack =
        (if fn_has_retpc fn then [Lab ret 0] else []) ++
        MAP Val (REVERSE vs.vs_params) ++ srest /\
      (fn_has_retpc fn ==> MEM (AsmLabel ret) prog) /\
      (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cp b)
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as' /\
                 sym_terminal (sym_steps_mode_at sh allow_own prog env own n ss)) /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
                  (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
                 venom_asm_terminal_rel vs' as' /\
                 (sym_terminal (sym_steps_mode_at sh allow_own prog env own n ss) \/
                  sym_decode_abort_at sh allow_own lo o2pc prog env own ctx as ss a vs')) /\
      (!rv vs'. run_blocks fuel ctx fn vs = IntRet rv vs' ==>
         ?n as' ss'. asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE rv.iret_values ++ rest /\
                 fn_return_state_rel ctx cp fn vs' as as' /\
                 sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss' /\
                 asm_sym_rel_own_at sh lo prog env own as' ss' /\
                 ss'.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b) /\
                 (!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte cp b))
End

(* From a later block of the function, in the symbolic frame invariant with
   labs0 the memory labels at the function's entry. *)
Definition sym_fn_frame_sim_at_def:
  sym_fn_frame_sim_at fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i fn r liveness dfg cfg ch growth
     spill_base lbl_ctr fn_ops ps_end bb pred ps ps_dfs block_ops ps_dfs_after
     vs as Inv ra pc_ret rest mem0 env ret srest labs0 ss.
      ctx = unit.cu_context /\
      lo = SND (compute_label_offsets prog) /\
      o2pc = build_offset_to_pc prog /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations Inv ctx cp /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
      cfg = cfg_analyze fn /\
      ch = cleanup_caller_height (LENGTH ctx.ctx_functions) ctx
             (fcg_analyze ctx) fn.fn_name /\
      growth = cleanup_growth_table ctx (fcg_analyze ctx) /\
      spill_base = r.sr_spill_base /\
      generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
        spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
      fn_ops = r.sr_plan /\
      ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
      lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
      bb <> HD fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
      lineage_entry liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        pred bb.bb_label ps /\
      vs.vs_prev_bb = SOME pred /\
      dfs_block_state liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        vs.vs_current_bb ps_dfs /\
      generate_block_plan liveness dfg cfg fn bb ps_dfs =
        SOME (block_ops, ps_dfs_after) /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp block_ops) /\
      fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
      (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
         operand_val (frame_view fn ra vs) lo at =
         operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\
      (* ----- The symbolic side ----- *)
      label_flow_ok ctx /\ code_end_offset_ok Inv ctx /\
      sym_unit_static_ok unit /\ asm_static_wf prog /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      sym_frame_inv prog env ctx cp fn ret srest labs0 ps as ss
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as' /\
                 sym_terminal (sym_steps prog env n ss)) /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
                  (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
                 venom_asm_terminal_rel vs' as' /\
                 (sym_terminal (sym_steps prog env n ss) \/
                  sym_decode_abort F lo o2pc prog env [] ctx as ss a vs')) /\
      (!rv vs'. run_blocks fuel ctx fn vs = IntRet rv vs' ==>
         ?n as' ss'. asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE rv.iret_values ++ rest /\
                 context_memory_rel cp vs'.vs_memory as'.as_memory /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      read_byte b as'.as_memory = read_byte b mem0) /\
                 shared_state_rel vs' as' /\
                 sym_steps prog env n ss = SymOK ss' /\
                 asm_sym_rel prog env as' ss' /\
                 ss'.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      FLOOKUP ss'.sym_mem_labels b = FLOOKUP labs0 b) /\
                 (!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte cp b))
End

(* Symbolic execution at supplied label offsets and own-code bytes. *)
Definition sym_fn_frame_sim_at_own_def:
  sym_fn_frame_sim_at_own sh allow_own fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i fn r liveness dfg cfg ch growth
     spill_base lbl_ctr fn_ops ps_end bb pred ps ps_dfs block_ops ps_dfs_after
     vs as Inv ra pc_ret rest mem0 env own ret srest labs0 ss.
      ctx = unit.cu_context /\
      code_jump_map_ok prog lo o2pc /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok_at sh unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations Inv ctx cp /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
      cfg = cfg_analyze fn /\
      ch = cleanup_caller_height (LENGTH ctx.ctx_functions) ctx
             (fcg_analyze ctx) fn.fn_name /\
      growth = cleanup_growth_table ctx (fcg_analyze ctx) /\
      spill_base = r.sr_spill_base /\
      generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
        spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
      fn_ops = r.sr_plan /\
      ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
      lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
      bb <> HD fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
      lineage_entry liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        pred bb.bb_label ps /\
      vs.vs_prev_bb = SOME pred /\
      dfs_block_state liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        vs.vs_current_bb ps_dfs /\
      generate_block_plan liveness dfg cfg fn bb ps_dfs =
        SOME (block_ops, ps_dfs_after) /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp block_ops) /\
      fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
      (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
         operand_val (frame_view fn ra vs) lo at =
         operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\
      (* ----- The symbolic side ----- *)
      focus_s7_symbolic_context_own_at sh allow_own unit prog /\
      code_end_offset_ok_at sh Inv ctx /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps as ss
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as' /\
                 sym_terminal (sym_steps_mode_at sh allow_own prog env own n ss)) /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
                  (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
                 venom_asm_terminal_rel vs' as' /\
                 (sym_terminal (sym_steps_mode_at sh allow_own prog env own n ss) \/
                  sym_decode_abort_at sh allow_own lo o2pc prog env own ctx as ss a vs')) /\
      (!rv vs'. run_blocks fuel ctx fn vs = IntRet rv vs' ==>
         ?n as' ss'. asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE rv.iret_values ++ rest /\
                 context_memory_rel cp vs'.vs_memory as'.as_memory /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      read_byte b as'.as_memory = read_byte b mem0) /\
                 shared_state_rel vs' as' /\
                 sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss' /\
                 asm_sym_rel_own_at sh lo prog env own as' ss' /\
                 ss'.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      FLOOKUP ss'.sym_mem_labels b = FLOOKUP labs0 b) /\
                 (!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte cp b))
End

(* Canonical execution is the false-mode instance of the relocated interface. *)
Theorem sym_fn_sim_at_own_canonical:
  !fuel. sym_fn_sim_at_own ShapeO1 F fuel ==> sym_fn_sim_at fuel
Proof
  gen_tac >> strip_tac >> rewrite_tac[sym_fn_sim_at_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `generate_context_plan ctx = SOME cplan` >>
  `asm_sym_rel_own lo prog env as.as_code as ss` by
    simp[asm_sym_rel_own_canonical] >>
  `code_jump_map_ok prog lo o2pc` by
    metis_tac[codegen_assembly_symbols_ok, code_labels_agree_jump_map_ok,
              code_labels_agree_refl] >>
  qpat_x_assum `sym_fn_sim_at_own ShapeO1 F fuel` mp_tac >>
  pure_rewrite_tac[sym_fn_sim_at_own_def, focus_s7_symbolic_context_own_at_def,
    unit_shape_ok_at_o1, asm_sym_rel_own_at_o1, code_end_offset_ok_at_o1,
    sym_steps_mode_at_o1, sym_decode_abort_at_o1, GSYM sym_frame_inv_own_o1_def,
    boolTheory.COND_CLAUSES] >>
  disch_then (qspecl_then
    [`rpolicy`, `unit`, `cplan`, `prog`, `ctx`, `lo`, `o2pc`, `i`, `r`, `fn`,
     `vs`, `as`, `Inv`, `ra`, `pc_ret`, `rest`, `env`, `as.as_code`, `ret`, `srest`, `ss`] mp_tac) >>
  impl_tac
  >- (qpat_assum `ctx = unit.cu_context` (fn th => pure_rewrite_tac[GSYM th]) >>
      asm_rewrite_tac[]) >>
  simp[sym_steps_mode_def, asm_sym_rel_own_canonical] >>
  (metis_tac[])
QED

Theorem sym_fn_frame_sim_at_own_canonical:
  !fuel. sym_fn_frame_sim_at_own ShapeO1 F fuel ==> sym_fn_frame_sim_at fuel
Proof
  gen_tac >> strip_tac >> rewrite_tac[sym_fn_frame_sim_at_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `sym_frame_inv prog env ctx cpl fn ret srest labs0 ps as ss` >>
  `sym_frame_inv_own lo prog env as.as_code
     ctx cpl fn ret srest labs0 ps as ss` by
    gvs[sym_frame_inv_own_def, sym_frame_inv_def,
        asm_sym_rel_own_canonical] >>
  `code_jump_map_ok prog lo o2pc` by
    metis_tac[codegen_assembly_symbols_ok, code_labels_agree_jump_map_ok,
              code_labels_agree_refl] >>
  qpat_x_assum `sym_fn_frame_sim_at_own ShapeO1 F fuel` mp_tac >>
  pure_rewrite_tac[sym_fn_frame_sim_at_own_def, focus_s7_symbolic_context_own_at_def,
    unit_shape_ok_at_o1, asm_sym_rel_own_at_o1, code_end_offset_ok_at_o1,
    sym_steps_mode_at_o1, sym_decode_abort_at_o1, GSYM sym_frame_inv_own_o1_def,
    boolTheory.COND_CLAUSES] >>
  disch_then (qspecl_then
    [`rpolicy`, `unit`, `cpl`, `prog`, `ctx`, `lo`, `o2pc`, `i`, `fn`, `r`,
     `liveness`, `dfg`, `cfg`, `ch`, `growth`, `spill_base`, `lbl_ctr`, `fn_ops`,
     `ps_end`, `bb`, `pred`, `ps`, `ps_dfs`, `block_ops`, `ps_dfs_after`,
     `vs`, `as`, `Inv`, `ra`, `pc_ret`, `rest`, `mem0`, `env`, `as.as_code`,
     `ret`, `srest`, `labs0`, `ss`] mp_tac) >>
  impl_tac
  >- (qpat_assum `ctx = unit.cu_context` (fn th => pure_rewrite_tac[GSYM th]) >>
      asm_rewrite_tac[]) >>
  simp[sym_steps_mode_def, asm_sym_rel_own_canonical] >>
  metis_tac[]
QED
