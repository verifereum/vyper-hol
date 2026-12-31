(* Scratch: the row-0 supplier of the widened Mem2Var row. Statement only. *)
Theory o2M2vRow0SupplierScratch
Ancestors
  o2M2vStoreLineCarryScratch o2M2vStoreTrialScratch
  o2M2vReturnSitePreWalkScratch o2PinWalkInput
  o2WalkFirstPathScratch[qualified]

Theorem m2v_pin_walk_input_row:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply entry.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) /\
    m2v_store_line_pre_walk
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context ==>
    EVERY (m2v_fn_row_no_djmp 0)
      (prune_unit_fcg_unreachable pre
        (fcg_analyze pre.cu_context)).cu_context.ctx_functions
Proof
  cheat
QED

(* SimplifyCFG: the store line at the output, given that the guard goes back
   to the input. *)
Theorem m2v_store_line_pre_walk_simplify_cfg:
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') /\
    (!fn' a ao.
       MEM fn' unit'.cu_context.ctx_functions /\
       MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
       a.inst_operands = [Lit (32w : bytes32)] /\
       m2v_ctx_guard
         (\nm. {k | ~rma_is_readonly (readonly_mem_analyze unit'.cu_context) nm k})
         unit'.cu_context fn' ao ==>
       ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
            MEM a (fn_insts fn) /\
            m2v_ctx_guard
              (\nm. {k | ~rma_is_readonly (readonly_mem_analyze unit.cu_context) nm k})
              unit.cu_context fn ao) /\
    m2v_store_line_pre_walk unit.cu_context ==>
    m2v_store_line_pre_walk unit'.cu_context
Proof
  cheat
QED

Theorem m2v_lowered_mcopy_destination_derived:
  !deploy mods exps rp runtime_bc unit layouts (addr:address) art fn a ao i d rest.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    MEM fn unit.cu_context.ctx_functions /\
    MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    MEM i (fn_insts fn) /\ i.inst_opcode = MCOPY /\
    i.inst_operands = Var d :: rest /\ m2v_addr_member 0 fn ao d ==>
    d IN pointer_derived_vars fn {ao}
Proof
  rpt strip_tac >>
  qabbrev_tac `P = \nm. set (ctx_ptr_param_list unit.cu_context nm)` >>
  `fn_ptr_ok P fn` by
    (simp[Abbr`P`] >> metis_tac[o2WalkFirstPathScratchTheory.o2_lowered_fn_ptr_ok]) >>
  `no_ptr_eq P fn` by
    (simp[Abbr`P`] >> metis_tac[o2WalkFirstPathScratchTheory.o2_lowered_no_ptr_eq]) >>
  `m2v_ptr_compare_confined P fn` by
    (simp[Abbr`P`] >>
     metis_tac[REWRITE_RULE [listTheory.EVERY_MEM] m2v_ptr_compare_confined_lowering]) >>
  `!j. MEM j (fn_insts fn) ==> j.inst_opcode <> PHI` by
    metis_tac[REWRITE_RULE [listTheory.EVERY_MEM] o2WalkFirstPathScratchTheory.o2_lowered_src_code] >>
  `ao IN alloca_roots fn` by
    (simp[pointerConfinedDefsTheory.alloca_roots_def] >>
     qexists_tac `a` >> simp[venomInstTheory.inst_output_def]) >>
  `ao IN ptr_roots P fn` by simp[ptrDisciplineTheory.ptr_roots_def] >>
  `pointer_derived_vars fn {ao} SUBSET fn_pv P fn` by
    (simp[ptrDisciplineTheory.fn_pv_def] >>
     irule lowerDloadPtrClosureTheory.pointer_derived_vars_mono >>
     simp[lowerDloadPtrStaticTheory.FINITE_ptr_roots]) >>
  `!j. is_sccp_foldable j.inst_opcode ==>
       j.inst_opcode <> SETFMP /\ j.inst_opcode <> INVOKE /\
       mem_write_ops j = NONE /\ mem_read_ops j = NONE` by
    (gen_tac >> Cases_on `j.inst_opcode` >>
     simp[sccpDefsTheory.is_sccp_foldable_def,
          memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def]) >>
  `!j u. MEM j (fn_insts fn) /\ is_sccp_foldable j.inst_opcode /\
         ~is_pointer_preserving_op j.inst_opcode /\
         MEM (Var u) j.inst_operands /\ u IN pointer_derived_vars fn {ao} ==>
       ?x y. (j.inst_opcode = LT \/ j.inst_opcode = GT) /\
             j.inst_operands = [Var x; Var y] /\ x IN fn_pv P fn /\ y IN fn_pv P fn` by
    (rpt strip_tac >>
     `u IN fn_pv P fn` by metis_tac[pred_setTheory.SUBSET_DEF] >>
     `j.inst_opcode <> SETFMP /\ j.inst_opcode <> INVOKE /\
      mem_write_ops j = NONE /\ mem_read_ops j = NONE` by
       (qpat_x_assum `!j. is_sccp_foldable _ ==> _` drule >> simp[]) >>
     `ptr_use_ok P (fn_pv P fn) j` by
       metis_tac[ptrDisciplineTheory.fn_ptr_ok_def] >>
     pop_assum mp_tac >> simp[ptrDisciplineTheory.ptr_use_ok_def] >>
     disch_then (qspec_then `u` mp_tac) >> simp[] >>
     metis_tac[o2PtrRowBaseTheory.no_ptr_eq_def]) >>
  `!j u v. MEM j (fn_insts fn) /\ is_pointer_preserving_op j.inst_opcode /\
           MEM (Var u) j.inst_operands /\ j.inst_outputs = [v] /\
           u IN pointer_derived_vars fn {ao} ==>
           v IN pointer_derived_vars fn {ao}` by
    (rpt strip_tac >> irule pointerClosureTheory.pointer_derived_vars_closed >>
     simp[] >> metis_tac[listTheory.MEM]) >>
  `!op. (op = ISZERO \/ op = OR \/ op = ASSERT) ==>
         op <> ASSIGN /\ op <> MCOPY` by (rpt strip_tac >> gvs[]) >>
  `!v. m2v_addr_member 0 fn ao v ==>
       v IN pointer_derived_vars fn {ao} \/
       ?b. m2v_addr_member 0 fn b v /\
           !x j. m2v_addr_member 0 fn b x /\ MEM j (fn_insts fn) /\
                 MEM (Var x) j.inst_operands ==>
                 j.inst_opcode = ISZERO \/ j.inst_opcode = OR \/ j.inst_opcode = ASSERT` by
    (ho_match_mp_tac o2M2vStoreLineScratchTheory.m2v_addr_member_ind >>
     rpt conj_tac
     >- (disj1_tac >>
         mp_tac (Q.INST [`roots` |-> `{ao}`, `fn` |-> `fn`]
           pointerClosureTheory.pointer_derived_vars_roots) >>
         simp[pred_setTheory.SUBSET_DEF])
     >- (rpt strip_tac >>
         metis_tac[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
                   listTheory.MEM])
     >- metis_tac[]
     >> rpt strip_tac
     >- (rename1 `is_sccp_foldable j.inst_opcode` >>
         Cases_on `is_pointer_preserving_op j.inst_opcode` >- metis_tac[] >>
         rename1 `j.inst_outputs = [out]` >>
         qpat_x_assum `!j u. _ ==> ?x y. _`
           (qspecl_then [`j`,`v`] mp_tac) >>
         impl_tac >- simp[] >>
         disch_then (qx_choosel_then [`left`,`right`] (CONJUNCTS_THEN ASSUME_TAC)) >>
         disj2_tac >> qexists_tac `out` >>
         conj_tac >- simp[o2M2vStoreLineScratchTheory.m2v_addr_member_rules] >>
         qpat_x_assum `m2v_ptr_compare_confined P fn`
           (mp_tac o REWRITE_RULE [m2v_ptr_compare_confined_def]) >>
         disch_then (qspecl_then [`j`,`left`,`right`,`out`] mp_tac) >>
         simp[])
     >> disj2_tac >> qexists_tac `b` >> conj_tac >-
       (irule (cj 4 o2M2vStoreLineScratchTheory.m2v_addr_member_rules) >>
        metis_tac[]) >> first_assum ACCEPT_TAC) >>
  pop_assum (qspec_then `d` mp_tac) >> simp[] >>
  metis_tac[listTheory.MEM]
QED

Theorem m2v_lowered_return_buffer_package:
  !deploy mods exps rp runtime_bc unit layouts (addr:address) art callee.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    MEM callee unit.cu_context.ctx_functions /\
    callee.fn_call_abi.ica_has_memory_return_buffer = SOME T ==>
    ?src tops vis mut nr rr name args dflts ret src_body dflts' src_body'
     exts ints fb cf ctors pcenv params pnr pkey put pview pctor pimm pbody pret.
      MEM (src,tops) mods /\
      MEM (FunctionDecl vis mut nr rr name args dflts ret src_body) tops /\
      ret <> NoneT /\
      classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
      subst_consts_fn_mods (consts_env_mods mods)
        (mut,nr,rr,name,args,dflts,ret,src_body) =
        (mut,nr,rr,name,args,dflts',ret,src_body') /\
      MEM (src,(mut,nr,rr,name,args,dflts',ret,src_body'))
        (if deploy then ints ++ ctors else ints) /\
      package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy
        (if deploy then imm_len_mods mods else 0)
        (src,(mut,nr,rr,name,args,dflts',ret,src_body')) =
      (callee.fn_name,pcenv,params,T,pnr,pkey,put,pview,pctor,pimm,pbody,pret)
Proof
  cheat
QED

(* m2v_no_ret_buf_copy at the lowered unit. *)
Theorem m2v_no_ret_buf_copy_lowering:
  !deploy mods exps rp runtime_bc unit layouts (addr:address) art.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit ==>
    EVERY (m2v_no_ret_buf_copy unit.cu_context) unit.cu_context.ctx_functions
Proof
  cheat
QED

(* m2v_no_ret_buf_copy across SimplifyCFG. *)
Theorem m2v_no_ret_buf_copy_simplify_cfg:
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') /\
    EVERY (m2v_no_ret_buf_copy unit.cu_context) unit.cu_context.ctx_functions ==>
    EVERY (m2v_no_ret_buf_copy unit'.cu_context) unit'.cu_context.ctx_functions
Proof
  cheat
QED

(* At SimplifyCFG's output a position marked readonly is outside the lowered
   write set.  The set is the lowered_w quotation of o2WalkFirstPathScratch. *)
Theorem o2_scfg_readonly_outside_lowered_w:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
    exports_ok layouts addr mods exps /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    !nm k. rma_is_readonly (readonly_mem_analyze u1.cu_context) nm k ==>
           k NOTIN
             (\nm. set (ctx_write_params_with (ctx_ptr_param_list unit.cu_context)
                         (functionInlinerContract$reachable_ctx unit.cu_context
                            with ctx_functions updated_by MAP reachable_fn) nm) INTER
                   (\nm. set (ctx_ptr_param_list unit.cu_context nm)) nm) nm
Proof
  cheat
QED

(* The forwarding pair: a position marked readonly stays marked. *)
Theorem m2v_forwarding_stage_readonly:
  !rp u sp u' sp'.
    walk_input_invariant u sp /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    EVERY (o1_fn_row 0) u.cu_context.ctx_functions /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      u sp = SOME (u',sp') /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts u.cu_context.ctx_functions)) /\
    EVERY (m2v_no_ret_buf_copy u.cu_context) u.cu_context.ctx_functions /\
    EVERY (m2v_return_size_line 0) u.cu_context.ctx_functions ==>
    !nm k. rma_is_readonly (readonly_mem_analyze u.cu_context) nm k ==>
           rma_is_readonly (readonly_mem_analyze u'.cu_context) nm k
Proof
  cheat
QED

(* The every-context hypothesis of m2v_store_line_pre_walk_reachable. *)
Theorem readonly_mem_analyze_above_supported:
  !C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
   !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
           ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
               k < LENGTH
                 (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                    (collect_param_info (icf_fn_meta_of C0) f) f) /\
               EL k
                 (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                    (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
        !nm k. rma_is_readonly st nm k ==>
               rma_is_readonly (readonly_mem_analyze C0) nm k
Proof
  cheat
QED

(* The store line through the whole pre-walk run and the prune. *)
Theorem m2v_pin_walk_store_line_carry:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply entry.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) /\
    (!fn. MEM fn unit.cu_context.ctx_functions ==>
          LENGTH (fn_insts fn) < dimword (:256)) /\
    m2v_store_line_pre_walk unit.cu_context ==>
    m2v_store_line_pre_walk
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context
Proof
  cheat
QED
