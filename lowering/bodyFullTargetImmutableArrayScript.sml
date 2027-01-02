(* Constructor immutable array selection at the state after the index. *)
Theory bodyFullTargetImmutableArray
Ancestors
  bodyFullTargetDefs bodyFullTargetRoots bodyFullSubscriptLiveImmSelect
  bodyFullPathHistory bodyFullGhostFrame bodyFullUnwrapRun bodyFullHashKeccakFixed
  exprSimSubscriptArrayLiveImmutableView exprSimSubscriptArrayLiveImmutableSuffix
  exprSimSubscriptArraySuffix exprSimSubscriptArraySource exprSimArrayIndex
  exprSimProps exprSimHypsDefs loweringStateRelDefs vyperValue vyperInterpreter
  fragGasOriginPtr fragExec venomInst context gasContext exprLowering emitHelper exprSimCopy
  bodySavedImmutableRead vyperImmutableMetadataFrame targetSubscriptMemory exprOperandVar[qualified,ignore_grammar]
  gasOutcomeFull gasOutcomeFullCompose gasSummary exprSimDefs bodyPtrDefs loweringPosts compileEnv
  exprLoweringProps emitHelperProps freshWrites typedCopyOriginPtrBase
  ptrDiscipline vyperArray vyperTypeValues vyperValueOperation vyperTyping
  vyperFixedShapePath vyperPlaceResultTyping vyperState vyperStorageFootprint valueEncoding
  valueEncodingProps exprSimFieldLayout vyperAST venomState list finite_map words
  bodyInvSplit[qualified] bodyMainModuleProps bodyInvCodeProps
  gasOutcomeFullMods[qualified] stateRelProj[qualified]

Theorem immutable_path_value_type:
  expr_sim_inv_mods mods cenv cx env es /\
  FLOOKUP (case ALOOKUP es.immutables cx.txn.target of
             NONE => FEMPTY | SOME imms => get_source_immutables src imms) id =
    SOME (itv,iv) /\
  mem_path_offset itv path = SOME (k,tv) /\
  evaluate_subscripts itv iv path = INL v ==>
  value_has_type tv v
Proof
  rpt strip_tac >>
  `state_well_typed es` by fs[expr_sim_inv_mods_def] >>
  Cases_on `ALOOKUP es.immutables cx.txn.target` >> gvs[] >>
  drule_all vyperTypeEnvTheory.state_well_typed_immutables_ALOOKUP >>
  strip_tac >>
  drule_all vyperTypeEnvTheory.imms_well_typed_get_source_immutables >>
  strip_tac >>
  drule exprSimPropsTheory.mem_path_offset_sound >> strip_tac >>
  metis_tac[vyperPlaceStatePreservationTheory.evaluate_subscripts_type]
QED

Theorem immutable_target_array_tail:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ cenv.ce_is_ctor /\
  expr_sim_inv_mods mods cenv cx env ee /\ ee.gas_obs = [] /\
  storage_trace_domain cx st0 ee.storage_trace /\
  FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
    | SOME imms => get_source_immutables src imms) id = SOME (itv,iv) /\
  off + type_memory_size itv < dimword (:256) /\
  mem_path_offset itv path = SOME (k,ArrayTV etv bd) /\
  evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd) /\
  evaluate_type (get_tenv cx) et = SOME etv /\
  evaluate_subscripts itv iv path = INL (ArrayV av) /\
  compile_array_subscript arg iop
    (case bd of Fixed _ => F | Dynamic _ => T)
    (case bd of Fixed n => n | Dynamic _ => 0) 32
    (type_memory_size etv) sgn
    (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocCode) sn = (dst,sb) /\
  eval_operand arg s = SOME (n2w (off+k)) /\ copy_old_operand sn arg /\
  op_taint tn arg = {} /\ op_prov G arg = NONE /\
  eval_operand iop s = SOME iw /\ copy_old_operand sn iop /\
  op_taint tn iop = {} /\ op_prov G iop = NONE /\
  (!l. arg <> Label l /\ iop <> Label l) /\
  i = (if sgn then w2i iw else &(w2n iw)) /\
  fn_has_code sn sb func /\ fn_inst_ids_distinct func /\
  alloca_history func s /\ ~s.vs_halted /\
  s.vs_current_bb = sn.cs_current_bb /\ s.vs_inst_idx = LENGTH sn.cs_current_insts /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sn /\
  sa.cs_next_var <= sn.cs_next_var /\ s0.vs_alloca_next <= s.vs_alloca_next /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx ee s /\ storage_well_formed_on cx ee (FST H) /\
    wb_frame cenv es ee sa s0 s /\ ghost_inv_at (DF H) lo d cenv cx ee G tn s /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G tn) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
    (bind (extend_place cx (PlaceR (ImmutablePlace src id path))
             (ValueSubscript (IntV i))) get_place) (ee,s,G,tn)
    (\H res fin G' tn' q.
       res = INL (ImmutablePlace src id (path ++ [ValueSubscript (IntV i)])) /\
       imm_target_post H ctx func cenv cx es sa sb s0 fin src id
         (path ++ [ValueSubscript (IntV i)]) et (dst,SOME LocCode,SOME (ValPT et)) q /\
       q.vs_current_bb = sb.cs_current_bb /\ q.vs_inst_idx = LENGTH sb.cs_current_insts /\
       alloca_history func q /\ (ctx_has_dalloca ctx ==> allocas_below_fmp q) /\
       s0.vs_alloca_next <= q.vs_alloca_next /\
       ghost_inv_at (DF H) lo d cenv cx fin G' tn' q /\
       target_ptr_ok cenv (PlaceR (ImmutablePlace src id (path ++ [ValueSubscript (IntV i)])))
         (dst,SOME LocCode,SOME (ValPT et)) G' tn' q /\
       op_prov G' dst = NONE /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
       q.vs_memory = s.vs_memory /\ tn'.t_mem = tn.t_mem /\
       (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G' q))
    (\H res fin gt r. expr_exit res r /\ halt_exit H cx fin res r /\
      (ctx_has_dalloca ctx ==> !q. r = Halt q ==> allocas_below_fmp q))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `H0 = storage_trace_horizon ee.storage_trace` >>
  `valid_horizon cx st0 H0 ee.storage_trace` by
    simp[Abbr `H0`,GSYM storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then strip_assume_tac) >>
  `IS_SOME (ALOOKUP cenv.ce_modules src)` by
    (`dead_lo_ok_mods H0 (DF H0) lo cenv cx` by
       simp[bodyFullShadowBodyInvTheory.dead_lo_ok_mods_def,GSYM dead_lo_ok_def] >>
     Cases_on `ALOOKUP ee.immutables cx.txn.target` >> gvs[] >>
     drule_all_then strip_assume_tac immutableRegionFramePropsTheory.immutable_region_value_layout_mods >>
     drule_then assume_tac contract_inv_cenv_modules >>
     fs[bodyInvSplitTheory.immutable_region_mods_def]) >>
  `value_has_type (ArrayTV etv bd) (ArrayV av)` by
    drule_all_then ACCEPT_TAC immutable_path_value_type >>
  `value_has_type itv iv /\ well_formed_type_value itv` by
    (`state_well_typed ee` by fs[expr_sim_inv_mods_def] >>
     Cases_on `ALOOKUP ee.immutables cx.txn.target` >> gvs[] >>
     drule_all_then assume_tac vyperTypeEnvTheory.state_well_typed_immutables_ALOOKUP >>
     drule_all_then ACCEPT_TAC vyperTypeEnvTheory.imms_well_typed_get_source_immutables) >>
  `sub_layout itv iv k (ArrayTV etv bd) (ArrayV av)` by
    (simp[sub_layout_def] >> conj_tac >- metis_tac[mem_path_offset_sound] >>
     rpt strip_tac >> irule mem_path_offset_current_value >>
     goal_assum (drule_at Any) >> qexists_tac `path` >> simp[]) >>
  `read_result cx (PlaceR (ImmutablePlace src id path)) ee = (INL (ArrayV av),ee)` by
    (Cases_on `ALOOKUP ee.immutables cx.txn.target` >> gvs[] >>
     simp[read_result_def,read_place_def,get_immutables_def,
          get_address_immutables_def,bind_def,lift_option_type_def,lift_sum_def,return_def]) >>
  `immutable_holds cenv cx (ArrayT et bd) (PlaceR (ImmutablePlace src id path))
      (n2w (off+k)) ee s` by
    (simp[immutable_holds_def] >>
     qexistsl_tac [`src`,`id`,`off`,`itv`,`iv`,`k`] >> simp[]) >>
  `val_wf (ArrayTV etv bd) (ArrayV av)` by
    drule_all_then ACCEPT_TAC exprSimCopyTheory.immutable_holds_read_wf >>
  qabbrev_tac `cnt = array_length (ArrayTV etv bd) av` >>
  qabbrev_tac `dyn = case bd of Fixed _ => F | Dynamic _ => T` >>
  `cnt < dimword (:256)` by
    (simp[Abbr `cnt`] >> drule_all target_memory_array_length_bound >> simp[]) >>
  `valid_index (ArrayTV etv bd) av i <=> idx_in_range sgn iw (n2w cnt)` by
    (unabbrev_all_tac >> irule array_index_word_bounds >> simp[]) >>
  `compile_array_subscript arg iop dyn (if dyn then 0 else cnt) 32
     (type_memory_size etv) sgn
      (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocCode) sn = (dst,sb)` by
    (Cases_on `bd` >> fs[Abbr `dyn`,Abbr `cnt`,array_length_def] >>
     Cases_on `av` >> gvs[value_has_type_def,array_length_def]) >>
  `allocas_from lo s /\ lo <= s.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    drule_then ACCEPT_TAC stmt_state_rel_allocas_below_fmp >>
  `dyn ==> immutable_copy_read cenv.ce_is_ctor (n2w (off+k)) s = n2w cnt /\
    w2n (n2w (off+k):bytes32) + 32 <= lo /\
    mem_word_taint tn.t_mem (w2n (n2w (off+k):bytes32)) = {} /\
    (!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region s = SOME 0w /\
       copy_old_operand sn region /\ op_taint tn region = {} /\ op_prov G region = NONE)` by
    suspend "header" >>
  `eval_operand iop s = SOME (n2w (w2n iw))` by simp[] >>
  qpat_x_assum `eval_operand iop s = SOME iw` kall_tac >>
  mp_tac (Q.INST [`sa` |-> `sn`,`idx` |-> `iop`,
    `a` |-> `n2w (off+k):bytes32`,`i` |-> `w2n (iw:bytes32)`,`esz` |-> `type_memory_size etv`,
    `ctor` |-> `cenv.ce_is_ctor`,`imm` |-> `cenv.ce_imm_alloca`,
    `PG` |-> `PG`,`explicit` |-> `explicit`] live_code_select_joint) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`Gf`,`tnf`,`q`]
    (strip_assume_tac o REWRITE_RULE [n2w_w2n])) >>
  Cases_on `idx_in_range sgn iw (n2w cnt)`
  >- suspend "in_range" >>
  suspend "out_of_range"
QED

Resume immutable_target_array_tail[header]:
  Cases_on `bd` >> simp[Abbr `dyn`,Abbr `cnt`] >>
  `immutable_holds (cenv with ce_is_ctor := F) cx (ArrayT et (Dynamic n))
      (PlaceR (ImmutablePlace src id path)) (n2w (off+k)) ee s` by
    (simp[immutable_holds_def] >>
     qexistsl_tac [`src`, `id`, `off`, `itv`, `iv`, `k`] >> simp[]) >>
  `dead_lo_ok H0 (DF H0) lo cenv cx` by simp[] >>
  `w2n (n2w (off+k):bytes32) + type_memory_size (ArrayTV etv (Dynamic n)) <= lo /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
       val_in_memory (ArrayTV etv (Dynamic n)) (ArrayV av) (w2n (n2w (off+k):bytes32)) mem)` by
    (mp_tac (Q.INST [`entry` |-> `ee`, `ee` |-> `ee`, `u` |-> `s`,
                    `H` |-> `H0`,
                    `D` |-> `DF (H0 : (bool # bytes32 # type_value) list # num list)`,
                    `Gu` |-> `G`, `tnu` |-> `tn`, `t` |-> `ArrayT et (Dynamic n)`,
                    `tv` |-> `PlaceR (ImmutablePlace src id path)`,
                    `w` |-> `n2w (off+k):bytes32`]
             (INST_TYPE [alpha |-> ``:256``] immutable_held_ctor_read_from_entry)) >>
     (impl_tac >-
       (rpt conj_tac >> asm_rewrite_tac []
         >~ [`state_rel _ _ _ _ _ _`] >-
           drule_then ACCEPT_TAC stateRelProjTheory.stmt_state_rel_state_rel >>
         simp[])) >>
     simp[AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]) >>
  mp_tac (Q.INST [`H` |-> `H0`, `fin` |-> `ee`, `cap` |-> `n`,
                  `w` |-> `n2w (off+k):bytes32`, `raw` |-> `PlaceR (ImmutablePlace src id path)`]
           (INST_TYPE [alpha |-> ``:256``] current_immutable_dynamic_header)) >>
  (impl_tac >- simp[AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]) >>
  strip_tac >>
  gvs[AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM] >>
  rpt strip_tac >>
  `lo <> 0` by decide_tac >>
  `eval_operand region s = SOME 0w` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then strip_assume_tac) >>
     drule_all_then ACCEPT_TAC bodyPtrBopInRepresentationTheory.membership_immutable_base_value) >>
  Cases_on `region` >>
  gvs[copy_old_operand_def,eval_operand_def,ghost_inv_at_def,op_taint_def,op_prov_def] >>
  metis_tac[local_ptrs_reserved_imm_base]
QED

Resume immutable_target_array_tail[in_range]:
  `valid_index (ArrayTV etv bd) av i` by metis_tac[] >>
  `Num i = w2n iw` by
    (`0 <= i` by fs[vyperArrayTheory.valid_index_def,IgnAsm `i = _`] >>
     Cases_on `sgn` >> gvs[overflowElimHelpersTheory.nonneg_w2i_eq_w2n]) >>
  qpat_x_assum `i = if sgn then _ else _` kall_tac >>
  drule_then (qx_choose_then `v` assume_tac)
    (REWRITE_RULE [optionTheory.IS_SOME_EXISTS] array_index_valid) >>
  qpat_assum `idx_in_range sgn iw (n2w cnt)` (fn hr =>
    qpat_assum `idx_in_range _ _ _ /\ ghost_sites_placed ctx G s ==> _`
      (assume_tac o SIMP_RULE bool_ss [hr])) >>
  qpat_assum `idx_in_range _ _ _ ==> _` (drule_then strip_assume_tac) >>
  drule_all_then assume_tac array_element_step_offset >>
  drule_all_then strip_assume_tac exprSimPropsTheory.mem_path_offset_snoc >>
  `evaluate_subscripts (ArrayTV etv bd) (ArrayV av) [ValueSubscript (IntV i)] = INL v` by
    simp[evaluate_subscripts_def] >>
  `subscripts_type itv path = SOME (ArrayTV etv bd)` by
    metis_tac[exprSimPropsTheory.mem_path_offset_sound] >>
  `evaluate_subscripts itv iv (path ++ [ValueSubscript (IntV i)]) = INL v` by
    (drule_all evaluate_subscripts_append >> simp[]) >>
  `!gs. bind (extend_place cx (PlaceR (ImmutablePlace src id path))
      (ValueSubscript (IntV i))) get_place (ee with gas_obs := gs) =
    (INL (ImmutablePlace src id (path ++ [ValueSubscript (IntV i)])),
     ee with gas_obs := gs)` by
    (gen_tac >> Cases_on `ALOOKUP ee.immutables cx.txn.target` >> gvs[] >>
     mp_tac (Q.INST [`es` |-> `ee with gas_obs := gs`, `path` |-> `path`,
       `imms` |-> `x`, `ptv` |-> `ArrayTV etv bd`,
       `value` |-> `ArrayV av`, `sb` |-> `ValueSubscript (IntV i)`]
       immutable_target_extend) >> simp[]) >>
  drule_then assume_tac
    (CONJUNCT2 (CONJUNCT2 exprOperandVarTheory.compiler_subscript_ops_var)) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`Gf`,`ee`,`INL (ImmutablePlace src id (path ++ [ValueSubscript (IntV i)]))`,
    `q`,`tnf`] >> simp[] >>
  gen_tac >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then strip_assume_tac) >>
  `gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK q,Gf,tnf)` by
    (qpat_assum `idx_in_range sgn iw (n2w cnt)` (fn in_range =>
     qpat_assum `!D. gas_origin_ptr_path F _ _ [] _`
       (qspec_then `DF H` (ACCEPT_TAC o REWRITE_RULE [in_range])))) >>
  `alloca_inv s` by
    (drule stateRelProjTheory.stmt_state_rel_local_ptrs_alloca >> simp[]) >>
  drule_all_then assume_tac body_full_path_alloca_history >>
  `stmt_state_rel H ctx func cenv cx ee q` by
    (qpat_assum `!H cenv cx es. stmt_state_rel H ctx func cenv cx es s /\ _ ==> _`
       (match_mp_tac o SPEC_ALL) >> simp[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sn x` by metis_tac[not_fresh_at_mono] >>
  `ghost_inv_at (DF H) lo d cenv cx ee Gf tnf q` by
    (irule ghost_inv_at_exterior_frame >>
     qexistsl [`G`,`ee`,`s`,`sn`,`tn`] >> simp[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 Gf tnf` by
    (irule ghost_kept_at_clean_suffix >> qexistsl [`G`,`tn`] >> simp[]) >>
  fs[wb_frame_def] >>
  `locals_kept cenv es ee s0 q` by
    (irule locals_kept_mem_tail >> qexists_tac `s` >> simp[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp q` by
    drule_then ACCEPT_TAC stmt_state_rel_allocas_below_fmp >>
  `ee with gas_obs := [] = ee` by simp[evaluation_state_component_equality] >>
  Cases_on `bd` >>
  simp[imm_target_post_def,target_ptr_ok_def,Abbr `dyn`,
       wordsTheory.word_add_n2w,AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM,
       arithmeticTheory.MULT_COMM] >>
  metis_tac[]
QED

Resume immutable_target_array_tail[out_of_range]:
  `~valid_index (ArrayTV etv bd) av i` by metis_tac[] >>
  qpat_x_assum `i = if sgn then _ else _` kall_tac >>
  `!al. av = SArrayV al ==> ?n. bd = Fixed n` by
    (rpt strip_tac >> Cases_on `bd` >> gvs[value_has_type_def]) >>
  `evaluate_subscripts (ArrayTV etv bd) (ArrayV av) [ValueSubscript (IntV i)] =
    INR (RuntimeError "evaluate_subscripts array_index")` by
    metis_tac[evaluate_array_subscript_oob] >>
  `subscripts_type itv path = SOME (ArrayTV etv bd)` by
    metis_tac[exprSimPropsTheory.mem_path_offset_sound] >>
  `!gs. bind (extend_place cx (PlaceR (ImmutablePlace src id path))
      (ValueSubscript (IntV i))) get_place (ee with gas_obs := gs) =
    (INR (Error (RuntimeError "evaluate_subscripts array_index")),ee with gas_obs := gs)` by
    (gen_tac >> Cases_on `ALOOKUP ee.immutables cx.txn.target` >> gvs[] >>
     mp_tac (Q.INST [`es` |-> `ee with gas_obs := gs`, `path` |-> `path`,
       `imms` |-> `x`, `ptv` |-> `ArrayTV etv bd`,
       `value` |-> `ArrayV av`, `sb` |-> `ValueSubscript (IntV i)`]
       immutable_target_extend) >> simp[]) >>
  irule gasOutcomeFullIntroModsTheory.gas_outcome_full_mods_intro >>
  qexistsl [`Gf`,`ee`,`[]`,`Abort Revert_abort q`,
            `INR (Error (RuntimeError "evaluate_subscripts array_index"))`,`tnf`] >>
  simp[gas_explicit_def,exit_result_def,expr_exit_def,halt_exit_def] >>
  rpt strip_tac >>
  qpat_assum `!D. gas_origin_ptr_path F _ _ _ _` (assume_tac o Q.SPEC `DF H`) >> gvs[]
QED

Finalise immutable_target_array_tail
