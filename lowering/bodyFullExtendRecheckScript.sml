Theory bodyFullExtendRecheck
Ancestors
  bodyFullAppend bodyFullExtendBounds bodyFullTargetDefs exprSimCopy
  exprLowering exprLoweringProps bodyMemoryDefs loweringPosts
  gasShadowState gasShadow fragExec fragGasOriginPtr
  typedMemoryCopy typedCopyOriginPtrBase bodyPtrDefs
  venomState venomMemDefs ptrDiscipline context compileEnv freshWrites
  bodyFullTargetRoots targetPlaceSimCasesBase augAssignLinkedLoadResources targetSubscriptMemory exprSimProps
  vyperBareGlobalName vyperStoragePlaceProvenance vyperTypeEnv vyperTypeInvariants
  vyperPlaceResultTyping vyperPlaceStatePreservation vyperValueOperation vyperArray
  valueEncoding valueEncodingProps bodyPtrBopInMemoryContents bodyFullShadowBodyInv
  stateRelProj exprSimHypsDefs vyperTyping list pair
  vyperState vyperInterpreter words arithmetic finite_map

Theorem extend_recheck_code_head:
  compile_recheck_target cenv ((bop,iop,LocCode)::rest) a = ((),sf) /\
  compile_recheck_target (gas_shadow_env sd cenv) ((bop,iop,LocCode)::rest) shadow_a =
    ((),shadow_sf) /\
  gas_shadow_state a shadow_a /\ fn_has_code a sf func /\
  fn_has_code shadow_a shadow_sf shadow_func /\
  cenv.ce_is_ctor /\ eval_operand bop s = SOME w /\ copy_old_operand a bop /\
  op_taint tn bop = {} /\ op_prov G bop = NONE /\
  w2n w+32 <= lo /\ lo <= s.vs_alloca_next /\
  mload (w2n w) s = n2w n /\ mem_word_taint tn.t_mem (w2n w) = {} /\
  (!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region s = SOME 0w /\
    copy_old_operand a region /\ op_taint tn region = {} /\ op_prov G region = NONE) /\
  (!x. iop = Var x ==> not_fresh_at a x) /\
  eval_operand iop s = SOME iw /\ op_taint tn iop = {} /\ op_prov G iop = NONE /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts /\
  local_ptrs_reserved cenv a /\ ret_pc_ok cenv a s /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x) ==>
  ?q shadow_q.
    compile_recheck_target cenv [(bop,iop,LocCode)] a = ((),q) /\
    compile_recheck_target (gas_shadow_env sd cenv) [(bop,iop,LocCode)] shadow_a =
      ((),shadow_q) /\
    compile_recheck_target cenv rest q = ((),sf) /\
    compile_recheck_target (gas_shadow_env sd cenv) rest shadow_q = ((),shadow_sf) /\
    gas_shadow_state q shadow_q /\ ci_mono a q /\ ci_mono shadow_a shadow_q /\
    fn_has_code q sf func /\ fn_has_code shadow_q shadow_sf shadow_func /\
    (if w2n iw < w2n (n2w n : bytes32) then
       ?t Gf tf.
         (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
         ~t.vs_halted /\ t.vs_current_bb = q.cs_current_bb /\
         t.vs_inst_idx = LENGTH q.cs_current_insts /\
         typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
         t.vs_alloca_next = s.vs_alloca_next /\ allocas_from lo t /\
         (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
         tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
         tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
         (!x. not_fresh_at a x ==> not_fresh_at q x /\ lookup_var x t = lookup_var x s /\
             FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
         local_ptrs_reserved cenv q /\ ret_pc_ok cenv q t /\
         (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at q x) /\
         (return_buf_frame d cenv a s ==> return_buf_frame d cenv q t) /\
         (fn_inst_ids_distinct func /\ alloca_inv s /\ alloca_history func s ==>
          alloca_history func t) /\
         (!H. stmt_state_rel H ctx func cenv cx es s ==> stmt_state_rel H ctx func cenv cx es t) /\
         (!D. ghost_inv_at D lo d cenv cx es G tn s ==> ghost_inv_at D lo d cenv cx es Gf tf t)
     else ?u Gf tf. !D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) []
                            (Abort Revert_abort u,Gf,tf))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`loc` |-> `LocCode`,`len` |-> `n2w n : bytes32`] target_recheck_head_run) >>
  impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >>
    mp_tac (Q.INST [`arg` |-> `bop`, `imm` |-> `cenv.ce_imm_alloca`]
      extend_guard_code_length) >> asm_rewrite_tac[]) >>
  disch_then ACCEPT_TAC
QED


Theorem extend_immutable_recheck_index:
  ALOOKUP ee.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables owner imms) id = SOME (itv,iv) /\
  subscripts_type itv path = SOME (ArrayTV etv bd) /\
  evaluate_subscripts itv iv path = INL (ArrayV av) /\
  value_has_type (ArrayTV etv bd) (ArrayV av) /\ 0 <= i ==>
  ?msg. recheck_target_index cx (PlaceR (ImmutablePlace owner id path)) (ValueSubscript (IntV i)) ee =
    (if Num i < array_length (ArrayTV etv bd) av
     then INL () else INR (Error (RuntimeError msg)),ee)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `bd` >> Cases_on `av` >>
  gvs[value_has_type_def, recheck_target_index_def, extend_place_def,
      place_type_value_def, read_place_def, get_immutables_def, get_address_immutables_def,
      array_length_def, evaluate_subscripts_def, array_index_sarray, array_index_dyn, oEL_THM,
      bind_def, ignore_bind_def, lift_option_type_def, lift_sum_def, return_def, raise_def] >>
  rpt (CASE_TAC >> gvs[bind_def, ignore_bind_def, lift_sum_def, return_def, raise_def])
QED

Theorem extend_immutable_recheck_path:
  !path tv.
    (!p v q. path = p ++ ValueSubscript v::q ==>
      MEM (PlaceR (ImmutablePlace owner id p),ValueSubscript v) pre) /\
    recheck_target_indices cx pre ee = (INL (),ee) /\
    ALOOKUP ee.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables owner imms) id = SOME (itv,iv) /\
    value_has_type itv iv /\ well_formed_type_value itv /\
    subscripts_type itv path = SOME tv ==>
    ?v. evaluate_subscripts itv iv path = INL v
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp[evaluate_subscripts_def] >>
  rewrite_tac[SNOC_APPEND] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `subscripts_type itv (path ++ [sb]) = SOME tv` >>
  `?ptv. subscripts_type itv path = SOME ptv /\ subscript_type ptv sb = SOME tv` by
    (qpat_x_assum `subscripts_type _ (_ ++ [_]) = SOME _` mp_tac >>
     simp[subscripts_type_append, subscripts_type_def, AllCaseEqs()]) >>
  `?v. evaluate_subscripts itv iv path = INL v` by
    (first_x_assum irule >> simp[] >> metis_tac[APPEND_ASSOC, APPEND]) >>
  Cases_on `sb`
  >- (rename1 `subscript_type ptv (ValueSubscript i) = SOME tv` >>
      `MEM (PlaceR (ImmutablePlace owner id path),ValueSubscript i) pre` by metis_tac[] >>
      drule_all_then mp_tac append_recheck_prefix_member >>
      simp[recheck_target_index_def] >>
      Cases_on `evaluate_subscripts ptv v [ValueSubscript i]` >>
      simp[extend_place_def, place_type_value_def, read_place_def,
           get_immutables_def, get_address_immutables_def, bind_def, ignore_bind_def,
           lift_option_type_def, lift_sum_def, return_def, raise_def] >>
      metis_tac[evaluate_subscripts_append]) >>
  `value_has_type ptv v` by metis_tac[evaluate_subscripts_type] >>
  drule_all_then strip_assume_tac evaluate_subscripts_attribute_ready >>
  metis_tac[evaluate_subscripts_append]
QED

Theorem extend_immutable_array_view:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env ee /\
  cenv.ce_is_ctor /\ dead_lo_ok H D lo cenv cx /\
  stmt_state_rel H ctx func cenv cx ee s /\ ghost_inv_at D lo d cenv cx ee G tn s /\
  FLOOKUP cenv.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ALOOKUP ee.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables owner imms) id = SOME (itv,iv) /\
  mem_path_offset itv path = SOME (k,ArrayTV etv (Dynamic cap)) /\
  evaluate_subscripts itv iv path = INL v ==>
  ?xs. v = ArrayV (DynArrayV xs) /\
    value_has_type (ArrayTV etv (Dynamic cap)) v /\
    off+k+type_memory_size (ArrayTV etv (Dynamic cap)) <= lo /\
    w2n (n2w (off+k) : bytes32) = off+k /\
    mload (off+k) s = n2w (LENGTH xs) /\ mem_word_taint tn.t_mem (off+k) = {} /\
    (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      val_in_memory (ArrayTV etv (Dynamic cap)) v (off+k) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `state_well_typed ee` by fs[expr_sim_inv_mods_def] >>
  drule_all_then strip_assume_tac state_well_typed_immutables_ALOOKUP >>
  drule_all_then strip_assume_tac imms_well_typed_get_source_immutables >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  `value_has_type (ArrayTV etv (Dynamic cap)) v` by
    (drule_all evaluate_subscripts_type >> simp[]) >>
  `?xs. v = ArrayV (DynArrayV xs)` by
    (Cases_on `v` >> gvs[value_has_type_def] >> rename1 `ArrayV av` >>
     Cases_on `av` >> gvs[value_has_type_def]) >>
  drule_all_then strip_assume_tac augassign_immutable_root_frame_mods >>
  `off+k < dimword (:256)` by
    (drule_then assume_tac stmt_state_rel_alloca_room >> drule alloca_room_next_lt >>
     fs[ghost_inv_at_def] >> decide_tac) >>
  `!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      val_in_memory (ArrayTV etv (Dynamic cap)) v (off+k) m` by
    (rpt strip_tac >> irule mem_path_offset_current_value >>
     qexistsl_tac [`iv`,`path`,`itv`] >> simp[]) >>
  `val_in_memory (ArrayTV etv (Dynamic cap)) v (off+k) s.vs_memory` by
    simp[mem_agree_outside_def] >>
  `mload (off+k) s = n2w (LENGTH xs)` by
    (qpat_assum `v = ArrayV (DynArrayV xs)` (fn eq =>
       qpat_assum `val_in_memory (ArrayTV _ (Dynamic _)) v (off+k) s.vs_memory`
         (ACCEPT_TAC o CONJUNCT1 o PURE_REWRITE_RULE [eq,val_in_memory_dynarray,mem_word_at_eq_mload]))) >>
  `mem_word_taint tn.t_mem (off+k) = {}` by
    (qpat_assum `v = ArrayV (DynArrayV xs)` (fn eq =>
       qpat_assum `!m. _ ==> val_in_memory (ArrayTV _ (Dynamic _)) v (off+k) m`
         (ACCEPT_TAC o MATCH_MP
           (Q.SPECL [`etv`,`cap`,`xs`,`off+k`,`s.vs_memory`,`tn`] dynarray_memory_header_clean)
           o PURE_REWRITE_RULE [eq]))) >>
  qexists_tac `xs` >> simp[w2n_n2w]
QED

(* Each value selector is guarded at the path reached by earlier selectors. *)
Theorem extend_immutable_reference_order:
  !bt st owner id path sites mid.
    eval_target_reference cx bt st =
      (INL (PlaceR (ImmutablePlace owner id path),sites),mid) ==>
    (!p v rest. path = p ++ ValueSubscript v::rest ==>
       MEM (PlaceR (ImmutablePlace owner id p),ValueSubscript v) sites) /\
    (!pre pv sel rest. sites = pre ++ (pv,sel)::rest ==>
       ?p tail. pv = PlaceR (ImmutablePlace owner id p) /\
         path = p ++ sel::tail /\
         !q v qs. p = q ++ ValueSubscript v::qs ==>
           MEM (PlaceR (ImmutablePlace owner id q),ValueSubscript v) pre)
Proof
  ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  rpt conj_tac
  >- simp[evaluate_def, bind_def, ignore_bind_def, get_scopes_def,
          type_check_def, assert_def, return_def, raise_def, AllCaseEqs()]
  >- (gen_tac >> PairCases_on `nsid` >>
      simp[evaluate_def, bind_def, return_def, AllCaseEqs()] >>
      rpt strip_tac >> drule_then strip_assume_tac lookup_global_immutable_root >> gvs[APPEND_eq_NIL])
  >- suspend "subscript"
  >> suspend "attribute"
QED

Resume extend_immutable_reference_order[subscript]:
  rpt gen_tac >> strip_tac >>
  simp[Once evaluate_def, bind_def, UNCURRY, return_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> Cases_on `x` >> gvs[] >>
  drule_then strip_assume_tac extend_place_immutable_root >> gvs[] >>
  qpat_x_assum `!st owner id path sites mid. _` (drule_then strip_assume_tac) >>
  rename1 `extend_place _ _ (ValueSubscript ix) _ = _` >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `_ ++ [_] = _ ++ [ValueSubscript _] ++ _` mp_tac >>
      rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
      disch_then (strip_assume_tac o MATCH_MP append_recheck_snoc_split) >>
      gvs[MEM_APPEND] >> disj1_tac >>
      qpat_assum `!a v rest. _ ==> MEM _ r` (drule_then ACCEPT_TAC)) >>
  rpt strip_tac >>
  qpat_x_assum `_ ++ [_] = _ ++ [_] ++ _` mp_tac >>
  rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  disch_tac >> drule_then strip_assume_tac append_recheck_snoc_split >> gvs[]
  >- (qpat_assum `!pre' pv' sel' rest'. _ ==> ?p tail. _`
        (qspecl_then [`pre'`,`pv`,`sel`,`tail`]
          (qx_choosel_then [`prefix`,`path_tail`] strip_assume_tac
           o (fn th => MATCH_MP th (REFL (lhs (fst (dest_imp (concl th)))))))) >>
      qexistsl_tac [`prefix`,`path_tail ++ [ValueSubscript ix]`] >> simp[APPEND_ASSOC]) >>
  qexistsl_tac [`pre`,`[]`] >> simp[]
QED

Resume extend_immutable_reference_order[attribute]:
  rpt gen_tac >> strip_tac >>
  simp[Once evaluate_def, bind_def, UNCURRY, return_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> Cases_on `x` >> gvs[] >>
  drule_then strip_assume_tac extend_place_immutable_root >> gvs[] >>
  qpat_x_assum `!st owner id path sites mid. _` (drule_then strip_assume_tac) >>
  rename1 `extend_place _ _ (AttrSubscript fld) _ = _` >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `_ ++ [_] = _ ++ [ValueSubscript _] ++ _` mp_tac >>
      rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
      disch_then (strip_assume_tac o MATCH_MP append_recheck_snoc_split) >>
      gvs[] >>
      qpat_assum `!a v rest. _ ==> MEM _ r` (drule_then ACCEPT_TAC)) >>
  rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  qexistsl_tac [`p`,`tail ++ [AttrSubscript fld]`] >> simp[APPEND_ASSOC]
QED

Finalise extend_immutable_reference_order
