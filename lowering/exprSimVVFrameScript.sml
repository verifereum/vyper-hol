(* Value judgments across variable-only target state updates. *)
Theory exprSimVVFrame
Ancestors
  context
  exprLowering
  exprSimProps exprSimDefs loweringPosts freshWrites exprLoweringProps
  compileEnv loweringStateRelDefs venomState venomExecSemantics valueEncoding
  vyperState vyperValue valueEncodingProofs words list finite_map pred_set
  vyperEvalPreservesScopes vyperEvalScopesProgress vyperSubscriptOverlap allocLimits

(* The semantic witness and horizon-dependent facts can come from
   different instances of the same value post. *)
Theorem vv_post_change_horizon:
  vv_post H0 ctx func cenv cx e es sa sv s0 ee tv vv s /\
  vv_post H ctx func cenv cx e es sa sv s0 ee tv' vv s ==>
  vv_post H ctx func cenv cx e es sa sv s0 ee tv vv s
Proof
  rewrite_tac[vv_post_def] >> strip_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem vv_detached_local_inst_idx[simp]:
  vv_detached_local cenv cx ty es v vv (s with vs_inst_idx := n) <=>
  vv_detached_local cenv cx ty es v vv s
Proof
  `!op. eval_operand op (s with vs_inst_idx := n) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  simp[vv_detached_local_def, local_region_def, lookup_var_def]
QED

Theorem vv_detached_local_read_buffer:
  vv_detached_local cenv cx ty es v (LocatedValue ann p) s ==>
  ?id b sz w rt.
    local_region cenv es.scopes s id b sz /\
    eval_operand p.ptr_operand s = SOME w /\
    evaluate_type (get_tenv cx) ty = SOME rt /\
    b <= w2n w /\ w2n w + type_memory_size rt <= b + sz /\
    val_wf rt v /\ val_in_memory rt v (w2n w) s.vs_memory
Proof
  rw[vv_detached_local_def, snapshot_in_def] >>
  gvs[] >> qexistsl_tac [`id`, `b`, `sz`] >> simp[] >> decide_tac
QED

Theorem vv_detached_local_frame:
  vv_detached_local cenv cx ty es v (LocatedValue ann p) s /\
  locals_kept cenv es es' s u /\
  (!id b sz. local_region cenv es.scopes s id b sz ==>
             local_region cenv es'.scopes u id b sz) /\
  p'.ptr_location = LocMemory /\
  eval_operand p.ptr_operand s = eval_operand p'.ptr_operand u ==>
  vv_detached_local cenv cx ty es' v (LocatedValue ann' p') u
Proof
  simp[vv_detached_local_def, snapshot_in_def] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `locals_kept _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [locals_kept_def]) >>
  `?entry'. lookup_scopes id es'.scopes = SOME entry'` by
    (Cases_on `lookup_scopes id es'.scopes` >> simp[] >>
     metis_tac[lookup_scopes_none_map_fdom, optionTheory.NOT_SOME_NONE]) >>
  `entry'.type = entry.type /\
   ?err'. evaluate_subscripts entry'.type entry'.value path = INR err'` by
    (qpat_x_assum `scopes_progress _ _` (mp_tac o REWRITE_RULE [scopes_progress_def]) >>
     disch_then (qspecl_then [`id`, `entry`, `entry'`] mp_tac) >>
     simp[] >> strip_tac >> gvs[] >>
     gvs[PSUBSET_DEF, SUBSET_DEF] >>
     Cases_on `evaluate_subscripts entry'.type entry'.value path` >> gvs[] >>
     first_x_assum (qspec_then `path` mp_tac) >> simp[]) >>
  qpat_x_assum `!id b sz entry path err k rt. _ ==> _` drule_all >> strip_tac >>
  qexistsl_tac [`id`, `entry'`, `path`, `err'`, `k`, `b`, `sz`] >>
  simp[] >> irule (cj 1 val_in_memory_mem_agree_proof) >> simp[] >>
  qexists_tac `s.vs_memory` >> simp[]
QED

Theorem vv_widened_local_frame:
  vv_widened_local cenv cx e ty es v (LocatedValue ann p) s /\
  locals_kept cenv es es s u /\
  (!id b sz. local_region cenv es.scopes s id b sz ==>
             local_region cenv es.scopes u id b sz) /\
  p'.ptr_location = LocMemory /\
  eval_operand p.ptr_operand s = eval_operand p'.ptr_operand u ==>
  vv_widened_local cenv cx e ty es v (LocatedValue ann' p') u
Proof
  simp[vv_widened_local_def] >> strip_tac >> gvs[] >>
  qexistsl_tac [`id`, `entry`, `path`, `k`, `src`, `b`, `sz`] >>
  simp[] >>
  `mem_bytes_at b sz u.vs_memory = mem_bytes_at b sz s.vs_memory` by
    (fs[locals_kept_def] >>
     qpat_assum `!n b sz. local_region _ _ _ _ _ _ ==> mem_bytes_at b sz _ = _`
       (drule_then ACCEPT_TAC)) >>
  metis_tac[snapshot_in_mem_agree]
QED

Theorem vv_widened_local_unwritten_frame:
  vv_widened_local cenv cx e ty es v (LocatedValue ann p) s /\
  locals_kept cenv es es' s u /\
  (!id. MEM (ReadAcc (LocalRef id)) (widened_ifexp_base_accesses accesses_expr e) ==>
        lookup_scopes id es'.scopes = lookup_scopes id es.scopes) /\
  (!id b sz. local_region cenv es.scopes s id b sz ==>
             local_region cenv es'.scopes u id b sz) /\
  p'.ptr_location = LocMemory /\
  eval_operand p.ptr_operand s = eval_operand p'.ptr_operand u ==>
  vv_widened_local cenv cx e ty es' v (LocatedValue ann' p') u
Proof
  simp[vv_widened_local_def] >> strip_tac >> gvs[] >>
  qpat_x_assum `locals_kept _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [locals_kept_def])
  >- (qexistsl_tac [`id`, `entry`, `path`, `k`, `src`, `b`, `sz`] >>
      qpat_assum `!id. MEM (ReadAcc (LocalRef id)) _ ==> _` drule >> simp[]) >>
  `?entry'. lookup_scopes id es'.scopes = SOME entry'` by
    (Cases_on `lookup_scopes id es'.scopes` >> simp[] >>
     metis_tac[lookup_scopes_none_map_fdom, optionTheory.NOT_SOME_NONE]) >>
  `entry'.type = entry.type /\
    ?err'. evaluate_subscripts entry'.type entry'.value path = INR err'` by
    (qpat_x_assum `scopes_progress _ _` (mp_tac o REWRITE_RULE [scopes_progress_def]) >>
     disch_then (qspecl_then [`id`, `entry`, `entry'`] mp_tac) >>
     simp[] >> strip_tac >> gvs[] >>
     gvs[PSUBSET_DEF, SUBSET_DEF] >>
     Cases_on `evaluate_subscripts entry'.type entry'.value path` >> gvs[] >>
     first_x_assum (qspec_then `path` mp_tac) >> simp[]) >>
  qpat_x_assum `!id b sz entry path err k rt. _ ==> _` drule_all >> strip_tac >>
  qexistsl_tac [`id`, `entry'`, `path`, `k`, `src`, `b`, `sz`] >> simp[] >>
  fs[snapshot_in_def] >>
  irule (cj 1 val_in_memory_mem_agree_proof) >> simp[] >>
  qexists_tac `s.vs_memory` >> simp[]
QED

Theorem storage_holds_inst_idx[local]:
  storage_holds cx tr t tv w es (s with vs_inst_idx := n) <=>
  storage_holds cx tr t tv w es s
Proof
  simp[storage_holds_def, venomStateTheory.contract_storage_def,
       venomStateTheory.contract_transient_def]
QED

Theorem vv_post_inst_idx[simp]:
  vv_post H ctx func cenv cx e es sa sb s0 es' tv vv (s with vs_inst_idx := n) <=>
  vv_post H ctx func cenv cx e es sa sb s0 es' tv vv s
Proof
  Cases_on `vv` >>
  simp[vv_post_def, stmt_state_rel_inst_idx, vv_holds_def, vv_at_def, vv_own_def,
       expr_val_rel_def, expr_val_at_def, expr_val_own_def, lookup_var_def, local_region_def,
       storage_holds_inst_idx, immutable_holds_def]
QED

(* Only the guarded definedness check in vv_at depends on ptr_refs. *)
Theorem vv_post_erase_refs:
  vv_post H ctx func cenv cx e es sa sb s0 es' tv (LocatedValue ty p) s <=>
  vv_post H ctx func cenv cx e es sa sb s0 es' tv
    (LocatedValue ty (p with ptr_refs := [])) s /\
  (p.ptr_location = LocMemory ==> EVERY (\op. IS_SOME (eval_operand op s)) p.ptr_refs)
Proof
  simp[vv_post_def, vv_holds_def, vv_at_def, vv_own_def, vv_place_ptr_def,
       AC CONJ_ASSOC CONJ_COMM]
QED

Theorem vv_post_memory_refs_defined:
  vv_post H ctx func cenv cx e es sa sb s0 ee tv vv s ==>
  EVERY (\r. IS_SOME (eval_operand r s)) (memory_refs vv)
Proof
  Cases_on `vv` >> simp[vv_post_def, vv_at_def, memory_refs_def,
                        vv_location_def, vv_refs_def] >>
  rw[]
QED

Theorem vv_post_mk_ptr_refs:
  (loc = LocMemory ==> EVERY (\op. IS_SOME (eval_operand op s)) refs) /\
  vv_post H ctx func cenv cx e es sa sb s0 es' tv
    (LocatedValue ty (mk_ptr dest loc)) s ==>
  vv_post H ctx func cenv cx e es sa sb s0 es' tv
    (LocatedValue ty ((mk_ptr dest loc) with ptr_refs := refs)) s
Proof
  strip_tac >> once_rewrite_tac[vv_post_erase_refs] >>
  gvs[mk_ptr_def]
QED

Theorem literal_operand_frame:
  !op sa s t.
    (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!x. op = Var x ==> not_fresh_at sa x) ==>
    eval_operand op t = eval_operand op s
Proof
  rpt strip_tac >>
  `t.vs_labels = s.vs_labels` by
    (qpat_x_assum `_ with <|vs_vars := _; vs_memory := _|> = _`
       (mp_tac o AP_TERM ``\z. z.vs_labels``) >> simp[]) >>
  Cases_on `op` >> simp[eval_operand_def]
QED

Theorem vv_holds_vars_frame:
  vv_holds cenv cx ty tv vv es s /\ t.vs_memory = s.vs_memory /\
  contract_storage t = contract_storage s /\
  contract_transient t = contract_transient s /\
  (!op. cenv.ce_is_ctor /\ cenv.ce_imm_alloca = SOME op ==>
        eval_operand op t = eval_operand op s) /\
  eval_operand (vv_operand vv) t = eval_operand (vv_operand vv) s ==>
  vv_holds cenv cx ty tv vv es t
Proof
  Cases_on `vv` >>
  simp[vv_holds_def, vv_operand_def, expr_val_rel_def, storage_holds_def] >>
  rpt strip_tac >> gvs[] >> BasicProvers.every_case_tac >> gvs[] >>
  Cases_on `cenv.ce_is_ctor` >> Cases_on `cenv.ce_imm_alloca` >>
  fs[immutable_holds_def] >>
  qexistsl_tac [`src`, `name`, `off`, `itv`, `iv`, `k`] >> gvs[WORD_ADD_0]
QED

Theorem vv_holds_read_frame:
  vv_holds cenv cx ty tv vv es s /\
  contract_storage u = contract_storage s /\
  contract_transient u = contract_transient s /\
  eval_operand (vv_operand vv) u = eval_operand (vv_operand vv) s /\
  (vv_location vv = NONE \/ vv_location vv = SOME LocMemory ==>
   u.vs_memory = s.vs_memory) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   (!op. cenv.ce_imm_alloca = SOME op ==>
      eval_operand op u = eval_operand op s) /\
   (!base w tvt v.
     (case cenv.ce_imm_alloca of NONE => SOME 0w | SOME op => eval_operand op s) = SOME base /\
     eval_operand (vv_operand vv) s = SOME w /\
     evaluate_type (get_tenv cx) ty = SOME tvt /\
     read_result cx tv es = (INL v,es) /\
     val_in_memory tvt v (w2n (base + w)) s.vs_memory ==>
     val_in_memory tvt v (w2n (base + w)) u.vs_memory)) ==>
  vv_holds cenv cx ty tv vv es u
Proof
  Cases_on `vv` >>
  simp[vv_holds_def, vv_operand_def, vv_location_def, expr_val_rel_def] >>
  rpt strip_tac >> gvs[storage_holds_def] >>
  rename1 `p.ptr_location` >>
  Cases_on `p.ptr_location` >> gvs[storage_holds_def] >>
  qpat_x_assum `immutable_holds _ _ _ _ _ _ _` mp_tac >>
  simp[immutable_holds_def] >>
  rpt strip_tac >> qexistsl_tac [`src`,`name`,`off`,`itv`,`iv`,`k`] >>
  simp[] >>
  Cases_on `cenv.ce_imm_alloca` >> gvs[] >> metis_tac[]
QED

Theorem vv_at_alloc_mono_frame:
  vv_at cenv cx ty sa sm es tv vv s /\
  (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
    FLOOKUP t.vs_allocas aid = SOME entry) /\
  eval_operand (vv_operand vv) t = eval_operand (vv_operand vv) s /\
  EVERY (\op. eval_operand op t = eval_operand op s) (vv_refs vv) /\
  (!n b sz. local_region cenv es.scopes t n b sz <=>
            local_region cenv es.scopes s n b sz) /\
  sm.cs_next_id <= sn.cs_next_id ==>
  vv_at cenv cx ty sa sn es tv vv t
Proof
  Cases_on `vv` >>
  simp[vv_at_def, vv_operand_def, vv_refs_def, expr_val_at_def] >>
  rpt strip_tac >> gvs[]
  >~ [`EVERY (\op. IS_SOME (eval_operand op t)) _`]
  >- (fs[EVERY_MEM] >> metis_tac[])
  >>~- ([`FLOOKUP s.vs_allocas aid = SOME (b,sz)`],
        disj1_tac >> qexistsl [`aid`, `b`, `sz`] >> simp[] >>
        metis_tac[]) >>
  metis_tac[]
QED

Theorem vv_at_vars_frame:
  vv_at cenv cx ty sa sm es tv vv s /\
  t.vs_allocas = s.vs_allocas /\
  eval_operand (vv_operand vv) t = eval_operand (vv_operand vv) s /\
  EVERY (\op. eval_operand op t = eval_operand op s) (vv_refs vv) /\
  (!n b sz. local_region cenv es.scopes s n b sz ==>
    local_region cenv es.scopes t n b sz) /\
  (!n b sz. local_region cenv es.scopes t n b sz ==>
    local_region cenv es.scopes s n b sz) /\
  sm.cs_next_id <= sn.cs_next_id ==>
  vv_at cenv cx ty sa sn es tv vv t
Proof
  strip_tac >> irule vv_at_alloc_mono_frame >> qexistsl_tac [`s`, `sm`] >>
  simp[] >> metis_tac[]
QED

Theorem vv_own_vars_frame:
  vv_own cenv cx ty sa sm es tv vv s /\
  t.vs_allocas = s.vs_allocas /\
  eval_operand (vv_operand vv) t = eval_operand (vv_operand vv) s /\
  (!n b sz. local_region cenv es.scopes t n b sz ==>
    local_region cenv es.scopes s n b sz) /\
  sm.cs_next_id <= sn.cs_next_id ==>
  vv_own cenv cx ty sa sn es tv vv t
Proof
  Cases_on `vv` >>
  simp[vv_own_def, vv_operand_def, expr_val_own_def] >>
  rpt strip_tac >> gvs[]
  >>~- ([`FLOOKUP s.vs_allocas aid = SOME (b,sz)`],
        disj1_tac >> qexistsl [`aid`, `b`, `sz`] >> simp[] >>
        rpt strip_tac >>
        `local_region cenv es.scopes s n lb lsz` by metis_tac[] >>
        qpat_x_assum `!n lb lsz. local_region _ _ s _ _ _ ==> b + sz <= lb \/ _` drule >> simp[])
  >> metis_tac[]
QED

(* A projection contained in an owned interval keeps the same allocation. *)
Theorem vv_own_memory_slice:
 !ce cx sty cty sa sb es raw child ann op dst s sv cv stv ctv w dw k.
  vv_own ce cx sty sa sb es raw (LocatedValue ann (mk_ptr op LocMemory)) s /\
  read_result cx raw es = (INL sv,es) /\
  read_result cx child es = (INL cv,es) /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) cty = SOME ctv /\
  eval_operand op s = SOME w /\ eval_operand dst s = SOME dw /\
  w2n dw = w2n w + k /\
  k + val_footprint ctv cv <= val_footprint stv sv ==>
  vv_own ce cx cty sa sb es child (LocatedValue cty (mk_ptr dst LocMemory)) s
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `vv_own _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[vv_own_def, mk_ptr_def] >> strip_tac
  >~ [`FLOOKUP s.vs_allocas aid = SOME (b,sz)`]
  >- (disj1_tac >> qexistsl_tac [`aid`, `b`, `sz`] >>
      simp[] >> first_assum ACCEPT_TAC) >>
  disj2_tac >> decide_tac
QED

Theorem vv_post_vars_frame:
  vv_post H ctx func cenv cx e es sa sm s0 es' tv vv s /\
  (t with vs_vars := s.vs_vars) = s /\
  eval_operand (vv_operand vv) t = eval_operand (vv_operand vv) s /\
  EVERY (\op. eval_operand op t = eval_operand op s) (vv_refs vv) /\
  (!x w. not_fresh_at sa x /\ lookup_var x s = SOME w ==>
    lookup_var x t = SOME w) /\
  local_ptrs_reserved cenv sa /\ sm.cs_next_id <= sn.cs_next_id /\
  stmt_state_rel H ctx func cenv cx es' t ==>
  vv_post H ctx func cenv cx e es sa sn s0 es' tv vv t
Proof
  strip_tac >>
  `t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas` by
    (qpat_x_assum `t with vs_vars := _ = s`
      (mp_tac o AP_TERM ``\z. (z.vs_memory,z.vs_allocas)``) >> simp[]) >>
  `contract_storage t = contract_storage s /\
   contract_transient t = contract_transient s` by
    (qpat_x_assum `t with vs_vars := _ = s` (SUBST1_TAC o SYM) >>
     simp[contract_storage_def, contract_transient_def]) >>
  qpat_x_assum `vv_post H ctx _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
  `!op. cenv.ce_is_ctor /\ cenv.ce_imm_alloca = SOME op ==>
        eval_operand op t = eval_operand op s` by
    (imp_res_tac stateRelProjTheory.stmt_state_rel_immutable_base_zero >>
     fs[immutable_base_zero_def]) >>
  `vv_holds cenv cx (post_value_type cenv e) tv vv es' t` by
    (drule_all vv_holds_vars_frame >> simp[]) >>
  `vv_at cenv cx (post_value_type cenv e) sa sn es' tv vv t` by
    (irule vv_at_vars_frame >> qexistsl_tac [`s`, `sm`] >>
     simp[] >> conj_tac
     >- (rpt strip_tac >> irule local_region_frame_fwd >>
         qexistsl_tac [`s`, `sa`, `es'.scopes`] >> asm_rewrite_tac[]) >>
     rpt strip_tac >> irule local_region_frame >> conj_tac
     >- (qexists_tac `func` >> gvs[stmt_state_rel_def, state_rel_def]) >>
     qexistsl_tac [`sa`, `es'.scopes`, `t`] >> asm_rewrite_tac[]) >>
  `post_value_type cenv e <> expr_type e ==>
   vv_own cenv cx (post_value_type cenv e) sa sn es' tv vv t` by
    (strip_tac >> irule vv_own_vars_frame >> qexistsl_tac [`s`, `sm`] >>
     simp[] >> rpt strip_tac >> irule local_region_frame >> conj_tac
     >- (qexists_tac `func` >> gvs[stmt_state_rel_def, state_rel_def]) >>
     qexistsl_tac [`sa`, `es'.scopes`, `t`] >> asm_rewrite_tac[]) >>
  `locals_kept cenv es es' s0 t` by
    (irule locals_kept_mem_tail >> qexists_tac `s` >> asm_rewrite_tac[]) >>
  `pure_frame cenv func es sa s0 t <=> pure_frame cenv func es sa s0 s` by
    (irule pure_frame_state_cong >> conj_tac >> first_assum ACCEPT_TAC) >>
  `vv_storage_live H cx vv es' s ==> vv_storage_live H cx vv es' t` by
    (Cases_on `vv` >> fs[contextTheory.vv_operand_def]) >>
  `vv_place_ptr cenv cx es' t tv vv` by
    (irule vv_place_ptr_vars_frame >> qexists_tac `s` >> simp[] >>
     fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  pure_rewrite_tac[vv_post_def] >> asm_rewrite_tac[] >>
  rpt strip_tac
  >~ [`vv_storage_live H _ _ _ t`]
  >- (qpat_x_assum `vv_storage_live H _ _ _ s ==> _` irule >>
      qpat_x_assum `~expr_has_effect e ==> vv_storage_live H _ _ _ _` irule >>
      first_assum ACCEPT_TAC) >>
  qpat_x_assum `!x w. not_fresh_at sa x /\ lookup_var x s = SOME w ==> _` irule >>
  qpat_x_assum `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> _`
    (irule_at Any) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem vv_post_update_var:
  vv_post H ctx func cenv cx e es sa sm s0 es' tv vv s /\
  local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sm.cs_next_var /\
  sm.cs_next_id <= sn.cs_next_id /\ ~not_fresh_at sm x /\
  (!z. vv_operand vv = Var z ==> not_fresh_at sm z) /\
  EVERY (\op. eval_operand op (update_var x w s) = eval_operand op s) (vv_refs vv) ==>
  vv_post H ctx func cenv cx e es sa sn s0 es' tv vv (update_var x w s)
Proof
  strip_tac >>
  `!z. not_fresh_at sm z ==> z <> x` by metis_tac[] >>
  `!z. not_fresh_at sa z ==> z <> x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `eval_operand (vv_operand vv) (update_var x w s) =
   eval_operand (vv_operand vv) s` by
    (irule literal_operand_frame >>
     reverse conj_tac >- simp[update_var_def] >>
     qexists_tac `sm` >>
     simp[update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `stmt_state_rel H ctx func cenv cx es' (update_var x w s)` by
    (irule exprLoweringPropsTheory.stmt_state_rel_update_var >>
     gvs[vv_post_def, not_local_ptr_def, local_ptrs_reserved_def] >>
     metis_tac[]) >>
  irule vv_post_vars_frame >> asm_rewrite_tac[] >>
  qexistsl_tac [`s`, `sm`] >>
  simp[update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem eval_operand_defined_update_var:
  IS_SOME (eval_operand op s) ==>
  IS_SOME (eval_operand op (update_var x v s))
Proof
  Cases_on `op` >>
  simp[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >> rw[]
QED

Theorem vv_post_fresh_var_update:
  vv_post H ctx func cenv cx e es sa sm s0 es' tv vv s /\
  local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sm.cs_next_var /\
  sm.cs_next_id <= sn.cs_next_id /\ ~not_fresh_at sm x /\
  (!z. vv_operand vv = Var z ==> not_fresh_at sm z) ==>
  vv_post H ctx func cenv cx e es sa sn s0 es' tv vv (update_var x w s)
Proof
  strip_tac >> Cases_on `vv`
  >- (irule vv_post_update_var >> simp[vv_refs_def] >> qexists_tac `sm` >> simp[]) >>
  qhdtm_x_assum `vv_post`
    (strip_assume_tac o ONCE_REWRITE_RULE [vv_post_erase_refs]) >>
  once_rewrite_tac[vv_post_erase_refs] >> reverse conj_tac
  >- (simp[EVERY_MEM] >> rpt strip_tac >> irule eval_operand_defined_update_var >>
      fs[EVERY_MEM]) >>
  irule vv_post_update_var >> simp[vv_refs_def, vv_operand_def] >>
  qexists_tac `sm` >> fs[vv_operand_def]
QED

Theorem vv_own_alloc_mono_frame:
  vv_own cenv cx ty sa sm es tv vv s /\
  (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
    FLOOKUP t.vs_allocas aid = SOME entry) /\
  eval_operand (vv_operand vv) t = eval_operand (vv_operand vv) s /\
  (!n b sz. local_region cenv es.scopes t n b sz <=>
            local_region cenv es.scopes s n b sz) /\
  sm.cs_next_id <= sn.cs_next_id ==>
  vv_own cenv cx ty sa sn es tv vv t
Proof
  Cases_on `vv` >>
  simp[vv_own_def, vv_operand_def, expr_val_own_def] >>
  rpt strip_tac >> gvs[]
  >>~- ([`FLOOKUP s.vs_allocas aid = SOME (b,sz)`],
        disj1_tac >> qexistsl [`aid`, `b`, `sz`] >> simp[] >>
        metis_tac[]) >>
  metis_tac[]
QED

Theorem vv_post_after_read:
  vv_post H ctx func cenv cx e es sa sm s0 ee tv vv s /\
  expr_post H ctx func cenv cx e es sa sc s0 ee v op u /\
  vv_holds cenv cx (post_value_type cenv e) tv vv ee u /\
  eval_operand (vv_operand vv) u = eval_operand (vv_operand vv) s /\
  EVERY (\op. eval_operand op u = eval_operand op s) (vv_refs vv) /\
  (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
    FLOOKUP u.vs_allocas aid = SOME entry) /\
  (!n b sz. local_region cenv ee.scopes u n b sz <=>
            local_region cenv ee.scopes s n b sz) /\
  (!id q sz w. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var q) sz) /\
    lookup_var q s = SOME w ==> lookup_var q u = SOME w) ==>
  vv_post H ctx func cenv cx e es sa sm s0 ee tv vv u
Proof
  strip_tac >>
  qpat_x_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
  qpat_x_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  simp[vv_post_def] >> rpt conj_tac
  >- (irule vv_at_alloc_mono_frame >> qexistsl_tac [`s`,`sm`] >> simp[])
  >- (irule vv_place_ptr_vars_frame >> qexists_tac `s` >> simp[] >>
      first_assum ACCEPT_TAC)
  >- (strip_tac >> irule vv_own_alloc_mono_frame >>
      qexistsl_tac [`s`,`sm`] >> simp[])
  >- (strip_tac >> Cases_on `vv` >> gvs[vv_operand_def]) >>
  rpt strip_tac >> res_tac
QED

Theorem vv_post_alloc_mono_frame:
  vv_post H ctx func ce cx e es sa sm s0 ee tv vv s /\
  stmt_state_rel H ctx func ce cx ee u /\
  u.vs_memory = s.vs_memory /\
  contract_storage u = contract_storage s /\
  contract_transient u = contract_transient s /\
  eval_operand (vv_operand vv) u = eval_operand (vv_operand vv) s /\
  EVERY (\op. eval_operand op u = eval_operand op s) (vv_refs vv) /\
  (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s) /\
  (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
    FLOOKUP u.vs_allocas aid = SOME entry) /\
  (!n b sz. local_region ce ee.scopes u n b sz <=>
            local_region ce ee.scopes s n b sz) /\
  sm.cs_next_id <= sn.cs_next_id /\
  (!id q sz w. FLOOKUP ce.ce_vars id = SOME (PtrVar (Var q) sz) /\
    lookup_var q s = SOME w ==> lookup_var q u = SOME w) ==>
  vv_post H ctx func ce cx e es sa sn s0 ee tv vv u
Proof
  strip_tac >>
  qpat_x_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
  `vv_holds ce cx (post_value_type ce e) tv vv ee u` by
    (irule vv_holds_vars_frame >> goal_assum (drule_at Any) >> simp[] >>
     qpat_assum `stmt_state_rel H ctx func ce cx ee s`
       (assume_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_immutable_base_zero) >>
     qpat_assum `stmt_state_rel H ctx func ce cx ee u`
       (assume_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_immutable_base_zero) >>
     fs[immutable_base_zero_def]) >>
  `vv_at ce cx (post_value_type ce e) sa sn ee tv vv u` by
    (irule vv_at_alloc_mono_frame >> qexistsl [`s`, `sm`] >> simp[]) >>
  `post_value_type ce e <> expr_type e ==>
    vv_own ce cx (post_value_type ce e) sa sn ee tv vv u` by
    (strip_tac >> irule vv_own_alloc_mono_frame >>
     qexistsl [`s`, `sm`] >> simp[]) >>
  `locals_kept ce es ee s0 u` by
    (irule locals_kept_mem_tail >> goal_assum (drule_at Any) >> simp[]) >>
  `vv_storage_live H cx vv ee s ==> vv_storage_live H cx vv ee u` by
    (Cases_on `vv` >> fs[contextTheory.vv_operand_def]) >>
  `~expr_has_effect e ==> pure_frame ce func es sa s0 u` by
    (strip_tac >> irule pure_frame_mem_tail >> qexists_tac `s` >> simp[]) >>
  `vv_place_ptr ce cx ee u tv vv` by
    (irule vv_place_ptr_vars_frame >> qexists_tac `s` >> simp[] >>
     first_assum ACCEPT_TAC) >>
  simp[vv_post_def] >> rpt strip_tac >> metis_tac[]
QED

Theorem rest_word_vv_post_jump:
  vv_post H ctx func cenv cx e es sa sb s0 es' tv vv (jump_to lbl s) <=>
  vv_post H ctx func cenv cx e es sa sb s0 es' tv vv s
Proof
  `!op. eval_operand op (jump_to lbl s) = eval_operand op s` by
    (Cases >> simp[venomStateTheory.eval_operand_def,
                   venomStateTheory.lookup_var_def, venomStateTheory.jump_to_def]) >>
  Cases_on `vv` >>
  simp[loweringPostsTheory.vv_post_def,
       loweringPostsTheory.vv_place_ptr_def,
       exprLoweringPropsTheory.stmt_state_rel_jump_to,
       loweringPostsTheory.vv_holds_def, loweringPostsTheory.vv_at_def,
       loweringPostsTheory.vv_own_def, loweringPostsTheory.expr_val_own_def,
       loweringPostsTheory.expr_val_rel_def, loweringPostsTheory.expr_val_at_def,
       venomStateTheory.lookup_var_def, loweringStateRelDefsTheory.local_region_def,
       loweringPostsTheory.storage_holds_def, loweringPostsTheory.immutable_holds_def,
       venomStateTheory.contract_storage_def, venomStateTheory.contract_transient_def,
       venomStateTheory.jump_to_def, venomStateTheory.eval_operand_def,
       loweringPostsTheory.locals_kept_def, loweringPostsTheory.pure_frame_def]
QED
