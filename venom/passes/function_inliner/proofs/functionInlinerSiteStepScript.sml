Theory functionInlinerSiteStep
Ancestors
  functionInlinerSiteRel frameRelocationLocal frameRelocationDemand
  frameRelocationValues o1LowerDloadRelocationKernel ptrDiscipline unitShapeDefs
  unitTransformDefs functionInlinerDefs venomExecSemantics venomInst
  venomState finite_map pred_set words

Theorem inl_R_alloca_next:
  inl_R lo D tn sites dyn clone_ids (f::fs) t ==>
  f.if_state.vs_alloca_next <= t.vs_alloca_next
Proof
  simp[inl_R_def, inl_frontier_def] >> strip_tac >> decide_tac
QED

Theorem inl_frontier_cached_alloca:
  inl_frontier frames s t /\
  FLOOKUP t.vs_allocas id = SOME (b,z) /\
  id NOTIN inl_paid_allocas frames ==>
  s.vs_alloca_next + z <= t.vs_alloca_next
Proof
  simp[inl_frontier_def, FLOOKUP_DEF] >> strip_tac >>
  `SIGMA (\k. SND (t.vs_allocas ' k)) {id} <=
   SIGMA (\k. SND (t.vs_allocas ' k))
     (FDOM t.vs_allocas DIFF inl_paid_allocas frames)` by
    (irule SUM_IMAGE_SUBSET_LE >> simp[]) >>
  fs[SUM_IMAGE_SING] >>
  `SND (t.vs_allocas ' id) = z` by metis_tac[pairTheory.SND] >>
  fs[] >> decide_tac
QED

Theorem inl_paid_allocas_cache_update:
  s'.vs_allocas = f.if_state.vs_allocas |+ (id,(b,z)) ==>
  inl_paid_allocas ((f with if_state := s')::fs) =
    f.if_alloca_id id INSERT inl_paid_allocas (f::fs)
Proof
  simp[inl_paid_allocas_cons, FDOM_FUPDATE, IMAGE_INSERT, INSERT_UNION_EQ]
QED

Theorem inl_frontier_alloca_cached:
  inl_frontier (f::fs) f.if_state t /\
  FLOOKUP t.vs_allocas (f.if_alloca_id id) = SOME (c,z) /\
  f.if_alloca_id id NOTIN inl_paid_allocas (f::fs) /\
  s'.vs_allocas = f.if_state.vs_allocas |+ (id,(b,z)) /\
  s'.vs_alloca_next = f.if_state.vs_alloca_next + z ==>
  inl_frontier ((f with if_state := s')::fs) s' t
Proof
  strip_tac >>
  drule inl_paid_allocas_cache_update >> disch_then (qspec_then `fs` assume_tac) >>
  simp[inl_frontier_def] >>
  qabbrev_tac `p = f.if_alloca_id id` >>
  `p IN FDOM t.vs_allocas /\ SND (t.vs_allocas ' p) = z` by
    gvs[FLOOKUP_DEF, AllCaseEqs()] >>
  qabbrev_tac `unpaid = FDOM t.vs_allocas DIFF (p INSERT inl_paid_allocas (f::fs))` >>
  `FINITE unpaid /\ p NOTIN unpaid` by simp[Abbr`unpaid`] >>
  `FDOM t.vs_allocas DIFF inl_paid_allocas (f::fs) = p INSERT unpaid` by
    (simp[Abbr`unpaid`, EXTENSION] >> gen_tac >> Cases_on `x = p` >> simp[]) >>
  gs[inl_frontier_def, SUM_IMAGE_INSERT] >> decide_tac
QED

Theorem inl_frontier_alloca_fresh:
  inl_frontier (f::fs) f.if_state t /\
  f.if_alloca_id id NOTIN FDOM t.vs_allocas /\
  s'.vs_allocas = f.if_state.vs_allocas |+ (id,(b,z)) /\
  s'.vs_alloca_next = f.if_state.vs_alloca_next + z /\
  t'.vs_allocas = t.vs_allocas |+ (f.if_alloca_id id,(c,z)) /\
  t'.vs_alloca_next = t.vs_alloca_next + z ==>
  inl_frontier ((f with if_state := s')::fs) s' t'
Proof
  strip_tac >>
  drule inl_paid_allocas_cache_update >> disch_then (qspec_then `fs` assume_tac) >>
  `FDOM t'.vs_allocas DIFF inl_paid_allocas ((f with if_state := s')::fs) =
   FDOM t.vs_allocas DIFF inl_paid_allocas (f::fs)` by
    (simp[FDOM_FUPDATE, EXTENSION] >>
     gen_tac >> Cases_on `x = f.if_alloca_id id` >> simp[]) >>
  `SIGMA (\k. SND (t'.vs_allocas ' k))
     (FDOM t.vs_allocas DIFF inl_paid_allocas (f::fs)) =
   SIGMA (\k. SND (t.vs_allocas ' k))
     (FDOM t.vs_allocas DIFF inl_paid_allocas (f::fs))` by
    (irule SUM_IMAGE_CONG >> rw[FAPPLY_FUPDATE_THM] >> metis_tac[]) >>
  gs[inl_frontier_def] >> decide_tac
QED

(* A repeated clone can still contain variable bindings from its last
   activation. Restrict its view to the current source activation. *)
Definition inl_target_view_def:
  inl_target_view f t =
    t with vs_vars :=
      FUN_FMAP (\v. t.vs_vars ' (f.if_var v)) (FDOM f.if_state.vs_vars)
End

Definition inl_memory_demand_def:
  inl_memory_demand sites dyn (lo:num) mask a b <=>
    a NOTIN mask /\
    ((a < lo /\ a = b) \/
     (?id p q z j. FLOOKUP sites id = SOME (p,q,z) /\ j < z /\
                    a = p+j /\ b = q+j) \/
     (?p q z j. FLOOKUP dyn (p,z) = SOME q /\ j < z /\
                a = p+j /\ b = q+j))
End

Theorem inl_target_view_lookup:
  lookup_var v f.if_state = SOME x /\ ~retpc_var f.if_fn v /\
  inl_vars_agree sites dyn f t ==>
  lookup_var v (inl_target_view f t) = lookup_var (f.if_var v) t
Proof
  simp[inl_vars_agree_def, lookup_var_def, FLOOKUP_DEF] >>
  rpt strip_tac >> res_tac >>
  gvs[inl_target_view_def, FUN_FMAP_DEF]
QED

Theorem inl_target_view_write:
  f'.if_state = update_var v x f.if_state /\ f'.if_var = f.if_var /\
  (!u. f.if_var u = f.if_var v ==> u = v) ==>
  inl_target_view f' (update_var (f.if_var v) y t) =
  update_var v y (inl_target_view f t)
Proof
  strip_tac >>
  simp[inl_target_view_def, update_var_def, venom_state_component_equality] >>
  simp[fmap_EXT, FUN_FMAP_DEF, FDOM_FUPDATE] >>
  rpt strip_tac >>
  rename1 `(t.vs_vars |+ (f.if_var v,y)) ' (f.if_var u) = _` >>
  Cases_on `u = v` >> gs[FAPPLY_FUPDATE_THM, FUN_FMAP_DEF] >>
  `f.if_var u <> f.if_var v` by metis_tac[] >> simp[]
QED

Theorem inl_eval_cloned_operand:
  f.if_var = STRCAT prefix /\ inl_vars_agree sites dyn f t /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v /\
                       ?x. lookup_var v f.if_state = SOME x) /\
  (!l. op = Label l ==> ~MEM l labels) ==>
  eval_operand (clone_operand prefix labels op) t =
  eval_operand op (inl_target_view f t)
Proof
  Cases_on `op` >>
  simp[clone_operand_def, eval_operand_def, inl_target_view_def] >>
  rpt strip_tac >>
  drule_all inl_target_view_lookup >>
  simp[inl_target_view_def]
QED

Theorem inl_eval_cloned_scalar:
  f.if_var = STRCAT prefix /\ inl_vars_agree sites dyn f t /\
  f.if_state.vs_labels = t.vs_labels /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v /\
    FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
    op_taint (entry_taint with t_var := f.if_tvar) op = {}) /\
  (!l. op = Label l ==> ~MEM l labels) /\
  eval_operand op f.if_state = SOME x ==>
  eval_operand (clone_operand prefix labels op) t = SOME x
Proof
  Cases_on `op` >>
  simp[clone_operand_def, eval_operand_def] >> rpt strip_tac >>
  gs[eval_operand_def] >>
  fs[inl_vars_agree_def] >>
  rename1 `lookup_var v f.if_state = SOME x` >>
  qpat_x_assum `!u w. _` (qspecl_then [`v`, `x`] mp_tac) >>
  asm_simp_tac (srw_ss()) [inl_value_agree_def] >>
  metis_tac[ld_value_agree_clean, ld_value_agree_scalar]
QED

Theorem inl_eval_cloned_operands:
  !ops xs.
    f.if_var = STRCAT prefix /\ inl_vars_agree sites dyn f t /\
    f.if_state.vs_labels = t.vs_labels /\
    (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\
      FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
      op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) /\
    (!l. MEM (Label l) ops ==> ~MEM l labels) /\
    eval_operands ops f.if_state = SOME xs ==>
    eval_operands (MAP (clone_operand prefix labels) ops) t = SOME xs
Proof
  Induct >> simp[eval_operands_def, AllCaseEqs()] >> rpt strip_tac >>
  qexists_tac `v` >> conj_tac
  >- (irule inl_eval_cloned_scalar >> simp[] >> metis_tac[]) >>
  qexists_tac `vs` >> simp[] >> first_x_assum irule >> simp[] >>
  metis_tac[]
QED

Theorem inl_vars_agree_write:
  inl_vars_agree sites dyn f t /\
  f'.if_state = update_var v x f.if_state /\
  f'.if_fn = f.if_fn /\ f'.if_var = f.if_var /\
  (!u. f.if_var u = f.if_var v ==> u = v) /\
  (!u. u <> v ==>
    FLOOKUP f'.if_occ u = FLOOKUP f.if_occ u /\
    FLOOKUP f'.if_prov u = FLOOKUP f.if_prov u /\
    FLOOKUP f'.if_tvar u = FLOOKUP f.if_tvar u) /\
  (~retpc_var f.if_fn v ==>
    inl_value_agree sites dyn (FLOOKUP f'.if_occ v) (FLOOKUP f'.if_prov v)
      (op_taint (entry_taint with t_var := f'.if_tvar) (Var v)) x y) ==>
  inl_vars_agree sites dyn f' (update_var (f.if_var v) y t)
Proof
  strip_tac >> simp[inl_vars_agree_def] >>
  gen_tac >> Cases_on `v' = v` >>
  gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  `f.if_var v' <> f.if_var v` by metis_tac[] >>
  gvs[inl_vars_agree_def, lookup_var_def, FLOOKUP_UPDATE, op_taint_def] >>
  metis_tac[]
QED

Theorem inl_vars_agree_disjoint_write:
  inl_vars_agree sites dyn f t /\
  (!v. v IN FDOM f.if_state.vs_vars ==> f.if_var v <> w) ==>
  inl_vars_agree sites dyn f (update_var w y t)
Proof
  simp[inl_vars_agree_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >>
  rename1 `FLOOKUP f.if_state.vs_vars v = SOME x` >>
  `v IN FDOM f.if_state.vs_vars` by gvs[FLOOKUP_DEF, AllCaseEqs()] >>
  `f.if_var v <> w` by metis_tac[] >>
  simp[] >> metis_tac[]
QED

Theorem inl_param_assign:
  param.inst_opcode = PARAM /\ param.inst_operands = [Lit idx] /\
  param.inst_outputs = [v] /\ w2n idx < LENGTH f.if_state.vs_params /\
  i.inst_opcode = ASSIGN /\ i.inst_operands = [arg] /\
  i.inst_outputs = [f.if_var v] /\ eval_operand arg t = SOME y ==>
  step_inst_base param f.if_state =
    OK (update_var v (EL (w2n idx) f.if_state.vs_params) f.if_state) /\
  step_inst_base i t = OK (update_var (f.if_var v) y t)
Proof
  strip_tac >> simp[step_inst_base_def]
QED

Theorem inl_target_view_local_rel:
  inl_vars_agree sites dyn f t /\
  inl_site_memory_agree sites dyn lo mask f.if_state.vs_memory t.vs_memory ==>
  local_rel (K F)
    (\v x y. ~retpc_var f.if_fn v ==>
       inl_value_agree sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
         (op_taint (entry_taint with t_var := f.if_tvar) (Var v)) x y)
    (\v x y. T) (inl_memory_demand sites dyn lo mask) (\s t. T)
    f.if_state (inl_target_view f t)
Proof
  strip_tac >>
  simp[local_rel_def, variables_agree_on_def] >>
  conj_tac
  >- simp[variable_domains_def, inl_target_view_def, lookup_var_def,
          FLOOKUP_DEF, FUN_FMAP_DEF] >>
  conj_tac
  >- (simp[local_values_def] >> rpt strip_tac >>
      drule_all inl_target_view_lookup >> strip_tac >>
      fs[inl_vars_agree_def] >> res_tac >> gvs[]) >>
  fs[demand_agree_def, inl_memory_demand_def, inl_target_view_def,
     inl_site_memory_agree_def, ld_memory_agree_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem inl_site_memory_agree_fresh_dynamic:
  inl_site_memory_agree sites dyn lo mask sm tm /\ mask SUBSET mask' /\
  (!j. j < z ==> b+j IN mask') ==>
  inl_site_memory_agree sites (dyn |+ ((b,z),c)) lo mask' sm tm
Proof
  strip_tac >>
  fs[inl_site_memory_agree_def] >>
  simp[inl_site_memory_agree_def, FLOOKUP_UPDATE] >>
  conj_tac >- metis_tac[ld_memory_agree_mono] >>
  rpt gen_tac >> IF_CASES_TAC >> gvs[SUBSET_DEF] >> metis_tac[]
QED

Theorem inl_dalloca_step:
  inst.inst_opcode = DALLOCA /\ inst.inst_operands = [op] /\
  inst.inst_outputs = [v] /\ eval_operand op s = SOME sz /\
  target.inst_opcode = DALLOCA /\ target.inst_operands = [rop] /\
  target.inst_outputs = [w] /\ eval_operand rop t = SOME sz /\
  w2n s.vs_fmp <= w2n t.vs_fmp /\ dalloca_no_wrap target t ==>
  let bytes = ceil32 (w2n sz) in
  ?s' t'.
    step_inst_base inst s = OK s' /\ step_inst_base target t = OK t' /\
    lookup_var v s' = SOME s.vs_fmp /\ lookup_var w t' = SOME t.vs_fmp /\
    w2n s'.vs_fmp = w2n s.vs_fmp + bytes /\
    w2n t'.vs_fmp = w2n t.vs_fmp + bytes /\
    w2n s'.vs_fmp <= w2n t'.vs_fmp /\
    s'.vs_memory = s.vs_memory /\ t'.vs_memory = t.vs_memory
Proof
  strip_tac >> gs[dalloca_no_wrap_def] >>
  `w2n s.vs_fmp + ceil32 (w2n sz) < dimword (:256)` by decide_tac >>
  simp[step_inst_base_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE,
       word_add_def, w2n_n2w, arithmeticTheory.LESS_MOD] >>
  decide_tac
QED
