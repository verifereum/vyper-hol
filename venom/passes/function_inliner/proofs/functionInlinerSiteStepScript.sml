Theory functionInlinerSiteStep
Ancestors
  functionInlinerSiteRel frameRelocationLocal frameRelocationDemand
  frameRelocationLocalSteps frameRelocationScalarSteps functionInlinerSiteLayout
  frameRelocationValues frameRelocationStoreSteps o1LowerDloadRelocationKernel
  ptrDiscipline unitShapeDefs
  unitTransformDefs functionInlinerDefs venomExecSemantics venomInst
  venomState finite_map pred_set words list

fun inl_step_opcode opc =
  valOf (List.find (fn th =>
    aconv opc (rhs (#1 (dest_imp (#2 (strip_forall (concl th)))))))
    (CONJUNCTS step_inst_base_opcode_eqs));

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

Theorem inl_alloca_frontier_step:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  target.inst_id = f.if_alloca_id inst.inst_id /\
  (FLOOKUP f.if_state.vs_allocas inst.inst_id = NONE ==>
    target.inst_id NOTIN inl_paid_allocas (f::fs) /\
    !c z. FLOOKUP t.vs_allocas target.inst_id = SOME (c,z) ==> z = w2n sz) /\
  exec_alloca inst f.if_state sz = OK s' /\ exec_alloca target t sz = OK t' ==>
  inl_frontier ((f with if_state := s')::fs) s' t'
Proof
  strip_tac >>
  qpat_x_assum `inl_R _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  Cases_on `FLOOKUP f.if_state.vs_allocas inst.inst_id`
  >- (Cases_on `FLOOKUP t.vs_allocas (f.if_alloca_id inst.inst_id)`
      >- (irule inl_frontier_alloca_fresh >>
          qexistsl_tac [`f.if_state.vs_alloca_next`, `t.vs_alloca_next`, `inst.inst_id`, `t`,
            `w2n sz`] >>
          qpat_assum `FLOOKUP t.vs_allocas _ = NONE` (assume_tac o SIMP_RULE (srw_ss()) [FLOOKUP_DEF, AllCaseEqs()]) >>
          gvs[exec_alloca_def, AllCaseEqs(), update_var_def]) >>
      rename1 `FLOOKUP t.vs_allocas (f.if_alloca_id inst.inst_id) = SOME cached` >>
      PairCases_on `cached` >>
      `t'.vs_alloca_next = t.vs_alloca_next /\ t'.vs_allocas = t.vs_allocas` by
        gvs[exec_alloca_def, AllCaseEqs(), update_var_def] >>
      `inl_frontier ((f with if_state := s')::fs) s' t` suffices_by
        asm_rewrite_tac[inl_frontier_def] >>
      irule inl_frontier_alloca_cached >> reverse conj_tac >- (asm_rewrite_tac []) >>
      qexistsl_tac [`f.if_state.vs_alloca_next`, `cached0`, `inst.inst_id`, `w2n sz`] >>
      gvs[exec_alloca_def, AllCaseEqs(), update_var_def]) >>
  rename1 `FLOOKUP f.if_state.vs_allocas inst.inst_id = SOME storage` >>
  PairCases_on `storage` >>
  `?c. FLOOKUP t.vs_allocas (f.if_alloca_id inst.inst_id) = SOME (c,storage1)` by
    metis_tac[] >>
  gvs[exec_alloca_def, AllCaseEqs(), update_var_def, inl_frontier_def,
      inl_paid_allocas_cons]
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

Theorem inl_site_memory_demand:
  inl_site_memory_agree sites dyn lo mask sm tm <=>
  demand_agree (inl_memory_demand sites dyn lo mask)
    (\a. read_byte a sm) (\b. read_byte b tm)
Proof
  simp[inl_site_memory_agree_def, ld_memory_agree_def, demand_agree_def,
       inl_memory_demand_def] >>
  eq_tac >> rpt strip_tac >> gvs[] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem inl_site_memory_write:
  inl_site_memory_agree sites dyn lo mask s.vs_memory t.vs_memory /\
  (!a b. inl_memory_demand sites dyn lo next a b /\ d <= a /\ a < d+LENGTH xs ==>
    e <= b /\ b < e+LENGTH ys /\ EL (a-d) xs = EL (b-e) ys) /\
  (!a b. inl_memory_demand sites dyn lo next a b /\ ~(d <= a /\ a < d+LENGTH xs) ==>
    inl_memory_demand sites dyn lo mask a b /\ ~(e <= b /\ b < e+LENGTH ys)) ==>
  inl_site_memory_agree sites dyn lo next
    (write_memory_with_expansion d xs s).vs_memory
    (write_memory_with_expansion e ys t).vs_memory
Proof
  simp[inl_site_memory_demand] >> strip_tac >>
  irule demand_agree_write_memory >> conj_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  qexists_tac `inl_memory_demand sites dyn lo mask` >> simp[] >>
  FIRST_ASSUM ACCEPT_TAC
QED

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
  fs[inl_site_memory_demand, inl_target_view_def]
QED

Theorem inl_R_write:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  f'.if_state = update_var v x f.if_state /\
  f'.if_fn = f.if_fn /\ f'.if_var = f.if_var /\
  f'.if_owner = f.if_owner /\ f'.if_alloca_id = f.if_alloca_id /\
  (!u. f.if_var u = f.if_var v ==> u = v) /\
  (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  (!u. u <> v ==>
    FLOOKUP f'.if_occ u = FLOOKUP f.if_occ u /\
    FLOOKUP f'.if_prov u = FLOOKUP f.if_prov u /\
    FLOOKUP f'.if_tvar u = FLOOKUP f.if_tvar u) /\
  (~retpc_var f.if_fn v ==>
    inl_value_agree sites dyn (FLOOKUP f'.if_occ v) (FLOOKUP f'.if_prov v)
      (op_taint (entry_taint with t_var := f'.if_tvar) (Var v)) x y) ==>
  inl_R lo D tn sites dyn clone_ids (f'::fs) (update_var (f.if_var v) y t)
Proof
  strip_tac >>
  fs[inl_R_def, LET_THM] >>
  `inl_vars_agree sites dyn f' (update_var (f.if_var v) y t)` by
    (irule inl_vars_agree_write >> goal_assum (drule_at Any) >> simp[] >>
     qexists_tac `x` >> simp[]) >>
  `inl_paid_allocas (f'::fs) = inl_paid_allocas (f::fs)` by
    simp[inl_paid_allocas_cons, update_var_def] >>
  `EVERY (\g. inl_vars_agree sites dyn g (update_var (f.if_var v) y t) /\
      (!aid b z. FLOOKUP g.if_state.vs_allocas aid = SOME (b,z) ==>
        ?c. FLOOKUP sites (g.if_owner,aid) = SOME (b,c,z) /\
            FLOOKUP t.vs_allocas (g.if_alloca_id aid) = SOME (c,z))) fs` by
    (fs[EVERY_MEM] >> gen_tac >> strip_tac >>
     first_x_assum (drule_then strip_assume_tac) >>
     simp[] >> irule inl_vars_agree_disjoint_write >> simp[] >> metis_tac[]) >>
  gvs[inl_frontier_def, o1LowerDloadSharedTheory.ld_shared_agree_def,
      update_var_def]
QED

Theorem inl_caller_arg:
  inl_vars_agree sites dyn f t /\ f.if_var = I /\
  f.if_state.vs_labels = t.vs_labels /\
  inl_site_memory_agree sites dyn lo mask f.if_state.vs_memory t.vs_memory /\
  eval_operand op f.if_state = SOME x /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v) ==>
  ?y. eval_operand op t = SOME y
Proof
  strip_tac >>
  drule_all inl_target_view_local_rel >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `<|inst_id := 0; inst_opcode := ASSIGN;
        inst_operands := [op]; inst_outputs := [out]|>`, `v` |-> `out`,
      `s` |-> `f.if_state`, `t` |-> `inl_target_view f t`,
      `P` |-> `K F`, `P'` |-> `K F`,
      `ptr_rel` |-> `\v a b. ~retpc_var f.if_fn v ==>
       inl_value_agree (sites:(num # num) |-> num # num # num) dyn
         (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
         (op_taint (entry_taint with t_var := f.if_tvar) (Var v)) a b`,
      `ptr_rel'` |-> `\v a b. T`, `B` |-> `\v a b. T`,
      `B'` |-> `\v a b. T`,
      `R` |-> `inl_memory_demand (sites:(num # num) |-> num # num # num) dyn lo mask`,
      `Obs` |-> `\s t. T`] (SPEC_ALL local_rel_assign)) >>
  impl_tac >- (simp[] >> gvs[inl_target_view_def, combinTheory.K_DEF]) >>
  strip_tac >>
  Cases_on `op` >> fs[eval_operand_def]
  >- (drule_all inl_target_view_lookup >> simp[] >>
      disch_then (assume_tac o SYM) >> simp[]) >>
  fs[inl_target_view_def]
QED

Theorem inl_param_assign_step:
  inl_R lo D tn sites dyn clone_ids [f;caller] t /\
  caller.if_var = I /\
  caller.if_state.vs_labels = f.if_state.vs_labels /\
  caller.if_state.vs_memory = f.if_state.vs_memory /\
  param.inst_opcode = PARAM /\ param.inst_operands = [Lit idx] /\
  param.inst_outputs = [v] /\ w2n idx < LENGTH f.if_state.vs_params /\
  x = EL (w2n idx) f.if_state.vs_params /\
  assn.inst_opcode = ASSIGN /\ assn.inst_operands = [arg] /\
  assn.inst_outputs = [f.if_var v] /\
  (eval_operand arg caller.if_state = SOME x \/
   arg = Lit 0w /\ retpc_var f.if_fn v) /\
  (!w. arg = Var w ==> ~retpc_var caller.if_fn w) /\
  f'.if_state = update_var v x f.if_state /\
  f'.if_fn = f.if_fn /\ f'.if_var = f.if_var /\
  f'.if_owner = f.if_owner /\ f'.if_alloca_id = f.if_alloca_id /\
  (!u. f.if_var u = f.if_var v ==> u = v) /\
  (!u. u IN FDOM caller.if_state.vs_vars ==> u <> f.if_var v) /\
  (!u. u <> v ==>
    FLOOKUP f'.if_occ u = FLOOKUP f.if_occ u /\
    FLOOKUP f'.if_prov u = FLOOKUP f.if_prov u /\
    FLOOKUP f'.if_tvar u = FLOOKUP f.if_tvar u) /\
  (!y. eval_operand arg t = SOME y /\ ~retpc_var f.if_fn v ==>
    inl_value_agree sites dyn (FLOOKUP f'.if_occ v) (FLOOKUP f'.if_prov v)
      (op_taint (entry_taint with t_var := f'.if_tvar) (Var v)) x y) ==>
  ?t'. step_inst_base param f.if_state = OK f'.if_state /\
       step_inst_base assn t = OK t' /\
       inl_R lo D tn sites dyn clone_ids [f';caller] t'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?y. eval_operand arg t = SOME y` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     qpat_x_assum `eval_operand arg caller.if_state = _ \/ _`
       (DISJ_CASES_THEN strip_assume_tac)
     >- (mp_tac (Q.INST [`f` |-> `caller`, `op` |-> `arg`, `mask` |-> `tn.t_mem`]
           (SPEC_ALL inl_caller_arg)) >> simp[]) >>
     simp[eval_operand_def]) >>
  qexists_tac `update_var (f.if_var v) y t` >>
  `step_inst_base param f.if_state = OK f'.if_state /\
   step_inst_base assn t = OK (update_var (f.if_var v) y t)` by
    (drule_all inl_param_assign >> simp[]) >>
  asm_rewrite_tac [] >> irule inl_R_write >>
  simp[] >> conj_tac >- metis_tac[] >> qexists_tac `x` >> simp[]
QED

Theorem inl_retpc_assign_step:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  param.inst_opcode = RETPC_PARAM /\ param.inst_operands = [Lit idx] /\
  param.inst_outputs = [v] /\ retpc_var f.if_fn v /\
  assn.inst_opcode = ASSIGN /\ assn.inst_operands = [Lit 0w] /\
  assn.inst_outputs = [f.if_var v] /\
  f'.if_state = update_var v f.if_state.vs_return_pc_token f.if_state /\
  f'.if_fn = f.if_fn /\ f'.if_var = f.if_var /\
  f'.if_owner = f.if_owner /\ f'.if_alloca_id = f.if_alloca_id /\
  (!u. f.if_var u = f.if_var v ==> u = v) /\
  (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  (!u. u <> v ==>
    FLOOKUP f'.if_occ u = FLOOKUP f.if_occ u /\
    FLOOKUP f'.if_prov u = FLOOKUP f.if_prov u /\
    FLOOKUP f'.if_tvar u = FLOOKUP f.if_tvar u) ==>
  ?t'. step_inst_base param f.if_state = OK f'.if_state /\
       step_inst_base assn t = OK t' /\
       inl_R lo D tn sites dyn clone_ids (f'::fs) t'
Proof
  strip_tac >> qexists_tac `update_var (f.if_var v) 0w t` >>
  conj_tac >-
    (qpat_assum `param.inst_opcode = RETPC_PARAM`
       (fn th => PURE_ONCE_REWRITE_TAC [MATCH_MP (inl_step_opcode ``RETPC_PARAM``) th]) >>
     asm_rewrite_tac [] >> POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  conj_tac >-
    (qpat_assum `assn.inst_opcode = ASSIGN`
       (fn th => PURE_ONCE_REWRITE_TAC [MATCH_MP (inl_step_opcode ``ASSIGN``) th]) >>
     asm_rewrite_tac [] >> POP_ASSUM_LIST (K ALL_TAC) >> simp[eval_operand_def]) >>
  irule inl_R_write >> simp[] >>
  qexists_tac `f.if_state.vs_return_pc_token` >> simp[]
QED

Theorem inl_clone_scalar_binary_step:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  f.if_var = STRCAT prefix /\
  scalar_binary_opcode inst.inst_opcode /\ inst.inst_outputs = [v] /\
  inline_inst_fields target = inline_inst_fields (clone_instruction prefix labels inst) /\
  (!w. MEM (Var w) inst.inst_operands ==> ~retpc_var f.if_fn w /\
    FLOOKUP f.if_occ w = NONE /\ FLOOKUP f.if_prov w = NONE /\
    op_taint (entry_taint with t_var := f.if_tvar) (Var w) = {}) /\
  (!l. MEM (Label l) inst.inst_operands ==> ~MEM l labels) /\
  step_inst_base inst f.if_state = OK f'.if_state /\
  f'.if_fn = f.if_fn /\ f'.if_var = f.if_var /\
  f'.if_owner = f.if_owner /\ f'.if_alloca_id = f.if_alloca_id /\
  (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  (!u. u <> v ==>
    FLOOKUP f'.if_occ u = FLOOKUP f.if_occ u /\
    FLOOKUP f'.if_prov u = FLOOKUP f.if_prov u /\
    FLOOKUP f'.if_tvar u = FLOOKUP f.if_tvar u) /\
  FLOOKUP f'.if_occ v = NONE /\ FLOOKUP f'.if_prov v = NONE ==>
  ?t'. step_inst_base target t = OK t' /\
       inl_R lo D tn sites dyn clone_ids (f'::fs) t'
Proof
  strip_tac >>
  `target.inst_opcode = inst.inst_opcode /\
   target.inst_operands = MAP (clone_operand prefix labels) inst.inst_operands /\
   target.inst_outputs = [f.if_var v]` by
    gvs[inline_inst_fields_def, clone_instruction_def] >>
  `?g. (!s. step_inst_base inst s = exec_pure2 g inst s) /\
       (!s. step_inst_base target s = exec_pure2 g target s)` by
    (qpat_assum `scalar_binary_opcode _` mp_tac >>
     qpat_assum `target.inst_opcode = inst.inst_opcode` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[scalar_binary_opcode_def] >> rpt strip_tac >>
     qpat_assum `inst.inst_opcode = _` (fn th =>
       simp[inl_step_opcode (rhs (concl th))]) >> metis_tac[]) >>
  `?a b x y. inst.inst_operands = [a;b] /\
    eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME y /\
    f'.if_state = update_var v (g x y) f.if_state` by
    (qpat_x_assum `step_inst_base inst f.if_state = _` mp_tac >>
     simp[exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  `eval_operand (clone_operand prefix labels a) t = SOME x /\
   eval_operand (clone_operand prefix labels b) t = SOME y` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     conj_tac >> irule inl_eval_cloned_scalar >> simp[] >>
     qexistsl_tac [`dyn`, `f`, `sites`] >> simp[] >> metis_tac[]) >>
  qexists_tac `update_var (f.if_var v) (g x y) t` >>
  conj_tac >- simp[exec_pure2_def] >>
  irule inl_R_write >>
  simp[stringTheory.STRCAT_11] >>
  qexists_tac `g x y` >> simp[inl_value_agree_def, word_agree_except_def]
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

Theorem inl_R_restrict_maps:
  inl_R lo D tn sites dyn clone_ids frames t /\
  (!f id b z. MEM f frames /\ FLOOKUP f.if_state.vs_allocas id = SOME (b,z) ==>
    (f.if_owner,id) IN live_sites) /\
  (!f v id. MEM f frames /\ FLOOKUP f.if_occ v = SOME id ==> id IN live_sites) /\
  (!f v b z. MEM f frames /\ FLOOKUP f.if_occ v = NONE /\
    FLOOKUP f.if_prov v = SOME (b,z) /\ z <> 0 ==> (b,z) IN live_dyn) ==>
  inl_R lo D tn (DRESTRICT sites live_sites) (DRESTRICT dyn live_dyn)
    clone_ids frames t
Proof
  simp[inl_R_def, LET_THM, EVERY_MEM] >> rpt strip_tac
  >- (fs[inl_vars_agree_def] >>
      qpat_assum `!f. MEM f frames ==> _` (drule_then strip_assume_tac) >>
      rename1 `MEM live frames` >> rpt strip_tac >>
      qpat_assum `!v x. lookup_var v live.if_state = SOME x /\ _ ==> _`
        (qspecl_then [`v`, `x`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac []) >> strip_tac >>
      qexists_tac `y` >> asm_rewrite_tac [] >>
      Cases_on `FLOOKUP live.if_occ v`
      >- (Cases_on `FLOOKUP live.if_prov v` >> fs[inl_value_agree_def] >>
          rename1 `FLOOKUP live.if_prov v = SOME span` >>
          PairCases_on `span` >> fs[FLOOKUP_DRESTRICT] >> metis_tac[]) >>
      fs[inl_value_agree_def, ld_value_agree_def, FLOOKUP_DRESTRICT] >>
      metis_tac[])
  >- (qpat_assum `!f. MEM f frames ==> _` (drule_then strip_assume_tac) >>
      rename1 `MEM live frames` >>
      qpat_assum `!id b z. FLOOKUP live.if_state.vs_allocas id = SOME (b,z) ==> _`
        (qspecl_then [`aid`, `b`, `z`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac []) >> strip_tac >>
      qexists_tac `c` >> simp[FLOOKUP_DRESTRICT] >> metis_tac[]) >>
  fs[inl_site_memory_agree_def, ld_memory_agree_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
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
