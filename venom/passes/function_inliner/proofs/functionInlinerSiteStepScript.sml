Theory functionInlinerSiteStep
Ancestors
  functionInlinerSiteRel frameRelocationLocal frameRelocationDemand
  frameRelocationLocalSteps frameRelocationScalarSteps functionInlinerSiteLayout
  frameRelocationValues frameRelocationStoreSteps frameRelocationMemory
  frameRelocationLoadSteps o1LowerDloadAddressArithmetic
  frameRelocationGuardedSteps frameRelocationGuardedValues frameRelocationCleanValueSteps
  o1LowerDloadRelocationKernel o1LowerDloadShared o1LowerDloadJointRelation
  lowerDloadLifetime
  o1LowerDloadOccurrence o1LowerDloadJointRead0 o1LowerDloadJointRead1 codegenRel
  o1LowerDloadJointIdentity o1LowerDloadJointRangeCopy o1LowerDloadRangeTransport
  o1LowerDloadJointCleanWrite o1LowerDloadJointInternalEffects
  o1LowerDloadJointStorageWrite o1LowerDloadJointExternal
  o1LowerDloadExternalEffects lowerDloadPtrCreateInterfaces
  contextCodegenRel venomOperandProps
  ptrDiscipline unitShapeDefs
  unitTransformDefs functionInlinerDefs venomExecSemantics venomInst
  venomState finite_map pred_set words list arithmetic

fun inl_step_opcode opc =
  valOf (List.find (fn th =>
    aconv opc (rhs (#1 (dest_imp (#2 (strip_forall (concl th)))))))
    (CONJUNCTS step_inst_base_opcode_eqs));

Definition inl_effect_result_def:
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i r r' <=>
    case r of
      OK s =>
        (?t. r' = OK t /\
          let tn' = step_taint i f.if_state s tn in
          inl_R lo D tn' sites dyn clone_ids
            ((f with <|if_state := s;
               if_occ := occurrence_step f.if_owner HP f.if_occ i s;
               if_prov := step_prov PG f.if_prov i s;
               if_tvar := tn'.t_var|>)::rest) t)
    | Abort tag s =>
        (?t. r' = Abort tag t /\ dead_result_rel D r r' /\
             s.vs_returndata = t.vs_returndata)
    | _ => F
End

Definition inl_effect_outputs_def:
  inl_effect_outputs f rest i j <=>
    j.inst_outputs = MAP f.if_var i.inst_outputs /\
    INJ f.if_var UNIV UNIV /\
    (!g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars /\
             MEM v i.inst_outputs ==> g.if_var u <> f.if_var v)
End

Definition inl_effect_request_scope_def:
  inl_effect_request_scope D tn s r <=>
    !s'. r = OK s' /\ LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
         tn.t_stor SUBSET D.d_stor s.vs_call_ctx.cc_address
            (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
         tn.t_trans SUBSET D.d_trans s.vs_call_ctx.cc_address
            (s.vs_transient s.vs_call_ctx.cc_address)
End

Theorem inl_R_alloca_next:
  inl_R lo D tn sites dyn clone_ids (f::fs) t ==>
  f.if_state.vs_alloca_next <= t.vs_alloca_next
Proof
  simp[inl_R_def, inl_frontier_def] >> strip_tac >> decide_tac
QED

Theorem inl_R_set_pc:
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_R lo D tn sites dyn clone_ids
    ((f with if_state := f.if_state with
       <|vs_prev_bb := sp; vs_current_bb := sb; vs_inst_idx := si|>)::rest)
    (t with <|vs_prev_bb := tp; vs_current_bb := tb; vs_inst_idx := ti|>)
Proof
  simp[inl_R_def, LET_THM, inl_frontier_def, inl_paid_allocas_cons,
       inl_vars_agree_def, lookup_var_def, ld_shared_agree_def] >>
  strip_tac >>
  qpat_x_assum `f.if_state.vs_call_ctx = t.vs_call_ctx`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  asm_rewrite_tac[]
QED

Theorem inl_R_jump_to:
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_R lo D tn sites dyn clone_ids
    ((f with if_state := jump_to sb f.if_state)::rest) (jump_to tb t)
Proof
  simp[jump_to_def] >> metis_tac[inl_R_set_pc]
QED

Theorem inl_R_next_inst:
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_R lo D tn sites dyn clone_ids
    ((f with if_state := next_inst f.if_state)::rest) (next_inst t)
Proof
  `!s:venom_state. s with
      <|vs_prev_bb := s.vs_prev_bb; vs_current_bb := s.vs_current_bb;
        vs_inst_idx := s.vs_inst_idx + 1|> = next_inst s` by
    simp[venom_state_component_equality, next_inst_def] >>
  metis_tac[inl_R_set_pc]
QED

Theorem inl_branch_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  i.inst_opcode = j.inst_opcode /\
  (i.inst_opcode = JMP /\ i.inst_operands = [Label a] /\
     j.inst_operands = [Label (rename a)] \/
   i.inst_opcode = JNZ /\ ?sc tc b x.
     i.inst_operands = [sc; Label a; Label b] /\
     j.inst_operands = [tc; Label (rename a); Label (rename b)] /\
     eval_operand sc f.if_state = SOME x /\ eval_operand tc t = SOME x) /\
  step_inst_base i f.if_state = OK s' ==>
  ?l. s' = jump_to l f.if_state /\
      step_inst_base j t = OK (jump_to (rename l) t) /\
      inl_R lo D tn sites dyn clone_ids
        ((f with if_state := s')::rest) (jump_to (rename l) t)
Proof
  rpt strip_tac >> gvs[step_inst_base_opcode_eqs] >>
  TRY (Cases_on `x = 0w` >> gvs[]) >>
  metis_tac[inl_R_jump_to]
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

Theorem inl_memory_demand_injective:
  ld_joint_geometry sites FEMPTY lo owners /\
  ld_dyn_floor_ok floor lo sites FEMPTY /\
  (!b z c. FLOOKUP dyn (b,z) = SOME c ==> floor <= b /\ floor <= c) /\
  (!b z c b' z' c'. FLOOKUP dyn (b,z) = SOME c /\
    FLOOKUP dyn (b',z') = SOME c' /\ (b,z) <> (b',z') /\ 0 < z /\ 0 < z' ==>
    (b+z <= b' \/ b'+z' <= b) /\ (c+z <= c' \/ c'+z' <= c)) /\
  inl_memory_demand sites dyn lo {} a b /\ inl_memory_demand sites dyn lo {} a' b' ==>
  (a = a' <=> b = b')
Proof
  strip_tac >>
  fs[ld_joint_geometry_def, ld_dyn_floor_ok_def, inl_memory_demand_def] >> gvs[] >>
  FIRST
    [ (rename1 `FLOOKUP sites id = SOME (p,q,z)` >>
       rename1 `FLOOKUP sites id' = SOME (p',q',z')` >>
       Cases_on `id = id'` >- (gvs[] >> decide_tac) >>
       qpat_x_assum `!a b c d e f g h. _ /\ _ /\ _ /\ _ /\ _ ==> _`
         (qspecl_then [`id`, `id'`, `p`, `q`, `z`, `p'`, `q'`, `z'`] mp_tac) >>
       simp[] >> decide_tac),
      (rename1 `FLOOKUP dyn (p,z) = SOME q` >>
       rename1 `FLOOKUP dyn (p',z') = SOME q'` >>
       Cases_on `p = p' /\ z = z'` >- (gvs[] >> decide_tac) >>
       qpat_x_assum `!a b c d e f. _ /\ _ /\ _ /\ _ /\ _ ==> _`
         (qspecl_then [`p`, `z`, `q`, `p'`, `z'`, `q'`] mp_tac) >>
       simp[] >> decide_tac),
      (res_tac >> decide_tac) ]
QED

Theorem inl_value_range:
  inl_value_agree sites dyn h g {} x y /\
  (len <> 0 ==>
    (g = NONE ==> w2n x + len <= lo) /\
    (!b z. g = SOME (b,z) ==> b <= w2n x /\ w2n x + len <= b+z)) /\
  (!id b c z. h = SOME id /\ FLOOKUP sites id = SOME (b,c,z) ==>
    g = SOME (b,z) /\ b+z < dimword (:256) /\ c+z < dimword (:256)) /\
  (!b c z. FLOOKUP dyn (b,z) = SOME c ==>
    b+z < dimword (:256) /\ c+z < dimword (:256)) ==>
  len = 0 \/ (w2n x = w2n y /\ w2n x + len <= lo) \/
  (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+len <= z /\
                  w2n x = b+j /\ w2n y = c+j) \/
  (?b c z j. FLOOKUP dyn (b,z) = SOME c /\ j+len <= z /\
               w2n x = b+j /\ w2n y = c+j)
Proof
  strip_tac >> Cases_on `len = 0` >> simp[] >>
  Cases_on `h`
  >- (Cases_on `g`
      >- (fs[inl_value_agree_def] >>
          metis_tac[ld_value_agree_clean, ld_value_agree_scalar]) >>
      PairCases_on `x'` >>
      gvs[inl_value_agree_def] >>
      rename1 `FLOOKUP dyn (b,z) = SOME c` >>
      `b+z < dimword (:256) /\ c+z < dimword (:256)` by metis_tac[] >>
      `w2n (x + n2w c - n2w b) = c + (w2n x-b)` by
        (irule lower_dload_translate_endpoint >> simp[] >> qexists_tac `z` >> simp[] >> decide_tac) >>
      disj2_tac >> disj2_tac >>
      qexistsl_tac [`b`, `c`, `z`, `w2n x-b`] >> simp[] >> decide_tac) >>
  fs[inl_value_agree_def, ld_value_agree_pointer] >>
  rename1 `FLOOKUP sites id = SOME (b,c,z)` >>
  `g = SOME (b,z) /\ b+z < dimword (:256) /\ c+z < dimword (:256)` by metis_tac[] >>
  gvs[] >>
  `w2n (x + n2w c - n2w b) = c + (w2n x-b)` by
    (irule lower_dload_translate_endpoint >> simp[] >> qexists_tac `z` >> simp[] >> decide_tac) >>
  disj2_tac >> disj1_tac >>
  qexistsl_tac [`id`, `b`, `c`, `z`, `w2n x-b`] >> simp[] >> decide_tac
QED

Theorem inl_access_range:
  inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} x y /\
  ((MEM (w2n x,len) (source_memory_write_ranges inst s) /\
    mem_write_ops inst = SOME io) \/
   (MEM (w2n x,len) (source_memory_read_ranges inst s) /\
    mem_read_ops inst = SOME io)) /\ io.iao_ofst = op /\
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  occurrence_env_ok fl B owners H G /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\
  (!b c z. FLOOKUP dyn (b,z) = SOME c ==>
    b+z < dimword (:256) /\ c+z < dimword (:256)) ==>
  len = 0 \/ (w2n x = w2n y /\ w2n x + len <= lo) \/
  (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+len <= z /\
                  w2n x = b+j /\ w2n y = c+j) \/
  (?b c z j. FLOOKUP dyn (b,z) = SOME c /\ j+len <= z /\
               w2n x = b+j /\ w2n y = c+j)
Proof
  strip_tac >>
  Cases_on `len = 0` >> simp[] >>
  `lo < w2n x+len \/ op_prov G op <> NONE ==>
    ?v b z. op = Var v /\ FLOOKUP G v = SOME (b,z) /\
      b <= w2n x /\ w2n x + len <= b+z` by
    (strip_tac >> qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
     simp[access_ok_def] >> metis_tac[]) >>
  `occurrence_param_ok fl B owners (op_prov H op) (op_prov G op)` by
    metis_tac[occurrence_op_erasure] >>
  (mp_tac (Q.INST [`h` |-> `op_prov H op`, `g` |-> `op_prov G op`]
     (SPEC_ALL inl_value_range)) >>
   impl_tac
   >- (simp[] >> conj_tac
       >- (Cases_on `op` >> fs[op_prov_def] >> rpt strip_tac >>
           qpat_x_assum `_ ==> ?b z. FLOOKUP G _ = SOME (b,z) /\ _` mp_tac >>
           simp[] >> metis_tac[arithmeticTheory.NOT_LESS]) >>
       conj_tac
       >- (rpt strip_tac >>
           `FLOOKUP B id = SOME (b,z)` by
             (drule ld_joint_erasure_lookup >> disch_then (fn th => PURE_REWRITE_TAC [th]) >>
              qexists_tac `c` >> simp[]) >>
           fs[occurrence_param_ok_def, ld_joint_geometry_def] >> metis_tac[]) >>
       metis_tac[]) >>
   simp[])
QED

Theorem inl_range_demands:
  (len = 0 \/ (p = q /\ p+len <= lo) \/
   (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+len <= z /\
                 p = b+j /\ q = c+j) \/
   (?b c z j. FLOOKUP dyn (b,z) = SOME c /\ j+len <= z /\
              p = b+j /\ q = c+j)) /\
  k < len /\ p+k NOTIN mask ==>
  inl_memory_demand sites dyn lo mask (p+k) (q+k)
Proof
  rpt strip_tac
  >- gvs[]
  >- (simp[inl_memory_demand_def] >> disj1_tac >> decide_tac)
  >- (simp[inl_memory_demand_def] >> disj2_tac >> disj1_tac >>
      qexistsl_tac [`id`, `b`, `c`, `z`, `j+k`] >> simp[] >> decide_tac) >>
  simp[inl_memory_demand_def] >> disj2_tac >> disj2_tac >>
  qexistsl_tac [`b`, `c`, `z`, `j+k`] >> simp[] >> decide_tac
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

Theorem inl_site_memory_write_slice:
  inl_site_memory_agree sites dyn lo mask s.vs_memory t.vs_memory /\
  LENGTH xs = LENGTH ys /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
               inl_memory_demand sites dyn lo {} a' b' ==>
               (a = a' <=> b = b')) /\
  (!k. k < LENGTH xs ==>
       inl_memory_demand sites dyn lo {} (d+k) (e+k)) /\
  (!k. k < LENGTH xs /\ d+k NOTIN next ==> EL k xs = EL k ys) /\
  (!a. a NOTIN next /\ ~(d <= a /\ a < d+LENGTH xs) ==> a NOTIN mask) ==>
  inl_site_memory_agree sites dyn lo next
    (write_memory_with_expansion d xs s).vs_memory
    (write_memory_with_expansion e ys t).vs_memory
Proof
  strip_tac >>
  `(!m a b. inl_memory_demand sites dyn lo m a b ==>
            a NOTIN m /\ inl_memory_demand sites dyn lo {} a b) /\
   (!m a b. inl_memory_demand sites dyn lo {} a b /\ a NOTIN m ==>
            inl_memory_demand sites dyn lo m a b)` by
    simp[inl_memory_demand_def] >>
  mp_tac (SPEC_ALL inl_site_memory_write) >>
  impl_tac
  >- (simp[] >> conj_tac
      >- (rpt gen_tac >> strip_tac >>
          `a = d+(a-d) /\ a-d < LENGTH xs` by decide_tac >>
          `b = e+(a-d)` by metis_tac[] >>
          `b-e = a-d` by decide_tac >>
          `e <= b /\ b < e + LENGTH ys` by
            (qpat_assum `LENGTH xs = LENGTH ys`
               (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >> decide_tac) >>
          simp[] >> metis_tac[]) >>
      rpt gen_tac >> strip_tac >>
      (conj_tac >- metis_tac[] >>
       CCONTR_TAC >> fs[] >>
       `b = e+(b-e) /\ b-e < LENGTH xs` by decide_tac >>
       `a = d+(b-e)` by metis_tac[] >> decide_tac)) >>
  simp[]
QED

Theorem inl_R_write_memory:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  LENGTH xs = LENGTH ys /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
               inl_memory_demand sites dyn lo {} a' b' ==>
               (a = a' <=> b = b')) /\
  (!k. k < LENGTH xs ==> inl_memory_demand sites dyn lo {} (d+k) (e+k)) /\
  (!k. k < LENGTH xs /\ d+k NOTIN tn'.t_mem ==> EL k xs = EL k ys) /\
  (!a. a NOTIN tn'.t_mem /\ ~(d <= a /\ a < d+LENGTH xs) ==> a NOTIN tn.t_mem) /\
  tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm ==>
  inl_R lo D tn' sites dyn clone_ids
    ((f with if_state := write_memory_with_expansion d xs f.if_state)::rest)
    (write_memory_with_expansion e ys t)
Proof
  strip_tac >>
  `inl_site_memory_agree sites dyn lo tn'.t_mem
     (write_memory_with_expansion d xs f.if_state).vs_memory
     (write_memory_with_expansion e ys t).vs_memory` by
    (irule inl_site_memory_write_slice >> fs[inl_R_def, LET_THM] >> metis_tac[]) >>
  `inl_vars_agree sites dyn
      (f with if_state := write_memory_with_expansion d xs f.if_state)
      (write_memory_with_expansion e ys t) = inl_vars_agree sites dyn f t` by
    simp[inl_vars_agree_def, write_memory_with_expansion_def, lookup_var_def] >>
  `!g. inl_vars_agree sites dyn g (write_memory_with_expansion e ys t) =
       inl_vars_agree sites dyn g t` by
    simp[inl_vars_agree_def, write_memory_with_expansion_def, lookup_var_def] >>
  gvs[inl_R_def, LET_THM, inl_frontier_def, inl_paid_allocas_cons,
      write_memory_with_expansion_def, ld_shared_agree_def]
QED

Theorem inl_mstore_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inst.inst_opcode = MSTORE /\ target.inst_opcode = MSTORE /\
  inst.inst_operands = [d;v] /\ target.inst_operands = [d';v'] /\
  inst.inst_outputs = [] /\
  eval_operand d f.if_state = SOME addr /\ eval_operand d' t = SOME addr' /\
  eval_operand v f.if_state = SOME value /\ eval_operand v' t = SOME value' /\
  word_agree_except (op_taint tn v) value value' /\
  (!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n addr+k) (w2n addr'+k)) /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
               inl_memory_demand sites dyn lo {} a' b' ==>
               (a = a' <=> b = b')) ==>
  ?s' t'. step_inst_base inst f.if_state = OK s' /\ step_inst_base target t = OK t' /\
    inl_R lo D (step_taint inst f.if_state s' tn) sites dyn clone_ids
      ((f with if_state := s')::rest) t'
Proof
  strip_tac >>
  qabbrev_tac `s' = mstore (w2n addr) value f.if_state` >>
  qabbrev_tac `t' = mstore (w2n addr') value' t` >>
  qexistsl_tac [`s'`, `t'`] >>
  `s' = write_memory_with_expansion (w2n addr) (word_to_bytes value T) f.if_state /\
   t' = write_memory_with_expansion (w2n addr') (word_to_bytes value' T) t` by
    simp[Abbr`s'`, Abbr`t'`, mstore_def, write_memory_with_expansion_def,
         byteTheory.LENGTH_word_to_bytes] >>
  qabbrev_tac `tn' = step_taint inst f.if_state s' tn` >>
  `tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
   tn'.t_mem =
     (tn.t_mem DIFF {j | w2n addr <= j /\ j < w2n addr + 32}) UNION
     {w2n addr + k | k IN op_taint tn v}` by
    simp[Abbr`tn'`, step_taint_def, mem_taint_def, written_taint_def, step_writes_def,
         source_memory_write_ranges_def, fixed_source_write_range_def,
         range_bytes_def, frameRelocationMemoryTheory.new_site_bytes_unchanged,
         write_memory_with_expansion_def, store_taint_def, imm_taint_def,
         adopt_reset_def] >>
  `step_inst_base inst f.if_state = OK s' /\ step_inst_base target t = OK t'` by
    simp[step_inst_base_opcode_eqs, exec_write2_def, Abbr`s'`, Abbr`t'`] >>
  asm_rewrite_tac[] >>
  irule inl_R_write_memory >> simp[byteTheory.LENGTH_word_to_bytes] >>
  conj_tac
  >- (fs[word_agree_except_def] >> metis_tac[]) >>
  qexists_tac `tn` >> simp[] >> metis_tac[]
QED

Theorem inl_mcopy_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  inst.inst_opcode = MCOPY /\ target.inst_opcode = MCOPY /\
  inst.inst_operands = [d;r;l] /\ target.inst_operands = [d';r';l'] /\
  eval_operand d f.if_state = SOME dst /\ eval_operand d' t = SOME dst' /\
  eval_operand r f.if_state = SOME src /\ eval_operand r' t = SOME src' /\
  eval_operand l f.if_state = SOME len /\ eval_operand l' t = SOME len /\
  (!k. k < w2n len ==> inl_memory_demand sites dyn lo {}
     (w2n dst+k) (w2n dst'+k)) /\
  (!k. k < w2n len /\ w2n src+k NOTIN tn.t_mem ==>
     inl_memory_demand sites dyn lo tn.t_mem (w2n src+k) (w2n src'+k)) /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
               inl_memory_demand sites dyn lo {} a' b' ==>
               (a = a' <=> b = b')) ==>
  ?s' t'. step_inst_base inst f.if_state = OK s' /\ step_inst_base target t = OK t' /\
    inl_R lo D (step_taint inst f.if_state s' tn) sites dyn clone_ids
      ((f with if_state := s')::rest) t'
Proof
  strip_tac >>
  qabbrev_tac `s' = mcopy (w2n dst) (w2n src) (w2n len) f.if_state` >>
  qabbrev_tac `t' = mcopy (w2n dst') (w2n src') (w2n len) t` >>
  qexistsl_tac [`s'`, `t'`] >>
  `step_inst_base inst f.if_state = OK s' /\ step_inst_base target t = OK t'` by
    simp[step_inst_base_opcode_eqs, Abbr`s'`, Abbr`t'`] >>
  `s' = write_memory_with_expansion (w2n dst)
       (read_memory (w2n src) (w2n len) f.if_state) f.if_state /\
   t' = write_memory_with_expansion (w2n dst')
       (read_memory (w2n src') (w2n len) t) t` by
    simp[Abbr`s'`, Abbr`t'`, mcopy_def, read_memory_def] >>
  qabbrev_tac `tn' = step_taint inst f.if_state s' tn` >>
  `tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm` by
    simp[Abbr`tn'`, step_taint_def, adopt_reset_def, store_taint_def, imm_taint_def] >>
  `tn'.t_mem =
     (tn.t_mem DIFF {j | w2n dst <= j /\ j < w2n dst+w2n len}) UNION
     {w2n dst+k | k < w2n len /\ w2n src+k IN tn.t_mem}` by
    (simp_tac (srw_ss()) [Abbr`tn'`, Abbr`s'`, step_taint_def] >>
     drule_all (Q.INST [`s` |-> `f.if_state`] (SPEC_ALL ld_mem_taint_mcopy)) >>
     simp[]) >>
  asm_rewrite_tac[] >>
  irule inl_R_write_memory >> simp[ld_read_memory_length] >>
  conj_tac
  >- (rpt strip_tac >> simp[ld_read_memory_element] >>
      fs[inl_R_def, LET_THM, inl_site_memory_demand, demand_agree_def] >>
      metis_tac[]) >>
  qexists_tac `tn` >> simp[] >> metis_tac[]
QED

Theorem inl_identity_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  inst_wf inst /\ inst.inst_opcode = target.inst_opcode /\
  MEM inst.inst_opcode [NOP; ASSERT; ASSERT_UNREACHABLE] /\
  LIST_REL (\op op'. eval_operand op f.if_state = eval_operand op' t)
    inst.inst_operands target.inst_operands /\
  step_inst_base inst f.if_state = OK s' ==>
  step_inst_base target t = OK t /\ s' = f.if_state /\
  inl_R lo D (step_taint inst f.if_state s' tn) sites dyn clone_ids
    ((f with <| if_state := s'; if_occ := occurrence_step f.if_owner HP f.if_occ inst s';
       if_prov := step_prov PG f.if_prov inst s' |>)::rest) t
Proof
  strip_tac >>
  `s' = f.if_state /\ step_inst_base target t = OK t` by
    (fs[MEM] >> gvs[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  drule_all ld_joint_identity_annotations >>
  simp[inl_frame_component_equality]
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

Theorem inl_eval_operand:
  inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (case op of Var v => Var (f.if_var v) | _ => op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
        (op_taint (tn with t_var := f.if_tvar) op) x y
Proof
  Cases_on `op` >> simp[eval_operand_def, op_prov_def, op_taint_def] >>
  rpt strip_tac
  >- simp[inl_value_agree_def, word_agree_except_def]
  >- (fs[inl_vars_agree_def, op_taint_def] >> metis_tac[]) >>
  qexists_tac `x` >> fs[inl_value_agree_def, word_agree_except_def] >> metis_tac[]
QED

Theorem inl_same_site_comparisons:
  inl_value_agree sites dyn h1 (SOME (b,z)) {} x y /\
  inl_value_agree sites dyn h2 (SOME (b,z)) {} u v /\
  occurrence_param_ok fl B owners h1 (SOME (b,z)) /\
  occurrence_param_ok fl B owners h2 (SOME (b,z)) /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  ld_dyn_floor_ok fl lo sites FEMPTY /\ 0 < z /\
  (!b c z. FLOOKUP dyn (b,z) = SOME c ==>
    b+z < dimword (:256) /\ c+z < dimword (:256)) /\
  b <= w2n x /\ w2n x <= b+z /\ b <= w2n u /\ w2n u <= b+z ==>
  (x = u <=> y = v) /\ (w2n x < w2n u <=> w2n y < w2n v) /\
  (w2n u < w2n x <=> w2n v < w2n y)
Proof
  strip_tac >>
  `?c. y = x + n2w c - n2w b /\ v = u + n2w c - n2w b /\
       b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (Cases_on `h1` >> Cases_on `h2` >>
     gvs[occurrence_param_ok_def, inl_value_agree_def, ld_value_agree_pointer,
         ld_joint_erasure_def] >>
     res_tac >> gvs[]
     >- (qexists_tac `c` >> simp[] >> irule arithmeticTheory.LESS_MOD >> decide_tac)
     >- (fs[ld_dyn_floor_ok_def] >> `b+z <= fl` by metis_tac[] >> `F` by decide_tac >> fs[])
     >- (fs[ld_dyn_floor_ok_def] >> `b+z <= fl` by metis_tac[] >> `F` by decide_tac >> fs[]) >>
     `x' = x''` by
       (spose_not_then assume_tac >> fs[ld_joint_geometry_def] >>
        `b+z <= b` by metis_tac[] >> decide_tac) >>
     gvs[ld_joint_geometry_def] >>
     qexists_tac `c` >> simp[] >> metis_tac[]) >>
  metis_tac[lower_dload_translate_comparisons]
QED

Theorem inl_eval_copy_operand:
  inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
  eval_operand op f.if_state = SOME x /\
  (!v. op = Var v /\ retpc_var f.if_fn v ==>
       ?y. lookup_var (f.if_var v) t = SOME y) /\
  (!v. op = Var v /\ retpc_var f.if_fn v ==> retpc_var f.if_fn out) ==>
  ?y. eval_operand (case op of Var v => Var (f.if_var v) | _ => op) t = SOME y /\
      (~retpc_var f.if_fn out ==>
       inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
         (op_taint (tn with t_var := f.if_tvar) op) x y)
Proof
  strip_tac >> Cases_on `?v. op = Var v /\ retpc_var f.if_fn v`
  >- (gvs[eval_operand_def] >> metis_tac[]) >>
  mp_tac (SPEC_ALL inl_eval_operand) >> impl_tac >- metis_tac[] >> metis_tac[]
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
  strip_tac >>
  mp_tac (Q.INST [`tn` |-> `entry_taint`] (SPEC_ALL inl_eval_operand)) >>
  impl_tac >- metis_tac[] >>
  Cases_on `op` >> simp[inl_value_agree_def, clone_operand_def, op_prov_def, op_taint_def] >>
  rpt strip_tac >> fs[op_taint_def] >>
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

Theorem inl_R_write_result:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  i.inst_outputs = [v] /\ s' = update_var v x f.if_state /\
  source_memory_write_ranges i f.if_state = [] /\
  ~MEM i.inst_opcode [MSTORE; ISTORE; MCOPY; SSTORE; TSTORE] /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  (~retpc_var f.if_fn v ==>
   inl_value_agree sites dyn (occurrence_out f.if_owner HP f.if_occ i s')
     (out_prov PG f.if_prov i s') (out_taint tn i f.if_state) x y) ==>
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ i s';
         if_prov := step_prov PG f.if_prov i s'; if_tvar := (step_taint i f.if_state s' tn).t_var|>)::rest)
      (update_var (f.if_var v) y t)
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  qabbrev_tac `tn' = step_taint i f.if_state s' tn` >>
  `written_taint tn i f.if_state = {}` by
    (simp[written_taint_def] >> BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  `tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
   tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
   tn'.t_var = tn.t_var |+ (v,out_taint tn i f.if_state)` by
    simp[Abbr`tn'`, step_taint_def, mem_taint_def,
         frameRelocationMemoryTheory.new_site_bytes_unchanged, update_var_def,
         step_writes_def, range_bytes_def, store_taint_def, imm_taint_def,
         adopt_reset_def, set_var_taint_def] >>
  `inl_R lo D tn' sites dyn clone_ids (f::rest) t` by
    (qpat_x_assum `inl_R _ _ tn _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [inl_R_def, LET_THM, ld_shared_agree_def,
       ASSUME ``tn'.t_mem = tn.t_mem``, ASSUME ``tn'.t_stor = tn.t_stor``,
       ASSUME ``tn'.t_trans = tn.t_trans``, ASSUME ``tn'.t_imm = tn.t_imm``] >>
     REWRITE_TAC[]) >>
  irule inl_R_write >>
  simp[INJ_DEF, occurrence_step_def, step_prov_def, set_prov_def,
       FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, op_taint_def, AllCaseEqs()] >>
  Cases_on `occurrence_out f.if_owner HP f.if_occ i s'` >>
  Cases_on `out_prov PG f.if_prov i s'` >>
  gvs[INJ_DEF, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >> metis_tac[]
QED

Triviality inl_clean_value_execution:
  clean_value_shape inst /\ target.inst_opcode = inst.inst_opcode /\
  inst.inst_outputs = [v] /\ target.inst_outputs = [w] /\
  LIST_REL (\a b. !x. eval_operand a s = SOME x ==> eval_operand b t = SOME x)
    inst.inst_operands target.inst_operands /\
  step_inst_base inst s = OK post ==>
  ?x. post = update_var v x s /\ step_inst_base target t = OK (update_var w x t)
Proof
  strip_tac >>
  `LENGTH target.inst_operands = LENGTH inst.inst_operands` by metis_tac[LIST_REL_LENGTH] >>
  qpat_x_assum `clean_value_shape _`
    (mp_tac o REWRITE_RULE [clean_value_shape_def, scalar_binary_opcode_def]) >>
  strip_tac >>
  gvs[LENGTH_EQ_NUM_compute, step_inst_base_opcode_eqs,
      exec_pure1_def, exec_pure2_def, exec_pure3_def, AllCaseEqs()] >>
  qmatch_goalsub_abbrev_tac `update_var v result s` >> qexists_tac `result` >> simp[]
QED

Theorem inl_clean_value_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  clean_value_shape inst /\ target.inst_opcode = inst.inst_opcode /\
  inst.inst_outputs = [v] /\ target.inst_outputs = [f.if_var v] /\
  EVERY (\op. op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\
              op_taint tn op = {}) inst.inst_operands /\
  LIST_REL (\a b. !x. eval_operand a f.if_state = SOME x ==> eval_operand b t = SOME x)
    inst.inst_operands target.inst_operands /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  step_inst_base inst f.if_state = OK s' ==>
  ?t'. step_inst_base target t = OK t' /\
    inl_R lo D (step_taint inst f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ inst s';
         if_prov := step_prov PG f.if_prov inst s'; if_tvar := (step_taint inst f.if_state s'
           tn).t_var|>)::rest) t'
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  drule_all inl_clean_value_execution >> strip_tac >>
  qexists_tac `update_var (f.if_var v) x t` >> simp_tac (srw_ss()) [] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `out_taint tn inst f.if_state = {}` by
    (`step_taint inst f.if_state s' tn = tn with t_var := tn.t_var |+ (v,{})` by
       (PURE_REWRITE_TAC [ASSUME ``s' = update_var v x f.if_state``] >>
        irule clean_value_taint >> simp[EVERY_MEM] >> fs[EVERY_MEM]) >>
     qpat_x_assum `step_taint _ _ _ _ = _` (mp_tac o Q.AP_TERM `\a. FLOOKUP a.t_var v`) >>
     simp[step_taint_def, set_var_taint_def, FLOOKUP_UPDATE]) >>
  `!G. EVERY (\op. op_prov G op = NONE) inst.inst_operands ==>
       first_prov G inst.inst_operands = NONE` by
    (POP_ASSUM_LIST (K ALL_TAC) >> gen_tac >>
     qspec_tac (`inst.inst_operands`, `ops`) >> Induct >> simp[first_prov_def]) >>
  mp_tac (Q.INST [`i` |-> `inst`, `y` |-> `x`] (SPEC_ALL inl_R_write_result)) >>
  simp[LET_THM, inl_value_agree_def] >>
  qpat_x_assum `clean_value_shape _` mp_tac >>
  simp[clean_value_shape_def, scalar_binary_opcode_def] >> strip_tac >>
  simp[occurrence_out_def, out_prov_def, source_memory_write_ranges_def,
       word_agree_except_def] >>
  fs[EVERY_MEM]
QED

Triviality inl_affine_value:
  inl_value_agree sites dyn h g {} x y ==>
  inl_value_agree sites dyn h g {} (x + z) (y + z) /\
  inl_value_agree sites dyn h g {} (z + x) (z + y) /\
  inl_value_agree sites dyn h g {} (x - z) (y - z)
Proof
  `!x y:bytes32. x + y = y + x` by simp[WORD_ADD_COMM] >>
  `!h g. inl_value_agree sites dyn h g {} x y ==>
     inl_value_agree sites dyn h g {} (x + z) (y + z) /\
     inl_value_agree sites dyn h g {} (x - z) (y - z)` suffices_by
    metis_tac[] >>
  Cases >> Cases
  >- (simp[inl_value_agree_def] >> disch_then (assume_tac o MATCH_MP word_agree_except_empty) >>
      simp[word_agree_except_def])
  >- (PairCases_on `x'` >> simp[inl_value_agree_def] >>
      rpt strip_tac >> gvs[lower_dload_translate_add, lower_dload_translate_sub])
  >> simp[inl_value_agree_def, ld_value_agree_pointer] >>
  rpt strip_tac >> gvs[lower_dload_translate_add, lower_dload_translate_sub] >>
  metis_tac[]
QED

Theorem inl_affine_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [a;b] /\ j.inst_operands = [a';b'] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
  eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
  eval_operand a' t = SOME y /\ eval_operand b' t = SOME w /\
  inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y /\
  inl_value_agree sites dyn (op_prov f.if_occ b) (op_prov f.if_prov b) {} z w /\
  (op_prov f.if_occ b = NONE /\ op_prov f.if_prov b = NONE \/
   i.inst_opcode = ADD /\ op_prov f.if_occ a = NONE /\ op_prov f.if_prov a = NONE) /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  step_inst_base i f.if_state = OK s' ==>
  ?t'. step_inst_base j t = OK t' /\
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ i s';
         if_prov := step_prov PG f.if_prov i s'; if_tvar := (step_taint i f.if_state s'
           tn).t_var|>)::rest) t'
Proof
  `!a b. inl_value_agree sites dyn NONE NONE {} a b ==> a = b` by
    simp[inl_value_agree_def, word_agree_except_empty] >>
  rpt strip_tac >>
  (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
   asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, exec_pure2_def, LET_THM] >>
   strip_tac >>
   qmatch_asmsub_abbrev_tac `update_var v result f.if_state` >>
   qmatch_goalsub_abbrev_tac `update_var (f.if_var v) result' t` >>
   mp_tac (Q.INST [`x` |-> `result`, `y` |-> `result'`] (SPEC_ALL inl_R_write_result)) >>
   impl_tac
   >- (simp[source_memory_write_ranges_def, occurrence_out_def, out_prov_def,
            first_prov_def, out_taint_def] >>
       fs[Abbr`result`, Abbr`result'`, ETA_THM] >>
       metis_tac[inl_affine_value]) >>
   simp[LET_THM, Abbr`result`, Abbr`result'`])
QED

Theorem inl_compare_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  MEM i.inst_opcode [EQ; LT; GT] /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [a;b] /\ j.inst_operands = [a';b'] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
  eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
  eval_operand a' t = SOME y /\ eval_operand b' t = SOME w /\
  (x = z <=> y = w) /\ (w2n x < w2n z <=> w2n y < w2n w) /\
  (w2n z < w2n x <=> w2n w < w2n y) /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  step_inst_base i f.if_state = OK s' ==>
  ?t'. step_inst_base j t = OK t' /\
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ i s';
         if_prov := step_prov PG f.if_prov i s'; if_tvar := (step_taint i f.if_state s'
           tn).t_var|>)::rest) t'
Proof
  simp_tac (srw_ss()) [LET_THM, MEM] >> strip_tac >>
  (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
   asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, exec_pure2_def,
                           arithmeticTheory.GREATER_DEF] >>
   strip_tac >>
   qmatch_goalsub_abbrev_tac `update_var (f.if_var v) result t` >>
   mp_tac (Q.INST [`x` |-> `result`, `y` |-> `result`] (SPEC_ALL inl_R_write_result)) >>
   impl_tac
   >- (simp[source_memory_write_ranges_def, inl_value_agree_def, occurrence_out_def,
          out_prov_def, out_taint_def, word_agree_except_def] >>
       fs[Abbr`result`]) >>
   simp[LET_THM])
QED

Theorem inl_masked_binary_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  MEM i.inst_opcode [SHL; SHR; SAR; MUL] /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [a;b] /\ j.inst_operands = [a';b'] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
  eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
  eval_operand a' t = SOME y /\ eval_operand b' t = SOME w /\
  word_agree_except (op_taint tn a) x y /\ word_agree_except (op_taint tn b) z w /\
  (i.inst_opcode <> MUL ==> x = y) /\
  (i.inst_opcode = MUL ==>
    (op_taint tn a = {} \/ (op_taint tn b = {} /\ (z = 0w \/ z = 1w))) /\
    (op_taint tn b = {} \/ (op_taint tn a = {} /\ (x = 0w \/ x = 1w)))) /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  step_inst_base i f.if_state = OK s' ==>
  ?t'. step_inst_base j t = OK t' /\
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ i s';
         if_prov := step_prov PG f.if_prov i s'; if_tvar := (step_taint i f.if_state s'
           tn).t_var|>)::rest) t'
Proof
  simp_tac (srw_ss()) [LET_THM, MEM] >> strip_tac >>
  (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
   asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, exec_pure2_def] >>
   strip_tac >>
   qmatch_asmsub_abbrev_tac `update_var v result f.if_state` >>
   qmatch_goalsub_abbrev_tac `update_var (f.if_var v) result' t` >>
   mp_tac (Q.INST [`x` |-> `result`, `y` |-> `result'`] (SPEC_ALL inl_R_write_result)) >>
   impl_tac
   >- (simp[source_memory_write_ranges_def, inl_value_agree_def, occurrence_out_def,
          out_prov_def, out_taint_def] >>
       fs[Abbr`result`, Abbr`result'`] >>
       strip_tac >>
       FIRST [irule word_agree_except_shl, irule word_agree_except_shr,
              irule word_agree_except_sar, irule word_agree_except_selector_mul] >>
       fs[]) >>
   simp[LET_THM, Abbr`result`, Abbr`result'`])
QED

Theorem inl_read0_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  is_read0_opcode i.inst_opcode /\ i.inst_opcode <> GAS /\ i.inst_opcode <> MEMTOP /\
  j.inst_opcode = i.inst_opcode /\ i.inst_operands = [] /\ j.inst_operands = [] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  step_inst_base i f.if_state = OK s' ==>
  ?t'. step_inst_base j t = OK t' /\
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ i s';
         if_prov := step_prov PG f.if_prov i s'; if_tvar := (step_taint i f.if_state s'
           tn).t_var|>)::rest) t'
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  qpat_assum `inl_R _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  drule ld_shared_account_observations >> strip_tac >>
  fs[is_read0_opcode_def] >>
  (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
   asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, exec_read0_def] >>
   strip_tac >>
   qmatch_goalsub_abbrev_tac `update_var (f.if_var v) result t` >>
   mp_tac (Q.INST [`x` |-> `result`, `y` |-> `result`] (SPEC_ALL inl_R_write_result)) >>
   impl_tac
   >- (simp[source_memory_write_ranges_def, inl_value_agree_def, occurrence_out_def,
          out_prov_def, ld_out_taint_default, word_agree_except_def] >>
       metis_tac[]) >>
   simp[LET_THM])
QED

Theorem inl_read1_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  MEM i.inst_opcode [DLOAD; BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE;
                     EXTCODEHASH; CALLDATALOAD] /\
  j.inst_opcode = i.inst_opcode /\ i.inst_operands = [a] /\ j.inst_operands = [b] /\
  eval_operand a f.if_state = SOME x /\ eval_operand b t = SOME x /\
  i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  step_inst_base i f.if_state = OK s' ==>
  ?t'. step_inst_base j t = OK t' /\
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ i s';
         if_prov := step_prov PG f.if_prov i s'; if_tvar := (step_taint i f.if_state s'
           tn).t_var|>)::rest) t'
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  qpat_assum `inl_R _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  drule ld_shared_account_observations >> strip_tac >>
  fs[MEM] >>
  (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
   asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, exec_read1_def, LET_THM] >>
   strip_tac >>
   qmatch_goalsub_abbrev_tac `update_var (f.if_var v) result t` >>
   mp_tac (Q.INST [`x` |-> `result`, `y` |-> `result`] (SPEC_ALL inl_R_write_result)) >>
   impl_tac
   >- (simp[source_memory_write_ranges_def, inl_value_agree_def, occurrence_out_def,
          out_prov_def, ld_out_taint_default, word_agree_except_def] >>
       metis_tac[]) >>
   simp[LET_THM])
QED

Theorem inl_gas_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  i.inst_opcode = GAS /\ j.inst_opcode = GAS /\ i.inst_operands = [] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  step_inst_base i f.if_state = OK s' ==>
  ?t'. step_inst_base j t = OK t' /\
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ i s';
         if_prov := step_prov PG f.if_prov i s'; if_tvar := (step_taint i f.if_state s'
           tn).t_var|>)::rest) t'
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  `f.if_state.vs_gas_readings = t.vs_gas_readings` by
    fs[inl_R_def, LET_THM, ld_shared_agree_def] >>
  `?value rs.
     s' = update_var v value (f.if_state with vs_gas_readings := rs) /\
     step_inst_base j t = OK (update_var (f.if_var v) value (t with vs_gas_readings := rs))` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_gas_def] >>
     Cases_on `t.vs_gas_readings` >> simp[venom_state_component_equality] >>
     metis_tac[]) >>
  qexists_tac `update_var (f.if_var v) value (t with vs_gas_readings := rs)` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qabbrev_tac `f0 = f with if_state := f.if_state with vs_gas_readings := rs` >>
  `inl_R lo D tn sites dyn clone_ids (f0::rest) (t with vs_gas_readings := rs)` by
    (fs[Abbr`f0`, inl_R_def, LET_THM, inl_frontier_def, inl_paid_allocas_cons,
        inl_vars_agree_def, lookup_var_def, ld_shared_agree_def, EVERY_MEM] >>
     metis_tac[]) >>
  `step_taint i f0.if_state s' tn = step_taint i f.if_state s' tn` by
    simp[Abbr`f0`, step_taint_def, mem_taint_def, written_taint_def, out_taint_def,
         new_site_bytes_def, step_writes_def, source_memory_write_ranges_def,
         range_bytes_def, store_taint_def, adopt_reset_def, imm_taint_def] >>
  mp_tac (Q.INST [`t` |-> `t with vs_gas_readings := rs`, `f` |-> `f0`,
                  `x` |-> `value`, `y` |-> `value`] (SPEC_ALL inl_R_write_result)) >>
  impl_tac
  >- (simp[Abbr`f0`, source_memory_write_ranges_def, inl_value_agree_def,
           occurrence_out_def, out_prov_def, out_taint_def, word_agree_except_def] >>
      metis_tac[]) >>
  simp[LET_THM, Abbr`f0`]
QED

Theorem inl_mload_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  i.inst_opcode = MLOAD /\ j.inst_opcode = MLOAD /\
  i.inst_operands = [a] /\ j.inst_operands = [b] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
  eval_operand a f.if_state = SOME x /\ eval_operand b t = SOME y /\
  (!k. k < 32 /\ w2n x+k NOTIN tn.t_mem ==>
    inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)) /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) ==>
  ?s' t'. step_inst_base i f.if_state = OK s' /\ step_inst_base j t = OK t' /\
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ i s';
         if_prov := step_prov PG f.if_prov i s'; if_tvar := (step_taint i f.if_state s'
           tn).t_var|>)::rest) t'
Proof
  strip_tac >>
  qabbrev_tac `s' = update_var v (mload (w2n x) f.if_state) f.if_state` >>
  qabbrev_tac `t' = update_var (f.if_var v) (mload (w2n y) t) t` >>
  qexistsl_tac [`s'`, `t'`] >>
  `step_inst_base i f.if_state = OK s' /\ step_inst_base j t = OK t'` by
    simp[step_inst_base_opcode_eqs, exec_read1_def, Abbr`s'`, Abbr`t'`] >>
  simp[LET_THM] >>
  `word_agree_except (mem_word_taint tn.t_mem (w2n x))
     (mload (w2n x) f.if_state) (mload (w2n y) t)` by
    (irule demand_agree_mload >>
     qexists_tac `inl_memory_demand sites dyn lo tn.t_mem` >>
     fs[inl_R_def, LET_THM, inl_site_memory_demand, mem_word_taint_def] >>
     metis_tac[]) >>
  simp_tac (srw_ss()) [Abbr`t'`] >>
  mp_tac (Q.INST [`x` |-> `mload (w2n x) f.if_state`, `y` |-> `mload (w2n y) t`,
     `s'` |-> `s'`] (SPEC_ALL inl_R_write_result)) >>
  simp[LET_THM, Abbr`s'`, source_memory_write_ranges_def,
       out_taint_def, occurrence_out_def, out_prov_def, inl_value_agree_def]
QED

Theorem inl_assign_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  MEM i (fn_insts f.if_fn) /\ i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
  i.inst_operands = [a] /\
  j.inst_operands = [case a of Var u => Var (f.if_var u) | _ => a] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
  eval_operand a f.if_state = SOME x /\
  (!u w. lookup_var u f.if_state = SOME w /\ retpc_var f.if_fn u ==>
         ?y. lookup_var (f.if_var u) t = SOME y) /\
  INJ f.if_var UNIV UNIV /\
  (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) ==>
  ?s' t'. step_inst_base i f.if_state = OK s' /\ step_inst_base j t = OK t' /\
    inl_R lo D (step_taint i f.if_state s' tn) sites dyn clone_ids
      ((f with <|if_state := s';
         if_occ := occurrence_step f.if_owner HP f.if_occ i s';
         if_prov := step_prov PG f.if_prov i s'; if_tvar := (step_taint i f.if_state s'
           tn).t_var|>)::rest) t'
Proof
  strip_tac >>
  `inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels` by
    fs[inl_R_def, LET_THM] >>
  mp_tac (Q.INST [`op` |-> `a`, `out` |-> `v`] (SPEC_ALL inl_eval_copy_operand)) >>
  impl_tac
  >- (simp[eval_operand_def] >> rpt strip_tac >> gvs[eval_operand_def] >>
      metis_tac[retpc_assign_classification]) >>
  disch_then (qx_choose_then `y` strip_assume_tac) >>
  qexistsl_tac [`update_var v x f.if_state`, `update_var (f.if_var v) y t`] >>
  simp[step_inst_base_opcode_eqs, LET_THM] >>
  mp_tac (Q.INST [`s'` |-> `update_var v x f.if_state`] (SPEC_ALL inl_R_write_result)) >>
  simp[LET_THM, source_memory_write_ranges_def, out_taint_def,
       occurrence_out_def, out_prov_def, first_prov_def, ETA_THM] >>
  Cases_on `a` >> gvs[op_taint_def]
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

Triviality inl_site_memory_agree_mono:
  inl_site_memory_agree sites dyn lo mask sm tm /\ mask SUBSET mask' ==>
  inl_site_memory_agree sites dyn lo mask' sm tm
Proof
  simp[inl_site_memory_agree_def, SUBSET_DEF] >>
  metis_tac[ld_memory_agree_mono, SUBSET_DEF]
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

Triviality inl_site_memory_agree_add_site:
  inl_site_memory_agree sites dyn lo mask sm tm /\ mask SUBSET mask' /\
  ((?j. j < z /\ b+j NOTIN mask') ==>
   FLOOKUP sites id = SOME (b,c,z)) ==>
  inl_site_memory_agree (sites |+ (id,(b,c,z))) dyn lo mask' sm tm
Proof
  simp[inl_site_memory_agree_def, ld_memory_agree_def, SUBSET_DEF,
       FLOOKUP_UPDATE] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Triviality inl_exec_alloca_cache:
  inst.inst_outputs = [v] ==>
  ?b z s0.
    exec_alloca inst s (sz:bytes32) = OK (update_var v (n2w b) s0) /\
    s0 = s with <|vs_allocas := s.vs_allocas |+ (inst.inst_id,(b,z));
                  vs_alloca_next :=
                    if inst.inst_id IN FDOM s.vs_allocas then s.vs_alloca_next
                    else s.vs_alloca_next + w2n sz|> /\
    (!a k. FLOOKUP s.vs_allocas inst.inst_id = SOME (a,k) ==> b = a /\ z = k) /\
    (FLOOKUP s.vs_allocas inst.inst_id = NONE ==> b = s.vs_alloca_next /\ z = w2n sz) /\
    s.vs_allocas SUBMAP s0.vs_allocas
Proof
  strip_tac >> Cases_on `FLOOKUP s.vs_allocas inst.inst_id`
  >- (qexistsl_tac [`s.vs_alloca_next`, `w2n sz`] >>
      fs[FLOOKUP_DEF, AllCaseEqs()] >>
      simp[exec_alloca_def, FLOOKUP_DEF, SUBMAP_FLOOKUP_EQN, FLOOKUP_UPDATE] >>
      metis_tac[]) >>
  PairCases_on `x` >> qexistsl_tac [`x0`, `x1`, `s`] >>
  fs[FLOOKUP_DEF, AllCaseEqs()] >> simp[exec_alloca_def, FLOOKUP_DEF] >>
  `s.vs_allocas |+ (inst.inst_id,(x0,x1)) = s.vs_allocas`
    by (irule FUPDATE_ELIM >> simp[]) >>
  simp[]
QED

Triviality inl_vars_agree_extend_maps:
  inl_vars_agree sites dyn f t /\ sites SUBMAP next /\ dyn SUBMAP next_dyn /\
  f'.if_state.vs_vars = f.if_state.vs_vars /\ t'.vs_vars = t.vs_vars /\
  f'.if_fn = f.if_fn /\ f'.if_var = f.if_var /\
  f'.if_occ = f.if_occ /\ f'.if_prov = f.if_prov /\ f'.if_tvar = f.if_tvar ==>
  inl_vars_agree next next_dyn f' t'
Proof
  simp[inl_vars_agree_def, lookup_var_def, SUBMAP_FLOOKUP_EQN] >>
  rpt strip_tac >> res_tac >> qexists_tac `y` >> simp[] >>
  Cases_on `FLOOKUP f.if_occ v` >> fs[inl_value_agree_def, ld_value_agree_def]
  >- (Cases_on `FLOOKUP f.if_prov v` >> gvs[] >>
      rename1 `FLOOKUP f.if_prov v = SOME span` >>
      PairCases_on `span` >> fs[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem inl_alloca_step:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  inst.inst_opcode = ALLOCA /\ inst.inst_operands = [Lit sz] /\
  inst.inst_outputs = [v] /\
  target.inst_opcode = ALLOCA /\ target.inst_operands = [Lit sz] /\
  target.inst_outputs = [f.if_var v] /\ target.inst_id = f.if_alloca_id inst.inst_id /\
  (!u. f.if_var u = f.if_var v ==> u = v) /\
  (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  (FLOOKUP f.if_state.vs_allocas inst.inst_id = NONE ==>
    FLOOKUP sites (f.if_owner,inst.inst_id) = NONE /\
    target.inst_id NOTIN inl_paid_allocas (f::fs) /\
    !c z. FLOOKUP t.vs_allocas target.inst_id = SOME (c,z) ==> z = w2n sz) ==>
  ?s' t' b c z.
    step_inst_base inst f.if_state = OK s' /\ step_inst_base target t = OK t' /\
    FLOOKUP s'.vs_allocas inst.inst_id = SOME (b,z) /\
    FLOOKUP t'.vs_allocas target.inst_id = SOME (c,z) /\
    inl_R lo D (step_taint inst f.if_state s' tn) (sites |+ ((f.if_owner,inst.inst_id),(b,c,z))) dyn
      clone_ids
      ((f with <|if_state := s';
                 if_occ := f.if_occ |+ (v,(f.if_owner,inst.inst_id));
                 if_prov := f.if_prov |+ (v,(b,z));
                 if_tvar := (step_taint inst f.if_state s' tn).t_var|>)::fs) t'
Proof
  strip_tac >>
  mp_tac (Q.INST [`s` |-> `f.if_state`] (SPEC_ALL inl_exec_alloca_cache)) >>
  impl_tac >- (asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`b`, `z`, `s0`] strip_assume_tac) >>
  mp_tac (Q.INST [`inst` |-> `target`, `s` |-> `t`,
                  `v` |-> `f.if_var v`] (SPEC_ALL inl_exec_alloca_cache)) >>
  impl_tac >- (asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`c`, `q`, `t0`] strip_assume_tac) >>
  qabbrev_tac `s' = update_var v (n2w b) s0` >>
  qabbrev_tac `t' = update_var (f.if_var v) (n2w c) t0` >>
  qabbrev_tac `tn' = step_taint inst f.if_state s' tn` >>
  qabbrev_tac `key = (f.if_owner,inst.inst_id)` >>
  `exec_alloca inst f.if_state sz = OK s' /\ exec_alloca target t sz = OK t'`
    by metis_tac[] >>
  qpat_assum `inl_R _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  `z = q /\ (inst.inst_id IN FDOM f.if_state.vs_allocas ==>
     FLOOKUP sites key = SOME (b,c,z))` by
    (Cases_on `FLOOKUP f.if_state.vs_allocas inst.inst_id`
     >- (`inst.inst_id NOTIN FDOM f.if_state.vs_allocas` by
           (qpat_assum `FLOOKUP f.if_state.vs_allocas inst.inst_id = NONE`
              (mp_tac o REWRITE_RULE [FLOOKUP_DEF]) >>
            Cases_on `inst.inst_id IN FDOM f.if_state.vs_allocas` >> simp[]) >>
         Cases_on `FLOOKUP t.vs_allocas target.inst_id`
         >- fs[] >>
         PairCases_on `x` >> fs[]) >>
     PairCases_on `x` >> fs[] >>
     qpat_assum `!aid b z. FLOOKUP f.if_state.vs_allocas aid = _ ==> _`
       (qspecl_then [`inst.inst_id`, `x0`, `x1`] mp_tac) >>
     simp[Abbr`key`] >> metis_tac[]) >>
  qabbrev_tac `sites' = sites |+ (key,(b,c,z))` >>
  `sites SUBMAP sites'` by
    (Cases_on `FLOOKUP f.if_state.vs_allocas inst.inst_id` >>
     fs[] >> simp[Abbr`sites'`, SUBMAP_FLOOKUP_EQN, FLOOKUP_UPDATE] >>
     rw[] >> fs[FLOOKUP_DEF]) >>
  `inl_site_memory_agree sites' dyn lo tn'.t_mem
      f.if_state.vs_memory t.vs_memory` by
    (qunabbrev_tac `sites'` >> irule inl_site_memory_agree_add_site >>
     reverse conj_tac >- (qexists_tac `tn.t_mem` >> simp[] >>
       simp[Abbr`tn'`, step_taint_def] >>
       Cases_on `FLOOKUP f.if_state.vs_allocas inst.inst_id` >>
       metis_tac[exec_alloca_fresh_taint, exec_alloca_cached_taint, SUBSET_REFL,
                 SUBSET_UNION]) >>
     simp[Abbr`tn'`, step_taint_def] >>
     Cases_on `FLOOKUP f.if_state.vs_allocas inst.inst_id`
     >- (drule_all exec_alloca_fresh_taint >>
         disch_then (qspec_then `tn` (fn th => PURE_ONCE_REWRITE_TAC [th])) >>
         qpat_assum `NONE = NONE ==> b = _ /\ z = _`
           (mp_tac o SIMP_RULE (srw_ss()) []) >>
         qpat_assum `z = q` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
     `inst.inst_id IN FDOM f.if_state.vs_allocas` by
       (qpat_assum `FLOOKUP f.if_state.vs_allocas inst.inst_id = SOME _`
          (mp_tac o REWRITE_RULE [FLOOKUP_DEF]) >>
        Cases_on `inst.inst_id IN FDOM f.if_state.vs_allocas` >> simp[]) >>
     disch_tac >> qpat_assum `inst.inst_id IN FDOM _ ==> _`
       (fn th => mp_tac (MP th (ASSUME (lhand (concl th))))) >>
     qpat_assum `z = q` (fn th => PURE_REWRITE_TAC [th]) >> DISCH_THEN ACCEPT_TAC) >>
  `inl_frontier ((f with if_state := s')::fs) s' t'` by
    (irule (INST_TYPE [alpha |-> ``:256``] inl_alloca_frontier_step) >>
     qexistsl_tac [`D`, `clone_ids`, `dyn`, `inst`, `lo`, `sites`, `sz`, `t`,
       `target`, `tn`] >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  qexistsl_tac [`s'`, `t'`, `b`, `c`, `z`] >>
  conj_tac
  >- (PURE_ONCE_REWRITE_TAC [MATCH_MP (inl_step_opcode ``ALLOCA``)
                               (ASSUME ``inst.inst_opcode = ALLOCA``)] >>
      asm_rewrite_tac[] >> simp[eval_operand_def]) >>
  conj_tac
  >- (PURE_ONCE_REWRITE_TAC [MATCH_MP (inl_step_opcode ``ALLOCA``)
                               (ASSUME ``target.inst_opcode = ALLOCA``)] >>
      asm_rewrite_tac[] >> simp[eval_operand_def]) >>
  `s'.vs_allocas = s0.vs_allocas /\ t'.vs_allocas = t0.vs_allocas` by
    simp[Abbr`s'`, Abbr`t'`, update_var_def] >>
  conj_tac >- simp[FLOOKUP_UPDATE] >>
  conj_tac >- simp[FLOOKUP_UPDATE] >>
  PURE_REWRITE_TAC [LET_THM] >>
  `tn' = step_taint inst f.if_state s' tn` by simp[Abbr`tn'`] >>
  `sites' = sites |+ (key,(b,c,z))` by simp[Abbr`sites'`] >>
  qpat_x_assum `tn' = _` (fn tn_eq => qpat_x_assum `sites' = _` (fn sites_eq =>
    PURE_ONCE_REWRITE_TAC [GSYM tn_eq,GSYM sites_eq])) >>
  `s0.vs_allocas = f.if_state.vs_allocas |+ (inst.inst_id,(b,z)) /\
   t0.vs_allocas = t.vs_allocas |+ (target.inst_id,(c,z))` by simp[] >>
  qabbrev_tac `f0 = f with if_state := s0` >>
  `inl_R lo D tn' sites' dyn clone_ids (f0::fs) t0` by
    (simp_tac (srw_ss()) [inl_R_def, LET_THM] >>
     `inl_paid_allocas (f0::fs) = target.inst_id INSERT inl_paid_allocas (f::fs)` by
       simp[Abbr`f0`, inl_paid_allocas_cons, IMAGE_INSERT, INSERT_UNION_EQ] >>
     `FDOM t0.vs_allocas DIFF inl_paid_allocas (f0::fs) =
      FDOM t.vs_allocas DIFF (target.inst_id INSERT inl_paid_allocas (f::fs))` by
       (simp[EXTENSION] >> metis_tac[]) >>
     `FDOM t0.vs_allocas DIFF inl_paid_allocas (f0::fs) SUBSET clone_ids` by
       (qpat_x_assum `FDOM t.vs_allocas DIFF _ SUBSET _` mp_tac >>
        asm_rewrite_tac[] >>
        POP_ASSUM_LIST (K ALL_TAC) >> SET_TAC[]) >>
     `inl_frontier (f0::fs) s0 t0` by
       (qpat_assum `inl_frontier ((f with if_state := s')::fs) s' t'` mp_tac >>
        simp_tac (srw_ss()) [inl_frontier_def, Abbr`f0`, Abbr`s'`, Abbr`t'`,
             update_var_def, inl_paid_allocas_cons]) >>
     `inl_vars_agree sites' dyn f0 t0` by
       (irule (SIMP_RULE (srw_ss()) []
           (Q.INST [`next_dyn` |-> `dyn`] inl_vars_agree_extend_maps)) >> simp[Abbr`f0`] >>
        metis_tac[]) >>
     simp_tac (srw_ss()) [EVERY_MEM, Abbr`f0`] >>
     MAP_EVERY (fn pat => qpat_assum pat (fn th => PURE_REWRITE_TAC [th]))
       [`LENGTH fs <= 1`, `inl_vars_agree sites' dyn (f with if_state := s0) t0`,
        `inl_frontier ((f with if_state := s0)::fs) s0 t0`,
        `FDOM t0.vs_allocas DIFF _ SUBSET clone_ids`] >>
     REWRITE_TAC [] >> rpt conj_tac
     >- (rpt strip_tac >>
         Cases_on `aid = inst.inst_id`
         >- (qexists_tac `c` >>
             qpat_x_assum `FLOOKUP s0.vs_allocas aid = _` mp_tac >>
             simp_tac (srw_ss()) [Abbr`key`, Abbr`sites'`, FLOOKUP_UPDATE,
                ASSUME ``aid = inst.inst_id``,
                ASSUME ``target.inst_id = f.if_alloca_id inst.inst_id``,
                ASSUME ``s0.vs_allocas = f.if_state.vs_allocas |+ (inst.inst_id,(b,z))``,
                ASSUME ``t0.vs_allocas = t.vs_allocas |+ (target.inst_id,(c,z))``]) >>
         `FLOOKUP f.if_state.vs_allocas aid = SOME (b',z')` by
           (qpat_assum `FLOOKUP s0.vs_allocas aid = _` mp_tac >>
            simp_tac (srw_ss()) [FLOOKUP_UPDATE, ASSUME ``aid <> inst.inst_id``,
              ASSUME ``s0.vs_allocas = f.if_state.vs_allocas |+ (inst.inst_id,(b,z))``]) >>
         qpat_assum `!aid b z. FLOOKUP f.if_state.vs_allocas aid = _ ==> _`
           (qspecl_then [`aid`, `b'`, `z'`] (drule_then strip_assume_tac)) >>
         metis_tac[SUBMAP_FLOOKUP_EQN])
     >- (gen_tac >> strip_tac >> qpat_assum `EVERY _ fs`
           (drule_then (strip_assume_tac o BETA_RULE) o REWRITE_RULE [EVERY_MEM]) >>
         conj_tac >- (irule (SIMP_RULE (srw_ss()) []
           (Q.INST [`next_dyn` |-> `dyn`] inl_vars_agree_extend_maps)) >> simp[] >> metis_tac[]) >>
         rpt strip_tac >>
         qpat_assum `!aid b z. FLOOKUP f'.if_state.vs_allocas aid = _ ==> _`
           drule >> strip_tac >> qexists_tac `c'` >>
         metis_tac[SUBMAP_FLOOKUP_EQN])
     >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac[]
     >> fs[Abbr`tn'`, step_taint_def, adopt_reset_def,
           store_taint_def, imm_taint_def, ld_shared_agree_def] >>
     PURE_ONCE_REWRITE_TAC [GSYM (ASSUME ``f.if_state.vs_call_ctx = t.vs_call_ctx``)] >>
     asm_rewrite_tac[]) >>
  qabbrev_tac `f' = f with <|if_state := s'; if_occ := f.if_occ |+ (v,key);
                             if_prov := f.if_prov |+ (v,(b,z)); if_tvar := tn'.t_var|>` >>
  mp_tac (Q.INST [`f` |-> `f0`, `t` |-> `t0`, `f'` |-> `f'`,
                  `sites` |-> `sites'`, `tn` |-> `tn'`,
                  `x` |-> `n2w b`, `y` |-> `n2w c`] (SPEC_ALL inl_R_write)) >>
  impl_tac
  >- (qpat_assum `inl_R _ _ _ _ _ _ (f0::fs) t0` (fn th => PURE_REWRITE_TAC [th]) >>
      simp_tac (srw_ss()) [Abbr`f0`, Abbr`f'`, Abbr`s'`, Abbr`tn'`, step_taint_def,
        set_var_taint_def, FLOOKUP_UPDATE, inl_value_agree_def,
        ld_value_agree_def, Abbr`sites'`] >>
      asm_rewrite_tac[] >>
      simp_tac (srw_ss()) [LET_THM, FLOOKUP_UPDATE] >>
      ONCE_REWRITE_TAC [WORD_ADD_COMM] >> REWRITE_TAC [WORD_ADD_SUB]) >>
  simp_tac (srw_ss()) [Abbr`f0`, Abbr`t'`, Abbr`f'`]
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
  ?s' t'.
    step_inst_base inst s = OK s' /\ step_inst_base target t = OK t' /\
    lookup_var v s' = SOME s.vs_fmp /\ lookup_var w t' = SOME t.vs_fmp /\
    w2n s'.vs_fmp = w2n s.vs_fmp + (ceil32 (w2n sz)) /\
    w2n t'.vs_fmp = w2n t.vs_fmp + (ceil32 (w2n sz)) /\
    w2n s'.vs_fmp <= w2n t'.vs_fmp /\
    s'.vs_memory = s.vs_memory /\ t'.vs_memory = t.vs_memory
Proof
  strip_tac >> gs[dalloca_no_wrap_def] >>
  `w2n s.vs_fmp + ceil32 (w2n sz) < dimword (:256)` by decide_tac >>
  PURE_ONCE_REWRITE_TAC
    (map (MATCH_MP (inl_step_opcode ``DALLOCA``))
      [ASSUME ``inst.inst_opcode = DALLOCA``, ASSUME ``target.inst_opcode = DALLOCA``]) >>
  simp[update_var_def, lookup_var_def, FLOOKUP_UPDATE,
       word_add_def, w2n_n2w, arithmeticTheory.LESS_MOD] >>
  decide_tac
QED

Theorem inl_dalloca_relation_step:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  inst.inst_opcode = DALLOCA /\ inst.inst_operands = [op] /\
  inst.inst_outputs = [v] /\ eval_operand op f.if_state = SOME sz /\
  target.inst_opcode = DALLOCA /\ target.inst_operands = [rop] /\
  target.inst_outputs = [f.if_var v] /\ eval_operand rop t = SOME sz /\
  dalloca_no_wrap target t /\ f.if_tvar = tn.t_var /\
  (!u. f.if_var u = f.if_var v ==> u = v) /\
  (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
  (ceil32 (w2n sz) <> 0 ==>
   FLOOKUP dyn (w2n f.if_state.vs_fmp,ceil32 (w2n sz)) = NONE) ==>
  ?s' t'.
    step_inst_base inst f.if_state = OK s' /\ step_inst_base target t = OK t' /\
    inl_R lo D (step_taint inst f.if_state s' tn) sites (if (ceil32 (w2n sz)) = 0 then dyn else dyn |+
      (((w2n f.if_state.vs_fmp),(ceil32 (w2n sz))),(w2n t.vs_fmp))) clone_ids
      ((f with <|if_state := s'; if_occ := occurrence_step f.if_owner HP f.if_occ inst s';
                 if_prov := step_prov PG f.if_prov inst s'; if_tvar := (step_taint inst f.if_state s'
                   tn).t_var|>)::fs) t'
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  qabbrev_tac `s = f.if_state` >>
  qabbrev_tac `z = ceil32 (w2n (sz:bytes32))` >>
  qabbrev_tac `b = w2n s.vs_fmp` >>
  qabbrev_tac `c = w2n t.vs_fmp` >>
  qabbrev_tac `dyn' = if z = 0 then dyn else dyn |+ ((b,z),c)` >>
  qabbrev_tac `s0 = s with vs_fmp := s.vs_fmp + n2w z` >>
  qabbrev_tac `t0 = t with vs_fmp := t.vs_fmp + n2w z` >>
  qabbrev_tac `s' = update_var v s.vs_fmp s0` >>
  qabbrev_tac `t' = update_var (f.if_var v) t.vs_fmp t0` >>
  `step_inst_base inst s = OK s' /\ step_inst_base target t = OK t'` by
    (PURE_ONCE_REWRITE_TAC
       (map (MATCH_MP (inl_step_opcode ``DALLOCA``))
         [ASSUME ``inst.inst_opcode = DALLOCA``, ASSUME ``target.inst_opcode = DALLOCA``]) >>
     simp_tac (srw_ss()) [Abbr`s'`, Abbr`t'`, Abbr`s0`, Abbr`t0`, Abbr`z`,
       ASSUME ``inst.inst_operands = [op]``, ASSUME ``inst.inst_outputs = [v]``,
       ASSUME ``target.inst_operands = [rop]``,
       ASSUME ``target.inst_outputs = [f.if_var v]``,
       ASSUME ``eval_operand op s = SOME (sz:bytes32)``,
       ASSUME ``eval_operand rop t = SOME (sz:bytes32)``]) >>
  `dyn SUBMAP dyn'` by
    (Cases_on `z = 0` >> gvs[Abbr`dyn'`, SUBMAP_FLOOKUP_EQN, FLOOKUP_UPDATE] >>
     rpt strip_tac >> IF_CASES_TAC >> gvs[]) >>
  qpat_assum `inl_R _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  `c+z < dimword (:256)` by
    (qpat_x_assum `dalloca_no_wrap target t` mp_tac >>
     simp[Abbr`c`, Abbr`z`, dalloca_no_wrap_def] >>
     disch_then (qspecl_then [`rop`, `sz`] mp_tac) >> simp[]) >>
  `b <= c` by simp[Abbr`b`, Abbr`c`, Abbr`s`] >>
  `b+z < dimword (:256)` by decide_tac >>
  `w2n s0.vs_fmp = b+z /\ w2n t0.vs_fmp = c+z` by
    simp[Abbr`s0`, Abbr`t0`, word_add_def, w2n_n2w, arithmeticTheory.LESS_MOD] >>
  qabbrev_tac `tn' = step_taint inst s s' tn` >>
  `tn' = tn with <| t_mem := tn.t_mem UNION new_site_bytes s s';
       t_var := tn.t_var |+ (v,{}) |>` by
    (simp[Abbr`tn'`, step_taint_def, mem_taint_def, written_taint_def, step_writes_def,
      source_memory_write_ranges_def, range_bytes_def, store_taint_def, adopt_reset_def,
      imm_taint_def, out_taint_def, set_var_taint_def, taint_component_equality]) >>
  `inl_site_memory_agree sites dyn' lo tn'.t_mem s0.vs_memory t0.vs_memory` by
    (`tn.t_mem SUBSET tn'.t_mem /\ !j. j < z ==> b+j IN tn'.t_mem` by
      (simp[Abbr`b`, Abbr`s'`, update_var_def, new_site_bytes_def] >>
       rpt strip_tac >> disj2_tac >> fs[Abbr`s0`] >> decide_tac) >>
     `s0.vs_memory = f.if_state.vs_memory /\ t0.vs_memory = t.vs_memory`
       by simp[Abbr`s0`, Abbr`t0`, Abbr`s`] >>
     Cases_on `z = 0`
     >- (simp_tac (srw_ss()) [Abbr`dyn'`, ASSUME ``z:num = 0``] >>
         irule inl_site_memory_agree_mono >> qexists_tac `tn.t_mem` >>
         asm_rewrite_tac[]) >>
     simp_tac (srw_ss()) [Abbr`dyn'`, ASSUME ``z:num <> 0``] >>
     irule inl_site_memory_agree_fresh_dynamic >> conj_tac >- asm_rewrite_tac[] >>
     qexists_tac `tn.t_mem` >> asm_rewrite_tac[]) >>
  qabbrev_tac `f0 = f with if_state := s0` >>
  `inl_R lo D tn' sites dyn' clone_ids (f0::fs) t0` by
    (`inl_vars_agree sites dyn' f0 t0 /\
       !g. MEM g fs ==> inl_vars_agree sites dyn' g t0` by
       (conj_tac
        >- (irule inl_vars_agree_extend_maps >>
            qexistsl_tac [`dyn`, `f`, `sites`, `t`] >>
            simp[Abbr`f0`, Abbr`s0`, Abbr`t0`, Abbr`s`, SUBMAP_REFL]) >>
        rpt strip_tac >> irule inl_vars_agree_extend_maps >>
        qexistsl_tac [`dyn`, `g`, `sites`, `t`] >>
        simp[Abbr`t0`, SUBMAP_REFL] >> fs[EVERY_MEM] >> metis_tac[]) >>
     `inl_paid_allocas (f0::fs) = inl_paid_allocas (f::fs)` by
       simp[Abbr`f0`, Abbr`s0`, Abbr`s`, inl_paid_allocas_cons] >>
     fs[inl_R_def, LET_THM, inl_frontier_def, Abbr`f0`, Abbr`s0`, Abbr`t0`, Abbr`s`,
        EVERY_MEM, ld_shared_agree_def] >>
     rpt strip_tac >> TRY (first_x_assum drule >> simp[] >> NO_TAC) >>
     fs[]
     >~ [`inl_site_memory_agree _ _ _ _ _ _`]
     >- (qpat_x_assum `inl_site_memory_agree sites dyn' lo tn'.t_mem _ _` mp_tac >>
         simp[]) >>
     decide_tac) >>
  qexistsl_tac [`s'`, `t'`] >>
  simp_tac (srw_ss()) [LET_THM, Abbr`s`] >>
  asm_rewrite_tac[] >>
  qabbrev_tac `f' = f with <|if_state := s';
    if_occ := occurrence_step f.if_owner HP f.if_occ inst s';
    if_prov := step_prov PG f.if_prov inst s'; if_tvar := tn'.t_var|>` >>
  `out_prov PG f.if_prov inst s' = SOME (b,z)` by
    (simp_tac (srw_ss()) [Abbr`b`, Abbr`z`] >>
     irule ld_dalloca_provenance >>
     simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`f` |-> `f0`, `t` |-> `t0`, `f'` |-> `f'`,
    `dyn` |-> `dyn'`, `tn` |-> `tn'`, `x` |-> `f.if_state.vs_fmp`, `y` |-> `t.vs_fmp`]
    (SPEC_ALL inl_R_write)) >>
  impl_tac
  >- (qpat_assum `inl_R _ _ _ _ _ _ (f0::fs) t0` (fn th => PURE_REWRITE_TAC [th]) >>
      simp[Abbr`f0`, Abbr`f'`, Abbr`s'`, occurrence_step_def, occurrence_out_def,
        step_prov_def, set_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE, inl_value_agree_def] >>
      Cases_on `z = 0` >> simp[Abbr`dyn'`, FLOOKUP_UPDATE, Abbr`b`, Abbr`c`] >>
      ONCE_REWRITE_TAC [WORD_ADD_COMM] >> REWRITE_TAC [WORD_ADD_SUB]) >>
  simp_tac (srw_ss()) [Abbr`f0`, Abbr`f'`, Abbr`t'`, Abbr`tn'`, Abbr`dyn'`, Abbr`b`, Abbr`c`, Abbr`z`]
QED

Theorem inl_eval_operands_rel:
  !ops vals s. eval_operands ops s = SOME vals ==>
    LIST_REL (\op v. eval_operand op s = SOME v) ops vals
Proof
  Induct >> simp[eval_operands_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality inl_eval_storage_key:
  eval_operands ops s = SOME [key] ==>
  ?a. ops = [a] /\ eval_operand a s = SOME key
Proof
  strip_tac >> drule inl_eval_operands_rel >> simp[Once LIST_REL_cases]
QED

Triviality inl_eval_storage_pair:
  eval_operands ops s = SOME [key;value] ==>
  ?a w. ops = [a;w] /\ eval_operand a s = SOME key /\
        eval_operand w s = SOME value
Proof
  strip_tac >> drule inl_eval_operands_rel >>
  simp[Once LIST_REL_cases] >> simp[Once LIST_REL_cases] >> metis_tac[]
QED

Triviality inl_shared_load_words:
  s.vs_call_ctx = t.vs_call_ctx /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t ==>
  word_agree_except (key_taint tn.t_stor key) (sload key s) (sload key t) /\
  word_agree_except (key_taint tn.t_trans key) (tload key s) (tload key t)
Proof
  strip_tac >> fs[ld_shared_agree_def] >> conj_tac
  >- (qpat_x_assum `!a k. word_agree_except _ ((s.vs_accounts a).storage k) _`
        (qspecl_then [`t.vs_call_ctx.cc_address`, `key`] mp_tac) >>
      simp[sload_def, contract_storage_def, vfmStateTheory.lookup_account_def,
           vfmStateTheory.lookup_storage_def, key_taint_def,
           word_agree_except_def] >> metis_tac[]) >>
  qpat_x_assum `!a k. word_agree_except _ (s.vs_transient a k) _`
    (qspecl_then [`t.vs_call_ctx.cc_address`, `key`] mp_tac) >>
  simp[tload_def, contract_transient_def, vfmStateTheory.lookup_storage_def,
       key_taint_def, word_agree_except_def] >> metis_tac[]
QED

Triviality inl_storage_load_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  MEM i.inst_opcode [SLOAD;TLOAD] /\ i.inst_outputs = [v] /\
  eval_operands i.inst_operands f.if_state = SOME [key] /\
  eval_operands j.inst_operands t = SOME [key] ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (step_inst_base i f.if_state) (step_inst_base j t)
Proof
  strip_tac >>
  `f.if_state.vs_call_ctx = t.vs_call_ctx /\
   ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn f.if_state t` by
    fs[inl_R_def] >>
  drule_all inl_shared_load_words >> disch_then (qspec_then `key` strip_assume_tac) >>
  drule inl_eval_storage_key >> disch_then strip_assume_tac >>
  qpat_assum `eval_operands i.inst_operands _ = _`
    (strip_assume_tac o MATCH_MP inl_eval_storage_key) >>
  fs[inl_effect_outputs_def, MEM] >>
  simp[step_inst_base_opcode_eqs, exec_read1_def, inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] inl_R_write_result) >>
  simp[source_memory_write_ranges_def, inl_value_agree_def,
       occurrence_out_def, out_prov_def, out_taint_def]
QED

Triviality inl_store_step_taint:
  i.inst_outputs = [] /\ i.inst_operands = [a;w] /\
  eval_operand a s = SOME key ==>
  (i.inst_opcode = SSTORE ==>
     step_taint i s (sstore key x s) tn =
       tn with t_stor := key_update tn.t_stor key (op_taint tn w)) /\
  (i.inst_opcode = TSTORE ==>
     step_taint i s (tstore key x s) tn =
       tn with t_trans := key_update tn.t_trans key (op_taint tn w))
Proof
  strip_tac >> conj_tac >> strip_tac >>
  simp[step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def,
       set_var_taint_def, DRESTRICT_UNIV, taint_component_equality,
       mem_taint_def, step_writes_def, source_memory_write_ranges_def,
       range_bytes_def, written_taint_def,
       frameRelocationMemoryTheory.new_site_bytes_unchanged, sstore_def, tstore_def]
QED

Triviality inl_R_store_words:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ word_agree_except m x y ==>
  inl_R lo D (tn with t_stor := key_update tn.t_stor key m) sites dyn clone_ids
    ((f with if_state := sstore key x f.if_state)::rest) (sstore key y t) /\
  inl_R lo D (tn with t_trans := key_update tn.t_trans key m) sites dyn clone_ids
    ((f with if_state := tstore key x f.if_state)::rest) (tstore key y t)
Proof
  strip_tac >>
  `f.if_state.vs_call_ctx = t.vs_call_ctx /\
   ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn f.if_state t` by
    fs[inl_R_def] >>
  `ld_shared_agree D f.if_state.vs_call_ctx.cc_address
     (tn with t_stor := key_update tn.t_stor key m)
     (sstore key x f.if_state) (sstore key y t)` by
    (irule ld_shared_sstore >> simp[] >> gvs[]) >>
  `ld_shared_agree D f.if_state.vs_call_ctx.cc_address
     (tn with t_trans := key_update tn.t_trans key m)
     (tstore key x f.if_state) (tstore key y t)` by
    (irule ld_shared_tstore >> simp[] >> gvs[]) >>
  gvs[inl_R_def, LET_THM, inl_frontier_def, inl_paid_allocas_cons,
      inl_vars_agree_def, lookup_var_def, EVERY_MEM, sstore_def, tstore_def]
QED

Triviality inl_storage_store_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  j.inst_opcode = i.inst_opcode /\ MEM i.inst_opcode [SSTORE;TSTORE] /\
  i.inst_outputs = [] /\ i.inst_operands = [a;w] /\
  eval_operands i.inst_operands f.if_state = SOME [key;x] /\
  eval_operands j.inst_operands t = SOME [key;y] /\
  word_agree_except (op_taint tn w) x y ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (step_inst_base i f.if_state) (step_inst_base j t)
Proof
  strip_tac >>
  `f.if_state.vs_call_ctx = t.vs_call_ctx` by fs[inl_R_def] >>
  qpat_assum `eval_operands j.inst_operands _ = _`
    (strip_assume_tac o MATCH_MP inl_eval_storage_pair) >>
  qpat_assum `eval_operands i.inst_operands _ = _`
    (mp_tac o MATCH_MP inl_eval_storage_pair) >> simp[] >> strip_tac >>
  Cases_on `t.vs_call_ctx.cc_static`
  >- (fs[MEM] >> simp[step_inst_base_opcode_eqs, inl_effect_result_def,
          dead_result_rel_def, halt_state_def, set_returndata_def, eval_operands_def]) >>
  drule_all inl_store_step_taint >> disch_then (qspec_then `x` mp_tac) >>
  drule_all inl_R_store_words >> disch_then (qspec_then `key` strip_assume_tac) >>
  `!s. f with <|if_state := s; if_occ := f.if_occ; if_prov := f.if_prov;
                 if_tvar := tn.t_var|> = f with if_state := s` by
    simp[inl_frame_component_equality] >>
  fs[MEM] >> strip_tac >>
  simp[step_inst_base_opcode_eqs, exec_write2_def, eval_operands_def,
       inl_effect_result_def, LET_THM, occurrence_step_def, step_prov_def,
       set_prov_def, DRESTRICT_UNIV] >> gvs[]
QED

Theorem inl_storage_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  ((MEM i.inst_opcode [SLOAD;TLOAD] /\ i.inst_outputs = [v] /\
    eval_operands i.inst_operands f.if_state = SOME [key] /\
    eval_operands j.inst_operands t = SOME [key]) \/
   (MEM i.inst_opcode [SSTORE;TSTORE] /\ i.inst_outputs = [] /\
    i.inst_operands = [a;w] /\
    eval_operands i.inst_operands f.if_state = SOME [key;x] /\
    eval_operands j.inst_operands t = SOME [key;y] /\
    word_agree_except (op_taint tn w) x y)) /\
  step_inst_base i f.if_state = r ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i r
    (step_inst_base j t)
Proof
  strip_tac >> qpat_x_assum `step_inst_base i _ = r` (SUBST_ALL_TAC o SYM) >>
  metis_tac[inl_storage_load_step, inl_storage_store_step]
QED

Theorem inl_immutable_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  (!k. k < 32 ==>
       inl_memory_demand sites dyn lo {} (w2n off+k) (w2n off+k)) /\
  ((i.inst_opcode = ILOAD /\ i.inst_outputs = [v] /\
    eval_operands i.inst_operands f.if_state = SOME [off] /\
    eval_operands j.inst_operands t = SOME [off]) \/
   (i.inst_opcode = ISTORE /\ i.inst_outputs = [] /\ i.inst_operands = [a;w] /\
    eval_operands i.inst_operands f.if_state = SOME [off;x] /\
    eval_operands j.inst_operands t = SOME [off;y] /\
    word_agree_except (op_taint tn w) x y /\
    (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
                 inl_memory_demand sites dyn lo {} a' b' ==>
                 (a = a' <=> b = b')))) /\
  step_inst_base i f.if_state = r ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i r
    (step_inst_base j t)
Proof
  `(!ops s. eval_operands ops s = SOME [] <=> ops = []) /\
   (!ops s b bs. eval_operands ops s = SOME (b::bs) <=>
      ?a as'. ops = a::as' /\ eval_operand a s = SOME b /\
              eval_operands as' s = SOME bs)` by
    (conj_tac >> Cases_on `ops` >> simp[eval_operands_def, AllCaseEqs()]) >>
  strip_tac
  >- (fs[inl_effect_outputs_def] >>
      `(?p. i.inst_operands = [p] /\ eval_operand p f.if_state = SOME off) /\
       (?q. j.inst_operands = [q] /\ eval_operand q t = SOME off)` by
        metis_tac[] >>
      pop_assum strip_assume_tac >>
      qabbrev_tac `s' = update_var v (mload (w2n off) f.if_state) f.if_state` >>
      qabbrev_tac `t' = update_var (f.if_var v) (mload (w2n off) t) t` >>
      `r = OK s' /\ step_inst_base j t = OK t'` by
        (qpat_x_assum `step_inst_base i _ = r` mp_tac >>
         simp[inl_step_opcode ``ILOAD``, exec_read1_def, Abbr`s'`, Abbr`t'`]) >>
      simp[inl_effect_result_def, LET_THM] >>
      `word_agree_except (mem_word_taint tn.t_mem (w2n off))
         (mload (w2n off) f.if_state) (mload (w2n off) t)` by
        (irule demand_agree_mload >>
         qexists_tac `inl_memory_demand sites dyn lo tn.t_mem` >>
         qpat_assum `inl_R _ _ _ _ _ _ _ _`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
         simp[GSYM inl_site_memory_demand, mem_word_taint_def] >>
         fs[inl_memory_demand_def] >> metis_tac[]) >>
      simp[Abbr`s'`, Abbr`t'`] >>
      irule (SIMP_RULE (srw_ss()) [LET_THM] inl_R_write_result) >>
      simp[source_memory_write_ranges_def, out_taint_def, occurrence_out_def,
           out_prov_def, inl_value_agree_def] >>
      metis_tac[]) >>
  `eval_operand a f.if_state = SOME off /\ eval_operand w f.if_state = SOME x` by
    (qpat_assum `eval_operands i.inst_operands _ = _` mp_tac >>
     simp[eval_operands_def, AllCaseEqs()]) >>
  pop_assum strip_assume_tac >>
  `?p q. j.inst_operands = [p;q] /\ eval_operand p t = SOME off /\
         eval_operand q t = SOME y` by
    (qpat_assum `eval_operands j.inst_operands _ = _` mp_tac >>
     qpat_assum `!ops s b bs. eval_operands ops s = SOME (b::bs) <=> _`
       (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `!ops s. eval_operands ops s = SOME [] <=> _`
       (fn th => simp[th]) >> rpt strip_tac >> gvs[] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `s' = istore (w2n off) x f.if_state` >>
  qabbrev_tac `t' = istore (w2n off) y t` >>
  `r = OK s' /\ step_inst_base j t = OK t'` by
    (qpat_x_assum `step_inst_base i _ = r` mp_tac >>
     simp[inl_step_opcode ``ISTORE``, Abbr`s'`, Abbr`t'`]) >>
  simp[inl_effect_result_def, LET_THM] >>
  qabbrev_tac `tn' = step_taint i f.if_state s' tn` >>
  `tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_var = tn.t_var /\
   tn'.t_imm = key_update tn.t_imm (w2n off) (op_taint tn w) /\
   tn'.t_mem = (tn.t_mem DIFF {p | w2n off <= p /\ p < w2n off + 32}) UNION
               {w2n off + k | k IN op_taint tn w}` by
    simp[Abbr`tn'`, Abbr`s'`, step_taint_def, mem_taint_def, written_taint_def,
         step_writes_def, source_memory_write_ranges_def, fixed_source_write_range_def,
         range_bytes_def, frameRelocationMemoryTheory.new_site_bytes_unchanged,
         istore_def, mstore_def, store_taint_def, imm_taint_def, adopt_reset_def,
         set_var_taint_def, DRESTRICT_UNIV] >>
  pop_assum strip_assume_tac >>
  `inl_site_memory_agree sites dyn lo tn.t_mem f.if_state.vs_memory t.vs_memory /\
   ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn f.if_state t` by
    fs[inl_R_def, LET_THM] >>
  pop_assum strip_assume_tac >>
  `inl_site_memory_agree sites dyn lo tn'.t_mem s'.vs_memory t'.vs_memory` by
    (`inl_site_memory_agree sites dyn lo tn'.t_mem
        (write_memory_with_expansion (w2n off) (word_to_bytes x T) f.if_state).vs_memory
        (write_memory_with_expansion (w2n off) (word_to_bytes y T) t).vs_memory` by
       (irule inl_site_memory_write_slice >> simp[byteTheory.LENGTH_word_to_bytes] >>
        conj_tac
        >- (rpt strip_tac >>
            qpat_assum `word_agree_except _ x y`
              (qspec_then `k` mp_tac o REWRITE_RULE [word_agree_except_def]) >> simp[]) >>
        qexists_tac `tn.t_mem` >> simp[] >> metis_tac[]) >>
     pop_assum mp_tac >>
     simp[Abbr`s'`, Abbr`t'`, mstore_def, write_memory_with_expansion_def,
          byteTheory.LENGTH_word_to_bytes]) >>
  `ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn' s' t'` by
    (`ld_shared_agree D f.if_state.vs_call_ctx.cc_address
        (tn with t_imm := key_update tn.t_imm (w2n off) (op_taint tn w)) s' t'` by
       (simp[Abbr`s'`, Abbr`t'`] >>
        irule o1LowerDloadJointInternalEffectsTheory.ld_shared_istore >> simp[]) >>
     pop_assum mp_tac >> simp[ld_shared_agree_def]) >>
  `!g. inl_vars_agree sites dyn g t' = inl_vars_agree sites dyn g t` by
    simp[Abbr`t'`, istore_def, mstore_def, inl_vars_agree_def, lookup_var_def] >>
  gvs[inl_R_def, LET_THM, Abbr`s'`, Abbr`t'`, istore_def, mstore_def,
      inl_frontier_def, inl_paid_allocas_cons,
      inl_vars_agree_def, lookup_var_def, occurrence_step_def, step_prov_def,
      set_prov_def, out_prov_def, occurrence_out_def, DRESTRICT_UNIV]
QED

Theorem inl_clean_write_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  i.inst_outputs = [] /\ j.inst_opcode = i.inst_opcode /\
  ((i.inst_opcode = MSTORE8 /\ len = 1 /\
    eval_operands i.inst_operands f.if_state = SOME [p;value] /\
    eval_operands j.inst_operands t = SOME [q;value]) \/
   (MEM i.inst_opcode [CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES] /\
    len = w2n n /\
    eval_operands i.inst_operands f.if_state = SOME [p;src;n] /\
    eval_operands j.inst_operands t = SOME [q;src;n]) \/
   (i.inst_opcode = EXTCODECOPY /\ len = w2n n /\
    eval_operands i.inst_operands f.if_state = SOME [addr;p;src;n] /\
    eval_operands j.inst_operands t = SOME [addr;q;src;n])) /\
  (!s'. r = OK s' ==> !k. k < len ==>
       inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)) /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
               inl_memory_demand sites dyn lo {} a' b' ==>
               (a = a' <=> b = b')) /\
  step_inst_base i f.if_state = r ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i r
    (step_inst_base j t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!ops s vs. eval_operands ops s = SOME vs <=>
     LIST_REL (\op v. eval_operand op s = SOME v) ops vs` by
    (Induct >> Cases_on `vs` >> simp[eval_operands_def, AllCaseEqs()]) >>
  `!m (data:word8 list) off.
     LENGTH (TAKE m (DROP off data ++ REPLICATE m 0w)) = m` by
    simp[LENGTH_TAKE] >>
  `f.if_state.vs_call_ctx = t.vs_call_ctx /\
   f.if_state.vs_code = t.vs_code /\
   f.if_state.vs_data_section = t.vs_data_section /\
   f.if_state.vs_returndata = t.vs_returndata /\
   (!a. (lookup_account a f.if_state.vs_accounts).code =
        (lookup_account a t.vs_accounts).code)` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     drule ld_shared_account_observations >> simp[]) >>
  `MEM i.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
                      DLOADBYTES;EXTCODECOPY]` by
    (qpat_x_assum `(i.inst_opcode = MSTORE8 /\ _) \/ _` mp_tac >>
     simp[MEM] >> metis_tac[]) >>
  `written_taint tn i f.if_state = {}` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     Cases_on `i.inst_operands` >> simp[written_taint_def] >>
     rename1 `i.inst_operands = _::ops` >> Cases_on `ops` >> simp[written_taint_def] >>
     rename1 `i.inst_operands = _::_::ops` >> Cases_on `ops` >> simp[written_taint_def] >>
     rename1 `i.inst_operands = _::_::_::ops` >> Cases_on `ops` >> simp[written_taint_def]) >>
  `(?xs. LENGTH xs = len /\
        source_memory_write_ranges i f.if_state = [(w2n p,len)] /\
        step_inst_base i f.if_state = OK (write_memory_with_expansion (w2n p) xs f.if_state) /\
        step_inst_base j t = OK (write_memory_with_expansion (w2n q) xs t)) \/
   (step_inst_base i f.if_state = Abort ExHalt_abort (halt_state (set_returndata [] f.if_state)) /\
    step_inst_base j t = Abort ExHalt_abort (halt_state (set_returndata [] t)))` by
    (qpat_x_assum `step_inst_base i _ = r` kall_tac >>
     qpat_x_assum `(i.inst_opcode = MSTORE8 /\ _) \/ _` mp_tac >>
     simp[MEM, LIST_REL_CONS2] >> strip_tac >>
     asm_simp_tac (srw_ss())
       [step_inst_base_opcode_eqs, exec_write2_def, LET_THM,
        source_memory_write_ranges_def, fixed_source_write_range_def,
        sized_source_write_range_def] >>
     TRY (qpat_assum `i.inst_opcode = MSTORE8` (K all_tac) >>
          qexists_tac `[w2w value:word8]` >>
          simp[mstore8_def, write_memory_with_expansion_def] >> NO_TAC) >>
     TRY (qpat_assum `i.inst_opcode = RETURNDATACOPY` (K all_tac) >>
          Cases_on `w2n src + w2n n > LENGTH t.vs_returndata` >> simp[]) >>
     qmatch_goalsub_abbrev_tac `write_memory_with_expansion (w2n p) bytes f.if_state` >>
     qexists_tac `bytes` >> simp[Abbr `bytes`, LENGTH_TAKE] >> decide_tac) >>
  qpat_x_assum `step_inst_base i _ = r` (SUBST_ALL_TAC o SYM) >>
  simp[inl_effect_result_def, dead_result_rel_def, halt_state_def, set_returndata_def, LET_THM] >>
  qabbrev_tac `s' = write_memory_with_expansion (w2n p) xs f.if_state` >>
  qabbrev_tac `tn' = step_taint i f.if_state s' tn` >>
  `tn'.t_var = tn.t_var /\ tn'.t_stor = tn.t_stor /\
   tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
   tn'.t_mem = tn.t_mem DIFF {a | w2n p <= a /\ a < w2n p+len}` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     simp[Abbr `tn'`, Abbr `s'`, step_taint_def, set_var_taint_def,
          adopt_reset_def, store_taint_def, imm_taint_def, mem_taint_def,
          step_writes_def, range_bytes_def, write_memory_with_expansion_def,
          frameRelocationMemoryTheory.new_site_bytes_unchanged, DRESTRICT_UNIV]) >>
  `f with <|if_state := s'; if_occ := occurrence_step f.if_owner HP f.if_occ i s';
            if_prov := step_prov PG f.if_prov i s'; if_tvar := tn'.t_var|> =
   f with if_state := s'` by
    simp[inl_frame_component_equality, occurrence_step_def, step_prov_def,
         set_prov_def, DRESTRICT_UNIV] >>
  asm_rewrite_tac[] >> simp[Abbr `s'`] >>
  irule inl_R_write_memory >> simp[] >>
  qexists_tac `tn` >> simp[] >>
  rpt strip_tac >> gvs[]
QED

Triviality inl_eval_operands_cons:
  eval_operands ops s = SOME (x::xs) ==>
  ?a as'. ops = a::as' /\ eval_operand a s = SOME x /\
          eval_operands as' s = SOME xs
Proof
  Cases_on `ops` >> simp[eval_operands_def, AllCaseEqs()]
QED

Triviality inl_sha3_execution:
  i.inst_opcode = SHA3 /\ i.inst_outputs = [v] /\
  eval_operands i.inst_operands s = SOME [p;n] ==>
  step_inst_base i s = OK (update_var v
    (word_of_bytes T (0w:bytes32) (Keccak_256_w64 (read_memory (w2n p) (w2n n) s))) s)
Proof
  strip_tac >> drule inl_eval_operands_cons >> strip_tac >>
  qpat_x_assum `eval_operands _ _ = SOME [_]`
    (strip_assume_tac o MATCH_MP inl_eval_operands_cons) >>
  rename1 `eval_operands tail s = SOME []` >>
  Cases_on `tail` >> gvs[eval_operands_def, AllCaseEqs()] >>
  simp[step_inst_base_opcode_eqs, GSYM read_memory_def]
QED

Triviality inl_log_execution:
  i.inst_opcode = LOG /\ i.inst_operands = Lit tc :: ops /\
  LENGTH topics = w2n tc /\ eval_operands ops s = SOME (topics ++ [n;p]) ==>
  step_inst_base i s =
    if s.vs_call_ctx.cc_static then Abort ExHalt_abort (halt_state (set_returndata [] s))
    else OK (s with vs_logs := s.vs_logs ++
      [<|logger := w2w s.vs_call_ctx.cc_address; topics := REVERSE topics;
         data := read_memory (w2n p) (w2n n) s|>])
Proof
  strip_tac >>
  `LENGTH ops = LENGTH (topics ++ [n;p])` by
    metis_tac[inl_eval_operands_rel, LIST_REL_LENGTH] >>
  `eval_operands (REVERSE ops) s = SOME (p::n::REVERSE topics)` by
    simp[eval_operands_reverse, REVERSE_APPEND] >>
  drule inl_eval_operands_cons >> strip_tac >>
  drule inl_eval_operands_cons >> strip_tac >>
  simp[step_inst_base_opcode_eqs, eval_operands_def, eval_operand_def,
       GSYM read_memory_def]
QED

Triviality inl_R_append_log:
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_R lo D tn sites dyn clone_ids
    ((f with if_state := f.if_state with vs_logs := f.if_state.vs_logs ++ [ev])::rest)
    (t with vs_logs := t.vs_logs ++ [ev])
Proof
  simp[inl_R_def, LET_THM, inl_frontier_def, inl_paid_allocas_cons,
       inl_vars_agree_def, lookup_var_def] >>
  strip_tac >>
  qpat_assum `f.if_state.vs_call_ctx = t.vs_call_ctx`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  irule ld_shared_logs_append >> asm_rewrite_tac[]
QED

Theorem inl_memory_observation_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  ((i.inst_opcode = SHA3 /\ i.inst_outputs = [v] /\
    eval_operands i.inst_operands f.if_state = SOME [p;n] /\
    eval_operands j.inst_operands t = SOME [q;n]) \/
   (i.inst_opcode = LOG /\ i.inst_outputs = [] /\
    i.inst_operands = Lit tc :: ops /\ j.inst_operands = Lit tc :: ops' /\
    LENGTH topics = w2n tc /\
    eval_operands ops f.if_state = SOME (topics ++ [n;p]) /\
    eval_operands ops' t = SOME (topics ++ [n;q]))) /\
  (!s'. r = OK s' ==>
        read_memory (w2n p) (w2n n) f.if_state = read_memory (w2n q) (w2n n) t) /\
  step_inst_base i f.if_state = r ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i r
    (step_inst_base j t)
Proof
  strip_tac
  >- (fs[inl_effect_outputs_def] >>
      `j.inst_opcode = SHA3` by simp[] >>
      drule_all inl_sha3_execution >> strip_tac >>
      `read_memory (w2n p) (w2n n) f.if_state =
       read_memory (w2n q) (w2n n) t` by metis_tac[] >>
      `?h. r = OK (update_var v h f.if_state) /\
           step_inst_base j t = OK (update_var (f.if_var v) h t)` by
        (qexists_tac `word_of_bytes T (0w:bytes32)
           (Keccak_256_w64 (read_memory (w2n q) (w2n n) t))` >>
         conj_tac >- metis_tac[] >>
         irule inl_sha3_execution >> simp[]) >>
      gvs[inl_effect_result_def, LET_THM] >>
      irule (SIMP_RULE (srw_ss()) [LET_THM] inl_R_write_result) >>
      simp[source_memory_write_ranges_def, inl_value_agree_def,
           occurrence_out_def, out_prov_def, word_agree_except_def]) >>
  drule_all inl_log_execution >> strip_tac >>
  `j.inst_opcode = LOG` by simp[] >>
  drule_all (Q.INST [`i` |-> `j:instruction`] inl_log_execution) >> strip_tac >>
  `f.if_state.vs_call_ctx = t.vs_call_ctx` by fs[inl_R_def, LET_THM] >>
  Cases_on `t.vs_call_ctx.cc_static`
  >- gvs[inl_effect_result_def, dead_result_rel_def, halt_state_def, set_returndata_def] >>
  `read_memory (w2n p) (w2n n) f.if_state =
   read_memory (w2n q) (w2n n) t` by (fs[] >> metis_tac[]) >>
  gvs[inl_effect_result_def, LET_THM, step_taint_log_logs,
      occurrence_step_def, step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
  `!s. f with <|if_state := s; if_occ := f.if_occ; if_prov := f.if_prov;
                if_tvar := tn.t_var|> = f with if_state := s` by
    simp[inl_frame_component_equality] >>
  simp[] >> irule inl_R_append_log >> simp[]
QED

Theorem inl_eval_operands_list_rel:
  !ops vs. eval_operands ops s = SOME vs <=>
    LIST_REL (\op v. eval_operand op s = SOME v) ops vs
Proof
  Induct >> Cases_on `vs` >>
  simp[eval_operands_def, AllCaseEqs()]
QED

Triviality inl_create_opcode:
  ((i.inst_opcode = CREATE /\ salt_opt = NONE /\
    eval_operands i.inst_operands s = SOME [value;p;n]) \/
   (i.inst_opcode = CREATE2 /\ salt_opt = SOME salt /\
    eval_operands i.inst_operands s = SOME [value;p;n;salt])) ==>
  step_inst_base i s =
    if s.vs_call_ctx.cc_static then
      Abort ExHalt_abort (halt_state (set_returndata [] s))
    else exec_create i s value p n salt_opt
Proof
  strip_tac >>
  imp_res_tac (iffLR inl_eval_operands_list_rel) >>
  fs[LIST_REL_CONS2] >>
  simp[inl_step_opcode ``CREATE``, inl_step_opcode ``CREATE2``]
QED

Triviality inl_create_abort:
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (Abort ExHalt_abort (halt_state (set_returndata [] s)))
    (Abort ExHalt_abort (halt_state (set_returndata [] t)))
Proof
  simp[inl_effect_result_def, dead_result_rel_def, halt_state_def,
       set_returndata_def]
QED

Triviality inl_create_preserves_locals:
  consume_create_outcome rq s = (w,u) ==>
  u.vs_vars = s.vs_vars /\ u.vs_allocas = s.vs_allocas /\
  u.vs_alloca_next = s.vs_alloca_next /\ u.vs_fmp = s.vs_fmp /\
  u.vs_initial_fmp = s.vs_initial_fmp /\ u.vs_call_ctx = s.vs_call_ctx /\
  u.vs_tx_ctx = s.vs_tx_ctx /\ u.vs_block_ctx = s.vs_block_ctx /\
  u.vs_data_section = s.vs_data_section /\ u.vs_labels = s.vs_labels /\
  u.vs_code = s.vs_code /\ u.vs_prev_hashes = s.vs_prev_hashes /\
  u.vs_halted = s.vs_halted /\ u.vs_memory = s.vs_memory /\
  u.vs_immutables = s.vs_immutables /\ u.vs_gas_readings = s.vs_gas_readings /\
  u.vs_requests = record_request rq s.vs_requests
Proof
  disch_then (fn th => PURE_ONCE_REWRITE_TAC [MATCH_MP dload_consume_create_state th]) >>
  simp[]
QED

Triviality inl_R_create_world:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  f.if_state.vs_outcomes <> [] /\
  consume_create_outcome (venom_create_request f.if_state value p n salt_opt)
    f.if_state = (w,u) /\
  consume_create_outcome (venom_create_request t value q n salt_opt) t = (w',u') /\
  request_agree_except D (venom_create_request f.if_state value p n salt_opt)
    (venom_create_request t value q n salt_opt) ==>
  w = w' /\ inl_R lo D (tn with <|t_var := tv; t_stor := {}; t_trans := {}|>)
    sites dyn clone_ids ((f with if_state := u)::rest) u'
Proof
  strip_tac >>
  `f.if_state.vs_outcomes = t.vs_outcomes /\
   f.if_state.vs_logs = t.vs_logs /\
   f.if_state.vs_pending_deletions = t.vs_pending_deletions` by
    fs[inl_R_def, LET_THM, ld_shared_agree_def] >>
  drule_all dload_consume_create_world >> strip_tac >>
  imp_res_tac inl_create_preserves_locals >>
  qpat_x_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
  simp[inl_R_def, LET_THM, inl_frontier_def, inl_paid_allocas_cons,
       inl_vars_agree_def, lookup_var_def, ld_shared_agree_def, word_agree_except_def,
       EVERY_MEM, extCallOracleTheory.record_request_def, Excl "consume_create_outcome_eq"]
QED

Triviality inl_create_bind:
  inl_R lo D tn' sites dyn clone_ids ((f with if_state := u)::rest) u' /\
  tn'.t_var = f.if_tvar |+ (v,{}) /\
  MEM i.inst_opcode [CREATE;CREATE2] /\ i.inst_outputs = [v] /\
  inl_effect_outputs f rest i j ==>
  inl_R lo D tn' sites dyn clone_ids
    ((f with <|if_state := update_var v w u;
       if_occ := occurrence_step f.if_owner HP f.if_occ i (update_var v w u);
       if_prov := step_prov PG f.if_prov i (update_var v w u);
       if_tvar := tn'.t_var|>)::rest) (update_var (f.if_var v) w u')
Proof
  strip_tac >>
  qabbrev_tac `f0 = f with if_state := u` >>
  `f.if_var v = f0.if_var v` by simp[Abbr `f0`] >>
  pure_asm_rewrite_tac[] >> irule inl_R_write >>
  fs[Abbr `f0`, MEM, occurrence_step_def, occurrence_out_def, out_prov_def,
     step_prov_def, set_prov_def, inl_effect_outputs_def, INJ_DEF,
     FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, op_taint_def, inl_value_agree_def,
     word_agree_except_def] >> metis_tac[]
QED

Triviality inl_create_success:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\
  MEM i.inst_opcode [CREATE;CREATE2] /\ i.inst_outputs = [v] /\
  ~f.if_state.vs_call_ctx.cc_static /\ f.if_state.vs_outcomes <> [] /\
  consume_create_outcome (venom_create_request f.if_state value p n salt_opt)
    f.if_state = (w,u) /\
  consume_create_outcome (venom_create_request t value q n salt_opt) t = (w',u') /\
  read_memory (w2n p) (w2n n) f.if_state = read_memory (w2n q) (w2n n) t /\
  inl_effect_request_scope D tn f.if_state (OK (update_var v w u)) ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK (update_var v w u)) (OK (update_var (f.if_var v) w' u'))
Proof
  strip_tac >>
  `LENGTH f.if_state.vs_requests < LENGTH (update_var v w u).vs_requests` by
    (qpat_assum `consume_create_outcome _ f.if_state = _`
       (strip_assume_tac o MATCH_MP inl_create_preserves_locals) >>
     simp[update_var_def, extCallOracleTheory.record_request_def]) >>
  `tn.t_stor SUBSET D.d_stor f.if_state.vs_call_ctx.cc_address
      (f.if_state.vs_accounts f.if_state.vs_call_ctx.cc_address).storage /\
   tn.t_trans SUBSET D.d_trans f.if_state.vs_call_ctx.cc_address
      (f.if_state.vs_transient f.if_state.vs_call_ctx.cc_address)` by
    fs[inl_effect_request_scope_def, Excl "consume_create_outcome_eq"] >>
  `ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn f.if_state t` by
    fs[inl_R_def, LET_THM] >>
  `request_agree_except D (venom_create_request f.if_state value p n salt_opt)
      (venom_create_request t value q n salt_opt)` by
    (irule ld_venom_create_request_masked >> simp[] >>
     conj_tac >- (irule ld_shared_accounts_observe >> metis_tac[]) >>
     irule ld_shared_transient_observe >> metis_tac[]) >>
  drule_all inl_R_create_world >>
  disch_then (qspec_then `tn.t_var |+ (v,{})` strip_assume_tac) >>
  `step_taint i f.if_state (update_var v w u) tn =
   tn with <|t_var := tn.t_var |+ (v,{}); t_stor := {}; t_trans := {}|>` by
    (drule_all dload_create_taint_after_consume >>
     Cases_on `i.inst_operands` >> gvs[set_var_taint_def, out_taint_def, MEM,
       Excl "consume_create_outcome_eq"] >>
     rpt CASE_TAC >> gvs[]) >>
  qabbrev_tac `tn' = tn with <|t_var := tn.t_var |+ (v,{}); t_stor := {}; t_trans := {}|>` >>
  simp[inl_effect_result_def, LET_THM] >>
  irule inl_create_bind >> simp[Abbr `tn'`] >> metis_tac[]
QED

Theorem inl_create_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_outputs = [v] /\
  ((i.inst_opcode = CREATE /\
    eval_operands i.inst_operands f.if_state = SOME [value;p;n] /\
    eval_operands j.inst_operands t = SOME [value;q;n]) \/
   (i.inst_opcode = CREATE2 /\
    eval_operands i.inst_operands f.if_state = SOME [value;p;n;salt] /\
    eval_operands j.inst_operands t = SOME [value;q;n;salt])) /\
  (!s'. r = OK s' ==>
        read_memory (w2n p) (w2n n) f.if_state = read_memory (w2n q) (w2n n) t) /\
  inl_effect_request_scope D tn f.if_state r /\
  step_inst_base i f.if_state = r ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i r
    (step_inst_base j t)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM i.inst_opcode [CREATE;CREATE2]` by fs[] >>
  `?salt_opt.
    step_inst_base i f.if_state =
      (if f.if_state.vs_call_ctx.cc_static then
         Abort ExHalt_abort (halt_state (set_returndata [] f.if_state))
       else exec_create i f.if_state value p n salt_opt) /\
    step_inst_base j t =
      (if t.vs_call_ctx.cc_static then
         Abort ExHalt_abort (halt_state (set_returndata [] t))
       else exec_create j t value q n salt_opt)` by
    (qpat_x_assum `(i.inst_opcode = CREATE /\ _) \/ _` strip_assume_tac
     >- (qexists `NONE` >> conj_tac >> irule inl_create_opcode >> simp[])
     >> qexists `SOME salt` >> conj_tac >> irule inl_create_opcode >> simp[] >>
     metis_tac[]) >>
  `f.if_state.vs_call_ctx = t.vs_call_ctx /\ f.if_state.vs_outcomes = t.vs_outcomes` by
    fs[inl_R_def, LET_THM, ld_shared_agree_def] >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  qpat_x_assum `step_inst_base i _ = r` mp_tac >>
  asm_rewrite_tac[] >>
  Cases_on `t.vs_call_ctx.cc_static` >> simp[]
  >- (disch_then (SUBST_ALL_TAC o SYM) >> irule inl_create_abort) >>
  Cases_on `w2n n > 2 * max_code_size` >> simp[exec_create_def, Excl "consume_create_outcome_eq"]
  >- (disch_then (SUBST_ALL_TAC o SYM) >> irule inl_create_abort) >>
  Cases_on `t.vs_outcomes = []` >> simp[Excl "consume_create_outcome_eq"]
  >- (disch_then (SUBST_ALL_TAC o SYM) >> irule inl_create_abort) >>
  Cases_on `consume_create_outcome (venom_create_request f.if_state value p n salt_opt) f.if_state` >>
  rename1 `consume_create_outcome _ f.if_state = (sw,u)` >>
  Cases_on `consume_create_outcome (venom_create_request t value q n salt_opt) t` >>
  rename1 `consume_create_outcome _ t = (tw,u')` >>
  simp[Excl "consume_create_outcome_eq"] >>
  disch_then (SUBST_ALL_TAC o SYM) >>
  irule inl_create_success >> simp[Excl "consume_create_outcome_eq"] >> metis_tac[]
QED

Theorem inl_eval_operands_shape[local]:
  (eval_operands ops s = SOME [] <=> ops = []) /\
  (eval_operands ops s = SOME (w::ws) <=>
    ?op tail. ops = op::tail /\ eval_operand op s = SOME w /\
      eval_operands tail s = SOME ws)
Proof
  Cases_on `ops` >> simp[eval_operands_def, AllCaseEqs()]
QED

(* With evaluated operands, all three opcodes have the same finish. *)
Theorem inl_external_call_normalize[local]:
  i.inst_outputs = [v] /\
  ((i.inst_opcode = CALL /\
    eval_operands i.inst_operands s = SOME [gas;addr;value;p;n;d;z]) \/
   (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\ value = 0w /\
    eval_operands i.inst_operands s = SOME [gas;addr;p;n;d;z])) ==>
  source_memory_write_ranges i s = [(w2n d,w2n z)] /\
  (step_inst_base i s =
   if s.vs_outcomes = [] \/
      (i.inst_opcode = CALL /\ s.vs_call_ctx.cc_static /\ value <> 0w)
   then Abort ExHalt_abort (halt_state (set_returndata [] s))
   else
     OK (update_var v (FST (consume_call_outcome (venom_call_request s addr value p n (i.inst_opcode =
       STATICCALL) with <|cr_kind := (if i.inst_opcode = DELEGATECALL then DelegateMessageCall else
       MessageCall); cr_gas := SOME (w2n gas)|>) (w2n d) (w2n z) s)) (SND (consume_call_outcome
       (venom_call_request s addr value p n (i.inst_opcode = STATICCALL) with <|cr_kind := (if
       i.inst_opcode = DELEGATECALL then DelegateMessageCall else MessageCall); cr_gas := SOME (w2n
       gas)|>) (w2n d) (w2n z) s))))
Proof
  simp[MEM, RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, DISJ_IMP_THM,
       FORALL_AND_THM, inl_eval_operands_shape,
       Excl "consume_call_outcome_eq"] >>
  rpt strip_tac >>
  simp[source_memory_write_ranges_def,
       inl_step_opcode ``CALL``, inl_step_opcode ``STATICCALL``,
       inl_step_opcode ``DELEGATECALL``, exec_ext_call_def,
       exec_delegatecall_def, LET_THM, pairTheory.ELIM_UNCURRY,
       venomCallOracleDefsTheory.venom_call_request_def,
       Excl "consume_call_outcome_eq"] >>
  Cases_on `s.vs_outcomes = []` >> simp[Excl "consume_call_outcome_eq"] >>
  Cases_on `s.vs_call_ctx.cc_static` >> simp[Excl "consume_call_outcome_eq"]
QED

Theorem inl_external_call_dispatch[local]:
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_outputs = [v] /\
  f.if_state.vs_call_ctx = t.vs_call_ctx /\ f.if_state.vs_outcomes = t.vs_outcomes /\
  ((i.inst_opcode = CALL /\
    eval_operands i.inst_operands f.if_state = SOME [gas;addr;value;p;n;d;z] /\
    eval_operands j.inst_operands t = SOME [gas;addr;value;q;n;e;z]) \/
   (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\
    eval_operands i.inst_operands f.if_state = SOME [gas;addr;p;n;d;z] /\
    eval_operands j.inst_operands t = SOME [gas;addr;q;n;e;z])) ==>
  (step_inst_base i f.if_state = Abort ExHalt_abort (halt_state (set_returndata [] f.if_state)) /\
   step_inst_base j t = Abort ExHalt_abort (halt_state (set_returndata [] t))) \/
  (?rq1 rq2 w1 u1 w2 u2.
    step_inst_base i f.if_state = OK (update_var v w1 u1) /\
    step_inst_base j t = OK (update_var (f.if_var v) w2 u2) /\
    consume_call_outcome rq1 (w2n d) (w2n z) f.if_state = (w1,u1) /\
    consume_call_outcome rq2 (w2n e) (w2n z) t = (w2,u2) /\
    source_memory_write_ranges i f.if_state = [(w2n d,w2n z)] /\
    rq1.cr_accounts = f.if_state.vs_accounts /\ rq2.cr_accounts = t.vs_accounts /\
    rq1.cr_tStorage = f.if_state.vs_transient /\ rq2.cr_tStorage = t.vs_transient /\
    rq1.cr_static = (i.inst_opcode = STATICCALL \/ f.if_state.vs_call_ctx.cc_static) /\
    (read_memory (w2n p) (w2n n) f.if_state = read_memory (w2n q) (w2n n) t ==>
     (rq1 with <|cr_accounts := rq2.cr_accounts; cr_tStorage := rq2.cr_tStorage|>) = rq2))
Proof
  simp[LET_THM, Excl "consume_call_outcome_eq"] >>
  qabbrev_tac `s = f.if_state` >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  Q.SUBGOAL_THEN `?call_value.
     ((i.inst_opcode = CALL /\
       eval_operands i.inst_operands s = SOME [gas;addr;call_value;p;n;d;z]) \/
      (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\ call_value = 0w /\
       eval_operands i.inst_operands s = SOME [gas;addr;p;n;d;z])) /\
     ((j.inst_opcode = CALL /\
       eval_operands j.inst_operands t = SOME [gas;addr;call_value;q;n;e;z]) \/
      (MEM j.inst_opcode [STATICCALL;DELEGATECALL] /\ call_value = 0w /\
       eval_operands j.inst_operands t = SOME [gas;addr;q;n;e;z]))`
    (qx_choose_then `call_value` (CONJUNCTS_THEN assume_tac))
  >- (qexists_tac `if i.inst_opcode = CALL then value else 0w` >> fs[MEM]) >>
  drule_all inl_external_call_normalize >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `j.inst_outputs = _` kall_tac >>
  drule_all inl_external_call_normalize >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  ntac 3 (qpat_x_assum `_ \/ _` kall_tac) >>
  qpat_x_assum `j.inst_opcode = _` SUBST_ALL_TAC >>
  qpat_x_assum `s.vs_call_ctx = _`
    (fn th => SUBST_ALL_TAC th >> assume_tac th) >>
  qpat_x_assum `s.vs_outcomes = _` SUBST_ALL_TAC >>
  qmatch_asmsub_abbrev_tac `if abort then Abort ExHalt_abort _ else _` >>
  Cases_on `abort`
  >- (disj1_tac >> fs[Excl "consume_call_outcome_eq"]) >>
  disj2_tac >>
  fs[LET_THM, pairTheory.ELIM_UNCURRY, Excl "consume_call_outcome_eq"] >>
  qmatch_goalsub_abbrev_tac `consume_call_outcome rq1 (w2n d) (w2n z) s` >>
  qmatch_goalsub_abbrev_tac `consume_call_outcome rq2 (w2n e) (w2n z) t` >>
  Cases_on `consume_call_outcome rq1 (w2n d) (w2n z) s` >>
  rename1 `consume_call_outcome rq1 _ _ s = (w1,u1)` >>
  Cases_on `consume_call_outcome rq2 (w2n e) (w2n z) t` >>
  rename1 `consume_call_outcome rq2 _ _ t = (w2,u2)` >>
  qexistsl_tac [`rq1`,`rq2`,`w1`,`u1`,`w2`,`u2`] >>
  simp[Excl "consume_call_outcome_eq"] >>
  simp[Abbr `rq1`, Abbr `rq2`, venomCallOracleDefsTheory.venom_call_request_def]
QED

(* The appended request brings the input snapshots within the observation
   scope. Match adoption using its guard, not by comparing the old maps
   with the new ones: an adoption can leave a map extensionally unchanged. *)
Theorem inl_external_call_shared[local]:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  inl_effect_request_scope D tn s (OK (update_var v w1 u1)) /\
  consume_call_outcome rq1 ro1 rs1 s = (w1,u1) /\
  consume_call_outcome rq2 ro2 rs2 t = (w2,u2) /\
  rq1.cr_accounts = s.vs_accounts /\ rq2.cr_accounts = t.vs_accounts /\
  rq1.cr_tStorage = s.vs_transient /\ rq2.cr_tStorage = t.vs_transient /\
  rq1.cr_static = (i.inst_opcode = STATICCALL \/ s.vs_call_ctx.cc_static) /\
  (rq1 with <|cr_accounts := rq2.cr_accounts; cr_tStorage := rq2.cr_tStorage|>) = rq2 ==>
  w1 = w2 /\ u1.vs_returndata = u2.vs_returndata /\
  ld_shared_agree D s.vs_call_ctx.cc_address
    (step_taint i s (update_var v w1 u1) tn) u1 u2
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH s.vs_requests < LENGTH (update_var v w1 u1).vs_requests` by
    (qpat_assum `consume_call_outcome rq1 _ _ s = _` mp_tac >>
     pure_rewrite_tac[venomCallOracleDefsTheory.consume_call_outcome_eq,
                      pairTheory.PAIR_EQ] >>
     disch_then (assume_tac o SYM o CONJUNCT2) >>
     simp[extCallOracleTheory.record_request_def, update_var_def]) >>
  qpat_x_assum `inl_effect_request_scope _ _ _ _` mp_tac >>
  simp[inl_effect_request_scope_def, Excl "consume_call_outcome_eq"] >>
  strip_tac >>
  drule_all ld_shared_accounts_observe >> strip_tac >>
  drule_all ld_shared_transient_observe >> strip_tac >>
  `request_agree_except D rq1 rq2` by simp[request_agree_except_def] >>
  `s.vs_outcomes = t.vs_outcomes /\
   LIST_REL (request_agree_except D) s.vs_requests t.vs_requests` by
    fs[ld_shared_agree_def] >>
  drule_all o1LowerDloadExternalOracleTheory.ld_consume_call_outcome_masked_observation >>
  strip_tac >> simp[Excl "consume_call_outcome_eq"] >>
  drule_all ld_consume_call_outcome_shared_effects >>
  disch_then (mp_tac o CONJUNCT2) >>
  qpat_x_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
  simp[ld_shared_agree_def, step_taint_def, adopt_reset_def, store_taint_def,
       imm_taint_def, update_var_def, Excl "consume_call_outcome_eq"]
QED

Theorem inl_external_call_taint[local]:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\
  i.inst_outputs = [v] /\ source_memory_write_ranges i s = [(d,z)] /\
  u.vs_allocas = s.vs_allocas /\ u.vs_fmp = s.vs_fmp ==>
  (step_taint i s (update_var v w u) tn).t_mem = tn.t_mem DIFF {a | d <= a /\ a < d + LENGTH (TAKE z
    u.vs_returndata)} /\
  (step_taint i s (update_var v w u) tn).t_var = tn.t_var |+ (v,{})
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `out_taint tn i s = {} /\ written_taint tn i s = {}` by
    (qpat_x_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
     simp[out_taint_def, written_taint_def] >> BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  fs[MEM, step_taint_def, mem_taint_def, step_writes_def,
     frameRelocationMemoryTheory.new_site_bytes_unchanged, update_var_def,
     range_bytes_def, set_var_taint_def, LENGTH_TAKE_EQ, MIN_DEF] >>
  Cases_on `z < LENGTH u.vs_returndata` >> simp[] >>
  Cases_on `z <= LENGTH u.vs_returndata` >> simp[] >>
  `z = LENGTH u.vs_returndata` by decide_tac >> simp[]
QED

Theorem inl_external_call_rebuild[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ i.inst_outputs = [v] /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\
  source_memory_write_ranges i f.if_state = [(w2n d,w2n z)] /\
  (!k. k < w2n z ==> inl_memory_demand sites dyn lo {} (w2n d+k) (w2n e+k)) /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
               inl_memory_demand sites dyn lo {} a' b' ==>
               (a = a' <=> b = b')) /\
  consume_call_outcome rq1 (w2n d) (w2n z) f.if_state = (w,u1) /\
  consume_call_outcome rq2 (w2n e) (w2n z) t = (w,u2) /\
  u1.vs_returndata = u2.vs_returndata /\
  ld_shared_agree D f.if_state.vs_call_ctx.cc_address
    (step_taint i f.if_state (update_var v w u1) tn) u1 u2 ==>
  inl_R lo D (step_taint i f.if_state (update_var v w u1) tn) sites dyn clone_ids
    ((f with <|if_state := (update_var v w u1);
       if_occ := occurrence_step f.if_owner HP f.if_occ i (update_var v w u1);
       if_prov := step_prov PG f.if_prov i (update_var v w u1); if_tvar := (step_taint i f.if_state
         (update_var v w u1) tn).t_var|>)::rest)
    (update_var (f.if_var v) w u2)
Proof
  simp_tac (srw_ss()) [LET_THM, Excl "consume_call_outcome_eq"] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `s' = update_var v w u1` >>
  qabbrev_tac `tn' = step_taint i f.if_state s' tn` >>
  qabbrev_tac `bs = TAKE (w2n z) u1.vs_returndata` >>
  `u1 = f.if_state with <|vs_memory := (write_memory_with_expansion (w2n d) bs f.if_state).vs_memory;
     vs_accounts := u1.vs_accounts; vs_transient := u1.vs_transient;
     vs_logs := u1.vs_logs; vs_outcomes := u1.vs_outcomes; vs_requests := u1.vs_requests;
     vs_pending_deletions := u1.vs_pending_deletions; vs_returndata := u1.vs_returndata|> /\
   u2 = t with <|vs_memory := (write_memory_with_expansion (w2n e)
     (TAKE (w2n z) u2.vs_returndata) t).vs_memory;
     vs_accounts := u2.vs_accounts; vs_transient := u2.vs_transient;
     vs_logs := u2.vs_logs; vs_outcomes := u2.vs_outcomes; vs_requests := u2.vs_requests;
     vs_pending_deletions := u2.vs_pending_deletions; vs_returndata := u2.vs_returndata|>` by
    (conj_tac
     >- (qpat_x_assum `consume_call_outcome rq1 _ _ _ = _` mp_tac >>
         simp[venomCallOracleDefsTheory.consume_call_outcome_eq, Abbr`bs`] >>
         strip_tac >> gvs[venom_state_component_equality]) >>
     qpat_x_assum `consume_call_outcome rq2 _ _ _ = _` mp_tac >>
     simp[venomCallOracleDefsTheory.consume_call_outcome_eq] >>
     strip_tac >> gvs[venom_state_component_equality]) >>
  pop_assum strip_assume_tac >>
  `u1.vs_allocas = f.if_state.vs_allocas /\ u1.vs_fmp = f.if_state.vs_fmp` by
    (qpat_assum `u1 = _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `tn'.t_mem = tn.t_mem DIFF {a | w2n d <= a /\ a < w2n d + LENGTH bs} /\
   tn'.t_var = tn.t_var |+ (v,{})` by
    (simp_tac (srw_ss()) [Abbr `tn'`, Abbr `s'`, Abbr `bs`] >>
     match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] (GEN_ALL inl_external_call_taint)) >>
     asm_rewrite_tac[]) >>
  `inl_site_memory_agree sites dyn lo tn'.t_mem u1.vs_memory u2.vs_memory` by
    (`TAKE (w2n z) u2.vs_returndata = bs` by simp[Abbr `bs`] >>
     map_every (fn q => qpat_assum q (fn th => once_rewrite_tac[th]))
       [`u1 = _`, `u2 = _`] >>
     simp[] >> irule inl_site_memory_write_slice >>
     `LENGTH bs <= w2n z` by
       (simp[Abbr `bs`, LENGTH_TAKE_EQ] >> COND_CASES_TAC >> decide_tac) >>
     simp[] >> qexists_tac `tn.t_mem` >> conj_tac
     >- (rpt strip_tac >> fs[]) >>
     fs[inl_R_def, LET_THM]) >>
  `inl_R lo D tn' sites dyn clone_ids ((f with if_state := u1)::rest) u2` by
    (qpat_x_assum `tn'.t_mem = _` kall_tac >>
     simp[inl_R_def, LET_THM] >>
     `u1.vs_call_ctx = f.if_state.vs_call_ctx` by
       (qpat_assum `u1 = _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
     simp[] >>
     map_every (fn q => qpat_x_assum q (fn th => once_rewrite_tac[th]))
       [`u1 = _`, `u2 = _`] >>
     fs[inl_R_def, LET_THM, inl_frontier_def, inl_paid_allocas_cons,
        inl_vars_agree_def, lookup_var_def]) >>
  `occurrence_out f.if_owner HP f.if_occ i s' = NONE /\
   out_prov PG f.if_prov i s' = NONE` by
    (qpat_x_assum `i.inst_opcode = CALL \/ _` strip_assume_tac >>
     simp[occurrence_out_def, out_prov_def]) >>
  `(f with if_state := u1).if_var = f.if_var` by simp[] >>
  pop_assum (pure_once_rewrite_tac o single o SYM) >>
  irule inl_R_write >>
  fs[inl_effect_outputs_def, INJ_DEF, occurrence_step_def, step_prov_def,
     set_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE, op_taint_def,
     inl_value_agree_def, word_agree_except_def, Abbr `s'`] >>
  qexists_tac `w` >> simp[]
QED

Theorem inl_external_call_step:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_outputs = [v] /\
  ((i.inst_opcode = CALL /\
    eval_operands i.inst_operands f.if_state = SOME [gas;addr;value;p;n;d;z] /\
    eval_operands j.inst_operands t = SOME [gas;addr;value;q;n;e;z]) \/
   (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\
    eval_operands i.inst_operands f.if_state = SOME [gas;addr;p;n;d;z] /\
    eval_operands j.inst_operands t = SOME [gas;addr;q;n;e;z])) /\
  (!s'. r = OK s' ==>
     read_memory (w2n p) (w2n n) f.if_state = read_memory (w2n q) (w2n n) t /\
     (!k. k < w2n z ==>
          inl_memory_demand sites dyn lo {} (w2n d+k) (w2n e+k))) /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
               inl_memory_demand sites dyn lo {} a' b' ==>
               (a = a' <=> b = b')) /\
  inl_effect_request_scope D tn f.if_state r /\
  step_inst_base i f.if_state = r ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i r
    (step_inst_base j t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `step_inst_base i f.if_state = r` (SUBST_ALL_TAC o SYM) >>
  `f.if_state.vs_call_ctx = t.vs_call_ctx /\
   ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn f.if_state t` by
    fs[inl_R_def, LET_THM] >>
  `f.if_state.vs_outcomes = t.vs_outcomes` by fs[ld_shared_agree_def] >>
  `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL]` by fs[MEM] >>
  drule_all (BETA_RULE (PURE_REWRITE_RULE [LET_THM] inl_external_call_dispatch)) >>
  strip_tac
  >- simp[inl_effect_result_def, dead_result_rel_def, halt_state_def,
          set_returndata_def] >>
  rename1 `step_inst_base i f.if_state = OK (update_var v w1 u1)` >>
  rename1 `step_inst_base j t = OK (update_var (f.if_var v) w2 u2)` >>
  qpat_assum `step_inst_base i f.if_state = OK _`
    (fn th => qpat_x_assum `inl_effect_request_scope _ _ _ _`
      (assume_tac o PURE_REWRITE_RULE [th])) >>
  qpat_x_assum `!s'. step_inst_base i f.if_state = OK s' ==> _`
    (qspec_then `update_var v w1 u1` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_x_assum `read_memory _ _ _ = read_memory _ _ _ ==> _` drule >>
  strip_tac >>
  drule_all inl_external_call_shared >>
  strip_tac >>
  qpat_x_assum `w1 = w2` SUBST_ALL_TAC >>
  simp[inl_effect_result_def, LET_THM, Excl "consume_call_outcome_eq"] >>
  drule_all (BETA_RULE (PURE_REWRITE_RULE [LET_THM] inl_external_call_rebuild)) >>
  simp[Excl "consume_call_outcome_eq"]
QED
