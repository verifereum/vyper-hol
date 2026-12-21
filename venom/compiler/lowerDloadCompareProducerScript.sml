Theory lowerDloadCompareProducer
Ancestors
  lowerDloadPureEffects lowerDloadVariableTransport lowerDloadMaskBounds
  lowerDloadParamProducer lowerDloadOpaqueExecution venomState
  lowerDloadProvenanceSupport lowerDloadReachableDiscipline
  lowerDloadPairedBoundary lowerDloadOwnership ptrDiscipline
  pointerConfinedDefs contextCodegenRel memLocDefs venomInst
  finite_map list pred_set words o1PassContract
  lowerDloadObservationBounds lowerDloadOrdinaryExecution
  lowerDloadTargetGeometry lowerDloadAllocation lowerDloadDefs unitMemInv

Theorem ld_annotated_compare_shape[local]:
  (!f. MEM f ctx.ctx_functions ==> fn_ptr_ok P f) /\
  ld_annotated_reachable vs0 ctx astk k L AP AG tn fn i s /\
  MEM i.inst_opcode [EQ;LT;GT] /\ i.inst_operands = [a;b] /\
  (ld_op_prov AG a <> NONE \/ ld_op_prov AG b <> NONE) ==>
  ?u v. a = Var u /\ b = Var v /\ u IN fn_pv P fn /\ v IN fn_pv P fn
Proof
  strip_tac >>
  `MEM fn ctx.ctx_functions` by metis_tac[ld_annotated_fn_member] >>
  `fn_ptr_ok P fn` by metis_tac[] >>
  `MEM i (fn_insts fn)` by
    (drule ld_annotated_active_inst >>
     simp[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[EL_MEM]) >>
  `ptr_use_ok P (fn_pv P fn) i` by
    (irule (cj 8 fn_ptr_ok_non_setfmp) >> fs[MEM]) >>
  `(?v. a = Var v /\ v IN fn_pv P fn) \/
    (?v. b = Var v /\ v IN fn_pv P fn)` by
    (spose_not_then assume_tac >>
     `ld_op_prov AG a = NONE /\ ld_op_prov AG b = NONE` by
       (conj_tac >> irule ld_annotated_scalar_prov >>
        goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >> metis_tac[]) >>
  qpat_x_assum `ptr_use_ok _ _ _` mp_tac >>
  qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
  simp[ptr_use_ok_def, is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
  metis_tac[]
QED

Theorem ld_annotated_compare_cases:
  (!f. MEM f ctx.ctx_functions ==> fn_ptr_ok P f) /\
  ptr_discipline F lo ctx vs0 /\
  ld_annotated_reachable vs0 ctx astk k L AP AG tn fn i s /\
  (?stk PG G. frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 ctx stk PG G tn fn i s /\ ~decode_stop G tn fn s /\
    (!v x. FLOOKUP (ld_erase AG) v = SOME x ==> FLOOKUP G v = SOME x) /\
    (!v. FLOOKUP (ld_erase AG) v = NONE ==>
      FLOOKUP G v = NONE \/
      ?b z. FLOOKUP G v = SOME (b,z) /\ dyn_floor ctx vs0 <= b /\
            b + z < dimword (:256))) /\
  MEM i.inst_opcode [EQ;LT;GT] /\ i.inst_operands = [a;b] /\
  (!v owner bs sz. FLOOKUP AG v = SOME (owner,(bs,sz)) ==>
    bs + sz <= dyn_floor ctx s) ==>
  op_taint tn a = {} /\ op_taint tn b = {} /\
  ((ld_op_prov AG a = NONE /\ ld_op_prov AG b = NONE) \/
   ?owner bs sz x y.
     ld_op_prov AG a = SOME(owner,(bs,sz)) /\
     ld_op_prov AG b = SOME(owner,(bs,sz)) /\ 0 < sz /\
     eval_operand a s = SOME x /\ eval_operand b s = SOME y /\
     bs <= w2n x /\ w2n x <= bs+sz /\
     bs <= w2n y /\ w2n y <= bs+sz)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `taint_ok fn tn i s` by (drule_all ld_annotated_taint_ok >> simp[]) >>
  `i.inst_opcode <> ASSIGN /\
   ~MEM i.inst_opcode [MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
    (qpat_assum `MEM i.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
     simp[MEM]) >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
    (rpt strip_tac >> metis_tac[ld_taint_operand_clean]) >>
  `op_taint tn a = {} /\ op_taint tn b = {}` by metis_tac[MEM] >> simp[] >>
  Cases_on `ld_op_prov AG a = NONE /\ ld_op_prov AG b = NONE` >> simp[] >>
  `?u v. a = Var u /\ b = Var v /\ u IN fn_pv P fn /\ v IN fn_pv P fn` by
    (irule ld_annotated_compare_shape >>
     map_every qexists_tac [`AG`, `AP`, `L`, `astk`, `ctx`, `i`, `k`, `s`, `tn`, `vs0`] >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  (* substitute without splitting the opcode MEM: shared_site must stay one goal *)
  rpt BasicProvers.VAR_EQ_TAC >>
  drule_all ld_annotated_access_ok >> strip_tac >>
  `?bs sz x y. FLOOKUP (ld_erase AG) u = SOME(bs,sz) /\
     FLOOKUP (ld_erase AG) v = SOME(bs,sz) /\ 0 < sz /\
     eval_operand (Var u) s = SOME x /\ eval_operand (Var v) s = SOME y /\
     bs <= w2n x /\ w2n x <= bs+sz /\
     bs <= w2n y /\ w2n y <= bs+sz` by suspend "shared_site" >>
  `?oa. FLOOKUP AG u = SOME (oa,(bs,sz))` by
    (fs[ld_erase_lookup, AllCaseEqs()] >> PairCases_on `z` >> gvs[]) >>
  `?ob. FLOOKUP AG v = SOME (ob,(bs,sz))` by
    (fs[ld_erase_lookup, AllCaseEqs()] >> PairCases_on `z` >> gvs[]) >>
  `ld_live astk L AP AG (oa,(bs,sz)) /\
   ld_live astk L AP AG (ob,(bs,sz))` by
    (simp[ld_live_def, ld_selected_def] >> metis_tac[]) >>
  `oa = ob` by
    (drule ld_annotated_owner_separation >>
     disch_then (qspecl_then [`(oa,(bs,sz))`, `(ob,(bs,sz))`] mp_tac) >>
     simp[] >> decide_tac) >>
  simp[ld_op_prov_def] >> metis_tac[]
QED

(* A pointer with a selected site and a DALLOCA pointer never share a
   frame provenance: the site lies below the floor, the region above it. *)
Theorem ld_compare_shared_site[local]:
  (!v x. FLOOKUP (ld_erase AG) v = SOME x ==> FLOOKUP G v = SOME x) /\
  (!v b z. FLOOKUP AG v = NONE /\ FLOOKUP G v = SOME (b,z) ==>
     fl <= b /\ b + z < dimword (:256)) /\
  (!v owner bs sz. FLOOKUP AG v = SOME (owner,(bs,sz)) ==> bs + sz <= fl) /\
  FLOOKUP G (u:string) = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\ 0 < z /\
  (FLOOKUP AG u <> NONE \/ FLOOKUP AG v <> NONE) ==>
  FLOOKUP (ld_erase AG) u = SOME (b,z) /\ FLOOKUP (ld_erase AG) v = SOME (b,z)
Proof
  strip_tac >>
  `!w ow bw zw. FLOOKUP AG w = SOME (ow,(bw,zw)) ==> FLOOKUP G w = SOME (bw,zw)` by
    (rpt strip_tac >>
     qpat_x_assum `!v x. FLOOKUP (ld_erase AG) v = SOME x ==> _` irule >>
     simp[ld_erase_lookup]) >>
  `b + z <= fl` by
    (`?w p. FLOOKUP AG w = SOME p /\ FLOOKUP G w = SOME (b,z)` by
       (Cases_on `FLOOKUP AG u` >> Cases_on `FLOOKUP AG v` >> fs[] >> metis_tac[]) >>
     PairCases_on `p` >> res_tac >> gvs[]) >>
  `FLOOKUP AG u <> NONE /\ FLOOKUP AG v <> NONE` by
    (rpt strip_tac >> res_tac >> decide_tac) >>
  Cases_on `FLOOKUP AG u` >> Cases_on `FLOOKUP AG v` >> fs[] >>
  rename1 `FLOOKUP AG u = SOME pu` >> rename1 `FLOOKUP AG v = SOME pv` >>
  PairCases_on `pu` >> PairCases_on `pv` >> res_tac >> gvs[ld_erase_lookup]
QED

Resume ld_annotated_compare_cases[shared_site]:
  (Q.SUBGOAL_THEN `FLOOKUP AG u <> NONE \/ FLOOKUP AG v <> NONE` assume_tac
   >- (spose_not_then strip_assume_tac >> gvs[ld_op_prov_def]) >>
   `!w ow bw zw. FLOOKUP AG w = SOME (ow,(bw,zw)) ==> FLOOKUP G w = SOME (bw,zw)` by
     (rpt strip_tac >>
      qpat_x_assum `!v x. FLOOKUP (ld_erase AG) v = SOME x ==> _` irule >>
      simp[ld_erase_lookup]) >>
   Q.SUBGOAL_THEN `u IN FDOM G \/ v IN FDOM G` assume_tac
   >- (Cases_on `FLOOKUP AG u` >> Cases_on `FLOOKUP AG v` >> fs[] >>
       rename1 `FLOOKUP AG _ = SOME p` >> PairCases_on `p` >> res_tac >>
       fs[FLOOKUP_DEF]) >>
   qpat_x_assum `access_ok _ _ _ _ _` mp_tac >> rewrite_tac[access_ok_def] >> strip_tac >>
   qpat_x_assum `!u w. (_ \/ _ \/ _) /\ _ ==> _` (qspecl_then [`u`,`v`] mp_tac) >>
   impl_tac >- (fs[MEM] >> metis_tac[]) >>
   strip_tac >>
   rename1 `FLOOKUP G u = SOME (bb,zz)` >>
   rename1 `eval_operand (Var u) s = SOME xx` >>
   rename1 `eval_operand (Var v) s = SOME yy` >>
   mp_tac (Q.INST [`fl` |-> `dyn_floor ctx s`, `b` |-> `bb`, `z` |-> `zz`]
     ld_compare_shared_site) >>
   impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
   qexistsl_tac [`bb`,`zz`,`xx`,`yy`] >> rpt conj_tac >> first_assum ACCEPT_TAC)
QED

Finalise ld_annotated_compare_cases

Theorem ld_annotated_compare_backward:
  (!f. MEM f CS.ctx_functions ==> fn_ptr_ok P f) /\
  ptr_discipline F lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  ld_annotated_reachable vs0 CS astk k L AP AG tn fn i s /\
  (?stk PG G. frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 CS stk PG G tn fn i s /\ ~decode_stop G tn fn s /\
    (!v x. FLOOKUP (ld_erase AG) v = SOME x ==> FLOOKUP G v = SOME x) /\
    (!v. FLOOKUP (ld_erase AG) v = NONE ==>
      FLOOKUP G v = NONE \/
      ?b z. FLOOKUP G v = SOME (b,z) /\ dyn_floor CS vs0 <= b /\
            b + z < dimword (:256))) /\
  callee_first names CS.ctx_functions /\ ld_stack_origin vs0 CS stk fn s0 /\
  LIST_REL (\A g. FINITE A /\
    CARD A <= LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts g)))
    (A::suspended) (fn::MAP (\f. f.cf_fn) stk) /\
  ld_alloc_account keys d A s t /\ d = 32 * SUM (MAP CARD suspended) /\
  (!owner bs sz. ld_live astk L AP AG (owner,(bs,sz)) ==> owner IN live) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    bs+sz <= s.vs_alloca_next /\ bt+sz <= t.vs_alloca_next) /\
  (!v. ld_owned_selection E (FLOOKUP AG v) (FLOOKUP BH v)) /\
  MEM i.inst_opcode [EQ;LT;GT] /\
  i.inst_operands = [a;b] /\ i.inst_outputs = [out] /\
  ld_owned_vars V E AG BH tn un s t /\
  (!v. a = Var v \/ b = Var v ==> v IN V) /\
  step_inst fuelT CT i t = OK t' ==>
  ?s'. step_inst fuelS CS i s = OK s' /\
    ld_owned_vars V E (ld_step_prov AP AG L i) (ld_step_prov BP BH H i)
      (step_taint i s s' tn) (step_taint i t t' un) s' t'
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `op_taint tn a = {} /\ op_taint tn b = {} /\
   ((ld_op_prov AG a = NONE /\ ld_op_prov AG b = NONE) \/
    ?owner bs sz x y.
      ld_op_prov AG a = SOME(owner,(bs,sz)) /\
      ld_op_prov AG b = SOME(owner,(bs,sz)) /\ 0 < sz /\
      eval_operand a s = SOME x /\ eval_operand b s = SOME y /\
      bs <= w2n x /\ w2n x <= bs+sz /\
      bs <= w2n y /\ w2n y <= bs+sz)` by
    (`s.vs_alloca_next <= dyn_floor CS s` by
       (irule ld_annotated_frontier_floor >> metis_tac[]) >>
     `!v owner bs sz. FLOOKUP AG v = SOME (owner,(bs,sz)) ==>
        bs + sz <= dyn_floor CS s` by
       (rpt strip_tac >>
        `?bt. ld_site_entry E owner bs bt sz` by
          (qpat_x_assum `!v. ld_owned_selection E (FLOOKUP AG v) (FLOOKUP BH v)`
             (qspec_then `v` mp_tac) >>
           simp[ld_owned_selection_def] >> metis_tac[]) >>
        `ld_live astk L AP AG (owner,(bs,sz))` by
          (simp[ld_live_def, ld_selected_def] >> metis_tac[]) >>
        `bs+sz <= s.vs_alloca_next` by metis_tac[] >> decide_tac) >>
     drule_all ld_annotated_compare_cases >> simp[])
  >- (irule ld_owned_pure_scalar_backward >> simp[MEM] >>
      fs[MEM] >> metis_tac[]) >>
  `ld_owned_selection E (ld_op_prov AG a) (ld_op_prov BH a)` by
    metis_tac[ld_owned_op_selection] >>
  `?bt. ld_site_entry E owner bs bt sz` by
    (gvs[ld_owned_selection_def] >> metis_tac[]) >>
  `ld_live astk L AP AG (owner,(bs,sz))` by
    (simp[ld_live_def, ld_selected_def] >> metis_tac[ld_op_prov_selected]) >>
  `owner IN live` by metis_tac[] >>
  `bs+sz < dimword(:256) /\ bt+sz < dimword(:256)` by
    (drule_all ld_observed_site_endpoints >> simp[]) >>
  irule ld_owned_compare_backward >> simp[] >> metis_tac[]
QED
