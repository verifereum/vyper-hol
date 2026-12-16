Theory functionInlinerSiteAccessComparison
Ancestors
  functionInlinerSiteShape
  functionInlinerSiteReach functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerSiteGuard functionInlinerSiteAccessTransport
  functionInlinerContract o1PassContract
  o1LowerDloadJointScalar o1LowerDloadAddressArithmetic o1LowerDloadRelocationKernel
  frameRawProjection fcgDefs o1ContractMakeSsaPtrOk
  ptrDiscipline unitShapeDefs venomExecSemantics venomInst venomWf venomState
  words finite_map list pred_set arithmetic

Theorem guarded_comparison_non_retpc[local]:
  inliner_shape_ok C /\
  guarded_frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\
  MEM inst.inst_opcode [LT; GT; EQ] /\
  MEM (Var v) inst.inst_operands ==>
  ~retpc_var fn v
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all inliner_raw_prefix_shape >> strip_tac >>
  irule ld_active_operand_non_retpc >> simp[] >>
  qexistsl_tac [`inst`,`s`] >> fs[retpc_use_ok_def]
QED

(* The relocation in the reverse witness is for the occurrence lookup of
   this very frame. Positive size rules out the dynamic zero-size escape. *)
Theorem inl_bounded_pointer_eval[local]:
  inl_R lo D tn sites dyn clone_ids (frame::frames) t /\
  ~retpc_var frame.if_fn v /\
  eval_operand (Var v) frame.if_state = SOME x /\
  FLOOKUP frame.if_prov v = SOME (b,z) /\ 0 < z /\
  b <= w2n x /\ w2n x <= b + z /\
  b + z < dimword (:256) /\ c + z < dimword (:256) /\
  (case FLOOKUP frame.if_occ v of
     SOME id => FLOOKUP sites id = SOME (b,c,z)
   | NONE => FLOOKUP dyn (b,z) = SOME c) ==>
  ?y. eval_operand (Var (frame.if_var v)) t = SOME y /\
      c <= w2n y /\ w2n y <= c + z
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inl_vars_agree sites dyn frame t /\ frame.if_state.vs_labels = t.vs_labels` by
    (drule inl_R_vars_labels >> simp[]) >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  drule_all (SRULE [op_prov_def]
    (Q.INST [`op` |-> `Var v`] (SPEC_ALL inl_eval_operand))) >>
  disch_then (qspec_then `tn` (qx_choose_then `y` strip_assume_tac)) >>
  `y = x + n2w c - n2w b` by
    (Cases_on `FLOOKUP frame.if_occ v` >>
     gvs[inl_value_agree_def, ld_value_agree_pointer]) >>
  `w2n y = c + (w2n x - b)` by
    (qpat_x_assum `y = _` (pure_once_rewrite_tac o single) >>
     irule lower_dload_translate_endpoint >> simp[] >> qexists_tac `z` >> simp[]) >>
  qexists_tac `y` >> simp[] >> decide_tac
QED

Theorem inline_site_comparison_back:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
  fixed_region_reserved lo C /\ inliner_guarded_access lo C vs /\
  inliner_checked_reachable vs (C with ctx_functions := fns)
    tstk tPG tG ttn tfn ti t /\
  inliner_headroom_at (C with ctx_functions := fns) t /\
  ~cut_safe_decode_stop tG ttn tfn t /\ ~inliner_cut_safe_window tfn t /\
  (!ctx stk PG G tn fn inst s op b z.
     guarded_frame_reachable vs ctx stk PG G tn fn inst s /\
     op_prov G op = SOME (b,z) ==> b + z < dimword (:256)) ==>
  !u w. (ti.inst_opcode = LT \/ ti.inst_opcode = GT \/ ti.inst_opcode = EQ) /\
        ti.inst_operands = [Var u; Var w] /\ (u IN FDOM tG \/ w IN FDOM tG) ==>
    ?c z x y. FLOOKUP tG u = SOME (c,z) /\ FLOOKUP tG w = SOME (c,z) /\
      0 < z /\ eval_operand (Var u) t = SOME x /\ eval_operand (Var w) t = SOME y /\
      c <= w2n x /\ w2n x <= c + z /\ c <= w2n y /\ w2n y <= c + z
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac inliner_checked_reachable_guarded >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM ti.inst_opcode [LT; GT; EQ]` by fs[] >>
  `~MEM ti.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP]` by fs[] >>
  drule_all (SRULE [] (Q.INST [`C'` |-> `C with ctx_functions := fns`]
                         (SPEC_ALL inline_site_reach_back))) >>
  disch_then (mp_tac o CONJUNCT1) >> disch_then drule_all >> strip_tac >>
  `inst.inst_opcode = ti.inst_opcode` by fs[] >>
  qpat_x_assum `ti.inst_opcode <> ASSIGN /\ _ ==> ti.inst_operands = MAP _ _ /\ _`
    (fn th => mp_tac th >> (impl_tac >- fs[]) >>
              disch_then (map_every assume_tac o CONJUNCTS)) >>
  `?a d. inst.inst_operands = [Var a; Var d] /\ frame.if_var a = u /\ frame.if_var d = w` by
    (irule mssa_map_two_vars >> metis_tac[]) >>
  `!v. MEM (Var v) inst.inst_operands ==>
    case FLOOKUP frame.if_prov v of
       NONE => FLOOKUP tG (frame.if_var v) = NONE
     | SOME (b,z) => ?c. FLOOKUP tG (frame.if_var v) = SOME (c,z) /\
         (case FLOOKUP frame.if_occ v of SOME id => FLOOKUP sites id = SOME (b,c,z)
          | NONE => FLOOKUP dyn (b,z) = SOME c \/ z = 0)` by
    (rpt strip_tac >> qpat_assum `!op. MEM op inst.inst_operands ==> _ /\ _`
       (qspec_then `Var v` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (ACCEPT_TAC o SIMP_RULE (srw_ss()) [op_prov_def] o CONJUNCT1 o CONJUNCT2)) >>
  `access_ok lo frame.if_prov frame.if_fn inst frame.if_state` by
    metis_tac[inliner_guarded_frame_access] >>
  `?b z x y. FLOOKUP frame.if_prov a = SOME (b,z) /\
      FLOOKUP frame.if_prov d = SOME (b,z) /\ 0 < z /\
      eval_operand (Var a) frame.if_state = SOME x /\
      eval_operand (Var d) frame.if_state = SOME y /\
      b <= w2n x /\ w2n x <= b + z /\ b <= w2n y /\ w2n y <= b + z` by
    (qpat_x_assum `access_ok _ _ _ _ _`
       (qspecl_then [`a`,`d`] mp_tac o CONJUNCT2 o ONCE_REWRITE_RULE [access_ok_def]) >>
     `a IN FDOM frame.if_prov \/ d IN FDOM frame.if_prov` suffices_by simp[] >>
     spose_not_then assume_tac >> fs[DE_MORGAN_THM] >>
     qpat_assum `!v. MEM (Var v) inst.inst_operands ==> _`
       (fn th => mp_tac (Q.SPEC `a` th) >> mp_tac (Q.SPEC `d` th)) >>
     fs[FLOOKUP_DEF]) >>
  `!v. MEM (Var v) inst.inst_operands /\ FLOOKUP frame.if_prov v = SOME (b,z) ==>
    ?c. FLOOKUP tG (frame.if_var v) = SOME (c,z) /\
        (case FLOOKUP frame.if_occ v of SOME id => FLOOKUP sites id = SOME (b,c,z)
         | NONE => FLOOKUP dyn (b,z) = SOME c)` by
    (rpt strip_tac >> qpat_assum `!v. MEM (Var v) inst.inst_operands ==> _`
       (qspec_then `v` mp_tac) >>
     Cases_on `FLOOKUP frame.if_occ v` >> simp[]) >>
  qpat_x_assum `!v. MEM (Var v) inst.inst_operands /\ _ ==> ?c. _`
    (fn th => qspec_then `a` mp_tac th >> qspec_then `d` mp_tac th) >>
  simp[] >>
  disch_then (qx_choose_then `c'` strip_assume_tac) >>
  disch_then (qx_choose_then `c` strip_assume_tac) >>
  `c' = c` by
    (qpat_assum `!u v b z. _ ==> op_prov tG _ = op_prov tG _`
       (qspecl_then [`a`,`d`,`b`,`z`] mp_tac) >> simp[op_prov_def]) >>
  qpat_x_assum `c' = c` SUBST_ALL_TAC >>
  `op_prov frame.if_prov (Var a) = SOME (b,z)` by simp[op_prov_def] >>
  `op_prov tG (Var u) = SOME (c,z)` by simp[op_prov_def] >>
  qpat_x_assum `!ctx stk PG G tn fn i s op b z. _ ==> _ < dimword (:256)` imp_res_tac >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  `MEM inst.inst_opcode [LT; GT; EQ]` by simp[] >>
  `!v. MEM (Var v) inst.inst_operands ==> ~retpc_var frame.if_fn v` by
    (rpt strip_tac >> drule_all guarded_comparison_non_retpc >> simp[]) >>
  `~retpc_var frame.if_fn a /\ ~retpc_var frame.if_fn d` by fs[] >>
  `(?tx. eval_operand (Var (frame.if_var a)) t = SOME tx /\ c <= w2n tx /\ w2n tx <= c + z) /\
   (?ty. eval_operand (Var (frame.if_var d)) t = SOME ty /\ c <= w2n ty /\ w2n ty <= c + z)` by
    (conj_tac >> irule inl_bounded_pointer_eval >> simp[] >>
     rpt (goal_assum (drule_at Any) >> simp[])) >>
  qexistsl_tac [`c`, `z`, `tx`, `ty`] >>
  qpat_x_assum `eval_operand (Var (frame.if_var a)) t = SOME tx` mp_tac >>
  qpat_x_assum `eval_operand (Var (frame.if_var d)) t = SOME ty` mp_tac >> simp[]
QED
