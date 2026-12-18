Theory functionInlinerSiteReachSync
Ancestors
  fcgReachableContext
  functionInlinerSeedMargin
  memLocDefs codegenRel
  simplifyCfgFramePrefixes simplifyCfgMergeSemantics
  frameRelocationCopyTaint frameRelocationGuardedValues functionInlinerSiteStep
  frameRawProjection o1ContractSimplifyCfgSrcFrame simplifyCfgAvailability contextRawReachable allocaFrontierBound unitShapeDefs
  functionInlinerSiteGuard functionInlinerSiteRun functionInlinerSiteShape functionInlinerSiteRel
  functionInlinerOrigin
  functionInlinerSiteAccessAllocation functionInlinerSiteInv
  functionInlinerContract o2FunctionInlinerContract o2PassContract o1LowerDloadOccurrence o1LowerDloadSourceEntry
  o1LowerDloadEntryFetch o1LowerDloadJointRelation o1LowerDloadJointCompare
  o1LowerDloadRelocationKernel o1PassContract frameJointTransition frameExecutionPrefix
  frameOriginHistory functionInlinerSiteReplayExit functionInlinerSiteFitAllocGeometry
  instIdxIndep decodeAbortDefs decodeStopReach[qualified] venomExecProofs readWindowTransport[qualified]
  functionInlinerDecodeHeadroom
  contextCodegenRel ctxLookupAgree ctxLookupAgreeHelpers unitTransformDefs
  ptrDiscipline venomInst venomWf venomState finite_map pred_set words list rich_list arithmetic
Libs wordsLib

Theorem inl_reach_source_shape_at:
  inliner_shape_ok_at shape C /\ frame_reachable vs C stk PG G tn fn i s ==>
  MEM fn (reachable_ctx C).ctx_functions /\ MEM i (fn_insts fn) /\
  o1_fn_shape_at shape (reachable_ctx C) fn /\ wf_function fn /\ fn_inst_wf fn /\
  fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\ opaque_use_ok fn /\
  inst_wf i /\ inst_shape_ok_at shape i
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all frame_reachable_raw >> strip_tac >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf_at] >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  drule_then strip_assume_tac raw_reachable_members >>
  drule_all inliner_raw_prefix_shape_at >> strip_tac >>
  drule_all inliner_reachable_fn_shape_at >> strip_tac >> simp[] >>
  Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]
QED

Theorem inl_reach_source_shape:
  inliner_shape_ok C /\ frame_reachable vs C stk PG G tn fn i s ==>
  MEM fn (reachable_ctx C).ctx_functions /\ MEM i (fn_insts fn) /\
  o1_fn_shape (reachable_ctx C) fn /\ wf_function fn /\ fn_inst_wf fn /\
  fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\ opaque_use_ok fn /\
  inst_wf i /\ label_positions_ok i
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] inl_reach_source_shape_at) >>
  simp[inst_shape_ok_def]
QED

Theorem inl_reach_source_cursor_at:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s ==>
  i.inst_opcode <> PHI /\
  !v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)
Proof
  strip_tac >> drule_all inl_reach_source_shape_at >> strip_tac >>
  `?r. fn_entry_state fn r /\ frame_reach C fn r i s` by
    (irule scfg_frame_reachable_entry_root >>
     drule_then strip_assume_tac inliner_shape_context_functions_at >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  conj_tac
  >- (drule_all scfg_frame_reach_decompose >> strip_tac >>
      metis_tac[scfg_wf_prefix_instruction_nonphi]) >>
  metis_tac[scfg_frame_operand_defined, scfg_frame_reach_decompose,
            scfg_wf_prefix_instruction_nonphi]
QED

Theorem inl_reach_source_cursor:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s ==>
  i.inst_opcode <> PHI /\
  !v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_source_cursor_at))
QED

Theorem inl_reach_nonphi_source:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s ==>
  label_positions_ok i /\ opaque_use_ok fn /\ wf_function fn /\ inst_wf i /\
  !v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)
Proof
  strip_tac >> drule_all inl_reach_source_shape >> strip_tac >>
  metis_tac[inl_reach_source_cursor]
QED

Datatype:
  inl_reach_cursor = <| rc_stack : call_frame list;
                         rc_params : (num # num) option list;
                         rc_prov : (string, num # num) fmap;
                         rc_taint : taint;
                         rc_fn : ir_function;
                         rc_inst : instruction;
                         rc_state : venom_state |>
End

Datatype:
  inl_reach_witness = <| rw_next : num;
                          rw_owner : num;
                          rw_occ_stack : occurrence_frame list;
                          rw_births : (num # num, num # num) fmap;
                          rw_occ_params : (num # num) option list;
                          rw_occ : (string, num # num) fmap;
                          rw_frame : inl_frame;
                          rw_coframes : inl_frame list;
                          rw_activation : inl_activation;
                          rw_suspended : (inl_frame # inl_frame list # inl_activation) list;
                          rw_sites : (num # num, num # num # num) fmap;
                          rw_dyn : (num # num, num) fmap |>
End

Definition inl_reach_guarded_def:
  inl_reach_guarded vs C c <=>
    guarded_frame_reachable vs C c.rc_stack c.rc_params c.rc_prov
      c.rc_taint c.rc_fn c.rc_inst c.rc_state
End

Definition inl_reach_active_def:
  inl_reach_active c <=> active_inst c.rc_fn c.rc_inst c.rc_state
End

(* The candidate relocation can have a different index from the window. *)
Triviality inl_reach_decode_reloc_from_prefix:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!reloc t.
    (!v b sz. FLOOKUP G v = SOME (b,sz) ==>
      (reloc v = b \/ reloc v + sz < dimword (:256)) /\
      (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
    (!u v b sz. FLOOKUP G u = SOME (b,sz) /\
      FLOOKUP G v = SOME (b,sz) /\ 0 < sz ==> reloc u = reloc v) /\
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
      lookup_var v t = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)) /\
    t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
    t.vs_data_section = s.vs_data_section ==>
    decode_abort_prefix_at bb (t with vs_inst_idx := s.vs_inst_idx)) ==>
  decode_prefix_reloc_ok G tn fn s
Proof
  simp[decode_prefix_reloc_ok_def] >>
  strip_tac >> rpt gen_tac >> disch_tac >>
  qpat_x_assum `!reloc t. _` (qspecl_then [`reloc`, `t`] mp_tac) >>
  asm_rewrite_tac[] >>
  `(t with vs_inst_idx := s.vs_inst_idx) =
    t with <|vs_prev_bb := t.vs_prev_bb; vs_current_bb := t.vs_current_bb;
             vs_inst_idx := s.vs_inst_idx|>` by simp[venom_state_component_equality] >>
  pop_assum (pure_once_rewrite_tac o single) >>
  simp[readWindowTransportTheory.decode_abort_prefix_at_coordinates]
QED

(* Occurrence-based provenance wins over the base/size lookup. Zero-sized
   non-occurrence pointers need not have an entry in the dynamic map. *)
Definition inl_reach_prov_def:
  inl_reach_prov sites dyn h g tg <=>
    case g of
      NONE => tg = NONE
    | SOME (b,z) => ?c. tg = SOME (c,z) /\
        (case h of
           SOME id => FLOOKUP sites id = SOME (b,c,z)
         | NONE => FLOOKUP dyn (b,z) = SOME c \/ z = 0)
End

Theorem inl_reach_prov_submaps:
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\ inl_reach_prov sites dyn h g q ==>
  inl_reach_prov sites' dyn' h g q
Proof
  Cases_on `g` >> simp[inl_reach_prov_def] >>
  PairCases_on `x` >> Cases_on `h` >> simp[inl_reach_prov_def] >>
  fs[SUBMAP_FLOOKUP_EQN] >> metis_tac[]
QED

(* Two live positive-sized ranges at the same source address cannot be
   split between a static occurrence and the dynamic part of the heap. *)
Theorem aligned_prov_separation[local]:
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites X) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn s t /\
  FLOOKUP dyn (b,z) = SOME p /\ FLOOKUP sites id = SOME (b,q,z) ==> F
Proof
  strip_tac >>
  `0 < z /\ dyn_floor C vs <= b /\ b + z <= w2n s.vs_fmp` by
    (fs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  Cases_on `ctx_has_dalloca C`
  >- (fs[ld_dyn_floor_ok_def] >>
      qpat_assum `!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> _`
        (qspecl_then [`id`, `b`, `q`, `z`] mp_tac) >>
      simp[] >> decide_tac) >>
  qspec_then `s.vs_fmp` assume_tac wordsTheory.w2n_lt >>
  fs[dyn_floor_def] >> decide_tac
QED

Theorem aligned_prov_unique:
  ld_joint_geometry sites (X : (num # num) |-> num # num) lo geom_owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites X) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn source target /\
  inl_reach_prov sites dyn h1 (SOME (b,z)) g1 /\
  inl_reach_prov sites dyn h2 (SOME (b,z)) g2 /\ 0 < z ==>
  g1 = g2
Proof
  Cases_on `z` >> Cases_on `h1` >> Cases_on `h2` >>
  simp[inl_reach_prov_def] >> strip_tac
  >- gvs[]
  >- metis_tac[aligned_prov_separation]
  >- metis_tac[aligned_prov_separation]
  >- (`0 < SUC n` by simp[] >>
      metis_tac[ld_joint_geometry_positive_source_unique])
QED

Definition inl_reach_param_ghost_def:
  inl_reach_param_ghost sites dyn HP PG tPG <=>
    LENGTH HP = LENGTH PG /\
    LIST_REL (\(h,g) tg. inl_reach_prov sites dyn h g tg) (ZIP (HP,PG)) tPG
End

Theorem inl_reach_param_ghost_submaps:
  inl_reach_param_ghost sites dyn HP PG tPG /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  inl_reach_param_ghost sites' dyn' HP PG tPG
Proof
  simp[inl_reach_param_ghost_def] >> strip_tac >> irule LIST_REL_mono >>
  goal_assum (drule_at Any) >> simp[pairTheory.FORALL_PROD] >>
  metis_tac[inl_reach_prov_submaps]
QED

(* The restored map must still contain a surviving positive-sized argument. *)
Theorem inl_reach_param_ghost_saved:
  inl_reach_param_ghost sites dyn HP PG tPG /\
  saved SUBMAP dyn /\ LENGTH PG <= LENGTH src /\
  inl_param_values sites saved bound HP PG src dst ==>
  inl_reach_param_ghost sites saved HP PG tPG
Proof
  simp[inl_reach_param_ghost_def] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `LIST_REL _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [LIST_REL_EL_EQN]) >>
  `LENGTH PG = LENGTH tPG` by fs[LENGTH_ZIP, MIN_DEF] >>
  asm_simp_tac (srw_ss()) [LIST_REL_EL_EQN, LENGTH_ZIP, EL_ZIP] >>
  qx_gen_tac `k` >> strip_tac >>
  `k < LENGTH HP /\ k < LENGTH PG /\ k < LENGTH src` by decide_tac >>
  `k < LENGTH (ZIP (HP,PG))` by simp[] >>
  `EL k (ZIP (HP,PG)) = (EL k HP,EL k PG)` by (irule EL_ZIP >> simp[]) >>
  `inl_reach_prov sites dyn (EL k HP) (EL k PG) (EL k tPG)` by
    (qpat_assum `k < LENGTH (ZIP (HP,PG))` (fn bound =>
      qpat_assum `!n. n < LENGTH (ZIP _) ==> _` (qspec_then `k` (mp_tac o
        (fn th => MP th bound)))) >>
     qpat_assum `EL k (ZIP (HP,PG)) = _`
       (fn th => PURE_REWRITE_TAC [th] >> simp[pairTheory.UNCURRY, pairTheory.pair_case_thm])) >>
  `inl_value_agree_bounded sites saved bound (EL k HP) (EL k PG) {}
     (EL k src) (EL k dst)` by
    (qpat_assum `inl_param_values _ _ _ _ _ _ _`
      (mp_tac o CONJUNCT2 o REWRITE_RULE [inl_param_values_def]) >>
     disch_then (qspec_then `k` mp_tac) >> simp[]) >>
  Cases_on `EL k PG` >- fs[inl_reach_prov_def] >>
  PairCases_on `x` >> Cases_on `EL k HP` >>
  fs[inl_reach_prov_def] >>
  fs[inl_value_agree_bounded_def, inl_value_agree_def] >>
  qpat_assum `saved SUBMAP dyn`
    (mp_tac o Q.SPEC `(x0,x1)` o REWRITE_RULE [SUBMAP_FLOOKUP_EQN]) >>
  simp[]
QED

(* Only bindings belonging to the source activation are compared. The
   target environment may also contain dead bindings from earlier calls. *)
Definition inl_reach_frame_ghost_def:
  inl_reach_frame_ghost sites dyn f tG tv <=>
    !v. v IN FDOM f.if_state.vs_vars ==>
      inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
        (FLOOKUP tG (f.if_var v)) /\
      op_taint (entry_taint with t_var := tv) (Var (f.if_var v)) SUBSET
      op_taint (entry_taint with t_var := f.if_tvar) (Var v)
End

(* A discarded binding may still have target provenance. Decoder replay
   needs provenance for source spans and for untainted scalar values. *)
Definition inl_reach_decode_ghost_def:
  inl_reach_decode_ghost sites dyn f tG tv <=>
    !v. v IN FDOM f.if_state.vs_vars /\
        (IS_SOME (FLOOKUP f.if_prov v) \/
         op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) ==>
      inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
        (FLOOKUP tG (f.if_var v)) /\
      op_taint (entry_taint with t_var := tv) (Var (f.if_var v)) SUBSET
      op_taint (entry_taint with t_var := f.if_tvar) (Var v)
End

Theorem inl_reach_frame_decode_ghost:
  inl_reach_frame_ghost sites dyn f tG tv ==>
  inl_reach_decode_ghost sites dyn f tG tv
Proof
  simp[inl_reach_frame_ghost_def, inl_reach_decode_ghost_def]
QED

Triviality inl_reach_projected_decode_ghost:
  inl_frame_projection discarded f s G H tv /\
  (!v. v IN FDOM s.vs_vars /\ v NOTIN discarded ==>
    inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
      (FLOOKUP tG (f.if_var v)) /\
    op_taint (entry_taint with t_var := ttv) (Var (f.if_var v)) SUBSET
    op_taint (entry_taint with t_var := f.if_tvar) (Var v)) ==>
  inl_reach_decode_ghost sites dyn f tG ttv
Proof
  simp[inl_reach_decode_ghost_def, inl_frame_projection_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `v IN discarded` >>
  gvs[FLOOKUP_DRESTRICT, inl_decode_mask_tvar_def, op_taint_def,
      FLOOKUP_FUNION, FLOOKUP_FUN_FMAP, UNIV_NOT_EMPTY] >> metis_tac[SUBSET_EMPTY]
QED

Definition inl_reach_zero_offsets_def:
  inl_reach_zero_offsets f tG t <=>
    !v b0 b1 x.
      ~retpc_var f.if_fn v /\
      FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = SOME (b0,0) /\
      FLOOKUP tG (f.if_var v) = SOME (b1,0) /\
      lookup_var v f.if_state = SOME x ==>
      ?y. lookup_var (f.if_var v) t = SOME y /\
          x - n2w b0 = y - n2w b1
End

Theorem inl_reach_zero_operand:
  inl_reach_zero_offsets f tG t /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = SOME (b,0) /\
  op_prov tG (inl_map_operand f.if_var op) = SOME (c,0) /\
  eval_operand op f.if_state = SOME x /\
  eval_operand (inl_map_operand f.if_var op) t = SOME y ==>
  x - n2w b = y - n2w c
Proof
  Cases_on `op` >>
  simp[op_prov_def, inl_map_operand_def, eval_operand_def, inl_reach_zero_offsets_def] >>
  rename1 `FLOOKUP f.if_occ v = NONE` >>
  strip_tac >>
  first_x_assum (qspecl_then [`v`, `b`, `c`, `x`] mp_tac) >> simp[]
QED

Triviality inl_reach_restore_prov:
  inl_scratch_live_values removed saved dyn f t (restored_fmp:bytes32) /\
  v NOTIN removed /\ ~retpc_var f.if_fn v /\
  lookup_var v f.if_state = SOME x /\
  inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v) dst ==>
  inl_reach_prov sites saved (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v) dst
Proof
  Cases_on `FLOOKUP f.if_prov v` >> simp[inl_reach_prov_def] >>
  PairCases_on `x'` >>
  Cases_on `FLOOKUP f.if_occ v` >> simp[inl_reach_prov_def] >>
  Cases_on `span1 = 0` >> simp[] >>
  simp[inl_scratch_live_values_def] >> metis_tac[]
QED

(* SETFMP keeps the variable files. Restrict the source ghost view to the
   surviving operands while the target continues to use its actual ghosts. *)
Theorem inl_reach_projected_restore_ghost:
  inl_frame_projection discarded f s G H tv /\
  inl_frame_projection (discarded UNION removed) g u G H tv /\
  g.if_fn = f.if_fn /\ g.if_var = f.if_var /\ u.vs_vars = s.vs_vars /\
  inl_scratch_live_values removed saved dyn f t (restored_fmp:bytes32) /\
  (!v. v IN FDOM s.vs_vars /\ v NOTIN discarded /\ ~retpc_var f.if_fn v ==>
    inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
      (FLOOKUP tG (f.if_var v)) /\
    op_taint (entry_taint with t_var := ttv) (Var (f.if_var v)) SUBSET
    op_taint (entry_taint with t_var := f.if_tvar) (Var v)) ==>
  !v. v IN FDOM u.vs_vars /\ v NOTIN discarded UNION removed /\ ~retpc_var g.if_fn v ==>
    inl_reach_prov sites saved (FLOOKUP g.if_occ v) (FLOOKUP g.if_prov v)
      (FLOOKUP tG (g.if_var v)) /\
    op_taint (entry_taint with t_var := ttv) (Var (g.if_var v)) SUBSET
    op_taint (entry_taint with t_var := g.if_tvar) (Var v)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qx_gen_tac `v` >> strip_tac >>
  `v NOTIN discarded /\ v NOTIN removed` by fs[] >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `v IN FDOM s.vs_vars /\ ~retpc_var f.if_fn v` by metis_tac[] >>
  `FLOOKUP f.if_occ v = FLOOKUP H v /\ FLOOKUP f.if_prov v = FLOOKUP G v /\
   FLOOKUP g.if_occ v = FLOOKUP H v /\ FLOOKUP g.if_prov v = FLOOKUP G v /\
   FLOOKUP f.if_tvar v = FLOOKUP tv v /\ FLOOKUP g.if_tvar v = FLOOKUP tv v` by
    fs[inl_frame_projection_def, FLOOKUP_DRESTRICT, inl_decode_mask_tvar_unmasked] >>
  `?x. lookup_var v f.if_state = SOME x` by
    (qexists_tac `s.vs_vars ' v` >> fs[lookup_var_def, FLOOKUP_DEF]) >>
  qpat_assum `!v. v IN FDOM s.vs_vars /\ v NOTIN discarded /\ _ ==> _`
    (qspec_then `v` mp_tac) >> impl_tac >- fs[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_reach_restore_prov >>
  conj_tac >- metis_tac[] >>
  `op_taint (entry_taint with t_var := g.if_tvar) (Var v) =
   op_taint (entry_taint with t_var := f.if_tvar) (Var v)` by
    (simp[op_taint_def] >> metis_tac[]) >>
  metis_tac[]
QED

Definition inl_reach_live_ghost_def:
  inl_reach_live_ghost discarded sites dyn f tG tv <=>
    !v. v IN FDOM f.if_state.vs_vars /\ v NOTIN discarded ==>
      inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
        (FLOOKUP tG (f.if_var v)) /\
      op_taint (entry_taint with t_var := tv) (Var (f.if_var v)) SUBSET
      op_taint (entry_taint with t_var := f.if_tvar) (Var v)
End

Theorem inl_reach_live_ghost_submaps:
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  inl_reach_live_ghost discarded sites dyn f tG ttv ==>
  inl_reach_live_ghost discarded sites' dyn' f tG ttv
Proof
  simp[inl_reach_live_ghost_def] >> metis_tac[inl_reach_prov_submaps]
QED

Theorem inl_reach_live_ghost_saved:
  inl_scratch_live_values {} saved dyn f t (restored_fmp:bytes32) /\
  (!v. retpc_var f.if_fn v ==> FLOOKUP f.if_prov v = NONE) /\
  inl_reach_live_ghost discarded sites dyn f tG ttv ==>
  inl_reach_live_ghost discarded sites saved f tG ttv
Proof
  simp[inl_reach_live_ghost_def] >> strip_tac >> qx_gen_tac `v` >> strip_tac >>
  qpat_assum `!v. v IN FDOM _ /\ _ ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `retpc_var f.if_fn v`
  >- (`FLOOKUP f.if_prov v = NONE` by metis_tac[] >> fs[inl_reach_prov_def]) >>
  `lookup_var v f.if_state = SOME (f.if_state.vs_vars ' v)` by
    simp[lookup_var_def, FLOOKUP_DEF] >>
  mp_tac (Q.INST [`removed` |-> `{}:string set`, `x` |-> `f.if_state.vs_vars ' v`,
    `dst` |-> `FLOOKUP tG (f.if_var v)`] (SPEC_ALL inl_reach_restore_prov)) >>
  simp[]
QED

Theorem inl_reach_live_operand:
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\ f.if_tvar = tn.t_var /\
  (!v. op = Var v ==> v IN FDOM f.if_state.vs_vars /\ v NOTIN discarded) ==>
  op_taint tt (inl_map_operand f.if_var op) SUBSET op_taint tn op /\
  inl_reach_prov sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
    (op_prov tG (inl_map_operand f.if_var op))
Proof
  Cases_on `op` >> simp[inl_map_operand_def, op_taint_def, op_prov_def,
    inl_reach_prov_def] >>
  simp[inl_reach_live_ghost_def, op_taint_def] >> metis_tac[inl_reach_prov_def]
QED

Theorem inl_reach_live_ghost_restore:
  inl_frame_projection discarded f s G H tv /\
  inl_frame_projection (discarded UNION removed) g u G H tv /\
  g.if_fn = f.if_fn /\ g.if_var = f.if_var /\ u.vs_vars = s.vs_vars /\
  inl_scratch_live_values removed saved dyn f t (restored_fmp:bytes32) /\
  (!v. retpc_var f.if_fn v ==> FLOOKUP G v = NONE) /\
  inl_reach_live_ghost discarded sites dyn f tG ttv ==>
  inl_reach_live_ghost (discarded UNION removed) sites saved g tG ttv
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s /\ g.if_state = u` by fs[inl_frame_projection_def] >>
  `!v. v IN FDOM u.vs_vars /\ v NOTIN discarded UNION removed /\
       ~retpc_var g.if_fn v ==>
    inl_reach_prov sites saved (FLOOKUP g.if_occ v) (FLOOKUP g.if_prov v)
      (FLOOKUP tG (g.if_var v)) /\
    op_taint (entry_taint with t_var := ttv) (Var (g.if_var v)) SUBSET
    op_taint (entry_taint with t_var := g.if_tvar) (Var v)` by
    (mp_tac (SPEC_ALL inl_reach_projected_restore_ghost) >>
     impl_tac >- fs[inl_reach_live_ghost_def] >> disch_then ACCEPT_TAC) >>
  qpat_assum `inl_reach_live_ghost discarded sites dyn f tG ttv`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_reach_live_ghost_def]) >>
  pure_rewrite_tac [inl_reach_live_ghost_def] >>
  qx_gen_tac `v` >> strip_tac >>
  `v IN FDOM s.vs_vars /\ v NOTIN discarded /\ v NOTIN removed` by gvs[] >>
  Cases_on `retpc_var g.if_fn v` >- (
    `FLOOKUP G v = NONE` by metis_tac[] >>
    `FLOOKUP f.if_prov v = NONE /\ FLOOKUP g.if_prov v = NONE /\
     FLOOKUP f.if_tvar v = FLOOKUP g.if_tvar v` by
       fs[inl_frame_projection_def, FLOOKUP_DRESTRICT, inl_decode_mask_tvar_unmasked] >>
    qpat_assum `!v. v IN FDOM f.if_state.vs_vars /\ _ ==> _`
      (qspec_then `v` mp_tac) >>
    impl_tac >- gvs[] >>
    disch_then (fn th =>
      let
        val prov = SIMP_RULE (srw_ss())
          [inl_reach_prov_def, ASSUME ``FLOOKUP f.if_prov v = NONE``]
          (CONJUNCT1 th)
      in assume_tac prov >> assume_tac (CONJUNCT2 th) end) >>
    qpat_x_assum `FLOOKUP f.if_tvar v = FLOOKUP g.if_tvar v`
      (fn th => simp[inl_reach_prov_def, op_taint_def, GSYM th]) >>
    fs[op_taint_def]) >>
  qpat_assum `!v. v IN FDOM u.vs_vars /\ _ ==> _`
    (qspec_then `v` mp_tac) >> gvs[]
QED

Definition inl_reach_zero_param_offsets_def:
  inl_reach_zero_param_offsets HP PG tPG src dst <=>
    !k b0 b1.
      k < LENGTH HP /\ k < LENGTH PG /\ k < LENGTH tPG /\
      k < LENGTH src /\ k < LENGTH dst /\
      EL k HP = NONE /\ EL k PG = SOME (b0,0) /\ EL k tPG = SOME (b1,0) ==>
      EL k src - (n2w b0:bytes32) = EL k dst - n2w b1
End

Triviality inl_reach_word_offset:
  (x : bytes32) - b = y - c ==> y = x + c - b
Proof
  metis_tac[WORD_EQ_SUB_LADD, WORD_ADD_SUB_SYM]
QED

Triviality inl_reach_decode_paired_value:
  inl_vars_agree sites dyn f t /\
  inl_reach_decode_ghost sites dyn f tG tt.t_var /\
  inl_reach_zero_offsets f tG t /\ f.if_tvar = tn.t_var /\
  (FLOOKUP f.if_prov v = NONE ==> FLOOKUP f.if_occ v = NONE) /\
  ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x ==>
  ?y. lookup_var (f.if_var v) t = SOME y /\
    (op_taint tn (Var v) = {} ==>
       op_taint tt (Var (f.if_var v)) = {} /\
       (FLOOKUP f.if_prov v = NONE ==> FLOOKUP tG (f.if_var v) = NONE /\ y = x) /\
       (!b z c. FLOOKUP f.if_prov v = SOME (b,z) /\
          FLOOKUP tG (f.if_var v) = SOME (c,z) ==> y = x + n2w c - n2w b))
Proof
  strip_tac >>
  `v IN FDOM f.if_state.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF] >>
  `?y. lookup_var (f.if_var v) t = SOME y /\
    inl_value_agree_bounded sites dyn (w2n t.vs_fmp)
      (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v) (op_taint tn (Var v)) x y` by
    (fs[inl_vars_agree_def, op_taint_def] >> metis_tac[]) >>
  qexists_tac `y` >> asm_rewrite_tac[] >> strip_tac >>
  `inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
      (FLOOKUP tG (f.if_var v)) /\
    op_taint tt (Var (f.if_var v)) = {}` by
    (fs[inl_reach_decode_ghost_def, op_taint_def] >> metis_tac[SUBSET_EMPTY]) >> simp[] >>
  Cases_on `FLOOKUP f.if_prov v`
  >- (gvs[inl_reach_prov_def] >>
      gvs[inl_value_agree_bounded_def, inl_value_agree_def, word_agree_except_empty]) >>
  rename1 `FLOOKUP f.if_prov v = SOME span` >> PairCases_on `span` >>
  simp[Excl "WORD_SUB_PLUS"] >> rpt strip_tac >>
  qpat_x_assum `inl_reach_prov _ _ _ _ _` mp_tac >>
  simp_tac (srw_ss()) [inl_reach_prov_def] >> strip_tac >>
  Cases_on `FLOOKUP f.if_occ v`
  >- (Cases_on `span1 = 0`
      >- (qpat_assum `inl_reach_zero_offsets _ _ _`
            (qspecl_then [`v`, `span0`, `c`, `x`] mp_tac o
             REWRITE_RULE [inl_reach_zero_offsets_def]) >>
          impl_tac >- fs[] >>
          disch_then (qx_choose_then `w` strip_assume_tac) >>
          `w = y` by metis_tac[optionTheory.SOME_11] >>
          pop_assum SUBST_ALL_TAC >>
          drule inl_reach_word_offset >> simp[]) >>
      fs[inl_value_agree_bounded_def, inl_value_agree_def] >>
      metis_tac[optionTheory.SOME_11]) >>
  fs[inl_value_agree_bounded_def, inl_value_agree_def, ld_value_agree_pointer] >>
  metis_tac[optionTheory.SOME_11]
QED

Triviality inl_reach_decode_zero_base:
  inl_vars_agree sites dyn f t /\ inl_reach_zero_offsets f tG t /\
  ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
  FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = SOME (b,0) /\
  FLOOKUP tG (f.if_var v) = SOME (c,0) /\ c < dimword (:256) ==>
  c <= w2n t.vs_fmp
Proof
  strip_tac >>
  `?y d. lookup_var (f.if_var v) t = SOME y /\
          d <= w2n t.vs_fmp /\ y = x + n2w d - n2w b` by
    (fs[inl_vars_agree_def, inl_value_agree_bounded_def] >>
     metis_tac[]) >>
  `x - n2w b = y - n2w c` by
    (qpat_assum `inl_reach_zero_offsets _ _ _`
       (qspecl_then [`v`, `b`, `c`, `x`] mp_tac o
        REWRITE_RULE [inl_reach_zero_offsets_def]) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qx_choose_then `w` strip_assume_tac) >>
     `w = y` by metis_tac[optionTheory.SOME_11] >>
     gvs[]) >>
  `(n2w c : bytes32) = n2w d` by
    (drule inl_reach_word_offset >> strip_tac >>
     `(x : bytes32) + n2w c - n2w b = x + n2w d - n2w b` by metis_tac[] >>
     pop_assum mp_tac >>
     pure_rewrite_tac[WORD_ADD_SUB_SYM, WORD_EQ_ADD_LCANCEL] >>
     disch_then ACCEPT_TAC) >>
  `d < dimword (:256)` by
    (qspec_then `t.vs_fmp` assume_tac w2n_lt >> decide_tac) >>
  `c = d` by gvs[n2w_11, LESS_MOD, dimword_def] >>
  simp[]
QED

Definition inl_decode_paired_room_def:
  inl_decode_paired_room f tG <=>
    !v x b c z. ~retpc_var f.if_fn v /\
      lookup_var v f.if_state = SOME x /\
      FLOOKUP f.if_prov v = SOME (b,z) /\
      FLOOKUP tG (f.if_var v) = SOME (c,z) ==>
      inl_decode_span_room b c z
End

Triviality inl_reach_decode_mapped_site:
  inl_reach_decode_ghost sites dyn f tG tv /\ inl_decode_paired_room f tG /\
  ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
  FLOOKUP f.if_prov v = SOME (b,z) ==>
  ?c. FLOOKUP tG (f.if_var v) = SOME (c,z) /\ inl_decode_span_room b c z
Proof
  strip_tac >>
  `v IN FDOM f.if_state.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF] >>
  qpat_assum `inl_reach_decode_ghost _ _ _ _ _`
    (qspec_then `v` mp_tac o REWRITE_RULE [inl_reach_decode_ghost_def]) >>
  simp[inl_reach_prov_def] >>
  fs[inl_decode_paired_room_def] >> metis_tac[]
QED

Triviality inl_reach_decode_mapped_site_from_headroom:
  inl_reach_frame_ghost sites dyn f tG tv /\
  inl_vars_agree sites dyn f t /\ inl_reach_zero_offsets f tG t /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> c+z < 2 ** 254) /\
  (ctx_has_dalloca C ==> w2n t.vs_fmp < 2 ** 254) /\
  (!v b. FLOOKUP tG v = SOME (b,0) ==> b < dimword (:256)) /\
  ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
  FLOOKUP f.if_prov v = SOME (b,z) ==>
  ?c. FLOOKUP tG (f.if_var v) = SOME (c,z) /\ c+z < 2 ** 254
Proof
  strip_tac >>
  `v IN FDOM f.if_state.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF] >>
  `inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (SOME (b,z))
      (FLOOKUP tG (f.if_var v))` by (fs[inl_reach_frame_ghost_def] >> metis_tac[]) >>
  pop_assum (qx_choose_then `c` (MAP_EVERY assume_tac o CONJUNCTS) o
    SIMP_RULE (srw_ss()) [inl_reach_prov_def]) >>
  qexists_tac `c` >> simp[] >>
  Cases_on `FLOOKUP f.if_occ v`
  >- (`dyn_floor C vs <= b /\ b+z < dimword (:256)` by
        (qpat_assum `occurrence_env_ok _ _ _ _ _`
           (qspecl_then [`v`, `b`, `z`] mp_tac o CONJUNCT1 o
            REWRITE_RULE [occurrence_env_ok_def]) >>
         simp[]) >>
      `ctx_has_dalloca C` by
        (Cases_on `ctx_has_dalloca C` >> fs[dyn_floor_def] >> decide_tac) >>
      `w2n t.vs_fmp < 2 ** 254` by simp[] >>
      Cases_on `z = 0`
      >- (`c <= w2n t.vs_fmp` by
            (mp_tac inl_reach_decode_zero_base >>
             impl_tac >- (fs[] >>
               qpat_assum `!v b. FLOOKUP tG v = SOME (b,0) ==> _`
                 (qspecl_then [`f.if_var v`, `c`] mp_tac) >> fs[]) >>
             simp[]) >>
          fs[] >> decide_tac) >>
      `c+z <= w2n t.vs_fmp` by
        (fs[inl_dynamic_geometry_def] >> metis_tac[]) >>
      fs[] >> decide_tac) >>
  fs[] >> metis_tac[]
QED

Theorem inl_reach_decode_mapped_site_from_seed_margin:
  inl_reach_frame_ghost sites dyn f tG tv /\
  inl_vars_agree sites dyn f t /\ inl_reach_zero_offsets f tG t /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> c+z < 2 ** 254) /\
  seed + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  ncompleted <= 2 ** 64 /\ completed_growth <= ncompleted * 2 ** 64 /\ pending_extend <= 2 ** 128 /\
  w2n t.vs_fmp <= seed + completed_growth + pending_extend /\
  (!v b. FLOOKUP tG v = SOME (b,0) ==> b < dimword (:256)) /\
  ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
  FLOOKUP f.if_prov v = SOME (b,z) ==>
  ?c. FLOOKUP tG (f.if_var v) = SOME (c,z) /\ c+z < 2 ** 254
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `w2n t.vs_fmp < 2 ** 254` by
    (mp_tac (Q.INST [`fmp_end` |-> `w2n t.vs_fmp`]
       inl_decoder_room_from_seed_margin) >> asm_rewrite_tac[]) >>
  mp_tac inl_reach_decode_mapped_site_from_headroom >> asm_rewrite_tac[]
QED

Triviality inl_reach_word_relocate:
  (x : bytes32) + c - b + d - c = x + d - b
Proof
  CONV_TAC wordsLib.WORD_ARITH_CONV
QED

Triviality inl_reach_decode_reloc_window_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  cut_safe_decode_stop f.if_prov tn f.if_fn f.if_state /\
  lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
  d <= a.ia_state.vs_inst_idx /\
  (d = 0 \/ (EL (PRE d) tb.bb_instructions).inst_opcode = INVOKE) /\
  lookup_block a.ia_state.vs_current_bb tf.fn_blocks =
    SOME (tb with bb_instructions := DROP d tb.bb_instructions) /\
  (!v. ~retpc_var f.if_fn v ==> ~retpc_var tf (f.if_var v)) /\
  inl_vars_agree sites dyn f a.ia_state /\ f.if_state.vs_labels = a.ia_state.vs_labels /\
  inl_reach_decode_ghost sites dyn f tG tt.t_var /\
  inl_reach_zero_offsets f tG a.ia_state /\ f.if_tvar = tn.t_var /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  (!v x b z. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
     FLOOKUP f.if_prov v = SOME (b,z) ==>
     ?c. FLOOKUP tG (f.if_var v) = SOME (c,z) /\ inl_decode_span_room b c z) /\
  (!u v b z. IS_SOME (lookup_var u f.if_state) /\ IS_SOME (lookup_var v f.if_state) /\
     FLOOKUP f.if_prov u = SOME (b,z) /\ FLOOKUP f.if_prov v = SOME (b,z) /\ 0 < z ==>
     FLOOKUP tG (f.if_var u) = FLOOKUP tG (f.if_var v)) ==>
  decode_prefix_reloc_ok tG tt tf
    (a.ia_state with vs_inst_idx := a.ia_state.vs_inst_idx - d)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  irule inl_reach_decode_reloc_from_prefix >>
  qexists_tac `tb with bb_instructions := DROP d tb.bb_instructions` >>
  simp[] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `u.vs_labels = a.ia_state.vs_labels` >>
  qabbrev_tac `live = \v. ~retpc_var f.if_fn v /\ IS_SOME (lookup_var v f.if_state)` >>
  mp_tac (Q.INST [`G` |-> `f.if_prov`, `map_base` |-> `\v. reloc (f.if_var v)`]
    (Q.INST [`f` |-> `map_base`] decodeStopReachTheory.decode_reloc_extend_live)) >>
  impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> simp[Abbr `live`, optionTheory.IS_SOME_EXISTS] >>
          disch_then strip_assume_tac >>
          qpat_assum `!v x b z. ~retpc_var _ _ /\ _ ==> _`
            (qspecl_then [`v`, `x`, `b`, `z`] mp_tac) >>
          impl_tac >- asm_rewrite_tac[] >>
          disch_then (qx_choose_then `c` strip_assume_tac) >>
          qpat_assum `!v b sz. FLOOKUP tG v = SOME (b,sz) ==> _ /\ _`
            (qspecl_then [`f.if_var v`, `c`, `z`] mp_tac) >>
          impl_tac >- asm_rewrite_tac[] >>
          disch_tac >>
          `inl_decode_span_room c (reloc (f.if_var v)) z` by
            fs[inl_decode_span_room_def] >>
          drule_all inl_decode_span_room_pullback >>
          simp[inl_decode_span_room_def, dimword_def] >> strip_tac >> decide_tac) >>
      rpt gen_tac >> simp[Abbr `live`, optionTheory.IS_SOME_EXISTS] >>
      rpt strip_tac >>
      rename1 `reloc (f.if_var p) = reloc (f.if_var q)` >>
      qpat_assum `!v x b z. ~retpc_var _ _ /\ _ ==> _`
        (drule_all_then strip_assume_tac) >>
      qpat_assum `!u v b z. IS_SOME (lookup_var u _) /\ _ ==> _`
        (qspecl_then [`p`, `q`, `b`, `z`] mp_tac) >>
      impl_tac >- fs[] >> disch_tac >>
      qpat_assum `!u v b sz. FLOOKUP tG u = SOME (b,sz) /\ _ ==> reloc u = reloc v`
        (qspecl_then [`f.if_var p`, `f.if_var q`, `c`, `z`] mp_tac) >>
      fs[]) >>
  disch_then (qx_choose_then `src` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  mp_tac (Q.INST [`t` |-> `u with vs_inst_idx := a.ia_state.vs_inst_idx - d`,
                  `reloc` |-> `src`] (SPEC_ALL inl_site_decode_stop_from_values_at)) >>
  impl_tac >- (simp[] >> rpt gen_tac >> strip_tac >>
    `?y. lookup_var (f.if_var v) a.ia_state = SOME y /\
       (op_taint tn (Var v) = {} ==>
          op_taint tt (Var (f.if_var v)) = {} /\
          (FLOOKUP f.if_prov v = NONE ==> FLOOKUP tG (f.if_var v) = NONE /\ y = x) /\
         (!b z c. FLOOKUP f.if_prov v = SOME (b,z) /\
          FLOOKUP tG (f.if_var v) = SOME (c,z) ==> y = x + n2w c - n2w b))` by
      (mp_tac (Q.INST [`t` |-> `a.ia_state`] inl_reach_decode_paired_value) >>
       impl_tac
       >- (asm_rewrite_tac[] >> strip_tac >>
           Cases_on `FLOOKUP f.if_occ v` >> simp[] >>
           qpat_assum `occurrence_env_ok _ _ _ _ _`
             (mp_tac o CONJUNCT2 o REWRITE_RULE [occurrence_env_ok_def]) >>
           simp[] >> metis_tac[optionTheory.NOT_SOME_NONE]) >>
       simp[Excl "WORD_SUB_PLUS"]) >>
    `~retpc_var tf (f.if_var v)` by metis_tac[] >>
    conj_tac >- (fs[lookup_var_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
    strip_tac >>
    `op_taint tt (Var (f.if_var v)) = {}` by fs[] >>
    `lookup_var (f.if_var v) u = SOME (reloc_var_val tG reloc (f.if_var v) y)` by
      (qpat_assum `!v. ~retpc_var tf v /\ _ ==> lookup_var _ _ = _`
        (qspec_then `f.if_var v` mp_tac) >>
       fs[lookup_var_def]) >>
    qpat_x_assum `!v. ~retpc_var tf v /\ _ ==> lookup_var _ _ = _` kall_tac >>
    simp_tac (srw_ss()) [lookup_var_def] >>
    Cases_on `FLOOKUP f.if_prov v`
    >- gvs[reloc_var_val_def, lookup_var_def] >>
    rename1 `FLOOKUP f.if_prov v = SOME span` >> PairCases_on `span` >>
    `?c. FLOOKUP tG (f.if_var v) = SOME (c,span1)` by metis_tac[] >>
    `src v = reloc (f.if_var v)` by
      (fs[Abbr `live`, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
    `y = x + n2w c - n2w span0` by metis_tac[] >>
    qpat_x_assum `lookup_var (f.if_var v) u = SOME _` mp_tac >>
    asm_simp_tac bool_ss [reloc_var_val_def, lookup_var_def, inl_reach_word_relocate,
      optionTheory.option_case_def, pairTheory.pair_case_thm]) >>
  simp[]
QED

Definition inl_reach_shared_taint_def:
  inl_reach_shared_taint tn tt <=>
    tt.t_stor SUBSET tn.t_stor /\ tt.t_trans SUBSET tn.t_trans /\
    tt.t_imm SUBSET tn.t_imm
End

(* Pull taint back along byte locations, not along raw absolute addresses
   above the fixed region. *)
Definition inl_reach_mem_taint_def:
  inl_reach_mem_taint lo sites dyn tn tt <=>
    (!a. a < lo /\ a IN tt.t_mem ==> a IN tn.t_mem) /\
    (!id b c z j. FLOOKUP sites id = SOME (b,c,z) /\
      j < z /\ c + j IN tt.t_mem ==> b + j IN tn.t_mem) /\
    (!b c z j. FLOOKUP dyn (b,z) = SOME c /\
      j < z /\ c + j IN tt.t_mem ==> b + j IN tn.t_mem)
End

Theorem inl_reach_mem_taint_demand:
  inl_reach_mem_taint lo sites dyn tn tt <=>
  demand_taint (inl_memory_demand sites dyn lo {}) tn.t_mem tt.t_mem
Proof
  simp[inl_reach_mem_taint_def, demand_taint_def, inl_memory_demand_def] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

(* Each suspended target activation represents one source activation or
   a clone and its source caller. The target's saved ghost data are those
   of the actual corresponding call frame, not new existential witnesses. *)
Definition inl_reach_saved_def:
  (inl_reach_saved sites dyn stk U [] tstk <=>
    stk = [] /\ U = [] /\ tstk = []) /\
  (inl_reach_saved sites dyn stk U ((f,fs,a)::rest) tstk <=>
    ?cf stk' ofr U' tf tstk'.
      stk = cf::stk' /\ U = ofr::U' /\ tstk = tf::tstk' /\
      tf.cf_fn = a.ia_fn /\ tf.cf_inst = a.ia_inst /\ tf.cf_state = a.ia_state /\
      inl_saved_frame f cf ofr /\
      EVERY (\g. inl_reach_frame_ghost sites dyn g tf.cf_prov tf.cf_tvar) (f::fs) /\
      EVERY (\g. inl_reach_zero_offsets g tf.cf_prov tf.cf_state) (f::fs) /\
      case fs of
        [] => inl_reach_param_ghost sites dyn ofr.of_params cf.cf_params tf.cf_params /\
              inl_reach_zero_param_offsets ofr.of_params cf.cf_params tf.cf_params
                cf.cf_state.vs_params tf.cf_state.vs_params /\
              inl_reach_saved sites dyn stk' U' rest tstk'
      | [g] => ?cg stk'' og U''.
          stk' = cg::stk'' /\ U' = og::U'' /\ inl_saved_frame g cg og /\
          inl_reach_param_ghost sites dyn og.of_params cg.cf_params tf.cf_params /\
          inl_reach_zero_param_offsets og.of_params cg.cf_params tf.cf_params
            cg.cf_state.vs_params tf.cf_state.vs_params /\
          inl_reach_saved sites dyn stk'' U'' rest tstk'
      | _ => F)
End

Definition inl_reach_aligned_def:
  inl_reach_aligned vs C C' lo D site s t w <=>
    inl_reach_guarded vs C s /\
    inliner_checked_reachable vs C s.rc_stack s.rc_params s.rc_prov
      s.rc_taint s.rc_fn s.rc_inst s.rc_state /\
    inl_reach_active s /\ inl_reach_active t /\
    inl_site_boundary vs C C' lo D site
      (JointConfig s.rc_stack s.rc_params s.rc_prov s.rc_taint s.rc_fn
        s.rc_inst s.rc_state [] FEMPTY [] [])
      w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params w.rw_occ
      w.rw_frame w.rw_coframes w.rw_activation w.rw_suspended w.rw_sites w.rw_dyn /\
    occurrence_annotation_ok (dyn_floor C vs)
      w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params w.rw_occ
      s.rc_stack s.rc_params s.rc_prov s.rc_state /\
    w.rw_activation.ia_fn = t.rc_fn /\ w.rw_activation.ia_inst = t.rc_inst /\
    w.rw_activation.ia_state = t.rc_state /\
    EVERY (\f. inl_reach_frame_ghost w.rw_sites w.rw_dyn f
                   t.rc_prov t.rc_taint.t_var) (w.rw_frame::w.rw_coframes) /\
    EVERY (\f. inl_reach_zero_offsets f t.rc_prov t.rc_state)
      (w.rw_frame::w.rw_coframes) /\
    inl_reach_shared_taint s.rc_taint t.rc_taint /\
    inl_reach_mem_taint lo w.rw_sites w.rw_dyn s.rc_taint t.rc_taint /\
    case w.rw_coframes of
      [] =>
        inl_reach_param_ghost w.rw_sites w.rw_dyn w.rw_occ_params s.rc_params t.rc_params /\
        inl_reach_zero_param_offsets w.rw_occ_params s.rc_params t.rc_params
          s.rc_state.vs_params t.rc_state.vs_params /\
        inl_reach_saved w.rw_sites w.rw_dyn s.rc_stack w.rw_occ_stack
          w.rw_suspended t.rc_stack
    | [g] =>
        ?cf stk ofr U. s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\
          inl_saved_frame g cf ofr /\
          inl_reach_param_ghost w.rw_sites w.rw_dyn ofr.of_params cf.cf_params t.rc_params /\
          inl_reach_zero_param_offsets ofr.of_params cf.cf_params t.rc_params
            cf.cf_state.vs_params t.rc_state.vs_params /\
          inl_reach_saved w.rw_sites w.rw_dyn stk U w.rw_suspended t.rc_stack
    | _ => F
End

Theorem inl_reach_headroom_from_relation:
  inl_R lo D tn sites dyn ids (f::fs) t /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inliner_headroom_at C' t ==>
  inliner_headroom_at C f.if_state
Proof
  simp[inl_R_def, LET_THM, inl_frontier_def, inliner_headroom_at_def] >>
  rpt strip_tac >>
  `ctx_has_dalloca C'` by simp[] >>
  res_tac >> decide_tac
QED

Theorem inl_reach_aligned_headroom:
  inl_reach_aligned vs C C' lo D site s t w /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inliner_headroom_at C' t.rc_state ==>
  inliner_headroom_at C s.rc_state
Proof
  strip_tac >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def]) >>
  fs[inl_site_boundary_def] >>
  drule_all inl_reach_headroom_from_relation >> simp[]
QED

Triviality inl_reach_decode_retpc_map_at:
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f fs a /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions ==>
  !v. ~retpc_var f.if_fn v ==> ~retpc_var a.ia_fn (f.if_var v)
Proof
  strip_tac >>
  rename1 `inl_site_frame_position sd f fs a` >>
  `(!v. retpc_var sd.site_target v <=> retpc_var sd.site_caller v) /\
   (!v. ~retpc_var sd.site_target (STRCAT sd.site_prefix v))` by
    (fs[inl_site_layout_def, EVERY_MEM] >>
     mp_tac (Q.INST [`caller` |-> `sd.site_caller`,
       `callee` |-> `sd.site_callee`, `out` |-> `sd.site_target`,
       `site` |-> `id`] inline_one_site_retpc_origins_at) >>
     simp[]) >>
  Cases_on `fs` >> fs[inl_site_frame_position_def, combinTheory.I_THM] >>
  BasicProvers.EVERY_CASE_TAC >> fs[combinTheory.I_THM]
QED

Theorem inl_reach_decode_cut_room_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  a.ia_fn = t.rc_fn /\ a.ia_state = t.rc_state /\
  wf_function t.rc_fn /\ inl_reach_active t /\
  (!v. ~retpc_var f.if_fn v ==> ~retpc_var t.rc_fn (f.if_var v)) /\
  inl_vars_agree sites dyn f t.rc_state /\ f.if_state.vs_labels = t.rc_state.vs_labels /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> num # num) lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> num # num)) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t.rc_state /\
  inl_reach_decode_ghost sites dyn f t.rc_prov t.rc_taint.t_var /\
  inl_reach_zero_offsets f t.rc_prov t.rc_state /\
  f.if_tvar = tn.t_var /\ cut_safe_decode_stop f.if_prov tn f.if_fn f.if_state /\
  inl_decode_paired_room f t.rc_prov ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!v x b z. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
     FLOOKUP f.if_prov v = SOME (b,z) ==>
     ?c. FLOOKUP t.rc_prov (f.if_var v) = SOME (c,z) /\ inl_decode_span_room b c z` by
    (rpt gen_tac >> strip_tac >>
     irule inl_reach_decode_mapped_site >> metis_tac[]) >>
  `!u v b z. IS_SOME (lookup_var u f.if_state) /\ IS_SOME (lookup_var v f.if_state) /\
     FLOOKUP f.if_prov u = SOME (b,z) /\ FLOOKUP f.if_prov v = SOME (b,z) /\ 0 < z ==>
     FLOOKUP t.rc_prov (f.if_var u) = FLOOKUP t.rc_prov (f.if_var v)` by
     suspend "aliases" >>
  `?tb. lookup_block t.rc_state.vs_current_bb t.rc_fn.fn_blocks = SOME tb` by
    (qpat_assum `inl_reach_active t` (qx_choose_then `bb` strip_assume_tac o
       REWRITE_RULE [inl_reach_active_def, active_inst_def]) >>
     qexists_tac `bb` >>
     qpat_x_assum `bb.bb_label = t.rc_state.vs_current_bb`
       (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     irule wf_lookup_block >> asm_rewrite_tac[]) >>
  `!d tf. d <= t.rc_state.vs_inst_idx /\
      (d = 0 \/ (EL (PRE d) tb.bb_instructions).inst_opcode = INVOKE) /\
      lookup_block t.rc_state.vs_current_bb tf.fn_blocks =
        SOME (tb with bb_instructions := DROP d tb.bb_instructions) /\
      (!v. ~retpc_var f.if_fn v ==> ~retpc_var tf (f.if_var v)) ==>
      decode_abort_prefix_at (tb with bb_instructions := DROP d tb.bb_instructions)
        (t.rc_state with vs_inst_idx := t.rc_state.vs_inst_idx - d) /\
      decode_prefix_reloc_ok t.rc_prov t.rc_taint tf
        (t.rc_state with vs_inst_idx := t.rc_state.vs_inst_idx - d)` by
    suspend "window" >>
  simp[cut_safe_decode_stop_def] >>
  conj_tac >- suspend "uncut" >>
  suspend "cut"
QED

Resume inl_reach_decode_cut_room_at[aliases]:
  rpt gen_tac >> strip_tac >>
  `!v. IS_SOME (lookup_var v f.if_state) ==> v IN FDOM f.if_state.vs_vars` by
    simp[lookup_var_def, FLOOKUP_DEF] >>
  `!v. v IN FDOM f.if_state.vs_vars /\ IS_SOME (FLOOKUP f.if_prov v) ==>
     inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
       (FLOOKUP t.rc_prov (f.if_var v))` by
    fs[inl_reach_decode_ghost_def] >>
  `u IN FDOM f.if_state.vs_vars /\ v IN FDOM f.if_state.vs_vars` by metis_tac[] >>
  `inl_reach_prov sites dyn (FLOOKUP f.if_occ u) (SOME (b,z))
       (FLOOKUP t.rc_prov (f.if_var u)) /\
   inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (SOME (b,z))
       (FLOOKUP t.rc_prov (f.if_var v))` by
    (conj_tac
     >- (qpat_assum `!v. v IN FDOM f.if_state.vs_vars /\ IS_SOME _ ==> _`
           (qspec_then `u` mp_tac) >>
         impl_tac >- simp[] >>
         qpat_assum `FLOOKUP f.if_prov u = SOME (b,z)`
           (fn th => disch_then (ACCEPT_TAC o REWRITE_RULE [th]))) >>
     qpat_assum `!v. v IN FDOM f.if_state.vs_vars /\ IS_SOME _ ==> _`
       (qspec_then `v` mp_tac) >>
     impl_tac >- simp[] >>
     qpat_assum `FLOOKUP f.if_prov v = SOME (b,z)`
       (fn th => disch_then (ACCEPT_TAC o REWRITE_RULE [th]))) >>
  mp_tac (Q.INST [`X` |-> `FEMPTY : (num # num) |-> num # num`,
      `geom_owners` |-> `owners`, `source` |-> `f.if_state`, `target` |-> `t.rc_state`,
      `h1` |-> `FLOOKUP f.if_occ u`, `h2` |-> `FLOOKUP f.if_occ v`,
      `g1` |-> `FLOOKUP t.rc_prov (f.if_var u)`,
      `g2` |-> `FLOOKUP t.rc_prov (f.if_var v)`] aligned_prov_unique) >>
  impl_tac >- (rpt conj_tac >> asm_rewrite_tac[]) >> simp[]
QED

Resume inl_reach_decode_cut_room_at[window]:
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `decode_prefix_reloc_ok t.rc_prov t.rc_taint tf
        (t.rc_state with vs_inst_idx := t.rc_state.vs_inst_idx - d)` by
    (mp_tac (Q.INST [`tG` |-> `t.rc_prov`, `tt` |-> `t.rc_taint`,
         `tn` |-> `tn`, `B` |-> `B`,
         `fl` |-> `dyn_floor C vs`] inl_reach_decode_reloc_window_at) >>
     impl_tac >- simp[] >>
     simp[]) >>
  conj_tac >- (irule decodeStopReachTheory.decode_prefix_reloc_ok_abort_prefix >>
    qexistsl_tac [`t.rc_prov`, `tf`, `t.rc_taint`] >> simp[]) >>
  simp[]
QED

Resume inl_reach_decode_cut_room_at[uncut]:
  qpat_assum `!d tf. _` (qspecl_then [`0`, `t.rc_fn`] mp_tac) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  simp[decode_stop_def, in_decode_abort_prefix_def] >>
  rpt strip_tac >>
  `lookup_block t.rc_state.vs_current_bb t.rc_fn.fn_blocks = SOME bb` by
    (qpat_assum `bb.bb_label = t.rc_state.vs_current_bb`
       (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     irule wf_lookup_block >> asm_rewrite_tac[]) >>
  metis_tac[optionTheory.SOME_11]
QED

Resume inl_reach_decode_cut_room_at[cut]:
  gen_tac >> strip_tac >>
  qabbrev_tac `cb = tb with bb_instructions := DROP (c + 1) tb.bb_instructions` >>
  qabbrev_tac `tf = t.rc_fn with fn_blocks := cb :: t.rc_fn.fn_blocks` >>
  `lookup_block t.rc_state.vs_current_bb tf.fn_blocks = SOME cb` by
    (drule lookup_block_label >> simp[Abbr `tf`, Abbr `cb`, lookup_block_def, FIND_thm]) >>
  `!v. retpc_var tf v <=> retpc_var t.rc_fn v` by
    (gen_tac >> simp[Abbr `tf`, Abbr `cb`] >>
     irule inl_reach_decode_retpc_cut >> metis_tac[lookup_block_MEM]) >>
  qpat_assum `!d tf. _` (qspecl_then [`c + 1`, `tf`] mp_tac) >>
  impl_tac
  >- (simp[Abbr `cb`, GSYM ADD1] >> metis_tac[]) >>
  disch_then strip_assume_tac >> gvs[Abbr `tf`, Abbr `cb`]
QED
Finalise inl_reach_decode_cut_room_at

Theorem inl_reach_decode_cut_room:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  a.ia_fn = t.rc_fn /\ a.ia_state = t.rc_state /\
  wf_function t.rc_fn /\ inl_reach_active t /\
  (!v. ~retpc_var f.if_fn v ==> ~retpc_var t.rc_fn (f.if_var v)) /\
  inl_vars_agree sites dyn f t.rc_state /\ f.if_state.vs_labels = t.rc_state.vs_labels /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> num # num) lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> num # num)) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t.rc_state /\
  inl_reach_decode_ghost sites dyn f t.rc_prov t.rc_taint.t_var /\
  inl_reach_zero_offsets f t.rc_prov t.rc_state /\
  f.if_tvar = tn.t_var /\ cut_safe_decode_stop f.if_prov tn f.if_fn f.if_state /\
  inl_decode_paired_room f t.rc_prov ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_decode_cut_room_at))
QED

Theorem inl_reach_projected_live_decode_cut_annotated_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  a.ia_fn = t.rc_fn /\ a.ia_state = t.rc_state /\ inl_reach_active t /\
  (!v. v IN FDOM s.vs_vars /\ v NOTIN discarded owner ==>
    inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
      (FLOOKUP t.rc_prov (f.if_var v)) /\
    op_taint t.rc_taint (Var (f.if_var v)) SUBSET
    op_taint (entry_taint with t_var := f.if_tvar) (Var v)) /\
  inl_reach_zero_offsets f t.rc_prov t.rc_state /\
  inl_decode_paired_room f t.rc_prov /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\
  wf_function fn /\ fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_projected_def]) >>
  qabbrev_tac `owners = owner::MAP (\u. u.of_owner) U` >>
  qabbrev_tac `projected_taint =
    tn with t_var := inl_decode_mask_tvar (discarded owner) s tn.t_var` >>
  `occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
   cut_safe_decode_stop f.if_prov projected_taint f.if_fn f.if_state /\
   f.if_tvar = projected_taint.t_var` by
    (mp_tac (Q.INST [`fl` |-> `dyn_floor C vs`, `discard` |-> `discarded owner`]
        inl_frame_projected_decode_stop) >>
     impl_tac >- simp[] >> simp[Abbr `projected_taint`, Abbr `owners`]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t.rc_state` by
    (qpat_assum `a.ia_state = t.rc_state`
       (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
     fs[inl_frame_projection_def, inl_dynamic_geometry_def] >> metis_tac[]) >>
  `inl_vars_agree sites dyn f t.rc_state /\ f.if_state.vs_labels = t.rc_state.vs_labels` by
    metis_tac[inl_R_vars_labels] >>
  `wf_function t.rc_fn` by
    (Cases_on `fs` >> fs[inl_site_frame_position_def] >>
     BasicProvers.EVERY_CASE_TAC >> fs[inl_site_layout_def] >> metis_tac[]) >>
  `!v. ~retpc_var f.if_fn v ==> ~retpc_var t.rc_fn (f.if_var v)` by
    metis_tac[inl_reach_decode_retpc_map_at] >>
  `inl_reach_decode_ghost sites dyn f t.rc_prov t.rc_taint.t_var` by
    (irule inl_reach_projected_decode_ghost >>
     qexistsl_tac [`G`, `H`, `discarded owner`, `s`, `tn.t_var`] >>
     asm_rewrite_tac[] >> fs[op_taint_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`tn` |-> `projected_taint`] inl_reach_decode_cut_room_at) >>
  impl_tac >- (rpt conj_tac >> fs[Abbr `owners`]) >> simp[]
QED

Theorem inl_reach_projected_live_decode_cut_annotated:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  a.ia_fn = t.rc_fn /\ a.ia_state = t.rc_state /\ inl_reach_active t /\
  (!v. v IN FDOM s.vs_vars /\ v NOTIN discarded owner ==>
    inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
      (FLOOKUP t.rc_prov (f.if_var v)) /\
    op_taint t.rc_taint (Var (f.if_var v)) SUBSET
    op_taint (entry_taint with t_var := f.if_tvar) (Var v)) /\
  inl_reach_zero_offsets f t.rc_prov t.rc_state /\
  inl_decode_paired_room f t.rc_prov /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\
  wf_function fn /\ fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_projected_live_decode_cut_annotated_at))
QED

Theorem inl_reach_projected_live_decode_cut:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  a.ia_fn = t.rc_fn /\ a.ia_state = t.rc_state /\ inl_reach_active t /\
  (!v. v IN FDOM s.vs_vars /\ v NOTIN discarded owner ==>
    inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
      (FLOOKUP t.rc_prov (f.if_var v)) /\
    op_taint t.rc_taint (Var (f.if_var v)) SUBSET
    op_taint (entry_taint with t_var := f.if_tvar) (Var v)) /\
  inl_reach_zero_offsets f t.rc_prov t.rc_state /\
  inl_decode_paired_room f t.rc_prov /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs /\
  wf_function fn /\ fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_projected_def] >>
  `occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s` by
    (drule occ_frame_reachable_annotation >>
     disch_then (qspec_then `lo` mp_tac) >> simp[]) >>
  drule_all_then ACCEPT_TAC inl_reach_projected_live_decode_cut_annotated
QED

Theorem inl_reach_aligned_decode_cut_room:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  a.ia_fn = t.rc_fn /\ a.ia_state = t.rc_state /\
  wf_function t.rc_fn /\ inl_reach_active t /\
  (!v. ~retpc_var f.if_fn v ==> ~retpc_var t.rc_fn (f.if_var v)) /\
  inl_vars_agree sites dyn f t.rc_state /\ f.if_state.vs_labels = t.rc_state.vs_labels /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> num # num) lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> num # num)) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t.rc_state /\
  inl_reach_frame_ghost sites dyn f t.rc_prov t.rc_taint.t_var /\
  inl_reach_zero_offsets f t.rc_prov t.rc_state /\
  f.if_tvar = tn.t_var /\ cut_safe_decode_stop f.if_prov tn f.if_fn f.if_state /\
  inl_decode_paired_room f t.rc_prov ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  strip_tac >> irule inl_reach_decode_cut_room >>
  metis_tac[inl_reach_frame_decode_ghost]
QED

Theorem inl_reach_projected_decode_cut:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  a.ia_fn = t.rc_fn /\ a.ia_state = t.rc_state /\ inl_reach_active t /\
  inl_reach_frame_ghost sites dyn f t.rc_prov t.rc_taint.t_var /\
  inl_reach_zero_offsets f t.rc_prov t.rc_state /\
  inl_decode_paired_room f t.rc_prov /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs /\
  wf_function fn /\ fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s` by
    fs[inl_site_boundary_projected_def, inl_frame_projection_def] >>
  mp_tac (SPEC_ALL inl_reach_projected_live_decode_cut) >>
  impl_tac >- (simp[] >> fs[inl_reach_frame_ghost_def, op_taint_def] >> metis_tac[]) >>
  simp[]
QED

Theorem inl_reach_aligned_decode_cut:
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\
  inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  vs.vs_allocas = FEMPTY /\
  inl_reach_aligned vs C C' lo D site s t w /\
  t.rc_state.vs_alloca_next < 2 ** 254 /\
  (ctx_has_dalloca C' ==> w2n t.rc_state.vs_fmp < 2 ** 254) /\
  (!v b. FLOOKUP t.rc_prov v = SOME (b,0) ==> b < dimword (:256)) /\
  cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `wf_function s.rc_fn` by
    (fs[inl_reach_aligned_def, inl_reach_guarded_def] >>
     metis_tac[guarded_frame_reachable_plain, inl_reach_source_shape]) >>
  qabbrev_tac `f = w.rw_frame` >>
  qabbrev_tac `a = w.rw_activation` >>
  qabbrev_tac `fs = w.rw_coframes` >>
  qabbrev_tac `sites = w.rw_sites` >>
  qabbrev_tac `dyn = w.rw_dyn` >>
  qabbrev_tac `owners = w.rw_owner :: MAP (\u. u.of_owner) w.rw_occ_stack` >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_reach_aligned_def]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `wf_function t.rc_fn` by suspend "target_shape" >>
  `!v. ~retpc_var f.if_fn v ==> ~retpc_var t.rc_fn (f.if_var v)` by suspend "retpc" >>
  `!k b c z. FLOOKUP sites k = SOME (b,c,z) ==> c+z < 2 ** 254` by suspend "fixed" >>
  `inl_vars_agree sites dyn f t.rc_state /\ f.if_state.vs_labels = t.rc_state.vs_labels` by
    (fs[Abbr `f`, Abbr `fs`, Abbr `sites`, Abbr `dyn`, Abbr `a`] >>
     metis_tac[inl_R_vars_labels]) >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births owners f.if_occ f.if_prov` by
    fs[occurrence_annotation_ok_def, Abbr `f`, Abbr `owners`] >>
  `inl_reach_frame_ghost sites dyn f t.rc_prov t.rc_taint.t_var /\
    inl_reach_zero_offsets f t.rc_prov t.rc_state` by
    fs[Abbr `f`, Abbr `sites`, Abbr `dyn`] >>
  `!v x b z. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
     FLOOKUP f.if_prov v = SOME (b,z) ==>
     ?c. FLOOKUP t.rc_prov (f.if_var v) = SOME (c,z) /\ c+z < 2 ** 254` by
     suspend "bounds" >>
  `inl_decode_paired_room f t.rc_prov` by
    (simp[inl_decode_paired_room_def] >>
     metis_tac[inl_decode_span_room_small, optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t.rc_state` by
    (fs[Abbr `f`, Abbr `dyn`] >> metis_tac[]) >>
  mp_tac (Q.INST [`tn` |-> `s.rc_taint`, `B` |-> `w.rw_births`,
      `a` |-> `w.rw_activation`, `fs` |-> `w.rw_coframes`]
    inl_reach_decode_cut_room) >>
  impl_tac >- (rpt conj_tac >>
    fs[Abbr `f`, Abbr `fs`, Abbr `a`, Abbr `sites`, Abbr `dyn`, Abbr `owners`] >>
    metis_tac[inl_reach_frame_decode_ghost]) >>
  simp[]
QED

Resume inl_reach_aligned_decode_cut[target_shape]:
  Cases_on `w.rw_coframes` >> fs[inl_site_frame_position_def] >>
  BasicProvers.EVERY_CASE_TAC >> fs[inl_site_layout_def]
QED

Resume inl_reach_aligned_decode_cut[retpc]:
  mp_tac (Q.INST [`a` |-> `w.rw_activation`, `f` |-> `w.rw_frame`,
                  `fs` |-> `w.rw_coframes`] (REWRITE_RULE [inliner_shape_ok_at_o1]
      (Q.INST [`shape` |-> `ShapeO1`] inl_reach_decode_retpc_map_at))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[Abbr `a`, Abbr `f`]
QED

Resume inl_reach_aligned_decode_cut[fixed]:
  PairCases >> rpt gen_tac >> strip_tac >>
  `c + z <= t.rc_state.vs_alloca_next` suffices_by decide_tac >>
  drule inl_fit_live_site_frontier >>
  simp[Abbr `a`, Abbr `sites`] >> metis_tac[]
QED

Resume inl_reach_aligned_decode_cut[bounds]:
  rpt gen_tac >> strip_tac >>
  rename1 `inl_reach_aligned vs C C' lo D site s dst w` >>
  `ctx_has_dalloca C ==> w2n dst.rc_state.vs_fmp < 2 ** 254` by
    metis_tac[inl_site_layout_has_dalloca] >>
  qpat_assum `w.rw_activation.ia_state = dst.rc_state`
    (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  mp_tac (Q.INST [`tv` |-> `dst.rc_taint.t_var`, `tG` |-> `dst.rc_prov`,
      `t` |-> `dst.rc_state`, `B` |-> `w.rw_births`] inl_reach_decode_mapped_site_from_headroom) >>
  impl_tac >- (rpt conj_tac >>
    gvs[Abbr `f`, Abbr `a`, Abbr `sites`, Abbr `dyn`, Abbr `owners`] >>
    first_assum ACCEPT_TAC) >>
  simp[]
QED

Finalise inl_reach_aligned_decode_cut

Theorem inl_reach_aligned_source_checked:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  inl_reach_guarded vs C' t /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inliner_headroom_at C' t.rc_state ==>
  inliner_checked_reachable vs C s.rc_stack s.rc_params s.rc_prov
    s.rc_taint s.rc_fn s.rc_inst s.rc_state /\
  inliner_headroom_at C s.rc_state /\
  (~cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state ==>
   ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac >- fs[inl_reach_aligned_def] >>
  conj_tac >- (drule_all inl_reach_aligned_headroom >> simp[]) >>
  rpt strip_tac >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!v b. FLOOKUP t.rc_prov v = SOME (b,0) ==> b < dimword (:256)` by
    (rpt strip_tac >>
     `op_prov t.rc_prov (Var v) = SOME (b,0)` by simp[op_prov_def] >>
     fs[inl_reach_guarded_def] >> drule_all inl_guarded_prov_endpoint >> simp[]) >>
  fs[inliner_guarded_site_inv_def, inliner_headroom_at_def] >>
  drule_all (SIMP_RULE (srw_ss()) [] inl_reach_aligned_decode_cut) >> simp[]
QED

Theorem inl_reach_saved_caller_position:
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [g] /\
  s.rc_stack = cf::stk ==>
  cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
  cf.cf_state.vs_inst_idx = site.site_index
Proof
  strip_tac >>
  fs[inl_reach_aligned_def, inl_site_boundary_def, inl_saved_frame_def,
     inl_site_frame_position_def] >> metis_tac[]
QED

(* Before jumping to the continuation, a rewritten return executes a
   finite prefix of ASSIGNs. Retain the original pre-return pair. *)
Definition inl_reach_copy_steps_def:
  (inl_reach_copy_steps C 0 first t <=> t = first) /\
  (inl_reach_copy_steps C (SUC k) first t <=>
    ?p fuel post. inl_reach_copy_steps C k first p /\
      inl_reach_active p /\ p.rc_inst.inst_opcode = ASSIGN /\
      step_inst fuel C p.rc_inst p.rc_state = OK post /\
      t.rc_fn = p.rc_fn /\ t.rc_stack = p.rc_stack /\ t.rc_params = p.rc_params /\
      t.rc_state = post with vs_inst_idx := SUC p.rc_state.vs_inst_idx /\
      t.rc_prov = step_prov p.rc_params p.rc_prov p.rc_inst post /\
      t.rc_taint = step_taint p.rc_inst p.rc_state post p.rc_taint /\
      inl_reach_active t)
End

Definition inl_reach_copy_view_def:
  inl_reach_copy_view k outs g =
    let keep = COMPL (set (TAKE k outs)) in
    g with <| if_state := g.if_state with vs_vars := DRESTRICT g.if_state.vs_vars keep;
              if_occ := DRESTRICT g.if_occ keep;
              if_prov := DRESTRICT g.if_prov keep;
              if_tvar := DRESTRICT g.if_tvar keep |>
End

Definition inl_reach_return_copy_def:
  inl_reach_return_copy vs C C' lo D site t s first w k <=>
    inl_reach_aligned vs C C' lo D site s first w /\
    MEM s.rc_inst.inst_opcode [RET; RETFMP] /\
    ?g cf stk view. w.rw_coframes = [g] /\ s.rc_stack = cf::stk /\
      0 < k /\ k <= LENGTH cf.cf_inst.inst_outputs /\
      inl_reach_copy_steps C' k first t /\
      view = inl_reach_copy_view k cf.cf_inst.inst_outputs g /\
      inl_vars_agree w.rw_sites w.rw_dyn view t.rc_state /\
      inl_reach_frame_ghost w.rw_sites w.rw_dyn view t.rc_prov t.rc_taint.t_var
End

Definition inliner_cut_safe_window_def:
  inliner_cut_safe_window fn s <=>
    ?bb i j.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      revert_forward_pair bb i j /\ i < s.vs_inst_idx /\ s.vs_inst_idx <= j /\
      revert_forward_pair
        (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j - i)
End

Definition inl_reach_sync_def:
  inl_reach_sync vs C C' lo D site t <=>
    (?s w. inl_reach_aligned vs C C' lo D site s t w) \/
    (?s first w k. inl_reach_return_copy vs C C' lo D site t s first w k) \/
    inliner_cut_safe_window t.rc_fn t.rc_state
End

Theorem inl_reach_root_source_at:
  inliner_shape_ok_at shape C /\ C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl ==>
  wf_function fn /\ enters_block fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\ ?i. active_inst fn i (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  simp[LET_THM] >> strip_tac >>
  `MEM fn C.ctx_functions /\ fn.fn_name = name` by
    metis_tac[lookup_function_MEM, lookup_function_selected_name] >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf_at] >>
  `MEM fn (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[fcg_analyze_entry_reachable]) >>
  drule_all inliner_reachable_fn_shape_at >> strip_tac >>
  `first_block_no_phi fn /\ wf_function fn` by
    (Cases_on `shape` >> fs[o1_fn_shape_def, o1_fn_shape_at_def]) >>
  `enters_block fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
                   (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)` by
    metis_tac[dload_no_phi_entry] >>
  simp[] >> metis_tac[ld_wf_enters_block_fetch]
QED

Theorem inl_reach_root_source:
  inliner_shape_ok C /\ C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl ==>
  wf_function fn /\ enters_block fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\ ?i. active_inst fn i (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_root_source_at))
QED

Theorem inl_reach_root_target[local]:
  inl_site_layout C C' id ist ist' site /\
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\ wf_function fn /\
  enters_block fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
                  (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\
  C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME tf /\
  fn_entry_label tf = SOME tlbl /\
  enters_block tf (vs with <|vs_prev_bb := NONE; vs_current_bb := tlbl; vs_inst_idx := 0|>) t ==>
    t = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
    tf = (if fn = site.site_caller then site.site_target else fn) /\
    fn_entry_label tf = SOME lbl
Proof
  strip_tac >>
  fs[inl_site_layout_def, LET_THM] >>
  `name = site.site_caller.fn_name <=> fn = site.site_caller` by
    metis_tac[lookup_function_selected_name, optionTheory.SOME_11] >>
  `tf = (if fn = site.site_caller then site.site_target else fn)` by
    (qpat_assum `!nm. lookup_function nm C'.ctx_functions = _`
       (mp_tac o Q.SPEC `name`) >> simp[] >> IF_CASES_TAC >> simp[]) >>
  qabbrev_tac `entry = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `fn_entry_label tf = SOME lbl /\ enters_block tf entry entry` by
    (Cases_on `fn = site.site_caller` >> gvs[] >>
     `entry.vs_current_bb = lbl /\ entry.vs_prev_bb = NONE` by simp[Abbr`entry`] >>
     drule_all inl_site_caller_entry >> simp[]) >>
  `tlbl = lbl` by gvs[] >>
  fs[Abbr`entry`, enters_block_def] >> gvs[]
QED

(* The existing boundary theorem existentially chooses the target
   activation. Rebase at entry to the activation of the target rule. *)
Theorem inl_reach_boundary_rebase[local]:
  inl_site_boundary vs C C' lo D site
    (JointConfig [] [] FEMPTY entry_taint fn i s oms om hs h)
    1 0 [] FEMPTY [] FEMPTY f [] a [] FEMPTY FEMPTY /\
  s.vs_vars = FEMPTY /\ s.vs_allocas = FEMPTY /\ s.vs_inst_idx = 0 /\
  inl_at_activation vs C' a' /\ a'.ia_state = s /\
  a'.ia_fn = (if fn = site.site_caller then site.site_target else fn) ==>
  inl_site_boundary vs C C' lo D site
    (JointConfig [] [] FEMPTY entry_taint fn i s [] FEMPTY [] [])
    1 0 [] FEMPTY [] FEMPTY f [] a' [] FEMPTY FEMPTY
Proof
  simp[inl_site_boundary_def, inl_site_frame_position_def, inl_saved_activations_def] >>
  strip_tac >>
  `f.if_var = I /\ f.if_alloca_id = I` by fs[] >>
  `inl_R lo D entry_taint FEMPTY FEMPTY (inl_site_clone_ids site) [f] f.if_state` by
    (irule inl_R_initial >> simp[]) >>
  simp[inl_caller_pc_def, LET_THM, inl_available_def, lookup_var_def,
       inl_param_values_def, inl_value_agree_bounded_def, inl_value_agree_def, word_agree_except_def] >>
  Cases_on `fn = site.site_caller` >> fs[inl_dynamic_geometry_def] >>
  metis_tac[]
QED

Theorem inl_reach_entry_aligned[local]:
  inl_site_layout C C' id ist ist' site /\
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME tf /\
  fn_entry_label fn = SOME lbl /\ fn_entry_label tf = SOME lbl /\
  e = (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\
  enters_block fn e e /\ active_inst fn i e /\
  enters_block tf e e /\ active_inst tf ti e /\
  tf = (if fn = site.site_caller then site.site_target else fn) /\
  vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (ctx_has_dalloca C ==> lo <= dyn_floor C vs) ==>
  ?s w. inl_reach_aligned vs C C' lo D site s
    <|rc_stack := []; rc_params := []; rc_prov := FEMPTY; rc_taint := entry_taint;
      rc_fn := tf; rc_inst := ti; rc_state := e|> w
Proof
  strip_tac >>
  qabbrev_tac `q = JointConfig [] [] FEMPTY entry_taint fn i e [] FEMPTY []
      [OriginInitial e; OriginObserve (OriginSnapshot fn [] FEMPTY FEMPTY i e)]` >>
  `?f a. inl_site_boundary vs C C' lo D site q 1 0 [] FEMPTY [] FEMPTY
        f [] a [] FEMPTY FEMPTY` by
    (`joint_initial vs C q` by
       (gvs[Abbr`q`] >> irule joint_initial_entry >> simp[] >> metis_tac[]) >>
     irule inl_site_boundary_initial >> simp[] >>
     simp[inl_site_component_equality] >> qexistsl_tac [`ist`, `ist'`, `id`] >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
     gvs[]) >>
  qabbrev_tac `at = <|ia_fn := tf; ia_entry := e; ia_inst := ti; ia_state := e|>` >>
  `inl_at_activation vs C' at` by
    (simp[Abbr`at`, inl_at_activation_def] >>
     conj_tac >- (simp[] >> metis_tac[inl_pending_context_root]) >>
     metis_tac[execution_prefix_entry]) >>
  `inl_site_boundary vs C C' lo D site
    (JointConfig [] [] FEMPTY entry_taint fn i e [] FEMPTY [] [])
    1 0 [] FEMPTY [] FEMPTY f [] at [] FEMPTY FEMPTY` by
    (fs[Abbr`q`] >> irule inl_reach_boundary_rebase >>
     simp[Abbr`at`] >> metis_tac[]) >>
  qexistsl_tac [
    `<|rc_stack := []; rc_params := []; rc_prov := FEMPTY; rc_taint := entry_taint;
       rc_fn := fn; rc_inst := i; rc_state := e|>`,
    `<|rw_next := 1; rw_owner := 0; rw_occ_stack := []; rw_births := FEMPTY;
       rw_occ_params := []; rw_occ := FEMPTY; rw_frame := f; rw_coframes := [];
       rw_activation := at; rw_suspended := []; rw_sites := FEMPTY; rw_dyn := FEMPTY|>`] >>
  simp[inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def,
       inl_reach_param_ghost_def, inl_reach_saved_def,
       inl_reach_zero_param_offsets_def, Abbr`at`] >>
  conj_tac
  >- (simp[] >> metis_tac[guarded_frame_reachable_entry]) >>
  conj_tac
  >- (simp[inliner_checked_reachable_def] >>
      irule frame_reachable_while_entry >> metis_tac[]) >>
  gvs[inl_site_boundary_def] >>
  simp[occurrence_annotation_ok_def, occurrence_allocas_ok_def,
       occurrence_env_ok_def, occurrence_saved_ok_def, entry_taint_def,
       inl_reach_frame_ghost_def, inl_reach_shared_taint_def, inl_reach_mem_taint_def,
       inl_reach_zero_offsets_def]
QED

Theorem inl_reach_sync_entry:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  C' = C with ctx_functions := fns /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ inl_site_layout C C' id ist ist' site /\
  C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME tf /\
  fn_entry_label tf = SOME tlbl /\
  enters_block tf (vs with <|vs_prev_bb := NONE; vs_current_bb := tlbl; vs_inst_idx := 0|>) t /\
  active_inst tf ti t /\ vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  inl_reach_sync vs C C' lo D site
    <|rc_stack := []; rc_params := []; rc_prov := FEMPTY; rc_taint := entry_taint;
      rc_fn := tf; rc_inst := ti; rc_state := t|>
Proof
  strip_tac >>
  `inliner_shape_ok C /\ (?fn lbl. C.ctx_entry = SOME name /\
      lookup_function name C.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl)` by
    (`C'.ctx_entry = C.ctx_entry` by fs[inl_site_layout_def, LET_THM] >>
     fs[inliner_guarded_site_inv_def] >> metis_tac[]) >>
  qabbrev_tac `e = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `wf_function fn /\ enters_block fn e e /\ ?i. active_inst fn i e` by
    (simp[Abbr`e`] >> drule_all inl_reach_root_source >> simp[]) >>
  `t = e /\ tf = (if fn = site.site_caller then site.site_target else fn) /\
   fn_entry_label tf = SOME lbl` by
    (fs[Abbr`e`] >> drule_all inl_reach_root_target >> simp[]) >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `(ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (strip_tac >> drule_all inline_at_site_has_dalloca >> gvs[]) >>
  `(ctx_has_dalloca C ==> lo <= dyn_floor C vs)` by
    (strip_tac >> fs[inliner_guarded_access_def, dyn_floor_def] >> decide_tac) >>
  qpat_x_assum `C' = C with ctx_functions := fns` kall_tac >>
  simp[inl_reach_sync_def] >> disj1_tac >>
  irule inl_reach_entry_aligned >> gvs[Abbr`e`] >> metis_tac[]
QED

Theorem inl_reach_range_source_bounds:
  (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
  MEM (off,len) ((if writing then source_memory_write_ranges
                             else source_memory_read_ranges) i s) /\
  len <> 0 /\ access_ok lo G f i s /\ ~in_revert_forward f s ==>
  (op_prov G ops.iao_ofst = NONE ==> off + len <= lo) /\
  (!b z. op_prov G ops.iao_ofst = SOME (b,z) ==> b <= off /\ off+len <= b+z)
Proof
  strip_tac >>
  `lo < off+len \/ op_prov G ops.iao_ofst <> NONE ==>
   ?v b z. ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (b,z) /\
       b <= off /\ off + len <= b+z` by
    (Cases_on `writing` >> fs[access_ok_def] >> metis_tac[optionTheory.SOME_11]) >>
  Cases_on `ops.iao_ofst` >> fs[op_prov_def] >>
  rename1 `FLOOKUP G v = NONE ==> _` >>
  Cases_on `FLOOKUP G v` >> gvs[NOT_LESS] >> metis_tac[]
QED

Theorem inl_reach_range_guard:
  inliner_guarded_access lo C vs /\ guarded_frame_reachable vs C stk PG G tn fn i s /\
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  ?f. access_ok lo G f i s /\ ~in_revert_forward f s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_guarded_ordinary_access >> strip_tac >>
  qexists_tac `fn with fn_blocks := []` >>
  simp[in_revert_forward_def, lookup_block_def, FIND_thm]
QED
