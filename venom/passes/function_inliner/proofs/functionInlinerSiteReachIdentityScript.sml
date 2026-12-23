Theory functionInlinerSiteReachIdentity
Ancestors
  functionInlinerSiteGuard functionInlinerSiteGuardedMemory functionInlinerSiteRel o1PassContract
  o1LowerDloadOccurrence o1LowerDloadRelocationKernel o1LowerDloadShared
  unitShapeDefs unitTransformDefs ptrDiscipline venomState
  combin finite_map pred_set words list pair

(* With no layout change, the birth of each static allocation fixes its
   identity relocation. Dynamic bases can be recovered from current provenance. *)
Theorem identity_static_lookup[local]:
  FLOOKUP ((\(b,z). (b,b,z)) o_f B) id = SOME (b,c,z) <=>
  FLOOKUP B id = SOME (b,z) /\ c = b
Proof
  simp[FLOOKUP_o_f, AllCaseEqs(), pairTheory.EXISTS_PROD] >> metis_tac[]
QED

Theorem identity_dynamic_lookup[local]:
  FLOOKUP (FUN_FMAP FST (FRANGE G)) (b,z) = SOME c <=>
  (b,z) IN FRANGE G /\ c = b
Proof
  simp[FLOOKUP_FUN_FMAP, AllCaseEqs()] >> metis_tac[]
QED

Theorem identity_operand_prov[local]:
  occurrence_env_ok fl B owners H G /\ op_prov G op = SOME (b,z) ==>
  case op_prov H op of
    SOME id => FLOOKUP ((\(b,z). (b,b,z)) o_f B) id = SOME (b,b,z)
  | NONE => FLOOKUP (FUN_FMAP FST (FRANGE G)) (b,z) = SOME b
Proof
  Cases_on `op` >> simp[op_prov_def] >> strip_tac >>
  simp[identity_static_lookup, identity_dynamic_lookup, FRANGE_FLOOKUP] >>
  CASE_TAC >> fs[occurrence_env_ok_def] >> metis_tac[]
QED

Theorem identity_vars_agree[local]:
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ f.if_var = I /\
  (!v b. FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = SOME (b,0) ==>
         b <= w2n f.if_state.vs_fmp) ==>
  inl_vars_agree ((\(b,z). (b,b,z)) o_f B)
    (FUN_FMAP FST (FRANGE f.if_prov)) f f.if_state
Proof
  reverse (rw[inl_vars_agree_def, inl_value_agree_bounded_def, inl_value_agree_def])
  >- (qexists_tac `b` >> simp[WORD_ADD_SUB] >> metis_tac[]) >>
  Cases_on `FLOOKUP f.if_occ v` >> simp[ld_value_agree_def]
  >- (Cases_on `FLOOKUP f.if_prov v` >> simp[word_agree_except_def] >>
      rename1 `FLOOKUP f.if_prov v = SOME p` >> PairCases_on `p` >>
      simp[WORD_ADD_SUB, identity_dynamic_lookup, FRANGE_FLOOKUP] >>
      metis_tac[WORD_ADD_SUB]) >>
  fs[occurrence_env_ok_def] >>
  first_x_assum (drule_then strip_assume_tac) >>
  PairCases_on `site` >>
  simp[identity_static_lookup, WORD_ADD_SUB] >> metis_tac[]
QED

Theorem identity_inl_R[local]:
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  occurrence_allocas_ok B f.if_owner f.if_state /\
  f.if_var = I /\ f.if_alloca_id = I /\
  (!v b. FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = SOME (b,0) ==>
         b <= w2n f.if_state.vs_fmp) ==>
  inl_R lo D tn ((\(b,z). (b,b,z)) o_f B)
    (FUN_FMAP FST (FRANGE f.if_prov)) {} [f] f.if_state
Proof
  strip_tac >>
  drule_all identity_vars_agree >> strip_tac >>
  simp[inl_R_def, inl_frontier_def, inl_paid_allocas_cons,
       inl_paid_allocas_def, inl_site_memory_agree_def, ld_memory_agree_def,
       IMAGE_I, SUM_IMAGE_EMPTY, ld_shared_agree_refl,
       identity_static_lookup, identity_dynamic_lookup] >>
  fs[occurrence_allocas_ok_def]
QED

Theorem identity_operand_map[local]:
  (case op of Var v => Var (I v) | _ => op) = op
Proof
  Cases_on `op` >> simp[]
QED

Theorem identity_prov_refl[local]:
  case p of NONE => p = NONE | SOME (b,z) => p = SOME (b,z)
Proof
  Cases_on `p` >> simp[] >> rename1 `pair_CASE p _` >> PairCases_on `p` >> simp[]
QED

Theorem inl_reach_identity:
  !D C vs ist lo.
    o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
    inliner_guarded_access lo C vs ==>
    (!tstk tPG tG ttn tfn ti t.
      inliner_checked_reachable vs C tstk tPG tG ttn tfn ti t /\
      inliner_headroom_at C t ==>
      ?stk PG G tn fn inst s sites dyn clone_ids frame frames vmap.
        guarded_frame_reachable vs C stk PG G tn fn inst s /\
        inliner_checked_reachable vs C stk PG G tn fn inst s /\
        inliner_headroom_at C s /\
        (~cut_safe_decode_stop tG ttn tfn t ==> ~cut_safe_decode_stop G tn fn s) /\
        active_inst fn inst s /\ active_inst tfn ti t /\
        frame.if_fn = fn /\ frame.if_state = s /\
        frame.if_prov = G /\
        frame.if_tvar = tn.t_var /\ vmap = frame.if_var /\
        inl_R lo D tn sites dyn clone_ids (frame::frames) t /\
        s.vs_alloca_next <= t.vs_alloca_next /\
        ttn.t_stor SUBSET tn.t_stor /\ ttn.t_trans SUBSET tn.t_trans /\
        ttn.t_imm SUBSET tn.t_imm /\
        (~MEM ti.inst_opcode [ASSIGN; JMP; PHI] ==>
         inst.inst_opcode = ti.inst_opcode) /\
        (!u. MEM (Var u) ti.inst_operands /\ ti.inst_opcode <> ASSIGN ==>
          ?v. MEM (Var v) inst.inst_operands /\ vmap v = u /\
              op_taint ttn (Var u) SUBSET op_taint tn (Var v)) /\
        (~MEM ti.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==>
         ti.inst_operands =
           MAP (\op. case op of Var v => Var (vmap v) | _ => op)
               inst.inst_operands /\
         !op top.
           MEM op inst.inst_operands /\
           top = (case op of Var v => Var (vmap v) | _ => op) ==>
           op_taint ttn top SUBSET op_taint tn op /\
           (case op_prov G op of
              NONE => op_prov tG top = NONE
            | SOME (b0,z0) =>
                ?b1. op_prov tG top = SOME (b1,z0) /\
                     (case op_prov frame.if_occ op of
                        SOME id => FLOOKUP sites id = SOME (b0,b1,z0)
                      | NONE => FLOOKUP dyn (b0,z0) = SOME b1 \/ z0 = 0)) /\
           (op_prov G op = NONE /\ op_taint tn op = {} /\
            (!v. op = Var v ==> ~retpc_var fn v) ==>
            eval_operand top t = eval_operand op s)) /\
        (!u v b0 z0.
          MEM (Var u) inst.inst_operands /\ MEM (Var v) inst.inst_operands /\
          op_prov G (Var u) = SOME (b0,z0) /\ op_prov G (Var v) = SOME (b0,z0) /\
          0 < z0 /\ MEM ti.inst_opcode [LT; GT; EQ] ==>
          op_prov tG (Var (vmap u)) = op_prov tG (Var (vmap v))) /\
        (!writing tops off len.
          ~cut_safe_decode_stop tG ttn tfn t /\
          (~in_revert_forward tfn t \/ ~rfp_cut_safe_at tfn t) /\
          (if writing then mem_write_ops ti else mem_read_ops ti) = SOME tops /\
          MEM (off,len)
            ((if writing then source_memory_write_ranges else source_memory_read_ranges)
               ti t) /\ len <> 0 ==>
          ?ops base_off.
            (if writing then mem_write_ops inst else mem_read_ops inst) = SOME ops /\
            tops.iao_ofst = (case ops.iao_ofst of Var v => Var (vmap v) | op => op) /\
            MEM (base_off,len)
              ((if writing then source_memory_write_ranges else source_memory_read_ranges)
                 inst s) /\
            (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
            (!j. j < len /\ off + j IN ttn.t_mem ==> base_off + j IN tn.t_mem) /\
            (case op_prov G ops.iao_ofst of
               NONE => op_prov tG tops.iao_ofst = NONE /\ off = base_off
             | SOME (b0,z0) =>
                 ?b1. op_prov tG tops.iao_ofst = SOME (b1,z0) /\
                      off + b0 = base_off + b1)) /\
        (!fuel t'.
          ti.inst_opcode <> INVOKE /\ step_inst fuel C ti t = OK t' /\
          LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
          ?fuel0 s'. inst.inst_opcode <> INVOKE /\
            step_inst fuel0 C inst s = OK s' /\
            LENGTH s.vs_requests < LENGTH s'.vs_requests)) /\
    (!t tt Rt. inliner_guarded_final_taint vs C t tt Rt ==>
      ?s tn R. inliner_guarded_final_taint vs C s tn R /\
        s.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
        ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
        LENGTH s.vs_returndata = LENGTH t.vs_returndata /\
        (!i. i < LENGTH s.vs_returndata /\ i NOTIN R ==>
             EL i s.vs_returndata = EL i t.vs_returndata) /\
        tt.t_stor SUBSET tn.t_stor /\ tt.t_trans SUBSET tn.t_trans /\
        tt.t_imm SUBSET tn.t_imm /\ Rt SUBSET R)
Proof
  rpt gen_tac >> strip_tac >> reverse conj_tac
  >- (rpt strip_tac >> map_every qexists_tac [`t`,`tt`,`Rt`] >>
      simp[ld_shared_agree_refl]) >>
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac inliner_checked_reachable_guarded >>
  drule guarded_frame_reachable_members >> strip_tac >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `?P. EVERY (fn_ptr_ok P) C.ctx_functions` by metis_tac[inliner_guarded_shape_ptr] >>
  `?n a U B HP H.
     occ_frame_reachable vs C tstk tPG tG ttn tfn ti t n a U B HP H /\
     occurrence_annotation_ok (dyn_floor C vs) n a U B HP H tstk tPG tG t` by
    metis_tac[guarded_frame_reachable_occurrence_annotation] >>
  qpat_x_assum `occurrence_annotation_ok _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [occurrence_annotation_ok_def]) >>
  qabbrev_tac `frame = <| if_fn := tfn; if_state := t; if_owner := a;
                          if_var := I; if_alloca_id := I; if_occ := H;
                          if_prov := tG; if_tvar := ttn.t_var |>` >>
  `inliner_shape_ok C /\ fmp_free_ctx C /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx C).ctx_functions` by fs[inliner_guarded_site_inv_def] >>
  `!v b. FLOOKUP H v = NONE /\ FLOOKUP tG v = SOME (b,0) ==> b <= w2n t.vs_fmp` by
    (rpt strip_tac >> Cases_on `ctx_has_dalloca C`
     >- (drule_all guarded_memory_dynamic_prov >>
         simp[] >> fs[inliner_guarded_site_inv_def]) >>
     fs[occurrence_env_ok_def, dyn_floor_def] >> res_tac >> decide_tac) >>
  `inl_R lo D ttn ((\(b,z). (b,b,z)) o_f B)
     (FUN_FMAP FST (FRANGE frame.if_prov)) {} [frame] frame.if_state` by
    (irule identity_inl_R >> simp[Abbr `frame`] >> metis_tac[]) >>
  map_every qexists_tac [`tstk`,`tPG`,`tG`,`ttn`,`tfn`,`ti`,`t`,
    `(\(b,z). (b,b,z)) o_f B`,`FUN_FMAP FST (FRANGE tG)`,`{}`,`frame`,`[]`,`I`] >>
  fs[Abbr `frame`, identity_operand_map, MAP_ID] >>
  conj_tac
  >- (rpt strip_tac >> Cases_on `op_prov tG op` >> simp[] >>
      rename1 `op_prov tG op = SOME p` >> PairCases_on `p` >>
      drule_all identity_operand_prov >> Cases_on `op_prov H op` >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> qexists_tac `off` >>
      simp[arithmeticTheory.ADD_COMM] >>
      rename1 `(if writing then mem_write_ops ti else mem_read_ops ti) = SOME ops` >>
      Cases_on `ops.iao_ofst` >> simp[identity_prov_refl]) >>
  rpt strip_tac >> map_every qexists_tac [`fuel`,`t'`] >> simp[]
QED
