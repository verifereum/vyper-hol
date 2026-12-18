Theory intCallInterleavedPrologue
Ancestors
  intCallCallee intCallPrologueCapture intCallPrologueResources
  intCallPrologueJoint intCallPrologueShape intCallPrologueStages
  entryInternalPrologueAppend fragGasOriginPtr ghostPcTransportPtr
  ptrDiscipline bodyPtrDefs compileEnv exprLoweringProps loweringStateRelDefs
  localPtrsProps contextCodegenRel fragExec venomState venomWf
  list finite_map words fragGasOriginPtrLoop
  intCallInterleavedPrologueLayout intCallInterleavedPrologueHead
  intCallInterleavedPrologueArgs intCallInterleavedPrologueFinish

Theorem interleaved_counted_frame_trans[local]:
  mat_frame a s (u with vs_inst_idx := s.vs_inst_idx) /\
  mat_frame b u (v with vs_inst_idx := u.vs_inst_idx) /\
  (!x. not_fresh_at a x ==> not_fresh_at b x) ==>
  mat_frame a s (v with vs_inst_idx := s.vs_inst_idx)
Proof
  simp[mat_frame_def, lookup_var_def, venom_state_component_equality] >>
  strip_tac >> rpt conj_tac >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem interleaved_frame_return_token[local]:
  mat_frame st u (v with vs_inst_idx := u.vs_inst_idx) ==>
  v.vs_return_pc_token = u.vs_return_pc_token
Proof
  simp[mat_frame_def, venom_state_component_equality]
QED

Theorem interleaved_frame_lookup[local]:
  mat_frame st u (v with vs_inst_idx := u.vs_inst_idx) /\ not_fresh_at st x ==>
  lookup_var x v = lookup_var x u
Proof
  simp[mat_frame_def, lookup_var_def]
QED

Theorem interleaved_rooms_vars_idx[local]:
  (alloca_room ctx func (v with <|vs_vars := vars; vs_inst_idx := k|>) <=>
     alloca_room ctx func v) /\
  (fmp_room ctx func (v with <|vs_vars := vars; vs_inst_idx := k|>) <=>
     fmp_room ctx func v) /\
  (allocas_below_fmp (v with <|vs_vars := vars; vs_inst_idx := k|>) <=>
     allocas_below_fmp v) /\
  (allocas_from lo (v with <|vs_vars := vars; vs_inst_idx := k|>) <=>
     allocas_from lo v)
Proof
  simp[alloca_room_def, fmp_room_def, pending_alloca_size_def,
       allocas_below_fmp_def, allocas_from_def]
QED

Theorem intcall_interleaved_prologue:
  compile_internal_function_entry ce params has_rb ctor ilen rt entry =
    ((ce2,pc,imm),after) /\ cs_extends after final /\
  fn_has_code entry final func /\ fn_inst_ids_distinct func /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
    internal_args_rel ce params env (if has_rb then 1 else 0)
      s.vs_params s.vs_alloca_next m) /\
  LENGTH s.vs_params <= LENGTH PG /\
  (!i off sz. i < LENGTH params /\ ~SND (EL i params) /\
    FLOOKUP ce.ce_vars (FST (EL i params)) = SOME (MemLoc off sz) ==>
    ?b cap. EL ((if has_rb then 1 else 0) + i) PG = SOME (b,cap) /\
            b <= w2n (EL ((if has_rb then 1 else 0) + i) s.vs_params) /\
            w2n (EL ((if has_rb then 1 else 0) + i) s.vs_params) + sz <= b + cap) /\
  s.vs_allocas = FEMPTY /\ fresh_vars_wrt entry s /\ ~s.vs_halted /\
  s.vs_current_bb = entry.cs_current_bb /\
  s.vs_inst_idx = LENGTH entry.cs_current_insts /\
  lo <= s.vs_alloca_next /\ alloca_room ctx func s /\ fmp_room ctx func s /\
  s.vs_alloca_next + internal_stack_size ce params < dimword (:256) /\
  es.scopes = [env] /\
  (!nm e. FLOOKUP env nm = SOME e ==> value_has_type e.type e.value) /\
  (!nm p sz. FLOOKUP ce.ce_vars nm <> SOME (PtrVar p sz)) /\
  ce.ce_imm_alloca = NONE /\
  (!loc. ce.ce_return_buf = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
  (!loc. ce.ce_return_pc = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
  (!D. D IN Ds ==> ghost_inv_at D lo NONE ce cx es G tn s) ==>
  ?pc_end t G' tn' mr.
    cs_extends entry pc_end /\ cs_extends pc_end after /\
    fn_has_code pc_end after func /\
    (after = pc_end \/ ?n b. compile_alloc_buffer n pc_end = (b,after)) /\
    s.vs_current_bb = t.vs_current_bb /\ t.vs_current_bb = pc_end.cs_current_bb /\
    t.vs_inst_idx = LENGTH pc_end.cs_current_insts /\ ~t.vs_halted /\
    mat_inv func ce2 env pc_end t s.vs_alloca_next mr /\
    mat_frame entry s (t with vs_inst_idx := s.vs_inst_idx) /\
    (!nm b sz. mr nm = SOME (b,sz) ==>
      ?i off. i < LENGTH params /\ ~SND (EL i params) /\
        FST (EL i params) = nm /\
        FLOOKUP ce.ce_vars nm = SOME (MemLoc off sz) /\
        b = w2n (EL ((if has_rb then 1 else 0) + i) s.vs_params)) /\
    alloca_room ctx func t /\ fmp_room ctx func t /\
    allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    t.vs_alloca_next = s.vs_alloca_next + internal_stack_size ce params /\
    (?x. pc = Var x /\ not_fresh_at pc_end x /\
         ce2.ce_return_pc = SOME (PtrVar pc 0) /\
         lookup_var x t = SOME s.vs_return_pc_token /\
         FLOOKUP G' x = NONE /\ op_taint tn' pc = {}) /\
    (has_rb ==> !off sz. ce.ce_return_buf = SOME (MemLoc off sz) ==>
      ?x. ce2.ce_return_buf = SOME (PtrVar (Var x) sz) /\
          not_fresh_at pc_end x /\ lookup_var x t = SOME (EL 0 s.vs_params) /\
          FLOOKUP G' x = EL 0 PG /\ op_taint tn' (Var x) = {}) /\
    (if ctor /\ ilen > 0 then
       ?x. imm = SOME (Var x) /\ not_fresh_at pc_end x /\
           lookup_var x t = SOME 0w /\ FLOOKUP G' x = NONE /\
           op_taint tn' (Var x) = {}
     else imm = NONE) /\
    (!i. i < s.vs_alloca_next ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    (!D. D IN Ds ==> ghost_inv_at D lo NONE
       (ce2 with ce_imm_alloca := imm) cx es G' tn' t) /\
    !D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  (* Select the boundary before scratch; run only the three certified stages. *)
  drule_all interleaved_prologue_layout >>
  disch_then (qx_choose_then `reserved` (qx_choose_then `rb`
    (qx_choose_then `rb_end` (qx_choose_then `pr`
      (qx_choose_then `args_end` (qx_choose_then `pc_end`
        (MAP_EVERY ASSUME_TAC o CONJUNCTS))))))) >>
  drule_all internal_args_prologue_resources >>
  disch_then (qspec_then `func` strip_assume_tac) >>
  `(has_rb ==> 0 < LENGTH s.vs_params)` by (strip_tac >> fs[] >> decide_tac) >>
  drule_all interleaved_prologue_head >>
  disch_then (qspec_then `explicit` (qx_choose_then `u` (qx_choose_then `Gh`
    (qx_choose_then `th` strip_assume_tac)))) >>
  `u.vs_params = s.vs_params /\ u.vs_memory = s.vs_memory /\
   u.vs_alloca_next = s.vs_alloca_next /\
   u.vs_return_pc_token = s.vs_return_pc_token /\
   u.vs_current_bb = s.vs_current_bb /\ ~u.vs_halted /\
   u.vs_inst_idx = LENGTH rb_end.cs_current_insts` by
    (qpat_assum `u = _` (once_rewrite_tac o single) >> simp[]) >>
  (* Reuse the entry resources: the header did not change parameters or memory. *)
  qpat_assum `u.vs_params = _` (fn hp =>
    qpat_assum `u.vs_memory = _` (fn hm =>
      qpat_assum `u.vs_alloca_next = _` (fn ha =>
        qpat_assum `th.t_mem = _` (fn ht =>
          drule_all (PURE_REWRITE_RULE [hp, hm, ha, ht] interleaved_prologue_args))))) >>
  disch_then (qspec_then `explicit` (qx_choose_then `v` (qx_choose_then `Ga`
    (qx_choose_then `ta` strip_assume_tac)))) >>
  `!x. not_fresh_at rb_end x ==>
     not_fresh_at args_end x /\ lookup_var x v = lookup_var x u /\
     FLOOKUP Ga x = FLOOKUP Gh x /\ op_taint ta (Var x) = op_taint th (Var x)` by
    (gen_tac >> disch_tac >> drule_all interleaved_frame_lookup >> simp[]) >>
  `!x. imm = SOME (Var x) ==>
     not_fresh_at args_end x /\ FLOOKUP Ga x = NONE /\ op_taint ta (Var x) = {}` by
    (qpat_x_assum `if ctor /\ ilen > 0 then _ else _` mp_tac >>
     Cases_on `ctor /\ ilen > 0` >> simp[] >>
     disch_then strip_assume_tac >> simp[]) >>
  drule_all interleaved_prologue_retpc >>
  disch_then (qspecl_then [`explicit`, `PG`] (qx_choose_then `t`
    (qx_choose_then `G'` (qx_choose_then `tn'` (MAP_EVERY ASSUME_TAC o CONJUNCTS))))) >>
  suspend "join"
QED

Resume intcall_interleaved_prologue[join]:
  (* Compose the counted frames and transport the two optional captures. *)
  `mat_frame rb_end u (t with vs_inst_idx := u.vs_inst_idx)` by
    (irule interleaved_counted_frame_trans >> qexistsl_tac [`args_end`,`v`] >> simp[]) >>
  `mat_frame entry s (t with vs_inst_idx := s.vs_inst_idx)` by
    (irule interleaved_counted_frame_trans >> qexistsl_tac [`rb_end`,`u`] >> simp[]) >>
  `!x. not_fresh_at rb_end x ==>
     not_fresh_at pc_end x /\ lookup_var x t = lookup_var x u /\
     FLOOKUP G' x = FLOOKUP Gh x /\ op_taint tn' (Var x) = op_taint th (Var x)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at rb_end x ==> not_fresh_at args_end x /\ lookup_var x v = _ /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  `v.vs_return_pc_token = s.vs_return_pc_token` by
    (qpat_assum `mat_frame rb_end u (v with vs_inst_idx := _)`
       (mp_tac o MATCH_MP interleaved_frame_return_token) >> simp[]) >>
  `alloca_room ctx func t /\ fmp_room ctx func t /\ allocas_from lo t /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
   t.vs_alloca_next = v.vs_alloca_next` by
    (qpat_assum `t = _` (once_rewrite_tac o single) >> simp[interleaved_rooms_vars_idx]) >>
  qexistsl_tac [`pc_end`,`t`,`G'`,`tn'`,`mr`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >> simp[] >>
  conj_tac >- metis_tac[] >>
  conj_tac
  >- (qpat_x_assum `?x. pc = Var x /\ _` mp_tac >> simp[]) >>
  conj_tac
  >- (strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `if has_rb then _ else _` mp_tac >> simp[] >>
      disch_then (qx_choose_then `x` strip_assume_tac) >>
      qexists_tac `x` >> simp[]) >>
  conj_tac
  >- (qpat_x_assum `if ctor /\ ilen > 0 then _ else _` mp_tac >>
      Cases_on `ctor /\ ilen > 0` >> simp[] >>
      disch_then (qx_choose_then `x` strip_assume_tac) >> qexists_tac `x` >> simp[]) >>
  (* Every stage uses the same D and contributes no gas marks. *)
  gen_tac >> irule gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gh`,`u`,`th`] >> simp[] >>
  irule gas_origin_ptr_path_trans >> qexistsl_tac [`Ga`,`v`,`ta`] >> simp[]
QED

Finalise intcall_interleaved_prologue
