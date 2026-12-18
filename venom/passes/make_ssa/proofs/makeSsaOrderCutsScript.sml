Theory makeSsaOrderCuts
Ancestors
  makeSsaOrderCtx makeSsaOrderExec ptrDiscipline ptrPhiUpdate dftIndexedExec
  contextCodegenRel venomExecSemantics venomExecProofs venomState venomInst venomWf
  codegenRel passSimulationProps dftCommutation dftBlockSim dftScheduleOrder dftSsaPreserve stateFrame
  finite_map list rich_list pred_set
  o1ContractSimplifyCfgSrcFrame dftGasToListReachBoundary o1FrameLockstep
  makeSsaCurrentRuntime instIdxIndep venomInstProofs1 runInstsExecBlockProps decodeStopReach

Theorem make_ssa_order_phi_actions[local]:
  EVERY (\i. i.inst_opcode <> PHI) tail ==>
  phi_prefix_length (pre ++ tail) = phi_prefix_length pre /\
  eval_phis s (pre ++ tail) = eval_phis s pre /\
  phis_prov lbl G (pre ++ tail) = phis_prov lbl G pre /\
  phis_taint lbl tn (pre ++ tail) = phis_taint lbl tn pre
Proof
  strip_tac >> simp[dft_phi_prefix_append, dft_eval_phis_append] >>
  Induct_on `pre` >> simp[phis_prov_def, phis_taint_def] >>
  Cases_on `tail` >> gvs[phis_prov_def, phis_taint_def]
QED

Theorem make_ssa_order_self_pair[local]:
  inst_pair (FUN_FMAP I (set (operand_vars i.inst_operands))) i i
Proof
  simp[inst_pair_def, LIST_REL_EL_EQN] >>
  rpt strip_tac >> rename1 `k < LENGTH _` >>
  Cases_on `EL k i.inst_operands` >> simp[op_rename_def, FLOOKUP_FUN_FMAP] >>
  metis_tac[MEM_EL, MEM_operand_vars_eq_Var]
QED

Theorem make_ssa_order_ghost_update[local]:
  ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs ==>
  step_prov PG (set_prov G [out] pr) i (update_var out v t) =
    set_prov (step_prov PG G i t) [out] pr /\
  step_taint i (update_var out v s) (update_var out v t)
    (tn with t_var := tn.t_var |+ (out,{})) =
    (step_taint i s t tn) with
      t_var := (step_taint i s t tn).t_var |+ (out,{})
Proof
  strip_tac >>
  qabbrev_tac `sg = FUN_FMAP I (set (operand_vars i.inst_operands))` >>
  qabbrev_tac `sx = update_var out v s` >>
  qabbrev_tac `tx = update_var out v t` >>
  qabbrev_tac `Gx = set_prov G [out] pr` >>
  qabbrev_tac `tnx = tn with t_var := tn.t_var |+ (out,{})` >>
  `inst_pair sg i i` by simp[Abbr `sg`, make_ssa_order_self_pair] >>
  `!x y. FLOOKUP sg x = SOME y ==> x = y /\ x <> out` by
    (simp[Abbr `sg`, FLOOKUP_FUN_FMAP, MEM_operand_vars_eq_Var] >> rw[] >> gvs[]) >>
  `state_rel sg s sx /\ execution_frame tx = execution_frame t` by
    (rw[state_rel_def, vars_rel_def, Abbr `sx`, Abbr `tx`, update_var_def,
        lookup_var_def, FLOOKUP_UPDATE, SF CONJ_ss] >> res_tac >> gvs[]) >>
  `ghost_rel sg G tn Gx tnx` by
    (rw[ghost_rel_def, vars_ghost_rel_def, Abbr `Gx`, Abbr `tnx`,
        FLOOKUP_set_prov, var_taint_def, FLOOKUP_UPDATE, SF CONJ_ss] >>
     res_tac >> gvs[]) >>
  `!x. i.inst_outputs = [x] ==> lookup_var x tx = lookup_var x t` by
    (rw[Abbr `tx`, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >> gvs[]) >>
  `out_prov PG Gx i tx = out_prov PG G i t` by
    (match_mp_tac (Q.INST [`sg` |-> `sg`, `s` |-> `s`,
          `s'` |-> `sx`, `tn` |-> `tn`, `tn'` |-> `tnx`] out_prov_pair) >>
     simp[] >> rpt strip_tac >> gvs[]) >>
  `out_taint tnx i sx = out_taint tn i s /\
    written_taint tnx i sx = written_taint tn i s /\
    (!opc X. store_taint opc tnx i sx X = store_taint opc tn i s X) /\
    imm_taint tnx i sx = imm_taint tn i s` by
    metis_tac[out_taint_pair, written_taint_pair, store_taint_pair, imm_taint_pair] >>
  `step_writes i sx tx = step_writes i s t /\
    new_site_bytes sx tx = new_site_bytes s t` by
    metis_tac[step_writes_pair, new_site_bytes_frame, state_rel_def] >>
  `sx.vs_call_ctx = s.vs_call_ctx /\ sx.vs_requests = s.vs_requests /\
    tx.vs_requests = t.vs_requests /\ sx.vs_outcomes = s.vs_outcomes /\
    tx.vs_outcomes = t.vs_outcomes` by
    simp[Abbr `sx`, Abbr `tx`, update_var_def] >>
  conj_tac
  >- (`step_prov PG Gx i tx = set_prov (step_prov PG G i t) [out] pr`
        suffices_by simp[Abbr `Gx`, Abbr `tx`] >>
      simp[step_prov_def, fmap_eq_flookup, FLOOKUP_set_prov] >>
      rw[] >> gvs[Abbr `Gx`, FLOOKUP_set_prov]) >>
  `step_taint i sx tx tnx = (step_taint i s t tn) with
      t_var := (step_taint i s t tn).t_var |+ (out,{})`
    suffices_by simp[Abbr `sx`, Abbr `tx`, Abbr `tnx`] >>
  simp[step_taint_def, mem_taint_def, Abbr `tnx`, taint_component_equality] >>
  Cases_on `i.inst_outputs` >> simp[set_var_taint_def] >>
  Cases_on `t'` >> gvs[set_var_taint_def, FUPDATE_COMMUTES]
QED

Theorem make_ssa_order_enter_block:
  EVERY bb_well_formed fn.fn_blocks ==>
  (enters_block (ordered_fn fn) s t <=> enters_block fn s t) /\
  entry_prov (ordered_fn fn) s G = entry_prov fn s G /\
  entry_taint_vars (ordered_fn fn) s tn = entry_taint_vars fn s tn
Proof
  strip_tac >>
  simp[enters_block_def, entry_prov_def, entry_taint_vars_def,
       lookup_block_map, makeSsaOrderTheory.make_ssa_order_block_label] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  `bb_well_formed bb` by metis_tac[EVERY_MEM, lookup_block_MEM] >>
  drule make_ssa_order_block_parts >> strip_tac >> simp[] >>
  `EVERY (\i. i.inst_opcode <> PHI)
    (FILTER (\i. is_param_opcode i.inst_opcode) rest ++
     FILTER (\i. ~is_param_opcode i.inst_opcode) rest)` by
    fs[EVERY_MEM, MEM_FILTER] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[make_ssa_order_phi_actions]
QED

Theorem make_ssa_order_param_ghost:
  is_param_opcode i.inst_opcode /\ i.inst_operands = [Lit idx] /\ i.inst_outputs = [out] ==>
  step_prov PG G i t =
    set_prov G [out]
      (if i.inst_opcode = PARAM /\ w2n idx < LENGTH PG then EL (w2n idx) PG else NONE) /\
  step_taint i s (update_var out v s) tn = tn with t_var := tn.t_var |+ (out,{})
Proof
  simp[is_param_opcode_iff] >> rpt strip_tac >>
  gvs[step_prov_def, out_prov_def, step_taint_def, mem_taint_def, out_taint_def,
      written_taint_def, step_writes_def, source_memory_write_ranges_def,
      range_bytes_def, store_taint_def, imm_taint_def, adopt_reset_def,
      new_site_bytes_def, update_var_def, set_var_taint_def,
      eval_operand_def, taint_component_equality, FLOOKUP_DEF, SF CONJ_ss]
QED

Overload make_ssa_param_updates =
  ``\ps s. FOLDL (\st (out,v). update_var out v st) s ps``

Theorem make_ssa_order_param_updates_index:
  !ps s n.
    make_ssa_param_updates ps (s with vs_inst_idx := n) =
    make_ssa_param_updates ps s with vs_inst_idx := n
Proof
  Induct >> simp[] >> rpt gen_tac >> PairCases_on `h` >>
  `update_var h0 h1 (s with vs_inst_idx := n) =
    update_var h0 h1 s with vs_inst_idx := n` by
    simp[update_var_def, venom_state_accfupds, combinTheory.o_DEF] >>
  simp[]
QED

Theorem make_ssa_order_step_param_updates:
  !ps s.
    i.inst_opcode <> INVOKE /\
    (!out v. MEM (out,v) ps ==>
      ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) ==>
    step_inst fuel C i (make_ssa_param_updates ps s) =
    map_result_state (make_ssa_param_updates ps) (step_inst fuel C i s)
Proof
  Induct >- (gen_tac >> Cases_on `step_inst fuel C i s` >> simp[map_result_state_def]) >>
  rpt gen_tac >>
  PairCases_on `h` >> simp[] >> strip_tac >>
  first_x_assum (qspec_then `update_var h0 h1 s` mp_tac) >> simp[] >>
  `step_inst fuel C i (update_var h0 h1 s) =
    map_result_state (update_var h0 h1) (step_inst fuel C i s)` by
    (irule step_inst_frame >> simp[] >> metis_tac[]) >>
  Cases_on `step_inst fuel C i s` >> simp[map_result_state_def] >> metis_tac[]
QED

Theorem make_ssa_order_step_param_updates_ok:
  !ps s t.
    (!out v. MEM (out,v) ps ==>
      ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) ==>
    (step_inst fuel C i (make_ssa_param_updates ps s) = OK t <=>
     ?u. step_inst fuel C i s = OK u /\ t = make_ssa_param_updates ps u)
Proof
  Induct >- simp[] >> rpt gen_tac >> PairCases_on `h` >> simp[] >> strip_tac >>
  `!out v. MEM (out,v) ps ==> ~MEM (Var out) i.inst_operands /\
    ~MEM out i.inst_outputs` by metis_tac[] >>
  `!y. MEM (Var y) i.inst_operands ==> h0 <> y` by metis_tac[] >>
  `~MEM h0 i.inst_outputs` by metis_tac[] >>
  qpat_x_assum `!s t. _ ==> (_ <=> _)`
    (qspecl_then [`update_var h0 h1 s`, `t`] mp_tac) >> simp[] >>
  metis_tac[step_inst_ok_frame_reverse, step_inst_ok_frame]
QED

Theorem make_ssa_order_match_ordinary:
  FILTER (\p. ~is_param_opcode p.inst_opcode) rest = i::is ==>
  ?params tail.
    rest = params ++ i::tail /\ EVERY (\p. is_param_opcode p.inst_opcode) params /\
    ~is_param_opcode i.inst_opcode /\
    FILTER (\p. ~is_param_opcode p.inst_opcode) tail = is
Proof
  simp[FILTER_EQ_CONS, FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]
QED

Overload order_params =
  ``FILTER (\p. is_param_opcode p.inst_opcode)``

Overload order_body =
  ``FILTER (\p. ~is_param_opcode p.inst_opcode)``

(* The sorted frame has executed exactly the pending parameters ahead of
   the unsorted frame. The remaining ordinary instructions are identical. *)
Definition make_ssa_order_tail_def:
  make_ssa_order_tail rest sorted pending <=>
    ?params. order_params rest = pending ++ params /\
             sorted = params ++ order_body rest
End

Theorem make_ssa_order_tail_param:
  make_ssa_order_tail rest (p::sorted) pending /\ is_param_opcode p.inst_opcode ==>
  make_ssa_order_tail rest sorted (pending ++ [p])
Proof
  rw[make_ssa_order_tail_def] >> Cases_on `params` >> gvs[]
  >- (`MEM p (order_body rest)` by
        (qpat_assum `_ = order_body rest` (SUBST1_TAC o SYM) >> simp[]) >>
      fs[MEM_FILTER]) >>
  qexists_tac `t` >> simp[]
QED

Theorem make_ssa_order_tail_ordinary:
  make_ssa_order_tail rest (i::sorted) pending /\ ~is_param_opcode i.inst_opcode ==>
  ?prefix tail.
    rest = prefix ++ i::tail /\
    EVERY (\p. is_param_opcode p.inst_opcode) prefix /\
    pending = prefix ++ order_params tail /\
    make_ssa_order_tail tail sorted (order_params tail)
Proof
  rw[make_ssa_order_tail_def] >>
  `EVERY (\p. is_param_opcode p.inst_opcode) params` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM p (order_params rest)` by metis_tac[MEM_APPEND] >>
     fs[MEM_FILTER]) >>
  Cases_on `params` >> gvs[] >>
  qpat_assum `_ = order_body rest`
    (strip_assume_tac o MATCH_MP make_ssa_order_match_ordinary o SYM) >>
  qexistsl_tac [`params`, `tail`] >>
  gvs[FILTER_APPEND_DISTRIB, FILTER_EQ_ID]
QED

Theorem make_ssa_order_tail_nonempty:
  make_ssa_order_tail rest (i::sorted) pending ==> rest <> []
Proof
  Cases_on `rest` >> simp[make_ssa_order_tail_def]
QED

Theorem make_ssa_order_phi_length[local]:
  !phis. EVERY (\i. i.inst_opcode = PHI) phis ==>
    phi_prefix_length phis = LENGTH phis
Proof
  Induct >> simp[phi_prefix_length_def] >> rpt strip_tac >>
  Cases_on `phis` >> gvs[phi_prefix_length_def]
QED

Theorem make_ssa_order_enter_tail:
  EVERY bb_well_formed fn.fn_blocks /\ enters_block (ordered_fn fn) x s ==>
  enters_block fn x s /\
  ?bb.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    EVERY (\i. i.inst_opcode <> PHI) (DROP s.vs_inst_idx bb.bb_instructions) /\
    make_ssa_order_tail (DROP s.vs_inst_idx bb.bb_instructions)
      (DROP s.vs_inst_idx (make_ssa_order_block bb).bb_instructions) []
Proof
  strip_tac >>
  `enters_block fn x s` by metis_tac[make_ssa_order_enter_block] >>
  qpat_x_assum `enters_block (ordered_fn fn) x s` kall_tac >>
  simp[] >> fs[enters_block_def] >>
  rename1 `lookup_block x.vs_current_bb fn.fn_blocks = SOME source_bb` >>
  qexists_tac `source_bb` >>
  `bb_well_formed source_bb` by metis_tac[EVERY_MEM, venomExecProofsTheory.lookup_block_MEM] >>
  drule make_ssa_order_block_parts >> strip_tac >>
  `s_phi.vs_current_bb = x.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  `phi_prefix_length source_bb.bb_instructions = LENGTH phis` by
    simp[dft_phi_prefix_append, make_ssa_order_phi_length] >>
  simp[make_ssa_order_tail_def, DROP_APPEND] >>
  `LENGTH phis - (LENGTH phis + LENGTH (order_params rest)) = 0` by decide_tac >>
  simp[]
QED

Theorem make_ssa_order_drop_suc:
  DROP k xs = h::ys ==> DROP (SUC k) xs = ys
Proof
  strip_tac >> pop_assum (mp_tac o Q.AP_TERM `DROP 1:'a list -> 'a list`) >>
  simp[DROP_DROP_T, arithmeticTheory.ADD1, arithmeticTheory.ADD_COMM]
QED

Theorem make_ssa_order_pending_disjoint:
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  bb.bb_instructions = pre ++ i::rest /\ ~is_pseudo i.inst_opcode /\
  MEM p rest /\ is_param_opcode p.inst_opcode /\ MEM out p.inst_outputs ==>
  ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs
Proof
  strip_tac >>
  `id_before bb.bb_instructions i p` by
    (simp[dftSsaPreserveTheory.id_before_append] >>
     `?k. k < LENGTH rest /\ EL k rest = p` by metis_tac[MEM_EL] >>
     simp[dftScheduleOrderTheory.id_before_def] >>
     disj2_tac >> disj1_tac >> qexistsl_tac [`0`, `SUC k`] >> simp[]) >>
  metis_tac[make_ssa_order_later_param_disjoint]
QED

Overload make_ssa_param_reads =
  ``\ps s. MAP (\p. (HD p.inst_outputs,
    if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
    else case p.inst_operands of [Lit idx] => EL (w2n idx) s.vs_params | _ => 0w)) ps``

Overload make_ssa_param_provenance =
  ``\ps PG G. FOLDL (\g p. step_prov PG g p ARB) G ps``

Overload make_ssa_param_taint =
  ``\ps tn. tn with t_var := FOLDL (\tv p. tv |+ (HD p.inst_outputs,{})) tn.t_var ps``

Definition make_ssa_params_ready_def:
  make_ssa_params_ready ps s <=>
    EVERY (\p. is_param_opcode p.inst_opcode /\ inst_wf p /\
      !idx. p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
        w2n idx < LENGTH s.vs_params) ps
End

Theorem make_ssa_order_param_shape:
  is_param_opcode p.inst_opcode /\ inst_wf p ==>
  ?idx out. p.inst_operands = [Lit idx] /\ p.inst_outputs = [out]
Proof
  simp[is_param_opcode_iff] >> rpt strip_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute]
QED

Theorem make_ssa_order_step_ghost_updates:
  !ps s t G tn.
    make_ssa_params_ready ps s /\
    (!p x. MEM p ps /\ MEM x p.inst_outputs ==>
       ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs) ==>
    step_prov PG (make_ssa_param_provenance ps PG G) i
      (make_ssa_param_updates (make_ssa_param_reads ps s) t) =
      make_ssa_param_provenance ps PG (step_prov PG G i t) /\
    step_taint i (make_ssa_param_updates (make_ssa_param_reads ps s) s)
      (make_ssa_param_updates (make_ssa_param_reads ps s) t)
      (make_ssa_param_taint ps tn) =
      make_ssa_param_taint ps (step_taint i s t tn)
Proof
  Induct >- simp[] >>
  rpt gen_tac >> simp[make_ssa_params_ready_def] >> strip_tac >>
  drule_all make_ssa_order_param_shape >> strip_tac >>
  rename1 `p.inst_outputs = [out]` >>
  qabbrev_tac `v = if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                   else EL (w2n idx) s.vs_params` >>
  qabbrev_tac `gp = if p.inst_opcode = PARAM /\ w2n idx < LENGTH PG
                    then EL (w2n idx) PG else NONE` >>
  `!P r. step_prov PG P p r = set_prov P [out] gp` by
    (drule_all make_ssa_order_param_ghost >> simp[Abbr `gp`]) >>
  `~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs` by
    (qpat_assum `!p x. _ ==> ~MEM (Var x) _ /\ _`
       (qspecl_then [`p`, `out`] mp_tac) >> simp[]) >>
  qpat_x_assum `!s t G tn. _` (qspecl_then
    [`update_var out v s`, `update_var out v t`,
     `set_prov G [out] gp`, `tn with t_var := tn.t_var |+ (out,{})`] mp_tac) >>
  impl_tac
  >- (simp[make_ssa_params_ready_def, update_var_def] >> metis_tac[]) >>
  simp[make_ssa_order_ghost_update] >>
  simp[Abbr `v`, make_ssa_params_ready_def, update_var_def]
QED

Theorem make_ssa_order_drop_active[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  DROP s.vs_inst_idx bb.bb_instructions = i::rest ==>
  active_inst fn i s
Proof
  strip_tac >> simp[active_inst_def] >> qexists_tac `bb` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _`
       (mp_tac o Q.AP_TERM `LENGTH:instruction list -> num`) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  drule_then strip_assume_tac venomExecProofsTheory.lookup_block_MEM >>
  drule_then strip_assume_tac lookup_block_label >>
  qspecl_then [`s.vs_inst_idx`, `bb.bb_instructions`] mp_tac HD_DROP >>
  simp[]
QED

Theorem make_ssa_order_active_drop:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?rest. DROP s.vs_inst_idx bb.bb_instructions = i::rest
Proof
  rpt strip_tac >> drule_all active_inst_lookup_distinct >> strip_tac >>
  gvs[get_instruction_def, AllCaseEqs()] >> simp[DROP_CONS_EL]
QED

Theorem make_ssa_order_while_active[local]:
  frame_reachable_while Q vs C stk PG G tn fn i s ==> active_inst fn i s
Proof
  metis_tac[frame_reachable_while_unrestricted, scfg_frame_reachable_active]
QED

Theorem make_ssa_order_replay_param_prefix[local]:
  (!G tn fn i s. active_inst fn i s /\ is_param_opcode i.inst_opcode ==> Q G tn fn i s) ==>
  !ps s G tn i.
    ALL_DISTINCT (fn_labels fn) /\
    frame_reachable_while Q vs C stk PG G tn fn i s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    DROP s.vs_inst_idx bb.bb_instructions = ps ++ j::tail /\
    make_ssa_params_ready ps s ==>
    frame_reachable_while Q vs C stk PG (make_ssa_param_provenance ps PG G)
      (make_ssa_param_taint ps tn) fn j
      (make_ssa_param_updates (make_ssa_param_reads ps s) s with
        vs_inst_idx := s.vs_inst_idx + LENGTH ps)
Proof
  strip_tac >> Induct >- (
    simp[make_ssa_params_ready_def] >> rpt strip_tac >>
    `i = j` suffices_by (strip_tac >> gvs[]) >>
    `active_inst fn j s` by metis_tac[make_ssa_order_drop_active] >>
    metis_tac[make_ssa_order_while_active, active_inst_lookup_distinct, optionTheory.SOME_11]) >>
  rpt gen_tac >> simp[make_ssa_params_ready_def] >> strip_tac >>
  rename1 `is_param_opcode p.inst_opcode` >>
  `i = p` by
    (imp_res_tac make_ssa_order_drop_active >>
     metis_tac[make_ssa_order_while_active, active_inst_lookup_distinct, optionTheory.SOME_11]) >>
  qpat_x_assum `i = p` SUBST_ALL_TAC >>
  `?idx out. p.inst_operands = [Lit idx] /\ p.inst_outputs = [out]` by
    metis_tac[make_ssa_order_param_shape] >>
  qabbrev_tac `st = update_var out
    (if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
     else EL (w2n idx) s.vs_params) s` >>
  `step_inst 0 C p s = OK st` by simp[make_ssa_order_param_ok, Abbr `st`] >>
  `~is_terminator p.inst_opcode /\ p.inst_opcode <> INVOKE` by
    gvs[is_param_opcode_iff, is_terminator_def] >>
  `DROP (SUC s.vs_inst_idx) bb.bb_instructions = ps ++ j::tail` by
    (drule make_ssa_order_drop_suc >> simp[]) >>
  `ps ++ j::tail <> []` by simp[] >>
  Cases_on `ps ++ j::tail` >> gvs[] >>
  rename1 `DROP (SUC s.vs_inst_idx) bb.bb_instructions = i'::is` >>
  qabbrev_tac `t = st with vs_inst_idx := SUC s.vs_inst_idx` >>
  `active_inst fn i' t` by
    (irule make_ssa_order_drop_active >> simp[Abbr `t`, Abbr `st`, update_var_def] >>
     metis_tac[]) >>
  `frame_reachable_while Q vs C stk PG (step_prov PG G p st) (step_taint p s st tn) fn i' t` by
    (simp[Abbr `t`] >> irule frame_reachable_while_next >>
     simp[] >> metis_tac[make_ssa_order_while_active]) >>
  `make_ssa_params_ready ps t` by simp[make_ssa_params_ready_def, Abbr `t`, Abbr `st`, update_var_def] >>
  `step_prov PG G p st = step_prov PG G p ARB` by
    (drule_all make_ssa_order_param_ghost >> simp[]) >>
  `make_ssa_param_reads ps t = make_ssa_param_reads ps s` by
    simp[Abbr `t`, Abbr `st`, update_var_def] >>
  `make_ssa_param_updates (make_ssa_param_reads ps t) t =
    make_ssa_param_updates (make_ssa_param_reads ps s) st with
      vs_inst_idx := SUC s.vs_inst_idx` by
    (asm_rewrite_tac[] >> qunabbrev_tac `t` >>
     simp[make_ssa_order_param_updates_index]) >>
  first_x_assum (qspecl_then [`t`, `step_prov PG G p st`, `step_taint p s st tn`, `i'`] mp_tac) >>
  `step_taint p s st tn = tn with t_var := tn.t_var |+ (out,{})` by
    (drule_all make_ssa_order_param_ghost >> simp[Abbr `st`]) >>
  asm_simp_tac (srw_ss()) [] >>
  simp[Abbr `t`, venom_state_accfupds, Abbr `st`, update_var_def,
       arithmeticTheory.ADD_CLAUSES]
QED

Definition make_ssa_order_cut_def:
  make_ssa_order_cut fn s t ps <=>
    make_ssa_params_ready ps s /\
    t = make_ssa_param_updates (make_ssa_param_reads ps s) s with vs_inst_idx := t.vs_inst_idx /\
    ?bb.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      EVERY (\i. i.inst_opcode <> PHI) (DROP s.vs_inst_idx bb.bb_instructions) /\
      make_ssa_order_tail (DROP s.vs_inst_idx bb.bb_instructions)
        (DROP t.vs_inst_idx (make_ssa_order_block bb).bb_instructions) ps
End

Theorem make_ssa_order_nonpseudo[local]:
  opc <> PHI /\ ~is_param_opcode opc ==> ~is_pseudo opc
Proof
  Cases_on `opc` >> simp[is_pseudo_def, is_param_opcode_iff]
QED

Theorem make_ssa_order_cut_enter:
  wf_function fn /\ enters_block (ordered_fn fn) x s /\ active_inst (ordered_fn fn) i s ==>
  enters_block fn x s /\ make_ssa_order_cut fn s s [] /\ ?j. active_inst fn j s
Proof
  strip_tac >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  drule_all make_ssa_order_enter_tail >> strip_tac >>
  `lookup_block s.vs_current_bb (ordered_fn fn).fn_blocks = SOME (make_ssa_order_block bb)` by
    simp[lookup_block_map, makeSsaOrderTheory.make_ssa_order_block_label] >>
  `ALL_DISTINCT (fn_labels (ordered_fn fn))` by
    fs[wf_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       makeSsaOrderTheory.make_ssa_order_block_label] >>
  drule_all make_ssa_order_active_drop >> strip_tac >>
  `DROP s.vs_inst_idx bb.bb_instructions <> []` by
    metis_tac[make_ssa_order_tail_nonempty] >>
  Cases_on `DROP s.vs_inst_idx bb.bb_instructions` >> gvs[] >>
  conj_tac >- simp[make_ssa_order_cut_def, make_ssa_params_ready_def] >>
  metis_tac[make_ssa_order_drop_active]
QED

Theorem make_ssa_order_cut_control:
  make_ssa_order_cut fn s t ps ==>
  execution_frame t = execution_frame s /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_prev_bb = s.vs_prev_bb
Proof
  simp_tac pure_ss [make_ssa_order_cut_def] >> strip_tac >>
  qpat_assum `t = _` (fn th => once_rewrite_tac [th]) >>
  PURE_REWRITE_TAC[execution_frame_updates, current_runtime_fold_frame] >>
  simp[current_runtime_fold_frame]
QED

Theorem make_ssa_order_cut_sorted_location:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\ active_inst (ordered_fn fn) i t ==>
  ?bb rest.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    DROP t.vs_inst_idx (make_ssa_order_block bb).bb_instructions = i::rest
Proof
  strip_tac >> drule make_ssa_order_cut_control >> strip_tac >>
  fs[make_ssa_order_cut_def] >>
  irule make_ssa_order_active_drop >> simp[] >>
  qexists_tac `ordered_fn fn` >>
  fs[wf_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
     lookup_block_map, makeSsaOrderTheory.make_ssa_order_block_label]
QED

Theorem make_ssa_order_cut_align_while:
  (!G tn fn i s. active_inst fn i s /\ is_param_opcode i.inst_opcode ==> Q G tn fn i s) /\
  wf_function fn /\ wf_ssa fn /\
  frame_reachable_while Q vs C stk PG G tn fn j s /\
  active_inst (ordered_fn fn) i t /\ ~is_param_opcode i.inst_opcode /\
  make_ssa_order_cut fn s t ps ==>
  ?u G0 tn0 rest.
    frame_reachable_while Q vs C stk PG G0 tn0 fn i u /\
    make_ssa_order_cut fn u t rest /\
    make_ssa_param_provenance ps PG G = make_ssa_param_provenance rest PG G0 /\
    make_ssa_param_taint ps tn = make_ssa_param_taint rest tn0 /\
    (!p x. MEM p rest /\ MEM x p.inst_outputs ==>
      ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs)
Proof
  rpt strip_tac >>
  drule make_ssa_order_cut_control >> strip_tac >>
  qpat_x_assum `make_ssa_order_cut fn s t ps`
    (strip_assume_tac o REWRITE_RULE [make_ssa_order_cut_def]) >>
  `lookup_block t.vs_current_bb (ordered_fn fn).fn_blocks = SOME (make_ssa_order_block bb)` by
    simp[lookup_block_map, makeSsaOrderTheory.make_ssa_order_block_label] >>
  `ALL_DISTINCT (fn_labels (ordered_fn fn)) /\ ALL_DISTINCT (fn_labels fn)` by
    fs[wf_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       makeSsaOrderTheory.make_ssa_order_block_label] >>
  drule_all make_ssa_order_active_drop >> strip_tac >> fs[] >>
  drule_all make_ssa_order_tail_ordinary >> strip_tac >>
  `make_ssa_params_ready prefix s /\ make_ssa_params_ready (order_params tail) s` by
    fs[make_ssa_params_ready_def, EVERY_APPEND] >>
  qpat_assum `!G tn fn i s. active_inst fn i s /\ is_param_opcode i.inst_opcode ==> Q G tn fn i s`
    (mp_tac o MP (Q.INST [`C` |-> `C`, `j` |-> `i`]
      make_ssa_order_replay_param_prefix)) >>
  disch_then drule_all >> strip_tac >>
  qabbrev_tac `u = make_ssa_param_updates (make_ssa_param_reads prefix s) s with
                    vs_inst_idx := s.vs_inst_idx + LENGTH prefix` >>
  `u.vs_params = s.vs_params /\ u.vs_return_pc_token = s.vs_return_pc_token /\
    u.vs_current_bb = s.vs_current_bb` by
    (simp[Abbr `u`, current_runtime_fold_frame] >>
     mp_tac (Q.SPECL [`make_ssa_param_reads prefix s`, `s`] current_runtime_fold_frame) >>
     simp[execution_frame_def, venom_state_component_equality]) >>
  `DROP u.vs_inst_idx bb.bb_instructions = i::tail` by
    (simp[Abbr `u`] >>
     qpat_assum `DROP s.vs_inst_idx bb.bb_instructions = _`
       (mp_tac o Q.AP_TERM `DROP (LENGTH prefix)`) >>
     `LENGTH prefix - (LENGTH prefix + 1) = 0` by decide_tac >>
     simp[DROP_DROP_T, DROP_APPEND, arithmeticTheory.ADD_COMM]) >>
  qpat_x_assum `ps = prefix ++ order_params tail` SUBST_ALL_TAC >>
  qexistsl_tac [`u`, `make_ssa_param_provenance prefix PG G`,
    `make_ssa_param_taint prefix tn`, `order_params tail`] >>
  simp[make_ssa_order_cut_def, FOLDL_APPEND] >> rpt conj_tac
  >- fs[make_ssa_params_ready_def]
  >- (simp[Abbr `u`, make_ssa_order_param_updates_index, MAP_APPEND, FOLDL_APPEND] >>
      qpat_x_assum `t = make_ssa_param_updates (make_ssa_param_reads _ s) s with
                      vs_inst_idx := t.vs_inst_idx` mp_tac >>
      simp[MAP_APPEND, FOLDL_APPEND])
  >- fs[EVERY_APPEND]
  >- fs[EVERY_APPEND]
  >- fs[make_ssa_order_tail_def] >>
  rpt gen_tac >> strip_tac >>
  irule make_ssa_order_pending_disjoint >>
  conj_tac >- (irule make_ssa_order_nonpseudo >> fs[EVERY_APPEND]) >>
  qexistsl_tac [`bb`, `fn`, `p`,
    `TAKE s.vs_inst_idx bb.bb_instructions ++ prefix`, `tail`] >>
  fs[MEM_FILTER] >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  conj_tac >- (
    qpat_assum `DROP s.vs_inst_idx bb.bb_instructions = _` (fn th =>
      qspecl_then [`s.vs_inst_idx`, `bb.bb_instructions`]
        (mp_tac o REWRITE_RULE [th] o SYM) TAKE_DROP) >>
    simp_tac pure_ss [APPEND_ASSOC, APPEND] >> DISCH_THEN ACCEPT_TAC) >>
  simp[]
QED

Theorem make_ssa_order_cut_align:
  wf_function fn /\ wf_ssa fn /\
  frame_reachable vs C stk PG G tn fn j s /\
  active_inst (ordered_fn fn) i t /\ ~is_param_opcode i.inst_opcode /\
  make_ssa_order_cut fn s t ps ==>
  ?u G0 tn0 rest.
    frame_reachable vs C stk PG G0 tn0 fn i u /\
    make_ssa_order_cut fn u t rest /\
    make_ssa_param_provenance ps PG G = make_ssa_param_provenance rest PG G0 /\
    make_ssa_param_taint ps tn = make_ssa_param_taint rest tn0 /\
    (!p x. MEM p rest /\ MEM x p.inst_outputs ==>
      ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs)
Proof
  mp_tac (Q.INST [`Q` |-> `\G tn fn i s. T`] make_ssa_order_cut_align_while) >>
  simp[frame_reachable_unguarded]
QED

Theorem make_ssa_order_tail_skip_ordinary[local]:
  make_ssa_order_tail (i::tail) (i::rest) ps /\ ~is_param_opcode i.inst_opcode ==>
  make_ssa_order_tail tail rest ps
Proof
  simp[make_ssa_order_tail_def] >> rpt strip_tac >>
  `EVERY (\p. is_param_opcode p.inst_opcode) params` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM p (order_params tail)` by metis_tac[MEM_APPEND] >>
     fs[MEM_FILTER]) >>
  Cases_on `params` >> gvs[]
QED

Theorem make_ssa_order_cut_next:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\
  ~is_param_opcode i.inst_opcode /\
  active_inst (ordered_fn fn) j (t1 with vs_inst_idx := SUC t.vs_inst_idx) /\
  s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb /\
  make_ssa_params_ready ps s1 /\
  t1 = make_ssa_param_updates (make_ssa_param_reads ps s1) s1 with vs_inst_idx := t1.vs_inst_idx ==>
  make_ssa_order_cut fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) ps /\
  ?k. active_inst fn k (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  drule_all make_ssa_order_cut_sorted_location >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels (ordered_fn fn))` by
    fs[wf_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       makeSsaOrderTheory.make_ssa_order_block_label] >>
  `?tail. DROP s.vs_inst_idx bb.bb_instructions = i::tail` by
    (irule make_ssa_order_active_drop >> metis_tac[]) >>
  `make_ssa_order_tail tail rest ps /\ EVERY (\i. i.inst_opcode <> PHI) tail` by
    (fs[make_ssa_order_cut_def] >> drule_all make_ssa_order_tail_skip_ordinary >> simp[]) >>
  drule make_ssa_order_cut_control >> strip_tac >>
  `lookup_block (t1 with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
     (ordered_fn fn).fn_blocks = SOME (make_ssa_order_block bb)` by
    simp[lookup_block_map, makeSsaOrderTheory.make_ssa_order_block_label] >>
  `?rest'. DROP (SUC t.vs_inst_idx) (make_ssa_order_block bb).bb_instructions = j::rest'` by
    (drule_all make_ssa_order_active_drop >> simp[]) >>
  `DROP (SUC s.vs_inst_idx) bb.bb_instructions = tail /\
    DROP (SUC t.vs_inst_idx) (make_ssa_order_block bb).bb_instructions = rest` by
    metis_tac[make_ssa_order_drop_suc] >>
  `tail <> []` by metis_tac[make_ssa_order_tail_nonempty] >>
  `make_ssa_params_ready ps (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
    fs[make_ssa_params_ready_def] >>
  conj_tac
  >- (simp[make_ssa_order_cut_def, make_ssa_order_param_updates_index] >>
      qpat_assum `t1 = _ with vs_inst_idx := t1.vs_inst_idx`
        (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  Cases_on `tail` >> gvs[] >>
  qexists_tac `h` >>
  irule make_ssa_order_drop_active >> simp[] >> metis_tac[]
QED

Theorem make_ssa_order_cut_last:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\ active_inst fn i s /\
  is_terminator i.inst_opcode ==> ps = [] /\ t = s with vs_inst_idx := t.vs_inst_idx
Proof
  strip_tac >> fs[make_ssa_order_cut_def] >>
  `bb_well_formed bb /\ ALL_DISTINCT (fn_labels fn)` by
    metis_tac[wf_function_def, venomExecProofsTheory.lookup_block_MEM] >>
  drule_all make_ssa_order_active_drop >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = i` by
    (drule_all active_inst_lookup_distinct >> simp[get_instruction_def, AllCaseEqs()]) >>
  `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by
    metis_tac[bb_well_formed_def] >>
  `rest = []` by
    (`SUC s.vs_inst_idx = LENGTH bb.bb_instructions` by decide_tac >>
     drule make_ssa_order_drop_suc >> simp[]) >>
  `~is_param_opcode i.inst_opcode` by
    (CCONTR_TAC >> fs[is_param_opcode_iff] >> gvs[is_terminator_def]) >>
  gvs[make_ssa_order_tail_def]
QED

Theorem make_ssa_order_cut_param_step:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst (ordered_fn fn) i t /\ is_param_opcode i.inst_opcode /\ inst_wf i /\
  step_inst fuel C' i t = OK t1 ==>
  make_ssa_order_cut fn s (t1 with vs_inst_idx := SUC t.vs_inst_idx) (ps ++ [i]) /\
  step_prov PG (make_ssa_param_provenance ps PG G) i t1 =
    make_ssa_param_provenance (ps ++ [i]) PG G /\
  step_taint i t t1 (make_ssa_param_taint ps tn) = make_ssa_param_taint (ps ++ [i]) tn
Proof
  strip_tac >>
  drule_all make_ssa_order_cut_sorted_location >> strip_tac >>
  drule make_ssa_order_cut_control >> strip_tac >>
  `?idx out. i.inst_operands = [Lit idx] /\ i.inst_outputs = [out] /\
    (i.inst_opcode <> RETPC_PARAM ==> w2n idx < LENGTH t.vs_params) /\
    t1 = update_var out (if i.inst_opcode = RETPC_PARAM then t.vs_return_pc_token
                          else EL (w2n idx) t.vs_params) t` by
    (mp_tac (Q.INST [`s` |-> `t`, `t` |-> `t1`, `C` |-> `C'`]
       make_ssa_order_param_ok) >> simp[]) >>
  `t.vs_params = s.vs_params /\ t.vs_return_pc_token = s.vs_return_pc_token` by
    fs[execution_frame_def, venom_state_component_equality] >>
  qabbrev_tac `v = if i.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                   else EL (w2n idx) s.vs_params` >>
  `t1 = update_var out v t` by simp[Abbr `v`] >>
  `make_ssa_params_ready (ps ++ [i]) s` by
    fs[make_ssa_order_cut_def, make_ssa_params_ready_def, EVERY_APPEND] >>
  `make_ssa_order_tail (DROP s.vs_inst_idx bb.bb_instructions) rest (ps ++ [i])` by
    (fs[make_ssa_order_cut_def] >> drule_all make_ssa_order_tail_param >> simp[]) >>
  `DROP (SUC t.vs_inst_idx) (make_ssa_order_block bb).bb_instructions = rest` by
    metis_tac[make_ssa_order_drop_suc] >>
  drule_all make_ssa_order_param_ghost >> strip_tac >>
  simp[FOLDL_APPEND] >>
  fs[make_ssa_order_cut_def] >>
  simp[make_ssa_order_cut_def, MAP_APPEND, FOLDL_APPEND, GSYM (Abbr `v`)] >>
  qpat_assum `t = _ with vs_inst_idx := t.vs_inst_idx`
    (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[update_var_def, venom_state_accfupds, combinTheory.o_DEF]
QED

Theorem make_ssa_order_param_updates_pc[local]:
  !ps s. (make_ssa_param_updates ps s).vs_inst_idx = s.vs_inst_idx
Proof
  Induct >> simp[] >> rpt gen_tac >> PairCases_on `h` >>
  simp[update_var_def]
QED

Theorem make_ssa_order_reads_disjoint[local]:
  make_ssa_params_ready ps s /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==>
    ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs) ==>
  !x v. MEM (x,v) (make_ssa_param_reads ps s) ==>
     ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs
Proof
  fs[MEM_MAP, make_ssa_params_ready_def, EVERY_MEM] >>
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  rename1 `MEM p ps` >>
  `?idx out. p.inst_operands = [Lit idx] /\ p.inst_outputs = [out]` by
    metis_tac[make_ssa_order_param_shape] >>
  gvs[] >> metis_tac[MEM]
QED

Theorem make_ssa_order_frame_idx[local]:
  exec_result_map execution_frame (result_idx_zero r) =
  exec_result_map execution_frame r
Proof
  Cases_on `r` >> simp[result_idx_zero_def, exec_result_map_def]
QED

Theorem make_ssa_order_cut_step_frame:
  make_ssa_order_cut fn s t ps /\ i.inst_opcode <> INVOKE /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==>
    ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs) ==>
  exec_result_map execution_frame (step_inst fuel C' i t) =
  exec_result_map execution_frame (step_inst fuel C i s)
Proof
  strip_tac >>
  qabbrev_tac `s0 = make_ssa_param_updates (make_ssa_param_reads ps s) s` >>
  `make_ssa_params_ready ps s /\ t = s0 with vs_inst_idx := t.vs_inst_idx` by
    fs[make_ssa_order_cut_def, Abbr `s0`] >>
  `!x v. MEM (x,v) (make_ssa_param_reads ps s) ==>
     ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs` by
    metis_tac[make_ssa_order_reads_disjoint] >>
  qpat_assum `t = _ with vs_inst_idx := t.vs_inst_idx`
    (fn th => ONCE_REWRITE_TAC [th]) >>
  `result_idx_zero (step_inst fuel C' i (s0 with vs_inst_idx := t.vs_inst_idx)) =
    result_idx_zero (step_inst fuel C' i s0)` by simp[step_inst_idx_zero] >>
  `exec_result_map execution_frame
     (step_inst fuel C' i (s0 with vs_inst_idx := t.vs_inst_idx)) =
    exec_result_map execution_frame (step_inst fuel C' i s0)` by
    (qpat_x_assum `result_idx_zero _ = _`
       (mp_tac o Q.AP_TERM `exec_result_map execution_frame`) >>
     simp[make_ssa_order_frame_idx]) >>
  pop_assum SUBST1_TAC >>
  `step_inst fuel C' i s0 = step_inst fuel C i s0` by simp[step_inst_non_invoke] >>
  simp[] >>
  mp_tac (Q.SPECL [`make_ssa_param_reads ps s`, `s`] make_ssa_order_step_param_updates) >>
  simp[GSYM (Abbr `s0`)] >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then SUBST1_TAC >>
  Cases_on `step_inst fuel C i s` >>
  simp[map_result_state_def, exec_result_map_def, current_runtime_fold_frame]
QED

Theorem make_ssa_order_cut_ordinary_step:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\
  ~is_param_opcode i.inst_opcode /\ ~is_terminator i.inst_opcode /\
  i.inst_opcode <> INVOKE /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==>
    ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs) /\
  step_inst fuel C' i t = OK t1 /\
  active_inst (ordered_fn fn) j (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?s1 k.
    step_inst fuel C i s = OK s1 /\
    active_inst fn k (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    make_ssa_order_cut fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx) ps /\
    step_prov PG (make_ssa_param_provenance ps PG G) i t1 =
      make_ssa_param_provenance ps PG (step_prov PG G i s1) /\
    step_taint i t t1 (make_ssa_param_taint ps tn) =
      make_ssa_param_taint ps (step_taint i s s1 tn)
Proof
  strip_tac >>
  qabbrev_tac `s0 = make_ssa_param_updates (make_ssa_param_reads ps s) s` >>
  `make_ssa_params_ready ps s /\ t = s0 with vs_inst_idx := t.vs_inst_idx` by
    fs[make_ssa_order_cut_def, Abbr `s0`] >>
  `s0.vs_inst_idx = s.vs_inst_idx` by simp[Abbr `s0`, make_ssa_order_param_updates_pc] >>
  `t with vs_inst_idx := s.vs_inst_idx = s0` by
    (qpat_assum `t = s0 with vs_inst_idx := t.vs_inst_idx`
      (fn th => ONCE_REWRITE_TAC [th]) >> simp[venom_state_component_equality]) >>
  `step_inst fuel C i s0 = OK (t1 with vs_inst_idx := s.vs_inst_idx)` by
    (drule_all dft_step_ok_idx >>
     disch_then (qspec_then `s.vs_inst_idx` mp_tac) >> simp[step_inst_non_invoke]) >>
  `!x v. MEM (x,v) (make_ssa_param_reads ps s) ==>
     ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs` by
    metis_tac[make_ssa_order_reads_disjoint] >>
  `?s1. step_inst fuel C i s = OK s1 /\
        t1 with vs_inst_idx := s.vs_inst_idx =
          make_ssa_param_updates (make_ssa_param_reads ps s) s1` by
    (mp_tac (Q.SPECL [`make_ssa_param_reads ps s`, `s`,
        `t1 with vs_inst_idx := s.vs_inst_idx`] make_ssa_order_step_param_updates_ok) >>
     simp[GSYM (Abbr `s0`)] >> metis_tac[]) >>
  `s1.vs_params = s.vs_params /\ s1.vs_return_pc_token = s.vs_return_pc_token /\
    s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb` by
    (qspecl_then [`i`, `s`, `s1`] mp_tac step_inst_base_preserves_all >>
     qspecl_then [`i`, `t`, `t1`] mp_tac step_inst_base_preserves_all >>
     gvs[step_inst_non_invoke] >> metis_tac[]) >>
  `t1 = make_ssa_param_updates (make_ssa_param_reads ps s1) s1 with vs_inst_idx := t1.vs_inst_idx` by
    (qpat_assum `t1 with vs_inst_idx := s.vs_inst_idx = _`
       (mp_tac o Q.AP_TERM `\z:venom_state. z with vs_inst_idx := t1.vs_inst_idx`) >>
     simp[]) >>
  `make_ssa_params_ready ps s1` by fs[make_ssa_params_ready_def] >>
  drule_all make_ssa_order_cut_next >> strip_tac >>
  qexistsl_tac [`s1`, `k`] >> simp[] >>
  `scfg_data_agree s0 t /\
    scfg_data_agree (make_ssa_param_updates (make_ssa_param_reads ps s) s1) t1` by
    (PURE_REWRITE_TAC[scfg_data_agree_def] >>
     qpat_assum `t = s0 with vs_inst_idx := t.vs_inst_idx`
       (fn th => ONCE_REWRITE_TAC [th]) >>
     qpat_assum `t1 = _ with vs_inst_idx := t1.vs_inst_idx`
       (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  mp_tac (Q.SPECL [`ps`, `s`, `s1`, `G`, `tn`] make_ssa_order_step_ghost_updates) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  strip_tac >>
  metis_tac[scfg_data_agree_step_prov, scfg_data_agree_step_taint]
QED
