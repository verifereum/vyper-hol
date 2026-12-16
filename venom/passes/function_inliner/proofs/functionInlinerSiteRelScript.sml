Theory functionInlinerSiteRel
Ancestors
  o1LowerDloadOccurrence o1LowerDloadRelocationKernel o1LowerDloadShared
  unitShapeDefs venomExecSemantics venomInst venomState finite_map pred_set words list

Datatype:
  inl_frame =
    <| if_fn : ir_function;
       if_state : venom_state;
       if_owner : num;
       if_var : string -> string;
       if_alloca_id : num -> num;
       if_occ : (string, num # num) fmap;
       if_prov : (string, num # num) fmap;
       if_tvar : (string, num set) fmap |>
End

Definition inl_value_agree_def:
  inl_value_agree sites (dyn : (num # num) |-> num) h g mask (x:bytes32) y <=>
    case h of
      SOME id => ld_value_agree sites (SOME id) mask x y
    | NONE =>
        case g of
          NONE => word_agree_except mask x y
        | SOME (b,z) =>
            z = 0 \/
            ?c. FLOOKUP dyn (b,z) = SOME c /\ y = x + n2w c - n2w b
End

Definition inl_value_agree_bounded_def:
  inl_value_agree_bounded sites dyn bound h g mask x y <=>
    inl_value_agree sites dyn h g mask x y /\
    !b. h = NONE /\ g = SOME (b,0) ==>
        ?c. c <= bound /\ y = x + n2w c - n2w b
End

Theorem inl_value_agree_bounded_imp:
  inl_value_agree_bounded sites dyn bound h g mask x y ==>
  inl_value_agree sites dyn h g mask x y
Proof
  simp[inl_value_agree_bounded_def]
QED

Definition inl_vars_agree_def:
  inl_vars_agree sites dyn f t <=>
    !v x. lookup_var v f.if_state = SOME x /\ ~retpc_var f.if_fn v ==>
      ?y. lookup_var (f.if_var v) t = SOME y /\
          inl_value_agree_bounded sites dyn (w2n t.vs_fmp)
            (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
            (op_taint (entry_taint with t_var := f.if_tvar) (Var v)) x y
End

Definition inl_paid_allocas_def:
  inl_paid_allocas frames =
    {id | ?f aid. MEM f frames /\ aid IN FDOM f.if_state.vs_allocas /\
                  id = f.if_alloca_id aid}
End

Theorem inl_paid_allocas_cons:
  inl_paid_allocas (f::fs) =
    IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) UNION inl_paid_allocas fs
Proof
  simp[EXTENSION, inl_paid_allocas_def, IN_IMAGE] >> metis_tac[]
QED

Definition inl_frontier_def:
  inl_frontier frames (s:venom_state) (t:venom_state) <=>
    s.vs_alloca_next +
      SIGMA (\id. SND (t.vs_allocas ' id))
        (FDOM t.vs_allocas DIFF inl_paid_allocas frames) <= t.vs_alloca_next
End

Definition inl_site_memory_agree_def:
  inl_site_memory_agree sites dyn lo mask sm tm <=>
    ld_memory_agree sites lo mask sm tm /\
    !b c z j. FLOOKUP dyn (b,z) = SOME c /\ j < z /\ b+j NOTIN mask ==>
      read_byte (b+j) sm = read_byte (c+j) tm
End

(* The current source frame is first. A clone shares its target frame
   with the suspended source caller. *)
Definition inl_R_def:
  inl_R lo D tn sites dyn clone_ids frames t <=>
    (?f fs. frames = f::fs /\ LENGTH fs <= 1) /\
    let s = (HD frames).if_state in
    EVERY (\f. inl_vars_agree sites dyn f t /\
      (!aid b z. FLOOKUP f.if_state.vs_allocas aid = SOME (b,z) ==>
        ?c. FLOOKUP sites (f.if_owner,aid) = SOME (b,c,z) /\
            FLOOKUP t.vs_allocas (f.if_alloca_id aid) = SOME (c,z))) frames /\
    FDOM t.vs_allocas DIFF inl_paid_allocas frames SUBSET clone_ids /\
    inl_frontier frames s t /\
    w2n s.vs_fmp <= w2n t.vs_fmp /\
    s.vs_initial_fmp = t.vs_initial_fmp /\
    s.vs_call_ctx = t.vs_call_ctx /\
    s.vs_tx_ctx = t.vs_tx_ctx /\
    s.vs_block_ctx = t.vs_block_ctx /\
    s.vs_data_section = t.vs_data_section /\
    s.vs_labels = t.vs_labels /\
    s.vs_code = t.vs_code /\
    s.vs_prev_hashes = t.vs_prev_hashes /\
    s.vs_halted = t.vs_halted /\
    s.vs_returndata = t.vs_returndata /\
    inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address tn s t
End

Theorem inl_R_vars_labels:
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels
Proof
  simp[inl_R_def, LET_THM]
QED

Theorem inl_R_var_taint:
  inl_R lo D (tn with t_var := tv) sites dyn clone_ids frames t <=>
  inl_R lo D tn sites dyn clone_ids frames t
Proof
  `!addr s. ld_shared_agree D addr (tn with t_var := tv) s t <=>
             ld_shared_agree D addr tn s t` by simp[ld_shared_agree_def] >>
  simp[inl_R_def, LET_THM]
QED

Theorem inl_R_clear_var_taint:
  inl_R lo D tn sites dyn clone_ids frames t ==>
  inl_R lo D (tn with t_var := FEMPTY) sites dyn clone_ids frames t
Proof
  simp[inl_R_var_taint]
QED

Theorem inl_R_initial:
  f.if_state.vs_vars = FEMPTY /\ f.if_state.vs_allocas = FEMPTY ==>
  inl_R lo D tn FEMPTY FEMPTY clone_ids [f] f.if_state
Proof
  simp[inl_R_def, inl_frontier_def, inl_vars_agree_def, lookup_var_def,
       inl_site_memory_agree_def, ld_memory_agree_def, ld_shared_agree_refl,
       SUM_IMAGE_EMPTY]
QED

Definition inl_scratch_pop_frame_def:
  inl_scratch_pop_frame discarded b f =
    f with <|
      if_state := f.if_state with
        <|vs_fmp := b; vs_vars := DRESTRICT f.if_state.vs_vars (COMPL discarded)|>;
      if_occ := DRESTRICT f.if_occ (COMPL discarded);
      if_prov := DRESTRICT f.if_prov (COMPL discarded);
      if_tvar := DRESTRICT f.if_tvar (COMPL discarded)
    |>
End

Definition inl_scratch_live_values_def:
  inl_scratch_live_values discarded saved dyn f t c <=>
  !v x b z. v NOTIN discarded /\ ~retpc_var f.if_fn v /\
    lookup_var v f.if_state = SOME x /\ FLOOKUP f.if_occ v = NONE /\
    FLOOKUP f.if_prov v = SOME (b,z) ==>
    if z = 0 then
      ?d. d <= w2n c /\
          lookup_var (f.if_var v) t = SOME (x + n2w d - n2w b)
    else FLOOKUP saved (b,z) = FLOOKUP dyn (b,z)
End

Theorem inl_scratch_pop_frame_vars[local]:
  inl_vars_agree sites dyn f t /\
  inl_scratch_live_values discarded saved dyn f t c ==>
  inl_vars_agree sites saved (inl_scratch_pop_frame discarded old f)
    (t with vs_fmp := c)
Proof
  simp[inl_scratch_pop_frame_def, inl_vars_agree_def, lookup_var_def,
       FLOOKUP_DRESTRICT, ptrDisciplineTheory.op_taint_def, inl_scratch_live_values_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `!v x. FLOOKUP _ v = SOME x /\ _ ==> _`
    (drule_all_then strip_assume_tac) >>
  Cases_on `FLOOKUP f.if_occ v` >> Cases_on `FLOOKUP f.if_prov v` >>
  gvs[inl_value_agree_bounded_def, inl_value_agree_def] >>
  rename1 `FLOOKUP f.if_prov v = SOME span` >> PairCases_on `span` >>
  first_x_assum (drule_all_then mp_tac) >>
  Cases_on `span1 = 0` >> gvs[] >> metis_tac[]
QED

Theorem inl_R_scratch_restore_step:
  inl_R lo D tn sites dyn ids (f::fs) t /\ saved SUBMAP dyn /\
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\ i.inst_outputs = [] /\
  j.inst_opcode = SETFMP /\ j.inst_operands = [Var (f.if_var v)] /\
  j.inst_outputs = [] /\
  lookup_var v f.if_state = SOME b /\ lookup_var (f.if_var v) t = SOME c /\
  w2n b <= w2n c /\
  inl_scratch_live_values discarded saved dyn f t c /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g t c) fs ==>
  step_inst_base i f.if_state = OK (f.if_state with vs_fmp := b) /\
  step_inst_base j t = OK (t with vs_fmp := c) /\
  inl_R lo D tn sites saved ids (inl_scratch_pop_frame discarded b f::fs)
    (t with vs_fmp := c)
Proof
  strip_tac >>
  conj_tac >- simp[step_inst_base_opcode_eqs, eval_operand_def] >>
  conj_tac >- simp[step_inst_base_opcode_eqs, eval_operand_def] >>
  `inl_vars_agree sites dyn f t /\ EVERY (\g. inl_vars_agree sites dyn g t) fs`
    by fs[inl_R_def, LET_THM, EVERY_MEM] >>
  `inl_vars_agree sites saved (inl_scratch_pop_frame discarded b f)
      (t with vs_fmp := c)` by metis_tac[inl_scratch_pop_frame_vars] >>
  `EVERY (\g. inl_vars_agree sites saved g (t with vs_fmp := c)) fs` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     `inl_vars_agree sites saved (inl_scratch_pop_frame {} g.if_state.vs_fmp g)
         (t with vs_fmp := c)` suffices_by
       simp[inl_scratch_pop_frame_def, DRESTRICT_UNIV,
            fetch "-" "inl_frame_component_equality", venom_state_component_equality] >>
     metis_tac[inl_scratch_pop_frame_vars]) >>
  `inl_paid_allocas (inl_scratch_pop_frame discarded b f::fs) =
   inl_paid_allocas (f::fs)` by simp[inl_paid_allocas_cons, inl_scratch_pop_frame_def] >>
  fs[inl_R_def, LET_THM, inl_frontier_def, inl_scratch_pop_frame_def, EVERY_MEM,
     ld_shared_agree_def, inl_site_memory_agree_def, SUBMAP_FLOOKUP_EQN] >>
  metis_tac[]
QED
