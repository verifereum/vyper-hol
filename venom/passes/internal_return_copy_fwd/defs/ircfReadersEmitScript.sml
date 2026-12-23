Theory ircfReadersEmit
Ancestors
  icfAliasPositionsEmit icfAliasesEmit internalReturnCopyFwdDefs
  invokeCopyFwdCommonDefs venomInst sorting list pair arithmetic

(* These definitions repeat ircf_is_ret_buf_source and ircf_try_forward
   for emission only. *)

Definition ircf_is_ret_buf_source_list_def:
  ircf_is_ret_buf_source_list (ctx : icf_ctx)
                          (bb_insts : instruction list)
                          (src_root : string)
                          (copy_inst_id : num)
                          (copy_idx : num) =
    case icf_collect_aliases_list ctx.icf_multi_defined ctx.icf_dfg src_root of
      NONE => F
    | SOME aliases =>
    let use_positions = icf_alias_use_positions_list ctx.icf_dfg aliases in
    let copy_seen = EXISTS (\(v, inst, (pos : num)).
      inst.inst_opcode = MCOPY /\ pos = 1 /\
      inst.inst_id = copy_inst_id) use_positions in
    let invoke_sites = FILTER (\(v, inst, (pos : num)).
      ~icf_is_assign_output_use inst pos /\
      ~(inst.inst_opcode = MCOPY /\ pos = 1 /\
        inst.inst_id = copy_inst_id) /\
      inst.inst_opcode = INVOKE /\ pos = 1)
      use_positions in
    let other_uses = FILTER (\(v, inst, (pos : num)).
      ~icf_is_assign_output_use inst pos /\
      ~(inst.inst_opcode = MCOPY /\ pos = 1 /\
        inst.inst_id = copy_inst_id) /\
      ~(inst.inst_opcode = INVOKE /\ pos = 1))
      use_positions in
    if other_uses <> [] then F
    else if ~copy_seen then F
    else if LENGTH invoke_sites <> 1 then F
    else
      let (_, inv_inst, _) = HD invoke_sites in
      case findi (\el. el.inst_id = inv_inst.inst_id) bb_insts of
        NONE => F
      | SOME inv_idx =>
          if inv_idx >= copy_idx then F
          else icf_invoke_has_ret_buf ctx.icf_fn_meta ctx.icf_functions inv_inst
End

Definition ircf_try_forward_list_def:
  ircf_try_forward_list (ctx : icf_ctx) (bb : basic_block) (copy_idx : num) =
    let insts = bb.bb_instructions in
    if copy_idx >= LENGTH insts then NONE else
    let copy_inst = EL copy_idx insts in
    if copy_inst.inst_opcode <> MCOPY then NONE else
    case copy_inst.inst_operands of
      [Var dst; Var src; Lit size_val] =>
             (case (icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} dst,
                    icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} src) of
                (SOME dst_root, SOME src_root) =>
             if dst_root = src_root then NONE else
             (case (dfg_get_def ctx.icf_dfg dst_root,
                    dfg_get_def ctx.icf_dfg src_root) of
                (SOME dst_inst, SOME src_inst) =>
                  if ~icf_is_alloca dst_inst \/
                     ~icf_is_alloca src_inst then NONE
                  else if ~icf_matches_alloca_size dst_inst size_val \/
                          ~icf_matches_alloca_size src_inst size_val
                  then NONE
                  else if ~ircf_is_ret_buf_source_list ctx insts src_root
                            copy_inst.inst_id copy_idx
                  then NONE
                  else
                  (case icf_collect_aliases_list ctx.icf_multi_defined ctx.icf_dfg
                          dst_root of
                     NONE => NONE
                   | SOME dst_aliases =>
                  let use_positions =
                    icf_alias_use_positions_list ctx.icf_dfg dst_aliases in
                  let rewrite_uses = FILTER (\(v, inst, (pos : num)).
                    ~icf_is_assign_output_use inst pos /\
                    ~(inst.inst_opcode = MCOPY /\ pos = 0 /\
                      inst.inst_id = copy_inst.inst_id))
                    use_positions in
                  if EXISTS (\(v, inst, (pos : num)). inst.inst_opcode = PHI)
                     rewrite_uses then NONE
                  else
                  let rewrite_insts = MAP (\(v, inst, pos). inst) rewrite_uses in
                  let rewrite_idxs = MAP (\inst.
                    findi (\el. el.inst_id = inst.inst_id) insts) rewrite_insts in
                  if EXISTS (\idx. idx = NONE) rewrite_idxs then NONE
                  else
                  let actual_idxs = MAP THE rewrite_idxs in
                  if EXISTS (\idx. idx <= copy_idx) actual_idxs then NONE
                  else
                  if EXISTS (\(v, inst, pos). ~is_mem_addr_position inst pos)
                     rewrite_uses then NONE
                  else
                  if actual_idxs <> [] then
                    let last_use_idx = FOLDL MAX 0 actual_idxs in
                    let src_loc = bp_get_read_location ctx.icf_dfg ctx.icf_bp
                                    copy_inst AddrSp_Memory in
                    if src_loc.ml_size <> SOME 0 then
                      if EXISTS (\i.
                        let idx = copy_idx + 1 + i in
                        if idx >= LENGTH insts then F
                        else
                          let inst = EL idx insts in
                          if inst.inst_opcode = INVOKE then
                            ircf_invoke_may_clobber ctx inst src_loc
                          else if Eff_MEMORY NOTIN
                                  write_effects inst.inst_opcode then F
                          else
                            let wloc = bp_get_write_location ctx.icf_dfg ctx.icf_bp
                                         inst AddrSp_Memory in
                            ma_may_alias ctx.icf_aliases src_loc wloc)
                        (COUNT_LIST (last_use_idx - copy_idx - 1))
                      then NONE
                      else
                      let replace_set = set dst_aliases in
                      SOME (MAPi (\i inst.
                        if i = copy_idx then mk_nop_inst inst
                        else if MEM inst.inst_id
                                    (MAP (\ri. ri.inst_id) rewrite_insts)
                        then inst with inst_operands :=
                          MAP (\op. case op of
                                 Var v => if v IN replace_set
                                          then Var src_root else op
                               | _ => op)
                            inst.inst_operands
                        else inst) insts)
                    else NONE
                  else
                    SOME (MAPi (\i inst.
                      if i = copy_idx then mk_nop_inst inst
                      else inst) insts))
              | _ => NONE)
              | _ => NONE)
    | _ => NONE
End

Triviality perm_exists:
  PERM l r ==> !p. EXISTS p l = EXISTS p r
Proof
  simp[EXISTS_MEM] >> metis_tac[PERM_MEM_EQ]
QED

Triviality perm_empty:
  PERM l r ==> (l = [] <=> r = [])
Proof
  metis_tac[PERM_NIL]
QED

Triviality perm_singleton_length:
  PERM l r /\ LENGTH r = 1 ==> l = r
Proof
  Cases_on `r` >> simp[] >> rw[] >> metis_tac[PERM_SYM, PERM_SING]
QED

Theorem ircf_is_ret_buf_source_list_equation:
  ircf_is_ret_buf_source ctx insts root copy_id copy_idx =
  ircf_is_ret_buf_source_list ctx insts root copy_id copy_idx
Proof
  simp[ircf_is_ret_buf_source_def, ircf_is_ret_buf_source_list_def,
       icf_collect_aliases_list_equation] >>
  Cases_on `icf_collect_aliases_list ctx.icf_multi_defined ctx.icf_dfg root`
  >> simp[] >>
  rename1 `icf_collect_aliases_list _ _ _ = SOME aliases` >>
  drule icf_collect_aliases_positions_list_perm >> strip_tac >>
  qabbrev_tac `left = icf_alias_use_positions ctx.icf_dfg (set aliases)` >>
  qabbrev_tac `right = icf_alias_use_positions_list ctx.icf_dfg aliases` >>
  `!p. PERM (FILTER p left) (FILTER p right)` by metis_tac[PERM_FILTER] >>
  `!p. (FILTER p left = [] <=> FILTER p right = [])` by
    metis_tac[perm_empty] >>
  `!p. LENGTH (FILTER p left) = LENGTH (FILTER p right)` by
    metis_tac[PERM_LENGTH] >>
  `!p. LENGTH (FILTER p right) = 1 ==> FILTER p left = FILTER p right` by
    metis_tac[perm_singleton_length] >>
  drule perm_exists >> strip_tac >>
  simp[] >> rw[EQ_IMP_THM] >>
  qpat_x_assum `!p. LENGTH (FILTER p right) = 1 ==> _`
    (fn th => qpat_x_assum `LENGTH (FILTER _ right) = 1`
      (assume_tac o MATCH_MP th)) >>
  fs[]
QED

Triviality perm_foldl_max:
  !l r. PERM l r ==> !acc. FOLDL MAX acc l = FOLDL MAX acc r
Proof
  ho_match_mp_tac PERM_IND >> simp[] >> rpt strip_tac >>
  fs[AC MAX_ASSOC MAX_COMM] >> metis_tac[]
QED

Theorem ircf_try_forward_list_equation:
  ircf_try_forward ctx bb copy_idx = ircf_try_forward_list ctx bb copy_idx
Proof
  simp[ircf_try_forward_def, ircf_try_forward_list_def,
       ircf_is_ret_buf_source_list_equation, icf_collect_aliases_list_equation] >>
  IF_CASES_TAC >> simp[] >>
  qabbrev_tac `copy_inst = EL copy_idx bb.bb_instructions` >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `copy_inst.inst_operands` >> simp[] >>
  rename1 `copy_inst.inst_operands = dst_op::rest` >>
  Cases_on `dst_op` >> simp[] >>
  Cases_on `rest` >> simp[] >>
  rename1 `copy_inst.inst_operands = _::src_op::rest` >>
  Cases_on `src_op` >> simp[] >>
  Cases_on `rest` >> simp[] >>
  rename1 `copy_inst.inst_operands = _::_::sz_op::rest` >>
  Cases_on `rest` >> simp[] >>
  Cases_on `sz_op` >> simp[] >>
  rename1 `copy_inst.inst_operands = [Var dst; Var src; Lit sz]` >>
  Cases_on `icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} dst` >> simp[] >>
  rename1 `icf_assign_root _ _ _ dst = SOME dst_root` >>
  Cases_on `icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} src` >> simp[] >>
  rename1 `icf_assign_root _ _ _ src = SOME src_root` >>
  Cases_on `dst_root = src_root` >> simp[] >>
  Cases_on `dfg_get_def ctx.icf_dfg dst_root` >> simp[] >>
  Cases_on `dfg_get_def ctx.icf_dfg src_root` >> simp[] >>
  Cases_on `icf_collect_aliases_list ctx.icf_multi_defined ctx.icf_dfg dst_root` >>
  simp[] >>
  rename1 `icf_collect_aliases_list _ _ _ = SOME aliases` >>
  drule icf_collect_aliases_positions_list_perm >> strip_tac >>
  qabbrev_tac `left = icf_alias_use_positions ctx.icf_dfg (set aliases)` >>
  qabbrev_tac `right = icf_alias_use_positions_list ctx.icf_dfg aliases` >>
  `!p. PERM (FILTER p left) (FILTER p right)` by metis_tac[PERM_FILTER] >>
  qmatch_goalsub_abbrev_tac `EXISTS _ (uses_l : (string # instruction # num) list)` >>
  rename1 `Abbrev (uses_l = FILTER keep left)` >>
  qabbrev_tac `uses_r = FILTER keep right` >>
  `PERM uses_l uses_r` by simp[Abbr `uses_l`, Abbr `uses_r`] >>
  `!p. EXISTS p uses_l = EXISTS p uses_r` by metis_tac[perm_exists] >>
  `uses_l = [] <=> uses_r = []` by metis_tac[perm_empty] >>
  `!f. FOLDL MAX 0 (MAP f uses_l) = FOLDL MAX 0 (MAP f uses_r)` by
    metis_tac[PERM_MAP, perm_foldl_max] >>
  `!j. MEM j uses_l = MEM j uses_r` by metis_tac[PERM_MEM_EQ] >>
  simp[MAP_MAP_o, combinTheory.o_DEF, EXISTS_MAP, MEM_MAP]
QED
