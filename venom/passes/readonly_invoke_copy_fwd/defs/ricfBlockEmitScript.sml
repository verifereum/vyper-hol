Theory ricfBlockEmit
Ancestors
  icfAliasPositionsEmit icfAliasesEmit readonlyInvokeCopyFwdDefs
  copyForwardingBlockDefs invokeCopyFwdCommonDefs dfgDefs
  list option sorting pair

(* These definitions repeat ricf_try_forward and ricf_pass_block for emission only. *)

Definition ricf_try_forward_list_def:
  ricf_try_forward_list rule (ctx : icf_ctx) (fn : ir_function) (bb : basic_block)
                   (copy_idx : num) =
    let insts = bb.bb_instructions in
    if copy_idx >= LENGTH insts then SOME NONE else
    let copy_inst = EL copy_idx insts in
    if copy_inst.inst_opcode <> MCOPY then SOME NONE else
    case copy_inst.inst_operands of
      [Var dst; src_op; size_op] =>
        (case OPTION_BIND
                (icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} dst)
                (\root. OPTION_MAP (\inst. (root, inst))
                                    (dfg_get_def ctx.icf_dfg root)) of
           NONE => SOME NONE
         | SOME (root, root_inst) =>
             if root_inst.inst_opcode <> ALLOCA then SOME NONE
             else
             case icf_collect_aliases_list ctx.icf_multi_defined ctx.icf_dfg root of
               NONE => SOME NONE
             | SOME aliases =>
             let use_positions = icf_alias_use_positions_list ctx.icf_dfg aliases in
             let rewrite_sites_opt =
               FOLDL (\acc (v, inst, (pos : num)).
                 case acc of
                   NONE => NONE
                 | SOME sites =>
                     if icf_is_assign_output_use inst pos then SOME sites
                     else if inst.inst_opcode = MCOPY /\ pos = 0 then
                       if inst.inst_id = copy_inst.inst_id then SOME sites
                       else NONE
                     else if inst.inst_opcode = INVOKE /\
                             icf_is_readonly_user_op ctx.icf_functions ctx.icf_rma inst pos
                     then SOME ((inst, pos) :: sites)
                     else NONE)
                 (SOME []) use_positions in
             case rewrite_sites_opt of
               NONE => SOME NONE
             | SOME [] => SOME NONE
             | SOME rewrite_sites =>
                 case rule ctx fn bb copy_inst rewrite_sites root_inst of
                   NONE => NONE
                 | SOME T => SOME NONE
                 | SOME F =>
                 let invoke_idxs = MAP (\(inst, pos).
                   findi (\el. el.inst_id = inst.inst_id) insts)
                   rewrite_sites in
                 if EXISTS (\idx. idx = NONE) invoke_idxs then SOME NONE
                 else
                 let actual_idxs = MAP THE invoke_idxs in
                 if EXISTS (\idx. idx < copy_idx) actual_idxs then SOME NONE
                 else
                 if ricf_dynamic_source ctx src_op then SOME NONE
                 else
                 if icf_has_src_clobber ctx.icf_dfg ctx.icf_aliases ctx.icf_bp
                      insts copy_idx actual_idxs
                      (bp_get_read_location ctx.icf_dfg ctx.icf_bp copy_inst AddrSp_Memory)
                 then SOME NONE
                 else
                 (case icf_assign_root_op ctx.icf_multi_defined ctx.icf_dfg
                         src_op of
                    NONE => SOME NONE
                  | SOME (Var sv) => if MEM sv aliases then SOME NONE
                              else if ricf_has_mutable_sibling ctx
                                       rewrite_sites sv
                              then SOME NONE
                              else SOME (SOME (SOME sv, rewrite_sites))
                  | SOME _ => SOME (SOME (NONE, rewrite_sites)))
        )
    | _ => SOME NONE
End

Definition ricf_pass_block_list_def:
  ricf_pass_block_list rule (ctx : icf_ctx) (fn : ir_function)
                  (pre : basic_block list) (post : basic_block list)
                  (bb : basic_block) =
    FOLDL (\acc i. OPTION_BIND acc (\(changed, ctx, cur_bb).
      if i >= LENGTH cur_bb.bb_instructions then SOME (changed, ctx, cur_bb)
      else
        let inst = EL i cur_bb.bb_instructions in
        if inst.inst_opcode <> MCOPY then SOME (changed, ctx, cur_bb)
        else
          case ricf_try_forward_list rule ctx
                 (fn with fn_blocks := pre ++ [cur_bb] ++ post) cur_bb i of
            NONE => NONE
          | SOME NONE => SOME (changed, ctx, cur_bb)
          | SOME (SOME (src_var_opt, rewrite_sites)) =>
              let src_op =
                case src_var_opt of
                  SOME sv => Var sv
                | NONE =>
                    EL 1 (EL i cur_bb.bb_instructions).inst_operands in
              let new_bb = cur_bb with bb_instructions :=
                ricf_apply_forward cur_bb.bb_instructions i src_op
                  rewrite_sites in
              SOME (T, ctx with icf_dfg := dfg_build_function
                         (fn with fn_blocks := pre ++ [new_bb] ++ post),
                    new_bb)))
      (SOME (F, ctx, bb)) (COUNT_LIST (LENGTH bb.bb_instructions))
End

Triviality validation_fold:
  !uses acc.
    FOLDL (\out x. case out of NONE => NONE | SOME sites =>
      case classify x of NONE => NONE | SOME NONE => SOME sites
      | SOME (SOME site) => SOME (site::sites)) acc uses =
    case acc of
      NONE => NONE
    | SOME sites =>
        if EVERY (IS_SOME o classify) uses then
          SOME (REVERSE (MAP (THE o THE o classify)
            (FILTER (\x. IS_SOME (THE (classify x))) uses)) ++ sites)
        else NONE
Proof
  Induct >- (Cases >> simp[]) >>
  gen_tac >> Cases >> simp[] >>
  rename1 `classify use` >> Cases_on `classify use` >> simp[] >>
  rename1 `classify use = SOME action` >> Cases_on `action` >> simp[] >>
  rw[]
QED

Triviality validation_fold_perm:
  PERM l r ==>
  OPTREL PERM
    (FOLDL (\out x. case out of NONE => NONE | SOME sites =>
      case classify x of NONE => NONE | SOME NONE => SOME sites
      | SOME (SOME site) => SOME (site::sites)) (SOME []) l)
    (FOLDL (\out x. case out of NONE => NONE | SOME sites =>
      case classify x of NONE => NONE | SOME NONE => SOME sites
      | SOME (SOME site) => SOME (site::sites)) (SOME []) r)
Proof
  strip_tac >>
  `!p. EVERY p l = EVERY p r` by (simp[EVERY_MEM] >> metis_tac[PERM_MEM_EQ]) >>
  simp[validation_fold] >> rw[PERM_REVERSE_EQ] >>
  irule PERM_MAP >> irule PERM_FILTER >> simp[]
QED

Triviality ricf_apply_forward_perm:
  PERM l r ==> !insts copy_idx src.
    ricf_apply_forward insts copy_idx src l =
    ricf_apply_forward insts copy_idx src r
Proof
  strip_tac >>
  `!p. NULL (FILTER p l) = NULL (FILTER p r)`
    by metis_tac[PERM_NULL_EQ, PERM_FILTER] >>
  `!j. MEM j l = MEM j r` by metis_tac[PERM_MEM_EQ] >>
  simp[ricf_apply_forward_def, MEM_MAP, MEM_FILTER]
QED

Triviality ricf_site_guards_perm:
  PERM l r ==>
  !functions ctx fn bb copy_inst root_inst insts copy_idx loc
   (find_site : instruction # num -> num option).
  (icf_pin_block functions ctx fn bb copy_inst l root_inst =
   icf_pin_block functions ctx fn bb copy_inst r root_inst) /\
  (!sv. ricf_has_mutable_sibling ctx l sv =
        ricf_has_mutable_sibling ctx r sv) /\
  (EXISTS (\idx. idx = NONE) (MAP find_site l) =
   EXISTS (\idx. idx = NONE) (MAP find_site r)) /\
  (EXISTS (\idx. idx < copy_idx) (MAP THE (MAP find_site l)) =
   EXISTS (\idx. idx < copy_idx) (MAP THE (MAP find_site r))) /\
  (icf_has_src_clobber ctx.icf_dfg ctx.icf_aliases ctx.icf_bp
         insts copy_idx (MAP THE (MAP find_site l)) loc =
   icf_has_src_clobber ctx.icf_dfg ctx.icf_aliases ctx.icf_bp
         insts copy_idx (MAP THE (MAP find_site r)) loc)
Proof
  strip_tac >>
  `!p. EXISTS p l = EXISTS p r` by (simp[EXISTS_MEM] >> metis_tac[PERM_MEM_EQ]) >>
  simp[icf_pin_block_def, icf_block_rule_def, icf_some_block_def,
       ricf_has_mutable_sibling_def, icf_has_src_clobber_def, EXISTS_MAP] >>
  BasicProvers.EVERY_CASE_TAC >> fs[]
QED

Triviality ricf_try_forward_list_perm:
  OPTREL (OPTREL (\(src,l) (src',r). src = src' /\ PERM l r))
    (ricf_try_forward (icf_pin_block functions) ctx fn bb copy_idx)
    (ricf_try_forward_list (icf_pin_block functions) ctx fn bb copy_idx)
Proof
  simp[ricf_try_forward_def, ricf_try_forward_list_def,
       icf_collect_aliases_list_equation] >>
  IF_CASES_TAC >> simp[] >>
  qabbrev_tac `copy_inst = EL copy_idx bb.bb_instructions` >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `copy_inst.inst_operands` >> simp[] >>
  rename1 `copy_inst.inst_operands = dst_op::rest` >>
  Cases_on `dst_op` >> simp[] >>
  Cases_on `rest` >> simp[] >>
  rename1 `copy_inst.inst_operands = _::src_op::rest` >>
  Cases_on `rest` >> simp[] >>
  rename1 `copy_inst.inst_operands = _::_::_::rest` >>
  Cases_on `rest` >> simp[] >>
  rename1 `copy_inst.inst_operands = [Var dst; src; sz]` >>
  Cases_on `icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} dst` >>
  simp[] >>
  rename1 `icf_assign_root _ _ _ dst = SOME root` >>
  Cases_on `dfg_get_def ctx.icf_dfg root` >> simp[] >>
  rename1 `dfg_get_def ctx.icf_dfg root = SOME root_inst` >>
  Cases_on `icf_collect_aliases_list ctx.icf_multi_defined ctx.icf_dfg root` >>
  simp[] >>
  rename1 `icf_collect_aliases_list _ _ _ = SOME aliases` >>
  drule icf_collect_aliases_positions_list_perm >> strip_tac >>
  qabbrev_tac `left = icf_alias_use_positions ctx.icf_dfg (set aliases)` >>
  qabbrev_tac `right = icf_alias_use_positions_list ctx.icf_dfg aliases` >>
  qmatch_goalsub_abbrev_tac `FOLDL validate_step (SOME []) left` >>
  qabbrev_tac `classify = \((v : string), inst, pos).
    if icf_is_assign_output_use inst pos then SOME NONE
    else if inst.inst_opcode = MCOPY /\ pos = 0 then
      if inst.inst_id = copy_inst.inst_id then SOME NONE else NONE
    else if inst.inst_opcode = INVOKE /\
         icf_is_readonly_user_op ctx.icf_functions ctx.icf_rma inst pos
    then SOME (SOME (inst,pos))
    else NONE` >>
  `validate_step = (\out x. case out of NONE => NONE | SOME sites =>
      case classify x of NONE => NONE | SOME NONE => SOME sites
      | SOME (SOME site) => SOME (site::sites))` by
    (unabbrev_all_tac >> simp[FUN_EQ_THM, FORALL_PROD] >>
     rpt gen_tac >> BasicProvers.EVERY_CASE_TAC >> simp[]) >>
  `OPTREL PERM (FOLDL validate_step (SOME []) left) (FOLDL validate_step (SOME []) right)` by
    (pure_asm_rewrite_tac[] >> irule validation_fold_perm >> simp[]) >>
  Cases_on `FOLDL validate_step (SOME []) left` >>
  Cases_on `FOLDL validate_step (SOME []) right` >> fs[] >>
  rename1 `PERM sites_l sites_r` >>
  Cases_on `sites_l = []` >> fs[PERM_NIL] >>
  `sites_r <> []` by metis_tac[PERM_NIL, PERM_SYM] >>
  qabbrev_tac `find_site = \((inst : instruction), (pos : num)).
    findi (\el. el.inst_id = inst.inst_id) bb.bb_instructions` >>
  qpat_assum `PERM sites_l sites_r` (mp_tac o MATCH_MP ricf_site_guards_perm) >>
  disch_then (qspecl_then [`functions`, `ctx`, `fn`, `bb`,
    `copy_inst`, `root_inst`, `bb.bb_instructions`, `copy_idx`,
    `bp_get_read_location ctx.icf_dfg ctx.icf_bp copy_inst AddrSp_Memory`,
    `find_site`] strip_assume_tac) >>
  Cases_on `sites_l` >> Cases_on `sites_r` >>
  fs[MAP_MAP_o, combinTheory.o_DEF] >>
  BasicProvers.every_case_tac >> fs[]
QED

Theorem ricf_pass_block_list_equation:
  !functions ctx fn pre post bb.
    ricf_pass_block (icf_pin_block functions) ctx fn pre post bb =
    ricf_pass_block_list (icf_pin_block functions) ctx fn pre post bb
Proof
  rw[ricf_pass_block_def, ricf_pass_block_list_def] >>
  irule FOLDL_CONG >> simp[FORALL_OPTION, FORALL_PROD] >>
  rpt strip_tac >>
  rename1 `ricf_try_forward (icf_pin_block functions) ctxt
            (fn with fn_blocks := pre ++ [cur_bb] ++ post) cur_bb i` >>
  mp_tac (Q.SPECL [`functions`, `ctxt`,
          `fn with fn_blocks := pre ++ [cur_bb] ++ post`, `cur_bb`, `i`]
          (Q.GENL [`functions`, `ctx`, `fn`, `bb`, `copy_idx`]
            ricf_try_forward_list_perm)) >>
  BasicProvers.every_case_tac >>
  fs[FORALL_PROD] >> strip_tac >>
  drule ricf_apply_forward_perm >> strip_tac >> simp[]
QED
