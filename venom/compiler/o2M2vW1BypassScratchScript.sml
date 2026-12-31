(* The W1 ADD witness over the same path expansion as the bypass cut. *)
Theory o2M2vW1BypassScratch
Ancestors
  o2M2vStoreLineScratch o2M2vStoreTrialScratch simplifyCfgDefs
  simplifyCfgBypassStatic simplifyCfgGraphShape simplifyCfgLocalShape
  simplifyCfgReachuses simplifyCfgStruct simplifyCfgDataflow
  venomInst venomState venomWf venomExecProps venomFnInstsProofs cfgTransform cfgTransformProps
  list rich_list indexedLists finite_map sorting sccpDefs

Theorem w1_bypass_term_class:
  is_terminator (canon_jnz_inst (subst_label_inst old new i)).inst_opcode =
    is_terminator i.inst_opcode
Proof
  simp[canon_jnz_inst_classification, subst_label_inst_fields]
QED

Theorem w1_bypass_filter_term_map:
  !xs. FILTER (\i. ~is_terminator i.inst_opcode)
    (MAP (\i. if is_terminator i.inst_opcode
              then canon_jnz_inst (subst_label_inst old new i) else i) xs) =
    FILTER (\i. ~is_terminator i.inst_opcode) xs
Proof
  Induct >- simp[] >> qx_gen_tac `i` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[w1_bypass_term_class]
QED

Theorem w1_bypass_phi_identity:
  EVERY (\i. i.inst_opcode <> PHI) xs ==>
  MAP (update_phi_bypass al bl)
    (MAP (\i. if active /\ is_terminator i.inst_opcode
              then canon_jnz_inst (subst_label_inst bl target i) else i) xs) =
  MAP (\i. if active /\ is_terminator i.inst_opcode
            then canon_jnz_inst (subst_label_inst bl target i) else i) xs
Proof
  Induct_on `xs` >> simp[] >> strip_tac >>
  Cases_on `active /\ is_terminator h.inst_opcode` >>
  simp[update_phi_bypass_def, canon_jnz_inst_classification, subst_label_inst_fields]
QED

Theorem w1_bypass_single_terminator:
  wf_function f /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b ==>
  b.bb_instructions = [LAST b.bb_instructions] /\
  is_terminator (LAST b.bb_instructions).inst_opcode
Proof
  strip_tac >>
  `bb_well_formed b` by metis_tac[wf_function_def, lookup_block_member_label] >>
  `LENGTH b.bb_instructions = 1` by fs[can_bypass_jump_def] >>
  Cases_on `b.bb_instructions` >> fs[] >>
  rename1 `b.bb_instructions = i::xs` >> Cases_on `xs` >> fs[bb_well_formed_def]
QED

Theorem w1_bypass_block_nophi:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  MEM bb f.fn_blocks ==>
  EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions
Proof
  simp[EVERY_MEM] >> metis_tac[MEM_fn_insts]
QED

Theorem w1_bypass_cond_not:
  (if ~p then x else y) = (if p then y else x)
Proof
  Cases_on `p` >> simp[]
QED

Theorem w1_bypass_nophi_blocks:
  ALL_DISTINCT (fn_labels f) /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  bb_succs b = [target] /\ do_merge_jump f a b lm = SOME (g,lm') ==>
  g.fn_blocks = MAP (\bb. if bb.bb_label = a.bb_label then
      bb with bb_instructions := MAP (\i. if is_terminator i.inst_opcode
        then canon_jnz_inst (subst_label_inst b.bb_label target i) else i)
        bb.bb_instructions else bb)
    (FILTER (\bb. bb.bb_label <> b.bb_label) f.fn_blocks)
Proof
  strip_tac >>
  `?t. lookup_block target f.fn_blocks = SOME t` by
    (Cases_on `lookup_block target f.fn_blocks` >-
       (qpat_x_assum `do_merge_jump _ _ _ _ = _` mp_tac >> simp[do_merge_jump_def]) >> simp[]) >>
  `t.bb_label = target /\ MEM t f.fn_blocks /\ MEM a f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `EVERY (\i. i.inst_opcode <> PHI) a.bb_instructions /\
   EVERY (\i. i.inst_opcode <> PHI) t.bb_instructions` by metis_tac[w1_bypass_block_nophi] >>
  `MAP (update_phi_bypass a.bb_label b.bb_label) t.bb_instructions = t.bb_instructions` by
    (irule (SIMP_RULE (srw_ss()) [] (Q.INST [`active` |-> `F`] w1_bypass_phi_identity)) >> simp[]) >>
  `MAP (update_phi_bypass a.bb_label b.bb_label)
     (MAP (\i. if is_terminator i.inst_opcode then
       canon_jnz_inst (subst_label_inst b.bb_label target i) else i) a.bb_instructions) =
   MAP (\i. if is_terminator i.inst_opcode then
       canon_jnz_inst (subst_label_inst b.bb_label target i) else i) a.bb_instructions` by
    (irule (SIMP_RULE (srw_ss()) [] (Q.INST [`active` |-> `T`] w1_bypass_phi_identity)) >> simp[]) >>
  qpat_x_assum `do_merge_jump _ _ _ _ = _` mp_tac >>
  simp[do_merge_jump_def, replace_block_def, remove_block_def] >>
  disch_then (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) kall_tac) >> simp[MAP_MAP_o, combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[MEM_FILTER] >> rpt strip_tac >>
  rename1 `MEM bb f.fn_blocks` >>
  `bb.bb_label = a.bb_label ==> bb = a` by
    metis_tac[MEM_lookup_block, fn_labels_def, optionTheory.SOME_11] >>
  `bb.bb_label = target ==> bb = t` by
    metis_tac[MEM_lookup_block, fn_labels_def, optionTheory.SOME_11] >>
  Cases_on `bb.bb_label = a.bb_label` >> Cases_on `bb.bb_label = target` >>
  gvs[MAP_MAP_o, combinTheory.o_DEF, w1_bypass_cond_not]
QED

Theorem w1_bypass_flat_empty:
  !xs. (!x. MEM x xs /\ ~keep x ==> project x = []) ==>
  FLAT (MAP project (FILTER keep xs)) = FLAT (MAP project xs)
Proof
  Induct >- simp[] >> qx_gen_tac `x` >> strip_tac >>
  Cases_on `keep x` >> fs[]
QED

Theorem w1_bypass_nonterm_list:
  wf_function f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  bb_succs b = [target] /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g) =
  FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)
Proof
  strip_tac >> `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  drule_all w1_bypass_nophi_blocks >> strip_tac >>
  drule_all w1_bypass_single_terminator >> strip_tac >>
  simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, FILTER_FLAT,
       MAP_MAP_o, combinTheory.o_DEF] >>
  qmatch_goalsub_abbrev_tac `FILTER keep f.fn_blocks` >>
  qmatch_goalsub_abbrev_tac `MAP project f.fn_blocks` >>
  `MAP (\bb. FILTER (\i. ~is_terminator i.inst_opcode)
    (if bb.bb_label = a.bb_label then bb with bb_instructions :=
       MAP (\i. if is_terminator i.inst_opcode then
         canon_jnz_inst (subst_label_inst b.bb_label target i) else i) bb.bb_instructions
     else bb).bb_instructions) (FILTER keep f.fn_blocks) =
   MAP project (FILTER keep f.fn_blocks)` by
    (irule MAP_CONG >> simp[Abbr `project`] >> rpt strip_tac >>
     IF_CASES_TAC >> simp[w1_bypass_filter_term_map]) >>
  `!bb. MEM bb f.fn_blocks /\ ~keep bb ==> project bb = []` by
    (simp[Abbr `keep`, Abbr `project`] >> rpt strip_tac >>
     `bb = b` by metis_tac[MEM_lookup_block, fn_labels_def, optionTheory.SOME_11] >>
     gvs[] >> qpat_x_assum `b.bb_instructions = [_]`
       (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >> simp[]) >>
  qpat_x_assum `g.fn_blocks = _` kall_tac >>
  simp[] >> irule w1_bypass_flat_empty >> simp[]
QED

Theorem w1_bypass_lookup_nophi:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  bb_succs b = [target] /\ lookup_block target f.fn_blocks = SOME t /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  !l bb. lookup_block l f.fn_blocks = SOME bb /\ l <> b.bb_label ==>
  lookup_block l g.fn_blocks = SOME
    (if l = a.bb_label then bb with bb_instructions :=
       MAP (\i. if is_terminator i.inst_opcode
          then canon_jnz_inst (subst_label_inst b.bb_label target i) else i)
          bb.bb_instructions else bb)
Proof
  strip_tac >> drule_all scfg_bypass_lookup >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    metis_tac[w1_bypass_block_nophi, lookup_block_member_label] >>
  Cases_on `l = a.bb_label` >> Cases_on `l = target` >>
  gvs[w1_bypass_cond_not,
      SIMP_RULE (srw_ss()) [] (Q.INST [`active` |-> `T`] w1_bypass_phi_identity),
      SIMP_RULE (srw_ss()) [] (Q.INST [`active` |-> `F`] w1_bypass_phi_identity)]
QED

Theorem w1_bypass_expansion_cons:
  FLAT (MAPi (\n l. if l = al /\ SUC n < LENGTH (x::y::xs) /\
                    EL (SUC n) (x::y::xs) = target then [al;bl] else [l]) (x::y::xs)) =
  (if x = al /\ y = target then [x;bl] else [x]) ++
  FLAT (MAPi (\n l. if l = al /\ SUC n < LENGTH (y::xs) /\
                    EL (SUC n) (y::xs) = target then [al;bl] else [l]) (y::xs))
Proof
  simp[MAPi_def, combinTheory.o_DEF] >>
  Cases_on `x = al /\ y = target` >> fs[] >>
  `2 < SUC (SUC (LENGTH xs)) <=> 1 < SUC (LENGTH xs)` by decide_tac >> simp[]
QED

Theorem w1_bypass_expansion_filter:
  !path. EVERY (\x. x <> bl) path ==>
    ?path0. path0 = FLAT (MAPi (\n l. if l = al /\ SUC n < LENGTH path /\
                          EL (SUC n) path = target then [al;bl] else [l]) path) /\
    FILTER (\x. x <> bl) path0 = path /\
    (path <> [] ==> path0 <> [] /\ LAST path0 = LAST path) /\
    (MEM bl path0 ==> MEM target path)
Proof
  PURE_REWRITE_TAC [UNWIND_THM2] >>
  Induct >- simp[] >> qx_gen_tac `x` >> rename1 `x::tail` >>
  Cases_on `tail` >- simp[MAPi_def] >> rename1 `x::y::ys` >>
  simp_tac (srw_ss()) [Excl "MAPi_def", w1_bypass_expansion_cons] >>
  strip_tac >> Cases_on `x = al` >> Cases_on `y = target` >>
  gvs[Excl "MAPi_def", LAST_APPEND_NOT_NIL, LAST_CONS_cond] >> metis_tac[]
QED

Theorem w1_bypass_retarget_jnz:
  i.inst_opcode = JNZ /\ inst_wf i /\ scfg_jnz_inst_ok i /\
  st.sl_executable /\ st.sl_targets = FEMPTY /\ w <> old /\
  FDOM (sccp_transfer_inst f i st).sl_targets = {w} ==>
  ?j. j = canon_jnz_inst (subst_label_inst old target i) /\
  ((j.inst_opcode = JNZ /\ FDOM (sccp_transfer_inst g j st).sl_targets = {w}) \/
  (j.inst_opcode = JMP /\ j.inst_operands = [Label w]))
Proof
  PURE_REWRITE_TAC [UNWIND_THM2] >>
  strip_tac >>
  `?c t e. i.inst_operands = [c; Label t; Label e]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def] >> metis_tac[]) >>
  `~is_label_operand c` by metis_tac[scfg_jnz_inst_ok_def] >>
  `subst_label_op old target c = c` by
    (Cases_on `c` >> gvs[stackPlanTypesTheory.is_label_operand_def, subst_label_op_def]) >>
  qabbrev_tac `t' = if t = old then target else t` >>
  qabbrev_tac `e' = if e = old then target else e` >>
  `subst_label_op old target (Label t) = Label t' /\
   subst_label_op old target (Label e) = Label e'` by
    (simp[Abbr `t'`, Abbr `e'`, subst_label_op_def] >> rw[]) >>
  qabbrev_tac `j0 = subst_label_inst old target i` >>
  `j0.inst_opcode = JNZ /\ j0.inst_operands = [c; Label t'; Label e']` by
    simp[Abbr `j0`, subst_label_inst_def] >>
  `t = w ==> t' = w` by simp[Abbr `t'`] >>
  `e = w ==> e' = w` by simp[Abbr `e'`] >>
  qpat_x_assum `FDOM _ = {w}` mp_tac >>
  Cases_on `t' = e'` >>
  simp[sccp_transfer_inst_def, is_terminator_def, FDOM_FUPDATE_LIST, canon_jnz_inst_def] >>
  Cases_on `const_eval_operand st.sl_vals c` >>
  simp[pred_setTheory.INSERT_EQ_SING, pred_setTheory.SUBSET_DEF] >>
  TRY (COND_CASES_TAC >> fs[]) >> metis_tac[]
QED

Theorem w1_bypass_term_map_front:
  xs <> [] /\ EVERY (\i. ~is_terminator i.inst_opcode) (FRONT xs) /\
  is_terminator (LAST xs).inst_opcode ==>
  MAP (\i. if is_terminator i.inst_opcode
       then canon_jnz_inst (subst_label_inst old target i) else i) xs =
    FRONT xs ++ [canon_jnz_inst (subst_label_inst old target (LAST xs))]
Proof
  strip_tac >>
  `xs = FRONT xs ++ [LAST xs]` by simp[APPEND_FRONT_LAST] >>
  qpat_x_assum `xs = _` (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
  simp[MAP_APPEND] >>
  irule unitLabelMapIdentityTheory.MAP_eq_self >>
  fs[EVERY_MEM]
QED

Theorem w1_bypass_fold_independent:
  FOLDL (\lat i. sccp_transfer_inst f i lat) st xs =
  FOLDL (\lat i. sccp_transfer_inst g i lat) st xs
Proof
  simp[sccp_transfer_inst_def]
QED

Theorem w1_bypass_fold_last:
  !run. FOLDL run st (pre ++ (xs ++ [i])) = run (FOLDL run st (pre ++ xs)) i
Proof
  simp[FOLDL_APPEND]
QED

Theorem w1_bypass_retarget_run:
  xs <> [] /\ (LAST xs).inst_opcode = JNZ /\ inst_wf (LAST xs) /\
  scfg_jnz_inst_ok (LAST xs) /\ w <> old /\
  EVERY (\i. ~is_terminator i.inst_opcode) (pre ++ FRONT xs) /\
  FDOM (FOLDL (\lat i. sccp_transfer_inst f i lat)
    (sccp_bottom with sl_executable := T) (pre ++ xs)).sl_targets = {w} ==>
  ?ys. ys = MAP (\i. if is_terminator i.inst_opcode
       then canon_jnz_inst (subst_label_inst old target i) else i) xs /\
  ys <> [] /\
  ((LAST ys).inst_opcode = JNZ /\ FDOM (FOLDL (\lat i. sccp_transfer_inst g i lat)
       (sccp_bottom with sl_executable := T) (pre ++ ys)).sl_targets = {w} \/
   (LAST ys).inst_opcode = JMP /\ (LAST ys).inst_operands = [Label w])
Proof
  PURE_REWRITE_TAC [UNWIND_THM2] >>
  strip_tac >>
  `xs = FRONT xs ++ [LAST xs]` by simp[APPEND_FRONT_LAST] >>
  `is_terminator (LAST xs).inst_opcode` by simp[is_terminator_def] >>
  `MAP (\i. if is_terminator i.inst_opcode then
       canon_jnz_inst (subst_label_inst old target i) else i) xs =
   FRONT xs ++ [canon_jnz_inst (subst_label_inst old target (LAST xs))]` by
    (irule w1_bypass_term_map_front >> fs[EVERY_APPEND]) >>
  qpat_x_assum `FDOM _ = {w}` mp_tac >>
  qpat_x_assum `xs = FRONT xs ++ [_]` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[w1_bypass_fold_last, LAST_APPEND_NOT_NIL] >>
  qabbrev_tac `st = FOLDL (\lat i. sccp_transfer_inst f i lat)
                      (sccp_bottom with sl_executable := T) (pre ++ FRONT xs)` >>
  `st.sl_executable /\ st.sl_targets = FEMPTY` by
    simp[Abbr `st`, trial_sccp_fold_exec, trial_sccp_nonterm_targets, sccp_bottom_def] >>
  `FOLDL (\lat i. sccp_transfer_inst g i lat)
      (sccp_bottom with sl_executable := T) (pre ++ FRONT xs) = st` by
    (simp[Abbr `st`] >> irule w1_bypass_fold_independent) >>
  strip_tac >>
  drule_all (Q.INST [`g` |-> `g`, `target` |-> `target`]
    (REWRITE_RULE [UNWIND_THM2] w1_bypass_retarget_jnz)) >>
  simp[FOLDL_APPEND]
QED

Theorem w1_bypass_jmp_succs:
  bb.bb_instructions <> [] /\ (LAST bb.bb_instructions).inst_opcode = JMP /\
  (LAST bb.bb_instructions).inst_operands = [Label w] ==>
  bb_succs bb = [w]
Proof
  Cases_on `bb.bb_instructions` >>
  simp[bb_succs_def, get_successors_def, is_terminator_def, get_label_def, nub_def]
QED

(* When the sampled predecessor is removed, the run's initial segment is
   empty. A surviving sampled predecessor ends in JMP, so it cannot be A. *)
Theorem w1_bypass_predecessor:
  can_bypass_jump f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  b.bb_instructions = [LAST b.bb_instructions] /\
  (!l bb. lookup_block l f.fn_blocks = SOME bb /\ l <> b.bb_label /\
          l <> a.bb_label ==> lookup_block l g.fn_blocks = SOME bb) /\
  (if u = v then pre = [] else
    ?ub. lookup_block u f.fn_blocks = SOME ub /\ ub.bb_instructions <> [] /\
        (LAST ub.bb_instructions).inst_opcode = JMP /\
        (LAST ub.bb_instructions).inst_operands = [Label v] /\
        pre = FRONT ub.bb_instructions) ==>
  (if (if u = b.bb_label then v else u) = v then pre = [] else
    ?ub. lookup_block (if u = b.bb_label then v else u) g.fn_blocks = SOME ub /\ ub.bb_instructions <> [] /\
        (LAST ub.bb_instructions).inst_opcode = JMP /\
        (LAST ub.bb_instructions).inst_operands = [Label v] /\
        pre = FRONT ub.bb_instructions)
Proof
  Cases_on `u = v` >- gvs[] >> simp[] >> strip_tac >>
  Cases_on `u = b.bb_label`
  >- (gvs[] >> qpat_x_assum `b.bb_instructions = [_]`
        (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >> simp[]) >>
  `u <> a.bb_label` by
    (strip_tac >> `a = ub` by metis_tac[optionTheory.SOME_11] >>
     `bb_succs ub = [v]` by metis_tac[w1_bypass_jmp_succs] >>
     gvs[can_bypass_jump_def, num_succs_def]) >>
  simp[] >> metis_tac[]
QED

Theorem w1_bypass_live_branch:
  !tl.
    wf_function f /\ fn_inst_wf f /\ scfg_jnz_condition_ok f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
    wf_function g /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts g) /\
    lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    bb_succs b = [target] /\ lookup_block target f.fn_blocks = SOME t /\
    do_merge_jump f a b lm = SOME (g,lm') /\
    branch_forces tl f u v w /\ v <> b.bb_label /\ w <> b.bb_label ==>
    branch_forces tl g (if u = b.bb_label then v else u) v w \/
    (!l. fn_cfg_edge g v l ==> l = w)
Proof
  gen_tac >> strip_tac >> drule_all (iffLR trial_branch_no_phi_run) >> strip_tac >>
  drule_all w1_bypass_lookup_nophi >> strip_tac >>
  `b.bb_instructions = [LAST b.bb_instructions]` by metis_tac[w1_bypass_single_terminator] >>
  qabbrev_tac `pre = TAKE (LENGTH xs - LENGTH vtl) xs` >>
  `xs = pre ++ vtl /\ EVERY (\i. ~is_terminator i.inst_opcode) pre /\
   (if (if u = b.bb_label then v else u) = v then pre = [] else
    vpre = [] /\
    ?ub upre utl. lookup_block (if u = b.bb_label then v else u) g.fn_blocks = SOME ub /\
      ub.bb_instructions = upre ++ utl /\ utl <> [] /\
      (LAST utl).inst_opcode = JMP /\ (LAST utl).inst_operands = [Label v] /\
      (if tl then EVERY (\i. i.inst_opcode <> INVOKE) utl else upre = []) /\
      pre = FRONT utl)` by
    (Cases_on `u = v` >- fs[Abbr `pre`] >> fs[] >>
     `LAST ub.bb_instructions = LAST utl /\
      EVERY (\i. ~is_terminator i.inst_opcode) (FRONT utl)` by
       (`bb_well_formed ub` by metis_tac[lookup_block_member_label,wf_function_def] >>
        drule bb_well_formed_front_nonterminators >> simp[FRONT_APPEND_NOT_NIL,LAST_APPEND_NOT_NIL]) >>
     Cases_on `u = b.bb_label` >-
       (`ub = b` by metis_tac[optionTheory.SOME_11] >>
        `FRONT utl = []` by
          (qpat_x_assum `ub.bb_instructions = upre ++ utl` mp_tac >> fs[] >>
           Cases_on `upre` >> Cases_on `utl` >> gvs[]) >>
        simp[Abbr `pre`]) >>
     `u <> a.bb_label` by
       (strip_tac >> `a = ub` by metis_tac[optionTheory.SOME_11] >>
        `bb_succs ub = [v]` by (irule w1_bypass_jmp_succs >> simp[]) >>
        gvs[can_bypass_jump_def,num_succs_def]) >>
     `lookup_block u g.fn_blocks = SOME ub` by (drule_all w1_bypass_lookup_nophi >> simp[]) >>
     simp[Abbr `pre`,TAKE_APPEND1] >> qexistsl [`upre`,`utl`] >> simp[]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (vpre ++ FRONT vtl)` by
    (`bb_well_formed vb` by metis_tac[lookup_block_member_label,wf_function_def] >>
     drule bb_well_formed_front_nonterminators >> simp[FRONT_APPEND_NOT_NIL]) >>
  simp[Once trial_branch_no_phi_run] >>
  qpat_x_assum `lookup_block v g.fn_blocks = SOME _` mp_tac >>
  Cases_on `v = a.bb_label` >-
    (simp[] >> strip_tac >>
     `MEM vb f.fn_blocks /\ MEM (LAST vtl) vb.bb_instructions` by
       metis_tac[lookup_block_member_label,LAST_MEM,MEM_APPEND] >>
     `inst_wf (LAST vtl) /\ scfg_jnz_inst_ok (LAST vtl)` by
       metis_tac[fn_inst_wf_def,scfg_jnz_condition_ok_def] >>
     qabbrev_tac `conv = \i. if is_terminator i.inst_opcode
                       then canon_jnz_inst (subst_label_inst b.bb_label target i) else i` >>
     `MAP conv vpre = vpre` by
       (irule unitLabelMapIdentityTheory.MAP_eq_self >> fs[Abbr `conv`,EVERY_MEM,EVERY_APPEND]) >>
     `!z. (conv z).inst_opcode = INVOKE <=> z.inst_opcode = INVOKE` by
       (gen_tac >> simp[Abbr `conv`] >> IF_CASES_TAC >> simp[] >>
        `is_terminator (canon_jnz_inst (subst_label_inst b.bb_label target z)).inst_opcode` by
          simp[w1_bypass_term_class] >> EQ_TAC >> strip_tac >> fs[is_terminator_def]) >>
     `EVERY (\i. ~is_terminator i.inst_opcode) (pre ++ FRONT vtl)` by fs[EVERY_APPEND] >>
     `FDOM (FOLDL (\lat i. sccp_transfer_inst f i lat)
        (sccp_bottom with sl_executable := T) (pre ++ vtl)).sl_targets = {w}` by metis_tac[] >>
     drule_all (Q.INST [`old` |-> `b.bb_label`, `xs` |-> `vtl`, `pre` |-> `pre`] w1_bypass_retarget_run) >>
     disch_then (qspecl_then [`target`,`g`] mp_tac) >>
     qpat_assum `Abbrev (conv = _)` (fn d => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] d)]) >>
     strip_tac >-
       (disj1_tac >> qexistsl [`vpre`,`MAP conv vtl`,`pre ++ MAP conv vtl`] >>
        simp[EVERY_MAP] >> Cases_on `tl` >> fs[] >> metis_tac[]) >>
     disj2_tac >> `ALL_DISTINCT (fn_labels g)` by fs[wf_function_def] >>
     simp[scfg_lookup_edge] >> rpt strip_tac >>
     qmatch_asmsub_abbrev_tac `MEM l (bb_succs out)` >>
     `bb_succs out = [w]` by
       (irule w1_bypass_jmp_succs >> simp[Abbr `out`,MAP_APPEND,LAST_APPEND_NOT_NIL]) >> fs[]) >>
  simp[] >> strip_tac >> disj1_tac >> qexistsl [`vpre`,`vtl`,`xs`] >> simp[] >>
  metis_tac[w1_bypass_fold_independent]
QED

Theorem w1_bypass_split_at:
  n < LENGTH xs ==>
  xs = TAKE n xs ++ EL n xs :: DROP (SUC n) xs
Proof
  simp[venomPipelineRunnerPropsTheory.list_split_at_EL]
QED

Theorem w1_bypass_occ_split:
  !R. (?n. n < LENGTH xs - 1 /\
         (R (EL n xs) (EL n xs) \/ 0 < n /\ R (EL (n-1) xs) (EL n xs))) <=>
      (?pre v tail. xs = pre ++ v::tail /\ tail <> [] /\ R v v) \/
      (?pre u v tail. xs = pre ++ u::v::tail /\ tail <> [] /\ R u v)
Proof
  gen_tac >> eq_tac
  >- (disch_then (qx_choose_then `n` strip_assume_tac)
      >- (disj1_tac >> qexistsl [`TAKE n xs`,`EL n xs`,`DROP (SUC n) xs`] >>
          `n < LENGTH xs` by decide_tac >> drule w1_bypass_split_at >> simp[DROP_EQ_NIL]) >>
      disj2_tac >> `SUC (n - 1) = n /\ n - 1 < LENGTH xs /\ n < LENGTH xs` by decide_tac >>
      `xs = TAKE (n-1) xs ++ EL (n-1) xs :: DROP (SUC (n-1)) xs` by
        (irule w1_bypass_split_at >> simp[]) >>
      `DROP n xs = EL n xs :: DROP (SUC n) xs` by
        (mp_tac (Q.SPECL [`xs`,`n`] DROP_EL_CONS) >> simp[arithmeticTheory.ADD1]) >>
      qexistsl [`TAKE (n-1) xs`,`EL (n-1) xs`,`EL n xs`,`DROP (SUC n) xs`] >>
      simp[DROP_EQ_NIL] >> (bossLib.gvs [])) >>
  strip_tac
  >- (qexists `LENGTH pre` >> gvs[EL_APPEND_EQN] >> Cases_on `tail` >> fs[]) >>
  qexists `SUC (LENGTH pre)` >> gvs[EL_APPEND_EQN] >>
  `SUC (LENGTH pre) - LENGTH pre = 1` by decide_tac >>
  Cases_on `tail` >> fs[]
QED

Theorem w1_bypass_suffix_edge:
  !pre. is_fn_path g (pre ++ v::l::tail) ==> fn_cfg_edge g v l
Proof
  Induct >- simp[is_fn_path_def] >> qx_gen_tac `p` >>
  Cases_on `pre` >> fs[is_fn_path_def]
QED

Theorem w1_bypass_filter_nonempty:
  xs <> [] /\ LAST xs <> bl ==> FILTER (\x. x <> bl) xs <> []
Proof
  simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[LAST_MEM]
QED

Theorem w1_bypass_canon_mem:
  is_fn_path g (pre ++ v::tail) /\ tail <> [] /\
  (!l. fn_cfg_edge g v l ==> l = w) ==>
  MEM w tail
Proof
  Cases_on `tail` >> simp[] >> metis_tac[w1_bypass_suffix_edge]
QED

Theorem w1_bypass_append_cons:
  (pre ++ [x]) ++ tail = pre ++ x::tail /\
  (pre ++ [u;v]) ++ tail = pre ++ u::v::tail
Proof
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Theorem w1_bypass_filtered_control:
  !R Rout. FILTER (\x. x <> bl) src = dst /\ LAST src <> bl /\
  is_fn_path g dst /\
  (!u v. MEM v src /\ R u v ==> if v = bl then MEM w dst else
     Rout (if u = bl then v else u) v \/ (!l. fn_cfg_edge g v l ==> l = w)) /\
  ((?pre v tail. src = pre ++ v::tail /\ tail <> [] /\ R v v) \/
   (?pre u v tail. src = pre ++ u::v::tail /\ tail <> [] /\ R u v)) ==>
  MEM w dst \/
  (?pre v tail. dst = pre ++ v::tail /\ tail <> [] /\ Rout v v) \/
  (?pre u v tail. dst = pre ++ u::v::tail /\ tail <> [] /\ Rout u v)
Proof
  rpt gen_tac >> strip_tac
  >- (`LAST tail <> bl` by fs[LAST_APPEND_NOT_NIL, LAST_CONS_cond] >>
      `FILTER (\x. x <> bl) tail <> []` by metis_tac[w1_bypass_filter_nonempty] >>
      qpat_x_assum `!u v. MEM v src /\ R u v ==> _` (qspecl_then [`v`,`v`] mp_tac) >>
      Cases_on `v = bl` >> simp[] >> strip_tac >> fs[FILTER_APPEND]
      >- (disj2_tac >> disj1_tac >>
          qexistsl [`FILTER (\x. x <> bl) pre`,`v`,`FILTER (\x. x <> bl) tail`] >> simp[]) >>
      disj1_tac >> gvs[] >>
      `MEM w (FILTER (\x. x <> bl) tail)` suffices_by simp[] >>
      irule w1_bypass_canon_mem >> simp[] >>
      qexistsl [`g`,`FILTER (\x. x <> bl) pre`,`v`] >> fs[w1_bypass_append_cons]) >>
  `LAST tail <> bl` by fs[LAST_APPEND_NOT_NIL, LAST_CONS_cond] >>
  `FILTER (\x. x <> bl) tail <> []` by metis_tac[w1_bypass_filter_nonempty] >>
  qpat_x_assum `!u v. MEM v src /\ R u v ==> _` (qspecl_then [`u`,`v`] mp_tac) >>
  Cases_on `v = bl` >> simp[] >> strip_tac >>
  Cases_on `u = bl` >> fs[FILTER_APPEND]
  >- (disj2_tac >> disj1_tac >>
      qexistsl [`FILTER (\x. x <> bl) pre`,`v`,`FILTER (\x. x <> bl) tail`] >> simp[])
  >- (disj2_tac >> disj2_tac >>
      qexistsl [`FILTER (\x. x <> bl) pre`,`u`,`v`,`FILTER (\x. x <> bl) tail`] >> simp[])
  >- (disj1_tac >> gvs[] >>
      `MEM w (FILTER (\x. x <> bl) tail)` suffices_by simp[] >>
      irule w1_bypass_canon_mem >> simp[] >>
      qexistsl [`g`,`FILTER (\x. x <> bl) pre`,`v`] >> fs[w1_bypass_append_cons]) >>
  disj1_tac >> gvs[] >>
  `MEM w (FILTER (\x. x <> bl) tail)` suffices_by simp[] >>
  irule w1_bypass_canon_mem >> simp[] >>
  qexistsl [`g`,`FILTER (\x. x <> bl) pre ++ [u]`,`v`] >> fs[w1_bypass_append_cons]
QED

Theorem w1_bypass_el_control:
  !tl.
    wf_function f /\ fn_inst_wf f /\ scfg_jnz_condition_ok f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
    wf_function g /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts g) /\
    lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    bb_succs b = [target] /\ lookup_block target f.fn_blocks = SOME t /\
    do_merge_jump f a b lm = SOME (g,lm') /\ w <> b.bb_label /\
    is_fn_path g path /\ FILTER (\x. x <> b.bb_label) path0 = path /\
    LAST path0 <> b.bb_label /\ (MEM b.bb_label path0 ==> MEM target path) /\
    (?n. n < LENGTH path0 - 1 /\
      (branch_forces tl f (EL n path0) (EL n path0) w \/
       0 < n /\ branch_forces tl f (EL (n-1) path0) (EL n path0) w)) ==>
    MEM w path \/
    (?n. n < LENGTH path - 1 /\
      (branch_forces tl g (EL n path) (EL n path) w \/
       0 < n /\ branch_forces tl g (EL (n-1) path) (EL n path) w))
Proof
  gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!u v. MEM v path0 /\ branch_forces tl f u v w ==>
     if v = b.bb_label then MEM w path else
       branch_forces tl g (if u = b.bb_label then v else u) v w \/
       (!l. fn_cfg_edge g v l ==> l = w)` by
    (rpt strip_tac >> Cases_on `v = b.bb_label` >-
       (`fn_cfg_edge f b.bb_label w` by metis_tac[trial_branch_forces_edges] >>
        `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
        fs[scfg_lookup_edge] >> gvs[]) >>
     simp[] >> drule_all w1_bypass_live_branch >> simp[]) >>
  qpat_x_assum `?n. _` mp_tac >>
  pure_rewrite_tac[w1_bypass_occ_split |> Q.ISPEC `\u v. branch_forces tl f u v w` |> BETA_RULE,
    w1_bypass_occ_split |> Q.ISPEC `\u v. branch_forces tl g u v w` |> BETA_RULE] >> disch_tac >>
  irule (Q.SPECL [`\u v. branch_forces tl f u v w`,`\u v. branch_forces tl g u v w`]
    w1_bypass_filtered_control |> BETA_RULE) >>
  simp[] >> qexistsl [`b.bb_label`,`f`,`path0`] >>
  pure_rewrite_tac[w1_bypass_append_cons] >> asm_rewrite_tac[]
QED

Theorem w1_bypass_keeps_add:
  wf_function f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  bb_succs b = [target] /\ lookup_block target f.fn_blocks = SOME t /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  MEM wb f.fn_blocks /\ MEM i wb.bb_instructions /\ i.inst_opcode = ADD ==>
  wb.bb_label <> b.bb_label /\
  ?out. MEM out g.fn_blocks /\ out.bb_label = wb.bb_label /\ MEM i out.bb_instructions
Proof
  strip_tac >>
  `lookup_block wb.bb_label f.fn_blocks = SOME wb` by
    metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def] >>
  `~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  `wb.bb_label <> b.bb_label` by
    (strip_tac >> `wb = b` by fs[] >> pop_assum SUBST_ALL_TAC >>
     drule_all w1_bypass_single_terminator >> strip_tac >>
     qpat_x_assum `MEM i b.bb_instructions` mp_tac >>
     qpat_x_assum `b.bb_instructions = [_]` (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
     simp[] >> metis_tac[]) >>
  simp[] >>
  `lookup_block wb.bb_label g.fn_blocks = SOME
    (if wb.bb_label = a.bb_label then wb with bb_instructions :=
       MAP (\j. if is_terminator j.inst_opcode
          then canon_jnz_inst (subst_label_inst b.bb_label target j) else j)
          wb.bb_instructions else wb)` by
    (drule_all w1_bypass_lookup_nophi >> simp[]) >>
  drule lookup_block_member_label >> strip_tac >>
  qmatch_asmsub_abbrev_tac `lookup_block wb.bb_label g.fn_blocks = SOME out` >>
  qexists `out` >> simp[Abbr `out`] >>
  Cases_on `wb.bb_label = a.bb_label` >> simp[MEM_MAP] >> metis_tac[]
QED

Theorem w1_bypass_path_labels:
  wf_function g ==>
  !path. is_fn_path g path /\ MEM (HD path) (fn_labels g) ==>
    EVERY (\l. MEM l (fn_labels g)) path
Proof
  strip_tac >> Induct >- simp[] >> qx_gen_tac `x` >>
  rename1 `x::tail` >> Cases_on `tail` >- simp[] >>
  simp[is_fn_path_def] >> strip_tac >>
  `MEM h (fn_labels g)` by
    (fs[wf_function_def, fn_succs_closed_def, fn_cfg_edge_def] >> metis_tac[]) >> fs[]
QED

Theorem w1_bypass_entry_mem:
  fn_entry_label g = SOME entry ==> MEM entry (fn_labels g)
Proof
  Cases_on `g.fn_blocks` >> simp[fn_entry_label_def, entry_block_def, fn_labels_def]
QED

(* The only source path is the expansion selected by the W1 cut. *)
Theorem m2v_w1_add_bypass:
  !jo.
    wf_function f /\ fn_inst_wf f /\ scfg_jnz_condition_ok f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
    wf_function g /\ fn_inst_wf g /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts g) /\
    lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    bb_succs b = [target] /\ do_merge_jump f a b lm = SOME (g,lm') /\
    is_fn_path g path /\ path <> [] /\
    (?entry. fn_entry_label g = SOME entry /\ HD path = entry) /\
    path0 = FLAT (MAPi (\n l.
      if l = a.bb_label /\ SUC n < LENGTH path /\ EL (SUC n) path = target
      then [a.bb_label;b.bb_label] else [l]) path) /\
    m2v_add_witness 0 f ao path0 jo ==>
    m2v_add_witness 0 g ao path jo
Proof
  gen_tac >> strip_tac >>
  `?t. lookup_block target f.fn_blocks = SOME t` by
    (Cases_on `lookup_block target f.fn_blocks` >-
       (qpat_x_assum `do_merge_jump _ _ _ _ = _` mp_tac >> simp[do_merge_jump_def]) >> simp[]) >>
  `EVERY (\l. MEM l (fn_labels g)) path` by
    metis_tac[w1_bypass_path_labels, w1_bypass_entry_mem] >>
  `EVERY (\l. l <> b.bb_label) path` by
    (drule do_merge_jump_labels >> disch_tac >> fs[EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `FILTER (\l. l <> b.bb_label) path0 = path /\ LAST path0 <> b.bb_label /\
   (MEM b.bb_label path0 ==> MEM target path)` by
    (qpat_assum `path0 = _` (fn th => PURE_REWRITE_TAC[th]) >>
     drule w1_bypass_expansion_filter >>
     disch_then (qspecl_then [`target`,`a.bb_label`] mp_tac) >>
     `LAST path <> b.bb_label` by (fs[EVERY_MEM] >> metis_tac[LAST_MEM]) >> simp[]) >>
  qpat_x_assum `path0 = FLAT _` kall_tac >>
  qpat_x_assum `m2v_add_witness 0 f ao path0 jo` mp_tac >>
  simp[m2v_add_witness_def] >>
  disch_then (qx_choosel_then [`wb`,`i`,`x`,`y`,`m`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all w1_bypass_keeps_add >> strip_tac >>
  `m2v_write_member 0 g ao m` by
    (`FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g) =
      FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)` by
       (drule_all w1_bypass_nonterm_list >> simp[]) >>
     irule trial_nonterm_write_member >> simp[] >> qexists `f` >> simp[]) >>
  `lookup_block wb.bb_label f.fn_blocks = SOME wb /\
   lookup_block wb.bb_label g.fn_blocks = SOME out` by
    metis_tac[MEM_lookup_block,wf_function_def,fn_labels_def] >>
  qabbrev_tac `conv = \z. if wb.bb_label = a.bb_label /\ is_terminator z.inst_opcode
                         then canon_jnz_inst (subst_label_inst b.bb_label target z) else z` >>
  `out.bb_instructions = MAP conv wb.bb_instructions` by
    (drule_all w1_bypass_lookup_nophi >> simp[Abbr `conv`] >>
     Cases_on `wb.bb_label = a.bb_label` >> simp[]) >>
  `!z. ((conv z).inst_opcode = INVOKE <=> z.inst_opcode = INVOKE) /\
       (conv z = i <=> z = i)` by
    (gen_tac >> simp[Abbr `conv`] >> IF_CASES_TAC >> fs[] >>
     `is_terminator (canon_jnz_inst (subst_label_inst b.bb_label target z)).inst_opcode` by
       simp[w1_bypass_term_class] >>
     `~is_terminator i.inst_opcode /\ ~is_terminator INVOKE` by simp[is_terminator_def] >>
     metis_tac[]) >>
  `path0 <> []` by (Cases_on `path0` >> fs[]) >>
  `FILTER (\x. x <> b.bb_label) (FRONT path0) = FRONT path` by
    (`path0 = FRONT path0 ++ [LAST path0]` by simp[APPEND_FRONT_LAST] >>
     qpat_assum `FILTER _ path0 = path` (mp_tac o AP_TERM ``FRONT : string list -> string list``) >>
     qpat_x_assum `path0 = FRONT _ ++ _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp[FILTER_APPEND,FRONT_APPEND_NOT_NIL]) >>
  qexistsl [`out`,`i`,`x`,`y`,`m`] >> simp[] >>
  qpat_x_assum `MEM wb.bb_label path0 /\ _ \/ _` (DISJ_CASES_THEN (CONJUNCTS_THEN assume_tac))
  >- (disj1_tac >> conj_tac >-
        (qpat_assum `FILTER _ path0 = path` (SUBST1_TAC o SYM) >> simp[MEM_FILTER]) >>
      rpt strip_tac >>
      `~MEM wb.bb_label (FRONT path0)` by
        (qpat_x_assum `~MEM wb.bb_label (FRONT path)` mp_tac >>
         qpat_assum `FILTER _ (FRONT path0) = FRONT path` (SUBST1_TAC o SYM) >>
         simp[MEM_FILTER]) >>
      `idx < LENGTH wb.bb_instructions /\ EL idx wb.bb_instructions = i` by
        (qpat_x_assum `EL idx (MAP conv wb.bb_instructions) = i` mp_tac >>
         simp[EL_MAP] >> metis_tac[]) >>
      simp[GSYM MAP_TAKE,GSYM MAP_DROP,EVERY_MAP] >>
      metis_tac[]) >>
  `IS_SOME jo ==> ?pre post. out.bb_instructions = pre ++ [i] ++ post /\
       EVERY (\l. l.inst_opcode <> INVOKE) pre` by
    (strip_tac >> qpat_x_assum `IS_SOME jo ==> _` (fn th => drule th) >> strip_tac >>
     qexistsl [`MAP conv pre`,`MAP conv post`] >> simp[MAP_APPEND,EVERY_MAP]) >>
  mp_tac (Q.SPEC `IS_SOME (jo:num option)` (Q.INST [`w` |-> `wb.bb_label`] w1_bypass_el_control)) >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >>
  DISCH_THEN (DISJ_CASES_THEN assume_tac)
  >- (disj1_tac >> simp[] >> rpt strip_tac >>
      `IS_SOME jo` by simp[] >>
      qpat_x_assum `IS_SOME jo ==> ?pre post. out.bb_instructions = _ /\ _` (fn th => drule th) >>
      strip_tac >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) out.bb_instructions)` by
        metis_tac[wf_function_def,fn_inst_ids_block_distinct] >>
      `ALL_DISTINCT out.bb_instructions` by metis_tac[ALL_DISTINCT_MAP] >>
      `LENGTH pre < LENGTH out.bb_instructions /\ EL (LENGTH pre) out.bb_instructions = i` by
        simp[EL_APPEND_EQN] >>
      `idx = LENGTH pre` by metis_tac[EL_ALL_DISTINCT_EL_EQ,LENGTH_MAP] >>
      qpat_assum `out.bb_instructions = MAP conv _` (SUBST1_TAC o SYM) >>
      qpat_assum `out.bb_instructions = pre ++ [i] ++ post` SUBST1_TAC >>
      simp[DROP_APPEND1,TAKE_APPEND1,LENGTH_DROP,EVERY_DROP,EVERY_TAKE]) >>
  disj2_tac >> conj_tac >- metis_tac[] >> first_assum ACCEPT_TAC
QED
