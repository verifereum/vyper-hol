(* Scratch: what fmp_signature_syntax_wf_cong reads is kept by the passes that
   run after FmpPrune.
   RemoveUnused: the pass equation alone.
   SingleUseExpansion: wf_function of the input, for all three conjuncts.
   DFT and CFGNormalization are split.  The parameter half needs the pass
   equation alone.  The return half needs wf_function of the input, with
   fn_inst_wf for DFT and ir_supply_covers_fn for CFGNormalization. *)
Theory o2FmpSealKeptScratch
Ancestors
  callLayoutDefs venomWf venomFnScheduleRunner removeUnusedDefs
  singleUseExpansionDefs dftDefs cfgNormDefs cfgNormSupplyScan
  cfgNormSupplyProofs cfgNormSupplySim cfgTransform irSupply venomInst list rich_list
  dftIdempotent dftLifting dftNonSsa dftShape dftWf simplifyCfgStruct
  indexedLists passSharedDefs passTransform fmpPruneSim o2RowPseudos While
  singleUseExpansionSupplySim o1ContractSueStep
Libs
  pairLib

Triviality filter_mapi_kept:
  !is edit. (!k i. edit k i = i \/ (~P i /\ ~P (edit k i))) ==>
    FILTER P (MAPi edit is) = FILTER P is
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `edit o SUC` mp_tac) >>
  impl_tac >- simp[combinTheory.o_DEF] >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  first_x_assum (qspecl_then [`0`,`h`] strip_assume_tac) >> simp[]
QED

val block_filter = ``\P bs. MAP (\bb. FILTER P bb.bb_instructions) bs``;

Triviality ru_pass_protected_filter:
  (!i. P i ==> ~is_removable i /\ i.inst_opcode <> NOP) ==>
  ^block_filter P (remove_unused_single_pass f).fn_blocks = ^block_filter P f.fn_blocks
Proof
  strip_tac >>
  `!i. ~P (mk_nop_inst i)` by (rpt strip_tac >> res_tac >> fs[mk_nop_inst_def]) >>
  `(\i. P i /\ i.inst_opcode <> NOP) = P` by (simp[FUN_EQ_THM] >> metis_tac[]) >>
  simp[remove_unused_single_pass_def,function_map_transform_def,clear_nops_function_def,
       clear_nops_block_def,remove_unused_block_def,MAP_MAP_o,combinTheory.o_DEF,FILTER_FILTER] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >> irule filter_mapi_kept >>
  rpt gen_tac >> Cases_on `P i` >> simp[remove_unused_inst_def] >>
  rpt (IF_CASES_TAC >> gvs[])
QED

Triviality ru_function_protected_filter:
  (!i. keep i ==> ~is_removable i /\ i.inst_opcode <> NOP) ==>
  ^block_filter keep (remove_unused_function f).fn_blocks = ^block_filter keep f.fn_blocks
Proof
  strip_tac >> simp[remove_unused_function_def] >>
  Cases_on `remove_unused_iterate f` >> fs[remove_unused_iterate_def] >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\g. ^block_filter keep g.fn_blocks =
    ^block_filter keep f.fn_blocks`]
      (Q.INST_TYPE [`:'a` |-> `:ir_function`] WhileTheory.OWHILE_INV_IND))) >>
  disch_then (qspecl_then [`\g. remove_unused_single_pass g <> g`,
    `remove_unused_single_pass`,`f`] mp_tac) >>
  simp[] >> metis_tac[BETA_RULE ru_pass_protected_filter]
QED

Triviality entry_filter_from_blocks:
  ^block_filter P f.fn_blocks = ^block_filter P g.fn_blocks ==>
  FILTER P (fn_entry_insts f) = FILTER P (fn_entry_insts g)
Proof
  Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >>
  simp[fn_entry_insts_def,entry_block_def]
QED

Theorem remove_unused_function_signature_syntax_kept:
  !f g.
    remove_unused_function f = g ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = []) /\
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
Proof
  rpt gen_tac >> disch_then (SUBST_ALL_TAC o SYM) >> conj_tac
  >- (mp_tac (BETA_RULE (Q.INST [`keep` |-> `\i. is_param_opcode i.inst_opcode`]
       ru_function_protected_filter)) >>
      impl_tac >- (rw[is_param_opcode_iff] >> simp[is_removable_def,is_volatile_def]) >>
      disch_then (mp_tac o MATCH_MP (BETA_RULE entry_filter_from_blocks)) >>
      REWRITE_TAC[fn_hidden_fmp_param_def] >>
      ONCE_REWRITE_TAC[GSYM fmp_prune_find_filter] >> simp[]) >>
  conj_tac >- metis_tac[remove_unused_function_user_count,LENGTH_NIL] >>
  mp_tac (BETA_RULE (Q.INST [`keep` |-> `\i. is_raw_return_opcode i.inst_opcode`]
    ru_function_protected_filter)) >>
  impl_tac >- (rw[is_raw_return_opcode_def] >> simp[is_removable_def,is_terminator_def]) >>
  disch_then (mp_tac o AP_TERM ``FLAT : instruction list list -> instruction list``) >>
  simp[fn_return_insts_def,FILTER_FLAT,MAP_MAP_o,combinTheory.o_DEF]
QED

val opcode_shapes = ``\P is. MAP (\i. (i.inst_opcode,LENGTH i.inst_operands))
  (FILTER (\i. P i.inst_opcode) is)``;

Triviality sue_segment_shapes:
  !is segs. LIST_REL sue_seg_syntax is segs /\ ~P ASSIGN /\ ~P PHI ==>
    ^opcode_shapes P (FLAT segs) = ^opcode_shapes P is
Proof
  Induct >> Cases_on `segs` >> simp[] >> rpt strip_tac >>
  rename1 `sue_seg_syntax source seg` >> fs[sue_seg_syntax_def] >>
  `FILTER (\i. P i.inst_opcode) pre = []` by
    (simp[FILTER_EQ_NIL,EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `P source.inst_opcode` >> simp[FILTER_APPEND] >>
  `source.inst_opcode <> PHI` by metis_tac[] >>
  fs[] >> metis_tac[LIST_REL_LENGTH]
QED

Triviality sue_function_signature_rows:
  sue_expand_function_supply s f = (g,t) /\ wf_function f /\ ~P ASSIGN /\ ~P PHI ==>
  MAP (\bb. ^opcode_shapes P bb.bb_instructions) g.fn_blocks =
  MAP (\bb. ^opcode_shapes P bb.bb_instructions) f.fn_blocks
Proof
  strip_tac >> drule_then assume_tac sue_expand_function_supply_labels >>
  `LENGTH g.fn_blocks = LENGTH f.fn_blocks` by metis_tac[LENGTH_MAP] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) f.fn_blocks) /\
    ALL_DISTINCT (MAP (\b. b.bb_label) g.fn_blocks)` by fs[wf_function_def,fn_labels_def] >>
  irule LIST_EQ >> simp[EL_MAP] >> rpt strip_tac >>
  qabbrev_tac `src = EL x f.fn_blocks` >> qabbrev_tac `dst = EL x g.fn_blocks` >>
  `dst.bb_label = src.bb_label` by
    (qpat_assum `MAP _ g.fn_blocks = _` (mp_tac o Q.AP_TERM `EL x`) >>
     simp[EL_MAP,Abbr `src`,Abbr `dst`]) >>
  `lookup_block src.bb_label f.fn_blocks = SOME src /\
    lookup_block src.bb_label g.fn_blocks = SOME dst` by
    (conj_tac >> irule venomExecPropsTheory.MEM_lookup_block >>
     simp[Abbr `src`,Abbr `dst`,EL_MEM]) >>
  drule_all sue_function_lookup_syntax >> strip_tac >> gvs[] >>
  irule (BETA_RULE sue_segment_shapes) >> simp[]
QED

Theorem sue_expand_function_supply_signature_syntax_kept:
  !s f g s'.
    sue_expand_function_supply s f = (g,s') /\ wf_function f ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = []) /\
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
Proof
  rpt strip_tac
  >- (mp_tac (BETA_RULE (Q.INST [`P` |-> `$= FMP_PARAM`, `t` |-> `s'`]
           sue_function_signature_rows)) >>
      simp[] >> strip_tac >>
      `!is. IS_SOME (FIND (\i. i.inst_opcode = FMP_PARAM) is) <=>
            ^opcode_shapes ($= FMP_PARAM) is <> []` by
        (Induct >> simp[FIND_thm] >> rw[]) >>
      Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >>
      gvs[fn_hidden_fmp_param_def,fn_entry_insts_def,entry_block_def] >>
      metis_tac[MAP_EQ_NIL])
  >- (drule_all sue_expand_function_supply_user_param_count >> metis_tac[LENGTH_NIL]) >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `is_raw_return_opcode`, `t` |-> `s'`]
    sue_function_signature_rows)) >>
  simp[is_raw_return_opcode_def] >>
  disch_then (mp_tac o AP_TERM ``FLAT : (opcode # num) list list -> (opcode # num) list``) >>
  simp[fn_return_insts_def,is_raw_return_opcode_def,FILTER_FLAT,MAP_FLAT,MAP_MAP_o,combinTheory.o_DEF]
QED

Triviality cfg_split_entry_opcodes:
  lookup_block pred.bb_label f.fn_blocks = SOME pred /\
  lookup_block target.bb_label f.fn_blocks = SOME target /\
  insert_split_supply s f pred target = (g,t) ==>
  MAP (\i. i.inst_opcode) (fn_entry_insts g) =
  MAP (\i. i.inst_opcode) (fn_entry_insts f)
Proof
  Cases_on `f.fn_blocks` >>
  simp[lookup_block_def,FIND_thm,insert_split_supply_def,LET_THM,
       AllCaseEqs(),PULL_EXISTS,fn_entry_insts_def,entry_block_def,replace_block_def] >>
  Cases_on `h.bb_label = pred.bb_label` >> Cases_on `h.bb_label = target.bb_label` >>
  fs[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ = g` (SUBST_ALL_TAC o SYM) >>
  fs[cfgNormSimTheory.subst_label_terminator_bb_label] >>
  gvs[supply_subst_terminator_opcodes,supply_update_phis_opcodes]
QED

Triviality cfg_scan_entry_opcodes:
  !bbs s f g changed rels t.
    find_and_split_supply snapshot f s bbs = SOME (g,changed,rels,t) ==>
    MAP (\i. i.inst_opcode) (fn_entry_insts g) =
    MAP (\i. i.inst_opcode) (fn_entry_insts f)
Proof
  Induct >> simp[find_and_split_supply_def,LET_THM,AllCaseEqs(),PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum (drule_then assume_tac) >> asm_simp_tac (srw_ss()) [] >>
  imp_res_tac venomExecPropsTheory.lookup_block_label >>
  irule cfg_split_entry_opcodes >> goal_assum (drule_at Any) >> metis_tac[]
QED

Triviality cfg_iter_entry_opcodes:
  !n s f g rels t. cfg_norm_iter_supply n s f = SOME (g,rels,t) ==>
  MAP (\i. i.inst_opcode) (fn_entry_insts g) =
  MAP (\i. i.inst_opcode) (fn_entry_insts f)
Proof
  Induct >> simp[cfg_norm_iter_supply_def,AllCaseEqs(),PULL_EXISTS] >>
  rpt strip_tac >> gvs[cfg_norm_round_supply_def] >>
  imp_res_tac cfg_scan_entry_opcodes >> metis_tac[]
QED

Triviality fmp_find_opcode:
  !is. IS_SOME (FIND (\i. i.inst_opcode = FMP_PARAM) is) <=>
    MEM FMP_PARAM (MAP (\i. i.inst_opcode) is)
Proof
  Induct >> simp[FIND_thm] >> rw[]
QED

Triviality user_param_filter_empty:
  FILTER (\i. i.inst_opcode = PARAM) is = [] <=>
  ~MEM PARAM (MAP (\i. i.inst_opcode) is)
Proof
  simp[FILTER_EQ_NIL,EVERY_MEM,MEM_MAP] >> metis_tac[]
QED

val return_shapes = ``\is. MAP (\i. (i.inst_opcode,LENGTH i.inst_operands))
  (FILTER (\i. is_raw_return_opcode i.inst_opcode) is)``;
val block_returns = ``\bb. ^return_shapes bb.bb_instructions``;
val fn_returns = ``\f. FLAT (MAP ^block_returns f.fn_blocks)``;
Triviality dft_block_list_invariant:
  (!bs lbl bb order. lookup_block lbl bs = SOME bb /\ P bs ==>
    P (replace_block lbl (dft_block order bb) bs)) /\
  P f.fn_blocks ==> P (dft_fn f).fn_blocks
Proof
  strip_tac >>
  sg `!n cfg lr fn trip. P (FST trip).dls_blocks ==>
    P (FST (FUNPOW (dft_loop_step cfg lr fn) n trip)).dls_blocks`
  >- (Induct >> simp[arithmeticTheory.FUNPOW_SUC] >> rpt strip_tac >>
      first_x_assum (drule_then (qspecl_then [`cfg`,`lr`,`fn`] assume_tac)) >>
      qabbrev_tac `cur = FUNPOW (dft_loop_step cfg lr fn) n trip` >>
      PairCases_on `cur` >> fs[dft_loop_step_def,LET_THM] >>
      Cases_on `cur2` >> Cases_on `cur1` >> fs[] >>
      pairarg_tac >> fs[] >> IF_CASES_TAC >> fs[] >>
      gvs[dft_process_one_def,LET_THM] >>
      Cases_on `lookup_block h cur0.dls_blocks` >> fs[] >>
      pairarg_tac >> fs[] >> pairarg_tac >> fs[] >>
      BasicProvers.every_case_tac >> gvs[GSYM replace_block_def] >>
      first_x_assum irule >> metis_tac[]) >>
  rewrite_tac[dft_fn_def,LET_THM] >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >> simp[]
QED

val pseudo_insts = ``\is. FILTER (\i. is_pseudo i.inst_opcode) is``;
val entry_pseudos = ``\bbs. case bbs of [] => [] | b::_ =>
  ^pseudo_insts b.bb_instructions``;

Triviality dft_block_pseudo_insts:
  ^pseudo_insts (dft_block order bb).bb_instructions =
  ^pseudo_insts bb.bb_instructions
Proof
  `^pseudo_insts (FILTER (\i. ~is_pseudo i.inst_opcode)
      (dft_block order bb).bb_instructions) = []` by simp[FILTER_EQ_NIL,MEM_FILTER,EVERY_MEM] >>
  pop_assum (mp_tac o REWRITE_RULE [dft_block_non_pseudos]) >>
  simp[dft_block_def,FILTER_APPEND,FILTER_FILTER]
QED

Triviality pseudo_opcode_membership:
  is_pseudo op ==>
  (MEM op (MAP (\i. i.inst_opcode) (^pseudo_insts is)) <=>
   MEM op (MAP (\i. i.inst_opcode) is))
Proof
  simp[MEM_MAP,MEM_FILTER] >> metis_tac[]
QED

Theorem dft_fn_param_signature_syntax_kept:
  !f g.
    dft_fn f = g ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = [])
Proof
  rpt strip_tac >>
  `^entry_pseudos (dft_fn f).fn_blocks = ^entry_pseudos f.fn_blocks` by
    (BETA_TAC >> irule (BETA_RULE (Q.INST [`P` |-> `\bs. ^entry_pseudos bs =
      ^entry_pseudos f.fn_blocks`] dft_block_list_invariant)) >> simp[] >>
     rpt gen_tac >> Cases_on `bs` >> simp[lookup_block_def,FIND_thm,replace_block_def] >>
     Cases_on `h.bb_label = lbl` >> simp[BETA_RULE dft_block_pseudo_insts] >>
     strip_tac >> gvs[]) >>
  qpat_x_assum `dft_fn f = g` (SUBST_ALL_TAC o SYM) >>
  Cases_on `f.fn_blocks` >> Cases_on `(dft_fn f).fn_blocks` >>
  gvs[fn_hidden_fmp_param_def,fn_user_param_insts_def,fn_entry_insts_def,entry_block_def,
      fmp_find_opcode,user_param_filter_empty] >>
  metis_tac[MAP,MEM,SIMP_RULE (srw_ss()) [is_pseudo_def]
    (Q.INST [`op` |-> `PARAM`] pseudo_opcode_membership),
    SIMP_RULE (srw_ss()) [is_pseudo_def]
    (Q.INST [`op` |-> `FMP_PARAM`] pseudo_opcode_membership)]
QED

Triviality wf_block_returns_last:
  bb_well_formed bb ==>
  ^block_returns bb = ^return_shapes [LAST bb.bb_instructions]
Proof
  strip_tac >> drule bb_well_formed_front_nonterminators >> strip_tac >>
  `!op. is_raw_return_opcode op ==> is_terminator op` by
    (rw[is_raw_return_opcode_def] >> simp[is_terminator_def]) >>
  `FILTER (\i. is_raw_return_opcode i.inst_opcode) (FRONT bb.bb_instructions) = []`
    by (fs[FILTER_EQ_NIL,EVERY_MEM] >> metis_tac[]) >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  BETA_TAC >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV
    [GSYM (MATCH_MP APPEND_FRONT_LAST (ASSUME ``bb.bb_instructions <> []``))])) >>
  PURE_REWRITE_TAC[FILTER_APPEND] >> simp[]
QED

val dft_block_good = ``\bb. bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)``;

Triviality dft_replace_returns:
  lookup_block lbl bs = SOME bb /\ ALL_DISTINCT (MAP (\b. b.bb_label) bs) /\
  EVERY ^dft_block_good bs ==>
  ALL_DISTINCT (MAP (\b. b.bb_label) (replace_block lbl (dft_block order bb) bs)) /\
  EVERY ^dft_block_good (replace_block lbl (dft_block order bb) bs) /\
  FLAT (MAP ^block_returns (replace_block lbl (dft_block order bb) bs)) =
  FLAT (MAP ^block_returns bs)
Proof
  strip_tac >> imp_res_tac venomExecPropsTheory.lookup_block_MEM >>
  imp_res_tac venomExecPropsTheory.lookup_block_label >>
  `^dft_block_good bb` by
    (qpat_assum `EVERY _ bs` (mp_tac o Q.SPEC `bb` o REWRITE_RULE [EVERY_MEM]) >>
     simp[EVERY_MEM]) >>
  `^dft_block_good (dft_block order bb)` by
    (simp[] >> metis_tac[dft_block_bb_well_formed,dft_block_inst_wf,dft_block_distinct_ids]) >>
  `(dft_block order bb).bb_label = lbl` by simp[dft_block_def] >>
  fs[] >> conj_tac >- (irule EVERY_replace_block_covered >> simp[]) >>
  irule FLAT_MAP_replace_block_unique >> simp[] >> qexists_tac `bb` >>
  simp[BETA_RULE wf_block_returns_last] >> metis_tac[dft_block_last]
QED

Theorem dft_fn_return_signature_syntax_kept:
  !f g.
    dft_fn f = g /\ wf_function f /\ fn_inst_wf f ==>
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
Proof
  rpt strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) f.fn_blocks) /\ EVERY ^dft_block_good f.fn_blocks` by
    (conj_tac >- fs[wf_function_def,fn_labels_def] >>
     simp[EVERY_MEM] >> rpt strip_tac
     >- fs[wf_function_def] >- metis_tac[fn_inst_wf_def] >>
     irule wf_fn_block_inst_ids_distinct >> metis_tac[]) >>
  `FLAT (MAP ^block_returns (dft_fn f).fn_blocks) = ^fn_returns f` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\bs.
      ALL_DISTINCT (MAP (\b. b.bb_label) bs) /\ EVERY ^dft_block_good bs /\
      FLAT (MAP ^block_returns bs) = ^fn_returns f`] dft_block_list_invariant)) >>
     simp[] >> metis_tac[BETA_RULE dft_replace_returns]) >>
  gvs[fn_return_insts_def,FILTER_FLAT,MAP_FLAT,MAP_MAP_o,combinTheory.o_DEF]
QED

Theorem cfg_norm_function_supply_param_signature_syntax_kept:
  !s f g relabels s'.
    cfg_norm_function_supply s f = SOME (g,relabels,s') ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = [])
Proof
  simp[cfg_norm_function_supply_def] >> rpt gen_tac >> strip_tac >>
  drule cfg_iter_entry_opcodes >>
  simp[fn_hidden_fmp_param_def,fn_user_param_insts_def,fmp_find_opcode,
       user_param_filter_empty]
QED

val label_supply = ``\s f. ALL_DISTINCT (fn_labels f) /\
  EVERY (\l. MEM l s.irs_used_labels) (fn_labels f)``;

Triviality cfg_fwd_used_labels:
  !vs s repls insts t. build_forwarding_assigns_supply s vs = (repls,insts,t) ==>
    t.irs_used_labels = s.irs_used_labels
Proof
  Induct >> simp[build_forwarding_assigns_supply_def,AllCaseEqs(),PULL_EXISTS,
                 fresh_inst_id_def] >>
  rpt strip_tac >> drule fresh_ir_var_contract >> strip_tac >>
  first_x_assum (drule_then mp_tac) >> simp[]
QED

Triviality cfg_split_used_labels:
  build_split_block_supply s pred target = (split,repls,t) ==>
  ~MEM split.bb_label s.irs_used_labels /\
  t.irs_used_labels = split.bb_label :: s.irs_used_labels
Proof
  simp[build_split_block_supply_def,LET_THM,AllCaseEqs(),PULL_EXISTS,
       fresh_inst_id_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ = split` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = t` (SUBST_ALL_TAC o SYM) >>
  drule fresh_ir_label_contract >> strip_tac >>
  drule cfg_fwd_used_labels >> fs[]
QED

Triviality cfg_return_shapes_map:
  !is. (!i. MEM i is ==> ^return_shapes [edit i] = ^return_shapes [i]) ==>
    ^return_shapes (MAP edit is) = ^return_shapes is
Proof
  Induct >> simp[DISJ_IMP_THM,FORALL_AND_THM] >> strip_tac >>
  Cases_on `is_raw_return_opcode h.inst_opcode` >>
  Cases_on `is_raw_return_opcode (edit h).inst_opcode` >> gvs[]
QED

Triviality cfg_return_block_updates:
  ^block_returns (subst_label_terminator old new bb) = ^block_returns bb /\
  ^block_returns (update_phis_for_split old new repls bb) = ^block_returns bb
Proof
  simp[subst_label_terminator_def,update_phis_for_split_def] >> conj_tac >>
  irule (BETA_RULE cfg_return_shapes_map) >> rpt strip_tac
  >- (Cases_on `is_terminator i.inst_opcode` >>
      Cases_on `is_raw_return_opcode i.inst_opcode` >> simp[subst_label_inst_def]) >>
  Cases_on `i.inst_opcode = PHI` >> simp[is_raw_return_opcode_def]
QED

Triviality cfg_insert_return_shapes:
  ^label_supply s f /\ MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
  insert_split_supply s f pred target = (g,t) ==>
  ^label_supply t g /\ ^fn_returns g = ^fn_returns f
Proof
  strip_tac >>
  drule insert_split_supply_labels >> strip_tac >>
  drule cfg_split_used_labels >> strip_tac >>
  conj_tac >- (fs[ALL_DISTINCT_APPEND,EVERY_MEM] >> metis_tac[]) >>
  `^block_returns split_bb = []` by
    (simp[FILTER_EQ_NIL,EVERY_MEM] >> rpt strip_tac >>
     drule (SIMP_RULE (srw_ss()) [EVERY_MEM] supply_split_opcodes) >>
     disch_then drule >> rw[] >> fs[is_raw_return_opcode_def]) >>
  gvs[insert_split_supply_def,LET_THM] >>
  qabbrev_tac `p = subst_label_terminator target.bb_label split_bb.bb_label pred` >>
  qabbrev_tac `m = replace_block pred.bb_label p f.fn_blocks` >>
  qabbrev_tac `b = if pred.bb_label = target.bb_label then p else target` >>
  `p.bb_label = pred.bb_label` by simp[Abbr `p`,subst_label_terminator_def] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) m) /\
   FLAT (MAP ^block_returns m) = ^fn_returns f` by
    (conj_tac >- fs[Abbr `m`,fn_labels_def,MAP_labels_replace_block] >>
     simp[Abbr `m`] >> irule FLAT_MAP_replace_block_unique >>
     fs[fn_labels_def] >> qexists_tac `pred` >>
     simp[Abbr `p`,BETA_RULE cfg_return_block_updates]) >>
  `MEM b m /\ b.bb_label = target.bb_label` by
    (simp[Abbr `b`,Abbr `m`] >> CASE_TAC >>
     metis_tac[MEM_replace_block_new,MEM_replace_block_other]) >>
  simp[] >>
  qpat_x_assum `FLAT (MAP _ m) = _` (PURE_REWRITE_TAC o single o SYM o BETA_RULE) >>
  irule FLAT_MAP_replace_block_unique >> simp[] >>
  qexists_tac `b` >> simp[BETA_RULE cfg_return_block_updates]
QED

Triviality cfg_scan_return_shapes:
  ^label_supply s f /\
  find_and_split_supply snapshot f s bbs = SOME (g,changed,rels,t) ==>
  ^label_supply t g /\ ^fn_returns g = ^fn_returns f
Proof
  mp_tac (Q.INST [`P` |-> `\s f t g _ _. ^label_supply s f ==>
    ^label_supply t g /\ ^fn_returns g = ^fn_returns f`]
    find_and_split_supply_induct) >>
  BETA_TAC >> impl_tac
  >- (simp[] >> rpt strip_tac >>
      drule_all (BETA_RULE cfg_insert_return_shapes) >> strip_tac >> fs[]) >>
  rpt strip_tac >> first_x_assum (drule_then mp_tac) >> simp[]
QED

Triviality cfg_iter_return_shapes:
  !n s f g rels t.
    ^label_supply s f /\ cfg_norm_iter_supply n s f = SOME (g,rels,t) ==>
    ^label_supply t g /\ ^fn_returns g = ^fn_returns f
Proof
  Induct >> simp[cfg_norm_iter_supply_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s f` >> gvs[] >>
  rename1 `cfg_norm_round_supply s f = SOME round_result` >>
  PairCases_on `round_result` >> gvs[] >>
  drule_all (REWRITE_RULE [GSYM cfg_norm_round_supply_def]
    (BETA_RULE (Q.INST [`snapshot` |-> `f`,`bbs` |-> `f.fn_blocks`]
      cfg_scan_return_shapes))) >> strip_tac >>
  Cases_on `round_result1` >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem cfg_norm_function_supply_return_signature_syntax_kept:
  !s f g relabels s'.
    cfg_norm_function_supply s f = SOME (g,relabels,s') /\
    wf_function f /\ ir_supply_covers_fn s f ==>
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
Proof
  rpt strip_tac >>
  `^label_supply s f` by
    (fs[wf_function_def,ir_supply_covers_fn_def,fn_ir_labels_def,
        fn_labels_def,list_subset_def,EVERY_MEM,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
     metis_tac[block_ir_labels_def,MEM]) >>
  fs[cfg_norm_function_supply_def] >>
  drule_all (BETA_RULE cfg_iter_return_shapes) >>
  simp[fn_return_insts_def,FILTER_FLAT,MAP_FLAT,MAP_MAP_o,combinTheory.o_DEF]
QED
