(* Scratch: what fmp_signature_syntax_wf_cong reads is kept by the passes that
   run after FmpPrune.  Statements only.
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
Libs
  pairLib

Theorem remove_unused_function_signature_syntax_kept:
  !f g.
    remove_unused_function f = g ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = []) /\
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
Proof
  cheat (* statement only *)
QED

Theorem sue_expand_function_supply_signature_syntax_kept:
  !s f g s'.
    sue_expand_function_supply s f = (g,s') /\ wf_function f ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = []) /\
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
Proof
  cheat (* statement only *)
QED

Theorem dft_fn_param_signature_syntax_kept:
  !f g.
    dft_fn f = g ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = [])
Proof
  cheat (* statement only *)
QED

Theorem dft_fn_return_signature_syntax_kept:
  !f g.
    dft_fn f = g /\ wf_function f /\ fn_inst_wf f ==>
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
Proof
  cheat (* statement only *)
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

val return_shapes = ``\is. MAP (\i. (i.inst_opcode,LENGTH i.inst_operands))
  (FILTER (\i. is_raw_return_opcode i.inst_opcode) is)``;
val block_returns = ``\bb. ^return_shapes bb.bb_instructions``;
val fn_returns = ``\f. FLAT (MAP ^block_returns f.fn_blocks)``;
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
