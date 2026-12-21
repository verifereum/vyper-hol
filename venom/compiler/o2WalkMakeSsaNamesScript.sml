Theory o2WalkMakeSsaNames
Ancestors
  makeSsaDefs makeSsaCurrentProps makeSsaCurrentInduct
  irSupply venomInst venomWf venomFnScheduleRunner list rich_list arithmetic

(* The supply always stops at its first free candidate. Its fuel can
   differ when reserved names outside the mint prefix are filtered out. *)
Theorem seek_fresh_name_agree[local]:
  !fuel other n used xs.
    (!k. MEM (fresh_name_candidate px k) used <=>
         MEM (fresh_name_candidate px k) xs) /\
    ~MEM (FST (seek_fresh_name px used n fuel)) used /\
    ~MEM (FST (seek_fresh_name px xs n other)) xs ==>
    seek_fresh_name px used n fuel = seek_fresh_name px xs n other
Proof
  Induct_on `fuel` >> Cases_on `other` >>
  simp[seek_fresh_name_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM (fresh_name_candidate px n) used` >>
  gvs[] >> metis_tac[]
QED

Theorem fresh_ir_var_filter[local]:
  (!v. isPREFIX "formal_var_" v ==> P v) /\ fresh_ir_var s = (v,t) ==>
  fresh_ir_var (s with irs_used_vars := FILTER P s.irs_used_vars) =
    (v,t with irs_used_vars := FILTER P t.irs_used_vars)
Proof
  strip_tac >>
  `!k. P (fresh_name_candidate "formal_var_" k)` by
    (rpt strip_tac >> first_x_assum irule >>
     simp[fresh_name_candidate_def, IS_PREFIX_APPEND, Excl "isPREFIX"]) >>
  `seek_fresh_name "formal_var_" s.irs_used_vars s.irs_next_var
        (LENGTH s.irs_used_vars) =
   seek_fresh_name "formal_var_" (FILTER P s.irs_used_vars) s.irs_next_var
        (LENGTH (FILTER P s.irs_used_vars))` by
    (irule seek_fresh_name_agree >> simp[MEM_FILTER, seek_fresh_name_fresh]) >>
  drule fresh_ir_var_contract >> strip_tac >>
  `P v` by metis_tac[IS_PREFIX_APPEND] >>
  qpat_x_assum `fresh_ir_var s = _` mp_tac >>
  simp[fresh_ir_var_def] >>
  qpat_x_assum `seek_fresh_name _ _ _ _ = seek_fresh_name _ _ _ _`
    (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  Cases_on `seek_fresh_name "formal_var_" s.irs_used_vars s.irs_next_var
               (LENGTH s.irs_used_vars)` >>
  simp[] >> strip_tac >> gvs[ir_supply_component_equality]
QED

Theorem mssa_filter_insert_step[local]:
  !fs s var pm li bbs rest hp bbs' rest' hp' s'.
    process_frontiers_supply s var pm li bbs rest hp fs =
      (bbs',rest',hp',s') ==>
    process_frontiers_supply (s with irs_used_vars := FILTER P s.irs_used_vars)
      var pm li bbs rest hp fs =
      (bbs',rest',hp',s' with irs_used_vars := FILTER P s'.irs_used_vars)
Proof
  Induct >> simp[process_frontiers_supply_def] >> rpt gen_tac >>
  rpt CASE_TAC >> simp[fresh_inst_id_def] >> strip_tac >>
  first_x_assum drule >> simp[fresh_inst_id_def, ir_supply_fupdcanon]
QED

Theorem mssa_filter_insert_var[local]:
  !s var df pm li bbs wl hp bbs' s'.
    insert_phis_for_var_supply s var df pm li bbs wl hp = (bbs',s') ==>
    insert_phis_for_var_supply (s with irs_used_vars := FILTER P s.irs_used_vars)
      var df pm li bbs wl hp =
      (bbs',s' with irs_used_vars := FILTER P s'.irs_used_vars)
Proof
  recInduct insert_phis_for_var_supply_ind >> rpt conj_tac >> rpt gen_tac
  >- simp[insert_phis_for_var_supply_def] >>
  strip_tac >> rpt gen_tac >>
  simp[Once insert_phis_for_var_supply_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  drule mssa_filter_insert_step >> strip_tac >>
  simp[Once insert_phis_for_var_supply_def] >>
  first_x_assum drule_all >> simp[]
QED

Theorem mssa_filter_insert[local]:
  !defs s df pm li bbs bbs' s'.
    add_phi_nodes_supply s df pm li bbs defs = (bbs',s') ==>
    add_phi_nodes_supply (s with irs_used_vars := FILTER P s.irs_used_vars)
      df pm li bbs defs = (bbs',s' with irs_used_vars := FILTER P s'.irs_used_vars)
Proof
  Induct >> simp[add_phi_nodes_supply_def] >>
  gen_tac >> PairCases_on `h` >> simp[add_phi_nodes_supply_def] >>
  rpt gen_tac >> pairarg_tac >> gvs[] >> strip_tac >>
  drule mssa_filter_insert_var >> simp[]
QED

Theorem mssa_filter_push[local]:
  (!v. isPREFIX "formal_var_" v ==> P v) /\
  push_current_name s rs v = (rs',s',name) ==>
  push_current_name (s with irs_used_vars := FILTER P s.irs_used_vars) rs v =
    (rs',s' with irs_used_vars := FILTER P s'.irs_used_vars,name)
Proof
  PairCases_on `rs` >> simp[push_current_name_def, Excl "isPREFIX"] >>
  IF_CASES_TAC >> gvs[Excl "isPREFIX"] >>
  Cases_on `fresh_ir_var s` >> strip_tac >>
  drule_all fresh_ir_var_filter >> gvs[Excl "isPREFIX"]
QED

Theorem mssa_filter_outputs[local]:
  !vs s rs rs' s' outs.
    (!v. isPREFIX "formal_var_" v ==> P v) /\
    rename_current_outputs s rs vs = (rs',s',outs) ==>
    rename_current_outputs (s with irs_used_vars := FILTER P s.irs_used_vars)
      rs vs = (rs',s' with irs_used_vars := FILTER P s'.irs_used_vars,outs)
Proof
  Induct >> simp[rename_current_outputs_def, Excl "isPREFIX"] >> rpt gen_tac >>
  pairarg_tac >> gvs[Excl "isPREFIX"] >> pairarg_tac >> gvs[Excl "isPREFIX"] >>
  strip_tac >> drule_all mssa_filter_push >> strip_tac >> gvs[Excl "isPREFIX"] >>
  first_x_assum drule_all >> simp[Excl "isPREFIX"]
QED

Theorem mssa_filter_inst[local]:
  (!v. isPREFIX "formal_var_" v ==> P v) /\
  rename_current_inst s rs inst = (rs',s',inst') ==>
  rename_current_inst (s with irs_used_vars := FILTER P s.irs_used_vars)
    rs inst = (rs',s' with irs_used_vars := FILTER P s'.irs_used_vars,inst')
Proof
  simp[rename_current_inst_def, Excl "isPREFIX"] >> IF_CASES_TAC >> simp[Excl "isPREFIX"] >>
  pairarg_tac >> gvs[Excl "isPREFIX"] >> strip_tac >>
  drule_all mssa_filter_outputs >> gvs[Excl "isPREFIX"]
QED

Theorem mssa_filter_insts[local]:
  !xs s rs rs' s' ys.
    (!v. isPREFIX "formal_var_" v ==> P v) /\
    rename_current_block_insts s rs xs = (rs',s',ys) ==>
    rename_current_block_insts (s with irs_used_vars := FILTER P s.irs_used_vars)
      rs xs = (rs',s' with irs_used_vars := FILTER P s'.irs_used_vars,ys)
Proof
  Induct >> simp[rename_current_block_insts_def, Excl "isPREFIX"] >> rpt gen_tac >>
  pairarg_tac >> gvs[Excl "isPREFIX"] >> pairarg_tac >> gvs[Excl "isPREFIX"] >>
  strip_tac >> drule_all mssa_filter_inst >> strip_tac >> gvs[Excl "isPREFIX"] >>
  first_x_assum drule_all >> simp[Excl "isPREFIX"]
QED

Theorem mssa_filter_tree[local]:
  (!t s rs bbs sm ctrs s' bbs'.
     (!v. isPREFIX "formal_var_" v ==> P v) /\
     rename_current_blocks s rs bbs sm t = (ctrs,s',bbs') ==>
     rename_current_blocks (s with irs_used_vars := FILTER P s.irs_used_vars)
       rs bbs sm t = (ctrs,s' with irs_used_vars := FILTER P s'.irs_used_vars,bbs')) /\
  (!ts s ctrs stacks bbs sm ctrs' s' bbs'.
     (!v. isPREFIX "formal_var_" v ==> P v) /\
     rename_current_children s ctrs stacks bbs sm ts = (ctrs',s',bbs') ==>
     rename_current_children (s with irs_used_vars := FILTER P s.irs_used_vars)
       ctrs stacks bbs sm ts =
       (ctrs',s' with irs_used_vars := FILTER P s'.irs_used_vars,bbs'))
Proof
  ho_match_mp_tac current_dom_tree_induction >> rpt conj_tac
  >- (rpt strip_tac >> gvs[rename_current_blocks_def, AllCaseEqs(), Excl "isPREFIX"] >>
      `?a b c. rename_current_block_insts s rs bb.bb_instructions = (a,b,c)`
        by metis_tac[pairTheory.PAIR] >>
      drule_all mssa_filter_insts >> gvs[Excl "isPREFIX"] >>
      first_x_assum drule_all >> simp[Excl "isPREFIX"])
  >- simp[rename_current_blocks_def, Excl "isPREFIX"] >>
  rpt strip_tac >> gvs[rename_current_blocks_def, Excl "isPREFIX"] >>
  `?a b c. rename_current_blocks s (ctrs,stacks) bbs sm t = (a,b,c)`
    by metis_tac[pairTheory.PAIR] >> gvs[Excl "isPREFIX"] >>
  first_x_assum drule_all >> simp[Excl "isPREFIX"] >>
  first_x_assum drule_all >> simp[Excl "isPREFIX"]
QED

Theorem mssa_filter_supply[local]:
  (!v. isPREFIX "formal_var_" v ==> P v) /\
  make_ssa_current_fn s fn = (g,t) ==>
  make_ssa_current_fn (s with irs_used_vars := FILTER P s.irs_used_vars) fn =
    (g,t with irs_used_vars := FILTER P t.irs_used_vars)
Proof
  simp[make_ssa_current_fn_def, Excl "isPREFIX"] >> CASE_TAC >> simp[Excl "isPREFIX"] >>
  pairarg_tac >> gvs[Excl "isPREFIX"] >> pairarg_tac >> gvs[Excl "isPREFIX"] >>
  strip_tac >>
  drule mssa_filter_insert >> strip_tac >>
  drule_all (cj 1 mssa_filter_tree) >> simp[Excl "isPREFIX"]
QED

Theorem make_ssa_walk_var_origin:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,t) /\ MEM v (fn_ir_vars g) ==>
  MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v
Proof
  strip_tac >>
  qabbrev_tac `P = \x. MEM x (fn_ir_vars fn) \/ isPREFIX "formal_var_" x` >>
  `!x. isPREFIX "formal_var_" x ==> P x` by simp[Abbr `P`, Excl "isPREFIX"] >>
  qabbrev_tac `s0 = s with irs_used_vars := FILTER P s.irs_used_vars` >>
  qabbrev_tac `t0 = t with irs_used_vars := FILTER P t.irs_used_vars` >>
  `make_ssa_current_fn s0 fn = (g,t0)` by
    (unabbrev_all_tac >> irule mssa_filter_supply >> simp[Excl "isPREFIX"]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
   ALL_DISTINCT (fn_ir_inst_ids fn)` by
    (pure_rewrite_tac[fn_ir_inst_ids_def, lambdify block_ir_inst_ids_def] >>
     fs[wf_function_def, fn_labels_def, fn_inst_ids_distinct_def]) >>
  `ir_supply_inst_ok s0 /\
   EVERY (\id. MEM id s0.irs_used_inst_ids) (fn_ir_inst_ids fn) /\
   ssa_vars_covered s0 (fn_ir_vars fn)` by
    (fs[Abbr `s0`, Abbr `P`, ir_supply_inst_ok_def, ssa_vars_covered_def,
        ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, MEM_FILTER]) >>
  `ssa_vars_covered t0 (fn_ir_vars g)` by metis_tac[make_ssa_current_fn_supply_ok] >>
  fs[Abbr `t0`, ssa_vars_covered_def, EVERY_MEM, MEM_FILTER] >>
  `P v` by metis_tac[] >>
  gvs[Abbr `P`]
QED
