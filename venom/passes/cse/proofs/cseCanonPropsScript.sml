Theory cseCanonProps
Ancestors cseDefs availExprDefs availExprProofs availOverwriteProofs
          dfOverwriteProofs
          dfAnalyzeDefs dfAnalyzeProofs dfAnalyzeProps
          worklistWfProofs worklistProps cfgAnalysisProps venomExecProofs
          analysisSimProofsBase analysisSimProps
  cfgCorrectnessProof cfgHelpers

Theorem canonical_id_update:
 !c k r a. canonical_id (c |+ (k,r)) a =
 if a = k then r else canonical_id c a
Proof
 simp[canonical_id_def, finite_mapTheory.FLOOKUP_UPDATE] >>
 rpt gen_tac >> Cases_on `a = k` >> simp[]
QED

(* Collision boundaries include raw identity fallback, not only map keys. *)
Theorem canonical_id_update_collision_away:
 !c i r a b. a <> i /\ b <> i ==>
 (canonical_id (c |+ (i,r)) a = canonical_id (c |+ (i,r)) b <=>
  canonical_id c a = canonical_id c b)
Proof
 simp[canonical_id_update]
QED

Theorem canonical_id_update_collision_key:
 !c i j k. k <> i ==>
 (canonical_id (c |+ (i,canonical_id c j)) i =
  canonical_id (c |+ (i,canonical_id c j)) k <=>
  canonical_id c j = canonical_id c k)
Proof
 simp[canonical_id_update]
QED

Theorem operand_producer_terminal:
 !d seen op k. operand_producer d seen op = SOME k ==>
 ?v inst. FLOOKUP d.dfg_defs v = SOME inst /\ inst.inst_id = k /\
 (inst.inst_opcode <> ASSIGN \/ ~(?arg. inst.inst_operands = [arg]))
Proof
 recInduct operand_producer_ind >> rpt strip_tac >>
 gvs[Once operand_producer_def, AllCaseEqs()] >>
 metis_tac[listTheory.NOT_CONS_NIL, listTheory.CONS_11]
QED

Theorem operand_producer_none_leaf_aux[local]:
 !d visited op. !seen.
 set seen = visited /\ operand_producer d visited op = NONE ==>
 (?w. mk_operand_expr d seen op = ExprLit w) \/
 (?l. mk_operand_expr d seen op = ExprLabel l) \/
 (?v. mk_operand_expr d seen op = ExprVar v)
Proof
 recInduct operand_producer_ind >> rpt strip_tac >>
 gvs[Once operand_producer_def, AllCaseEqs()] >>
 simp[availExprDefsTheory.mk_operand_expr_def,
      dfgDefsTheory.dfg_get_def_def] >>
 Cases_on `is_pseudo ASSIGN` >> simp[] >>
 first_x_assum (qspec_then `v::seen` mp_tac) >> simp[]
QED

Theorem operand_producer_none_leaf:
 !d seen op. operand_producer d (set seen) op = NONE ==>
 (?w. mk_operand_expr d seen op = ExprLit w) \/
 (?l. mk_operand_expr d seen op = ExprLabel l) \/
 (?v. mk_operand_expr d seen op = ExprVar v)
Proof
 metis_tac[operand_producer_none_leaf_aux]
QED

Theorem operand_producer_none_leaf_empty:
 !d op. operand_producer d {} op = NONE ==>
 (?w. mk_operand_expr d [] op = ExprLit w) \/
 (?l. mk_operand_expr d [] op = ExprLabel l) \/
 (?v. mk_operand_expr d [] op = ExprVar v)
Proof
 rpt strip_tac >>
 qspecl_then [`d`, `[]`, `op`] mp_tac operand_producer_none_leaf >> simp[]
QED

(* Syntactic instruction-point paths include the block-end point. *)
Inductive cse_static_trace:
 (!entry bb. fn_entry_label fn = SOME entry /\
   lookup_block entry fn.fn_blocks = SOME bb ==>
   cse_static_trace fn [(entry,0)]) /\
 (!ps lbl k bb. cse_static_trace fn ps /\ LAST ps = (lbl,k) /\
   lookup_block lbl fn.fn_blocks = SOME bb /\ k < LENGTH bb.bb_instructions ==>
   cse_static_trace fn (ps ++ [(lbl,SUC k)])) /\
 (!ps lbl bb next nb. cse_static_trace fn ps /\
   LAST ps = (lbl,LENGTH bb.bb_instructions) /\
   lookup_block lbl fn.fn_blocks = SOME bb /\ fn_cfg_edge fn lbl next /\
   lookup_block next fn.fn_blocks = SOME nb ==>
   cse_static_trace fn (ps ++ [(next,0)]))
End

Definition cse_point_has_id_def:
 cse_point_has_id fn (lbl,k) id <=>
 ?bb. lookup_block lbl fn.fn_blocks = SOME bb /\
      k < LENGTH bb.bb_instructions /\ (EL k bb.bb_instructions).inst_id = id
End

Definition cse_path_preorder_def:
 cse_path_preorder fn a b <=>
 !ps p. cse_static_trace fn ps /\ LAST ps = p /\ cse_point_has_id fn p b ==>
        ?q. MEM q ps /\ cse_point_has_id fn q a
End

Theorem cse_static_trace_advance[local]:
 !k lbl bb ps. cse_static_trace fn ps /\ LAST ps = (lbl,0) /\ lookup_block lbl fn.fn_blocks = SOME bb /\ k <= LENGTH bb.bb_instructions ==>
 ?qs. cse_static_trace fn qs /\ LAST qs = (lbl,k)
Proof
 Induct >> simp[] >> rpt strip_tac >- metis_tac[] >>
 `k <= LENGTH bb.bb_instructions` by decide_tac >>
 first_x_assum drule_all >> strip_tac >>
 qexists_tac `qs ++ [(lbl,SUC k)]` >>
 simp[rich_listTheory.LAST_APPEND_NOT_NIL] >>
 irule (el 2 (CONJUNCTS (SPEC_ALL cse_static_trace_rules))) >>
 metis_tac[arithmeticTheory.LESS_EQ]
QED

Theorem cse_static_trace_at:
 wf_function fn /\ fn_reachable fn lbl /\ lookup_block lbl fn.fn_blocks = SOME bb /\ k <= LENGTH bb.bb_instructions ==>
 ?ps. cse_static_trace fn ps /\ LAST ps = (lbl,k)
Proof
 strip_tac >>
 `?ps. cse_static_trace fn ps /\ LAST ps = (lbl,0)` suffices_by
   metis_tac[cse_static_trace_advance] >>
 fs[venomWfTheory.fn_reachable_def] >>
 qabbrev_tac `reaches = λlabel. ?ps. cse_static_trace fn ps /\ LAST ps = (label,0)` >>
 `reaches lbl` suffices_by fs[Abbr `reaches`] >>
 irule (Q.ISPECL [`venomWf$fn_cfg_edge fn`, `reaches:string -> bool`, `entry:string`]
    relationTheory.RTC_ALT_RIGHT_INDUCT) >>
 qexistsl [`entry`, `fn`] >> simp[Abbr `reaches`] >> conj_tac
 >- (`?eb. lookup_block entry fn.fn_blocks = SOME eb` by
       (irule venomWfPropsTheory.fn_reachable_has_block >>
        simp[venomWfTheory.fn_reachable_def] >> metis_tac[relationTheory.RTC_REFL]) >>
     qexists_tac `[(entry,0)]` >> simp[] >>
     metis_tac[cse_static_trace_rules]) >>
 rpt strip_tac >>
 drule_all venomWfPropsTheory.fn_cfg_edge_target_block >> strip_tac >>
 `?ab. lookup_block y fn.fn_blocks = SOME ab` by
   (fs[venomWfTheory.fn_cfg_edge_def] >>
    metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
 `?qs. cse_static_trace fn qs /\ LAST qs = (y,LENGTH ab.bb_instructions)` by
   metis_tac[cse_static_trace_advance, arithmeticTheory.LESS_EQ_REFL] >>
 qexists_tac `qs ++ [(z,0)]` >>
 simp[rich_listTheory.LAST_APPEND_NOT_NIL] >> metis_tac[cse_static_trace_rules]
QED

Theorem cse_static_trace_nonempty:
 !fn ps. cse_static_trace fn ps ==> ps <> []
Proof
 gen_tac >> ho_match_mp_tac cse_static_trace_ind >> simp[]
QED

Theorem cse_static_trace_points:
 !fn ps. cse_static_trace fn ps ==>
 !lbl k. MEM (lbl,k) ps ==>
 ?bb. lookup_block lbl fn.fn_blocks = SOME bb /\ k <= LENGTH bb.bb_instructions
Proof
 gen_tac >> ho_match_mp_tac cse_static_trace_ind >> simp[] >> rpt strip_tac >> gvs[] >>
 metis_tac[arithmeticTheory.LESS_OR_EQ, arithmeticTheory.LESS_EQ]
QED

Theorem cse_path_preorder_reflexive:
 reflexive (cse_path_preorder fn)
Proof
 simp[relationTheory.reflexive_def, cse_path_preorder_def] >> rpt strip_tac >>
 qexists_tac `LAST ps` >> simp[] >>
 drule cse_static_trace_nonempty >>
 Cases_on `ps` >> simp[rich_listTheory.MEM_LAST]
QED

Theorem cse_static_trace_front:
 cse_static_trace fn ps /\ 1 < LENGTH ps ==> cse_static_trace fn (FRONT ps)
Proof
 strip_tac >>
 qpat_x_assum `cse_static_trace fn ps`
   (strip_assume_tac o ONCE_REWRITE_RULE [cse_static_trace_cases]) >>
 gvs[] >>
 gvs[GSYM rich_listTheory.SNOC_APPEND, listTheory.FRONT_SNOC]
QED

Theorem cse_static_trace_prefix:
 !post pre. cse_static_trace fn (pre ++ post) /\ pre <> [] ==>
 cse_static_trace fn pre
Proof
 Induct_on `post` using rich_listTheory.SNOC_INDUCT >- simp[] >>
 rpt strip_tac >> first_x_assum irule >> simp[] >>
 `cse_static_trace fn (FRONT (SNOC x (pre ++ post)))` by
   (irule cse_static_trace_front >> gvs[rich_listTheory.SNOC_APPEND, listTheory.APPEND_ASSOC] >>
    Cases_on `pre` >> gvs[]) >>
 fs[listTheory.FRONT_SNOC]
QED

Theorem cse_static_trace_member_prefix:
 cse_static_trace fn ps /\ MEM p ps ==>
 ?pre post. ps = pre ++ post /\ pre <> [] /\ LAST pre = p /\
            cse_static_trace fn pre
Proof
 rpt strip_tac >>
 fs[listTheory.MEM_SPLIT] >>
 qexistsl_tac [`l1 ++ [p]`, `l2`] >>
 simp[listTheory.APPEND_ASSOC] >>
 irule cse_static_trace_prefix >> simp[] >>
 qexists_tac `l2` >> fs[listTheory.APPEND_ASSOC]
QED

Theorem cse_path_preorder_transitive:
 transitive (cse_path_preorder fn)
Proof
 rw[relationTheory.transitive_def, cse_path_preorder_def] >>
 `?q. MEM q ps /\ cse_point_has_id fn q y` by metis_tac[] >>
 drule_all cse_static_trace_member_prefix >> rpt strip_tac >>
 `?r. MEM r pre /\ cse_point_has_id fn r x` by metis_tac[] >>
 qexists_tac `r` >> simp[]
QED

Theorem cse_path_preorder_occurrence:
 cse_path_preorder fn a b /\ cse_static_trace fn ps /\
 cse_point_has_id fn (LAST ps) b ==>
 ?pre post lbl k bb.
   ps = pre ++ post /\ pre <> [] /\ LAST pre = (lbl,k) /\
   cse_static_trace fn pre /\
   lookup_block lbl fn.fn_blocks = SOME bb /\
   k < LENGTH bb.bb_instructions /\
   (EL k bb.bb_instructions).inst_id = a
Proof
 rw[cse_path_preorder_def] >>
 `?q. MEM q ps /\ cse_point_has_id fn q a` by metis_tac[] >>
 drule_all cse_static_trace_member_prefix >> rpt strip_tac >>
 Cases_on `q` >> fs[cse_point_has_id_def] >> metis_tac[]
QED

Theorem cse_static_trace_reachable:
 !fn ps. cse_static_trace fn ps ==> wf_function fn ==>
 !lbl k. MEM (lbl,k) ps ==> MEM lbl (cfg_analyze fn).cfg_dfs_pre
Proof
 gen_tac >> ho_match_mp_tac cse_static_trace_strongind >> rpt conj_tac
 >- (rpt gen_tac >> strip_tac >> strip_tac >>
     gvs[venomInstTheory.fn_entry_label_def] >> Cases_on `entry_block fn` >> gvs[] >>
     drule cfg_analyze_preorder_entry_first >>
     Cases_on `(cfg_analyze fn).cfg_dfs_pre` >> simp[]) 
 >- (rpt strip_tac >> gvs[] >>
     metis_tac[cse_static_trace_nonempty, rich_listTheory.MEM_LAST, listTheory.list_CASES]) >>
 rpt strip_tac >> gvs[] >- metis_tac[] >>
 rename1 `MEM next (cfg_analyze fn).cfg_dfs_pre` >>
 `MEM (lbl,LENGTH bb.bb_instructions) ps` by
   metis_tac[cse_static_trace_nonempty, rich_listTheory.MEM_LAST, listTheory.list_CASES] >>
 `MEM lbl (cfg_analyze fn).cfg_dfs_pre` by metis_tac[] >>
 `MEM next (cfg_succs_of (cfg_analyze fn) lbl)` by
   (gvs[venomWfTheory.fn_cfg_edge_def] >>
    irule (SIMP_RULE (srw_ss()) [LET_THM] cfgHelpersTheory.bb_succs_in_cfg_succs) >>
    fs[venomWfTheory.wf_function_def]) >>
 drule cfg_dfs_pre_succs_closed >> simp[listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem cse_point_has_id_injective:
 !fn p q id. wf_function fn /\ cse_point_has_id fn p id /\
 cse_point_has_id fn q id ==> p = q
Proof
 rpt gen_tac >> PairCases_on `p` >> PairCases_on `q` >>
 strip_tac >> fs[cse_point_has_id_def] >>
 `MEM bb fn.fn_blocks /\ MEM bb' fn.fn_blocks` by
   metis_tac[lookup_block_MEM] >>
 `MEM id (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM id (MAP (\i. i.inst_id) bb'.bb_instructions)` by
   (simp[listTheory.MEM_MAP] >> metis_tac[listTheory.EL_MEM]) >>
 `?pre post. fn.fn_blocks = pre ++ bb::post` by metis_tac[listTheory.MEM_SPLIT] >>
 fs[venomWfTheory.wf_function_def, venomWfTheory.fn_inst_ids_distinct_def,
    listTheory.MAP_APPEND, listTheory.FLAT_APPEND, listTheory.ALL_DISTINCT_APPEND]
 >- (`MEM id (FLAT (MAP (\b. MAP (\i. i.inst_id) b.bb_instructions) pre))` by
       (simp_tac bool_ss [listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
        qexists_tac `MAP (\i. i.inst_id) bb'.bb_instructions` >>
        simp[] >> qexists_tac `bb'` >> simp[]) >> metis_tac[])
 >- (conj_tac >- metis_tac[lookup_block_label] >>
     gvs[] >> metis_tac[listTheory.ALL_DISTINCT_EL_IMP, listTheory.EL_MAP, listTheory.LENGTH_MAP]) >>
 `MEM id (FLAT (MAP (\b. MAP (\i. i.inst_id) b.bb_instructions) post))` by
   (simp_tac bool_ss [listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
    qexists_tac `MAP (\i. i.inst_id) bb'.bb_instructions` >>
        simp[] >> qexists_tac `bb'` >> simp[]) >> metis_tac[]
QED

Theorem cse_first_matching_point[local]:
 !ps. (?p. MEM p ps /\ cse_point_has_id fn p a) ==>
 ?pre p post. ps = pre ++ [p] ++ post /\ cse_point_has_id fn p a /\
   EVERY (\q. ~cse_point_has_id fn q a) pre
Proof
 Induct >- simp[] >> gen_tac >> disch_tac >> Cases_on `cse_point_has_id fn h a`
 >- (qexistsl_tac [`[]`, `h`, `ps`] >> simp[]) >>
 `?p. MEM p ps /\ cse_point_has_id fn p a` by (fs[] >> metis_tac[]) >>
 qpat_x_assum `_ ==> ?pre p post. _` mp_tac >>
 (impl_tac >- metis_tac[]) >> strip_tac >>
 qexistsl_tac [`h::pre`, `p'`, `post`] >> simp[]
QED

Theorem cse_static_trace_first_id:
 cse_static_trace fn ps /\ cse_point_has_id fn (LAST ps) a ==>
 ?pre p. cse_static_trace fn (pre ++ [p]) /\ cse_point_has_id fn p a /\
         EVERY (\q. ~cse_point_has_id fn q a) pre
Proof
 strip_tac >>
 `?p. MEM p ps /\ cse_point_has_id fn p a` by
   metis_tac[cse_static_trace_nonempty, rich_listTheory.MEM_LAST, listTheory.list_CASES] >>
 qspec_then `ps` mp_tac cse_first_matching_point >>
 (impl_tac >- metis_tac[]) >> strip_tac >>
 qexistsl_tac [`pre`, `p'`] >> simp[] >>
 irule cse_static_trace_prefix >> simp[] >>
 qexists_tac `post` >> gvs[listTheory.APPEND_ASSOC]
QED

Theorem cse_static_trace_splice:
 !tail pre p stem.
 cse_static_trace fn (pre ++ p::tail) /\ cse_static_trace fn stem /\
 LAST stem = p ==> cse_static_trace fn (stem ++ tail)
Proof
 Induct_on `tail` using rich_listTheory.SNOC_INDUCT
 >- simp[] >>
 rpt strip_tac >>
 `cse_static_trace fn (pre ++ p::tail)` by
   (irule cse_static_trace_prefix >>
    conj_tac >- (Cases_on `pre` >> simp[listTheory.APPEND]) >>
    qexists `[x]` >>
    metis_tac[rich_listTheory.SNOC_APPEND, listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
 `cse_static_trace fn (stem ++ tail)` by metis_tac[] >>
 qpat_x_assum `cse_static_trace fn (pre ++ p::SNOC x tail)`
   (strip_assume_tac o PURE_ONCE_REWRITE_RULE [cse_static_trace_cases]) >>
 gvs[rich_listTheory.SNOC_APPEND, listTheory.APPEND_ASSOC] >>
 Cases_on `tail` >>
 gvs[listTheory.APPEND, rich_listTheory.LAST_APPEND_NOT_NIL] >>
 FIRST [irule (cj 2 cse_static_trace_rules),
        irule (cj 3 cse_static_trace_rules)] >>
 simp[] >> qexists `bb` >> simp[]
QED

Theorem cse_static_trace_first_predecessor_excludes[local]:
 wf_function fn /\ cse_static_trace fn (left ++ [p]) /\
 cse_point_has_id fn p d /\ ~MEM p left /\ cse_path_preorder fn d a ==>
 ~(?q. MEM q left /\ cse_point_has_id fn q a)
Proof
 strip_tac >> strip_tac >>
 `cse_static_trace fn left` by
   (irule cse_static_trace_prefix >>
    conj_tac >- (Cases_on `left` >> gvs[]) >>
    qexists `[p]` >> simp[]) >>
 drule_all cse_static_trace_member_prefix >> strip_tac >>
 `?r. MEM r pre /\ cse_point_has_id fn r d` by
   metis_tac[cse_path_preorder_def] >>
 `r = p` by metis_tac[cse_point_has_id_injective] >>
 gvs[listTheory.MEM_APPEND]
QED

Theorem cse_path_preorder_suffix_crossing:
 wf_function fn /\ cse_static_trace fn (pre ++ p::tail) /\
 cse_point_has_id fn p d /\ cse_path_preorder fn d a /\ d <> a /\
 cse_path_preorder fn a c /\ cse_point_has_id fn (LAST (p::tail)) c ==>
 ?q. MEM q tail /\ cse_point_has_id fn q a
Proof
 strip_tac >>
 `MEM p (pre ++ p::tail)` by simp[listTheory.MEM_APPEND] >>
 `?left right. pre ++ p::tail = left ++ p::right /\ ~MEM p left` by
   (qpat_x_assum `MEM p (pre ++ p::tail)`
      (strip_assume_tac o PURE_ONCE_REWRITE_RULE [listTheory.MEM_SPLIT_APPEND_first]) >>
    qexistsl [`pfx`, `sfx`] >> gvs[listTheory.APPEND]) >>
 `cse_static_trace fn (left ++ [p])` by
   (irule cse_static_trace_prefix >>
    conj_tac >- (Cases_on `left` >> simp[listTheory.APPEND]) >>
    qexists `right` >> metis_tac[listTheory.APPEND, listTheory.APPEND_ASSOC]) >>
 `~(?q. MEM q left /\ cse_point_has_id fn q a)` by
   metis_tac[cse_static_trace_first_predecessor_excludes] >>
 `cse_static_trace fn ((left ++ [p]) ++ tail)` by
   (irule cse_static_trace_splice >> simp[] >>
    qexists `pre` >> simp[]) >>
 `?q. MEM q ((left ++ [p]) ++ tail) /\ cse_point_has_id fn q a` by
   (qpat_x_assum `cse_path_preorder fn a c` mp_tac >>
    pure_rewrite_tac[cse_path_preorder_def] >>
    disch_then (qspecl_then [`(left ++ [p]) ++ tail`,
                            `LAST ((left ++ [p]) ++ tail)`] mp_tac) >>
    simp[] >> Cases_on `tail` >>
    gvs[listTheory.APPEND, rich_listTheory.LAST_APPEND_NOT_NIL]) >>
 `~cse_point_has_id fn p a` by
   (PairCases_on `p` >> gvs[cse_point_has_id_def] >> metis_tac[]) >>
 gvs[listTheory.MEM_APPEND] >> metis_tac[]
QED

Theorem cse_static_trace_coverage:
 !fn ps. cse_static_trace fn ps ==> !lbl k. LAST ps = (lbl,k) ==>
 ?path entry. path <> [] /\ is_fn_path fn path /\
   fn_entry_label fn = SOME entry /\ HD path = entry /\ LAST path = lbl /\
   (!j. j <= k ==> MEM (lbl,j) ps) /\
   (!d db. MEM d path /\ d <> lbl /\ lookup_block d fn.fn_blocks = SOME db ==>
      !j. j <= LENGTH db.bb_instructions ==> MEM (d,j) ps)
Proof
 gen_tac >> ho_match_mp_tac cse_static_trace_ind >> rpt conj_tac
 >- (rpt strip_tac >> gvs[] >> qexists_tac `[entry]` >>
     simp[venomWfTheory.is_fn_path_def])
 >- (rpt gen_tac >> strip_tac >> rpt gen_tac >>
     simp[rich_listTheory.LAST_APPEND_NOT_NIL] >> strip_tac >> gvs[] >>
     qexists_tac `path` >> simp[] >>
     rpt strip_tac >> Cases_on `j = SUC k` >> simp[] >>
     `j <= k` by decide_tac >> metis_tac[]) >>
 rpt gen_tac >> strip_tac >> rpt gen_tac >>
 simp[rich_listTheory.LAST_APPEND_NOT_NIL] >> strip_tac >> gvs[] >>
 `HD (path ++ [lbl']) = HD path` by (Cases_on `path` >> gvs[]) >>
 qexists_tac `path ++ [lbl']` >>
 simp[rich_listTheory.LAST_APPEND_NOT_NIL] >>
 conj_tac >- (irule venomExecProofsTheory.is_fn_path_snoc >> simp[]) >>
 rpt strip_tac >> Cases_on `d = LAST path`
 >- (gvs[] >> metis_tac[]) >>
 metis_tac[]
QED

Theorem cse_static_trace_incoming_exit:
 ∀fn ps. cse_static_trace fn ps ⇒
 ∀lbl k. LAST ps = (lbl,k) ∧ fn_entry_label fn ≠ SOME lbl ⇒
 ∃pre suffix pred bb. ps = pre ++ suffix ∧ suffix ≠ [] ∧
   cse_static_trace fn pre ∧ LAST pre = (pred,LENGTH bb.bb_instructions) ∧
   lookup_block pred fn.fn_blocks = SOME bb ∧ fn_cfg_edge fn pred lbl
Proof
 gen_tac >> ho_match_mp_tac cse_static_trace_strongind >> rpt conj_tac
 >- simp[]
 >- (rpt gen_tac >> strip_tac >>
     simp[rich_listTheory.LAST_APPEND_NOT_NIL] >> rpt strip_tac >> gvs[] >>
     rename1 `LAST pre = (pred,LENGTH incoming.bb_instructions)` >>
     qexistsl [`pre`, `suffix ++ [(lbl,SUC k)]`, `pred`, `incoming`] >>
     simp[listTheory.APPEND_ASSOC]) >>
 rpt gen_tac >> strip_tac >>
 simp[rich_listTheory.LAST_APPEND_NOT_NIL] >> rpt strip_tac >> gvs[] >>
 qexistsl [`ps`, `[(next,0)]`, `lbl`, `bb`] >> simp[]
QED

Theorem cse_dominates_local_order_preorder:
 wf_function fn /\
 lookup_block db.bb_label fn.fn_blocks = SOME db /\
 lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
 MEM copy db.bb_instructions /\ MEM use bb.bb_instructions /\
 fn_dominates fn db.bb_label bb.bb_label /\
 (db = bb ==> ?i j. i < j /\ j < LENGTH bb.bb_instructions /\
    EL i bb.bb_instructions = copy /\ EL j bb.bb_instructions = use) ==>
 cse_path_preorder fn copy.inst_id use.inst_id
Proof
 strip_tac >> rewrite_tac[cse_path_preorder_def] >> rpt strip_tac >>
 `?j. j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = use` by
   metis_tac[listTheory.MEM_EL] >>
 `cse_point_has_id fn (bb.bb_label,j) use.inst_id` by
   (simp[cse_point_has_id_def] >> metis_tac[]) >>
 `p = (bb.bb_label,j)` by metis_tac[cse_point_has_id_injective] >>
 qpat_x_assum `p = _` SUBST_ALL_TAC >>
 drule_all cse_static_trace_coverage >> strip_tac >>
 `MEM db.bb_label path` by
   (qpat_x_assum `fn_dominates fn _ _` mp_tac >>
    simp[venomWfTheory.fn_dominates_def] >> metis_tac[]) >>
 Cases_on `db.bb_label = bb.bb_label`
 >- (`db = bb` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `db = bb` SUBST_ALL_TAC >>
     qpat_x_assum `bb = bb ==> _` (strip_assume_tac o SRULE []) >>
     `cse_point_has_id fn (bb.bb_label,j') use.inst_id` by
       (simp[cse_point_has_id_def] >> metis_tac[]) >>
     `j' = j` by metis_tac[cse_point_has_id_injective, pairTheory.PAIR_EQ] >>
     qexists_tac `(bb.bb_label,i)` >>
     conj_tac >- metis_tac[arithmeticTheory.LESS_OR_EQ] >>
     simp[cse_point_has_id_def] >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
 `?i. i < LENGTH db.bb_instructions /\ EL i db.bb_instructions = copy` by
   metis_tac[listTheory.MEM_EL] >>
 qexists_tac `(db.bb_label,i)` >>
 conj_tac >- metis_tac[arithmeticTheory.LESS_OR_EQ] >>
 simp[cse_point_has_id_def] >> metis_tac[]
QED

Theorem cse_path_preorder_reachable_antisym:
 wf_function fn /\ cse_static_trace fn ps /\
 cse_point_has_id fn (LAST ps) b /\
 cse_path_preorder fn a b /\ cse_path_preorder fn b a ==> a = b
Proof
 strip_tac >> spose_not_then assume_tac >>
 drule_all cse_static_trace_first_id >> strip_tac >>
 `?q. MEM q pre /\ cse_point_has_id fn q a` by
   (qpat_x_assum `cse_path_preorder fn a b` mp_tac >>
    simp[cse_path_preorder_def] >>
    disch_then (qspec_then `pre ++ [p]` mp_tac) >>
    simp[] >>
    `~cse_point_has_id fn p a` by
      (PairCases_on `p` >> gvs[cse_point_has_id_def]) >>
    metis_tac[]) >>
 `pre <> []` by (Cases_on `pre` >> gvs[]) >>
 `cse_static_trace fn pre` by
   (irule cse_static_trace_prefix >> simp[] >> qexists `[p]` >> simp[]) >>
 drule_all cse_static_trace_member_prefix >> strip_tac >>
 gvs[cse_path_preorder_def, listTheory.EVERY_MEM] >>
 metis_tac[listTheory.MEM_APPEND]
QED

Theorem cse_path_preorder_reachable_strict_chain:
 wf_function fn /\ cse_static_trace fn ps /\
 cse_point_has_id fn (LAST ps) b /\
 cse_path_preorder fn r a /\ cse_path_preorder fn a b /\ a <> b ==>
 cse_path_preorder fn r b /\ r <> b
Proof
 strip_tac >> conj_tac
 >- metis_tac[cse_path_preorder_transitive, relationTheory.transitive_def] >>
 spose_not_then assume_tac >> gvs[] >>
 metis_tac[cse_path_preorder_reachable_antisym]
QED

Theorem cse_strict_dominator_in_suffix:
 wf_function fn /\ cse_static_trace fn reach /\ cse_point_has_id fn (LAST reach) d /\
 cse_path_preorder fn a d /\ a <> d /\
 cse_static_trace fn (pre ++ q::tail) /\ cse_point_has_id fn q a /\
 (!ps. cse_static_trace fn ps /\ LAST ps = LAST (q::tail) ==>
       ?r. MEM r (FRONT ps) /\ cse_point_has_id fn r d) ==>
 ?r. MEM r (FRONT (q::tail)) /\ cse_point_has_id fn r d
Proof
 strip_tac >>
 `~cse_path_preorder fn d a` by metis_tac[cse_path_preorder_reachable_antisym] >>
 qpat_x_assum `~cse_path_preorder fn d a` mp_tac >>
 simp[cse_path_preorder_def] >> strip_tac >>
 `LAST ps = q` by metis_tac[cse_point_has_id_injective] >>
 `cse_static_trace fn (ps ++ tail)` by
   (irule cse_static_trace_splice >> metis_tac[]) >>
 `LAST (ps ++ tail) = LAST (q::tail)` by
   (Cases_on `tail` >> gvs[rich_listTheory.LAST_APPEND_NOT_NIL]) >>
 first_x_assum (qspec_then `ps ++ tail` mp_tac) >> simp[] >> strip_tac >>
 Cases_on `tail`
 >- (gvs[] >> metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL, cse_static_trace_nonempty]) >>
 gvs[rich_listTheory.FRONT_APPEND_NOT_NIL, listTheory.MEM_APPEND] >> metis_tac[]
QED

Theorem cse_trace_input_source:
  ∀fn ps. cse_static_trace fn ps ⇒
  wf_function fn ∧ avail_analyze fn = SOME result ⇒
  ∀lbl k. LAST ps = (lbl,k) ⇒
  ∀key xs src.
    FLOOKUP (avail_block_input (cfg_analyze fn) (fn_entry_label fn) result lbl)
      key = SOME xs ∧ MEM src xs ⇒
    ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id
Proof
  gen_tac >> ho_match_mp_tac cse_static_trace_strongind >> rpt conj_tac
  >- simp[avail_block_input_def, avail_empty_def]
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      simp[rich_listTheory.LAST_APPEND_NOT_NIL,
           GSYM rich_listTheory.SNOC_APPEND, listTheory.FRONT_SNOC] >>
      rpt strip_tac >> gvs[] >>
      `∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id` by metis_tac[] >>
      `ps ≠ []` by metis_tac[cse_static_trace_nonempty] >>
      metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL])
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      simp[rich_listTheory.LAST_APPEND_NOT_NIL,
           GSYM rich_listTheory.SNOC_APPEND, listTheory.FRONT_SNOC] >>
      rpt strip_tac >> gvs[] >>
      `MEM (lbl,LENGTH bb.bb_instructions) ps` by
        metis_tac[cse_static_trace_nonempty, rich_listTheory.MEM_LAST, listTheory.list_CASES] >>
      `MEM lbl (cfg_analyze fn).cfg_dfs_pre` by
        metis_tac[cse_static_trace_reachable] >>
      `MEM lbl (cfg_preds_of (cfg_analyze fn) next)` by
        (rewrite_tac[GSYM cfg_edge_symmetry_uncond] >>
         gvs[venomWfTheory.fn_cfg_edge_def] >>
         irule (SIMP_RULE (srw_ss()) [LET_THM] cfgHelpersTheory.bb_succs_in_cfg_succs) >>
         fs[venomWfTheory.wf_function_def]) >>
      `∃ys. FLOOKUP (avail_block_output result lbl) key = SOME ys ∧ MEM src ys`
        by metis_tac[avail_block_input_source] >>
      drule_all avail_analyze_output_source >> strip_tac
      >- (`∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id` by metis_tac[] >>
          `ps ≠ []` by metis_tac[cse_static_trace_nonempty] >>
          metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL]) >>
      qpat_x_assum `MEM src bb.bb_instructions`
        (strip_assume_tac o REWRITE_RULE [listTheory.MEM_EL]) >>
      drule_all cse_static_trace_coverage >> strip_tac >>
      qexists_tac `(lbl,n)` >> simp[cse_point_has_id_def] >>
      first_x_assum irule >> simp[arithmeticTheory.LESS_OR_EQ])
QED

Theorem cse_trace_scan_source:
  cse_static_trace fn ps ∧ wf_function fn ∧ avail_analyze fn = SOME result ∧
  LAST ps = (lbl,k) ∧ lookup_block lbl fn.fn_blocks = SOME bb ∧
  k ≤ LENGTH bb.bb_instructions ∧
  ac = <|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|> ∧
  FLOOKUP (FST (avail_scan ac fn result lbl bb k)) key = SOME sources ∧
  MEM src sources ⇒
  ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id
Proof
  strip_tac >>
  `ps ≠ []` by metis_tac[cse_static_trace_nonempty] >>
  `MEM (lbl,k) ps` by metis_tac[rich_listTheory.MEM_LAST, listTheory.list_CASES] >>
  `MEM lbl (cfg_analyze fn).cfg_dfs_pre` by metis_tac[cse_static_trace_reachable] >>
  drule_all avail_analyze_prefix_scan >> strip_tac >>
  drule_all (Q.SPEC `k` avail_scan_source_origin) >> strip_tac
  >- metis_tac[cse_trace_input_source] >>
  qpat_x_assum `MEM src (TAKE k bb.bb_instructions)`
    (strip_assume_tac o REWRITE_RULE [listTheory.MEM_EL]) >>
  `n < k ∧ EL n bb.bb_instructions = src` by
    gvs[rich_listTheory.EL_TAKE] >>
  drule_all cse_static_trace_coverage >> strip_tac >>
  `MEM (lbl,n) ps` by
    (qpat_x_assum `∀j. j ≤ k ⇒ MEM (lbl,j) ps` irule >> decide_tac) >>
  qexists_tac `(lbl,n)` >>
  conj_tac
  >- (qspec_then `ps` strip_assume_tac rich_listTheory.SNOC_CASES >>
      gvs[GSYM rich_listTheory.SNOC_APPEND, listTheory.FRONT_SNOC]) >>
  simp[cse_point_has_id_def] >> decide_tac
QED

Theorem cse_trace_snapshot_source:
  cse_static_trace fn ps ∧ wf_function fn ∧ avail_analyze fn = SOME result ∧
  LAST ps = (lbl,k) ∧ lookup_block lbl fn.fn_blocks = SOME bb ∧
  k < LENGTH bb.bb_instructions ∧ inst = EL k bb.bb_instructions ∧
  ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
  ¬is_terminator inst.inst_opcode ∧ LENGTH inst.inst_outputs ≤ 1 ∧
  FLOOKUP result.aw_snapshots inst.inst_id = SOME snapshot ∧
  FLOOKUP snapshot.as_exprs key = SOME sources ∧ MEM src sources ⇒
  ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id
Proof
  strip_tac >>
  `ps ≠ []` by metis_tac[cse_static_trace_nonempty] >>
  `MEM (lbl,k) ps` by metis_tac[rich_listTheory.MEM_LAST, listTheory.list_CASES] >>
  `MEM lbl (cfg_analyze fn).cfg_dfs_pre` by metis_tac[cse_static_trace_reachable] >>
  qabbrev_tac `ac = <|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|>` >>
  `avail_scan_matches ac fn result lbl bb (avail_scan ac fn result lbl bb)` by
    (irule avail_analyze_prefix_scan >> simp[Abbr `ac`]) >>
  `get_instruction bb k = SOME inst` by simp[venomInstTheory.get_instruction_def] >>
  `FST (avail_scan ac fn result lbl bb k) = snapshot.as_exprs` by
    (fs[avail_scan_matches_def] >> res_tac >> gvs[]) >>
  mp_tac (Q.INST [`ac` |-> `ac`] cse_trace_scan_source) >>
  simp[Abbr `ac`] >> metis_tac[arithmeticTheory.LESS_OR_EQ]
QED

Theorem cse_trace_scan_predecessor_barrier:
  cse_static_trace fn ps ∧ wf_function fn ∧ avail_analyze fn = SOME result ∧
  LAST ps = (lbl,k) ∧ lookup_block lbl fn.fn_blocks = SOME bb ∧
  cse_point_has_id fn (lbl,k) id ∧ cse_path_preorder fn id src.inst_id ∧
  ac = <|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|> ∧
  FLOOKUP (FST (avail_scan ac fn result lbl bb k)) key = SOME sources ⇒
  ¬MEM src sources
Proof
  strip_tac >> strip_tac >>
  `cse_point_has_id fn (LAST ps) id` by simp[] >>
  drule_all cse_static_trace_first_id >> strip_tac >>
  `p = (lbl,k)` by metis_tac[cse_point_has_id_injective] >>
  `k ≤ LENGTH bb.bb_instructions` by
    (fs[cse_point_has_id_def] >> gvs[] >> decide_tac) >>
  `LAST (pre ++ [p]) = (lbl,k)` by simp[] >>
  `∃q. MEM q (FRONT (pre ++ [p])) ∧ cse_point_has_id fn q src.inst_id` by
    (match_mp_tac (Q.INST [`ps` |-> `pre ++ [p]`] cse_trace_scan_source) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `MEM q pre` by gvs[GSYM rich_listTheory.SNOC_APPEND, listTheory.FRONT_SNOC] >>
  `pre ≠ []` by (Cases_on `pre` >> gvs[]) >>
  `cse_static_trace fn pre` by
    (irule cse_static_trace_prefix >> simp[] >> qexists_tac `[p]` >> simp[]) >>
  drule_all cse_static_trace_member_prefix >> strip_tac >>
  rename1 `LAST stem = q` >>
  qpat_x_assum `cse_path_preorder fn _ _` mp_tac >>
  simp[cse_path_preorder_def] >> qexists_tac `stem` >> simp[] >>
  fs[listTheory.EVERY_MEM, listTheory.MEM_APPEND] >> metis_tac[]
QED

Theorem cse_static_trace_advance:
 !n ps lbl k bb fn.
 cse_static_trace fn ps /\ LAST ps = (lbl,k) /\
 lookup_block lbl fn.fn_blocks = SOME bb /\ k + n <= LENGTH bb.bb_instructions ==>
 cse_static_trace fn
   (ps ++ GENLIST (\i. (lbl,k + SUC i)) n)
Proof
 Induct >> simp[listTheory.GENLIST] >> rpt gen_tac >> strip_tac >>
 `cse_static_trace fn (ps ++ GENLIST (\i. (lbl,k + SUC i)) n)` by
   (first_x_assum irule >> simp[]) >>
 rewrite_tac[rich_listTheory.SNOC_APPEND, listTheory.APPEND_ASSOC,
             arithmeticTheory.ADD_CLAUSES] >>
 irule (cj 2 cse_static_trace_rules) >>
 conj_tac >- (qexists_tac `bb` >> simp[]) >>
 conj_tac >- (Cases_on `n` >> simp[listTheory.GENLIST]) >>
 gvs[arithmeticTheory.ADD_CLAUSES]
QED
