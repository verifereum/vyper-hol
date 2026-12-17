Theory cseReplayProps
Ancestors cseCanonProps cseHistoryProps cseExecutionProps availExprDefs
  venomInstIdsProps venomWf

Theorem cse_canonical_edge_live_binding:
 wf_function fn /\ fn_inst_wf fn /\ cse_reachable_wf_ssa fn /\
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) /\
 get_instruction bb s.vs_inst_idx = SOME use /\
 events = pre ++ [CseStep m cb inst u t] ++ post /\
 cse_prefix ctx fn fuel0 s0 pre (CseExec m cb u) /\
 MEM inst (fn_insts fn) /\ inst.inst_opcode <> PHI /\
 inst.inst_outputs = [y] /\ EVERY (\ev. ~cse_event_writes ev y) post /\
 MEM src (fn_insts fn) /\ src.inst_outputs = [x] /\
 cse_path_preorder fn src.inst_id inst.inst_id /\
 src.inst_id <> inst.inst_id /\
 cse_path_preorder fn inst.inst_id use.inst_id /\
 inst.inst_id <> use.inst_id /\
 lookup_var y t = lookup_var x u ==>
 lookup_var y s = lookup_var x s
Proof
 strip_tac >>
 `lookup_var x s = lookup_var x u` by
   (irule cse_prefix_live_ordinary_predecessor_binding >> metis_tac[listTheory.MEM]) >>
 `lookup_var y (cse_phase_state (CseExec n bb s)) =
  lookup_var y (cse_event_output (CseStep m cb inst u t))` by
   (irule cse_prefix_suffix_binding >> metis_tac[]) >>
 gvs[cse_phase_state_def, cse_event_output_def]
QED

Theorem canon_expr_root_inversion:
 canon_expr (ExprOp op args) = canon_expr (ExprOp op' bs) ==>
 op = op' /\
 (if is_commutative op then
    PERM (MAP canon_expr args) (MAP canon_expr bs)
  else MAP canon_expr args = MAP canon_expr bs)
Proof
 simp[availExprDefsTheory.canon_expr_def] >>
 Cases_on `is_commutative op` >> Cases_on `is_commutative op'` >> simp[] >>
 strip_tac >> gvs[] >>
 metis_tac[sortingTheory.QSORT_PERM, sortingTheory.PERM_TRANS, sortingTheory.PERM_SYM]
QED

Theorem canon_expr_binary_inversion:
 canon_expr (ExprOp op [a;b]) = canon_expr (ExprOp op [c;d]) ==>
 (canon_expr a = canon_expr c /\ canon_expr b = canon_expr d) \/
 (is_commutative op /\ canon_expr a = canon_expr d /\ canon_expr b = canon_expr c)
Proof
 strip_tac >> drule canon_expr_root_inversion >> simp[] >>
 Cases_on `is_commutative op` >> simp[] >> strip_tac >>
 Cases_on `canon_expr a = canon_expr c`
 >- gvs[sortingTheory.PERM_CONS_IFF, sortingTheory.PERM_SING] >>
 `canon_expr a = canon_expr d` by
   metis_tac[sortingTheory.PERM_MEM_EQ, listTheory.MEM] >>
 gvs[] >> metis_tac[sortingTheory.PERM_MEM_EQ, listTheory.MEM]
QED

Theorem avail_key_operand_permutation:
  avail_key dfg reps i = avail_key dfg reps' j ==>
  i.inst_opcode = j.inst_opcode /\
  (if is_commutative i.inst_opcode then
     PERM
       (MAP (\op. canon_expr (avail_operand_key dfg reps op)) i.inst_operands)
       (MAP (\op. canon_expr (avail_operand_key dfg reps' op)) j.inst_operands)
   else
     MAP (\op. canon_expr (avail_operand_key dfg reps op)) i.inst_operands =
     MAP (\op. canon_expr (avail_operand_key dfg reps' op)) j.inst_operands)
Proof
  simp[avail_key_def] >> strip_tac >> drule canon_expr_root_inversion >>
  simp[listTheory.MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem mk_expr_root_inversion:
 mk_expr d inst = mk_expr d src ==>
 inst.inst_opcode = src.inst_opcode /\
 (if is_commutative inst.inst_opcode then
    PERM (MAP canon_expr (MAP (mk_operand_expr d []) inst.inst_operands))
         (MAP canon_expr (MAP (mk_operand_expr d []) src.inst_operands))
  else MAP canon_expr (MAP (mk_operand_expr d []) inst.inst_operands) =
       MAP canon_expr (MAP (mk_operand_expr d []) src.inst_operands))
Proof
 simp[availExprDefsTheory.mk_expr_def] >>
 once_rewrite_tac[availExprDefsTheory.mk_operand_expr_def] >>
 once_rewrite_tac[availExprDefsTheory.mk_operand_expr_def] >>
 metis_tac[canon_expr_root_inversion]
QED

Theorem inst_wf_same_opcode_output_length:
 !i j. inst_wf i /\ inst_wf j /\ i.inst_opcode = j.inst_opcode /\
 i.inst_opcode <> INVOKE ==>
 LENGTH i.inst_outputs = LENGTH j.inst_outputs
Proof
 rpt gen_tac >> strip_tac >>
 Cases_on `i.inst_opcode` >> gvs[] >>
 qpat_x_assum `inst_wf i` mp_tac >>
 qpat_x_assum `inst_wf j` mp_tac >>
 pure_rewrite_tac[venomWfTheory.inst_wf_def] >> asm_rewrite_tac[] >>
 simp[] >> metis_tac[]
QED

Theorem operand_producer_expression_shape:
 !d visited op. !seen k.
 set seen = visited /\ operand_producer d visited op = SOME k /\
 (!v inst. FLOOKUP d.dfg_defs v = SOME inst ==> inst_wf inst) ==>
 ?v inst. FLOOKUP d.dfg_defs v = SOME inst /\ inst.inst_id = k /\
 inst.inst_opcode <> ASSIGN /\
 ((is_pseudo inst.inst_opcode \/ 1 < LENGTH inst.inst_outputs) ==>
   ?x. mk_operand_expr d seen op = ExprVar x) /\
 ((~is_pseudo inst.inst_opcode /\ LENGTH inst.inst_outputs <= 1) ==>
   ?args. mk_operand_expr d seen op = ExprOp inst.inst_opcode args)
Proof
 recInduct availExprDefsTheory.operand_producer_ind >> rpt strip_tac >>
 gvs[Once availExprDefsTheory.operand_producer_def, AllCaseEqs()]
 >- (res_tac >> gvs[venomWfTheory.inst_wf_def])
 >- (first_x_assum (qspec_then `v::seen` mp_tac) >>
     simp[] >> strip_tac >>
     `mk_operand_expr dfg seen (Var v) = mk_operand_expr dfg (v::seen) op` by
       simp[Once availExprDefsTheory.mk_operand_expr_def,
            dfgDefsTheory.dfg_get_def_def, venomInstTheory.is_pseudo_def] >>
     asm_rewrite_tac[] >> metis_tac[])
 >- (res_tac >> gvs[venomWfTheory.inst_wf_def]) >>
 qexistsl [`v`, `inst`] >> simp[] >>
 Cases_on `is_pseudo inst.inst_opcode`
 >- simp[Once availExprDefsTheory.mk_operand_expr_def,
         dfgDefsTheory.dfg_get_def_def] >>
 Cases_on `1 < LENGTH inst.inst_outputs` >>
 simp[availExprDefsTheory.mk_operand_expr_def,
      dfgDefsTheory.dfg_get_def_def, availExprDefsTheory.canon_expr_def] >>
 IF_CASES_TAC >> simp[]
QED

Theorem fn_operand_producer_expression_shape:
 fn_inst_wf fn /\
 operand_producer (dfg_build_function fn) {} op = SOME k ==>
 ?v inst. FLOOKUP (dfg_build_function fn).dfg_defs v = SOME inst /\
   MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs /\ inst.inst_id = k /\
   inst.inst_opcode <> ASSIGN /\
   ((is_pseudo inst.inst_opcode \/ 1 < LENGTH inst.inst_outputs) ==>
     ?x. mk_operand_expr (dfg_build_function fn) [] op = ExprVar x) /\
   ((~is_pseudo inst.inst_opcode /\ LENGTH inst.inst_outputs <= 1) ==>
     ?args. mk_operand_expr (dfg_build_function fn) [] op = ExprOp inst.inst_opcode args)
Proof
 strip_tac >>
 `!v inst. FLOOKUP (dfg_build_function fn).dfg_defs v = SOME inst ==> inst_wf inst` by
   (rpt strip_tac >>
    `!bbs. MEM inst (fn_insts_blocks bbs) ==>
       ?b. MEM b bbs /\ MEM inst b.bb_instructions` by
      (Induct >> simp[venomInstTheory.fn_insts_blocks_def] >> metis_tac[]) >>
    metis_tac[dfgAnalysisPropsTheory.dfg_build_function_correct,
              dfgDefsTheory.dfg_get_def_def, venomInstTheory.fn_insts_def,
              venomWfTheory.fn_inst_wf_def]) >>
 drule_at (Pos (el 2)) operand_producer_expression_shape >>
 disch_then (qspec_then `[]` mp_tac) >> simp[] >> strip_tac >>
 metis_tac[dfgAnalysisPropsTheory.dfg_build_function_correct,
           dfgDefsTheory.dfg_get_def_def]
QED

Theorem binary_category_value_alignment:
 !P E f g a b c d.
 ((E a = E c /\ E b = E d) \/ (E a = E d /\ E b = E c)) /\
 (P a <=> P c) /\ (P b <=> P d) /\
 (!x y. MEM x [a;b] /\ MEM y [c;d] /\ E x = E y ==> (P x <=> P y)) /\
 (P a ==> f a = g c) /\ (P b ==> f b = g d) /\
 (!x y. MEM x [a;b] /\ MEM y [c;d] /\ ~P x /\ ~P y /\ E x = E y ==>
        f x = g y) ==>
 [f a;f b] = [g c;g d] \/ [f a;f b] = REVERSE [g c;g d]
Proof
 rpt gen_tac >> strip_tac >>
 Cases_on `P a` >> Cases_on `P b` >> gvs[] >>
 metis_tac[]
QED

Theorem positional_category_value_alignment:
 !xs ys P E f g.
 MAP E xs = MAP E ys /\
 LIST_REL (\x y. (P x <=> P y) /\ (P x ==> f x = g y)) xs ys /\
 (!x y. MEM x xs /\ MEM y ys /\ ~P x /\ ~P y /\ E x = E y ==>
        f x = g y) ==>
 MAP f xs = MAP g ys
Proof
 Induct >> Cases_on `ys` >> simp[] >> rpt strip_tac >> metis_tac[]
QED

Theorem canon_root_category_value_alignment:
 !xs ys opc P E f g.
 canon_expr (ExprOp opc (MAP E xs)) = canon_expr (ExprOp opc (MAP E ys)) /\
 (is_commutative opc ==> LENGTH xs = 2 /\ LENGTH ys = 2) /\
 LIST_REL (\x y. (P x <=> P y) /\ (P x ==> f x = g y)) xs ys /\
 (!x y. MEM x xs /\ MEM y ys /\ canon_expr (E x) = canon_expr (E y) ==>
        (P x <=> P y)) /\
 (!x y. MEM x xs /\ MEM y ys /\ ~P x /\ ~P y /\
        canon_expr (E x) = canon_expr (E y) ==> f x = g y) ==>
 MAP f xs = MAP g ys \/
 (is_commutative opc /\ LENGTH xs = 2 /\ LENGTH ys = 2 /\
  MAP f xs = REVERSE (MAP g ys))
Proof
 rpt gen_tac >> strip_tac >> Cases_on `is_commutative opc`
 >- (`?a b. xs = [a;b]` by
       (Cases_on `xs` >> gvs[] >> Cases_on `t` >> gvs[] >>
        Cases_on `t'` >> gvs[]) >>
     `?c d. ys = [c;d]` by
       (Cases_on `ys` >> gvs[] >> Cases_on `t` >> gvs[] >>
        Cases_on `t'` >> gvs[]) >>
     gvs[] >> drule canon_expr_binary_inversion >> strip_tac >>
     simp[] >> metis_tac[binary_category_value_alignment]) >>
 disj1_tac >> drule canon_expr_root_inversion >> simp[listTheory.MAP_MAP_o, combinTheory.o_DEF] >>
 strip_tac >> irule (INST_TYPE [beta |-> ``:avail_expr``]
                              positional_category_value_alignment) >>
 qexistsl [`\x. canon_expr (E x)`, `P`] >> simp[]
QED

Theorem operand_producer_expression_ordinary_iff:
 wf_function fn /\ fn_inst_wf fn /\ MEM inst (fn_insts fn) /\
 operand_producer (dfg_build_function fn) {} op = SOME inst.inst_id ==>
 ((?opc args. mk_operand_expr (dfg_build_function fn) [] op = ExprOp opc args) <=>
  ~is_pseudo inst.inst_opcode /\ LENGTH inst.inst_outputs <= 1)
Proof
 strip_tac >> drule_all fn_operand_producer_expression_shape >> strip_tac >>
 `inst' = inst` by metis_tac[fn_inst_ids_distinct_inj, wf_function_def] >> gvs[] >>
 Cases_on `is_pseudo inst.inst_opcode` >>
 Cases_on `1 < LENGTH inst.inst_outputs` >> gvs[] >> metis_tac[]
QED

Theorem canon_expr_has_op_iff:
 !e. (?opc args. canon_expr e = ExprOp opc args) <=>
     (?opc args. e = ExprOp opc args)
Proof
 Cases >> simp[availExprDefsTheory.canon_expr_def] >> IF_CASES_TAC >> simp[]
QED

Theorem cse_prefix_equal_expression_none_iff:
 wf_function fn /\ fn_inst_wf fn /\ cse_reachable_wf_ssa fn /\
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) /\
 cse_prefix ctx' fn fuel0' s0' events' (CseExec n' bb' s') /\
 get_instruction bb s.vs_inst_idx = SOME use /\
 get_instruction bb' s'.vs_inst_idx = SOME use' /\
 use.inst_opcode <> PHI /\ use'.inst_opcode <> PHI /\
 MEM op use.inst_operands /\ MEM op' use'.inst_operands /\
 mk_operand_expr (dfg_build_function fn) [] op =
 mk_operand_expr (dfg_build_function fn) [] op' ==>
 (operand_producer (dfg_build_function fn) {} op = NONE <=>
  operand_producer (dfg_build_function fn) {} op' = NONE)
Proof
 strip_tac >>
 Cases_on `operand_producer (dfg_build_function fn) {} op` >>
 Cases_on `operand_producer (dfg_build_function fn) {} op'` >> simp[] >>
 drule_all cse_prefix_operand_producer_none_rewind >> strip_tac >>
 drule_all fn_operand_producer_expression_shape >> strip_tac >>
 gvs[] >>
 Cases_on `is_pseudo inst.inst_opcode \/ 1 < LENGTH inst.inst_outputs` >>
 gvs[] >> metis_tac[arithmeticTheory.NOT_LESS_EQUAL,
                    availExprDefsTheory.avail_expr_distinct]
QED

Theorem cse_source_interval_leaf_operands_equal:
 wf_function fn /\ fn_inst_wf fn /\ cse_reachable_wf_ssa fn /\
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) /\
 get_instruction bb s.vs_inst_idx = SOME use /\
 use.inst_opcode <> PHI /\ MEM op use.inst_operands /\
 events = pre ++ [CseStep m sb src u v] ++ post /\
 cse_prefix ctx fn fuel0 s0 pre (CseExec m sb u) /\
 get_instruction sb u.vs_inst_idx = SOME src /\
 src.inst_opcode <> PHI /\ MEM sop src.inst_operands /\ MEM src (fn_insts fn) /\
 ~is_pseudo src.inst_opcode /\ LENGTH src.inst_outputs <= 1 /\
 mk_operand_expr (dfg_build_function fn) [] op =
 mk_operand_expr (dfg_build_function fn) [] sop /\
 ~(?opc args. mk_operand_expr (dfg_build_function fn) [] sop = ExprOp opc args) /\
 (!k ph. LENGTH pre < k /\ k <= LENGTH events /\
   cse_prefix ctx fn fuel0 s0 (TAKE k events) ph ==>
   cse_phase_has_source fn ph e src) ==>
 eval_operand op s = eval_operand sop u
Proof
 strip_tac >>
 `operand_producer (dfg_build_function fn) {} op = NONE <=>
  operand_producer (dfg_build_function fn) {} sop = NONE` by
   (irule cse_prefix_equal_expression_none_iff >> metis_tac[]) >>
 Cases_on `operand_producer (dfg_build_function fn) {} sop`
 >- (irule cse_prefix_none_operands_equal >> metis_tac[]) >>
 `?a di. FLOOKUP (dfg_build_function fn).dfg_defs a = SOME di /\
   MEM di (fn_insts fn) /\ MEM a di.inst_outputs /\ di.inst_id = x /\
   di.inst_opcode <> ASSIGN` by metis_tac[fn_operand_producer_expression_shape] >>
 `is_pseudo di.inst_opcode \/ 1 < LENGTH di.inst_outputs` by
   metis_tac[operand_producer_expression_ordinary_iff, arithmeticTheory.NOT_LESS_EQUAL] >>
 `?y. MEM y di.inst_outputs /\
   mk_operand_expr (dfg_build_function fn) [] sop = ExprVar y /\
   eval_operand sop u = lookup_var y u /\
   cse_path_preorder fn di.inst_id src.inst_id` by
   (irule cse_prefix_opaque_operand_current_binding >> metis_tac[]) >>
 `?id. operand_producer (dfg_build_function fn) {} op = SOME id` by
   (Cases_on `operand_producer (dfg_build_function fn) {} op` >> gvs[]) >>
 `?a dj. FLOOKUP (dfg_build_function fn).dfg_defs a = SOME dj /\
   MEM dj (fn_insts fn) /\ MEM a dj.inst_outputs /\ dj.inst_id = id /\
   dj.inst_opcode <> ASSIGN` by metis_tac[fn_operand_producer_expression_shape] >>
 `is_pseudo dj.inst_opcode \/ 1 < LENGTH dj.inst_outputs` by
   metis_tac[operand_producer_expression_ordinary_iff, arithmeticTheory.NOT_LESS_EQUAL] >>
 `?z. MEM z dj.inst_outputs /\
   mk_operand_expr (dfg_build_function fn) [] op = ExprVar z /\
   eval_operand op s = lookup_var z s /\
   cse_path_preorder fn dj.inst_id use.inst_id` by
   (irule cse_prefix_opaque_operand_current_binding >> metis_tac[]) >>
 `z = y` by metis_tac[availExprDefsTheory.avail_expr_11] >>
 `di.inst_id <> src.inst_id` by
   (strip_tac >> `di = src` by metis_tac[fn_inst_ids_distinct_inj, wf_function_def] >> gvs[]) >>
 drule_all cse_source_interval_predecessor_binding_all >> gvs[]
QED
