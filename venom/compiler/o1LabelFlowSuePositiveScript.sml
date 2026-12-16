Theory o1LabelFlowSuePositive
Ancestors
  o1LabelFlowLateSue codegenSymRel unitLabelMapIdentity
  singleUseExpansionDefs singleUseExpansionSupplySim
  singleUseExpansionJoinFold singleUseExpansionJoinOrigin singleUseExpansionJoinEdges
  venomFnInstsProofs venomInstIdsProps list rich_list

(* Syntax and provenance of the ordinary instruction in a joined segment.
   Edge copies can be interleaved without affecting either property. *)
Definition sue_positive_operand_copy_def:
  sue_positive_operand_copy seg op nop <=>
    nop = op \/ ?a v. MEM a (FRONT seg) /\ a.inst_opcode = ASSIGN /\
      a.inst_operands = [op] /\ a.inst_outputs = [v] /\ nop = Var v /\
      ((?w. op = Var w) \/ (?w. op = Lit w))
End

Definition sue_positive_ordinary_segment_def:
  sue_positive_ordinary_segment i seg <=>
    seg <> [] /\ (LAST seg).inst_opcode = i.inst_opcode /\
    (LAST seg).inst_outputs = i.inst_outputs /\
    LIST_REL (sue_positive_operand_copy seg) i.inst_operands (LAST seg).inst_operands
End

Theorem sue_positive_ordinary_segment_refl[local]:
  sue_positive_ordinary_segment i [i]
Proof
  simp[sue_positive_ordinary_segment_def, LIST_REL_EL_EQN,
       sue_positive_operand_copy_def]
QED

Theorem sue_positive_ordinary_segment_extend[local]:
  sue_positive_ordinary_segment i seg /\ actual <> [] /\ LAST actual = LAST seg /\
  (!a. MEM a (FRONT seg) ==> MEM a (FRONT actual)) ==>
  sue_positive_ordinary_segment i actual
Proof
  strip_tac >> fs[sue_positive_ordinary_segment_def] >>
  irule LIST_REL_mono >> qexists_tac `sue_positive_operand_copy seg` >>
  fs[sue_positive_operand_copy_def] >> metis_tac[]
QED

Theorem sue_positive_ordinary_segment_prefix[local]:
  sue_expand_inst_supply dfg si i = (out,sj) ==>
  sue_positive_ordinary_segment i (pre ++ out)
Proof
  strip_tac >> `out <> []` by metis_tac[sue_expand_inst_supply_nonempty] >>
  `sue_positive_ordinary_segment i out` by
    (drule sue_expand_inst_supply_last >> strip_tac >>
     drule sue_expand_inst_supply_precise_provenance >>
     simp[sue_positive_ordinary_segment_def, GSYM sue_positive_operand_copy_def] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  irule sue_positive_ordinary_segment_extend >> simp[] >>
  qexists_tac `out` >> simp[LAST_APPEND_NOT_NIL, FRONT_APPEND_NOT_NIL]
QED

Theorem sue_positive_ordinary_segment_insert[local]:
  sue_positive_ordinary_segment i actual ==>
  sue_positive_ordinary_segment i (FRONT actual ++ [copy;LAST actual])
Proof
  strip_tac >> irule sue_positive_ordinary_segment_extend >> simp[] >>
  qexists_tac `actual` >> simp[LAST_APPEND, FRONT_APPEND]
QED

Theorem sue_positive_edge_step[local]:
  fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\
  sue_positive_ordinary_segment i (sue_join_segment m i) /\
  sue_expand_phi_edge_supply f.fn_blocks ids live (phi,dfg,m,s) edge =
    (phi',dfg',m',s') ==>
  sue_positive_ordinary_segment i (sue_join_segment m' i)
Proof
  PairCases_on `edge` >> strip_tac >>
  qpat_x_assum `sue_expand_phi_edge_supply _ _ _ _ _ = _` mp_tac >>
  simp[sue_expand_phi_edge_supply_def] >> IF_CASES_TAC >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `lookup_block edge1 f.fn_blocks` >> simp[]
  >- (strip_tac >> gvs[]) >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[]
  >- (strip_tac >> gvs[]) >>
  rename1 `REVERSE pred.bb_instructions = term::_` >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  simp[GSYM sue_join_segment_def] >> strip_tac >>
  gvs[sue_join_segment_update] >> IF_CASES_TAC >> simp[] >>
  `MEM term (fn_insts f)` by
    (irule MEM_fn_insts >> qexists_tac `pred` >>
     conj_tac >- metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
     `MEM term (REVERSE pred.bb_instructions)` by asm_rewrite_tac[MEM] >> fs[]) >>
  `term = i` by metis_tac[fn_inst_ids_distinct_inj] >>
  gvs[sue_positive_ordinary_segment_insert]
QED

Theorem sue_positive_edge_fold[local]:
  !edges phi dfg m s.
    fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\
    sue_positive_ordinary_segment i (sue_join_segment m i) ==>
    sue_positive_ordinary_segment i
      (sue_join_segment (FST (SND (SND
        (FOLDL (sue_expand_phi_edge_supply f.fn_blocks ids live)
          (phi,dfg,m,s) edges)))) i)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `sue_expand_phi_edge_supply f.fn_blocks ids live (phi,dfg,m,s) h` >>
  PairCases_on `r` >> simp[] >> first_x_assum irule >>
  drule_all sue_positive_edge_step >> simp[]
QED

Theorem sue_positive_join_step[local]:
  fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\ MEM j (fn_insts f) /\
  i.inst_opcode <> PHI /\
  sue_positive_ordinary_segment i (sue_join_segment m i) ==>
  sue_positive_ordinary_segment i
    (sue_join_segment (FST (SND
      (sue_expand_join_inst_supply f.fn_blocks ids live (dfg,m,s) j))) i)
Proof
  strip_tac >> Cases_on `j.inst_opcode = PHI`
  >- (`j.inst_id <> i.inst_id` by metis_tac[fn_inst_ids_distinct_inj] >>
      simp[sue_expand_join_inst_supply_def] >>
      qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      mp_tac (Q.SPECL [`edges`,`j`,`dfg`,`m`,`s`] sue_positive_edge_fold) >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply f.fn_blocks ids live)
                 (j,dfg,m,s) edges` >> PairCases_on `r` >>
      simp[sue_join_segment_update]) >>
  Cases_on `sue_should_skip j.inst_opcode` >> simp[sue_expand_join_inst_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s j` >>
  simp[GSYM sue_join_segment_def, sue_join_segment_front_lookup, sue_join_segment_update] >>
  IF_CASES_TAC >> simp[] >>
  `i = j` by metis_tac[fn_inst_ids_distinct_inj] >> gvs[] >>
  irule sue_positive_ordinary_segment_prefix >> metis_tac[]
QED

Definition sue_positive_join_state_def[local]:
  sue_positive_join_state i (st : dfg_analysis # (num |-> instruction list) # ir_supply) <=>
    sue_positive_ordinary_segment i (sue_join_segment (FST (SND st)) i)
End

Theorem sue_positive_join_fold[local]:
  fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\ i.inst_opcode <> PHI /\
  sue_join_fold f s = (dfg,m,t) ==>
  sue_positive_ordinary_segment i (sue_join_segment m i)
Proof
  strip_tac >>
  `sue_positive_join_state i (sue_join_fold f s)`
    suffices_by simp[sue_positive_join_state_def] >>
  irule sue_join_fold_preserves >> simp[sue_positive_join_state_def] >> conj_tac
  >- simp[sue_join_segment_def, sue_positive_ordinary_segment_refl] >>
  rpt gen_tac >> PairCases_on `st` >> simp[] >> rpt strip_tac >>
  irule sue_positive_join_step >> simp[]
QED

Theorem sue_positive_insts_segment:
  !xs s ys t i.
  sue_expand_insts_supply dfg s xs = (ys,t) /\ MEM i xs ==>
  ?si sj seg. sue_expand_inst_supply dfg si i = (seg,sj) /\
    (!j. MEM j seg ==> MEM j ys)
Proof
  Induct >> simp[sue_expand_insts_supply_def] >> rpt gen_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r xs` >>
  simp[] >> strip_tac >> gvs[]
  >- (qexistsl_tac [`s`,`r`,`q`] >> simp[]) >>
  first_x_assum drule >> disch_then (qspec_then `i` mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`si`,`sj`,`seg`] >> simp[]
QED

Theorem sue_positive_no_phi_flat[local]:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  sue_expand_function_supply s f = (g,t) ==>
  sue_expand_insts_supply (dfg_build_function f) s (fn_insts f) = (fn_insts g,t)
Proof
  Cases_on `sue_expand_blocks_supply (dfg_build_function f) s f.fn_blocks` >>
  simp[sue_expand_function_supply_def] >> strip_tac >> gvs[] >>
  drule sue_expand_blocks_supply_flat >> simp[venomInstTheory.fn_insts_def, fn_insts_blocks_flat]
QED

Theorem sue_positive_function_segment:
  fn_inst_ids_distinct f /\ sue_expand_function_supply s f = (g,t) /\
  MEM i (fn_insts f) /\ i.inst_opcode <> PHI ==>
  ?seg. sue_positive_ordinary_segment i seg /\
    (!j. MEM j seg ==> MEM j (fn_insts g))
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)`
  >- (drule_all sue_positive_no_phi_flat >> strip_tac >>
      drule_all sue_positive_insts_segment >> strip_tac >>
      qexists_tac `seg` >> simp[] >>
      drule sue_positive_ordinary_segment_prefix >>
      disch_then (qspec_then `[]` mp_tac) >> simp[]) >>
  Cases_on `sue_join_fold f s` >> PairCases_on `r` >>
  rename1 `sue_join_fold f s = (dfg,m,t1)` >>
  drule_all sue_expand_function_supply_join >> strip_tac >> gvs[] >>
  qexists_tac `sue_join_segment m i` >> conj_tac
  >- (drule_all sue_positive_join_fold >> simp[]) >>
  simp[sue_join_project_fn_insts, MEM_FLAT, MEM_MAP] >> metis_tac[]
QED

Theorem sue_positive_segment_label_tail[local]:
  sue_positive_ordinary_segment i seg /\ i.inst_operands = [op;Label l] ==>
  ?nop. (LAST seg).inst_operands = [nop;Label l]
Proof
  simp[sue_positive_ordinary_segment_def, LIST_REL_CONS1] >>
  rpt strip_tac >> gvs[sue_positive_operand_copy_def]
QED

Theorem sue_positive_code_end_var:
  !f x. code_end_var f x ==>
  !s g t. fn_inst_ids_distinct f /\ sue_expand_function_supply s f = (g,t) ==>
    code_end_var g x
Proof
  Induct_on `code_end_var` >> rpt strip_tac
  >- (`inst.inst_opcode <> PHI` by simp[] >>
      drule_all sue_positive_function_segment >> strip_tac >>
      drule_all sue_positive_segment_label_tail >> strip_tac >>
      fs[sue_positive_ordinary_segment_def] >>
      irule code_end_var_seed >> qexistsl_tac [`LAST seg`,`nop`] >> simp[] >>
      first_x_assum irule >> simp[MEM_LAST_NOT_NIL]) >>
  irule code_end_var_assign >> qexistsl_tac [`inst`,`x'`] >> simp[] >>
  reverse conj_tac >- metis_tac[] >>
  irule sue_expand_function_supply_skip_member >>
  simp[sue_should_skip_def] >> metis_tac[]
QED

Theorem sue_positive_insts_segment_back:
  !xs s ys t j.
  sue_expand_insts_supply dfg s xs = (ys,t) /\ MEM j ys ==>
  ?i si sj seg. MEM i xs /\
    sue_expand_inst_supply dfg si i = (seg,sj) /\ MEM j seg /\
    (!a. MEM a seg ==> MEM a ys)
Proof
  Induct >> simp[sue_expand_insts_supply_def] >> rpt gen_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r xs` >>
  simp[] >> strip_tac >> gvs[]
  >- (qexistsl_tac [`h`,`s`,`r`,`q`] >> simp[]) >>
  first_x_assum drule >> disch_then (qspec_then `j` mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`i`,`si`,`sj`,`seg`] >> simp[]
QED

Theorem sue_positive_segment_nonassign:
  sue_expand_inst_supply dfg s i = (seg,t) /\
  MEM j seg /\ j.inst_opcode <> ASSIGN ==> j = LAST seg
Proof
  strip_tac >> drule sue_expand_inst_supply_precise_provenance >>
  strip_tac >> drule sue_expand_inst_supply_nonempty >> strip_tac >>
  `MEM j (FRONT seg) \/ j = LAST seg` by
    metis_tac[listTheory.APPEND_FRONT_LAST, listTheory.MEM_APPEND, listTheory.MEM] >>
  fs[listTheory.EVERY_MEM] >> metis_tac[]
QED

(* A non-copy ordinary target instruction is the last instruction of its
   actual segment, even in the presence of predecessor edge copies. *)
Theorem sue_positive_function_segment_back:
  fn_inst_ids_distinct f /\ sue_expand_function_supply s f = (g,t) /\
  MEM j (fn_insts g) /\ j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI ==>
  ?i seg. MEM i (fn_insts f) /\ sue_positive_ordinary_segment i seg /\
    j = LAST seg /\ (!a. MEM a seg ==> MEM a (fn_insts g))
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)`
  >- (drule_all sue_positive_no_phi_flat >> strip_tac >>
      drule_all sue_positive_insts_segment_back >> strip_tac >>
      `j = LAST seg` by metis_tac[sue_positive_segment_nonassign] >>
      qexistsl_tac [`i`,`seg`] >> simp[] >>
      drule sue_positive_ordinary_segment_prefix >>
      disch_then (qspec_then `[]` mp_tac) >> simp[]) >>
  Cases_on `sue_join_fold f s` >> PairCases_on `r` >>
  rename1 `sue_join_fold f s = (dfg,m,t1)` >>
  drule_all sue_expand_function_supply_join >> strip_tac >> gvs[] >>
  `?i. MEM i (fn_insts f) /\ MEM j (sue_join_segment m i)` by
    (fs[sue_join_project_fn_insts, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  drule_all sue_join_fold_segment_source >> strip_tac >>
  `~MEM j pre` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `j = i with inst_operands := ops` by fs[] >>
  `i.inst_opcode <> PHI` by gvs[] >>
  qexistsl_tac [`i`,`sue_join_segment m i`] >> simp[LAST_APPEND] >> conj_tac
  >- (drule_all sue_positive_join_fold >> simp[]) >>
  simp[sue_join_project_fn_insts, MEM_FLAT, MEM_MAP] >>
  rpt gen_tac >> disch_tac >> qexists_tac `sue_join_segment m i` >> simp[] >>
  qexists_tac `i` >> simp[]
QED

Theorem sue_positive_operand_source:
  (nop = op \/ ?a v. MEM a (FRONT seg) /\ a.inst_opcode = ASSIGN /\
    a.inst_operands = [op] /\ a.inst_outputs = [v] /\ nop = Var v /\
    ((?w. op = Var w) \/ (?w. op = Lit w))) /\
  (!a. MEM a seg ==> MEM a (fn_insts g)) /\ seg <> [] /\
  (op = Label "runtime_begin" \/ ?x. op = Var x /\ code_end_var g x) ==>
  (nop = Label "runtime_begin" \/ ?x. nop = Var x /\ code_end_var g x)
Proof
  rpt strip_tac >> gvs[] >>
  irule (cj 2 code_end_var_rules) >>
  qexistsl_tac [`a`,`w`] >> simp[] >>
  first_x_assum irule >>
  metis_tac[listTheory.APPEND_FRONT_LAST, listTheory.MEM_APPEND]
QED

Theorem sue_positive_three_operands[local]:
  LIST_REL R [dst;src;sz] ops ==>
  ?d s z. ops = [d;s;z] /\ R src s
Proof
  simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem sue_positive_codecopy_source:
  fn_inst_ids_distinct f /\ sue_expand_function_supply s f = (g,t) /\
  label_flow_ok (ctx with ctx_functions := [f]) /\
  MEM j (fn_insts g) /\ j.inst_opcode = CODECOPY ==>
  ?dst src sz. j.inst_operands = [dst;src;sz] /\
    (src = Label "runtime_begin" \/ ?x. src = Var x /\ code_end_var g x)
Proof
  strip_tac >>
  `j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI` by simp[] >>
  drule_all sue_positive_function_segment_back >> strip_tac >>
  fs[sue_positive_ordinary_segment_def] >>
  `?dst src sz. i.inst_operands = [dst;src;sz] /\
     (src = Label "runtime_begin" \/ ?x. src = Var x /\ code_end_var f x)` by
    (fs[label_flow_ok_def] >> metis_tac[]) >>
  `!x. code_end_var f x ==> code_end_var g x` by
    metis_tac[sue_positive_code_end_var] >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  pure_asm_rewrite_tac [] >> disch_tac >>
  drule sue_positive_three_operands >> strip_tac >> simp[] >>
  irule sue_positive_operand_source >>
  fs[sue_positive_operand_copy_def] >> metis_tac[]
QED
