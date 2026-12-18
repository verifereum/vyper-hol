Theory o1LabelFlowSueNegative
Ancestors
  o1LabelFlowLateSue singleUseExpansionSupplySim codegenSymRel
  singleUseExpansionDefs singleUseExpansionJoinFold singleUseExpansionSupplyProofs
  venomFnInstsProofs venomInstIdsProps venomFnScheduleRunner irSupply list rich_list

Definition sue_project_op_def:
  sue_project_op project op = (case op of Var v => project v | other => other)
End

Definition sue_project_copy_def:
  sue_project_copy project j <=>
    j.inst_opcode = ASSIGN /\ ?v. j.inst_outputs = [v] /\
      MAP (sue_project_op project) j.inst_operands = [project v]
End

(* On a PHI we only need origin of variable uses. Even on a malformed PHI,
   each new Var comes from a copy of a Var used by the original PHI. *)
Definition sue_project_original_def:
  sue_project_original project i j <=>
    j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
    (!v. MEM v i.inst_outputs ==> project v = Var v) /\
    (if i.inst_opcode = PHI then
       !v. MEM (Var v) j.inst_operands ==> MEM (project v) i.inst_operands
     else MAP (sue_project_op project) j.inst_operands = i.inst_operands)
End

Definition sue_project_inst_def:
  sue_project_inst f project j <=>
    sue_project_copy project j \/
    ?i. MEM i (fn_insts f) /\ sue_project_original project i j
End

Theorem sue_project_op_eq[local]:
  sue_project_op project = (\op. case op of Var v => project v | other => other)
Proof
  simp[FUN_EQ_THM,sue_project_op_def]
QED

(* Positional agreement implies the weaker projection used for label flow. *)
Theorem sue_project_inst_from_exact[local]:
  ((j.inst_opcode = ASSIGN /\ ?w. j.inst_outputs = [w] /\
    MAP (sue_project_op project) j.inst_operands = [project w]) \/
   (?i. MEM i (fn_insts f) /\ j.inst_opcode = i.inst_opcode /\
    j.inst_outputs = i.inst_outputs /\
    (!w. MEM w i.inst_outputs ==> project w = Var w) /\
    MAP (sue_project_op project) j.inst_operands = i.inst_operands)) ==>
  sue_project_inst f project j
Proof
  strip_tac
  >- (simp[sue_project_inst_def] >> disj1_tac >> gvs[sue_project_copy_def,MAP_EQ_CONS]) >>
  simp[sue_project_inst_def] >> disj2_tac >>
  qexists_tac `i` >> simp[sue_project_original_def] >>
  rpt strip_tac >> qpat_x_assum `MAP _ _ = _` (SUBST1_TAC o SYM) >>
  simp[MEM_MAP] >> qexists_tac `Var v` >> simp[sue_project_op_def]
QED

Theorem sue_projection_code_end_var_joined[local]:
  !g v. code_end_var g v ==>
  !f project. EVERY (sue_project_inst f project) (fn_insts g) ==>
  ?x. project v = Var x /\ code_end_var f x
Proof
  Induct_on `code_end_var` >> simp[EVERY_MEM] >> rpt strip_tac
  >- (first_x_assum drule >>
      simp[sue_project_inst_def,sue_project_copy_def,sue_project_original_def,
           sue_project_op_def] >> strip_tac >> gvs[] >> metis_tac[code_end_var_rules]) >>
  qpat_x_assum `!f project. _` drule_all >> strip_tac >>
  first_x_assum drule >>
  simp[sue_project_inst_def,sue_project_copy_def,sue_project_original_def,
       sue_project_op_def] >> strip_tac >> gvs[] >> metis_tac[code_end_var_rules]
QED

Theorem sue_projection_code_end_var:
  !g v. code_end_var g v ==>
  !f project.
  (!j. MEM j (fn_insts g) ==>
    (j.inst_opcode = ASSIGN /\ ?w. j.inst_outputs = [w] /\
      MAP (\op. case op of Var x => project x | other => other)
        j.inst_operands = [project w]) \/
    (?i. MEM i (fn_insts f) /\ j.inst_opcode = i.inst_opcode /\
      j.inst_outputs = i.inst_outputs /\
      (!w. MEM w i.inst_outputs ==> project w = Var w) /\
      MAP (\op. case op of Var x => project x | other => other)
        j.inst_operands = i.inst_operands)) ==>
  ?x. project v = Var x /\ code_end_var f x
Proof
  rpt strip_tac >> drule sue_projection_code_end_var_joined >>
  disch_then irule >> simp[EVERY_MEM] >> rpt strip_tac >>
  irule sue_project_inst_from_exact >> simp[sue_project_op_eq] >>
  first_x_assum drule >> simp[MAP_EQ_CONS]
QED

Theorem sue_projection_allowed_use:
  MEM (Var v) ops /\ project v = Var x /\
  MAP (\op. case op of Var w => project w | other => other) ops = old /\
  ((opc = ASSIGN /\ old = [Var x]) \/
   (opc = CODECOPY /\ ?dst sz. old = [dst;Var x;sz] /\
      dst <> Var x /\ sz <> Var x)) ==>
  (opc = ASSIGN /\ ops = [Var v]) \/
  (opc = CODECOPY /\ ?dst sz. ops = [dst;Var v;sz] /\
      dst <> Var v /\ sz <> Var v)
Proof
  strip_tac >> gvs[MAP_EQ_CONS] >>
  conj_tac >> strip_tac >> gvs[]
QED

Theorem sue_projection_singleton_use:
  MEM (Var v) ops /\
  MAP (\op. case op of Var w => project w | other => other) ops = [op] ==>
  ops = [Var v]
Proof
  strip_tac >> gvs[MAP_EQ_CONS]
QED

Theorem sue_negative_sources_covered[local]:
  ir_supply_covers_fn s f ==> EVERY (sue_inst_supply_covered s) (fn_insts f)
Proof
  simp[ir_supply_covers_fn_def,list_subset_def] >> strip_tac >>
  simp[venomInstTheory.fn_insts_def,venomWfPropsTheory.fn_insts_blocks_flat,
       fn_ir_vars_def,fn_ir_inst_ids_def,block_ir_vars_def,block_ir_inst_ids_def,
       EVERY_FLAT,EVERY_MAP] >>
  fs[fn_ir_vars_def,fn_ir_inst_ids_def,block_ir_vars_def,block_ir_inst_ids_def,
     EVERY_FLAT,EVERY_MAP] >>
  gvs[sue_inst_supply_covered_def,EVERY_MEM] >> metis_tac[]
QED

Theorem sue_negative_covered_vars[local]:
  sue_inst_supply_covered s j ==>
  (!v. MEM v j.inst_outputs \/ MEM (Var v) j.inst_operands ==> MEM v s.irs_used_vars)
Proof
  simp[sue_inst_supply_covered_def,inst_ir_vars_def,venomInstTheory.inst_uses_def,
       EVERY_MEM,venomInstTheory.MEM_operand_vars_eq_Var] >> rpt strip_tac >> res_tac
QED

Theorem sue_negative_covered_extends[local]:
  sue_supply_extends s t /\ EVERY (sue_inst_supply_covered s) xs ==>
  EVERY (sue_inst_supply_covered t) xs
Proof
  strip_tac >> drule sue_supply_extends_members >>
  fs[sue_inst_supply_covered_def,EVERY_MEM] >> metis_tac[]
QED

Theorem sue_project_op_agree[local]:
  (!v. MEM (Var v) ops ==> p v = q v) ==>
  MAP (sue_project_op p) ops = MAP (sue_project_op q) ops
Proof
  strip_tac >> irule MAP_CONG >> simp[] >> Cases >> simp[sue_project_op_def]
QED

Theorem sue_project_original_refl[local]:
  sue_inst_supply_covered s i /\ (!v. MEM v s.irs_used_vars ==> p v = Var v) ==>
  sue_project_original p i i
Proof
  strip_tac >> drule sue_negative_covered_vars >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >> simp[sue_project_original_def] >>
  `sue_project_op Var = I` by (simp[FUN_EQ_THM,sue_project_op_def] >> Cases >> simp[]) >>
  `MAP (sue_project_op p) i.inst_operands = MAP (sue_project_op Var) i.inst_operands`
    by (irule sue_project_op_agree >> metis_tac[]) >> simp[]
QED

Theorem sue_project_original_agree[local]:
  sue_inst_supply_covered s j /\ sue_project_original p i j /\
  (!v. MEM v s.irs_used_vars ==> q v = p v) ==> sue_project_original q i j
Proof
  strip_tac >> drule sue_negative_covered_vars >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >> fs[sue_project_original_def] >>
  qpat_x_assum `MAP _ _ = _` (SUBST1_TAC o SYM) >>
  irule sue_project_op_agree >> metis_tac[]
QED

Theorem sue_project_copy_agree[local]:
  sue_inst_supply_covered s j /\ sue_project_copy p j /\
  (!v. MEM v s.irs_used_vars ==> q v = p v) ==> sue_project_copy q j
Proof
  strip_tac >> drule sue_negative_covered_vars >> strip_tac >>
  fs[sue_project_copy_def] >> rename1 `j.inst_operands = [op]` >>
  Cases_on `op` >> gvs[sue_project_op_def]
QED

(* Projection changes only when a new name is allocated. Coverage allows
   all existing segments to retain their projection under such an extension. *)
Definition sue_project_segment_def[local]:
  sue_project_segment s project i seg <=>
    ?pre j. seg = pre ++ [j] /\
      EVERY (sue_inst_supply_covered s) seg /\
      EVERY (sue_project_copy project) pre /\ sue_project_original project i j
End

Theorem sue_project_segment_lift[local]:
  sue_project_segment s p i seg /\ sue_supply_extends s t /\
  (!v. MEM v s.irs_used_vars ==> q v = p v) ==>
  sue_project_segment t q i seg
Proof
  rw[sue_project_segment_def] >> qexistsl_tac [`pre`,`j`] >> simp[] >>
  conj_tac >- metis_tac[sue_negative_covered_extends,EVERY_APPEND,EVERY_DEF] >>
  conj_tac >- (fs[EVERY_MEM] >> metis_tac[sue_project_copy_agree]) >>
  fs[EVERY_APPEND] >> drule_all sue_project_original_agree >> simp[]
QED

Theorem sue_project_segment_insert[local]:
  sue_project_segment s p i seg /\ sue_inst_supply_covered s a /\
  sue_project_copy p a ==>
  sue_project_segment s p i (FRONT seg ++ [a;LAST seg])
Proof
  pure_rewrite_tac[sue_project_segment_def] >> strip_tac >>
  qexistsl_tac [`pre ++ [a]`,`j`] >> gvs[FRONT_APPEND,LAST_APPEND]
QED

Theorem sue_project_segment_prefix[local]:
  sue_project_segment s p i seg /\
  sue_project_segment s p i out ==>
  sue_project_segment s p i (FRONT seg ++ out)
Proof
  pure_rewrite_tac[sue_project_segment_def] >> strip_tac >>
  qexistsl_tac [`pre ++ pre'`,`j'`] >> gvs[FRONT_APPEND,APPEND_ASSOC]
QED

Theorem sue_project_inst_expand[local]:
  ir_supply_inst_ok s /\ sue_inst_supply_covered s i /\ i.inst_opcode <> PHI /\
  (!v. MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands ==> p v = Var v) /\
  sue_expand_inst_supply dfg s i = (out,t) ==>
  sue_supply_extends s t /\
  ?q. (!v. MEM v s.irs_used_vars ==> q v = p v) /\
      sue_project_segment t q i out
Proof
  strip_tac >> conj_tac >- metis_tac[sue_expand_inst_supply_extends] >>
  drule_all sue_expand_inst_supply_segment >> strip_tac >>
  drule sue_expand_inst_supply_precise_provenance >> simp[FRONT_APPEND,LAST_APPEND] >>
  strip_tac >>
  mp_tac (BETA_RULE (Q.SPEC `assigns`
    (Q.INST [`P` |-> `\op. MEM op i.inst_operands /\
      ((?w. op = Var w) \/ (?w. op = Lit w))`] sue_copies_origins))) >>
  impl_tac >- (fs[EVERY_MEM] >> metis_tac[]) >> strip_tac >>
  `ALL_DISTINCT (MAP FST cs) /\
   (!v op. MEM (v,op) cs ==> ~MEM v s.irs_used_vars)` by
    (conj_tac >- simp[] >> rpt strip_tac >>
     `MEM v (MAP FST cs)` by (simp[MEM_MAP] >> qexists_tac `(v,op)` >> simp[]) >>
     qpat_x_assum `MAP FST cs = _` (fn th => fs[th,EVERY_MEM]) >> res_tac) >>
  drule_at (Pat `ALL_DISTINCT _`) sue_origins_projection_exists >>
  disch_then (qspec_then `set s.irs_used_vars` mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choose_then `proj_copy` strip_assume_tac) >>
  `EVERY (sue_inst_supply_covered t) out` by
    (fs[sue_inst_supply_covered_def] >> drule_all sue_expand_inst_supply_covered >>
     simp[sue_inst_supply_covered_def,EVERY_FLAT,EVERY_MAP,EVERY_MEM] >> metis_tac[]) >>
  qexists_tac `\v. if MEM v s.irs_used_vars then p v else proj_copy v` >> simp[] >>
  pure_rewrite_tac[sue_project_segment_def] >>
  qexistsl_tac [`assigns`,`i with inst_operands := new_ops`] >>
  gvs[EVERY_APPEND] >>
  `!v op. MEM (v,op) cs ==> proj_copy v = op /\ ~MEM v s.irs_used_vars` by metis_tac[] >>
  `!v. MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands ==> MEM v s.irs_used_vars` by
    metis_tac[sue_negative_covered_vars] >>
  conj_tac
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      qpat_assum `!a. MEM a assigns ==> ?v op. _` drule >> strip_tac >>
      `MEM op i.inst_operands` by metis_tac[] >>
      qpat_assum `!v op. MEM (v,op) cs ==> proj_copy v = op /\ _` drule >>
      strip_tac >> Cases_on `op` >> gvs[sue_project_copy_def,sue_project_op_def]) >>
  simp[sue_project_original_def,sue_project_op_eq] >>
  irule (BETA_RULE (Q.INST [`project` |->
    `\v. if MEM v s.irs_used_vars then p v else proj_copy v`]
    sue_origin_rel_projection)) >> conj_tac >- metis_tac[] >>
  qexists_tac `cs` >> conj_tac >- metis_tac[] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >> simp[] >>
  qpat_assum `!a. MEM a assigns ==> ?v op. _` drule >>
  strip_tac >> gvs[]
QED

Definition sue_project_join_map_def[local]:
  sue_project_join_map f s p m <=>
    !i. MEM i (fn_insts f) ==> sue_project_segment s p i (sue_join_segment m i)
End

Theorem sue_project_join_map_update[local]:
  fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\
  sue_project_join_map f s p m /\ sue_project_segment t q i seg /\
  sue_supply_extends s t /\ (!v. MEM v s.irs_used_vars ==> q v = p v) ==>
  sue_project_join_map f t q (m |+ (i.inst_id,seg))
Proof
  simp[sue_project_join_map_def,sue_join_segment_update] >> rpt strip_tac >>
  IF_CASES_TAC >- (`i' = i` by metis_tac[fn_inst_ids_distinct_inj] >> gvs[]) >>
  irule sue_project_segment_lift >> metis_tac[]
QED

Theorem sue_project_phi_update[local]:
  i.inst_opcode = PHI /\ sue_project_original p i phi /\
  sue_inst_supply_covered s phi /\ sue_supply_extends s t /\
  (!v. MEM v s.irs_used_vars ==> q v = p v) /\ MEM (q w) i.inst_operands /\
  MEM w t.irs_used_vars ==>
  sue_project_original q i (phi with inst_operands := LUPDATE (Var w) k phi.inst_operands) /\
  sue_inst_supply_covered t (phi with inst_operands := LUPDATE (Var w) k phi.inst_operands)
Proof
  strip_tac >> drule_all sue_project_original_agree >> strip_tac >> conj_tac
  >- (fs[sue_project_original_def] >> metis_tac[MEM_LUPDATE_E,venomStateTheory.operand_11]) >>
  drule sue_supply_extends_members >>
  fs[sue_inst_supply_covered_def, inst_ir_vars_def, venomInstTheory.inst_uses_def,
     EVERY_MEM, venomInstTheory.MEM_operand_vars_eq_Var] >>
  metis_tac[MEM_LUPDATE_E,venomStateTheory.operand_11]
QED

Theorem sue_project_join_edge[local]:
  fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\ i.inst_opcode = PHI /\
  sue_inst_supply_covered s i /\ ir_supply_inst_ok s /\
  (!v. MEM (Var v) i.inst_operands ==> p v = Var v) /\
  sue_project_join_map f s p m /\
  sue_inst_supply_covered s phi /\ sue_project_original p i phi /\
  MEM (SND edge) (phi_pairs i.inst_operands) /\
  sue_expand_phi_edge_supply f.fn_blocks ids live (phi,d,m,s) edge = (phi',d',m',t) ==>
  sue_supply_extends s t /\ ?q. (!v. MEM v s.irs_used_vars ==> q v = p v) /\
    sue_project_join_map f t q m' /\
    sue_inst_supply_covered t phi' /\ sue_project_original q i phi'
Proof
  PairCases_on `edge` >> strip_tac >>
  qpat_x_assum `sue_expand_phi_edge_supply _ _ _ _ _ = _` mp_tac >>
  simp[sue_expand_phi_edge_supply_def] >> IF_CASES_TAC >> simp[]
  >- (strip_tac >> gvs[] >> metis_tac[sue_supply_extends_refl]) >>
  Cases_on `lookup_block edge1 f.fn_blocks` >> simp[]
  >- (strip_tac >> gvs[] >> metis_tac[sue_supply_extends_refl]) >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[]
  >- (strip_tac >> gvs[] >> metis_tac[sue_supply_extends_refl]) >>
  rename1 `REVERSE pred.bb_instructions = term::_` >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  rename1 `sue_alloc_assign_supply s (Var w) = (copy,newop,mid)` >>
  simp[GSYM sue_join_segment_def] >> strip_tac >> gvs[] >>
  drule_all sue_alloc_assign_supply_contract >> strip_tac >>
  drule sue_alloc_assign_supply_copy >> strip_tac >> gvs[] >>
  `sue_supply_extends s mid` by metis_tac[sue_alloc_assign_supply_extends] >> simp[] >>
  `MEM (Var w) i.inst_operands` by metis_tac[cfgNormBaseTheory.phi_pairs_mem_var] >>
  `MEM w s.irs_used_vars` by metis_tac[sue_negative_covered_vars] >>
  `MEM term (fn_insts f)` by
    (irule MEM_fn_insts >> qexists_tac `pred` >>
     conj_tac >- metis_tac[venomInstTheory.selected_block_mem] >>
     `MEM term (REVERSE pred.bb_instructions)` by asm_rewrite_tac[MEM] >> fs[]) >>
  qabbrev_tac `q = (\x. if x = v then Var w else p x)` >>
  `!x. MEM x s.irs_used_vars ==> q x = p x` by (rw[Abbr `q`] >> gvs[]) >>
  qexists_tac `q` >> simp[] >>
  `sue_project_original q i (phi with inst_operands :=
       LUPDATE (Var v) (2 * edge0 + 1) phi.inst_operands) /\
   sue_inst_supply_covered mid (phi with inst_operands :=
       LUPDATE (Var v) (2 * edge0 + 1) phi.inst_operands)` by
    (irule sue_project_phi_update >> simp[Abbr `q`] >> metis_tac[]) >> simp[] >>
  irule sue_project_join_map_update >> simp[] >>
  conj_tac >- (qexistsl_tac [`p`,`s`] >> simp[]) >> irule sue_project_segment_insert >>
  rpt conj_tac
  >- (simp[sue_inst_supply_covered_def, inst_ir_vars_def, venomInstTheory.inst_uses_def,
           venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def])
  >- (simp[sue_project_copy_def,sue_project_op_def,Abbr `q`] >> rw[] >> gvs[]) >>
  irule sue_project_segment_lift >> fs[sue_project_join_map_def] >> metis_tac[]
QED

Theorem sue_project_join_edges[local]:
  !edges p phi d m s phi' d' m' t.
  fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\ i.inst_opcode = PHI /\
  sue_inst_supply_covered s i /\ ir_supply_inst_ok s /\
  (!v. MEM (Var v) i.inst_operands ==> p v = Var v) /\
  sue_project_join_map f s p m /\
  sue_inst_supply_covered s phi /\ sue_project_original p i phi /\
  EVERY (\e. MEM (SND e) (phi_pairs i.inst_operands)) edges /\
  FOLDL (sue_expand_phi_edge_supply f.fn_blocks ids live) (phi,d,m,s) edges =
    (phi',d',m',t) ==>
  sue_supply_extends s t /\ ?q. (!v. MEM v s.irs_used_vars ==> q v = p v) /\
    sue_project_join_map f t q m' /\
    sue_inst_supply_covered t phi' /\ sue_project_original q i phi'
Proof
  Induct >- (simp[] >> rpt strip_tac >> gvs[] >> metis_tac[sue_supply_extends_refl]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_phi_edge_supply f.fn_blocks ids live (phi,d,m,s) h` >>
  PairCases_on `r` >> rename1 `_ = (ph,dh,mh,sh)` >>
  drule_all sue_project_join_edge >> strip_tac >>
  `ir_supply_inst_ok sh /\ sue_inst_supply_covered sh i` by
    (drule sue_supply_extends_members >> fs[sue_inst_supply_covered_def,EVERY_MEM] >>
     metis_tac[sue_supply_extends_inst_ok]) >>
  `!v. MEM (Var v) i.inst_operands ==> q v = Var v` by
    metis_tac[sue_negative_covered_vars] >>
  first_x_assum drule_all >> gvs[] >> strip_tac >>
  conj_tac >- metis_tac[sue_supply_extends_trans] >>
  qexists_tac `q'` >> simp[] >>
  metis_tac[sue_supply_extends_members]
QED

Theorem sue_project_join_phi[local]:
  fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\ i.inst_opcode = PHI /\
  sue_inst_supply_covered s i /\ ir_supply_inst_ok s /\
  (!v. MEM v s0.irs_used_vars ==> p v = Var v) /\
  sue_inst_supply_covered s0 i /\ sue_project_join_map f s p m /\
  FOLDL (sue_expand_phi_edge_supply f.fn_blocks ids live) (i,d,m,s)
    (MAPi (\n e. (n,e)) (phi_pairs i.inst_operands)) = (phi,d',m',t) ==>
  sue_supply_extends s t /\ ?q. (!v. MEM v s.irs_used_vars ==> q v = p v) /\
    sue_project_join_map f t q (m' |+ (i.inst_id,[phi]))
Proof
  strip_tac >>
  `sue_project_original p i i` by metis_tac[sue_project_original_refl] >>
  `!v. MEM (Var v) i.inst_operands ==> p v = Var v` by
    metis_tac[sue_negative_covered_vars] >>
  `EVERY (\e. MEM (SND e) (phi_pairs i.inst_operands))
       (MAPi (\n e. (n,e)) (phi_pairs i.inst_operands))` by
    (simp[EVERY_MEM,indexedListsTheory.MEM_MAPi] >> rpt strip_tac >> gvs[EL_MEM]) >>
  drule_all sue_project_join_edges >> strip_tac >> simp[] >>
  qexists_tac `q` >> simp[] >>
  irule sue_project_join_map_update >> simp[] >>
  conj_tac >- metis_tac[sue_supply_extends_refl,sue_supply_extends_inst_ok] >>
  simp[sue_project_segment_def] >> qexistsl_tac [`[]`,`phi`] >> simp[]
QED

Theorem sue_project_join_ordinary[local]:
  fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\ i.inst_opcode <> PHI /\
  sue_inst_supply_covered s i /\ ir_supply_inst_ok s /\
  (!v. MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands ==> p v = Var v) /\
  sue_project_join_map f s p m /\ sue_expand_inst_supply d s i = (out,t) ==>
  sue_supply_extends s t /\ ?q. (!v. MEM v s.irs_used_vars ==> q v = p v) /\
    sue_project_join_map f t q (m |+ (i.inst_id,FRONT (sue_join_segment m i) ++ out))
Proof
  strip_tac >> drule_all sue_project_inst_expand >> strip_tac >> simp[] >>
  qexists_tac `q` >> simp[] >> irule sue_project_join_map_update >> simp[] >>
  conj_tac >- (qexistsl_tac [`p`,`s`] >> simp[]) >>
  irule sue_project_segment_prefix >> simp[] >>
  irule sue_project_segment_lift >> fs[sue_project_join_map_def] >> metis_tac[]
QED

(* Keep names in the incoming supply fixed. Retain a projection for every
   allocated name, even if a later map update replaces a segment. *)
Definition sue_project_join_state_def[local]:
  sue_project_join_state f s0 (d:dfg_analysis,m,s) <=>
    sue_supply_extends s0 s /\ ?p. (!v. MEM v s0.irs_used_vars ==> p v = Var v) /\
      sue_project_join_map f s p m
End

Theorem sue_project_join_step[local]:
  fn_inst_ids_distinct f /\ MEM i (fn_insts f) /\ sue_inst_supply_covered s0 i /\
  sue_project_join_state f s0 st ==>
  sue_project_join_state f s0 (sue_expand_join_inst_supply f.fn_blocks ids live st i)
Proof
  PairCases_on `st` >> simp[sue_project_join_state_def] >> rpt strip_tac >>
  rename1 `sue_supply_extends s0 s` >> rename1 `sue_project_join_map f s p m` >>
  `ir_supply_inst_ok s /\ sue_inst_supply_covered s i` by
    (drule sue_supply_extends_members >> fs[sue_inst_supply_covered_def,EVERY_MEM] >>
     metis_tac[sue_supply_extends_inst_ok]) >>
  rename1 `sue_expand_join_inst_supply _ _ _ (d,m,s) i` >>
  `!t m'. sue_supply_extends s t /\
      (?q. (!v. MEM v s.irs_used_vars ==> q v = p v) /\ sue_project_join_map f t q m') ==>
    sue_supply_extends s0 t /\ ?q. (!v. MEM v s0.irs_used_vars ==> q v = Var v) /\
        sue_project_join_map f t q m'` by
    (rpt strip_tac >> metis_tac[sue_supply_extends_trans,sue_supply_extends_members]) >>
  Cases_on `i.inst_opcode = PHI` >> simp[sue_expand_join_inst_supply_def]
  >- (qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply f.fn_blocks ids live) (i,d,m,s) edges` >>
      PairCases_on `r` >> simp[sue_project_join_state_def] >> first_x_assum irule >>
      fs[Abbr `edges`] >> drule_all sue_project_join_phi >> simp[]) >>
  Cases_on `sue_should_skip i.inst_opcode` >> simp[sue_project_join_state_def] >- metis_tac[] >>
  Cases_on `sue_expand_inst_supply d s i` >>
  simp[sue_project_join_state_def,GSYM singleUseExpansionJoinEdgesTheory.sue_join_segment_front_lookup] >>
  first_x_assum irule >>
  `!v. MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands ==> p v = Var v` by
    metis_tac[sue_negative_covered_vars] >>
  drule_all sue_project_join_ordinary >> simp[]
QED

Theorem sue_project_segments_member[local]:
  sue_project_segment s p i seg /\ MEM i (fn_insts f) /\ MEM j seg ==>
  sue_project_inst f p j
Proof
  simp[sue_project_segment_def,sue_project_inst_def] >> strip_tac >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem sue_project_joined[local]:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\ fn_inst_ids_distinct f /\
  ~EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  sue_expand_function_supply s f = (g,t) ==>
  ?p. EVERY (sue_project_inst f p) (fn_insts g)
Proof
  strip_tac >> drule sue_negative_sources_covered >> strip_tac >>
  `sue_project_join_state f s (sue_join_fold f s)` by
    (irule sue_join_fold_preserves >> conj_tac
     >- (simp[sue_project_join_state_def,sue_supply_extends_refl] >>
         qexists_tac `Var` >> simp[sue_project_join_map_def,sue_join_segment_def] >>
         fs[EVERY_MEM] >> rpt strip_tac >>
         simp[sue_project_segment_def] >> metis_tac[sue_project_original_refl]) >>
     rpt strip_tac >> irule sue_project_join_step >> fs[EVERY_MEM]) >>
  Cases_on `sue_join_fold f s` >> PairCases_on `r` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  gvs[sue_project_join_state_def,sue_project_join_map_def] >>
  qexists_tac `p` >> simp[sue_join_project_fn_insts,EVERY_MEM,MEM_FLAT,MEM_MAP] >>
  metis_tac[sue_project_segments_member]
QED

Theorem sue_project_unjoined[local]:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  sue_expand_function_supply s f = (g,t) ==>
  ?p. EVERY (sue_project_inst f p) (fn_insts g)
Proof
  strip_tac >> drule sue_negative_sources_covered >> strip_tac >>
  `!i v. MEM i (fn_insts f) /\
          (MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands) ==>
          MEM v s.irs_used_vars` by
    (fs[EVERY_MEM] >> metis_tac[sue_negative_covered_vars]) >>
  `sue_expand_insts_supply (dfg_build_function f) s (fn_insts f) = (fn_insts g,t)` by
    (Cases_on `sue_expand_blocks_supply (dfg_build_function f) s f.fn_blocks` >>
     fs[sue_expand_function_supply_def] >> gvs[] >>
     drule sue_expand_blocks_supply_flat >>
     simp[venomInstTheory.fn_insts_def,venomWfPropsTheory.fn_insts_blocks_flat]) >>
  drule_at (Pat `sue_expand_insts_supply _ _ _ = _`)
    (Q.INST [`protected` |-> `s.irs_used_vars`] sue_expand_insts_supply_origins) >>
  disch_then (qspec_then `s` mp_tac) >> impl_tac >- metis_tac[] >> strip_tac >>
  drule_at (Pat `ALL_DISTINCT _`) sue_origins_projection_exists >>
  disch_then (qspec_then `set s.irs_used_vars` mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choose_then `p` strip_assume_tac) >>
  qexists_tac `p` >> simp[EVERY_MEM,sue_project_inst_def] >> rpt strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts g) ==> _` drule >> strip_tac
  >- (disj1_tac >> simp[sue_project_copy_def,sue_project_op_def] >>
      qpat_assum `!v op. MEM (v,op) cs ==> ~MEM v _ /\ _` drule >>
      strip_tac >> gvs[]) >>
  disj2_tac >> qexists_tac `i` >> fs[EVERY_MEM] >>
  simp[sue_project_original_def,sue_project_op_eq] >> conj_tac >- metis_tac[] >>
  irule sue_origin_rel_projection >> simp[] >> metis_tac[]
QED

Theorem sue_projection_negative_flow_joined[local]:
  EVERY (sue_project_inst f project) (fn_insts g) /\
  label_flow_ok (ctx with ctx_functions := [f]) ==>
  !j. MEM j (fn_insts g) ==>
    j.inst_opcode <> CODESIZE /\
    (!v. MEM (Var v) j.inst_operands /\ code_end_var g v ==>
      (j.inst_opcode = ASSIGN /\ j.inst_operands = [Var v]) \/
      (j.inst_opcode = CODECOPY /\ ?dst sz.
        j.inst_operands = [dst;Var v;sz] /\ dst <> Var v /\ sz <> Var v))
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `!v. code_end_var g v ==> ?x. project v = Var x /\ code_end_var f x` by
    (rpt strip_tac >> drule_all sue_projection_code_end_var_joined >> simp[]) >>
  fs[EVERY_MEM] >> qpat_x_assum `!j. MEM j (fn_insts g) ==> _` drule >>
  simp[sue_project_inst_def] >> strip_tac
  >- (gvs[sue_project_copy_def,MAP_EQ_CONS] >> rpt strip_tac >> gvs[]) >>
  `i.inst_opcode <> CODESIZE /\
   (!x. MEM (Var x) i.inst_operands /\ code_end_var f x ==>
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var x]) \/
     (i.inst_opcode = CODECOPY /\ ?dst sz.
       i.inst_operands = [dst;Var x;sz] /\ dst <> Var x /\ sz <> Var x))` by
    (gvs[label_flow_ok_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = PHI`
  >- (fs[sue_project_original_def] >> metis_tac[]) >>
  fs[sue_project_original_def,sue_project_op_eq] >> rpt strip_tac >>
  `?x. project v = Var x /\ code_end_var f x` by metis_tac[] >>
  `MEM (Var x) i.inst_operands` by
    (qpat_x_assum `MAP _ _ = _` (SUBST1_TAC o SYM) >>
     simp[MEM_MAP] >> qexists_tac `Var v` >> simp[]) >>
  irule sue_projection_allowed_use >> conj_tac >- simp[] >>
  qexistsl_tac [`i.inst_operands`,`project`,`x`] >> simp[] >> metis_tac[]
QED

Theorem sue_projection_negative_flow:
  (!j. MEM j (fn_insts g) ==>
    (j.inst_opcode = ASSIGN /\ ?w. j.inst_outputs = [w] /\
      MAP (\op. case op of Var x => project x | other => other)
        j.inst_operands = [project w]) \/
    (?i. MEM i (fn_insts f) /\ j.inst_opcode = i.inst_opcode /\
      j.inst_outputs = i.inst_outputs /\
      (!w. MEM w i.inst_outputs ==> project w = Var w) /\
      MAP (\op. case op of Var x => project x | other => other)
        j.inst_operands = i.inst_operands)) /\
  label_flow_ok (ctx with ctx_functions := [f]) ==>
  !j. MEM j (fn_insts g) ==>
    j.inst_opcode <> CODESIZE /\
    (!v. MEM (Var v) j.inst_operands /\ code_end_var g v ==>
      (j.inst_opcode = ASSIGN /\ j.inst_operands = [Var v]) \/
      (j.inst_opcode = CODECOPY /\ ?dst sz.
        j.inst_operands = [dst;Var v;sz] /\ dst <> Var v /\ sz <> Var v))
Proof
  strip_tac >> gen_tac >> strip_tac >> irule sue_projection_negative_flow_joined >>
  reverse conj_tac >- simp[] >> qexistsl_tac [`ctx`,`f`,`project`] >> simp[EVERY_MEM] >>
  rpt strip_tac >> irule sue_project_inst_from_exact >> simp[sue_project_op_eq] >>
  first_x_assum drule >> simp[MAP_EQ_CONS]
QED

Theorem sue_expand_function_supply_negative_flow:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\ fn_inst_ids_distinct f /\
  sue_expand_function_supply s f = (g,t) /\
  label_flow_ok (ctx with ctx_functions := [f]) ==>
  !j. MEM j (fn_insts g) ==>
    j.inst_opcode <> CODESIZE /\
    (!v. MEM (Var v) j.inst_operands /\ code_end_var g v ==>
      (j.inst_opcode = ASSIGN /\ j.inst_operands = [Var v]) \/
      (j.inst_opcode = CODECOPY /\ ?dst sz.
        j.inst_operands = [dst;Var v;sz] /\ dst <> Var v /\ sz <> Var v))
Proof
  strip_tac >>
  `?p. EVERY (sue_project_inst f p) (fn_insts g)` by
    (Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)`
     >- (drule_all sue_project_unjoined >> simp[]) >>
     drule_all sue_project_joined >> simp[]) >>
  gen_tac >> strip_tac >> drule_all sue_projection_negative_flow_joined >> simp[]
QED
