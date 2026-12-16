(* The ordinary copy decision observes only singleton versus non-singleton
   use lists.  The threaded graph may change the other users of a variable,
   but not whether there is another user besides an untouched instruction. *)
Theory singleUseExpansionJoinUses
Ancestors marker[qualified,ignore_grammar] makeSsaDefs[qualified,ignore_grammar] venomExecProofs[qualified,ignore_grammar]
  singleUseExpansionSupplyProofs dfgAnalysisProps venomInstIdsProps
  dfgDefs list rich_list finite_map venomInst singleUseExpansionDefs irSupply
  singleUseExpansionJoinFold singleUseExpansionOperandSyntax venomWf
  venomFnInstsProofs venomFnScheduleRunner pair indexedLists arithmetic

Theorem sue_dfg_add_use_mem[local]:
  MEM j (dfg_get_uses (dfg_add_use g w i) v) <=>
  MEM j (dfg_get_uses g v) \/ (v = w /\ j = i)
Proof
  Cases_on `v = w` >> Cases_on `MEM i (dfg_get_uses g w)` >>
  simp[dfg_add_use_def] >> gvs[dfg_get_uses_def,FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem sue_dfg_add_use_distinct[local]:
  ALL_DISTINCT (dfg_get_uses g v) ==>
  ALL_DISTINCT (dfg_get_uses (dfg_add_use g w i) v)
Proof
  Cases_on `v = w` >> Cases_on `MEM i (dfg_get_uses g w)` >>
  simp[dfg_add_use_def] >> gvs[dfg_get_uses_def,FLOOKUP_UPDATE]
QED

Theorem sue_dfg_add_uses[local]:
  !ws g. (MEM j (dfg_get_uses (dfg_add_uses g ws i) v) <=>
          MEM j (dfg_get_uses g v) \/ (MEM v ws /\ j = i)) /\
         (ALL_DISTINCT (dfg_get_uses g v) ==>
          ALL_DISTINCT (dfg_get_uses (dfg_add_uses g ws i) v))
Proof
  Induct >> simp[dfg_add_uses_def,sue_dfg_add_use_mem] >>
  metis_tac[sue_dfg_add_use_distinct]
QED

Theorem sue_dfg_add_defs_uses[local]:
  !ws g. dfg_get_uses (dfg_add_defs g ws i) v = dfg_get_uses g v
Proof
  Induct >> simp[dfg_add_defs_def] >> simp[dfg_get_uses_def]
QED

Theorem sue_dfg_ids_update_uses[local,simp]:
  dfg_get_uses (g with dfg_ids := m) v = dfg_get_uses g v
Proof
  simp[dfg_get_uses_def]
QED

Theorem sue_dfg_add_inst_uses[local]:
  (MEM j (dfg_get_uses (dfg_add_inst g i) v) <=>
   MEM j (dfg_get_uses g v) \/ (MEM (Var v) i.inst_operands /\ j = i)) /\
  (ALL_DISTINCT (dfg_get_uses g v) ==>
   ALL_DISTINCT (dfg_get_uses (dfg_add_inst g i) v))
Proof
  simp[dfg_add_inst_def,sue_dfg_add_defs_uses,sue_dfg_add_uses,
       MEM_operand_vars_eq_Var]
QED

Theorem sue_dfg_remove_uses[local]:
  !ws g. dfg_get_uses (FOLDL (\d w. dfg_remove_use d w id) g ws) v =
    if MEM v ws then FILTER (\j. j.inst_id <> id) (dfg_get_uses g v)
    else dfg_get_uses g v
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `h = v` >> Cases_on `MEM v ws` >>
  simp[dfg_remove_use_def,dfg_get_uses_def,FLOOKUP_UPDATE,FILTER_FILTER]
QED

Theorem sue_dfg_build_distinct[local]:
  ALL_DISTINCT (dfg_get_uses (dfg_build_function fn) v)
Proof
  simp[dfg_build_function_def,dfg_build_insts_def] >>
  `!is g. ALL_DISTINCT (dfg_get_uses g v) ==>
          ALL_DISTINCT (dfg_get_uses (dfg_build_insts_rev g is) v)` by
    (Induct >> simp[dfg_build_insts_rev_def,sue_dfg_add_inst_uses]) >>
  pop_assum irule >> simp[dfg_empty_def,dfg_get_uses_def]
QED

(* Observe the exact membership at one reserved ID and only the presence
   of a witness at another ID.  This observation is transitive. *)
Definition sue_use_view_def[local]:
  sue_use_view v id g h <=>
    (!j. j.inst_id = id ==>
      (MEM j (dfg_get_uses g v) <=> MEM j (dfg_get_uses h v))) /\
    ((?j. j.inst_id <> id /\ MEM j (dfg_get_uses g v)) <=>
     (?j. j.inst_id <> id /\ MEM j (dfg_get_uses h v)))
End

Theorem sue_use_view_refl[local]:
  sue_use_view v id g g
Proof
  simp[sue_use_view_def]
QED

Theorem sue_use_view_trans[local]:
  sue_use_view v id g h /\ sue_use_view v id h k ==> sue_use_view v id g k
Proof
  rw[sue_use_view_def] >> metis_tac[]
QED

Theorem sue_dfg_add_copies[local]:
  !copies g.
    EVERY (\a. a.inst_id <> id /\
                 (MEM (Var v) a.inst_operands ==> useful)) copies /\
    (useful ==> ?j. j.inst_id <> id /\ MEM j (dfg_get_uses g v)) /\
    ALL_DISTINCT (dfg_get_uses g v) ==>
    sue_use_view v id g (FOLDL dfg_add_inst g copies) /\
    ALL_DISTINCT (dfg_get_uses (FOLDL dfg_add_inst g copies) v)
Proof
  Induct >> simp[sue_use_view_refl] >> rpt strip_tac >>
  `sue_use_view v id g (dfg_add_inst g h)` by
    (simp[sue_use_view_def,sue_dfg_add_inst_uses] >> metis_tac[]) >>
  `ALL_DISTINCT (dfg_get_uses (dfg_add_inst g h) v)` by
    simp[sue_dfg_add_inst_uses] >>
  `useful ==> ?j. j.inst_id <> id /\ MEM j (dfg_get_uses (dfg_add_inst g h) v)` by
    (simp[sue_dfg_add_inst_uses] >> metis_tac[]) >>
  metis_tac[sue_use_view_trans]
QED

(* The unvisited edge indices still address their original operands. *)
Definition sue_phi_slot_def[local]:
  sue_phi_slot ops (idx,(src : string,w)) <=>
    2 * idx + 1 < LENGTH ops /\ EL (2 * idx + 1) ops = Var w
End

Theorem sue_phi_slot_lupdate[local]:
  sue_phi_slot ops e /\ FST e <> idx ==>
  sue_phi_slot (LUPDATE op (2 * idx + 1) ops) e
Proof
  PairCases_on `e` >> simp[sue_phi_slot_def,EL_LUPDATE]
QED

Theorem sue_phi_pair_position:
  !ops idx. phi_well_formed ops /\ idx < LENGTH (phi_pairs ops) ==>
    2 * idx + 1 < LENGTH ops /\
    EL (2 * idx + 1) ops = Var (SND (EL idx (phi_pairs ops)))
Proof
  ho_match_mp_tac phi_well_formed_ind >>
  simp[phi_pairs_def,phi_well_formed_def] >> rpt gen_tac >>
  strip_tac >> qx_gen_tac `idx` >> strip_tac >>
  Cases_on `idx` >> gvs[ADD_CLAUSES,MULT_CLAUSES] >>
  first_x_assum (qspec_then `n` strip_assume_tac) >> gvs[] >>
  `2 * n + 3 = SUC (SUC (2 * n + 1))` by decide_tac >>
  simp[] >> decide_tac
QED

Theorem sue_phi_slots_initial[local]:
  phi_well_formed ops ==>
  EVERY (sue_phi_slot ops) (MAPi (\idx e. (idx,e)) (phi_pairs ops))
Proof
  simp[EVERY_MEM,MEM_MAPi] >> rpt strip_tac >> gvs[] >>
  drule_all sue_phi_pair_position >>
  Cases_on `EL idx (phi_pairs ops)` >> simp[sue_phi_slot_def]
QED

Definition sue_phi_user_def[local]:
  sue_phi_user v phi g <=>
    !j. j.inst_id = phi.inst_id ==>
      (MEM j (dfg_get_uses g v) <=> j = phi /\ MEM (Var v) phi.inst_operands)
End

(* The removed PHI user contributes exactly when the replacement PHI or
   its new ASSIGN uses this variable.  This is valid for repeated inputs. *)
Theorem sue_phi_replace_var[local]:
  k < LENGTH ops /\ EL k ops = Var w /\ u <> v ==>
  (MEM (Var v) ops <=> v = w \/ MEM (Var v) (LUPDATE (Var u) k ops))
Proof
  strip_tac >> simp[MEM_LUPDATE] >> iff_tac
  >- (simp[MEM_EL] >> strip_tac >> rename1 `Var v = EL j ops` >>
      Cases_on `k = j` >> gvs[] >> metis_tac[]) >>
  strip_tac >> gvs[] >> metis_tac[EL_MEM]
QED

Theorem sue_phi_update_uses[local]:
  sue_phi_user v phi g /\ a.inst_id <> phi.inst_id /\
  a.inst_operands = [Var w] /\
  phi' = phi with inst_operands := ops ==>
  (MEM j (dfg_get_uses
      (dfg_add_inst (FOLDL (\d u. dfg_remove_use d u phi.inst_id)
                     (dfg_add_inst g a) (inst_uses phi)) phi') v) <=>
   (MEM j (dfg_get_uses g v) /\ j.inst_id <> phi.inst_id) \/
   (j = a /\ v = w) \/ (j = phi' /\ MEM (Var v) ops))
Proof
  strip_tac >>
  Cases_on `MEM (Var v) phi.inst_operands` >>
  simp[sue_dfg_add_inst_uses,sue_dfg_remove_uses,inst_uses_def,
       MEM_operand_vars_eq_Var,MEM_FILTER] >>
  fs[sue_phi_user_def] >> metis_tac[]
QED

Theorem sue_phi_update_distinct[local]:
  ALL_DISTINCT (dfg_get_uses g v) ==>
  ALL_DISTINCT (dfg_get_uses
      (dfg_add_inst (FOLDL (\d u. dfg_remove_use d u phi.inst_id)
                     (dfg_add_inst g a) (inst_uses phi)) phi') v)
Proof
  strip_tac >> irule (CONJUNCT2 sue_dfg_add_inst_uses) >>
  simp[sue_dfg_remove_uses] >> IF_CASES_TAC
  >- (irule FILTER_ALL_DISTINCT >> simp[sue_dfg_add_inst_uses]) >>
  simp[sue_dfg_add_inst_uses]
QED

Theorem sue_phi_patch_view[local]:
  sue_phi_user v phi g /\ phi.inst_id <> id /\
  a.inst_id <> id /\ a.inst_id <> phi.inst_id /\
  a.inst_operands = [Var w] /\
  (MEM (Var v) phi.inst_operands <=> v = w \/ MEM (Var v) ops) /\
  ALL_DISTINCT (dfg_get_uses g v) ==>
  !p h. p = (phi with inst_operands := ops) /\
    h = dfg_add_inst (FOLDL (\d u. dfg_remove_use d u phi.inst_id)
                 (dfg_add_inst g a) (inst_uses phi)) p ==>
    sue_phi_user v p h /\ sue_use_view v id g h /\
    ALL_DISTINCT (dfg_get_uses h v)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  `!j. MEM j (dfg_get_uses
       (dfg_add_inst (FOLDL (\d u. dfg_remove_use d u phi.inst_id)
                      (dfg_add_inst g a) (inst_uses phi))
                      (phi with inst_operands := ops)) v) <=>
       (MEM j (dfg_get_uses g v) /\ j.inst_id <> phi.inst_id) \/
       (j = a /\ v = w) \/
       (j = (phi with inst_operands := ops) /\ MEM (Var v) ops)` by
    (gen_tac >> irule sue_phi_update_uses >> simp[]) >>
  reverse conj_tac
  >- (reverse conj_tac >- simp[sue_phi_update_distinct] >>
      simp[sue_use_view_def] >>
      qabbrev_tac `p = phi with inst_operands := ops` >>
      `p.inst_id = phi.inst_id` by simp[Abbr `p`] >>
      qpat_x_assum `!j. MEM j _ <=> _` kall_tac >>
      fs[sue_phi_user_def] >> conj_tac >- metis_tac[] >> metis_tac[]) >>
  simp[sue_phi_user_def] >>
  qabbrev_tac `p = phi with inst_operands := ops` >>
  `p.inst_id = phi.inst_id` by simp[Abbr `p`] >>
  metis_tac[]
QED

Theorem sue_join_phi_edge_view[local]:
  ir_supply_inst_ok s /\ MEM v s.irs_used_vars /\
  MEM id s.irs_used_inst_ids /\ MEM phi.inst_id s.irs_used_inst_ids /\
  phi.inst_id <> id /\ sue_phi_user v phi g /\
  ALL_DISTINCT (dfg_get_uses g v) /\ sue_phi_slot phi.inst_operands edge ==>
  case sue_expand_phi_edge_supply bbs ids live (phi,g,m,s) edge of
    (p,h,m',t) =>
      sue_supply_extends s t /\ p.inst_id = phi.inst_id /\
      sue_phi_user v p h /\ sue_use_view v id g h /\
      ALL_DISTINCT (dfg_get_uses h v) /\
      (!e. FST e <> FST edge /\ sue_phi_slot phi.inst_operands e ==>
           sue_phi_slot p.inst_operands e)
Proof
  PairCases_on `edge` >> strip_tac >> simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >> simp[sue_supply_extends_refl,sue_use_view_refl] >>
  Cases_on `lookup_block edge1 bbs` >> simp[sue_supply_extends_refl,sue_use_view_refl] >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >>
  simp[sue_supply_extends_refl,sue_use_view_refl] >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  rename1 `sue_alloc_assign_supply s (Var w) = (a,newop,s1)` >>
  drule_all sue_alloc_assign_supply_extends >> strip_tac >>
  `a.inst_operands = [Var w]` by metis_tac[sue_alloc_assign_supply_payload] >>
  `?u. newop = Var u /\ u <> v /\ a.inst_id <> id /\ a.inst_id <> phi.inst_id` by
    (drule_all sue_alloc_assign_supply_contract >> metis_tac[]) >>
  simp[] >>
  `MEM (Var v) phi.inst_operands <=>
   v = w \/ MEM (Var v) (LUPDATE (Var u) (2 * edge0 + 1) phi.inst_operands)` by
    (irule sue_phi_replace_var >> fs[sue_phi_slot_def]) >>
  drule_all (SIMP_RULE (srw_ss()) [] sue_phi_patch_view) >> strip_tac >> simp[] >>
  rpt strip_tac >> irule sue_phi_slot_lupdate >> simp[]
QED

Theorem sue_join_phi_edges_view[local]:
  !edges phi g m s.
    ir_supply_inst_ok s /\ MEM v s.irs_used_vars /\
    MEM id s.irs_used_inst_ids /\ MEM phi.inst_id s.irs_used_inst_ids /\
    phi.inst_id <> id /\ sue_phi_user v phi g /\
    ALL_DISTINCT (dfg_get_uses g v) /\
    EVERY (sue_phi_slot phi.inst_operands) edges /\
    ALL_DISTINCT (MAP FST edges) ==>
    case FOLDL (sue_expand_phi_edge_supply bbs ids live) (phi,g,m,s) edges of
      (p,h,m',t) => sue_supply_extends s t /\ p.inst_id = phi.inst_id /\
        sue_phi_user v p h /\ sue_use_view v id g h /\
        ALL_DISTINCT (dfg_get_uses h v)
Proof
  Induct >> simp[sue_supply_extends_refl,sue_use_view_refl] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_phi_edge_supply bbs ids live (phi,g,m,s) h` >>
  PairCases_on `r` >>
  rename1 `sue_expand_phi_edge_supply bbs ids live (phi,g,m,s) h = (p1,g1,m1,s1)` >>
  `sue_supply_extends s s1 /\ p1.inst_id = phi.inst_id /\
   sue_phi_user v p1 g1 /\ sue_use_view v id g g1 /\
   ALL_DISTINCT (dfg_get_uses g1 v) /\
   (!e. FST e <> FST h /\ sue_phi_slot phi.inst_operands e ==>
        sue_phi_slot p1.inst_operands e)` by
    (drule_all sue_join_phi_edge_view >>
     disch_then (qspecl_then [`m`,`live`,`ids`,`bbs`] mp_tac) >> simp[]) >>
  `EVERY (sue_phi_slot p1.inst_operands) edges` by
    (simp[EVERY_MEM] >> qx_gen_tac `e` >> strip_tac >>
     `MEM (FST e) (MAP FST edges)` by (simp[MEM_MAP] >> metis_tac[]) >>
     `sue_phi_slot phi.inst_operands e` by fs[EVERY_MEM] >>
     `FST e <> FST h` by metis_tac[] >>
     pop_last_assum kall_tac >>
     first_x_assum (qspec_then `e` mp_tac) >> simp[]) >>
  `ir_supply_inst_ok s1 /\ MEM v s1.irs_used_vars /\
   MEM id s1.irs_used_inst_ids /\ MEM p1.inst_id s1.irs_used_inst_ids` by
    metis_tac[sue_supply_extends_members,sue_supply_extends_inst_ok] >>
  Cases_on `FOLDL (sue_expand_phi_edge_supply bbs ids live) (p1,g1,m1,s1) edges` >>
  PairCases_on `r` >> simp[] >>
  first_x_assum (qspecl_then [`p1`,`g1`,`m1`,`s1`] mp_tac) >>
  simp[] >> metis_tac[sue_supply_extends_trans,sue_use_view_trans]
QED

Theorem sue_expand_inst_supply_copy_sources[local]:
  sue_expand_inst_supply g s i = (out,t) ==>
  EVERY (\a. MEM (Var v) a.inst_operands ==> MEM (Var v) i.inst_operands)
    (FRONT out)
Proof
  Cases_on `sue_should_skip i.inst_opcode` >> simp[sue_expand_inst_supply_def] >>
  qabbrev_tac `ops = python_stack_operands i.inst_opcode i.inst_operands` >>
  Cases_on `sue_expand_ops_supply g (i with inst_operands := ops) s ops 0` >>
  PairCases_on `r` >> simp[] >> strip_tac >> gvs[FRONT_APPEND] >>
  drule sue_expand_ops_supply_syntax >> simp[EVERY_MEM,Abbr `ops`] >>
  rpt strip_tac >> qpat_x_assum `!a. MEM a q ==> ?op v. _` drule >>
  strip_tac >> gvs[]
QED

Theorem sue_expand_inst_supply_copy_ids[local]:
  ir_supply_inst_ok s /\ MEM i.inst_id s.irs_used_inst_ids /\
  sue_expand_inst_supply g s i = (out,t) ==>
  EVERY (\a. ~MEM a.inst_id s.irs_used_inst_ids) (FRONT out)
Proof
  strip_tac >> drule_all sue_expand_inst_supply_ids_ok >> strip_tac >>
  drule sue_expand_inst_supply_syntax >> strip_tac >>
  gvs[FRONT_APPEND,sue_ids_supply_ok_def,ALL_DISTINCT_APPEND,EVERY_MEM,MEM_MAP] >>
  metis_tac[]
QED

Theorem sue_join_inst_view[local]:
  ir_supply_inst_ok s /\ MEM v s.irs_used_vars /\
  MEM id s.irs_used_inst_ids /\ MEM i.inst_id s.irs_used_inst_ids /\
  i.inst_id <> id /\ sue_phi_user v i g /\
  ALL_DISTINCT (dfg_get_uses g v) /\
  (i.inst_opcode = PHI ==> phi_well_formed i.inst_operands) ==>
  case sue_expand_join_inst_supply bbs ids live (g,m,s) i of
    (h,m',t) => sue_supply_extends s t /\ sue_use_view v id g h /\
                 ALL_DISTINCT (dfg_get_uses h v)
Proof
  strip_tac >> simp[sue_expand_join_inst_supply_def] >>
  Cases_on `i.inst_opcode = PHI` >> simp[]
  >- (Cases_on `FOLDL (sue_expand_phi_edge_supply bbs ids live) (i,g,m,s)
                  (MAPi (\idx edge. (idx,edge)) (phi_pairs i.inst_operands))` >>
      PairCases_on `r` >> simp[] >>
      `EVERY (sue_phi_slot i.inst_operands)
         (MAPi (\idx edge. (idx,edge)) (phi_pairs i.inst_operands))` by
        metis_tac[sue_phi_slots_initial] >>
      `ALL_DISTINCT (MAP FST (MAPi (\idx edge. (idx,edge)) (phi_pairs i.inst_operands)))` by
        simp[MAPi_GENLIST,MAP_GENLIST,combinTheory.o_DEF,combinTheory.S_DEF,
             combinTheory.C_DEF,ALL_DISTINCT_GENLIST] >>
      drule_all sue_join_phi_edges_view >>
      disch_then (qspecl_then [`live`,`ids`,`bbs`,`m`] mp_tac) >> simp[]) >>
  Cases_on `sue_should_skip i.inst_opcode` >> simp[sue_supply_extends_refl,sue_use_view_refl] >>
  Cases_on `sue_expand_inst_supply g s i` >> rename1 `_ = (out,t)` >> simp[] >>
  drule_all sue_expand_inst_supply_extends >> simp[] >> strip_tac >>
  irule sue_dfg_add_copies >> simp[] >> qexists `MEM (Var v) i.inst_operands` >>
  reverse conj_tac
  >- (drule_all sue_expand_inst_supply_copy_ids >> strip_tac >>
      drule sue_expand_inst_supply_copy_sources >> fs[EVERY_MEM] >> metis_tac[]) >>
  strip_tac >> qexists `i` >> fs[sue_phi_user_def]
QED

Theorem sue_phi_user_view[local]:
  sue_phi_user v i g /\ sue_use_view v i.inst_id g h ==> sue_phi_user v i h
Proof
  simp[sue_phi_user_def,sue_use_view_def] >> metis_tac[]
QED

Definition sue_use_state_def[local]:
  sue_use_state v d todo (g,m,s) <=>
    ir_supply_inst_ok s /\ MEM v s.irs_used_vars /\
    ALL_DISTINCT (dfg_get_uses g v) /\
    (!i. MEM i todo ==> MEM i.inst_id s.irs_used_inst_ids /\
                        sue_phi_user v i g /\ sue_use_view v i.inst_id d g)
End

Theorem sue_join_use_state_step[local]:
  todo <> [] /\ ALL_DISTINCT (MAP (\j. j.inst_id) (i::todo)) /\
  (i.inst_opcode = PHI ==> phi_well_formed i.inst_operands) /\
  sue_use_state v d (i::todo) st ==>
  sue_use_state v d todo (sue_expand_join_inst_supply bbs ids live st i)
Proof
  PairCases_on `st` >> rename1 `sue_use_state v d (i::todo) (g,m,s)` >>
  simp[sue_use_state_def] >> strip_tac >>
  Cases_on `sue_expand_join_inst_supply bbs ids live (g,m,s) i` >> PairCases_on `r` >>
  rename1 `_ = (h,m',t)` >> simp[sue_use_state_def] >>
  `MEM i.inst_id s.irs_used_inst_ids /\ sue_phi_user v i g` by metis_tac[] >>
  `!j. MEM j todo ==> sue_supply_extends s t /\ sue_use_view v j.inst_id g h /\
       ALL_DISTINCT (dfg_get_uses h v)` by
    (rpt gen_tac >> strip_tac >>
     `MEM j.inst_id s.irs_used_inst_ids /\ i.inst_id <> j.inst_id` by
       (gvs[MEM_MAP] >> metis_tac[]) >>
     drule_all sue_join_inst_view >>
     disch_then (qspecl_then [`m`,`live`,`ids`,`bbs`] mp_tac) >> simp[]) >>
  `sue_supply_extends s t /\ ALL_DISTINCT (dfg_get_uses h v)` by
    (Cases_on `todo` >> fs[] >> metis_tac[]) >>
  `ir_supply_inst_ok t /\ MEM v t.irs_used_vars` by
    metis_tac[sue_supply_extends_inst_ok,sue_supply_extends_members] >>
  simp[] >> rpt strip_tac >>
  metis_tac[sue_supply_extends_members,sue_use_view_trans,sue_phi_user_view]
QED

Theorem sue_join_insts_view[local]:
  !pre todo st.
    todo <> [] /\ ALL_DISTINCT (MAP (\j. j.inst_id) (pre ++ todo)) /\
    EVERY (\i. i.inst_opcode = PHI ==> phi_well_formed i.inst_operands) pre /\
    sue_use_state v d (pre ++ todo) st ==>
    sue_use_state v d todo
      (FOLDL (sue_expand_join_inst_supply bbs ids live) st pre)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  irule sue_join_use_state_step >> simp[]
QED

Theorem sue_join_blocks_view[local]:
  !bbs todo st.
    todo <> [] /\ ALL_DISTINCT (MAP (\j. j.inst_id) (fn_insts_blocks bbs ++ todo)) /\
    EVERY (\i. i.inst_opcode = PHI ==> phi_well_formed i.inst_operands)
      (fn_insts_blocks bbs) /\
    sue_use_state v d (fn_insts_blocks bbs ++ todo) st ==>
    sue_use_state v d todo (FOLDL (sue_join_block_step fn) st bbs)
Proof
  Induct >> simp[fn_insts_blocks_def,APPEND_ASSOC] >> rpt strip_tac >>
  first_x_assum irule >>
  simp[] >> conj_tac >- fs[MAP_APPEND,ALL_DISTINCT_APPEND] >>
  simp[sue_join_block_step_def] >> irule sue_join_insts_view >>
  fs[APPEND_ASSOC,MAP_APPEND,ALL_DISTINCT_APPEND] >> metis_tac[]
QED

Theorem sue_use_state_initial[local]:
  fn_inst_ids_distinct fn /\ ir_supply_inst_ok s /\
  ir_supply_covers_fn s fn /\ MEM v (fn_ir_vars fn) ==>
  sue_use_state v (dfg_build_function fn) (fn_insts fn)
    (dfg_build_function fn,FEMPTY : num |-> instruction list,s)
Proof
  simp[sue_use_state_def,sue_dfg_build_distinct,sue_use_view_refl] >>
  strip_tac >>
  `fn_ir_inst_ids fn = MAP (\i. i.inst_id) (fn_insts fn)` by
    (pure_rewrite_tac[fn_ir_inst_ids_def,fn_insts_def,fn_insts_blocks_map_id] >>
     simp[GSYM block_ir_inst_ids_def,ETA_THM]) >>
  `!i. MEM i (fn_insts fn) ==> MEM i.inst_id s.irs_used_inst_ids` by
    (fs[ir_supply_covers_fn_def,list_subset_def,EVERY_MEM,MEM_MAP] >> metis_tac[]) >>
  conj_tac >- fs[ir_supply_covers_fn_def,list_subset_def,EVERY_MEM] >>
  simp[sue_phi_user_def] >> rpt strip_tac >>
  metis_tac[dfg_build_function_uses_sound,dfg_build_function_uses_complete,
            fn_insts_id_unique,MEM_operand_vars_eq_Var]
QED

Theorem sue_fn_inst_wf_phi:
  fn_inst_wf fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==>
  phi_well_formed i.inst_operands
Proof
  strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]
QED

Definition sue_join_prefix_def:
  sue_join_prefix fn s before bb done =
    FOLDL (sue_expand_join_inst_supply fn.fn_blocks (block_ir_inst_ids bb)
           (live_vars_at (liveness_analyze fn) bb.bb_label
                         (phi_prefix_length bb.bb_instructions)))
      (FOLDL (sue_join_block_step fn) (dfg_build_function fn,FEMPTY,s) before)
      done
End

Theorem sue_join_prefix_view[local]:
  fn_inst_ids_distinct fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  fn_inst_wf fn /\ MEM v (fn_ir_vars fn) /\
  fn.fn_blocks = before ++ bb::after /\ bb.bb_instructions = done ++ i::todo ==>
  sue_use_state v (dfg_build_function fn) (i::todo ++ fn_insts_blocks after)
    (sue_join_prefix fn s before bb done)
Proof
  strip_tac >>
  qabbrev_tac `tail = i::(todo ++ fn_insts_blocks after)` >>
  `fn_insts fn = fn_insts_blocks before ++ (done ++ tail)` by
    simp[fn_insts_def,fn_insts_blocks_flat,MAP_APPEND,FLAT_APPEND,APPEND_ASSOC,Abbr `tail`] >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) (fn_insts fn))` by
    metis_tac[fn_inst_ids_distinct_all_distinct] >>
  `EVERY (\i. i.inst_opcode = PHI ==> phi_well_formed i.inst_operands) (fn_insts fn)` by
    (pure_rewrite_tac[EVERY_MEM] >> metis_tac[sue_fn_inst_wf_phi]) >>
  drule_all sue_use_state_initial >> strip_tac >>
  `tail <> []` by simp[Abbr `tail`] >>
  `sue_use_state v (dfg_build_function fn) (done ++ tail)
     (FOLDL (sue_join_block_step fn) (dfg_build_function fn,FEMPTY,s) before)` by
    (irule sue_join_blocks_view >>
     qpat_assum `fn_insts fn = _` (fn th => fs[th,APPEND_ASSOC,EVERY_APPEND]) >>
     first_assum ACCEPT_TAC) >>
  qunabbrev_tac `tail` >> simp[sue_join_prefix_def] >>
  irule sue_join_insts_view >>
  qpat_x_assum `EVERY _ (fn_insts fn)` mp_tac >>
  qpat_x_assum `ALL_DISTINCT (MAP _ (fn_insts fn))` mp_tac >>
  simp[MAP_APPEND,ALL_DISTINCT_APPEND,EVERY_APPEND] >> metis_tac[]
QED

Theorem sue_uses_singleton[local]:
  ALL_DISTINCT xs /\ MEM i xs ==>
  (LENGTH xs = 1 <=> !j. MEM j xs ==> j = i)
Proof
  Cases_on `xs` >> simp[] >> Cases_on `t` >> simp[] >> metis_tac[]
QED

Theorem sue_use_view_only[local]:
  sue_phi_user v i g /\ sue_use_view v i.inst_id d g ==>
  ((!j. MEM j (dfg_get_uses g v) ==> j = i) <=>
   (!j. MEM j (dfg_get_uses d v) ==> j = i))
Proof
  simp[sue_phi_user_def,sue_use_view_def] >> metis_tac[]
QED

Theorem sue_join_prefix_uses_singleton[local]:
  fn_inst_ids_distinct fn /\ fn_inst_wf fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  fn.fn_blocks = before ++ bb::after /\ bb.bb_instructions = done ++ i::todo /\
  sue_join_prefix fn s before bb done = (g,m,t) /\ MEM (Var v) i.inst_operands ==>
  (LENGTH (dfg_get_uses g v) = 1 <=>
   LENGTH (dfg_get_uses (dfg_build_function fn) v) = 1)
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by (irule MEM_fn_insts >> qexists `bb` >> simp[]) >>
  `MEM v (fn_ir_vars fn)` by
    (simp[fn_ir_vars_def, block_ir_vars_def, inst_ir_vars_def, inst_uses_def,
          MEM_FLAT, MEM_MAP, PULL_EXISTS, MEM_operand_vars_eq_Var] >>
     qexistsl [`bb`, `i`] >> simp[]) >>
  drule_all sue_join_prefix_view >> simp[sue_use_state_def] >> strip_tac >>
  `sue_phi_user v i g /\ sue_use_view v i.inst_id (dfg_build_function fn) g` by metis_tac[] >>
  `MEM i (dfg_get_uses (dfg_build_function fn) v)` by
    metis_tac[dfg_build_function_uses_complete,MEM_operand_vars_eq_Var] >>
  `MEM i (dfg_get_uses g v)` by fs[sue_phi_user_def] >>
  `LENGTH (dfg_get_uses g v) = 1 <=> !j. MEM j (dfg_get_uses g v) ==> j = i` by
    (irule sue_uses_singleton >> simp[]) >>
  `LENGTH (dfg_get_uses (dfg_build_function fn) v) = 1 <=>
   !j. MEM j (dfg_get_uses (dfg_build_function fn) v) ==> j = i` by
    (irule sue_uses_singleton >> simp[sue_dfg_build_distinct]) >>
  simp[] >> irule sue_use_view_only >> simp[]
QED

(* This is the prefix immediately before i, not the graph after its own
   copies have been recorded.  PHI slot alignment follows from fn_inst_wf. *)
Theorem sue_join_prefix_needs_assign:
  fn_inst_ids_distinct fn /\ fn_inst_wf fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  fn.fn_blocks = before ++ bb::after /\ bb.bb_instructions = done ++ i::todo /\
  sue_join_prefix fn s before bb done = (g,m,t) ==>
  !k. sue_needs_assign g
         (i with inst_operands := python_stack_operands i.inst_opcode i.inst_operands) k =
      sue_needs_assign (dfg_build_function fn)
         (i with inst_operands := python_stack_operands i.inst_opcode i.inst_operands) k
Proof
  strip_tac >> qx_gen_tac `k` >>
  qabbrev_tac `ops = python_stack_operands i.inst_opcode i.inst_operands` >>
  Cases_on `k >= LENGTH ops` >> simp[sue_needs_assign_def] >>
  Cases_on `EL k ops` >> simp[] >>
  rename1 `EL k ops = Var v` >>
  `MEM (Var v) i.inst_operands` by
    (`MEM (Var v) ops` suffices_by simp[Abbr `ops`] >>
     `k < LENGTH ops` by decide_tac >> metis_tac[EL_MEM]) >>
  drule_all sue_join_prefix_uses_singleton >> simp[]
QED

Theorem sue_expand_ops_supply_needs_cong[local]:
  !ops s k.
    (!n. sue_needs_assign g i n = sue_needs_assign h i n) ==>
    sue_expand_ops_supply g i s ops k = sue_expand_ops_supply h i s ops k
Proof
  Induct >> simp[sue_expand_ops_supply_def] >> rpt strip_tac >>
  Cases_on `sue_needs_assign h i k` >> simp[] >>
  Cases_on `sue_alloc_assign_supply s h'` >> PairCases_on `r` >> simp[]
QED

Theorem sue_join_prefix_expand_inst:
  fn_inst_ids_distinct fn /\ fn_inst_wf fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  fn.fn_blocks = before ++ bb::after /\ bb.bb_instructions = done ++ i::todo /\
  sue_join_prefix fn s before bb done = (g,m,t) ==>
  sue_expand_inst_supply g t i =
  sue_expand_inst_supply (dfg_build_function fn) t i
Proof
  strip_tac >> drule_all sue_join_prefix_needs_assign >>
  disch_then (strip_assume_tac o MATCH_MP sue_expand_ops_supply_needs_cong) >>
  simp[sue_expand_inst_supply_def]
QED
