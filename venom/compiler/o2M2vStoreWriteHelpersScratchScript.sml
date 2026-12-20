(* Write-member and AssignElimination facts shared by the two scratch trials. *)
Theory o2M2vStoreWriteHelpersScratch
Ancestors
  o2M2vStoreLineScratch assignElimDefs assignElimMap assignElimStructure
  assignElimPassProofs passSharedDefs o1ContractMakeSsaPtrOk
  makeSsaCurrentCfg venomWf venomWfProps venomInst venomFnInstsProofs
  finite_map list rich_list pred_set arithmetic

Theorem m2v_ssa_one_def:
  ssa_form fn /\ MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) = 1
Proof
  strip_tac >>
  `MEM d (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
    (irule makeSsaCurrentCfgTheory.ssa_outputs_single_def >> fs[wf_ssa_def,ssa_form_def]) >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)` >> fs[] >> Cases_on `t` >> fs[]
QED

(* ===== Unique write-member producers (shared by SCCP and affine folding) ===== *)

Theorem m2v_unique_def_owner:
  LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn)) = 1 /\
  MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\
  MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> i = j
Proof
  simp[LENGTH_EQ_1] >> strip_tac >> rename1 `FILTER _ _ = [d]` >>
  `MEM i [d] /\ MEM j [d]` by
    (qpat_assum `FILTER _ _ = [d]` (pure_rewrite_tac o single o SYM) >> simp[MEM_FILTER]) >>
  fs[]
QED

Theorem m2v_write_member_source:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
  a.inst_outputs = [ao] /\ m2v_write_member k fn ao w /\
  MEM i (fn_insts fn) /\ MEM w i.inst_outputs ==>
  (i = a /\ w = ao) \/
  (?u. i.inst_outputs = [w] /\ m2v_write_member k fn ao u /\
       (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
        k <= 4 /\
        (i.inst_opcode = ADD /\
          (i.inst_operands = [Var u; Lit 0w] \/ i.inst_operands = [Lit 0w; Var u]) \/
         i.inst_opcode = SUB /\ i.inst_operands = [Var u; Lit 0w])))
Proof
  strip_tac >> qpat_x_assum `m2v_write_member _ _ _ _` mp_tac >>
  simp[Once m2v_write_member_cases] >> strip_tac >>
  metis_tac[m2v_unique_def_owner, MEM]
QED

Theorem m2v_write_member_defining_inst:
  ~(k <= 4) /\ MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
  a.inst_outputs = [ao] /\ m2v_write_member k fn ao w /\
  MEM i (fn_insts fn) /\ MEM w i.inst_outputs ==>
  i = a \/ (?u. i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\
                i.inst_outputs = [w] /\ m2v_write_member k fn ao u)
Proof
  strip_tac >> drule_all m2v_write_member_source >> simp[] >> metis_tac[]
QED

Theorem m2v_ae_copy_source:
  FLOOKUP (assign_elim_copy fn) v = SOME src ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\
      i.inst_outputs = [v] /\ i.inst_operands = [src] /\
      is_forwardable_assign (phi_used_vars fn) i
Proof
  strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
  metis_tac[MEM_fn_insts, assign_elim_forwardable_shape]
QED

Theorem m2v_ae_inst_mem:
  MEM j (fn_insts (assign_elim_function fn)) <=>
  ?i. MEM i (fn_insts fn) /\ ~is_forwardable_assign (phi_used_vars fn) i /\
    j = if i.inst_opcode = PHI then i
        else subst_operands_map (assign_elim_copies fn) i
Proof
  pure_once_rewrite_tac[mssa_mem_fn_insts] >>
  simp[pin_block_mem, pin_list_mem, PULL_EXISTS] >>
  metis_tac[mssa_mem_fn_insts]
QED

(* The substitution includes one lookup before calling the resolver. *)
Theorem m2v_ae_subst_resolve:
  subst_op_map (assign_elim_copies fn) (Var v) =
    assign_elim_resolve (assign_elim_copy fn) (SUC (LENGTH (fn_insts fn))) (Var v)
Proof
  simp[subst_op_map_def, assign_elim_copies_def, finite_mapTheory.FLOOKUP_o_f,
       assign_elim_resolve_def] >> Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[]
QED

Theorem m2v_ae_copy_owner[local]:
  LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn)) = 1 /\
  MEM i (fn_insts fn) /\ i.inst_outputs = [v] ==>
  FLOOKUP (assign_elim_copy fn) v =
    if is_forwardable_assign (phi_used_vars fn) i
    then SOME (HD i.inst_operands) else NONE
Proof
  strip_tac >> Cases_on `FLOOKUP (assign_elim_copy fn) v`
  >- (fs[finite_mapTheory.flookup_thm, assign_elim_copy_domain] >> metis_tac[]) >>
  drule m2v_ae_copy_source >> strip_tac >>
  `?src. i.inst_operands = [src] /\
         FLOOKUP (assign_elim_copy fn) v = SOME src /\
         is_forwardable_assign (phi_used_vars fn) i` by
    metis_tac[m2v_unique_def_owner, MEM] >> gvs[]
QED

Theorem m2v_ae_write_resolve[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !n v. m2v_write_member 7 fn ao v ==>
    ?w. assign_elim_resolve (assign_elim_copy fn) n (Var v) = Var w /\
        m2v_write_member 7 fn ao w
Proof
  strip_tac >> Induct >- simp[assign_elim_resolve_def] >>
  gen_tac >> strip_tac >> simp[assign_elim_resolve_def] >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  drule m2v_ae_copy_source >> strip_tac >>
  `MEM v i.inst_outputs` by simp[] >>
  `i <> a` by (strip_tac >> gvs[]) >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`k` |-> `7`] m2v_write_member_defining_inst)) >>
  simp[] >> strip_tac >> gvs[]
QED

Theorem m2v_ae_resolve_stable[local]:
  !n op w. assign_elim_resolve m n op = Var w /\ FLOOKUP m w = NONE ==>
    assign_elim_resolve m (SUC n) op = Var w
Proof
  Induct >- simp[assign_elim_resolve_def] >>
  Cases >> simp[assign_elim_resolve_def] >>
  rename1 `FLOOKUP m v` >> Cases_on `FLOOKUP m v` >> simp[] >>
  rpt strip_tac >> first_x_assum drule_all >> simp[Once assign_elim_resolve_def]
QED

(* The available-copy bound applies at the old ASSIGN's own use of u.
   Once resolution reaches a variable outside the copy domain, taking one
   more step (the extra lookup built into the substitution map) is harmless. *)
Theorem m2v_ae_write_normalize[local]:
  wf_function fn /\ wf_ssa fn /\ MEM a (fn_insts fn) /\
  a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\
  m2v_write_member 7 fn ao u ==>
  assign_elim_resolve (assign_elim_copy fn) (LENGTH (fn_insts fn)) (Var u) =
  subst_op_map (assign_elim_copies fn) (Var u)
Proof
  strip_tac >> drule_all m2v_ae_write_resolve >>
  disch_then (qspec_then `LENGTH (fn_insts fn)` mp_tac) >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  qpat_assum `MEM i (fn_insts fn)` (mp_tac o MATCH_MP fn_insts_mem_block) >>
  disch_then (qx_choose_then `bb` strip_assume_tac) >>
  `def_available_at fn bb (SOME i) u` by
    (fs[wf_ssa_def, def_dominates_uses_def] >> first_x_assum drule_all >> simp[]) >>
  `CARD (FDOM (assign_elim_copy fn) INTER
          {x | def_available_at fn bb (SOME i) x}) <= LENGTH (fn_insts fn)` by
    (irule arithmeticTheory.LESS_EQ_TRANS >> qexists `CARD (FDOM (assign_elim_copy fn))` >>
     simp[assign_elim_copy_domain_bound, pred_setTheory.CARD_SUBSET]) >>
  `ssa_form fn /\ fn_defs_reach_uses fn` by metis_tac[wf_ssa_def, venomWfPropsTheory.wf_ssa_defs_reach_uses] >>
  `w NOTIN FDOM (assign_elim_copy fn)` by
    (mp_tac (Q.SPECL [`LENGTH (fn_insts fn)`,`bb`,`SOME i`,`Var u`]
       (Q.GENL [`n`,`bb`,`point`,`op`] (SPEC_ALL assign_elim_resolve_available))) >> simp[]) >>
  `FLOOKUP (assign_elim_copy fn) w = NONE` by simp[finite_mapTheory.flookup_thm] >>
  simp[m2v_ae_subst_resolve] >> metis_tac[m2v_ae_resolve_stable]
QED

Theorem m2v_ae_write_forward:
  wf_function fn /\ wf_ssa fn /\ MEM a (fn_insts fn) /\
  a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !v. m2v_write_member 7 fn ao v ==>
      ?w. subst_op_map (assign_elim_copies fn) (Var v) = Var w /\
          m2v_write_member 8 (assign_elim_function fn) ao w
Proof
  strip_tac >>
  `ssa_form (assign_elim_function fn)` by metis_tac[wf_ssa_def, assign_elim_pin_preserves_ssa_form] >>
  ho_match_mp_tac m2v_write_member_strongind >> simp[] >> conj_tac
  >- (strip_tac >>
      `~is_forwardable_assign (phi_used_vars fn) a` by
        (strip_tac >> drule assign_elim_forwardable_shape >> simp[]) >>
      `FLOOKUP (assign_elim_copy fn) ao = NONE` by (drule_all m2v_ae_copy_owner >> simp[]) >>
      simp[m2v_ae_subst_resolve, assign_elim_resolve_def] >>
      irule (cj 1 m2v_write_member_rules) >> irule m2v_ssa_one_def >>
      simp[] >> qexists `subst_operands_map (assign_elim_copies fn) a` >>
      simp[subst_operands_map_def, m2v_ae_inst_mem] >> qexists `a` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  rename [`i.inst_outputs = [dst]`, `i.inst_operands = [Var src]`,
          `subst_op_map (assign_elim_copies fn) (Var src) = Var norm`] >>
  drule_all m2v_ae_copy_owner >> strip_tac >>
  Cases_on `is_forwardable_assign (phi_used_vars fn) i` >> fs[]
  >- (drule_all m2v_ae_write_normalize >> strip_tac >>
      qexists `norm` >> simp[SimpLHS, m2v_ae_subst_resolve, Once assign_elim_resolve_def]) >>
  qexists `dst` >> conj_tac
  >- simp[m2v_ae_subst_resolve, Once assign_elim_resolve_def] >>
  `MEM (subst_operands_map (assign_elim_copies fn) i) (fn_insts (assign_elim_function fn))` by
    (simp[m2v_ae_inst_mem] >> qexists `i` >> simp[]) >>
  irule (cj 2 m2v_write_member_rules) >> conj_tac
  >- (irule m2v_ssa_one_def >> simp[] >>
      qexists `subst_operands_map (assign_elim_copies fn) i` >> simp[subst_operands_map_def]) >>
  qexistsl [`subst_operands_map (assign_elim_copies fn) i`, `norm`] >>
  simp[subst_operands_map_def]
QED

