Theory makeSsaCurrentPrefixMaps
Ancestors
  o1FrameLockstep finite_map pred_set list

Definition current_prefix_pull_def:
  current_prefix_pull owner inst R z x <=>
    (?d src. inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [d] /\
      inst.inst_operands = [Var src] /\ z = src /\ owner src x /\ ?v. R d v) \/
    (~MEM z inst.inst_outputs /\ R z x)
End

Definition current_prefix_back_def:
  (current_prefix_back owner [] M z x <=> FLOOKUP M z = SOME x) /\
  (current_prefix_back owner (inst::rest) M z x <=>
    current_prefix_pull owner inst (current_prefix_back owner rest M) z x)
End

Definition current_prefix_functional_def:
  current_prefix_functional R <=> !z x y. R z x /\ R z y ==> x = y
End

Definition current_prefix_map_def:
  current_prefix_map owner xs M =
    @m. !z x. FLOOKUP m z = SOME x <=> current_prefix_back owner xs M z x
End

Theorem current_prefix_pull_finite:
  FINITE {z | ?x. R z x} ==>
  FINITE {z | ?x. current_prefix_pull owner inst R z x}
Proof
  strip_tac >>
  Cases_on `?d src. inst.inst_opcode = ASSIGN /\
    inst.inst_outputs = [d] /\ inst.inst_operands = [Var src]`
  >- (pop_assum strip_assume_tac >>
      irule SUBSET_FINITE >>
      qexists `src INSERT {z | ?x. R z x}` >>
      simp[SUBSET_DEF, current_prefix_pull_def] >> metis_tac[]) >>
  irule SUBSET_FINITE >> qexists `{z | ?x. R z x}` >>
  simp[SUBSET_DEF, current_prefix_pull_def] >> metis_tac[]
QED

Theorem current_prefix_back_finite:
  !xs M. FINITE {z | ?x. current_prefix_back owner xs M z x}
Proof
  Induct >> simp[current_prefix_back_def]
  >- (gen_tac >>
      `{z | ?x. FLOOKUP M z = SOME x} = FDOM M` by
        (simp[EXTENSION, FLOOKUP_DEF] >> metis_tac[]) >> simp[]) >>
  rpt gen_tac >> irule current_prefix_pull_finite >> simp[]
QED

Theorem current_prefix_relation_map[local]:
  FINITE {z | ?x. R z x} /\ current_prefix_functional R ==>
  ?m. !z x. FLOOKUP m z = SOME x <=> R z x
Proof
  strip_tac >>
  qexists `FUN_FMAP (\z. @x. R z x) {z | ?x. R z x}` >>
  simp[FLOOKUP_FUN_FMAP] >> rpt gen_tac >>
  Cases_on `?v. R z v` >> simp[]
  >- (SELECT_ELIM_TAC >> fs[current_prefix_functional_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem current_prefix_map_lookup:
  current_prefix_functional (current_prefix_back owner xs M) ==>
  (FLOOKUP (current_prefix_map owner xs M) z = SOME x <=>
   current_prefix_back owner xs M z x)
Proof
  strip_tac >>
  `?m. !z x. FLOOKUP m z = SOME x <=> current_prefix_back owner xs M z x` by
    (irule current_prefix_relation_map >> simp[current_prefix_back_finite]) >>
  simp[current_prefix_map_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

Theorem current_prefix_map_nil:
  current_prefix_map owner [] M = M
Proof
  `current_prefix_functional (current_prefix_back owner [] M)` by
    (simp[current_prefix_functional_def, current_prefix_back_def] >>
     rpt strip_tac >> gvs[]) >>
  simp[fmap_eq_flookup] >> gen_tac >>
  Cases_on `FLOOKUP M x` >>
  metis_tac[current_prefix_map_lookup, current_prefix_back_def,
    optionTheory.option_CASES, optionTheory.NOT_NONE_SOME]
QED

Theorem current_prefix_map_copy:
  current_prefix_functional (current_prefix_back owner (inst::xs) M) /\
  current_prefix_functional (current_prefix_back owner xs M) /\
  ((?dst src. inst.inst_opcode = ASSIGN /\
      inst.inst_outputs = [dst] /\ inst.inst_operands = [Var src]) \/
   inst.inst_outputs = []) /\
  (!dst src x. inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [dst] /\
    inst.inst_operands = [Var src] /\ current_prefix_back owner xs M dst x ==>
    ?y. owner src y /\ (y = x \/ phi_alias fn st x y)) ==>
  copy_rename_ok fn st (current_prefix_map owner (inst::xs) M) inst
    (current_prefix_map owner xs M)
Proof
  strip_tac >> simp[copy_rename_ok_def, current_prefix_map_lookup] >>
  rpt strip_tac
  >- (Cases_on `x' = dst` >> gvs[]
      >- (simp[current_prefix_back_def, current_prefix_pull_def] >> metis_tac[]) >>
      simp[current_prefix_back_def, current_prefix_pull_def]) >>
  simp[current_prefix_back_def, current_prefix_pull_def]
QED

Theorem current_prefix_map_phis:
  current_prefix_functional (current_prefix_back owner xs M) /\
  (!z x. current_prefix_back owner xs M z x ==>
    OPTREL (op_rename sg) (phi_eff prev x old) (phi_eff prev z new)) ==>
  phis_rename_ok prev sg old new (current_prefix_map owner xs M)
Proof
  simp[phis_rename_ok_def, current_prefix_map_lookup]
QED

Theorem current_prefix_suffix_cons[local]:
  !k insts b. k < b /\ b <= LENGTH insts ==>
  TAKE (b-k) (DROP k insts) =
    EL k insts :: TAKE (b-SUC k) (DROP (SUC k) insts)
Proof
  Induct >> Cases_on `insts` >> simp[] >> rpt strip_tac
  >- (Cases_on `b` >> gvs[]) >>
  first_x_assum irule >> simp[]
QED

Theorem current_prefix_map_chain:
  a <= b /\ b <= LENGTH insts /\
  (!k. a <= k /\ k <= b ==>
    current_prefix_functional
      (current_prefix_back owner (TAKE (b-k) (DROP k insts)) M)) /\
  (!k. a <= k /\ k < b ==>
    ((?dst src. (EL k insts).inst_opcode = ASSIGN /\
      (EL k insts).inst_outputs = [dst] /\
      (EL k insts).inst_operands = [Var src]) \/
      (EL k insts).inst_outputs = [])) /\
  (!k dst src x. a <= k /\ k < b /\ (EL k insts).inst_opcode = ASSIGN /\
    (EL k insts).inst_outputs = [dst] /\ (EL k insts).inst_operands = [Var src] /\
    current_prefix_back owner (TAKE (b-SUC k) (DROP (SUC k) insts)) M dst x ==>
    ?y. owner src y /\ (y = x \/ phi_alias fn st x y)) ==>
  current_prefix_map owner (TAKE (b-b) (DROP b insts)) M = M /\
  (!k. a <= k /\ k < b ==>
    copy_rename_ok fn st
      (current_prefix_map owner (TAKE (b-k) (DROP k insts)) M)
      (EL k insts)
      (current_prefix_map owner (TAKE (b-SUC k) (DROP (SUC k) insts)) M))
Proof
  strip_tac >> conj_tac >- simp[current_prefix_map_nil] >>
  rpt strip_tac >>
  `TAKE (b-k) (DROP k insts) =
    EL k insts :: TAKE (b-SUC k) (DROP (SUC k) insts)` by
    (irule current_prefix_suffix_cons >> simp[]) >>
  simp[] >> irule current_prefix_map_copy >>
  `a <= SUC k /\ SUC k <= b` by decide_tac >>
  rpt conj_tac
  >~ [`current_prefix_functional (current_prefix_back owner (EL k insts :: _) M)`]
  >- (qpat_assum `!j. a <= j /\ j <= b ==> current_prefix_functional _`
        (qspec_then `k` mp_tac) >>
      (impl_tac >- decide_tac) >>
      qpat_assum `TAKE (b-k) (DROP k insts) = _`
        (fn th => simp_tac bool_ss [th]))
  >~ [`current_prefix_functional (current_prefix_back owner (TAKE (b-SUC k) _) M)`]
  >- (qpat_assum `!j. a <= j /\ j <= b ==> current_prefix_functional _`
        (qspec_then `SUC k` mp_tac) >> asm_simp_tac bool_ss []) >>
  qpat_assum `!j dst src x. a <= j /\ j < b /\ _ ==> _`
    (qspec_then `k` mp_tac) >>
  qpat_assum `!j. a <= j /\ j < b ==> _ \/ _`
    (qspec_then `k` mp_tac) >> asm_simp_tac bool_ss []
QED
