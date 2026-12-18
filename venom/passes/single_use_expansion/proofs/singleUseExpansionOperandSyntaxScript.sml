(* Syntax of the stack-ordered instruction expansion, independent of supply validity. *)
Theory singleUseExpansionOperandSyntax
Ancestors
  singleUseExpansionDefs venomInst list rich_list irSupply fcgDefs

Theorem sue_alloc_assign_supply_payload:
  sue_alloc_assign_supply s op = (a,newop,s') ==>
  a.inst_id = s.irs_next_inst /\
  ?v. a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
      a.inst_outputs = [v] /\ newop = Var v
Proof
  Cases_on `fresh_ir_var s` >>
  drule fresh_ir_var_contract >> strip_tac >>
  simp[sue_alloc_assign_supply_def, fresh_inst_id_def] >>
  strip_tac >> gvs[]
QED

Theorem sue_suffix_cons[local]:
  h::t = DROP k xs ==>
  k < LENGTH xs /\ EL k xs = h /\ t = DROP (k + 1) xs
Proof
  disch_then (assume_tac o SYM) >>
  `k < LENGTH xs` by
    (`DROP k xs <> []` by (pure_asm_rewrite_tac[] >> simp[]) >> fs[]) >>
  drule rich_listTheory.DROP_EL_CONS >> simp[]
QED

Theorem sue_expand_ops_supply_syntax:
  !ops dfg inst s k assigns new_ops s'.
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
    LENGTH new_ops = LENGTH ops /\
    EVERY (\a. a.inst_opcode = ASSIGN) assigns /\
    (ops = DROP k inst.inst_operands ==>
     LIST_REL (\op newop. newop = op \/
       ?a v. MEM a assigns /\ a.inst_opcode = ASSIGN /\
             a.inst_operands = [op] /\ a.inst_outputs = [v] /\
             newop = Var v /\
             ((?w. op = Var w) \/ (?w. op = Lit w))) ops new_ops /\
     EVERY (\a. ?op v. MEM op ops /\
       ((?w. op = Var w) \/ (?w. op = Lit w)) /\
       a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
       a.inst_outputs = [v]) assigns)
Proof
  Induct
  >- simp[sue_expand_ops_supply_def] >>
  rpt gen_tac >> simp[Once sue_expand_ops_supply_def] >>
  Cases_on `sue_needs_assign dfg inst k` >> simp[]
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (copy,newop,s1)` >>
      Cases_on `sue_expand_ops_supply dfg inst s1 ops (k + 1)` >> PairCases_on `r` >>
      first_x_assum drule >> strip_tac >>
      drule sue_alloc_assign_supply_payload >> strip_tac >>
      simp[] >> strip_tac >> gvs[] >>
      strip_tac >> drule sue_suffix_cons >> strip_tac >>
      sg `(?w. h = Var w) \/ (?w. h = Lit w)`
      >- (Cases_on `h` >> gvs[sue_needs_assign_def]) >>
      qpat_x_assum `ops = DROP (k + 1) _ ==> _` drule >>
      strip_tac >> simp[] >>
      (rpt conj_tac
       >- metis_tac[]
       >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[] >>
           metis_tac[]) >>
       fs[EVERY_MEM] >> metis_tac[])) >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (k + 1)` >> PairCases_on `r` >>
  first_x_assum drule >> strip_tac >>
  simp[] >> strip_tac >> gvs[] >>
  strip_tac >> drule sue_suffix_cons >> strip_tac >>
  qpat_x_assum `ops = DROP (k + 1) _ ==> _` drule >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem sue_ops_syntax_label_rel:
  ops = DROP k inst.inst_operands /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
  LIST_REL (\x y. !l. x = Label l <=> y = Label l) ops new_ops
Proof
  rpt strip_tac >> drule sue_expand_ops_supply_syntax >>
  simp[] >> strip_tac >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[]
QED

Theorem sue_stack_operands_label_rel[local]:
  LIST_REL (\x y. !l. x = Label l <=> y = Label l)
    (python_stack_operands opc ops) stored' ==>
  LIST_REL (\x y. !l. x = Label l <=> y = Label l)
    ops (python_stack_operands opc stored')
Proof
  strip_tac >> drule LIST_REL_LENGTH >>
  Cases_on `LENGTH ops < 2 \/ ir_specific_operand_order opc` >>
  fs[python_stack_operands_def] >> strip_tac >> simp[] >>
  drule LIST_REL_REVERSE >> pure_rewrite_tac[REVERSE_REVERSE] >>
  disch_then ACCEPT_TAC
QED

Theorem sue_expand_inst_supply_syntax:
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  ?pre ops.
    out = pre ++ [inst with inst_operands := ops] /\
    EVERY (\a. ?op v.
      ((?w. op = Var w) \/ (?w. op = Lit w)) /\
      a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
      a.inst_outputs = [v]) pre /\
    LIST_REL (\x y. !l. x = Label l <=> y = Label l) inst.inst_operands ops
Proof
  Cases_on `sue_should_skip inst.inst_opcode`
  >- (simp[sue_expand_inst_supply_def] >> strip_tac >>
      qexistsl [`[]`, `inst.inst_operands`] >> simp[LIST_REL_refl]) >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (inst with inst_operands := stored) s stored 0` >>
  PairCases_on `r` >>
  rename1 `sue_expand_ops_supply _ _ _ _ _ = (pre,stored',s1)` >>
  simp[sue_expand_inst_supply_def] >> strip_tac >>
  qexistsl [`pre`, `python_stack_operands inst.inst_opcode stored'`] >> simp[] >>
  conj_tac
  >- (drule sue_expand_ops_supply_syntax >> simp[] >> strip_tac >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  irule sue_stack_operands_label_rel >>
  qpat_x_assum `Abbrev (stored = _)` (SUBST1_TAC o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  irule sue_ops_syntax_label_rel >> simp[] >> goal_assum (drule_at Any) >> simp[]
QED

Theorem sue_assign_prefix_no_invokes:
  EVERY (\a. a.inst_opcode = ASSIGN) pre ==> get_invoke_targets pre = []
Proof
  Induct_on `pre` >> simp[get_invoke_targets_def]
QED

Theorem sue_label_rel_get_invoke_labels:
  LIST_REL (\x y. !l. x = Label l <=> y = Label l) inst.inst_operands ops ==>
  MAP FST (get_invoke_targets [inst with inst_operands := ops]) =
  MAP FST (get_invoke_targets [inst])
Proof
  Cases_on `inst.inst_opcode = INVOKE` >> simp[get_invoke_targets_def] >>
  Cases_on `inst.inst_operands` >> Cases_on `ops` >>
  simp[get_invoke_targets_def] >>
  rename1 `inst.inst_operands = old::_` >>
  rename1 `inst with inst_operands := new::_` >>
  Cases_on `old` >> Cases_on `new` >> simp[] >> strip_tac >>
  first_x_assum (qspec_then `s` mp_tac) >> simp[]
QED

Theorem sue_label_rel_mem:
  LIST_REL (\x y. !l. x = Label l <=> y = Label l) xs ys ==>
  (MEM (Label l) ys <=> MEM (Label l) xs)
Proof
  strip_tac >> iff_tac >> strip_tac
  >- (drule_all LIST_REL_MEM_IMP_R >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP >> metis_tac[]
QED
