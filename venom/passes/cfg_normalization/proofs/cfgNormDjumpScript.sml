Theory cfgNormDjump
Ancestors
  venomExecSemantics venomExecProofs venomState venomInst list
Libs
  stepInstBaseLib

Theorem extract_labels_map_label[local,simp]:
  extract_labels (MAP Label ls) = SOME ls
Proof
  Induct_on `ls` >> simp[extract_labels_def]
QED

Theorem step_inst_base_djmp_ok[local]:
  i.inst_opcode = DJMP /\ i.inst_operands = sel :: MAP Label ls ==>
  (step_inst_base i s = OK t <=>
   ?a l. eval_operand sel s = SOME a /\ resolve_label_addr s.vs_labels a = SOME l /\
         MEM l ls /\ t = jump_to l s)
Proof
  simp[stepInstBaseLib.opcode_clause ``DJMP``, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem step_inst_base_djmp_relabel:
  i.inst_opcode = DJMP /\ i.inst_operands = sel :: MAP Label ls /\
  j.inst_opcode = DJMP /\ j.inst_operands = sel' :: MAP Label (MAP move ls) /\
  eval_operand sel s = eval_operand sel' s' /\
  (!l. MEM l ls ==>
       ?a. resolve_label_addr s.vs_labels a = SOME l /\
           resolve_label_addr s'.vs_labels a = SOME (move l)) ==>
  ((?u. step_inst_base i s = OK u) \/ (?u. step_inst_base j s' = OK u) ==>
   ?l. MEM l ls /\ step_inst_base i s = OK (jump_to l s) /\
                   step_inst_base j s' = OK (jump_to (move l) s'))
Proof
  strip_tac >> imp_res_tac step_inst_base_djmp_ok >>
  fs[MEM_MAP, PULL_EXISTS] >>
  strip_tac >>
  rename1 `MEM l ls` >>
  qexists_tac `l` >> simp[] >>
  first_x_assum (qspec_then `l` mp_tac) >> simp[] >>
  strip_tac >>
  metis_tac[resolve_label_addr_some_unique, optionTheory.SOME_11]
QED
