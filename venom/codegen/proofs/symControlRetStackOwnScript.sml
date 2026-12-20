(* The typed return stack depends only on stack concretization. *)
Theory symControlRetStackOwn
Ancestors codegenSymRel symFrameControlFacts

Theorem sym_kinds_ret_stack_concretization_at:
  !cp fn ret srest ps ss.
  sym_kinds_ok_at sh cp fn ret srest ps ss ==>
  !front x lo ra values rest.
    ps.ps_stack = front ++ [Var x] /\ retpc_var fn x /\
    Var x <> dead_stack_marker /\
    (!op sv. MEM op front /\ op_kind_ok_at sh fn ret op sv ==> ?w. sv = Val w) /\
    LIST_REL (\sv w. sval_conc lo sv = SOME w)
      ss.sym_stack (ra :: values ++ rest) /\
    LENGTH values = LENGTH front ==>
    ss.sym_stack = Lab ret 0 :: MAP Val values ++ srest
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  fs[sym_kinds_ok_at_def] >>
  gvs[listTheory.REVERSE_APPEND, listTheory.LIST_REL_CONS1] >>
  `!sv. op_kind_ok_at sh fn ret (Var x) sv ==> sv = Lab ret 0` by
    (Cases_on `sh` >> simp[op_kind_ok_at_def, op_kind_ok_def]) >>
  qpat_x_assum `!sv. op_kind_ok_at sh fn ret (Var x) sv ==> _`
    (drule_all_then SUBST_ALL_TAC) >>
  rename1 `LIST_REL (op_kind_ok_at sh fn ret) (REVERSE front) payload` >>
  `payload = MAP Val values` by
    (irule word_kind_prefix_concretization_at >>
     metis_tac[listTheory.MEM_REVERSE, listTheory.LENGTH_REVERSE]) >> simp[]
QED
