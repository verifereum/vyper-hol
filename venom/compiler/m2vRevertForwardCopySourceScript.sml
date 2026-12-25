(*
 * Scratch: a kept RETURNDATACOPY succeeds on the source when it succeeds
 * on the target.  The step reads only its operand values and the length
 * of the return data; V holds target variables the instruction does not
 * name.
 *)
Theory m2vRevertForwardCopySource
Ancestors
  taintAgree ptrDiscipline venomExecSemantics venomState finite_map pred_set
  list

Theorem taint_agree_restricted_returndatacopy_source_ok:
  taint_ok func tn inst s /\
  taint_agree dyn D X tn s (t with vs_vars := DRESTRICT t.vs_vars (COMPL V)) /\
  inst.inst_opcode = RETURNDATACOPY /\
  (!v. MEM (Var v) inst.inst_operands ==> v NOTIN V) /\
  step_inst_base inst t = OK te ==>
  ?se. step_inst_base inst s = OK se
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==>
        eval_operand op s = eval_operand op t` by
    (rpt strip_tac >>
     `eval_operand op s =
      eval_operand op (t with vs_vars := DRESTRICT t.vs_vars (COMPL V))` by
       (irule taint_agree_operand_clean >> gvs[taint_ok_def] >>
        metis_tac[]) >>
     Cases_on `op` >>
     gvs[eval_operand_def, lookup_var_def, FLOOKUP_DRESTRICT] >>
     res_tac >> gvs[]) >>
  `s.vs_returndata = t.vs_returndata` by
    (drule taint_agree_read_fields >> simp[]) >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs(), DISJ_IMP_THM,
      FORALL_AND_THM] >>
  simp[]
QED
