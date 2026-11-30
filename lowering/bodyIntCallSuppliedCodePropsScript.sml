(* Code segment boundaries for the supplied and omitted argument traversals. *)
Theory bodyIntCallSuppliedCodeProps
Ancestors externalEntryShape compileAppendProps fragExec exprLowering emitHelper venomInst
  compileEnv pair list arithmetic

Theorem intcall_argument_stage_extends:
  compile_stage_intcall_args compile_expr ce xs flags tys a = (ops,b) ==>
  cs_extends a b
Proof
  strip_tac >>
  qspecl_then [`compile_expr`, `ce`, `xs`, `flags`, `tys`, `a`]
    mp_tac externalEntryShapeTheory.compile_stage_intcall_args_labels >>
  simp[externalEntryShapeTheory.compile_expr_labels]
QED

Triviality intcall_invoke_emit_extends:
  (?ops u. emit_void INVOKE ops a = (u,b)) \/
  (?ops n rb results mid u.
     emit_multi_op INVOKE ops n a = (results,mid) /\
     store_multi_results rb results 0 mid = (u,b)) ==>
  cs_extends a b
Proof
  rpt strip_tac
  >- (mp_tac (Q.SPECL [`INVOKE`, `ops`, `a`, `K T`]
               externalEntryShapeTheory.emit_void_labels) >> simp[]) >>
  irule cs_extends_trans >> qexists_tac `mid` >> conj_tac
  >- (mp_tac (Q.SPECL [`INVOKE`, `ops`, `n`, `a`, `K T`]
               externalEntryShapeTheory.emit_multi_op_labels) >> simp[]) >>
  mp_tac (Q.SPECL [`rb`, `results`, `0`, `mid`, `K T`]
            externalEntryShapeTheory.store_multi_results_labels) >> simp[]
QED

Theorem intcall_invoke_tail_extends:
  ((result_count:num) <> 0 ==> ?ops rb results mid u.
      emit_multi_op INVOKE ops result_count a = (results,mid) /\
      store_multi_results rb results 0 mid = (u,b)) /\
  (result_count = 0 /\ (rbs:num) <> 0 ==> ?ops u. emit_void INVOKE ops a = (u,b)) /\
  (result_count = 0 /\ rbs = 0 ==> ?ops u. emit_void INVOKE ops a = (u,b)) ==>
  cs_extends a b
Proof
  Cases_on `result_count` >> Cases_on `rbs` >> simp[] >>
  metis_tac[intcall_invoke_emit_extends]
QED

Theorem intcall_code_cuts:
  cs_extends a b /\ cs_extends b c /\ cs_extends c e /\
  cs_extends e g /\ cs_extends g z /\ fn_has_code a z fn ==>
  fn_has_code a b fn /\ fn_has_code b c fn /\ fn_has_code c e fn /\
  fn_has_code e g fn
Proof
  rpt strip_tac >> irule fn_has_code_mid >>
  qpat_assum `fn_has_code a z fn` (irule_at Any) >>
  rpt conj_tac >> metis_tac[cs_extends_trans, cs_extends_refl]
QED
