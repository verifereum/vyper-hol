Theory readonlyInvokeCopyFwdLabels
Ancestors
  readonlyInvokeCopyFwdDefs readonlyInvokeCopyFwdPlan invokeCopyFwdCommonDefs
  venomInst passSharedDefs While list pair combin

Triviality ricf_round_preserves_labels:
  fn_labels (SND (ricf_function_step ctx fn)) = fn_labels fn
Proof
  simp[fn_labels_def] >>
  metis_tac[ricf_function_step_certificate, ricf_round_certificate_structure]
QED

Theorem ricf_transform_fn_labels:
  fn_labels (ricf_transform_function fn_meta ctx_fns rma fn) = fn_labels fn
Proof
  simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance (T,ctx0,fn)` >>
  Cases_on `OWHILE guard advance (T,ctx0,fn)` >> simp[] >>
  rename1 `OWHILE guard advance _ = SOME result` >> PairCases_on `result` >>
  `fn_labels result2 = fn_labels fn` by
    (mp_tac (OWHILE_INV_IND
      |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
      |> Q.INST [`P` |-> `\(changed,ctx,cur). fn_labels cur = fn_labels fn`]
      |> Q.SPECL [`guard`, `advance`, `(T,ctx0,fn)`]) >>
     impl_tac
     >- (simp[] >> gen_tac >> PairCases_on `x` >>
         simp[Abbr `guard`, Abbr `advance`] >>
         Cases_on `ricf_function_step x1 x2` >> rename1 `_ = (changed,next)` >>
         Cases_on `changed` >> gvs[] >>
         metis_tac[ricf_round_preserves_labels, SND]) >>
     disch_then (qspec_then `(result0,result1,result2)` mp_tac) >> simp[]) >>
  `!f. fn_labels (clear_nops_function f) = fn_labels f` by
    simp[fn_labels_def, clear_nops_function_def, MAP_MAP_o, o_DEF, clear_nops_block_def] >>
  simp[pairTheory.UNCURRY] >> rw[]
QED
