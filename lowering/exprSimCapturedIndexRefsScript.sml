(* References evaluated before the index are still live after it. *)
Theory exprSimCapturedIndexRefs
Ancestors
  exprSimWordArgs loweringPosts freshWrites fragGasOriginPtr gasOriginPtrLabels
  venomState option list

Theorem captured_index_live_refs_frame:
  expr_post H ctx fn cenv cx idx mid sm st2 s fin v iop it /\
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
    (s,G,tn) marks (OK it,G',tn') /\
  EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) refs /\
  EVERY (\op. IS_SOME (eval_operand op s)) refs ==>
  EVERY (\op. eval_operand op it = eval_operand op s) refs
Proof
  simp[EVERY_MEM] >> strip_tac >>
  drule_then assume_tac expr_post_frame >>
  drule_then assume_tac gas_origin_ptr_path_preserves_labels >>
  qx_gen_tac `ref` >> strip_tac >>
  Cases_on `ref` >> simp[eval_operand_def] >>
  rename1 `lookup_var x it = lookup_var x s` >>
  `not_fresh_at sm x` by metis_tac[] >>
  `?w. lookup_var x s = SOME w` by
    (qpat_x_assum `!op. MEM op refs ==> IS_SOME (eval_operand op s)`
       (qspec_then `Var x` mp_tac) >>
     simp[eval_operand_def, IS_SOME_EXISTS]) >>
  metis_tac[wb_frame_vars]
QED
