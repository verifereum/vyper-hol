(* References evaluated before the index are still live after it. *)
Theory exprSimCapturedIndexRefs
Ancestors
  exprSimWordArgs loweringPosts freshWrites fragGasOriginPtr gasOriginPtrLabels
  venomState option list bodyPtrDefs exprSimMemDefs context

Theorem refs_eval_operand_frame:
  (!x. MEM (Var x) refs ==> not_fresh_at sm x) /\
  (!x w. not_fresh_at sm x /\ lookup_var x s = SOME w ==> lookup_var x t = SOME w) /\
  t.vs_labels = s.vs_labels /\
  EVERY (\op. IS_SOME (eval_operand op s)) refs ==>
  EVERY (\op. eval_operand op t = eval_operand op s) refs
Proof
  simp[EVERY_MEM] >> strip_tac >>
  qx_gen_tac `ref` >> strip_tac >>
  Cases_on `ref` >> simp[eval_operand_def] >>
  rename1 `lookup_var x t = lookup_var x s` >>
  `not_fresh_at sm x` by metis_tac[] >>
  `?w. lookup_var x s = SOME w` by
    (qpat_x_assum `!op. MEM op refs ==> IS_SOME (eval_operand op s)`
       (qspec_then `Var x` mp_tac) >>
     simp[eval_operand_def, IS_SOME_EXISTS]) >>
  metis_tac[]
QED

Theorem captured_index_live_refs_frame:
  expr_post H ctx fn cenv cx idx mid sm st2 s fin v iop it /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s,G,tn) marks (OK it,G',tn') /\
  EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) refs /\
  EVERY (\op. IS_SOME (eval_operand op s)) refs ==>
  EVERY (\op. eval_operand op it = eval_operand op s) refs
Proof
  strip_tac >>
  drule_then assume_tac expr_post_frame >>
  drule_then assume_tac gas_origin_ptr_path_preserves_labels >>
  irule refs_eval_operand_frame >> simp[] >> qexists_tac `sm` >>
  conj_tac >- metis_tac[wb_frame_vars] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem subscript_select_ptr_refs:
  (vv_store_bound cx ty lt ee raw
     (LocatedValue ann ((mk_ptr dst loc) with ptr_refs := refs)) s <=>
   vv_store_bound cx ty lt ee raw (LocatedValue ann (mk_ptr dst loc)) s) /\
  (ptr_vv_ok cx ty raw
     (LocatedValue ann ((mk_ptr dst loc) with ptr_refs := refs)) ee G tn s <=>
   ptr_vv_ok cx ty raw (LocatedValue ann (mk_ptr dst loc)) ee G tn s) /\
  (vv_own ce cx ty sa sb ee raw
     (LocatedValue ann ((mk_ptr dst loc) with ptr_refs := refs)) s <=>
   vv_own ce cx ty sa sb ee raw (LocatedValue ann (mk_ptr dst loc)) s)
Proof
  simp[vv_store_bound_def,ptr_vv_ok_def,vv_own_def,mk_ptr_def]
QED
