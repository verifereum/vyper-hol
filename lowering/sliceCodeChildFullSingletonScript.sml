(* Specialize the full code-slice child judgment at the single-module body. *)
Theory sliceCodeChildFullSingleton
Ancestors
  bodyFullBuiltinSliceOperands bodyFullPredsMods bodyFullShadowBodyInv
  bodySim bodyInvCodeProps contractInvContextProps exprBodyPreProps
  exprSimHypsDefs

Theorem slice_code_child_full_singleton:
  !cenv cx env a n ct addr start len es ee e tops ctx DF lo d shadow_ctx PG func shadow_func ty.
    expr_body_pre cenv cx env
      (Builtin a (Slice n) [Builtin ct (Acc Code) [addr];start;len]) es /\
    body_const_cells_agree [(NONE,tops)] cx env ee /\
    expr_sim_inv cenv cx env ee /\ (e = start \/ e = len \/ e = addr) /\
    body_expr_full_ok cx e /\ body_inv tops ctx cenv cx /\
    shadow_body_inv tops ctx shadow_ctx ==>
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e ee /\
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e ee
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule body_inv_contract >> strip_tac >>
  drule contract_inv_singleton_source_modules >> strip_tac >>
  drule body_inv_main_code >> strip_tac >>
  drule body_inv_module_locations >> strip_tac >>
  drule body_inv_module >> strip_tac >>
  drule_all body_inv_expr_body_pre_mods >> strip_tac >>
  irule slice_code_child_full >>
  qexistsl_tac [`a`, `addr`, `ct`, `env`, `es`, `[]`, `len`,
                `[(NONE,tops)]`, `n`, `start`, `tops`] >>
  simp[body_expr_full_ok_mods_singleton, GSYM shadow_body_inv_split_def] >>
  fs[expr_sim_inv_split_def]
QED
