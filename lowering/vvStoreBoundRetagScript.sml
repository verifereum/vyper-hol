(* A change of the nonword type preserves a store bound if the live size agrees. *)
Theory vvStoreBoundRetag
Ancestors
  exprSimMemDefs exprSimProps vyperValue vyperState vyperInterpreter compileEnv
  loweringPosts

Theorem vv_store_bound_retag_nonword:
  ~is_word_type src /\ ~is_word_type dst /\
  evaluate_type (get_tenv cx) src = SOME a /\
  evaluate_type (get_tenv cx) dst = SOME b /\
  read_result cx raw es = (INL v,es) /\
  val_store_size a v = val_store_size b v /\
  vv_store_bound cx src dst es raw vv s ==>
  vv_store_bound cx dst dst es raw vv s
Proof
  simp[vv_store_bound_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >> gvs[] >> metis_tac[]
QED
