Theory s1PrefixBoolChainEqDemand
Ancestors
  s1PrefixDefs bodyFullPreds bodyFullBopWordLayout bodyFullIfExpReach
  exprSimHyps exprSimSource loweringPosts bodyMemoryDefs exprLoweringProps
  exprBodyPreProps freshWrites vyperStorageFootprint vyperState vyperAST

(* A demand is for a value-read at one actual entry, not an assertion that
   the expression simulates there. Its expected compiler type may differ
   from the expression's annotation. *)
Definition value_read_demand_def:
  value_read_demand (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      tops cenv cx env e ty es packet <=>
    body_inv tops ctx cenv cx /\ shadow_body_inv tops ctx shadow_ctx /\
    body_const_cells_agree [(NONE,tops)] cx env es /\
    expr_body_pre cenv cx env e es /\
    expr_sim_full_pre (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty e es packet
End

