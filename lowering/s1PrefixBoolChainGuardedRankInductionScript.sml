(* Discharge the statement cases in the guarded rank induction. *)
Theory s1PrefixBoolChainGuardedRankInduction
Ancestors
  s1PrefixBoolChainGuardedRankCore s1PrefixBoolChainSelectedStmtCasePorts

Theorem bool_chain_guarded_rank_induction:
  (!cx h. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
            EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
              (vyperTypeCallGraph$int_calls_expr_when T h)) /\
          ~(?ann nid args dr abstract. h = Call ann (IntCall abstract nid) args dr) /\
     (!a. expr_size a < expr_size h /\
        (!ts. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,ts)] ==>
          EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,ts)] []))
            (vyperTypeCallGraph$int_calls_expr_when T a)) ==> body_expr_prefix_ok cx a) ==>
     body_expr_prefix_ok cx h) ==>
  (!rank cx ann src name es dr abstract.
     LENGTH (remcode cx) <= rank /\
     (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
       EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
         (vyperTypeCallGraph$int_calls_expr_when T (Call ann (IntCall abstract (src,name)) es dr))) /\
     (!a. expr_size a < expr_size (Call ann (IntCall abstract (src,name)) es dr) /\
        (!ts. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,ts)] ==>
          EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,ts)] []))
            (vyperTypeCallGraph$int_calls_expr_when T a)) ==>
        body_expr_prefix_ok cx a) /\
     (!c a. LENGTH (remcode c) < rank /\
       (!ts. ALOOKUP c.sources c.txn.target = SOME [(NONE,ts)] ==>
          EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,ts)] []))
            (vyperTypeCallGraph$int_calls_expr_when T a)) ==> body_expr_prefix_ok c a) /\
     (!c ys. LENGTH (remcode c) < rank /\
        (!ts. ALOOKUP c.sources c.txn.target = SOME [(NONE,ts)] ==>
           EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,ts)] []))
             (vyperTypeCallGraph$int_calls_stmts_when T ys) /\
           stmts_loop_calls_ok [(NONE,ts)] ys) ==>
        body_stmts_prefix_ok c ys) ==>
     body_expr_prefix_ok cx (Call ann (IntCall abstract (src,name)) es dr)) ==>
  !rank:num.
    (!cx h. LENGTH (remcode cx) <= rank /\
       (!ts. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,ts)] ==>
          EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,ts)] []))
            (vyperTypeCallGraph$int_calls_expr_when T h)) ==> body_expr_prefix_ok cx h) /\
    (!cx ss. LENGTH (remcode cx) <= rank /\
       (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
          EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
            (vyperTypeCallGraph$int_calls_stmts_when T ss) /\
          stmts_loop_calls_ok [(NONE,tops)] ss) ==>
       body_stmts_prefix_ok cx ss)
Proof
  mp_tac bool_chain_guarded_rank_core >>
  rewrite_tac[bool_chain_selected_stmt_case_ports]
QED
