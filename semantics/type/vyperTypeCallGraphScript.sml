(*
 * Executable internal-call graph analysis for checked Vyper contracts.
 *
 * Main definitions:
 * - int_calls_expr_when / int_calls_stmt_when: syntactic internal-call
 *   extraction, with or without unchecked calls (int_calls_expr etc. at T)
 * - contract_call_edges_when: whole-contract call graph
 * - contract_call_graph_acyclic: bounded executable cycle check
 * - edges_respect_rank: topological-rank certificate checker
 * - call_graph_cycle: concrete cycle certificate checker
 *)

Theory vyperTypeCallGraph
Ancestors
  alist list rich_list vyperAST
Libs
  cv_transLib

(* ===== Internal calls in expressions and assignment targets ===== *)

(* A call whose callee's state writes Python's semantic analysis does not
   count: an @abstract function (the AST names its override) or a module's
   __init__.
   Mirrors Python: codegen_shared/writeable_calls.py _emits_writeable_call
   (is_constructor or is_abstract); semantics/analysis/local.py visit_Call
   adds callee writes only for internal callees *)
Definition unchecked_int_call_def:
  unchecked_int_call abstract callee <=> abstract \/ SND callee = "__init__"
End

(* int_calls_expr_when u e: the internal calls e makes, the unchecked ones
   (unchecked_int_call) only when u. *)

Definition int_calls_expr_when_def:
  int_calls_expr_when u (Name _ _) = [] /\
  int_calls_expr_when u (TopLevelName _ _) = [] /\
  int_calls_expr_when u (FlagMember _ _ _) = [] /\
  int_calls_expr_when u (IfExp _ c x y) =
    int_calls_expr_when u c ++ int_calls_expr_when u x ++ int_calls_expr_when u y /\
  int_calls_expr_when u (Literal _ _) = [] /\
  int_calls_expr_when u (StructLit _ _ kes) = int_calls_named_exprs_when u kes /\
  int_calls_expr_when u (Subscript _ x y) = int_calls_expr_when u x ++ int_calls_expr_when u y /\
  int_calls_expr_when u (Attribute _ x _) = int_calls_expr_when u x /\
  int_calls_expr_when u (Builtin _ _ es) = int_calls_exprs_when u es /\
  int_calls_expr_when u (TypeBuiltin _ _ _ es) = int_calls_exprs_when u es /\
  int_calls_expr_when u (Pop _ tgt) = int_calls_target_when u tgt /\
  int_calls_expr_when u (Call _ (IntCall abstract callee) es _) =
    (if u \/ ~unchecked_int_call abstract callee then [callee] else []) ++
    int_calls_exprs_when u es /\
  (* The evaluator ignores an ExtCall's last field (default_return_value= is
     an operand); counting its calls only over-approximates. *)
  int_calls_expr_when u (Call _ (ExtCall _ _ _ _) es default_ret) =
    int_calls_exprs_when u es ++ int_calls_opt_when u default_ret /\
  int_calls_expr_when u (Call _ _ es _) = int_calls_exprs_when u es /\

  int_calls_target_when u (NameTarget _) = [] /\
  int_calls_target_when u (TopLevelNameTarget _) = [] /\
  int_calls_target_when u (SubscriptTarget tgt e) =
    int_calls_target_when u tgt ++ int_calls_expr_when u e /\
  int_calls_target_when u (AttributeTarget tgt _) = int_calls_target_when u tgt /\

  int_calls_exprs_when u [] = [] /\
  int_calls_exprs_when u (e::es) = int_calls_expr_when u e ++ int_calls_exprs_when u es /\

  int_calls_opt_when u NONE = [] /\
  int_calls_opt_when u (SOME e) = int_calls_expr_when u e /\

  int_calls_named_exprs_when u [] = [] /\
  int_calls_named_exprs_when u ((_,e)::kes) =
    int_calls_expr_when u e ++ int_calls_named_exprs_when u kes
Termination
  (* Avoid WF_REL_TAC's global datatype/termination simpset: only the
     measure and sum cases are needed to expose these size obligations. *)
  qexists_tac `measure (\(x : bool # expr + bool # base_assignment_target +
                              bool # expr list + bool # expr option +
                              bool # (identifier # expr) list).
    case x of
    | INL (_,e) => expr_size e
    | INR (INL (_,tgt)) => base_assignment_target_size tgt
    | INR (INR (INL (_,es))) => list_size expr_size es
    | INR (INR (INR (INL (_,opt)))) => option_size expr_size opt
    | INR (INR (INR (INR (_,kes)))) =>
        list_size (pair_size (list_size char_size) expr_size) kes)` >>
  conj_tac >- MATCH_ACCEPT_TAC prim_recTheory.WF_measure >>
  PURE_REWRITE_TAC [prim_recTheory.measure_thm, sumTheory.sum_case_def] >>
  simp[expr_size_def, listTheory.list_size_def,
       basicSizeTheory.pair_size_def, basicSizeTheory.option_size_def,
       bnfPrelimsTheory.option_size_map, bnfPrelimsTheory.pair_size_map,
       listTheory.list_size_map, SF ETA_ss]
End

(* ===== Internal calls in statements ===== *)

Definition int_calls_atarget_when_def:
  int_calls_atarget_when u (BaseTarget tgt) = int_calls_target_when u tgt /\
  int_calls_atarget_when u (TupleTarget tgts) = int_calls_atargets_when u tgts /\
  int_calls_atargets_when u [] = [] /\
  int_calls_atargets_when u (t::ts) = int_calls_atarget_when u t ++ int_calls_atargets_when u ts
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,tgt) => assignment_target_size tgt
    | INR (_,tgts) => list_size assignment_target_size tgts)` >>
  simp[assignment_target_size_def, listTheory.list_size_def]
End

Definition int_calls_iterator_when_def:
  int_calls_iterator_when u (Array e) = int_calls_expr_when u e /\
  int_calls_iterator_when u (Range x y) = int_calls_expr_when u x ++ int_calls_expr_when u y
End

Definition int_calls_assert_reason_when_def:
  int_calls_assert_reason_when u AssertBare = [] /\
  int_calls_assert_reason_when u AssertUnreachable = [] /\
  int_calls_assert_reason_when u (AssertReason e) = int_calls_expr_when u e ∧
  int_calls_assert_reason_when u (AssertCustomError err) =
    int_calls_exprs_when u (custom_error_exprs err)
End

Definition int_calls_raise_reason_when_def:
  int_calls_raise_reason_when u RaiseBare = [] /\
  int_calls_raise_reason_when u RaiseUnreachable = [] /\
  int_calls_raise_reason_when u (RaiseReason e) = int_calls_expr_when u e ∧
  int_calls_raise_reason_when u (RaiseCustomError err) =
    int_calls_exprs_when u (custom_error_exprs err)
End

Definition int_calls_stmt_when_def:
  int_calls_stmt_when u Pass = [] /\
  int_calls_stmt_when u Continue = [] /\
  int_calls_stmt_when u Break = [] /\
  int_calls_stmt_when u (Expr e) = int_calls_expr_when u e /\
  int_calls_stmt_when u (For _ _ iter _ body) =
    int_calls_iterator_when u iter ++ int_calls_stmts_when u body /\
  int_calls_stmt_when u (If e yes no) =
    int_calls_expr_when u e ++ int_calls_stmts_when u yes ++ int_calls_stmts_when u no /\
  int_calls_stmt_when u (Assert e reason) =
    int_calls_expr_when u e ++ int_calls_assert_reason_when u reason /\
  int_calls_stmt_when u (Log _ es) = int_calls_exprs_when u es /\
  int_calls_stmt_when u (Raise reason) = int_calls_raise_reason_when u reason /\
  int_calls_stmt_when u (Return opt) = int_calls_opt_when u opt /\
  int_calls_stmt_when u (Assign tgt e) = int_calls_atarget_when u tgt ++ int_calls_expr_when u e /\
  int_calls_stmt_when u (AugAssign _ tgt _ e) =
    int_calls_target_when u tgt ++ int_calls_expr_when u e /\
  int_calls_stmt_when u (Append tgt e) = int_calls_target_when u tgt ++ int_calls_expr_when u e /\
  int_calls_stmt_when u (Extend tgt e) = int_calls_target_when u tgt ++ int_calls_expr_when u e /\
  int_calls_stmt_when u (AnnAssign _ _ e) = int_calls_expr_when u e /\

  int_calls_stmts_when u [] = [] /\
  int_calls_stmts_when u (s::ss) = int_calls_stmt_when u s ++ int_calls_stmts_when u ss
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,s) => stmt_size s
    | INR (_,ss) => list_size stmt_size ss)` >>
  simp[]
End

(* ===== Contract graph construction ===== *)

Definition function_int_calls_when_def:
  function_int_calls_when u dflts body = int_calls_exprs_when u dflts ++ int_calls_stmts_when u body
End

Definition toplevel_call_edges_when_def:
  toplevel_call_edges_when u src
    (FunctionDecl _ _ _ _ fn _ dflts _ body) =
      MAP (\callee. ((src,fn),callee)) (function_int_calls_when u dflts body) /\
  toplevel_call_edges_when u _ _ = []
End

Definition module_call_edges_when_def:
  module_call_edges_when u (src,tls) =
    FLAT (MAP (toplevel_call_edges_when u src) tls)
End

Definition contract_call_edges_when_def:
  contract_call_edges_when u mods = FLAT (MAP (module_call_edges_when u) mods)
End

(* ===== Every internal call: the collectors at u = T ===== *)

Overload int_calls_expr = “int_calls_expr_when T”
Overload int_calls_target = “int_calls_target_when T”
Overload int_calls_exprs = “int_calls_exprs_when T”
Overload int_calls_opt = “int_calls_opt_when T”
Overload int_calls_named_exprs = “int_calls_named_exprs_when T”
Overload int_calls_atarget = “int_calls_atarget_when T”
Overload int_calls_atargets = “int_calls_atargets_when T”
Overload int_calls_iterator = “int_calls_iterator_when T”
Overload int_calls_assert_reason = “int_calls_assert_reason_when T”
Overload int_calls_raise_reason = “int_calls_raise_reason_when T”
Overload int_calls_stmt = “int_calls_stmt_when T”
Overload int_calls_stmts = “int_calls_stmts_when T”
Overload function_int_calls = “function_int_calls_when T”
Overload toplevel_call_edges = “toplevel_call_edges_when T”
Overload module_call_edges = “module_call_edges_when T”
Overload contract_call_edges = “contract_call_edges_when T”

fun at_T th =
  th |> CONJUNCTS
     |> map (GEN_ALL o SIMP_RULE bool_ss [listTheory.APPEND] o
             INST [“u:bool” |-> “T”] o SPEC_ALL)
     |> LIST_CONJ

Theorem int_calls_expr_def = at_T int_calls_expr_when_def
Theorem int_calls_atarget_def = at_T int_calls_atarget_when_def
Theorem int_calls_iterator_def = at_T int_calls_iterator_when_def
Theorem int_calls_assert_reason_def = at_T int_calls_assert_reason_when_def
Theorem int_calls_raise_reason_def = at_T int_calls_raise_reason_when_def
Theorem int_calls_stmt_def = at_T int_calls_stmt_when_def
Theorem function_int_calls_def = at_T function_int_calls_when_def
Theorem toplevel_call_edges_def = at_T toplevel_call_edges_when_def
Theorem module_call_edges_def = at_T module_call_edges_when_def
Theorem contract_call_edges_def = at_T contract_call_edges_when_def

Definition contract_call_nodes_def:
  contract_call_nodes mods =
    nub (MAP FST (contract_call_edges mods) ++ MAP SND (contract_call_edges mods))
End

(* ===== Executable bounded reachability and acyclicity ===== *)

Definition direct_callees_def:
  direct_callees edges caller = MAP SND (FILTER (\edge. FST edge = caller) edges)
End

Definition reachable_nodes_def:
  reachable_nodes edges 0 caller = nub (direct_callees edges caller) /\
  reachable_nodes edges (SUC fuel) caller =
    let reached = reachable_nodes edges fuel caller in
      nub (reached ++ FLAT (MAP (direct_callees edges) reached))
End

Definition call_graph_acyclic_def:
  call_graph_acyclic nodes edges <=>
    EVERY (\node. ~MEM node (reachable_nodes edges (LENGTH nodes) node)) nodes
End

Definition contract_call_graph_acyclic_def:
  contract_call_graph_acyclic mods <=>
    call_graph_acyclic (contract_call_nodes mods) (contract_call_edges mods)
End

(* ===== Topological-rank certificates ===== *)

Definition rank_lt_def:
  rank_lt (ranks : ((num option # string) # num) list) caller callee =
    case (ALOOKUP ranks caller, ALOOKUP ranks callee) of
    | (SOME caller_rank, SOME callee_rank) => caller_rank < callee_rank
    | _ => F
End

Definition edges_respect_rank_def:
  edges_respect_rank ranks edges =
    EVERY (\(caller,callee). rank_lt ranks caller callee) edges
End

Definition call_path_def:
  call_path edges [] = T /\
  call_path edges [node] = T /\
  call_path edges (caller::callee::rest) =
    (MEM (caller,callee) edges /\ call_path edges (callee::rest))
End

Definition call_graph_cycle_def:
  call_graph_cycle edges [] = F /\
  call_graph_cycle edges (first::rest) =
    (call_path edges (first::rest) /\
     MEM (LAST (first::rest),first) edges)
End

