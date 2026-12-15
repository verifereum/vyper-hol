(*
 * The read/write overlap check of an array subscript whose base passes
 * through a dynamic-array element.  When it holds, Vyper 0.5.0b3 copies the
 * base before evaluating the index, since the index could resize the array
 * the base was derived from: the interpreter reads the base there, and the
 * lowering copies it.  A module constant in the base counts as what constant
 * substitution puts in its place, since Vyper inlines its initializer.
 *
 * Mirrors Python: codegen_venom/expr.py _lower_array_subscript (overlap),
 * _subscript_read_write_overlap and _contains_risky_call.
 *
 * Main definitions:
 * - expr_accesses: the variables an expression reads and writes, and
 *   whether it makes a risky call, including in the internal functions it
 *   reaches (vyperTypeCallGraph's reachable_nodes)
 * - subscript_overlap: the check itself
 *)

Theory vyperSubscriptOverlap
Ancestors
  list alist vyperAST vyperTypeCallGraph constSubstMods[qualified]

Datatype:
  var_ref = LocalRef identifier | StateRef nsid
End

Datatype:
  var_access = ReadAcc var_ref | WriteAcc var_ref | RiskyAcc
End

Definition target_passes_dynamic_index_def:
  target_passes_dynamic_index target_ty (SubscriptTarget t e) =
    ((case target_ty t of
      | SOME (Type (ArrayT _ (Dynamic _))) => T
      | _ => F) \/
     target_passes_dynamic_index target_ty t) /\
  target_passes_dynamic_index target_ty (AttributeTarget t fld) =
    target_passes_dynamic_index target_ty t /\
  target_passes_dynamic_index target_ty _ = F
End

(* Builtins lowered to call-family opcodes.  Python skips a sha256 its
   constant folder removed; this check has no folder, so such a sha256
   still counts as risky here (vyper-hol#1303).
   Mirrors Python: expr.py _RISKY_BUILTINS *)
Definition risky_builtin_def:
  risky_builtin Sha256 = T ∧
  risky_builtin ECRecover = T ∧
  risky_builtin ECAdd = T ∧
  risky_builtin ECMul = T ∧
  risky_builtin _ = F
End


(* extcall, staticcall, send, raw_call and the create builtins.
   Mirrors Python: expr.py _contains_risky_call, _RISKY_BUILTINS *)
Definition risky_call_target_def:
  risky_call_target (ExtCall _ _ _ _) = T ∧
  risky_call_target (Send _) = T ∧
  risky_call_target (RawCallTarget _) = T ∧
  risky_call_target (RawCallCalldataTarget _) = T ∧
  risky_call_target (CreateTarget _ _ _ _) = T ∧
  risky_call_target _ = F
End


(* A written variable is also read, as Python logs every assignment target
   as a read (local.py ExprVisitor.visit). *)
Definition accesses_expr_def:
  accesses_expr (Name _ id) = [ReadAcc (LocalRef id)] ∧
  accesses_expr (TopLevelName _ nsid) = [ReadAcc (StateRef nsid)] ∧
  accesses_expr (FlagMember _ _ _) = [] ∧
  accesses_expr (IfExp _ c x y) =
    accesses_expr c ++ accesses_expr x ++ accesses_expr y ∧
  accesses_expr (Literal _ _) = [] ∧
  accesses_expr (StructLit _ _ kes) = accesses_named_exprs kes ∧
  accesses_expr (Subscript _ x y) = accesses_expr x ++ accesses_expr y ∧
  accesses_expr (Attribute _ x _) = accesses_expr x ∧
  accesses_expr (Builtin _ bt es) =
    (if risky_builtin bt then [RiskyAcc] else []) ++
    accesses_exprs es ∧
  accesses_expr (TypeBuiltin _ _ _ es) = accesses_exprs es ∧
  accesses_expr (Pop _ tgt) = accesses_target tgt ∧
  accesses_expr (Call _ t es drv) =
    (if risky_call_target t then [RiskyAcc] else []) ++
    accesses_exprs es ++ accesses_opt drv ∧

  accesses_target (NameTarget id) =
    [ReadAcc (LocalRef id); WriteAcc (LocalRef id)] ∧
  accesses_target (TopLevelNameTarget nsid) =
    [ReadAcc (StateRef nsid); WriteAcc (StateRef nsid)] ∧
  accesses_target (SubscriptTarget tgt e) =
    accesses_target tgt ++ accesses_expr e ∧
  accesses_target (AttributeTarget tgt _) = accesses_target tgt ∧

  accesses_exprs [] = [] ∧
  accesses_exprs (e::es) = accesses_expr e ++ accesses_exprs es ∧

  accesses_opt NONE = [] ∧
  accesses_opt (SOME e) = accesses_expr e ∧

  accesses_named_exprs [] = [] ∧
  accesses_named_exprs ((_,e)::kes) =
    accesses_expr e ++ accesses_named_exprs kes
Termination
  qexists_tac `measure (\(x : expr + base_assignment_target + expr list +
                                      expr option + (identifier # expr) list).
    case x of
    | INL e => expr_size e
    | INR (INL tgt) => base_assignment_target_size tgt
    | INR (INR (INL es)) => list_size expr_size es
    | INR (INR (INR (INL opt))) => option_size expr_size opt
    | INR (INR (INR (INR kes))) =>
        list_size (pair_size (list_size char_size) expr_size) kes)` >>
  conj_tac >- MATCH_ACCEPT_TAC prim_recTheory.WF_measure >>
  PURE_REWRITE_TAC [prim_recTheory.measure_thm, sumTheory.sum_case_def] >>
  simp[expr_size_def, listTheory.list_size_def,
       basicSizeTheory.pair_size_def, basicSizeTheory.option_size_def,
       bnfPrelimsTheory.option_size_map, bnfPrelimsTheory.pair_size_map,
       listTheory.list_size_map, SF ETA_ss]
End


Definition accesses_atarget_def:
  accesses_atarget (BaseTarget tgt) = accesses_target tgt ∧
  accesses_atarget (TupleTarget tgts) = accesses_atargets tgts ∧
  accesses_atargets [] = [] ∧
  accesses_atargets (t::ts) = accesses_atarget t ++ accesses_atargets ts
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL tgt => assignment_target_size tgt
    | INR tgts => list_size assignment_target_size tgts)` >>
  simp[assignment_target_size_def, listTheory.list_size_def]
End


Definition accesses_iterator_def:
  accesses_iterator (Array e) = accesses_expr e ∧
  accesses_iterator (Range x y) = accesses_expr x ++ accesses_expr y
End


Definition accesses_assert_reason_def:
  accesses_assert_reason AssertBare = [] ∧
  accesses_assert_reason AssertUnreachable = [] ∧
  accesses_assert_reason (AssertReason e) = accesses_expr e ∧
  accesses_assert_reason (AssertCustomError err) =
    accesses_exprs (custom_error_exprs err)
End


Definition accesses_raise_reason_def:
  accesses_raise_reason RaiseBare = [] ∧
  accesses_raise_reason RaiseUnreachable = [] ∧
  accesses_raise_reason (RaiseReason e) = accesses_expr e ∧
  accesses_raise_reason (RaiseCustomError err) =
    accesses_exprs (custom_error_exprs err)
End


Definition accesses_stmt_def:
  accesses_stmt Pass = [] ∧
  accesses_stmt Continue = [] ∧
  accesses_stmt Break = [] ∧
  accesses_stmt (Expr e) = accesses_expr e ∧
  accesses_stmt (For _ _ iter _ body) =
    accesses_iterator iter ++ accesses_stmts body ∧
  accesses_stmt (If e yes no) =
    accesses_expr e ++ accesses_stmts yes ++ accesses_stmts no ∧
  accesses_stmt (Assert e reason) =
    accesses_expr e ++ accesses_assert_reason reason ∧
  accesses_stmt (Log _ es) = accesses_exprs es ∧
  accesses_stmt (Raise reason) = accesses_raise_reason reason ∧
  accesses_stmt (Return opt) = accesses_opt opt ∧
  accesses_stmt (Assign tgt e) = accesses_atarget tgt ++ accesses_expr e ∧
  accesses_stmt (AugAssign _ tgt _ e) = accesses_target tgt ++ accesses_expr e ∧
  accesses_stmt (Append tgt e) = accesses_target tgt ++ accesses_expr e ∧
  accesses_stmt (Extend tgt e) = accesses_target tgt ++ accesses_expr e ∧
  accesses_stmt (AnnAssign _ _ e) = accesses_expr e ∧

  accesses_stmts [] = [] ∧
  accesses_stmts (s::ss) = accesses_stmt s ++ accesses_stmts ss
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL s => stmt_size s
    | INR ss => list_size stmt_size ss)` >>
  simp[]
End


Definition find_function_def:
  find_function name [] = NONE ∧
  find_function name (FunctionDecl _ _ _ _ name' _ dflts _ body :: tls) =
    (if name' = name then SOME (dflts, body) else find_function name tls) ∧
  find_function name (_ :: tls) = find_function name tls
End


(* A callee's own locals are not the caller's variables. *)
Definition callee_accesses_def:
  callee_accesses [] = [] ∧
  callee_accesses (ReadAcc (LocalRef _) :: accs) = callee_accesses accs ∧
  callee_accesses (WriteAcc (LocalRef _) :: accs) = callee_accesses accs ∧
  callee_accesses (a :: accs) = a :: callee_accesses accs
End


(* The accesses of the internal function name of module src. *)
Definition function_accesses_def:
  function_accesses mods (src, name) =
    case ALOOKUP mods src of
      NONE => []
    | SOME tls =>
        case find_function name tls of
          NONE => []
        | SOME (dflts, body) =>
            callee_accesses (accesses_exprs dflts ++ accesses_stmts body)
End



(* The internal functions e calls, directly or through other internal calls.
   Calls form an acyclic graph (Vyper forbids recursion), so no call chain is
   longer than the number of functions. *)
Definition reached_functions_def:
  reached_functions mods e =
    let edges = contract_call_edges mods;
        direct = int_calls_expr e in
      nub (direct ++
           FLAT (MAP (reachable_nodes edges (LENGTH (contract_call_nodes mods)))
                     direct))
End

(* A call that can write state: extcall (not staticcall), a raw_call that
   is not is_static_call, send, the create builtins, and with u (Python's
   include_unchecked) an unchecked internal call (unchecked_int_call).
   Mirrors Python: codegen/writeable_calls.py _emits_writeable_call (one call) *)
Definition writeable_call_target_def:
  writeable_call_target u (ExtCall is_static _ _ _) = ~is_static /\
  writeable_call_target u (RawCallTarget flags) = ~flags.rcf_is_static /\
  writeable_call_target u (RawCallCalldataTarget flags) =
    ~flags.rcf_is_static /\
  writeable_call_target u (Send _) = T /\
  writeable_call_target u (CreateTarget _ _ _ _) = T /\
  writeable_call_target u (IntCall abstract callee) =
    (u /\ unchecked_int_call abstract callee) /\
  writeable_call_target u _ = F
End

(* Whether the expression makes a writeable call itself, not counting the
   internal functions it calls.
   Mirrors Python: codegen/writeable_calls.py _emits_writeable_call *)
Definition emits_writeable_call_def:
  emits_writeable_call u (IfExp _ c x y) =
    (emits_writeable_call u c \/ emits_writeable_call u x \/
     emits_writeable_call u y) /\
  emits_writeable_call u (StructLit _ _ kes) = emits_writeable_call_named u kes /\
  emits_writeable_call u (Subscript _ x y) =
    (emits_writeable_call u x \/ emits_writeable_call u y) /\
  emits_writeable_call u (Attribute _ x _) = emits_writeable_call u x /\
  emits_writeable_call u (Builtin _ _ es) = emits_writeable_calls u es /\
  emits_writeable_call u (TypeBuiltin _ _ _ es) = emits_writeable_calls u es /\
  emits_writeable_call u (Pop _ tgt) = emits_writeable_call_target u tgt /\
  emits_writeable_call u (Call _ ct es drv) =
    (writeable_call_target u ct \/ emits_writeable_calls u es \/
     emits_writeable_call_opt u drv) /\
  emits_writeable_call u _ = F /\

  emits_writeable_call_target u (SubscriptTarget tgt e) =
    (emits_writeable_call_target u tgt \/ emits_writeable_call u e) /\
  emits_writeable_call_target u (AttributeTarget tgt _) =
    emits_writeable_call_target u tgt /\
  emits_writeable_call_target u _ = F /\

  emits_writeable_calls u [] = F /\
  emits_writeable_calls u (e::es) =
    (emits_writeable_call u e \/ emits_writeable_calls u es) /\

  emits_writeable_call_opt u NONE = F /\
  emits_writeable_call_opt u (SOME e) = emits_writeable_call u e /\

  emits_writeable_call_named u [] = F /\
  emits_writeable_call_named u ((_,e)::kes) =
    (emits_writeable_call u e \/ emits_writeable_call_named u kes)
Termination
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

Definition atarget_emits_writeable_call_def:
  atarget_emits_writeable_call u (BaseTarget tgt) =
    emits_writeable_call_target u tgt /\
  atarget_emits_writeable_call u (TupleTarget tgts) =
    atargets_emit_writeable_call u tgts /\
  atargets_emit_writeable_call u [] = F /\
  atargets_emit_writeable_call u (t::ts) =
    (atarget_emits_writeable_call u t \/ atargets_emit_writeable_call u ts)
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,tgt) => assignment_target_size tgt
    | INR (_,tgts) => list_size assignment_target_size tgts)` >>
  simp[assignment_target_size_def, listTheory.list_size_def]
End

Definition iterator_emits_writeable_call_def:
  iterator_emits_writeable_call u (Array e) = emits_writeable_call u e /\
  iterator_emits_writeable_call u (Range x y) =
    (emits_writeable_call u x \/ emits_writeable_call u y)
End

Definition assert_reason_emits_writeable_call_def:
  assert_reason_emits_writeable_call u (AssertReason e) =
    emits_writeable_call u e /\
  assert_reason_emits_writeable_call u (AssertCustomError err) =
    emits_writeable_calls u (custom_error_exprs err) /\
  assert_reason_emits_writeable_call u _ = F
End

Definition raise_reason_emits_writeable_call_def:
  raise_reason_emits_writeable_call u (RaiseReason e) = emits_writeable_call u e /\
  raise_reason_emits_writeable_call u (RaiseCustomError err) =
    emits_writeable_calls u (custom_error_exprs err) /\
  raise_reason_emits_writeable_call u _ = F
End

Definition stmt_emits_writeable_call_def:
  stmt_emits_writeable_call u Pass = F /\
  stmt_emits_writeable_call u Continue = F /\
  stmt_emits_writeable_call u Break = F /\
  stmt_emits_writeable_call u (Expr e) = emits_writeable_call u e /\
  stmt_emits_writeable_call u (For _ _ it _ ss) =
    (iterator_emits_writeable_call u it \/ stmts_emit_writeable_call u ss) /\
  stmt_emits_writeable_call u (If e yes no) =
    (emits_writeable_call u e \/ stmts_emit_writeable_call u yes \/
     stmts_emit_writeable_call u no) /\
  stmt_emits_writeable_call u (Assert e reason) =
    (emits_writeable_call u e \/ assert_reason_emits_writeable_call u reason) /\
  stmt_emits_writeable_call u (Log _ es) = emits_writeable_calls u es /\
  stmt_emits_writeable_call u (Raise reason) =
    raise_reason_emits_writeable_call u reason /\
  stmt_emits_writeable_call u (Return opt) = emits_writeable_call_opt u opt /\
  stmt_emits_writeable_call u (Assign tgt e) =
    (atarget_emits_writeable_call u tgt \/ emits_writeable_call u e) /\
  stmt_emits_writeable_call u (AugAssign _ tgt _ e) =
    (emits_writeable_call_target u tgt \/ emits_writeable_call u e) /\
  stmt_emits_writeable_call u (Append tgt e) =
    (emits_writeable_call_target u tgt \/ emits_writeable_call u e) /\
  stmt_emits_writeable_call u (Extend tgt e) =
    (emits_writeable_call_target u tgt \/ emits_writeable_call u e) /\
  stmt_emits_writeable_call u (AnnAssign _ _ e) = emits_writeable_call u e /\

  stmts_emit_writeable_call u [] = F /\
  stmts_emit_writeable_call u (s::ss) =
    (stmt_emits_writeable_call u s \/ stmts_emit_writeable_call u ss)
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,s) => stmt_size s
    | INR (_,ss) => list_size stmt_size ss)` >>
  simp[]
End

(* Whether the internal function (src, name) of mods makes a writeable call
   itself, in its body or in the default arguments a call evaluates. *)
Definition function_emits_writeable_call_def:
  function_emits_writeable_call u mods (src, name) <=>
    case ALOOKUP mods src of
      NONE => F
    | SOME tls =>
        case find_function name tls of
          NONE => F
        | SOME (dflts, ss) =>
            emits_writeable_calls u dflts \/ stmts_emit_writeable_call u ss
End

(* Whether e makes a writeable call, itself or in an internal function it
   reaches (its default arguments included).
   Mirrors Python: codegen/writeable_calls.py contains_writeable_call *)
Definition contains_writeable_call_def:
  contains_writeable_call mods e <=>
    emits_writeable_call F e \/
    EXISTS (function_emits_writeable_call F mods) (reached_functions mods e)
End

(* Whether a statement of ss can reach a writeable call, counting unchecked
   internal calls (unchecked_int_call): a module's __init__ or an @abstract
   function, whose state writes the type checker does not see.
   Mirrors Python: codegen_shared/writeable_calls.py contains_writeable_call
   with include_unchecked=True (vyperlang/vyper#5346) *)
Definition stmts_contain_writeable_call_def:
  stmts_contain_writeable_call mods ss <=>
    stmts_emit_writeable_call T ss \/
    EXISTS (\f. EXISTS (function_emits_writeable_call T mods)
                  (f :: reachable_nodes (contract_call_edges mods)
                          (LENGTH (contract_call_nodes mods)) f))
      (int_calls_stmts ss)
End


(* What e reads and writes, and its risky calls, including those of the
   internal functions it reaches: a callee's state-variable reads and writes,
   and its risky calls, are its callers' too.
   Mirrors Python: local.py ExprVisitor.visit_Call adds an internal callee's
   state-variable reads and writes to the call; expr.py
   _function_contains_risky_call.
   Differs from Python for a call to an abstract function: the AST names its
   concrete override, whose writes count here, while Python takes the
   abstract function's (empty) writes (verifereum/vyper-hol#1291). *)
Definition expr_accesses_def:
  expr_accesses mods e =
    accesses_expr e ++
    FLAT (MAP (function_accesses mods) (reached_functions mods e))
End


Definition constant_decl_def:
  constant_decl id [] = F ∧
  constant_decl id (VariableDecl _ (Constant _ _) id' _ _ :: tls) =
    (id' = id ∨ constant_decl id tls) ∧
  constant_decl id (_ :: tls) = constant_decl id tls
End


(* The variables read, other than constants.
   Mirrors Python: expr.py _subscript_read_write_overlap (base_reads) *)
Definition nonconstant_reads_def:
  nonconstant_reads mods [] = [] ∧
  nonconstant_reads mods (ReadAcc (StateRef (src, id)) :: accs) =
    (case ALOOKUP mods src of
       SOME tls => if constant_decl id tls then nonconstant_reads mods accs
                   else StateRef (src, id) :: nonconstant_reads mods accs
     | NONE => StateRef (src, id) :: nonconstant_reads mods accs) ∧
  nonconstant_reads mods (ReadAcc v :: accs) = v :: nonconstant_reads mods accs ∧
  nonconstant_reads mods (_ :: accs) = nonconstant_reads mods accs
End



Theorem nonconstant_reads_lookup_cong:
  (!src. ALOOKUP mods1 src = ALOOKUP mods2 src) ==>
  nonconstant_reads mods1 accs = nonconstant_reads mods2 accs
Proof
  strip_tac >> Induct_on `accs` >> simp[nonconstant_reads_def] >>
  qx_gen_tac `acc` >> Cases_on `acc` >>
  simp[nonconstant_reads_def] >>
  rename1 `ReadAcc ref` >> Cases_on `ref` >>
  simp[nonconstant_reads_def] >>
  rename1 `StateRef ns` >> Cases_on `ns` >>
  simp[nonconstant_reads_def]
QED

Definition any_written_def:
  any_written [] accs = F ∧
  any_written (v :: vs) accs = (MEM (WriteAcc v) accs ∨ any_written vs accs)
End


(* View a target as a read of its base and indices. *)
Definition target_to_expr_def:
  target_to_expr (NameTarget id) = Name NoneT id ∧
  target_to_expr (TopLevelNameTarget nsid) =
    TopLevelName NoneT nsid ∧
  target_to_expr (SubscriptTarget bt idx) =
    Subscript NoneT (target_to_expr bt) idx ∧
  target_to_expr (AttributeTarget bt fld) =
    Attribute NoneT (target_to_expr bt) fld
End

(* A later argument can invalidate an already resolved target. *)
Definition target_argument_overlap_def:
  target_argument_overlap mods target e =
    let reads = nonconstant_reads mods (expr_accesses mods (target_to_expr target)) in
    let effects = expr_accesses mods e in
    reads ≠ [] ∧ (any_written reads effects ∨ MEM RiskyAcc effects)
End


(* Whether array subscript base[idx] copies its base before the index, in a
   contract whose modules are mods: the base passes through a dynamic-array
   element, reads a variable other than a constant, and the index writes a
   variable the base reads or makes a risky call.
   Mirrors Python: expr.py _lower_array_subscript (overlap) *)
Definition subscript_overlap_def:
  subscript_overlap mods base idx ⇔
    is_ArrayT (expr_type base) ∧
    let reads = nonconstant_reads mods (expr_accesses mods base) in
      reads ≠ [] ∧
      let idx_as = expr_accesses mods idx in
        (any_written reads idx_as ∨ MEM RiskyAcc idx_as) ∧
        (base_through_dynarray base ∨
         base_through_dynarray
           (constSubstMods$subst_consts_expr_mods
              (constSubstMods$consts_env_mods mods) base))
End


Theorem subscript_overlap_through_dynarray:
  subscript_overlap mods base idx ⇒
  is_ArrayT (expr_type base) ∧
  (base_through_dynarray base ∨
   base_through_dynarray
     (constSubstMods$subst_consts_expr_mods
        (constSubstMods$consts_env_mods mods) base))
Proof
  simp[subscript_overlap_def]
QED
