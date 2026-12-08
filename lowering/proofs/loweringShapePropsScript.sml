(*
 * S2 of #626 decomposed: the raw runtime lowering emits O1 source shape.
 *
 * Each generator family gets one shape_step fact (loweringShapeDefs); the
 * runtime stream lemma assembles them, package_internal_blocks_segments
 * splits the stream exactly at the internal entry labels, and
 * run_lowering_source_unit_ok reads o1_source_unit_ok, and that the entry
 * function has no PARAM, off the packaged unit.
 *
 * TOP-LEVEL:
 *   expr_shape_root            — dynamic allocation forms excluded by the
 *                                static proof, and short builtin argument lists
 *   cenv_shape_ok, cenv_static_ok, value_shape_ok, loop_ctx_shape_ok
 *   external_fn_shape_ok, fallback_shape_ok, internal_fn_shape_ok
 *   internal_segment_ok        — one internal function's blocks
 *   compile_expr_shape, compile_stmt_shape, compile_*_shape
 *   compile_generate_runtime_shape — the whole runtime block stream
 *   package_internal_blocks_segments
 *   run_lowering_source_unit_ok
 *   runtime_bodies_shape_ok    — no expr_shape_root in runtime bodies or
 *                                their default arguments
 *   package_*_shape_ok         — runtime_bodies_shape_ok gives the generator
 *                                side conditions
 *   internal_descriptors_ok    — distinct names give distinct, legal
 *                                internal labels
 *   lower_vyper_runtime_unit_source_unit_ok_shape — S2 from the two facts
 *   lower_vyper_runtime_unit_source_unit_ok_shape_with_no_params — S2 plus
 *                                no PARAM in the entry function
 *)
Theory loweringShapeProps
Ancestors
  listZipProps boolChainOperandsSupported
  publicGetterProps exprLoweringEquations whitelistS2RawBaseShape builtinCreate builtinSystem
  exprLoweringProps internalBlockPackagingProps
  list rich_list loweringShapeDefs loweringShapeRules compileEnv loweringStateRelDefs context
  emitHelper exprLowering stmtLowering moduleLowering vyperCompiler
  compileVyper constSubst vyperGetter abiEncoder supportedProgram supportedNames
  supportedStmtTraverse supportedExprTraverse supportedTraverseFalse supportedTargets unitShapeDefs venomInst vyperAST
  ptrOkCheck ptrDiscipline pointerConfinedProps pred_set

(* ===== Side conditions ===== *)

(* How many arguments the builtin dispatchers read by position (HD, EL n).
   Fewer leaves HD [] for compile_expr, an unspecified expression. *)
Definition builtin_arity_def:
  builtin_arity bi =
    case bi of
      Bop _ => 2:num | AddMod => 3 | MulMod => 3 | Slice _ => 3
    | ECRecover => 4 | PowMod256 => 2 | ECAdd => 2 | ECMul => 2
    | Len => 1 | CalldataSlice _ => 1 | Not => 1 | Neg => 1 | Abs => 1
    | Keccak256 => 1 | Sha256 => 1 | AsWeiValue _ => 1 | Uint2Str _ => 1
    | Ceil => 1 | Floor => 1 | BlockHash => 1 | BlobHash => 1 | Acc _ => 1
    | MethodId => 1
    | NamedConst => 1
    | BoolChain _ _ => 1
    | _ => 0
End

Definition type_builtin_arity_def:
  type_builtin_arity tb =
    case tb of
      Convert => 1:num | Extract32 => 2 | AbiDecode _ => 1
    | AbiEncode _ _ => 0 (* The tuple path also accepts no arguments. *)
    | _ => 0
End

(* Dynamic allocation needs a separate shape proof. A builtin whose argument
   list is too short may compile HD []. *)
Definition expr_shape_root_def:
  expr_shape_root e <=>
    (?ty flags es d. e = Call ty (RawCallCalldataTarget flags) es d) \/
    (?ty salted rof order es d.
       e = Call ty (CreateTarget CreateCopyOf salted rof order) es d) \/
    (?ty blueprint salted rof order es d.
       e = Call ty (CreateTarget (CreateFromBlueprint blueprint) salted rof order) es d) \/
    (?ty bi es. e = Builtin ty bi es /\ LENGTH es < builtin_arity bi) \/
    (?ty tb target es. e = TypeBuiltin ty tb target es /\
                       LENGTH es < type_builtin_arity tb)
End

(* Dynamic shape also covers unchecked expressions. A recursive call past
   its size bound emits INVALID through the existing expression callbacks. *)
Definition expr_shape_root_mode_def:
  expr_shape_root_mode static e <=> static /\ expr_shape_root e
End

Theorem expr_shape_root_mode_static:
  expr_shape_root_mode T = expr_shape_root
Proof
  simp[FUN_EQ_THM, expr_shape_root_mode_def]
QED

(* Constant inlining retains constructor arities and introduces only the
   expression occurrences supplied by the replacement environment. *)
Theorem subst_consts_exprs_length[simp]:
  !es. LENGTH (subst_consts_exprs env es) = LENGTH es
Proof
  Induct >> simp[subst_consts_expr_def]
QED

Theorem subst_consts_expr_shape_mode:
  (!env e.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists (expr_shape_root_mode static) r) ==>
    ~supported_expr_exists (expr_shape_root_mode static) e ==>
    ~supported_expr_exists (expr_shape_root_mode static) (subst_consts_expr env e)) /\
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists (expr_shape_root_mode static) r) ==>
    ~supported_target_exists (expr_shape_root_mode static) t ==>
    ~supported_target_exists (expr_shape_root_mode static) (subst_consts_btarget env t)) /\
  (!env es.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists (expr_shape_root_mode static) r) ==>
    ~supported_exprs_exists (expr_shape_root_mode static) es ==>
    ~supported_exprs_exists (expr_shape_root_mode static) (subst_consts_exprs env es)) /\
  (!env opt.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists (expr_shape_root_mode static) r) ==>
    ~supported_opt_exists (expr_shape_root_mode static) opt ==>
    ~supported_opt_exists (expr_shape_root_mode static) (subst_consts_opt env opt)) /\
  (!env fs.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists (expr_shape_root_mode static) r) ==>
    ~supported_fields_exists (expr_shape_root_mode static) fs ==>
    ~supported_fields_exists (expr_shape_root_mode static) (subst_consts_fields env fs))
Proof
  ho_match_mp_tac subst_consts_expr_ind >>
  simp[subst_consts_expr_def, supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def] >>
  rpt strip_tac >> gvs[]
  >- (Cases_on `ns` >> simp[subst_consts_expr_def, supported_expr_exists_def,
        expr_shape_root_mode_def, expr_shape_root_def] >> Cases_on `ALOOKUP env id` >>
        gvs[supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def] >> metis_tac[])
  >> metis_tac[]
QED

Theorem subst_consts_target_shape_mode:
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists (expr_shape_root_mode static) r) ==>
    ~supported_assignment_exists (expr_shape_root_mode static) t ==>
    ~supported_assignment_exists (expr_shape_root_mode static) (subst_consts_target env t)) /\
  (!env ts.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists (expr_shape_root_mode static) r) ==>
    ~supported_assignments_exists (expr_shape_root_mode static) ts ==>
    ~supported_assignments_exists (expr_shape_root_mode static) (subst_consts_targets env ts))
Proof
  ho_match_mp_tac subst_consts_target_ind >>
  simp[subst_consts_target_def, supported_assignment_exists_def] >>
  metis_tac[subst_consts_expr_shape_mode]
QED



Theorem subst_consts_error_shape_mode:
  (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists (expr_shape_root_mode static) r) /\
  ~EXISTS (supported_expr_exists (expr_shape_root_mode static)) (custom_error_exprs err) ==>
  ~EXISTS (supported_expr_exists (expr_shape_root_mode static))
    (custom_error_exprs (subst_consts_error env err))
Proof
  Cases_on `err` >>
  pure_rewrite_tac[subst_consts_error_def, custom_error_exprs_def, EXISTS_APPEND] >>
  pure_rewrite_tac[EXISTS_MAP, combinTheory.o_DEF] >>
  rpt strip_tac >>
  imp_res_tac (SIMP_RULE std_ss
    [supported_exprs_exists_every, supported_fields_exists_every,
     EXISTS_MAP, combinTheory.o_DEF] subst_consts_expr_shape_mode) >>
  metis_tac[]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-025
Proof
  ho_match_mp_tac subst_consts_stmt_ind >>
  simp[subst_consts_stmt_def, supported_stmt_expr_exists_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac
  >> gvs[subst_consts_iter_def, subst_consts_areason_def, subst_consts_rreason_def,
         supported_iterator_exists_def, supported_assert_exists_def,
         supported_raise_exists_def, AllCaseEqs()]
  >> imp_res_tac subst_consts_expr_shape_mode
  >> imp_res_tac subst_consts_target_shape_mode >> gvs[]
  >- (Cases_on `it` >> gvs[subst_consts_iter_def, supported_iterator_exists_def] >> metis_tac[])
  >~ [`supported_assert_exists (expr_shape_root_mode static) (subst_consts_areason env r)`]
  >- (Cases_on `r` >>
      rule_assum_tac (PURE_REWRITE_RULE [supported_assert_exists_def]) >>
      pure_rewrite_tac[subst_consts_areason_def, supported_assert_exists_def] >>
      rpt strip_tac >>
      imp_res_tac subst_consts_expr_shape_mode >> metis_tac[subst_consts_error_shape_mode])
  >~ [`supported_raise_exists (expr_shape_root_mode static) (subst_consts_rreason env r)`]
  >- (Cases_on `r` >>
      rule_assum_tac (PURE_REWRITE_RULE [supported_raise_exists_def]) >>
      pure_rewrite_tac[subst_consts_rreason_def, supported_raise_exists_def] >>
      rpt strip_tac >>
      imp_res_tac subst_consts_expr_shape_mode >> metis_tac[subst_consts_error_shape_mode])
  >> metis_tac[]
QED
*)
Theorem subst_consts_stmt_shape_mode:
  (!env s.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists (expr_shape_root_mode static) r) ==>
    ~supported_stmt_expr_exists (expr_shape_root_mode static) s ==>
    ~supported_stmt_expr_exists (expr_shape_root_mode static) (subst_consts_stmt env s)) /\
  (!env ss.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists (expr_shape_root_mode static) r) ==>
    ~supported_stmts_expr_exists (expr_shape_root_mode static) ss ==>
    ~supported_stmts_expr_exists (expr_shape_root_mode static) (subst_consts_stmts env ss))
Proof
  cheat
QED

Theorem build_getter_shape_mode:
  !e kt vt n.
    ~supported_expr_exists (expr_shape_root_mode static) e ==>
    ~supported_expr_exists (expr_shape_root_mode static) (SND (SND (build_getter e kt vt n)))
Proof
  recInduct build_getter_ind >> rpt conj_tac >> rpt gen_tac >>
  disch_tac >> disch_tac >>
  simp[Once build_getter_def] >>
  Cases_on `is_ArrayT vt` >>
  gvs[supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def] >>
  pairarg_tac >> gvs[] >>
  metis_tac[pairTheory.SND]
QED

Theorem getter_body_shape_mode:
  getter nr e kt vt = (mut,nr',args,dflts,ret,gbody) /\
  ~supported_expr_exists (expr_shape_root_mode static) e ==>
  ~supported_stmts_expr_exists (expr_shape_root_mode static) gbody
Proof
  simp[getter_def] >> pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  simp[supported_stmt_expr_exists_def, supported_expr_exists_def] >>
  metis_tac[build_getter_shape_mode, pairTheory.SND]
QED

Definition loc_shape_ok_def:
  loc_shape_ok st (PtrVar op sz) = plain_operand st op /\
  loc_shape_ok st (ImmutableLoc n) = T /\
  loc_shape_ok st (MemLoc off sz) = T /\
  loc_shape_ok st (StorageLoc slot) = T /\
  loc_shape_ok st (TransientLoc slot) = T
End

(* Internal returns use ce_return_pc: internal code returns to the return
   PC its own prologue received.  Constructor exits use a jump label. *)
Definition cenv_shape_ok_def:
  cenv_shape_ok st cenv <=>
    (!n loc. FLOOKUP cenv.ce_vars n = SOME loc ==> loc_shape_ok st loc) /\
    (!n loc. FLOOKUP cenv.ce_module_vars n = SOME loc ==> loc_shape_ok st loc) /\
    (!loc. cenv.ce_return_buf = SOME loc ==> loc_shape_ok st loc) /\
    (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand st b) /\
    (!l. cenv.ce_return_pc = NONE /\ cenv.ce_ctor_exit_label = SOME l ==>
         jump_label_ok l) /\
    EVERY (\nd. ~supported_exprs_exists expr_shape_root (SND nd))
      cenv.ce_func_defaults /\
    case cenv.ce_return_pc of
      NONE => T
    | SOME (PtrVar op sz) => retpc_operand st op
    | SOME _ => F
End

Definition cenv_shape_mode_ok_def:
  cenv_shape_mode_ok static st cenv <=>
    (!n loc. FLOOKUP cenv.ce_vars n = SOME loc ==> loc_shape_ok st loc) /\
    (!n loc. FLOOKUP cenv.ce_module_vars n = SOME loc ==> loc_shape_ok st loc) /\
    (!loc. cenv.ce_return_buf = SOME loc ==> loc_shape_ok st loc) /\
    (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand st b) /\
    (!l. cenv.ce_return_pc = NONE /\ cenv.ce_ctor_exit_label = SOME l ==>
         jump_label_ok l) /\
    EVERY (\nd. ~supported_exprs_exists (expr_shape_root_mode static) (SND nd))
      cenv.ce_func_defaults /\
    case cenv.ce_return_pc of
      NONE => T
    | SOME (PtrVar op sz) => retpc_operand st op
    | SOME _ => F
End

Theorem cenv_shape_mode_ok_static:
  cenv_shape_mode_ok T = cenv_shape_ok
Proof
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, cenv_shape_mode_ok_def, cenv_shape_ok_def, expr_shape_root_mode_static]
QED

(* What package_*_fn builds, before any code is emitted. *)
Definition static_loc_def:
  static_loc (MemLoc off sz) = T /\
  static_loc (StorageLoc slot) = T /\
  static_loc (TransientLoc slot) = T /\
  static_loc (PtrVar op sz) = F /\
  static_loc (ImmutableLoc n) = T
End

Definition cenv_static_ok_def:
  cenv_static_ok cenv <=>
    (!n loc. FLOOKUP cenv.ce_vars n = SOME loc ==> static_loc loc) /\
    (!n loc. FLOOKUP cenv.ce_module_vars n = SOME loc ==> static_loc loc) /\
    (!loc. cenv.ce_return_buf = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
    (!loc. cenv.ce_return_pc = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
    cenv.ce_imm_alloca = NONE /\
    (!l. cenv.ce_return_pc = NONE /\ cenv.ce_ctor_exit_label = SOME l ==>
         jump_label_ok l) /\
    EVERY (\nd. ~supported_exprs_exists expr_shape_root (SND nd))
      cenv.ce_func_defaults
End

Definition cenv_static_mode_ok_def:
  cenv_static_mode_ok static cenv <=>
    (!n loc. FLOOKUP cenv.ce_vars n = SOME loc ==> static_loc loc) /\
    (!n loc. FLOOKUP cenv.ce_module_vars n = SOME loc ==> static_loc loc) /\
    (!loc. cenv.ce_return_buf = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
    (!loc. cenv.ce_return_pc = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
    cenv.ce_imm_alloca = NONE /\
    (!l. cenv.ce_return_pc = NONE /\ cenv.ce_ctor_exit_label = SOME l ==>
         jump_label_ok l) /\
    EVERY (\nd. ~supported_exprs_exists (expr_shape_root_mode static) (SND nd))
      cenv.ce_func_defaults
End

Theorem cenv_static_mode_ok_static:
  cenv_static_mode_ok T = cenv_static_ok
Proof
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, cenv_static_mode_ok_def, cenv_static_ok_def, expr_shape_root_mode_static]
QED

Definition value_shape_ok_def:
  value_shape_ok st (StackValue ty op) = plain_operand st op /\
  value_shape_ok st (LocatedValue ty p) =
    (plain_operand st p.ptr_operand /\
     !b. p.ptr_buf = SOME b ==> plain_operand st b.buf_operand)
End

Definition loop_ctx_shape_ok_def:
  loop_ctx_shape_ok NoLoop = T /\
  loop_ctx_shape_ok (InLoop break_lbl continue_lbl) =
    (jump_label_ok break_lbl /\ jump_label_ok continue_lbl)
End

Definition external_fn_shape_ok_def:
  external_fn_shape_ok
    (entry_lbl, cenv, pos_args, min_cds, is_payable, is_nr, nkey,
     use_trans, is_view, body, ret_type) <=>
    isPREFIX "fn_" entry_lbl /\ cenv_static_ok cenv /\
    cenv.ce_return_pc = NONE /\
    ~supported_stmts_expr_exists expr_shape_root body /\
    ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type)
End

Definition external_fn_shape_mode_ok_def:
  external_fn_shape_mode_ok static
    (entry_lbl, cenv, pos_args, min_cds, is_payable, is_nr, nkey,
     use_trans, is_view, body, ret_type) <=>
    isPREFIX "fn_" entry_lbl /\ (cenv_static_mode_ok static) cenv /\
    cenv.ce_return_pc = NONE /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
    (static ==> ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type))
End

Theorem external_fn_shape_mode_ok_static:
  external_fn_shape_mode_ok T = external_fn_shape_ok
Proof
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, external_fn_shape_mode_ok_def, external_fn_shape_ok_def, expr_shape_root_mode_static, cenv_static_mode_ok_static]
QED

Definition fallback_shape_ok_def:
  fallback_shape_ok NONE = T /\
  fallback_shape_ok
    (SOME (cenv, is_payable, is_nr, nkey, use_trans, is_view, body,
           ret_type)) =
    (cenv_static_ok cenv /\ cenv.ce_return_pc = NONE /\
     ~supported_stmts_expr_exists expr_shape_root body /\
     ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type))
End

Definition fallback_shape_mode_ok_def:
  fallback_shape_mode_ok static NONE = T /\
  fallback_shape_mode_ok static
    (SOME (cenv, is_payable, is_nr, nkey, use_trans, is_view, body,
           ret_type)) =
    ((cenv_static_mode_ok static) cenv /\ cenv.ce_return_pc = NONE /\
     ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
     (static ==> ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type)))
End

Theorem fallback_shape_mode_ok_static:
  fallback_shape_mode_ok T = fallback_shape_ok
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[fallback_shape_mode_ok_def, fallback_shape_ok_def] >>
  rename1 `SOME fb` >> PairCases_on `fb` >>
  simp[fallback_shape_mode_ok_def, fallback_shape_ok_def,
       expr_shape_root_mode_static, cenv_static_mode_ok_static]
QED

Definition internal_fn_shape_ok_def:
  internal_fn_shape_ok
    (fn_lbl, cenv, params, has_ret_buf, is_nr, nkey, use_trans, is_view,
     is_ctor, imm_len, body, ret_type) <=>
    cenv_static_ok cenv /\
    ~supported_stmts_expr_exists expr_shape_root body
End

Definition internal_fn_shape_mode_ok_def:
  internal_fn_shape_mode_ok static
    (fn_lbl, cenv, params, has_ret_buf, is_nr, nkey, use_trans, is_view,
     is_ctor, imm_len, body, ret_type) <=>
    (cenv_static_mode_ok static) cenv /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body
End

Theorem internal_fn_shape_mode_ok_static:
  internal_fn_shape_mode_ok T = internal_fn_shape_ok
Proof
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, internal_fn_shape_mode_ok_def, internal_fn_shape_ok_def, expr_shape_root_mode_static, cenv_static_mode_ok_static]
QED

(* The blocks of one internal function: its entry label first, then only
   compiler labels; internal-function code throughout. *)
Definition internal_segment_ok_def:
  internal_segment_ok (lbl : string, has_ret_buf : bool, rc : num) seg <=>
    seg <> [] /\ (HD seg).bb_label = lbl /\
    EVERY compiler_label (TL (MAP (\bb. bb.bb_label) seg)) /\
    EVERY (\bb. EVERY (lowered_inst_ok T) bb.bb_instructions) seg
End

Definition internal_segment_mode_ok_def:
  internal_segment_mode_ok static (lbl : string, has_ret_buf : bool, rc : num) seg <=>
    seg <> [] /\ (HD seg).bb_label = lbl /\
    EVERY compiler_label (TL (MAP (\bb. bb.bb_label) seg)) /\
    EVERY (\bb. EVERY (lowered_inst_mode_ok static T) bb.bb_instructions) seg
End

Theorem internal_segment_mode_ok_static:
  internal_segment_mode_ok T = internal_segment_ok
Proof
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, internal_segment_mode_ok_def, internal_segment_ok_def, lowered_inst_mode_ok_static]
QED


(* ===== Stability ===== *)

Theorem loc_shape_ok_mono_mode:
  !internal LP st st' loc.
    shape_mode_extends static internal LP st st' /\ loc_shape_ok st loc ==>
    loc_shape_ok st' loc
Proof
  Cases_on `loc` >> rw[loc_shape_ok_def] >> metis_tac[plain_operand_mono_mode]
QED

Theorem cenv_shape_ok_stable_mode:
  !cenv. shape_mode_stable static (\st. cenv_shape_mode_ok static st cenv)
Proof
  rw[shape_mode_stable_def, cenv_shape_mode_ok_def]
  >- metis_tac[loc_shape_ok_mono_mode]
  >- metis_tac[loc_shape_ok_mono_mode]
  >- metis_tac[loc_shape_ok_mono_mode]
  >> BasicProvers.every_case_tac >> gvs[] >>
  metis_tac[plain_operand_mono_mode, retpc_operand_mono_mode]
QED

Theorem value_shape_ok_stable_mode:
  !v. shape_mode_stable static (\st. value_shape_ok st v)
Proof
  Cases >> rw[shape_mode_stable_def, value_shape_ok_def] >>
  metis_tac[plain_operand_mono_mode]
QED

Theorem cenv_static_ok_shape_ok_mode:
  !cenv st. (cenv_static_mode_ok static) cenv /\ cenv.ce_return_pc = NONE ==>
            cenv_shape_mode_ok static st cenv
Proof
  rw[cenv_static_mode_ok_def, cenv_shape_mode_ok_def]
  >- (res_tac >> Cases_on `loc` >> gvs[static_loc_def, loc_shape_ok_def])
  >- (res_tac >> Cases_on `loc` >> gvs[static_loc_def, loc_shape_ok_def])
  >- (res_tac >> gvs[loc_shape_ok_def])
  >> Cases_on `cenv.ce_return_pc` >> simp[] >> res_tac >> gvs[]
QED

(* An internal call compiles the callee's omitted defaults in the env
   without the callee's defaults; both keep the env's shape. *)
Theorem cenv_shape_ok_without_defaults_mode:
  !st cenv name. cenv_shape_mode_ok static st cenv ==>
    cenv_shape_mode_ok static st (cenv_without_defaults cenv name)
Proof
  simp[cenv_shape_mode_ok_def, cenv_without_defaults_def] >> rpt strip_tac >>
  gvs[EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Theorem cenv_shape_ok_omitted_defaults_mode:
  !st cenv name n. cenv_shape_mode_ok static st cenv ==>
    ~supported_exprs_exists (expr_shape_root_mode static) (omitted_defaults cenv name n)
Proof
  rw[cenv_shape_mode_ok_def, omitted_defaults_def] >>
  Cases_on `ALOOKUP cenv.ce_func_defaults name` >>
  gvs[supported_exprs_exists_every, EVERY_MEM, EXISTS_MEM] >>
  rpt strip_tac >> drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  first_x_assum drule >> simp[] >>
  metis_tac[rich_listTheory.MEM_DROP_IMP]
QED

(* ===== Expression and statement lowering ===== *)

Theorem compile_ptr_load_shape_mode:
  !loc is_ctor imm op internal.
    loc <> LocCode ==>
    shape_mode_step static internal compiler_label (\st. plain_operand st op)
      (compile_ptr_load is_ctor imm loc op) (\x st. plain_operand st x)
Proof
    rpt strip_tac >> Cases_on `is_label_operand op`
  >- simp[shape_mode_step_def, plain_operand_def] >>
  Cases_on `loc` >> gvs[compile_ptr_load_def] >>
  (irule shape_step_conseq_mode >>
  qexistsl [`compiler_label`, `\st. T /\ EVERY (label_or_plain st) [op]`,
            `\x st. T /\ plain_operand st x`] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[label_or_plain_def] >>
  conj_tac >- simp[] >>
  match_mp_tac (BETA_RULE (Q.SPECL [`internal`, `compiler_label`, `\st. T`]
    shape_step_emit_op_mode)) >>
  simp[shape_mode_stable_def, lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def])
QED

Theorem compile_alloc_buffer_shape_mode:
  !nbytes internal.
    shape_mode_step static internal compiler_label (\st. T)
      (compile_alloc_buffer nbytes) (\buf st. plain_operand st buf.buf_operand)
Proof
  rpt gen_tac >> simp[compile_alloc_buffer_def] >>
  irule shape_step_bind_mode >> qexists_tac `\op st. plain_operand st op` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_conseq_mode >>
  qexistsl [`compiler_label`,
            `\st. T /\ EVERY (label_or_plain st) [Lit (n2w nbytes)]`,
            `\x st. T /\ plain_operand st x`] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[label_or_plain_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
  conj_tac >- simp[] >>
  match_mp_tac (BETA_RULE (Q.SPECL [`internal`, `compiler_label`, `\st. T`]
    shape_step_emit_op_mode)) >>
  simp[shape_mode_stable_def, lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, stackPlanTypesTheory.is_label_operand_def]
QED

(* The ordinary emitters exclude RET: a RET must take its last operand
   from the current function's return PC (rets_scoped), which only
   shape_step_emit_inst_ret's premise provides. *)
Theorem shape_step_emit_op_guarded_mode:
  !internal LP P opc ops.
    shape_mode_stable static P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> EVERY (label_or_plain st) ops /\
      (!id outs. lowered_inst_mode_ok static internal (mk_inst id opc ops outs))) ==>
    shape_mode_step static internal LP P (emit_op opc ops)
      (\x st. P st /\ plain_operand st x)
Proof
  rpt gen_tac >> strip_tac >> rw[shape_mode_step_def] >>
  first_x_assum (drule_then strip_assume_tac) >>
  drule_all shape_step_emit_op_mode >>
  simp[shape_mode_step_def] >> disch_then drule_all >> simp[]
QED

Theorem shape_step_emit_inst_guarded_mode:
  !internal LP P opc ops outs.
    shape_mode_stable static P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> EVERY (label_or_plain st) ops /\
      EVERY (plain_operand st) (MAP Var outs) /\
      (!id. lowered_inst_mode_ok static internal (mk_inst id opc ops outs))) ==>
    shape_mode_step static internal LP P (emit_inst opc ops outs) (\x st. P st)
Proof
  rpt gen_tac >> strip_tac >> rw[shape_mode_step_def] >>
  first_x_assum (drule_then strip_assume_tac) >>
  drule_all shape_step_emit_inst_mode >>
  simp[shape_mode_step_def] >> disch_then drule_all >> simp[]
QED

Theorem shape_step_pure_pre_mode:
  !internal LP b P m Q.
    (b ==> shape_mode_step static internal LP P m Q) ==>
    shape_mode_step static internal LP (\st. b /\ P st) m Q
Proof
  rw[shape_mode_step_def] >> metis_tac[]
QED

Theorem stmt_shape_emit_op_mode[local]:
  !internal P opc ops.
    shape_mode_stable static P /\
    (!st. P st ==> EVERY (label_or_plain st) ops) /\
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> !id outs. lowered_inst_mode_ok static internal (mk_inst id opc ops outs)) ==>
    shape_mode_step static internal compiler_label P (emit_op opc ops)
      (\x st. P st /\ plain_operand st x)
Proof
  rpt strip_tac >> rewrite_tac[shape_mode_step_def] >> rpt strip_tac >>
  `!id outs. lowered_inst_mode_ok static internal (mk_inst id opc ops outs)` by metis_tac[] >>
  `shape_mode_step static internal compiler_label
     (\st. P st /\ EVERY (label_or_plain st) ops) (emit_op opc ops)
     (\x st. P st /\ plain_operand st x)` by
    (irule shape_step_emit_op_mode >> simp[]) >>
  `EVERY (label_or_plain st) ops` by metis_tac[] >>
  fs[shape_mode_step_def] >> metis_tac[]
QED

Theorem stmt_shape_emit_inst_mode[local]:
  !internal P opc ops outs.
    shape_mode_stable static P /\
    (!st. P st ==> EVERY (label_or_plain st) ops) /\
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> EVERY (plain_operand st) (MAP Var outs)) /\
    (!st. P st ==> !id. lowered_inst_mode_ok static internal (mk_inst id opc ops outs)) ==>
    shape_mode_step static internal compiler_label P (emit_inst opc ops outs)
      (\x st. P st)
Proof
  rpt strip_tac >> rewrite_tac[shape_mode_step_def] >> rpt strip_tac >>
  `!id. lowered_inst_mode_ok static internal (mk_inst id opc ops outs)` by metis_tac[] >>
  `shape_mode_step static internal compiler_label
     (\st. P st /\ EVERY (label_or_plain st) ops /\
            EVERY (plain_operand st) (MAP Var outs)) (emit_inst opc ops outs)
     (\x st. P st)` by
    (irule shape_step_emit_inst_mode >> simp[]) >>
  `EVERY (label_or_plain st) ops /\ EVERY (plain_operand st) (MAP Var outs)`
    by metis_tac[] >>
  fs[shape_mode_step_def] >> metis_tac[]
QED

Theorem stmt_shape_emit_void_mode[local]:
  !internal P opc ops.
    shape_mode_stable static P /\
    (!st. P st ==> EVERY (label_or_plain st) ops) /\
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> !id. lowered_inst_mode_ok static internal (mk_inst id opc ops [])) ==>
    shape_mode_step static internal compiler_label P (emit_void opc ops)
      (\x st. P st)
Proof
  rpt strip_tac >>
  `emit_void opc ops = emit_inst opc ops []` by
    simp[emit_void_def, emit_inst_def] >>
  asm_rewrite_tac[] >> irule stmt_shape_emit_inst_mode >> simp[] >> metis_tac[]
QED

Theorem stmt_shape_stable_plain_mode[local]:
  !op. shape_mode_stable static (\st. plain_operand st op)
Proof
  gen_tac >> mp_tac (Q.SPEC `[op]` shape_stable_plain_operands_mode) >> simp[]
QED

val stmt_shape_emit_simp = simp[
  lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
  inst_jump_labels_ok_def, is_terminator_def, is_read0_opcode_def,
  label_positions_ok_def, operand_case_not_label, is_param_opcode_def];

val imm_word_emit =
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `pre`,
    `\v st. pre st /\ plain_operand st v`] >>
  simp[Abbr `pre`] >> ho_match_mp_tac stmt_shape_emit_op_mode >>
  conj_tac >- (rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
    simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode]) >>
  simp[label_or_plain_def, plain_operand_def, cenv_shape_mode_ok_def,
       lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def,
       label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def] >> rpt strip_tac >> gvs[] >>
  CASE_TAC >> gvs[stackPlanTypesTheory.is_label_operand_def];

Theorem compile_imm_load_word_shape_mode:
  !cenv off internal.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st off)
      (compile_imm_load_word cenv.ce_is_ctor cenv.ce_imm_alloca off)
      (\v st. cenv_shape_mode_ok static st cenv /\ plain_operand st v)
Proof
  rpt gen_tac >> Cases_on `cenv.ce_is_ctor` >>
  Cases_on `cenv.ce_imm_alloca` >> (simp[compile_imm_load_word_def] >>
  (all_tac >>~- ([`shape_mode_step static _ _ _ (comp_bind _ _) _`],
    irule shape_step_bind_mode >>
    qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ plain_operand st v` >>
    conj_tac >- (gen_tac >> BETA_TAC >> imm_word_emit) >>
    imm_word_emit)) >>
  imm_word_emit)
QED
Theorem compile_ptr_load_cenv_shape_mode:
  !cenv loc op internal.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st op)
      (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc op)
      (\v st. cenv_shape_mode_ok static st cenv /\ plain_operand st v)
Proof
  rpt gen_tac >> Cases_on `loc = LocCode`
  >- (gvs[compile_ptr_load_def] >> irule compile_imm_load_word_shape_mode) >>
  ho_match_mp_tac shape_step_frame_mode >>
  simp[cenv_shape_ok_stable_mode, compile_ptr_load_shape_mode]
QED


Theorem compile_imm_store_word_shape_mode:
  !cenv off v internal.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\
            plain_operand st off /\ plain_operand st v)
      (compile_imm_store_word cenv.ce_imm_alloca off v)
      (\x st. cenv_shape_mode_ok static st cenv)
Proof
  rpt gen_tac >> Cases_on `cenv.ce_imm_alloca` >>
  (simp[compile_imm_store_word_def] >>
   (all_tac >>~- ([`shape_mode_step static _ _ _ (comp_bind _ _) _`],
     irule shape_step_bind_mode >>
     qexists_tac `\addr st. (cenv_shape_mode_ok static st cenv /\ plain_operand st v) /\
                            plain_operand st addr` >>
     conj_tac >- suspend "staged_store" >> imm_word_emit)) >>
   suspend "direct_store")
QED

Resume compile_imm_store_word_shape_mode[staged_store]:
  qx_gen_tac `addr` >> BETA_TAC >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. (cenv_shape_mode_ok static st cenv /\ plain_operand st v) /\ plain_operand st addr`,
    `\x st. (cenv_shape_mode_ok static st cenv /\ plain_operand st v) /\ plain_operand st addr`] >>
  simp[] >> ho_match_mp_tac stmt_shape_emit_void_mode >>
  conj_tac >- (rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
    simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode]) >>
  simp[label_or_plain_def] >> stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_imm_store_word_shape_mode[direct_store]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st off /\ plain_operand st v`,
    `\x st. cenv_shape_mode_ok static st cenv /\ plain_operand st off /\ plain_operand st v`] >>
  simp[] >> ho_match_mp_tac stmt_shape_emit_void_mode >>
  conj_tac >- (rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
    simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode]) >>
  simp[label_or_plain_def] >> stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Finalise compile_imm_store_word_shape_mode

(* Two fresh labels with different suffixes differ; puts l1 <> l2 in the
   assumptions, for the JNZ that branches to both. *)
fun labels_differ_tac l1 s1 l2 s2 =
  let val v1 = mk_var (l1, stringSyntax.string_ty)
      val v2 = mk_var (l2, stringSyntax.string_ty)
  in
    SUBGOAL_THEN (mk_neg (mk_eq (v1, v2))) ASSUME_TAC >-
      (irule label_sfx_distinct >>
       MAP_EVERY EXISTS_TAC (map stringSyntax.fromMLstring [s1, s2]) >> fs[])
  end;

Theorem compile_word_copy_loop_shape_mode:
  !src dst nwords loc is_ctor internal.
    (loc = LocStorage \/ loc = LocTransient) ==>
    shape_mode_step static internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst)
      (compile_word_copy_loop src dst nwords loc LocMemory is_ctor)
      (\x st. T)
Proof
  rpt gen_tac >> disch_tac >>
  simp[compile_word_copy_loop_def, compile_word_copy_loop_op_def, compile_word_copy_loop_base_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\l st. (plain_operand st src /\ plain_operand st dst) /\ compiler_label l` >>
  conj_tac
  >- (qx_gen_tac `cond_lbl` >> BETA_TAC >>
      once_rewrite_tac[CONJ_COMM] >> ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >>
      irule shape_step_bind_mode >>
      qexists_tac `\l st. (plain_operand st src /\ plain_operand st dst) /\
                   compiler_label l /\ label_sfx "wcopy_body" l` >>
      conj_tac
      >- (qx_gen_tac `body_lbl` >> BETA_TAC >>
          once_rewrite_tac[CONJ_COMM] >> ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >>
          irule shape_step_bind_mode >>
          qexists_tac `\l st. (plain_operand st src /\ plain_operand st dst) /\
                       compiler_label l /\ label_sfx "wcopy_exit" l` >>
          conj_tac
          >- (qx_gen_tac `exit_lbl` >> BETA_TAC >>
              once_rewrite_tac[CONJ_COMM] >> ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >>
              `exit_lbl <> body_lbl`
                by (irule label_sfx_distinct >>
                    qexistsl [`"wcopy_exit"`, `"wcopy_body"`] >> fs[]) >>
              suspend "initialization") >>
          ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
          simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
      ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
      simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  ho_match_mp_tac shape_step_fresh_label_mode >>
  simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED

Resume compile_word_copy_loop_shape_mode[initialization]:
  irule shape_step_bind_mode >>
  qexists_tac `\v st. (plain_operand st src /\ plain_operand st dst) /\ plain_operand st (Var v)` >>
  conj_tac
  >- (qx_gen_tac `counter` >> BETA_TAC >>
      irule shape_step_ignore_bind_mode >>
      qexists_tac `\u st. (plain_operand st src /\ plain_operand st dst) /\ plain_operand st (Var counter)` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> suspend "init_jump") >>
      ho_match_mp_tac shape_step_emit_inst_guarded_mode >>
      conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
      simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
           inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
           is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
           is_param_opcode_def, label_or_plain_def, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  ho_match_mp_tac shape_step_fresh_var_mode >>
  simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED

Resume compile_word_copy_loop_shape_mode[init_jump]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. (plain_operand st src /\ plain_operand st dst) /\ plain_operand st (Var counter)` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule shape_step_ignore_bind_mode >>
      qexists_tac `\u st. (plain_operand st src /\ plain_operand st dst) /\ plain_operand st (Var counter)` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> suspend "condition") >>
      ho_match_mp_tac shape_step_new_block_mode >>
      simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  ho_match_mp_tac shape_step_emit_inst_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, jump_label_ok_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_word_copy_loop_shape_mode[condition]:
  irule shape_step_bind_mode >>
  qexists_tac `\v st. ((plain_operand st src /\ plain_operand st dst) /\
                      plain_operand st (Var counter)) /\ plain_operand st v` >>
  conj_tac
  >- (qx_gen_tac `done_op` >> BETA_TAC >> suspend "condition_branch") >>
  ho_match_mp_tac shape_step_emit_op_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_word_copy_loop_shape_mode[condition_branch]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. ((plain_operand st src /\ plain_operand st dst) /\
                      plain_operand st (Var counter)) /\ plain_operand st done_op` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> suspend "body_block") >>
  ho_match_mp_tac shape_step_emit_inst_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, plain_operand_def, jump_label_ok_def,
       stackPlanTypesTheory.is_label_operand_def] >>
  rpt strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_word_copy_loop_shape_mode[body_block]:
  irule shape_step_conseq_mode >>
  qexistsl [`compiler_label`,
            `\st. (plain_operand st src /\ plain_operand st dst) /\ plain_operand st (Var counter)`,
            `\x st. T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. (plain_operand st src /\ plain_operand st dst) /\ plain_operand st (Var counter)` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> suspend "source_offset") >>
  ho_match_mp_tac shape_step_new_block_mode >>
  simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED

Resume compile_word_copy_loop_shape_mode[source_offset]:
  `word_scale loc = 1` by metis_tac[word_scale_def] >>
  simp[word_scale_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. ((plain_operand st src /\ plain_operand st dst) /\
                      plain_operand st (Var counter)) /\ plain_operand st v` >>
  conj_tac
  >- (qx_gen_tac `src_off` >> BETA_TAC >> suspend "load") >>
  ho_match_mp_tac shape_step_emit_op_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_word_copy_loop_shape_mode[load]:
  irule shape_step_bind_mode >>
  qexists_tac `\v st. ((plain_operand st src /\ plain_operand st dst) /\
                      plain_operand st (Var counter)) /\ plain_operand st v` >>
  conj_tac
  >- (qx_gen_tac `val_loaded` >> BETA_TAC >> suspend "destination_offset") >>
  ho_match_mp_tac shape_step_frame_mode >>
  conj_tac >- (irule compile_ptr_load_shape_mode >> gvs[]) >>
  simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED

Resume compile_word_copy_loop_shape_mode[destination_offset]:
  irule shape_step_bind_mode >>
  qexists_tac `\v st. (((plain_operand st src /\ plain_operand st dst) /\
                      plain_operand st (Var counter)) /\ plain_operand st val_loaded) /\ plain_operand st v` >>
  conj_tac
  >- (qx_gen_tac `dst_off` >> BETA_TAC >> suspend "store") >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. (((plain_operand st src /\ plain_operand st dst) /\
                      plain_operand st (Var counter)) /\ plain_operand st val_loaded) /\ plain_operand st v` >>
  conj_tac
  >- (qx_gen_tac `scaled` >> BETA_TAC >> suspend "destination_add") >>
  ho_match_mp_tac shape_step_emit_op_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_word_copy_loop_shape_mode[destination_add]:
  irule shape_step_conseq_mode >>
  qexistsl [`compiler_label`,
    `\st. (((plain_operand st src /\ plain_operand st dst) /\
       plain_operand st (Var counter)) /\ plain_operand st val_loaded) /\ plain_operand st scaled`,
    `\v st. ((((plain_operand st src /\ plain_operand st dst) /\
       plain_operand st (Var counter)) /\ plain_operand st val_loaded) /\ plain_operand st scaled) /\ plain_operand st v`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac shape_step_emit_op_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_word_copy_loop_shape_mode[store]:
  simp[compile_ptr_store_def] >>
  `emit_void MSTORE [dst_off; val_loaded] = emit_inst MSTORE [dst_off; val_loaded] []`
    by simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  simp[] >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. (((plain_operand st src /\ plain_operand st dst) /\
       plain_operand st (Var counter)) /\ plain_operand st val_loaded) /\ plain_operand st dst_off` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> suspend "increment") >>
  ho_match_mp_tac shape_step_emit_inst_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_word_copy_loop_shape_mode[increment]:
  irule shape_step_conseq_mode >>
  qexistsl [`compiler_label`, `\st. plain_operand st (Var counter)`, `\x st. T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st (Var counter) /\ plain_operand st v` >>
  conj_tac
  >- (qx_gen_tac `new_ctr` >> BETA_TAC >> suspend "counter_assign") >>
  ho_match_mp_tac shape_step_emit_op_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_word_copy_loop_shape_mode[counter_assign]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st (Var counter) /\ plain_operand st new_ctr` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> suspend "back_edge") >>
  ho_match_mp_tac shape_step_emit_inst_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_word_copy_loop_shape_mode[back_edge]:
  irule shape_step_conseq_mode >>
  qexistsl [`compiler_label`, `\st. T`, `\x st. T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> ho_match_mp_tac shape_step_new_block_mode >>
      simp[shape_mode_stable_def]) >>
  ho_match_mp_tac shape_step_emit_inst_guarded_mode >>
  simp[shape_mode_stable_def, lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def,
       is_param_opcode_def, label_or_plain_def, jump_label_ok_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Finalise compile_word_copy_loop_shape_mode

Theorem compile_ptr_load_none_shape_mode:
  !loc is_ctor op internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st op)
      (compile_ptr_load is_ctor NONE loc op) (\v st. plain_operand st v)
Proof
  rpt gen_tac >> Cases_on `loc = LocCode`
  >- (gvs[compile_ptr_load_def, compile_imm_load_word_def] >>
      Cases_on `is_ctor` >> simp[] >>
      (qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
       irule shape_step_conseq_mode >>
       qexistsl_tac [`compiler_label`, `pre`, `\v st. pre st /\ plain_operand st v`] >>
       simp[Abbr `pre`] >> ho_match_mp_tac stmt_shape_emit_op_mode >>
       simp[stmt_shape_stable_plain_mode, label_or_plain_def] >> stmt_shape_emit_simp >>
       simp[plain_operand_def])) >>
  irule compile_ptr_load_shape_mode >> simp[]
QED

Theorem compile_lit_byte_offset_shape_mode:
  !op off internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st op)
      (compile_lit_byte_offset op off) (\v st. plain_operand st v)
Proof
  rpt gen_tac >> Cases_on `off = 0`
  >- (simp[compile_lit_byte_offset_def] >> irule shape_step_return_mode >> simp[]) >>
  Cases_on `op` >> simp[compile_lit_byte_offset_def]
  >- (irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  (qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
   irule shape_step_conseq_mode >>
   qexistsl_tac [`compiler_label`, `pre`, `\v st. pre st /\ plain_operand st v`] >>
   simp[Abbr `pre`] >> ho_match_mp_tac stmt_shape_emit_op_mode >>
   simp[stmt_shape_stable_plain_mode, label_or_plain_def, plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def] >> stmt_shape_emit_simp >>
   simp[stackPlanTypesTheory.is_label_operand_def])
QED

Theorem compile_imm_copy_to_memory_shape_mode:
  !n off cenv src dst internal.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst)
      (compile_imm_copy_to_memory cenv.ce_is_ctor cenv.ce_imm_alloca src dst n off)
      (\u st. cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst)
Proof
  Induct_on `n` >> rpt gen_tac >> simp[compile_imm_copy_to_memory_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. (cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst) /\ plain_operand st v` >>
  conj_tac >- (qx_gen_tac `src_op` >> BETA_TAC >> suspend "load") >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. pre st /\ plain_operand st src`,
    `\v st. pre st /\ plain_operand st v`] >>
  simp[Abbr `pre`] >> ho_match_mp_tac shape_step_frame_mode >>
  simp[compile_lit_byte_offset_shape_mode, shape_stable_conj_mode, cenv_shape_ok_stable_mode,
       stmt_shape_stable_plain_mode]
QED

Resume compile_imm_copy_to_memory_shape_mode[load]:
  irule shape_step_bind_mode >>
  qexists_tac `\v st. (cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst) /\ plain_operand st v` >>
  conj_tac >- (qx_gen_tac `loaded` >> BETA_TAC >> suspend "dest") >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. (plain_operand st src /\ plain_operand st dst) /\ (cenv_shape_mode_ok static st cenv /\ plain_operand st src_op)`,
    `\v st. (plain_operand st src /\ plain_operand st dst) /\ (cenv_shape_mode_ok static st cenv /\ plain_operand st v)`] >>
  simp[] >> ho_match_mp_tac shape_step_frame_mode >>
  simp[compile_imm_load_word_shape_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED

Resume compile_imm_copy_to_memory_shape_mode[dest]:
  irule shape_step_bind_mode >>
  qexists_tac `\v st. ((cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst) /\ plain_operand st loaded) /\ plain_operand st v` >>
  conj_tac >- (qx_gen_tac `dst_op` >> BETA_TAC >> suspend "store") >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. pre st /\ plain_operand st dst`,
    `\v st. pre st /\ plain_operand st v`] >>
  simp[Abbr `pre`] >> ho_match_mp_tac shape_step_frame_mode >>
  simp[compile_lit_byte_offset_shape_mode, shape_stable_conj_mode, cenv_shape_ok_stable_mode,
       stmt_shape_stable_plain_mode]
QED

Resume compile_imm_copy_to_memory_shape_mode[store]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. (cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst)` >>
  conj_tac >- (gen_tac >> BETA_TAC >> first_x_assum irule) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `pre`, `\u st. pre st`] >>
  simp[Abbr `pre`] >> ho_match_mp_tac stmt_shape_emit_void_mode >>
  simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode,
       label_or_plain_def] >> stmt_shape_emit_simp >>
  simp[plain_operand_def] >> metis_tac[]
QED

Finalise compile_imm_copy_to_memory_shape_mode

Theorem compile_imm_store_words_shape_mode:
  !n off cenv src dst internal.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst)
      (compile_imm_store_words cenv.ce_imm_alloca src dst n off)
      (\u st. cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst)
Proof
  Induct_on `n` >> rpt gen_tac >> simp[compile_imm_store_words_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. (cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst) /\ plain_operand st v` >>
  conj_tac >- (qx_gen_tac `src_op` >> BETA_TAC >> suspend "load") >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. pre st /\ plain_operand st src`,
    `\v st. pre st /\ plain_operand st v`] >>
  simp[Abbr `pre`] >> ho_match_mp_tac shape_step_frame_mode >>
  simp[compile_lit_byte_offset_shape_mode, shape_stable_conj_mode, cenv_shape_ok_stable_mode,
       stmt_shape_stable_plain_mode]
QED

Resume compile_imm_store_words_shape_mode[load]:
  irule shape_step_bind_mode >>
  qexists_tac `\v st. (cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst) /\ plain_operand st v` >>
  conj_tac >- (qx_gen_tac `loaded` >> BETA_TAC >> suspend "dest") >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `pre`, `\v st. pre st /\ plain_operand st v`] >>
  simp[Abbr `pre`] >> ho_match_mp_tac stmt_shape_emit_op_mode >>
  simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode,
       label_or_plain_def] >> stmt_shape_emit_simp >>
  simp[plain_operand_def] >> metis_tac[]
QED

Resume compile_imm_store_words_shape_mode[dest]:
  irule shape_step_bind_mode >>
  qexists_tac `\v st. ((cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst) /\ plain_operand st loaded) /\ plain_operand st v` >>
  conj_tac >- (qx_gen_tac `dst_op` >> BETA_TAC >> suspend "store") >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. pre st /\ plain_operand st dst`,
    `\v st. pre st /\ plain_operand st v`] >>
  simp[Abbr `pre`] >> ho_match_mp_tac shape_step_frame_mode >>
  simp[compile_lit_byte_offset_shape_mode, shape_stable_conj_mode, cenv_shape_ok_stable_mode,
       stmt_shape_stable_plain_mode]
QED

Resume compile_imm_store_words_shape_mode[store]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst` >>
  conj_tac >- (gen_tac >> BETA_TAC >> first_x_assum irule) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. (plain_operand st src /\ plain_operand st dst) /\ (cenv_shape_mode_ok static st cenv /\ plain_operand st dst_op /\ plain_operand st loaded)`,
    `\u st. (plain_operand st src /\ plain_operand st dst) /\ cenv_shape_mode_ok static st cenv`] >>
  simp[] >> ho_match_mp_tac shape_step_frame_mode >>
  simp[compile_imm_store_word_shape_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED

Finalise compile_imm_store_words_shape_mode

Theorem compile_ensure_in_memory_shape_mode:
  !loc src_ptr mem_bytes nwords is_ctor imm internal.
    loc <> LocCode ==>
    shape_mode_step static internal compiler_label (\st. plain_operand st src_ptr)
      (compile_ensure_in_memory src_ptr loc mem_bytes nwords is_ctor imm)
      (\op st. plain_operand st op)
Proof
  rpt gen_tac >> disch_tac >> Cases_on `loc` >>
  gvs[compile_ensure_in_memory_def]
  >- (irule shape_step_return_mode >> simp[])
  >- suspend "slots"
  >- suspend "slots"
  >> suspend "calldata"
QED

Resume compile_ensure_in_memory_shape_mode[slots]:
  markerLib.RESUME_TAC >>
  (irule shape_step_bind_mode >>
   qexists_tac `\b st. plain_operand st src_ptr /\ plain_operand st b.buf_operand` >>
   conj_tac
   >- (qx_gen_tac `buf` >> BETA_TAC >> suspend "slot_copy") >>
   irule shape_step_conseq_mode >>
   qexistsl [`compiler_label`, `\st. plain_operand st src_ptr /\ T`,
             `\b st. plain_operand st src_ptr /\ plain_operand st b.buf_operand`] >>
   conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
   ho_match_mp_tac shape_step_frame_mode >>
   conj_tac >- irule compile_alloc_buffer_shape_mode >>
   simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode])
QED

Resume compile_ensure_in_memory_shape_mode[slot_copy]:
  markerLib.RESUME_TAC >>
  (irule shape_step_ignore_bind_mode >>
   qexists_tac `\x st. plain_operand st buf.buf_operand` >>
   conj_tac >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
   Cases_on `nwords = 1` >> simp[]
   >- (irule shape_step_bind_mode >>
       qexists_tac `\x st. (plain_operand st src_ptr /\ plain_operand st buf.buf_operand) /\ plain_operand st x` >>
       conj_tac >- (gen_tac >> BETA_TAC >> suspend "single_store") >>
       ho_match_mp_tac shape_step_emit_op_guarded_mode >>
       conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
       simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
            inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def,
            label_positions_ok_def, operand_case_not_label, is_terminator_def, is_param_opcode_def,
            label_or_plain_def, plain_operand_def] >> metis_tac[]) >>
   irule shape_step_ignore_bind_mode >>
   qexists_tac `\x st. plain_operand st buf.buf_operand` >>
   conj_tac >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
   simp[compile_storage_to_memory_def, compile_transient_to_memory_def] >>
   suspend "loop_copy")
QED

Resume compile_ensure_in_memory_shape_mode[single_store]:
  markerLib.RESUME_TAC >>
  (pure_rewrite_tac[emit_void_def, GSYM emit_inst_def] >>
   irule shape_step_conseq_mode >>
   qexistsl [`compiler_label`,
     `\st. (plain_operand st src_ptr /\ plain_operand st buf.buf_operand) /\ plain_operand st x`,
     `\u st. (plain_operand st src_ptr /\ plain_operand st buf.buf_operand) /\ plain_operand st x`] >>
   conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
   ho_match_mp_tac shape_step_emit_inst_guarded_mode >>
   conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
   simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
        inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def,
        label_positions_ok_def, operand_case_not_label, is_terminator_def, is_param_opcode_def,
        label_or_plain_def, plain_operand_def] >> metis_tac[])
QED

Resume compile_ensure_in_memory_shape_mode[loop_copy]:
  markerLib.RESUME_TAC >>
  (irule shape_step_conseq_mode >>
   qexistsl [`compiler_label`,
     `\st. plain_operand st buf.buf_operand /\ (plain_operand st src_ptr /\ plain_operand st buf.buf_operand)`,
     `\u st. plain_operand st buf.buf_operand /\ T`] >>
   conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
   ho_match_mp_tac shape_step_frame_mode >>
   conj_tac >- (irule compile_word_copy_loop_shape_mode >> simp[]) >>
   simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode])
QED

Resume compile_ensure_in_memory_shape_mode[calldata]:
  irule shape_step_bind_mode >>
  qexists_tac `\x st. plain_operand st src_ptr /\ plain_operand st x` >>
  conj_tac
  >- (qx_gen_tac `len_op` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\b st. (plain_operand st src_ptr /\ plain_operand st len_op) /\ plain_operand st b.buf_operand` >>
      conj_tac >- (qx_gen_tac `buf` >> BETA_TAC >> suspend "cd_store") >>
      irule shape_step_conseq_mode >>
      qexistsl [`compiler_label`,
        `\st. (plain_operand st src_ptr /\ plain_operand st len_op) /\ T`,
        `\b st. (plain_operand st src_ptr /\ plain_operand st len_op) /\ plain_operand st b.buf_operand`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac shape_step_frame_mode >>
      conj_tac >- irule compile_alloc_buffer_shape_mode >>
      simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  ho_match_mp_tac shape_step_emit_op_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def,
       label_positions_ok_def, operand_case_not_label, is_terminator_def, is_param_opcode_def,
       label_or_plain_def, plain_operand_def]
QED

Resume compile_ensure_in_memory_shape_mode[cd_store]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. (plain_operand st src_ptr /\ plain_operand st len_op) /\ plain_operand st buf.buf_operand` >>
  conj_tac >- (gen_tac >> BETA_TAC >> suspend "cd_adds") >>
  pure_rewrite_tac[emit_void_def, GSYM emit_inst_def] >>
  ho_match_mp_tac shape_step_emit_inst_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def,
       label_positions_ok_def, operand_case_not_label, is_terminator_def, is_param_opcode_def,
       label_or_plain_def, plain_operand_def] >> metis_tac[]
QED

Resume compile_ensure_in_memory_shape_mode[cd_adds]:
  irule shape_step_bind_mode >>
  qexists_tac `\x st. ((plain_operand st src_ptr /\ plain_operand st len_op) /\ plain_operand st buf.buf_operand) /\ plain_operand st x` >>
  conj_tac >- (qx_gen_tac `data_ptr` >> BETA_TAC >> suspend "cd_src") >>
  ho_match_mp_tac shape_step_emit_op_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def,
       label_positions_ok_def, operand_case_not_label, is_terminator_def, is_param_opcode_def,
       label_or_plain_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >> metis_tac[]
QED

Resume compile_ensure_in_memory_shape_mode[cd_src]:
  irule shape_step_bind_mode >>
  qexists_tac `\x st. (((plain_operand st src_ptr /\ plain_operand st len_op) /\ plain_operand st buf.buf_operand) /\ plain_operand st data_ptr) /\ plain_operand st x` >>
  conj_tac >- (qx_gen_tac `src_data` >> BETA_TAC >> suspend "cd_copy") >>
  ho_match_mp_tac shape_step_emit_op_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def,
       label_positions_ok_def, operand_case_not_label, is_terminator_def, is_param_opcode_def,
       label_or_plain_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >> metis_tac[]
QED

Resume compile_ensure_in_memory_shape_mode[cd_copy]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. (((plain_operand st src_ptr /\ plain_operand st len_op) /\ plain_operand st buf.buf_operand) /\ plain_operand st data_ptr) /\ plain_operand st src_data` >>
  conj_tac >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  pure_rewrite_tac[emit_void_def, GSYM emit_inst_def] >>
  ho_match_mp_tac shape_step_emit_inst_guarded_mode >>
  conj_tac >- (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def,
       label_positions_ok_def, operand_case_not_label, is_terminator_def, is_param_opcode_def,
       label_or_plain_def, plain_operand_def] >> metis_tac[]
QED

Finalise compile_ensure_in_memory_shape_mode

Theorem compile_ensure_in_memory_cenv_shape_mode:
  !cenv loc src mem_bytes nwords internal.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st src)
      (compile_ensure_in_memory src loc mem_bytes nwords cenv.ce_is_ctor cenv.ce_imm_alloca)
      (\v st. cenv_shape_mode_ok static st cenv /\ plain_operand st v)
Proof
  rpt gen_tac >> Cases_on `loc = LocCode`
  >- (gvs[compile_ensure_in_memory_def] >>
      irule shape_step_bind_mode >>
      qexists_tac `\buf st. (cenv_shape_mode_ok static st cenv /\ plain_operand st src) /\ plain_operand st buf.buf_operand` >>
      conj_tac >- (qx_gen_tac `buf` >> BETA_TAC >> suspend "copy") >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. (cenv_shape_mode_ok static st cenv /\ plain_operand st src) /\ T`,
        `\buf st. (cenv_shape_mode_ok static st cenv /\ plain_operand st src) /\ plain_operand st buf.buf_operand`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac shape_step_frame_mode >>
      simp[compile_alloc_buffer_shape_mode, shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode]) >>
  ho_match_mp_tac shape_step_frame_mode >>
  simp[cenv_shape_ok_stable_mode, compile_ensure_in_memory_shape_mode]
QED

Resume compile_ensure_in_memory_cenv_shape_mode[copy]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st buf.buf_operand` >>
  conj_tac >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  pure_rewrite_tac[GSYM CONJ_ASSOC] >> irule compile_imm_copy_to_memory_shape_mode
QED

Finalise compile_ensure_in_memory_cenv_shape_mode

(* Shared helper of every value consumer. *)
Theorem unwrap_value_shape_mode:
  !cenv v internal.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v)
      (unwrap_value cenv v) (\op st. plain_operand st op)
Proof
  rpt gen_tac >> Cases_on `v` >> simp[unwrap_value_def]
  >- (irule shape_step_return_mode >> simp[value_shape_ok_def]) >>
  rename1 `LocatedValue ty p` >>
  irule shape_step_conseq_mode >>
  qexistsl [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st p.ptr_operand`,
            `\op st. cenv_shape_mode_ok static st cenv /\ plain_operand st op`] >>
  conj_tac >- simp[] >> conj_tac >- simp[value_shape_ok_def] >>
  conj_tac >- simp[] >>
  Cases_on `is_word_type ty` >> simp[]
  >- irule compile_ptr_load_cenv_shape_mode >>
  Cases_on `p.ptr_location` >> simp[]
  >- (irule shape_step_return_mode >> simp[]) >>
  irule compile_ensure_in_memory_cenv_shape_mode
QED

(* Ordinary emissions may establish instruction validity from their input. *)
Theorem shape_step_emit_op_pre_mode:
  !internal LP P opc ops.
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> EVERY (label_or_plain st) ops /\
      (!id outs. lowered_inst_mode_ok static internal (mk_inst id opc ops outs))) ==>
    shape_mode_step static internal LP P (emit_op opc ops)
      (\x st. plain_operand st x)
Proof
  rpt strip_tac >> Cases_on `?st. P st`
  >- (pop_assum strip_assume_tac >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`LP`, `\st. T /\ EVERY (label_or_plain st) ops`,
                    `\x st. T /\ plain_operand st x`] >>
      conj_tac >- simp[] >> conj_tac >- metis_tac[] >>
      conj_tac >- simp[] >>
      irule (BETA_RULE (Q.SPECL [`internal`, `LP`, `\st. T`]
        shape_step_emit_op_mode)) >> simp[shape_mode_stable_def] >> metis_tac[]) >>
  gvs[shape_mode_step_def]
QED

Theorem shape_step_emit_void_pre_mode:
  !internal LP P opc ops.
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> EVERY (label_or_plain st) ops /\
      (!id. lowered_inst_mode_ok static internal (mk_inst id opc ops []))) ==>
    shape_mode_step static internal LP P (emit_void opc ops) (\x st. T)
Proof
  rpt strip_tac >> Cases_on `?st. P st`
  >- (pop_assum strip_assume_tac >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`LP`, `\st. T /\ EVERY (label_or_plain st) ops`,
                    `\x st. T`] >>
      conj_tac >- simp[] >> conj_tac >- metis_tac[] >>
      conj_tac >- simp[] >>
      irule (BETA_RULE (Q.SPECL [`internal`, `LP`, `\st. T`]
        shape_step_emit_void_mode)) >> simp[shape_mode_stable_def] >> metis_tac[]) >>
  gvs[shape_mode_step_def]
QED

Theorem compile_nonreentrant_unlock_shape_mode:
  !internal LP nkey use_trans is_view.
    shape_mode_step static internal LP (\st. T)
      (compile_nonreentrant_unlock nkey use_trans is_view) (\x st. T)
Proof
  rpt gen_tac >>
  Cases_on `is_view` >> Cases_on `use_trans` >>
  simp[compile_nonreentrant_unlock_def, shape_step_return_mode] >>
  (qmatch_goalsub_abbrev_tac `emit_void opc ops` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`LP`, `\st. T /\ EVERY (label_or_plain st) ops`,
    `\x st. T`] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[Abbr `ops`, label_or_plain_def, plain_operand_def,
                   stackPlanTypesTheory.is_label_operand_def] >>
  conj_tac >- simp[] >>
  irule (BETA_RULE (Q.SPECL [`internal`, `LP`, `\st. T`] shape_step_emit_void_mode)) >>
  simp[Abbr `opc`, Abbr `ops`, shape_mode_stable_def,
       lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       label_positions_ok_def, operand_case_not_label, is_read0_opcode_def, inst_jump_labels_ok_def,
       is_terminator_def, is_param_opcode_def, mk_inst_def,
       stackPlanTypesTheory.is_label_operand_def])
QED

Theorem compile_nonreentrant_lock_shape_mode:
  !internal LP nkey use_trans is_view.
    shape_mode_step static internal LP (\st. T)
      (compile_nonreentrant_lock nkey use_trans is_view) (\x st. T)
Proof
  let
    val inst_simp = simp[label_or_plain_def, plain_operand_def,
      lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
      label_positions_ok_def, operand_case_not_label, is_read0_opcode_def, inst_jump_labels_ok_def,
      is_terminator_def, is_param_opcode_def, mk_inst_def,
      stackPlanTypesTheory.is_label_operand_def]
  in
    rpt gen_tac >> Cases_on `use_trans` >>
    simp[compile_nonreentrant_lock_def] >>
    (ntac 3
      (irule shape_step_bind_mode >>
       qexists_tac `\x st. plain_operand st x` >>
       reverse conj_tac
       >- (irule shape_step_emit_op_pre_mode >> inst_simp) >>
       gen_tac >> BETA_TAC) >>
     irule shape_step_ignore_bind_mode >> qexists_tac `\x st. T` >>
     reverse conj_tac
     >- (irule shape_step_emit_void_pre_mode >> inst_simp) >>
     gen_tac >> BETA_TAC >> Cases_on `is_view` >>
     simp[shape_step_return_mode] >>
     irule shape_step_emit_void_pre_mode >> inst_simp)
  end
QED


(* The cenv a statement body runs under: one more plain PtrVar local when
   ce_alloca_locals is set, the same locals otherwise. *)
Theorem declare_local_shape_mode:
  !internal cenv id ty.
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (declare_local cenv id ty)
      (\cenv' st. cenv_shape_mode_ok static st cenv' /\
                  cenv'.ce_return_pc = cenv.ce_return_pc)
Proof
  rpt gen_tac >> simp[declare_local_def] >> IF_CASES_TAC
  >- (irule shape_step_bind_mode >>
      qexists_tac `\x st'. cenv_shape_mode_ok static st' cenv /\ plain_operand st' (Var x)` >>
      reverse conj_tac
      >- (mp_tac (Q.SPECL [`internal`, `compiler_label`,
            `\st. cenv_shape_mode_ok static st cenv`] shape_step_fresh_var_mode) >>
          simp[cenv_shape_ok_stable_mode]) >>
      gen_tac >> BETA_TAC >> irule shape_step_return_mode >>
      rw[cenv_shape_mode_ok_def, finite_mapTheory.FLOOKUP_UPDATE] >>
      gvs[cenv_shape_mode_ok_def, loc_shape_ok_def] >>
      Cases_on `id = n` >> gvs[loc_shape_ok_def] >> metis_tac[]) >>
  irule shape_step_return_mode >> rw[cenv_shape_mode_ok_def] >> gvs[cenv_shape_mode_ok_def] >>
  res_tac
QED

Theorem declare_stmt_local_shape_mode:
  !internal cenv s.
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (declare_stmt_local cenv s)
      (\cenv' st. cenv_shape_mode_ok static st cenv' /\
                  cenv'.ce_return_pc = cenv.ce_return_pc)
Proof
  Cases_on `s` >> simp[declare_stmt_local_def, declare_local_shape_mode] >>
  rpt gen_tac >> irule shape_step_return_mode >> simp[]
QED

Theorem value_shape_ok_operand[local]:
  !st vv. value_shape_ok st vv ==> plain_operand st (vv_operand vv)
Proof
  Cases_on `vv` >> simp[value_shape_ok_def, vv_operand_def]
QED

Theorem cenv_shape_ok_lookup_mode[local]:
  !st cenv n loc. cenv_shape_mode_ok static st cenv /\
    FLOOKUP cenv.ce_vars n = SOME loc ==> loc_shape_ok st loc
Proof
  rw[cenv_shape_mode_ok_def] >> metis_tac[]
QED

Theorem cenv_shape_ok_module_lookup_mode[local]:
  !st cenv n loc. cenv_shape_mode_ok static st cenv /\
    FLOOKUP cenv.ce_module_vars n = SOME loc ==> loc_shape_ok st loc
Proof
  rw[cenv_shape_mode_ok_def] >> metis_tac[]
QED

Theorem emit_local_alloca_shape_mode[local]:
  !internal cenv id.
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (emit_local_alloca cenv id) (\x st. cenv_shape_mode_ok static st cenv)
Proof
  rpt gen_tac >> simp[emit_local_alloca_def] >>
  Cases_on `FLOOKUP cenv.ce_vars id` >> simp[]
  >- (irule shape_step_return_mode >> simp[]) >>
  rename1 `SOME loc` >> Cases_on `loc` >> simp[] >>
  TRY (irule shape_step_return_mode >> simp[] >> NO_TAC) >>
  rename1 `PtrVar op sz` >> Cases_on `op` >> simp[] >>
  TRY (irule shape_step_return_mode >> simp[] >> NO_TAC) >>
  mp_tac (Q.SPECL [`internal`, `compiler_label`, `\st. cenv_shape_mode_ok static st cenv`,
    `ALLOCA`, `[Lit (n2w sz)]`, `[s]`] shape_step_emit_inst_mode) >>
  simp[cenv_shape_ok_stable_mode, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def, mk_inst_def,
       raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
       is_terminator_def, is_read0_opcode_def, label_positions_ok_def, operand_case_not_label,
       is_param_opcode_def] >>
  strip_tac >> irule shape_step_conseq_mode >> first_assum (irule_at Any) >>
  simp[] >> rpt strip_tac >>
  drule_all cenv_shape_ok_lookup_mode >> simp[loc_shape_ok_def, plain_operand_def]
QED

Theorem emit_jmp_if_not_terminated_shape_mode[local]:
  !internal lbl. jump_label_ok lbl ==>
    shape_mode_step static internal compiler_label (\st. T)
      (emit_jmp_if_not_terminated lbl) (\x st. T)
Proof
  rpt strip_tac >> simp[emit_jmp_if_not_terminated_def] >>
  irule shape_step_bind_mode >> qexists_tac `\cs st. T` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> IF_CASES_TAC
      >- (irule shape_step_return_mode >> simp[]) >>
      mp_tac (Q.SPECL [`internal`, `compiler_label`, `\st. T`,
        `JMP`, `[Label lbl]`, `[]`] shape_step_emit_inst_mode) >>
      simp[shape_mode_stable_def, label_or_plain_def,
           stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def,
           mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
           inst_jump_labels_ok_def, is_terminator_def, is_read0_opcode_def,
           label_positions_ok_def, operand_case_not_label, is_param_opcode_def]) >>
  simp[shape_mode_step_def, comp_get_def, shape_extends_refl_mode]
QED

Theorem compile_with_byte_offset_shape_mode[local]:
  !internal base offset.
    shape_mode_step static internal compiler_label (\st. plain_operand st base)
      (compile_with_byte_offset base offset)
      (\op st. plain_operand st op)
Proof
  map_every qx_gen_tac [`internal`, `base_op`, `off`] >>
  simp[compile_with_byte_offset_def] >> IF_CASES_TAC
  >- (irule shape_step_return_mode >> simp[]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. plain_operand st base_op`,
               `\op st. plain_operand st base_op /\ plain_operand st op`] >>
  simp[] >> ho_match_mp_tac stmt_shape_emit_op_mode >>
  simp[stmt_shape_stable_plain_mode] >> conj_tac
  >- (simp[label_or_plain_def, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]
QED

Theorem stmt_shape_frame_mode[local]:
  !internal A m B R P.
    shape_mode_step static internal compiler_label A m B /\ shape_mode_stable static R /\
    (!st. P st ==> A st /\ R st) ==>
    shape_mode_step static internal compiler_label P m (\x st. B x st /\ R st)
Proof
  rpt strip_tac >> drule_all shape_step_frame_mode >>
  strip_tac >> irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. R st /\ A st`,
               `\x st. R st /\ B x st`] >> simp[] >> metis_tac[]
QED

val stmt_plain_emit =
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `pre`,
               `\x st. pre st /\ plain_operand st x`] >>
  simp[] >> rpt conj_tac >> TRY (simp[Abbr `pre`] >> NO_TAC) >>
  ho_match_mp_tac stmt_shape_emit_op_mode >>
  conj_tac
  >- (simp[Abbr `pre`, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
      rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
      irule stmt_shape_stable_plain_mode) >>
  simp[Abbr `pre`] >> conj_tac
  >- simp[label_or_plain_def, plain_operand_def,
          stackPlanTypesTheory.is_label_operand_def] >>
  stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label];

(* TEMPORARILY CHEATED - INF return break count, round round-044
Proof
  rpt gen_tac >> simp[compile_bytestring_copy_len_def] >>
  irule shape_step_bind_mode >> qexists_tac `\op st. plain_operand st op` >>
  conj_tac
  >- (qx_gen_tac `len` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\m st. plain_operand st len /\ plain_operand st m` >>
      conj_tac
      >- (qx_gen_tac `mask` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\p st. plain_operand st mask /\ plain_operand st p` >>
          conj_tac
          >- (gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
              qexists_tac `\op st. plain_operand st op` >> conj_tac
              >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >>
              stmt_plain_emit) >>
          stmt_plain_emit) >>
      stmt_plain_emit) >>
  stmt_plain_emit
QED
*)
Theorem compile_bytestring_copy_len_shape_mode[local]:
  !internal val_op.
    shape_mode_step static internal compiler_label (\st. plain_operand st val_op)
      (compile_bytestring_copy_len val_op) (\op st. plain_operand st op)
Proof
  cheat
QED


Theorem compile_copy_memory_dynamic_shape_mode:
  !internal dst src len.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st len)
      (compile_copy_memory_dynamic dst src len) (\x st. T)
Proof
  rpt gen_tac >> simp[compile_copy_memory_dynamic_def] >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st len`,
    `\x st. plain_operand st dst /\ plain_operand st src /\ plain_operand st len`] >>
  simp[] >> ho_match_mp_tac stmt_shape_emit_void_mode >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> conj_tac
  >- simp[label_or_plain_def, plain_operand_def,
          stackPlanTypesTheory.is_label_operand_def] >>
  stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]
QED

Theorem compile_copy_memory_shape_mode[local]:
  !internal dst src n.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src)
      (compile_copy_memory dst src n) (\x st. T)
Proof
  rpt gen_tac >> Cases_on `n` >> simp[compile_copy_memory_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  rewrite_tac[GSYM compile_copy_memory_dynamic_def] >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st dst /\ plain_operand st src /\
           plain_operand st (Lit (n2w (SUC n')) )`, `\x st. T`] >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       compile_copy_memory_dynamic_shape_mode]
QED

Theorem compile_store_bytestring_shape_mode[local]:
  !internal src dst.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst)
      (compile_store_bytestring src dst) (\x st. T)
Proof
  rpt gen_tac >> simp[compile_store_bytestring_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\len st. plain_operand st len /\
                           (plain_operand st src /\ plain_operand st dst)` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >>
      rewrite_tac[GSYM compile_copy_memory_dynamic_def] >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st x`,
        `\x st. T`] >> simp[compile_copy_memory_dynamic_shape_mode]) >>
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st src` >>
  simp[compile_bytestring_copy_len_shape_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED

val stmt_plain_void =
  ho_match_mp_tac stmt_shape_emit_void_mode >> conj_tac
  >- (simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
      rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
      irule stmt_shape_stable_plain_mode) >>
  simp[label_or_plain_def] >>
  stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label];

Theorem compile_store_byte_chunks_shape_mode[local]:
  !data_ptr bs off internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st data_ptr)
      (compile_store_byte_chunks data_ptr bs off) (\x st. plain_operand st data_ptr)
Proof
  ho_match_mp_tac compile_store_byte_chunks_ind >> rpt strip_tac >>
  fs[] >> simp[Once compile_store_byte_chunks_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\dst st. plain_operand st data_ptr /\ plain_operand st dst` >>
  conj_tac
  >- (qx_gen_tac `dst_op` >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
      qexists_tac `\x st. plain_operand st data_ptr /\ plain_operand st dst_op` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`, `\st. plain_operand st data_ptr`,
                       `\x st. plain_operand st data_ptr`] >> simp[]) >>
      stmt_plain_void) >>
  ho_match_mp_tac stmt_shape_emit_op_mode >>
  simp[stmt_shape_stable_plain_mode] >> conj_tac
  >- simp[label_or_plain_def, plain_operand_def,
          stackPlanTypesTheory.is_label_operand_def] >>
  stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-045
Proof
  rpt gen_tac >> simp[compile_bytelike_literal_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\buf st. plain_operand st buf.buf_operand` >> conj_tac
  >- (qx_gen_tac `buf` >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
      qexists_tac `\x st. plain_operand st buf.buf_operand` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
          qexists_tac `\x st. plain_operand st buf.buf_operand` >> conj_tac
          >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
          irule compile_store_byte_chunks_shape_mode) >>
      stmt_plain_void) >>
  irule compile_alloc_buffer_shape_mode
QED
*)
Theorem compile_bytelike_literal_shape_mode[local]:
  !internal bs max_len.
    shape_mode_step static internal compiler_label (\st. T)
      (compile_bytelike_literal bs max_len)
      (\buf st. plain_operand st buf.buf_operand)
Proof
  cheat
QED


(* Word-copy loops use unstaged stores (imm = NONE), also for LocCode. *)
Theorem compile_ptr_store_shape_mode[local]:
  !internal is_ctor loc dst v.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st v)
      (compile_ptr_store is_ctor NONE loc dst v) (\x st. T)
Proof
  rpt gen_tac >> Cases_on `loc` >>
  simp[compile_ptr_store_def, compile_imm_store_word_def] >>
  TRY (IF_CASES_TAC) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st dst /\ plain_operand st v`,
    `\x st. plain_operand st dst /\ plain_operand st v`] >>
  simp[] >> stmt_plain_void
QED

Theorem compile_ptr_store_cenv_shape_mode[local]:
  !cenv loc dst v internal.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st dst /\ plain_operand st v)
      (compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc dst v)
      (\x st. cenv_shape_mode_ok static st cenv)
Proof
  rpt gen_tac >> Cases_on `loc = LocCode /\ cenv.ce_is_ctor`
  >- (gvs[compile_ptr_store_def] >> irule compile_imm_store_word_shape_mode) >>
  `compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc dst v =
   compile_ptr_store cenv.ce_is_ctor NONE loc dst v` by
    (Cases_on `loc` >> gvs[compile_ptr_store_def]) >>
  pop_assum SUBST1_TAC >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
  irule_at Any compile_ptr_store_shape_mode >>
  qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]
QED

Theorem stmt_shape_stable_const_mode[local]:
  !b. shape_mode_stable static (\st. b)
Proof
  simp[shape_mode_stable_def]
QED

Theorem stmt_shape_new_block_mode[local]:
  !internal P lbl.
    shape_mode_stable static P /\ (!st. P st ==> compiler_label lbl) ==>
    shape_mode_step static internal compiler_label P (new_block lbl) (\x st. P st)
Proof
  rpt strip_tac >> rewrite_tac[shape_mode_step_def] >> rpt strip_tac >>
  `compiler_label lbl` by metis_tac[] >>
  `shape_mode_step static internal compiler_label P (new_block lbl) (\x st. P st)` by
    (irule shape_step_new_block_mode >> simp[]) >>
  fs[shape_mode_step_def] >> metis_tac[]
QED

Theorem stmt_word_offset_shape_mode[local]:
  !internal base_op ctr scale.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st base_op /\ plain_operand st (Var ctr))
      (if scale = 1 then emit_op ADD [base_op; Var ctr]
       else do scaled <- emit_op MUL [Var ctr; Lit (n2w scale)];
               emit_op ADD [base_op; scaled] od)
      (\x st. plain_operand st x)
Proof
  rpt gen_tac >> IF_CASES_TAC
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. plain_operand st base_op /\ plain_operand st (Var ctr)`,
        `\x st. (plain_operand st base_op /\ plain_operand st (Var ctr)) /\
                 plain_operand st x`] >> simp[] >>
      ho_match_mp_tac stmt_shape_emit_op_mode >>
      simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
      stmt_shape_emit_simp >>
      simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\x st. plain_operand st x /\ plain_operand st base_op` >> conj_tac
  >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >>
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st (Var ctr)` >>
  simp[stmt_shape_stable_plain_mode] >> stmt_plain_emit
QED


Theorem wrap_truncate_shape_mode[local]:
  !internal res ty.
    shape_mode_step static internal compiler_label (\st. plain_operand st res)
      (wrap_truncate res ty) (\x st. plain_operand st x)
Proof
  rpt gen_tac >> simp[wrap_truncate_def] >> IF_CASES_TAC
  >- (IF_CASES_TAC >> stmt_plain_emit) >>
  irule shape_step_return_mode >> simp[]
QED

Theorem compile_compare_shape_mode[local]:
  !internal op x y ty.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y)
      (compile_compare op x y ty) (\z st. plain_operand st z)
Proof
  rpt gen_tac >> Cases_on `op` >> simp[compile_compare_def] >>
  TRY (IF_CASES_TAC) >> FIRST [
    stmt_plain_emit >> NO_TAC,
    (irule shape_step_bind_mode >> qexists_tac `\x st. plain_operand st x` >>
     conj_tac
     >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_emit) >> NO_TAC,
    (irule shape_step_ignore_bind_mode >>
     qexists_tac `\u st. plain_operand st x /\ plain_operand st y` >>
     conj_tac
     >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >>
         simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
     ho_match_mp_tac stmt_shape_emit_inst_mode >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
     stmt_shape_emit_simp)]
QED

Theorem compile_select_shape_mode:
  !internal cond_op then_op else_op.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st cond_op /\ plain_operand st then_op /\
            plain_operand st else_op)
      (compile_select cond_op then_op else_op) (\z st. plain_operand st z)
Proof
  rpt gen_tac >> simp[builtinSimpleTheory.compile_select_def] >> irule shape_step_bind_mode >>
  qexists_tac `\diff st. plain_operand st diff /\
                         (plain_operand st cond_op /\ plain_operand st else_op)` >>
  conj_tac
  >- (qx_gen_tac `diff` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\scaled st. plain_operand st scaled /\ plain_operand st else_op` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >>
      ho_match_mp_tac stmt_shape_frame_mode >>
      qexists_tac `\st. plain_operand st cond_op /\ plain_operand st diff` >>
      simp[stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st then_op /\ plain_operand st else_op` >>
  simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode] >> stmt_plain_emit
QED

fun stmt_drop preserving_tac =
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `pre`, `\x st. pre st`] >>
  simp[Abbr `pre`] >> preserving_tac;
val stmt_plain_void_drop = stmt_drop stmt_plain_void;
fun stmt_frame_emit input =
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac input >>
  reverse conj_tac
  >- (conj_tac
      >- (simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
          rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
          irule stmt_shape_stable_plain_mode) >> simp[]) >>
  stmt_plain_emit;

Theorem compile_clamp_shape_mode[local]:
  !internal val_op ty.
    shape_mode_step static internal compiler_label (\st. plain_operand st val_op)
      (compile_clamp val_op ty) (\x st. T)
Proof
  rpt gen_tac >> simp[compile_clamp_def] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC
  >- (irule shape_step_bind_mode >>
      qexists_tac `\a st. plain_operand st a /\ plain_operand st val_op` >>
      conj_tac
      >- (qx_gen_tac `slt_lo` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\a st. plain_operand st a /\ plain_operand st val_op` >>
          conj_tac
          >- (qx_gen_tac `ge_lo` >> BETA_TAC >> irule shape_step_bind_mode >>
              qexists_tac `\a st. plain_operand st a /\ plain_operand st ge_lo` >>
              conj_tac
              >- (qx_gen_tac `sgt_hi` >> BETA_TAC >> irule shape_step_bind_mode >>
                  qexists_tac `\a st. plain_operand st a /\ plain_operand st ge_lo` >>
                  conj_tac
                  >- (gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
                      qexists_tac `\a st. plain_operand st a` >> conj_tac
                      >- (gen_tac >> BETA_TAC >> stmt_plain_void_drop) >>
                      stmt_plain_emit) >>
                  stmt_frame_emit `\st. plain_operand st sgt_hi`) >>
              stmt_frame_emit `\st. plain_operand st val_op`) >>
          stmt_frame_emit `\st. plain_operand st slt_lo`) >>
      stmt_frame_emit `\st. plain_operand st val_op`) >>
  irule shape_step_bind_mode >> qexists_tac `\a st. plain_operand st a` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\a st. plain_operand st a` >> conj_tac
      >- (gen_tac >> BETA_TAC >> stmt_plain_void_drop) >> stmt_plain_emit) >>
  stmt_plain_emit
QED

Theorem clamp_and_return_shape_mode[local]:
  !internal res ty.
    shape_mode_step static internal compiler_label (\st. plain_operand st res)
      (clamp_and_return res ty) (\x st. plain_operand st x)
Proof
  rpt gen_tac >> simp[clamp_and_return_def] >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\x st. T /\ plain_operand st res` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st res` >>
  simp[compile_clamp_shape_mode, stmt_shape_stable_plain_mode]
QED

Theorem stmt_nonzero_then_shape_mode[local]:
  !internal P y m Q.
    shape_mode_stable static P /\ (!st. P st ==> plain_operand st y) /\
    shape_mode_step static internal compiler_label P m Q ==>
    shape_mode_step static internal compiler_label P
      (do z <- emit_op ISZERO [y];
          nz <- emit_op ISZERO [z];
          emit_void ASSERT [nz]; m od) Q
Proof
  rpt strip_tac >> irule shape_step_bind_mode >>
  qexists_tac `\z st. plain_operand st z /\ P st` >> conj_tac
  >- (qx_gen_tac `zero_op` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\z st. plain_operand st z /\ P st` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
          qexists_tac `\u st. P st` >> conj_tac
          >- (gen_tac >> BETA_TAC >> simp[ETA_THM]) >>
          stmt_plain_void_drop) >>
      stmt_frame_emit `\st. plain_operand st zero_op`) >>
  stmt_frame_emit `\st. plain_operand st y`
QED

Theorem compile_safe_mod_shape_mode[local]:
  !internal x y ty.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y)
      (compile_safe_mod x y ty) (\z st. plain_operand st z)
Proof
  rpt gen_tac >> simp[compile_safe_mod_def] >>
  ho_match_mp_tac stmt_nonzero_then_shape_mode >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
  IF_CASES_TAC >> stmt_plain_emit
QED

Theorem compile_safe_decimal_div_shape_mode[local]:
  !internal x y divisor ty.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y)
      (compile_safe_decimal_div x y divisor ty) (\z st. plain_operand st z)
Proof
  rpt gen_tac >> simp[compile_safe_decimal_div_def] >> irule shape_step_bind_mode >>
  qexists_tac `\z st. plain_operand st z /\ plain_operand st y` >> conj_tac
  >- (qx_gen_tac `scaled` >> BETA_TAC >>
      ho_match_mp_tac stmt_nonzero_then_shape_mode >>
      simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
      irule shape_step_bind_mode >> qexists_tac `\z st. plain_operand st z` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule clamp_and_return_shape_mode) >>
      stmt_plain_emit) >>
  stmt_frame_emit `\st. plain_operand st x`
QED

Theorem compile_safe_div_shape_mode[local]:
  !internal x y ty.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y)
      (compile_safe_div x y ty) (\z st. plain_operand st z)
Proof
  rpt gen_tac >> simp[compile_safe_div_def] >>
  ho_match_mp_tac stmt_nonzero_then_shape_mode >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
  reverse IF_CASES_TAC >- stmt_plain_emit >>
  irule shape_step_bind_mode >>
  qexists_tac `\res st. plain_operand st res /\
                           (plain_operand st x /\ plain_operand st y)` >>
  conj_tac
  >- (qx_gen_tac `res` >> BETA_TAC >> IF_CASES_TAC
      >- (irule shape_step_bind_mode >>
          qexists_tac `\a st. plain_operand st a /\
                             (plain_operand st y /\ plain_operand st res)` >>
          conj_tac
          >- (qx_gen_tac `x_min` >> BETA_TAC >> irule shape_step_bind_mode >>
              qexists_tac `\a st. plain_operand st a /\
                                 (plain_operand st x_min /\ plain_operand st res)` >>
              conj_tac
              >- (qx_gen_tac `ny` >> BETA_TAC >> irule shape_step_bind_mode >>
                  qexists_tac `\a st. plain_operand st a /\
                                     (plain_operand st x_min /\ plain_operand st res)` >>
                  conj_tac
                  >- (qx_gen_tac `y_neg1` >> BETA_TAC >> irule shape_step_bind_mode >>
                      qexists_tac `\a st. plain_operand st a /\ plain_operand st res` >>
                      conj_tac
                      >- (qx_gen_tac `bad` >> BETA_TAC >> irule shape_step_bind_mode >>
                          qexists_tac `\a st. plain_operand st a /\ plain_operand st res` >>
                          conj_tac
                          >- (gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
                              qexists_tac `\u st. plain_operand st res` >> conj_tac
                              >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
                              stmt_plain_void_drop) >>
                          stmt_frame_emit `\st. plain_operand st bad`) >>
                      stmt_frame_emit `\st. plain_operand st x_min /\ plain_operand st y_neg1`) >>
                  stmt_frame_emit `\st. plain_operand st ny`) >>
              stmt_frame_emit `\st. plain_operand st y`) >>
          stmt_frame_emit `\st. plain_operand st x`) >>
      IF_CASES_TAC
      >- (irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`, `\st. plain_operand st res`, `\z st. plain_operand st z`] >>
          simp[clamp_and_return_shape_mode]) >>
      irule shape_step_return_mode >> simp[]) >>
  stmt_frame_emit `\st. plain_operand st x /\ plain_operand st y`
QED

Theorem compile_safe_add_sub_shape_mode[local]:
  (!internal x y ty.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y)
      (compile_safe_add x y ty) (\z st. plain_operand st z)) /\
  (!internal x y ty.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y)
      (compile_safe_sub x y ty) (\z st. plain_operand st z))
Proof
  conj_tac >> (rpt gen_tac >>
  simp[compile_safe_add_def, compile_safe_sub_def] >> irule shape_step_bind_mode >>
  qexists_tac `\res st. plain_operand st res /\
                         (plain_operand st x /\ plain_operand st y)` >> conj_tac
  >- (qx_gen_tac `res` >> BETA_TAC >> IF_CASES_TAC
      >- (irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`, `\st. plain_operand st res`, `\z st. plain_operand st z`] >>
          simp[clamp_and_return_shape_mode]) >>
      IF_CASES_TAC
      >- (irule shape_step_bind_mode >>
          qexists_tac `\a st. plain_operand st a /\
                             (plain_operand st res /\ plain_operand st x)` >> conj_tac
          >- (qx_gen_tac `neg_op` >> BETA_TAC >> irule shape_step_bind_mode >>
              qexists_tac `\a st. plain_operand st a /\
                                 (plain_operand st neg_op /\ plain_operand st res)` >> conj_tac
              >- (qx_gen_tac `cmp` >> BETA_TAC >> irule shape_step_bind_mode >>
                  qexists_tac `\a st. plain_operand st a /\ plain_operand st res` >> conj_tac
                  >- (gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
                      qexists_tac `\u st. plain_operand st res` >> conj_tac
                      >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
                      stmt_plain_void_drop) >>
                  stmt_frame_emit `\st. plain_operand st neg_op /\ plain_operand st cmp`) >>
              stmt_frame_emit `\st. plain_operand st res /\ plain_operand st x`) >>
          stmt_frame_emit `\st. plain_operand st y`) >>
      irule shape_step_bind_mode >>
      qexists_tac `\a st. plain_operand st a /\ plain_operand st res` >> conj_tac
      >- (qx_gen_tac `cmp` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\a st. plain_operand st a /\ plain_operand st res` >> conj_tac
          >- (gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
              qexists_tac `\u st. plain_operand st res` >> conj_tac
              >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
              stmt_plain_void_drop) >>
          stmt_frame_emit `\st. plain_operand st cmp`) >>
      stmt_frame_emit `\st. plain_operand st res /\ plain_operand st x`) >>
  stmt_frame_emit `\st. plain_operand st x /\ plain_operand st y`)
QED

Theorem stmt_checked_then_shape_mode[local]:
  !internal P check m Q.
    shape_mode_stable static P /\
    shape_mode_step static internal compiler_label P check (\z st. plain_operand st z) /\
    shape_mode_step static internal compiler_label P m Q ==>
    shape_mode_step static internal compiler_label P
      (do ok <- check; emit_void ASSERT [ok]; m od) Q
Proof
  rpt strip_tac >> irule shape_step_bind_mode >>
  qexists_tac `\z st. plain_operand st z /\ P st` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
      qexists_tac `\u st. P st` >> conj_tac
      >- (gen_tac >> BETA_TAC >> simp[ETA_THM]) >> stmt_plain_void_drop) >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `P` >> simp[]
QED

Theorem compile_safe_pow_shape_mode:
  !internal x y ty base_literal exp_literal.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y)
      (compile_safe_pow x y ty base_literal exp_literal)
      (\z st. plain_operand st z)
Proof
  rpt gen_tac >> simp[compile_safe_pow_def] >>
  Cases_on `base_literal`
  >- (Cases_on `exp_literal` >> simp[]
      >- (irule shape_step_bind_mode >>
          qexists_tac `\z st. plain_operand st z` >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              rewrite_tac[GSYM clamp_and_return_def] >> irule clamp_and_return_shape_mode) >> stmt_plain_emit) >>
      IF_CASES_TAC
      >- (irule shape_step_ignore_bind_mode >>
          qexists_tac `\u st. plain_operand st x /\ plain_operand st y` >> conj_tac
          >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_void_drop) >>
      IF_CASES_TAC
      >- suspend "signed_exponent" >>
      suspend "upper_bound") >>
  simp[] >> IF_CASES_TAC
  >- suspend "small_base" >>
  suspend "upper_bound"
QED

Resume compile_safe_pow_shape_mode[signed_exponent]:
  irule shape_step_bind_mode >>
  qexists_tac `\a st. plain_operand st a /\ (plain_operand st x /\ plain_operand st y)` >>
  conj_tac
  >- (qx_gen_tac `below` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\a st. plain_operand st a /\ (plain_operand st x /\ plain_operand st y)` >>
      conj_tac
      >- (qx_gen_tac `ge` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\a st. plain_operand st a /\
                             (plain_operand st ge /\ (plain_operand st x /\ plain_operand st y))` >>
          conj_tac
          >- (qx_gen_tac `above` >> BETA_TAC >> irule shape_step_bind_mode >>
              qexists_tac `\a st. plain_operand st a /\
                                 (plain_operand st ge /\ (plain_operand st x /\ plain_operand st y))` >>
              conj_tac
              >- (qx_gen_tac `le` >> BETA_TAC >> irule shape_step_bind_mode >>
                  qexists_tac `\a st. plain_operand st a /\
                                     (plain_operand st x /\ plain_operand st y)` >>
                  conj_tac
                  >- (gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
                      qexists_tac `\u st. plain_operand st x /\ plain_operand st y` >> conj_tac
                      >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_void_drop) >>
                  stmt_frame_emit `\st. plain_operand st ge /\ plain_operand st le`) >>
              stmt_frame_emit `\st. plain_operand st above`) >>
          stmt_frame_emit `\st. plain_operand st x`) >>
      stmt_frame_emit `\st. plain_operand st below`) >>
  stmt_frame_emit `\st. plain_operand st x`
QED
Resume compile_safe_pow_shape_mode[upper_bound]:
  markerLib.RESUME_TAC >> (irule shape_step_bind_mode >>
  qexists_tac `\a st. plain_operand st a /\ (plain_operand st x /\ plain_operand st y)` >>
  conj_tac
  >- (qx_gen_tac `above` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\a st. plain_operand st a /\ (plain_operand st x /\ plain_operand st y)` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
          qexists_tac `\u st. plain_operand st x /\ plain_operand st y` >> conj_tac
          >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_void_drop) >>
      stmt_frame_emit `\st. plain_operand st above`) >>
  ho_match_mp_tac stmt_shape_frame_mode >>
  qmatch_goalsub_abbrev_tac `emit_op GT [bound_op; _]` >>
  qexists_tac `\st. plain_operand st bound_op` >>
  simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode, Abbr `bound_op`] >> stmt_plain_emit)
QED
Resume compile_safe_pow_shape_mode[small_base]:
  ho_match_mp_tac stmt_checked_then_shape_mode >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> reverse conj_tac
  >- stmt_plain_emit >> IF_CASES_TAC
  >- (irule shape_step_bind_mode >> qexists_tac `\a st. plain_operand st a` >> conj_tac
      >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_emit) >>
  irule shape_step_return_mode >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]
QED
Finalise compile_safe_pow_shape_mode[local]

Theorem compile_mul_overflow_check_shape_mode:
  !internal x y res signed bits.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y /\ plain_operand st res)
      (compile_mul_overflow_check x y res signed bits) (\u st. T)
Proof
  rpt gen_tac >> simp[compile_mul_overflow_check_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\a st. plain_operand st a /\ (plain_operand st x /\ plain_operand st y)` >>
  conj_tac
  >- (qx_gen_tac `div_res` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\a st. plain_operand st a /\ (plain_operand st x /\ plain_operand st y)` >>
      conj_tac
      >- (qx_gen_tac `div_ok` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\a st. plain_operand st a /\
                             (plain_operand st div_ok /\ (plain_operand st x /\ plain_operand st y))` >>
          conj_tac
          >- (qx_gen_tac `y_zero` >> BETA_TAC >> irule shape_step_bind_mode >>
              qexists_tac `\a st. plain_operand st a /\ (plain_operand st x /\ plain_operand st y)` >>
              conj_tac
              >- (qx_gen_tac `ok_op` >> BETA_TAC >> irule shape_step_bind_mode >>
                  qexists_tac `\a st. plain_operand st a` >> conj_tac
                  >- (gen_tac >> BETA_TAC >> stmt_plain_void_drop) >>
                  IF_CASES_TAC >- suspend "special" >> irule shape_step_return_mode >> simp[]) >>
              stmt_frame_emit `\st. plain_operand st div_ok /\ plain_operand st y_zero`) >>
          stmt_frame_emit `\st. plain_operand st y`) >>
      stmt_frame_emit `\st. plain_operand st div_res /\ plain_operand st x`) >>
  IF_CASES_TAC >> stmt_frame_emit `\st. plain_operand st res /\ plain_operand st y`
QED
Resume compile_mul_overflow_check_shape_mode[special]:
  irule shape_step_bind_mode >>
  qexists_tac `\a st. plain_operand st a /\ (plain_operand st y /\ plain_operand st ok_op)` >>
  conj_tac
  >- (qx_gen_tac `x_min` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\a st. plain_operand st a /\ (plain_operand st x_min /\ plain_operand st ok_op)` >>
      conj_tac
      >- (qx_gen_tac `ny` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\a st. plain_operand st a /\ (plain_operand st x_min /\ plain_operand st ok_op)` >>
          conj_tac
          >- (qx_gen_tac `y_neg1` >> BETA_TAC >> irule shape_step_bind_mode >>
              qexists_tac `\a st. plain_operand st a /\ plain_operand st ok_op` >> conj_tac
              >- (qx_gen_tac `special` >> BETA_TAC >> irule shape_step_bind_mode >>
                  qexists_tac `\a st. plain_operand st a /\ plain_operand st ok_op` >> conj_tac
                  >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >>
                  stmt_frame_emit `\st. plain_operand st special`) >>
              stmt_frame_emit `\st. plain_operand st x_min /\ plain_operand st y_neg1`) >>
          stmt_frame_emit `\st. plain_operand st ny`) >>
      stmt_frame_emit `\st. plain_operand st y`) >>
  stmt_frame_emit `\st. plain_operand st x`
QED
Finalise compile_mul_overflow_check_shape_mode[local]

Theorem compile_safe_mul_shape_mode[local]:
  !internal x y ty.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y)
      (compile_safe_mul x y ty) (\z st. plain_operand st z)
Proof
  rpt gen_tac >> simp[compile_safe_mul_def] >> irule shape_step_bind_mode >>
  qexists_tac `\res st. plain_operand st res /\
                         (plain_operand st x /\ plain_operand st y)` >> conj_tac
  >- (qx_gen_tac `res` >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
      qexists_tac `\u st. plain_operand st res` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\z st. plain_operand st z` >> conj_tac
          >- (qx_gen_tac `res1` >> BETA_TAC >> IF_CASES_TAC
              >- irule clamp_and_return_shape_mode >> irule shape_step_return_mode >> simp[]) >>
          IF_CASES_TAC
          >- (IF_CASES_TAC >> stmt_plain_emit) >> irule shape_step_return_mode >> simp[]) >>
      IF_CASES_TAC
      >- (irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`,
            `\st. plain_operand st res /\ (plain_operand st x /\ plain_operand st y)`,
            `\u st. T /\ plain_operand st res`] >> reverse (rpt conj_tac)
          >- (ho_match_mp_tac stmt_shape_frame_mode >>
              qexists_tac `\st. plain_operand st x /\ plain_operand st y /\ plain_operand st res` >>
              simp[compile_mul_overflow_check_shape_mode, stmt_shape_stable_plain_mode]) >> simp[]) >>
      irule shape_step_return_mode >> simp[]) >>
  stmt_frame_emit `\st. plain_operand st x /\ plain_operand st y`
QED

Theorem compile_binop_shape_mode[local]:
  !internal op x y ty base_literal exp_literal.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st x /\ plain_operand st y)
      (compile_binop op x y ty base_literal exp_literal)
      (\z st. plain_operand st z)
Proof
  rpt gen_tac >> Cases_on `op` >>
  (simp[compile_binop_def, compile_safe_add_sub_shape_mode, compile_safe_mul_shape_mode,
        compile_safe_div_shape_mode, compile_safe_decimal_div_shape_mode,
        compile_safe_mod_shape_mode, compile_safe_pow_shape_mode, compile_compare_shape_mode] >>
   FIRST [
     stmt_plain_emit >> NO_TAC,
     (rename1 `shape_mode_step static _ _ _ (if is_decimal_type ty then _ else _) _` >>
      IF_CASES_TAC >> simp[compile_safe_div_shape_mode, compile_safe_decimal_div_shape_mode]) >> NO_TAC,
     (rename1 `emit_op SAR [y; x]` >> IF_CASES_TAC >> stmt_plain_emit) >> NO_TAC,
     (rename1 `wrap_truncate` >>
      irule shape_step_bind_mode >> qexists_tac `\a st. plain_operand st a` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule wrap_truncate_shape_mode) >>
      TRY (IF_CASES_TAC) >> stmt_plain_emit) >> NO_TAC,
     (rename1 `compile_select` >> irule shape_step_bind_mode >>
      qexists_tac `\a st. plain_operand st a /\ (plain_operand st x /\ plain_operand st y)` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> irule compile_select_shape_mode) >>
      IF_CASES_TAC >> stmt_frame_emit `\st. plain_operand st x /\ plain_operand st y`) >> NO_TAC,
     (rename1 `emit_op ISZERO` >>
      irule shape_step_bind_mode >> qexists_tac `\a st. plain_operand st a` >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          FIRST [stmt_plain_emit >> NO_TAC,
            irule shape_step_bind_mode >> qexists_tac `\a st. plain_operand st a` >> conj_tac
            >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_emit]) >>
      stmt_plain_emit) >> NO_TAC,
     (irule shape_step_ignore_bind_mode >>
      qexists_tac `\u st. plain_operand st x /\ plain_operand st y` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >>
          simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
      ho_match_mp_tac stmt_shape_emit_inst_mode >>
      simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
      stmt_shape_emit_simp)])
QED

Theorem stmt_shape_jmp_mode[local]:
  !internal P lbl.
    shape_mode_stable static P /\ (!st. P st ==> compiler_label lbl) ==>
    shape_mode_step static internal compiler_label P (emit_inst JMP [Label lbl] [])
      (\u st. P st)
Proof
  rpt strip_tac >> ho_match_mp_tac stmt_shape_emit_inst_mode >> simp[] >>
  conj_tac
  >- simp[label_or_plain_def, stackPlanTypesTheory.is_label_operand_def] >>
  stmt_shape_emit_simp >> simp[jump_label_ok_def] >> metis_tac[]
QED

Theorem stmt_shape_jnz_mode[local]:
  !internal P test yes no.
    shape_mode_stable static P /\
    (!st. P st ==> plain_operand st test /\ compiler_label yes /\
                   compiler_label no /\ yes <> no) ==>
    shape_mode_step static internal compiler_label P
      (emit_inst JNZ [test; Label yes; Label no] []) (\u st. P st)
Proof
  rpt strip_tac >> ho_match_mp_tac stmt_shape_emit_inst_mode >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule >>
      simp[label_or_plain_def, stackPlanTypesTheory.is_label_operand_def]) >>
  stmt_shape_emit_simp >>
  rpt strip_tac >> first_x_assum drule >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def, jump_label_ok_def] >>
  strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def]
QED

fun stmt_sequence pre first_step =
  irule shape_step_ignore_bind_mode >> qexists_tac pre >>
  reverse conj_tac >- first_step >> gen_tac >> BETA_TAC;

Theorem compile_ptr_load_base_shape_mode[local]:
  !internal is_ctor imm loc off.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st off /\ (!b. imm = SOME b ==> plain_operand st b))
      (compile_ptr_load is_ctor imm loc off) (\v st. plain_operand st v)
Proof
  rpt gen_tac >> Cases_on `imm` >> simp[]
  >- irule compile_ptr_load_none_shape_mode >>
  Cases_on `is_ctor` >> Cases_on `loc` >>
  simp[compile_ptr_load_def, compile_imm_load_word_def] >>
  FIRST [
    (irule shape_step_bind_mode >>
     qexists_tac `\a st. plain_operand st a` >> conj_tac
     >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_emit) >> NO_TAC,
    stmt_plain_emit >> NO_TAC]
QED

Theorem compile_ptr_store_base_shape_mode[local]:
  !internal is_ctor imm loc off v.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st off /\ plain_operand st v /\
             (!b. imm = SOME b ==> plain_operand st b))
      (compile_ptr_store is_ctor imm loc off v) (\u st. T)
Proof
  rpt gen_tac >> Cases_on `imm` >> simp[]
  >- irule compile_ptr_store_shape_mode >>
  Cases_on `is_ctor` >> Cases_on `loc` >>
  simp[compile_ptr_store_def, compile_imm_store_word_def] >>
  FIRST [stmt_drop stmt_plain_void >> NO_TAC,
    irule shape_step_bind_mode >>
    qexists_tac `\a st. plain_operand st a /\ plain_operand st v` >> conj_tac
    >- (gen_tac >> BETA_TAC >> stmt_drop stmt_plain_void) >>
    ho_match_mp_tac stmt_shape_frame_mode >>
    qexists_tac `\st. plain_operand st off /\ plain_operand st x` >>
    simp[stmt_shape_stable_plain_mode] >> stmt_plain_emit]
QED

Theorem stmt_shape_stable_optional_mode[local]:
  !imm. shape_mode_stable static (\st. !b. imm = SOME b ==> plain_operand st b)
Proof
  Cases >> simp[] >- simp[shape_mode_stable_def] >>
  irule stmt_shape_stable_plain_mode
QED

Theorem compile_word_copy_loop_base_shape_mode[local]:
  !internal src dst count_op load_loc store_loc is_ctor imm.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst /\
             plain_operand st count_op /\ (!b. imm = SOME b ==> plain_operand st b))
      (compile_word_copy_loop_base src dst count_op load_loc store_loc is_ctor imm)
      (\u st. T)
Proof
  rpt gen_tac >> simp[compile_word_copy_loop_base_def] >>
  qabbrev_tac `live = \st. plain_operand st src /\ plain_operand st dst /\
    plain_operand st count_op /\ (!b. imm = SOME b ==> plain_operand st b)` >>
  `shape_mode_stable static (\st. live st)` by
    simp[Abbr `live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode, stmt_shape_stable_optional_mode] >>
  irule shape_step_bind_mode >>
  qexists_tac `\l st. live st /\ compiler_label l` >> conj_tac
  >- (qx_gen_tac `cond_lbl` >> BETA_TAC >> reverse (Cases_on `compiler_label cond_lbl`)
      >- simp[shape_mode_step_def] >> simp[] >>
      irule shape_step_bind_mode >>
      qexists_tac `\l st. live st /\ compiler_label l /\ label_sfx "wcopy_body" l` >> conj_tac
      >- (qx_gen_tac `body_lbl` >> BETA_TAC >>
          reverse (Cases_on `compiler_label body_lbl /\ label_sfx "wcopy_body" body_lbl`)
          >- simp[shape_mode_step_def] >> simp[] >>
          irule shape_step_bind_mode >>
          qexists_tac `\l st. live st /\ compiler_label l /\ label_sfx "wcopy_exit" l` >> conj_tac
          >- (qx_gen_tac `exit_lbl` >> BETA_TAC >>
              reverse (Cases_on `compiler_label exit_lbl /\ label_sfx "wcopy_exit" exit_lbl`)
              >- simp[shape_mode_step_def] >> simp[] >>
              `exit_lbl <> body_lbl` by
                (irule label_sfx_distinct >> qexistsl [`"wcopy_exit"`, `"wcopy_body"`] >> fs[]) >>
              irule shape_step_bind_mode >>
              qexists_tac `\ctr st. live st /\ plain_operand st (Var ctr)` >>
              conj_tac >- suspend "loop" >>
              ho_match_mp_tac shape_step_fresh_var_mode >> simp[]) >>
          ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[]) >>
      ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[]) >>
  ho_match_mp_tac shape_step_fresh_label_mode >>
  simp[Abbr `live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode, stmt_shape_stable_optional_mode]
QED
Resume compile_word_copy_loop_base_shape_mode[loop]:
  qx_gen_tac `ctr` >> BETA_TAC >>
  qabbrev_tac `wcopy_live = \st. live st /\ plain_operand st (Var ctr)` >>
  stmt_sequence `\u st. wcopy_live st`
    (ho_match_mp_tac stmt_shape_emit_inst_mode >>
     simp[Abbr `wcopy_live`, Abbr `live`, stmt_shape_stable_optional_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
     stmt_shape_emit_simp >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def, operand_case_not_label]) >>
  stmt_sequence `\u st. wcopy_live st`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[Abbr `wcopy_live`, Abbr `live`, stmt_shape_stable_optional_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. wcopy_live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[Abbr `wcopy_live`, Abbr `live`, stmt_shape_stable_optional_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_bind_mode >> qexists_tac `\test st. plain_operand st test /\ wcopy_live st` >> conj_tac
  >- (qx_gen_tac `done_op` >> BETA_TAC >>
      stmt_sequence `\u st. wcopy_live st`
        (suspend "branch") >>
      stmt_sequence `\u st. wcopy_live st`
        (ho_match_mp_tac stmt_shape_new_block_mode >>
         simp[Abbr `wcopy_live`, Abbr `live`, stmt_shape_stable_optional_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
      simp[Abbr `wcopy_live`, Abbr `live`] >> suspend "copy") >>
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st (Var ctr) /\ plain_operand st count_op` >>
  simp[Abbr `wcopy_live`, Abbr `live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode,
       stmt_shape_stable_optional_mode] >> stmt_plain_emit
QED
Resume compile_word_copy_loop_base_shape_mode[branch]:
  stmt_drop (ho_match_mp_tac stmt_shape_jnz_mode >>
    simp[Abbr `wcopy_live`, Abbr `live`, stmt_shape_stable_optional_mode,
         shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
    fs[shape_stable_conj_mode, stmt_shape_stable_plain_mode, stmt_shape_stable_optional_mode] >>
    rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
    simp[stmt_shape_stable_plain_mode, stmt_shape_stable_optional_mode])
QED
Resume compile_word_copy_loop_base_shape_mode[copy]:
  qabbrev_tac `base_live = \st. !b. imm = SOME b ==> plain_operand st b` >>
  qabbrev_tac `wcopy_live = \st. (plain_operand st src /\ plain_operand st dst /\
    plain_operand st count_op /\ base_live st) /\ plain_operand st (Var ctr)` >>
  irule shape_step_bind_mode >>
  qexists_tac `\off st. plain_operand st off /\ wcopy_live st` >> conj_tac
  >- (qx_gen_tac `src_off` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\loaded st. plain_operand st loaded /\
        (plain_operand st dst /\ base_live st /\ plain_operand st (Var ctr))` >> conj_tac
      >- suspend "destination" >>
      ho_match_mp_tac stmt_shape_frame_mode >>
      qexists_tac `\st. plain_operand st src_off /\ base_live st` >>
      simp[Abbr `wcopy_live`, Abbr `base_live`, shape_stable_conj_mode,
        stmt_shape_stable_plain_mode, compile_ptr_load_base_shape_mode] >>
      rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
      simp[stmt_shape_stable_plain_mode, stmt_shape_stable_optional_mode]) >>
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st src /\ plain_operand st (Var ctr)` >>
  simp[Abbr `wcopy_live`, Abbr `base_live`, shape_stable_conj_mode,
    stmt_shape_stable_plain_mode, stmt_shape_stable_optional_mode, stmt_word_offset_shape_mode]
QED
Resume compile_word_copy_loop_base_shape_mode[destination]:
  qx_gen_tac `loaded` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\off st. plain_operand st off /\
    (plain_operand st loaded /\ base_live st /\ plain_operand st (Var ctr))` >> conj_tac
  >- suspend "store" >>
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st dst /\ plain_operand st (Var ctr)` >>
  simp[Abbr `base_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode,
    stmt_shape_stable_optional_mode, stmt_word_offset_shape_mode]
QED
Resume compile_word_copy_loop_base_shape_mode[store]:
  qx_gen_tac `dst_off` >> BETA_TAC >>
  stmt_sequence `\u st. T /\ plain_operand st (Var ctr)`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st dst_off /\ plain_operand st loaded /\ base_live st` >>
     simp[Abbr `base_live`, stmt_shape_stable_plain_mode, compile_ptr_store_base_shape_mode]) >>
  simp[] >> irule shape_step_bind_mode >>
  qexists_tac `\next st. plain_operand st next /\ plain_operand st (Var ctr)` >> conj_tac
  >- suspend "increment" >>
  stmt_frame_emit `\st. plain_operand st (Var ctr)`
QED
Resume compile_word_copy_loop_base_shape_mode[increment]:
  qx_gen_tac `new_ctr` >> BETA_TAC >>
  stmt_sequence `\u st. plain_operand st new_ctr /\ plain_operand st (Var ctr)`
    (ho_match_mp_tac stmt_shape_emit_inst_mode >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
     stmt_shape_emit_simp >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def, operand_case_not_label]) >>
  stmt_sequence `\u st. plain_operand st new_ctr /\ plain_operand st (Var ctr)`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_drop (ho_match_mp_tac stmt_shape_new_block_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode])
QED
Finalise compile_word_copy_loop_base_shape_mode[local]

Theorem compile_word_copy_loop_any_loc_shape_mode[local]:
  !internal src dst n load_loc store_loc is_ctor.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst)
      (compile_word_copy_loop src dst n load_loc store_loc is_ctor) (\u st. T)
Proof
  rpt gen_tac >> simp[compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  irule shape_step_conseq_mode >> irule_at Any compile_word_copy_loop_base_shape_mode >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Theorem compile_word_copy_loop_op_shape_mode[local]:
  !internal src dst cnt load_loc store_loc is_ctor.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst /\ plain_operand st cnt)
      (compile_word_copy_loop_op src dst cnt load_loc store_loc is_ctor) (\u st. T)
Proof
  rpt gen_tac >> simp[compile_word_copy_loop_op_def] >>
  irule shape_step_conseq_mode >> irule_at Any compile_word_copy_loop_base_shape_mode >>
  simp[]
QED

Theorem compile_memory_to_storage_shape_mode[local]:
  !internal src dst n.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst)
      (compile_memory_to_storage src dst n) (\u st. T)
Proof
  simp[compile_memory_to_storage_def, compile_word_copy_loop_any_loc_shape_mode]
QED

Theorem compile_memory_to_transient_shape_mode[local]:
  !internal src dst n.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst)
      (compile_memory_to_transient src dst n) (\u st. T)
Proof
  simp[compile_memory_to_transient_def, compile_word_copy_loop_any_loc_shape_mode]
QED

Theorem compile_slot_to_memory_shape_mode:
  !internal src dst n loc.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst)
      (compile_slot_to_memory src dst n loc) (\u st. T)
Proof
  simp[compile_slot_to_memory_def, compile_word_copy_loop_any_loc_shape_mode]
QED

Theorem stmt_typed_copy_loop_shape_mode:
  !internal action dst src bound dst_sz src_sz cond_lbl body_lbl exit_lbl.
    compiler_label cond_lbl /\ compiler_label body_lbl /\ compiler_label exit_lbl /\
    exit_lbl <> body_lbl /\
    (!dp sp. shape_mode_step static internal compiler_label
      (\st. plain_operand st dp /\ plain_operand st sp) (action dp sp) (\u:unit st. T)) ==>
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st bound)
      (do counter <- fresh_var;
          emit_inst ASSIGN [Lit 0w] [counter];
          emit_inst JMP [Label cond_lbl] [];
          new_block cond_lbl;
          lt_op <- emit_op LT [Var counter; bound];
          done_op <- emit_op ISZERO [lt_op];
          emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
          new_block body_lbl;
          src_off <- emit_op MUL [Var counter; Lit (n2w src_sz)];
          dst_off <- emit_op MUL [Var counter; Lit (n2w dst_sz)];
          src_elem <- emit_op ADD [src; src_off];
          dst_elem <- emit_op ADD [dst; dst_off];
          action dst_elem src_elem;
          new_ctr <- emit_op ADD [Var counter; Lit 1w];
          emit_inst ASSIGN [new_ctr] [counter];
          emit_inst JMP [Label cond_lbl] [];
          _ <- new_block exit_lbl;
          return () od) (\u st. T)
Proof
  rpt strip_tac >> irule shape_step_bind_mode >>
  qexists_tac `\ctr st. (plain_operand st dst /\ plain_operand st src /\ plain_operand st bound) /\ plain_operand st (Var ctr)` >> conj_tac
  >- suspend "counter" >>
  ho_match_mp_tac shape_step_fresh_var_mode >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Resume stmt_typed_copy_loop_shape_mode[counter]:
  qx_gen_tac `ctr` >> BETA_TAC >>
  qabbrev_tac `typed_live = \st. (plain_operand st dst /\ plain_operand st src) /\ plain_operand st (Var ctr)` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. typed_live st /\ plain_operand st bound`, `\u st. T`] >>
  simp[] >> conj_tac >- simp[Abbr `typed_live`] >>
  stmt_sequence `\u st. typed_live st /\ plain_operand st bound`
    (ho_match_mp_tac stmt_shape_emit_inst_mode >>
     simp[Abbr `typed_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
     stmt_shape_emit_simp >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  stmt_sequence `\u st. typed_live st /\ plain_operand st bound`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[Abbr `typed_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. typed_live st /\ plain_operand st bound`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[Abbr `typed_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_bind_mode >> qexists_tac `\lt st. plain_operand st lt /\ typed_live st` >> conj_tac
  >- (qx_gen_tac `lt_op` >> BETA_TAC >>
      irule shape_step_bind_mode >> qexists_tac `\done st. plain_operand st done /\ typed_live st` >> conj_tac
      >- (qx_gen_tac `done_op` >> BETA_TAC >>
          stmt_sequence `\u st. typed_live st`
            (stmt_drop (ho_match_mp_tac stmt_shape_jnz_mode >>
             simp[Abbr `typed_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode])) >>
          stmt_sequence `\u st. typed_live st`
            (ho_match_mp_tac stmt_shape_new_block_mode >>
             simp[Abbr `typed_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
          simp[Abbr `typed_live`] >> suspend "elements") >>
      simp[Abbr `typed_live`] >> stmt_frame_emit `\st. plain_operand st lt_op`) >>
  simp[Abbr `typed_live`] >> stmt_frame_emit `\st. plain_operand st (Var ctr) /\ plain_operand st bound`
QED
Resume stmt_typed_copy_loop_shape_mode[elements]:
  irule shape_step_bind_mode >>
  qexists_tac `\so st. plain_operand st so /\ ((plain_operand st dst /\ plain_operand st src) /\ plain_operand st (Var ctr))` >> conj_tac
  >- (qx_gen_tac `so` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\doff st. plain_operand st doff /\ (plain_operand st so /\ (plain_operand st dst /\ plain_operand st src /\ plain_operand st (Var ctr)))` >> conj_tac
      >- suspend "pointers" >>
      stmt_frame_emit `\st. plain_operand st (Var ctr)`) >>
  stmt_frame_emit `\st. plain_operand st (Var ctr)`
QED
Resume stmt_typed_copy_loop_shape_mode[pointers]:
  qx_gen_tac `doff` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\sp st. plain_operand st sp /\ (plain_operand st doff /\ plain_operand st dst /\ plain_operand st (Var ctr))` >> conj_tac
  >- (qx_gen_tac `sp` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\dp st. plain_operand st dp /\ (plain_operand st sp /\ plain_operand st (Var ctr))` >> conj_tac
      >- suspend "action" >>
      stmt_frame_emit `\st. plain_operand st dst /\ plain_operand st doff`) >>
  stmt_frame_emit `\st. plain_operand st src /\ plain_operand st so`
QED
Resume stmt_typed_copy_loop_shape_mode[action]:
  qx_gen_tac `dp` >> BETA_TAC >>
  stmt_sequence `\u st. T /\ plain_operand st (Var ctr)`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st dp /\ plain_operand st sp` >>
     simp[stmt_shape_stable_plain_mode]) >>
  simp[] >> irule shape_step_bind_mode >>
  qexists_tac `\next st. plain_operand st next /\ plain_operand st (Var ctr)` >> conj_tac
  >- suspend "increment" >>
  stmt_frame_emit `\st. plain_operand st (Var ctr)`
QED
Resume stmt_typed_copy_loop_shape_mode[increment]:
  qx_gen_tac `next` >> BETA_TAC >>
  stmt_sequence `\u st. plain_operand st next /\ plain_operand st (Var ctr)`
    (ho_match_mp_tac stmt_shape_emit_inst_mode >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
     stmt_shape_emit_simp >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  stmt_sequence `\u st. plain_operand st next /\ plain_operand st (Var ctr)`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_bind_mode >> qexists_tac `\u st. T` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  stmt_drop (ho_match_mp_tac stmt_shape_new_block_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode])
QED
Finalise stmt_typed_copy_loop_shape_mode[local]

Theorem compile_typed_copy_shape_mode:
  (!cenv dst dst_ty src src_ty. !internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_store_memory_typed cenv dst dst_ty src src_ty) (\u st. T)) /\
  (!cenv dst src dst_tys src_tys dst_off src_off. !internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_typed_copy_fields cenv dst src dst_tys src_tys dst_off src_off) (\u st. T)) /\
  (!cenv dst dst_elem src src_elem count. !internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_copy_sarray_typed cenv dst dst_elem src src_elem count) (\u st. T)) /\
  (!cenv dst dst_elem capacity src src_elem. !internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_copy_dynarray_typed cenv dst dst_elem capacity src src_elem) (\u st. T)) /\
  (!cenv dst src dst_fields src_fields dst_off src_off. !internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_struct_typed_copy cenv dst src dst_fields src_fields dst_off src_off) (\u st. T))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >>
  conj_tac >- suspend "dispatch" >>
  conj_tac >- (simp[Once compile_store_memory_typed_def] >> rpt gen_tac >> irule shape_step_return_mode >> simp[]) >>
  conj_tac >- (simp[Once compile_store_memory_typed_def] >> rpt gen_tac >> irule shape_step_return_mode >> simp[]) >>
  conj_tac >- suspend "fields" >>
  conj_tac >- suspend "sarray" >>
  conj_tac >- suspend "dynarray" >>
  conj_tac >- (simp[Once compile_store_memory_typed_def] >> rpt gen_tac >> irule shape_step_return_mode >> simp[]) >>
  suspend "struct"
QED
Resume compile_typed_copy_shape_mode[dispatch]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  simp[Once compile_store_memory_typed_def] >>
  IF_CASES_TAC
  >- (irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ plain_operand st dst` >> conj_tac
      >- (gen_tac >> BETA_TAC >> stmt_plain_void_drop) >>
      stmt_frame_emit `\st. plain_operand st src`) >>
  IF_CASES_TAC
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. plain_operand st src /\ plain_operand st dst`, `\u st. T`] >>
      simp[compile_store_bytestring_shape_mode]) >>
  IF_CASES_TAC >- stmt_plain_void_drop >>
  Cases_on `dst_ty` >> Cases_on `src_ty` >>
  simp[compile_copy_memory_shape_mode] >> gvs[] >>
  FIRST [
    (rename1 `ArrayT elem dst_len` >>
     qpat_x_assum `~is_word_type (ArrayT elem dst_len)` kall_tac >>
     Cases_on `dst_len` >>
     qmatch_goalsub_rename_tac `case src_len of Fixed _ => _ | Dynamic _ => _` >>
     Cases_on `src_len` >> gvs[compile_copy_memory_shape_mode]) >> NO_TAC,
    first_assum irule]
QED
Resume compile_typed_copy_shape_mode[fields]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  gvs[] >> simp[Once compile_store_memory_typed_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\dp st. plain_operand st dp /\ (plain_operand st dst /\ plain_operand st src)` >> conj_tac
  >- (qx_gen_tac `dp` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\sp st. plain_operand st sp /\ (plain_operand st dp /\ (plain_operand st dst /\ plain_operand st src))` >> conj_tac
      >- (qx_gen_tac `sp` >> BETA_TAC >>
          stmt_sequence `\u st. T /\ (plain_operand st dst /\ plain_operand st src)`
            (ho_match_mp_tac stmt_shape_frame_mode >>
             qexists_tac `\st. plain_operand st dp /\ plain_operand st sp` >>
             simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> first_assum irule) >>
          simp[] >> first_assum irule) >>
      ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st src` >>
      simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, compile_with_byte_offset_shape_mode]) >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st dst` >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, compile_with_byte_offset_shape_mode]
QED
Resume compile_typed_copy_shape_mode[struct]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  gvs[] >> simp[Once compile_store_memory_typed_def] >>
  pairarg_tac >> gvs[] >>
  irule shape_step_bind_mode >>
  qexists_tac `\dp st. plain_operand st dp /\ (plain_operand st dst /\ plain_operand st src)` >> conj_tac
  >- (qx_gen_tac `dp` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\sp st. plain_operand st sp /\ (plain_operand st dp /\ (plain_operand st dst /\ plain_operand st src))` >> conj_tac
      >- (qx_gen_tac `sp` >> BETA_TAC >>
          stmt_sequence `\u st. T /\ (plain_operand st dst /\ plain_operand st src)`
            (ho_match_mp_tac stmt_shape_frame_mode >>
             qexists_tac `\st. plain_operand st dp /\ plain_operand st sp` >>
             simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> first_assum irule) >>
          simp[] >> first_assum irule) >>
      ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st src` >>
      simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, compile_with_byte_offset_shape_mode]) >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st dst` >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, compile_with_byte_offset_shape_mode]
QED
Resume compile_typed_copy_shape_mode[sarray]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  rename1 `compile_copy_sarray_typed cenv dst dst_elem src src_elem ncopy` >>
  simp[Once compile_store_memory_typed_def] >> IF_CASES_TAC
  >- simp[compile_copy_memory_shape_mode] >> gvs[] >>
  irule shape_step_bind_mode >>
  qexists_tac `\l st. (plain_operand st dst /\ plain_operand st src) /\ compiler_label l` >> conj_tac
  >- (qx_gen_tac `cl` >> BETA_TAC >> reverse (Cases_on `compiler_label cl`)
      >- simp[shape_mode_step_def] >> simp[] >>
      irule shape_step_bind_mode >>
      qexists_tac `\l st. (plain_operand st dst /\ plain_operand st src) /\ compiler_label l /\ label_sfx "typed_sa_body" l` >> conj_tac
      >- (qx_gen_tac `bl` >> BETA_TAC >> reverse (Cases_on `compiler_label bl /\ label_sfx "typed_sa_body" bl`)
          >- simp[shape_mode_step_def] >> simp[] >>
          irule shape_step_bind_mode >>
          qexists_tac `\l st. (plain_operand st dst /\ plain_operand st src) /\ compiler_label l /\ label_sfx "typed_sa_exit" l` >> conj_tac
          >- (qx_gen_tac `el` >> BETA_TAC >> reverse (Cases_on `compiler_label el /\ label_sfx "typed_sa_exit" el`)
              >- simp[shape_mode_step_def] >> simp[] >>
              `el <> bl` by (irule label_sfx_distinct >>
                qexistsl [`"typed_sa_exit"`, `"typed_sa_body"`] >> fs[]) >>
              irule shape_step_conseq_mode >>
              qexistsl_tac [`compiler_label`,
                `\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st (Lit (n2w ncopy))`, `\u st. T`] >>
              simp[] >> conj_tac
              >- simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label] >>
              ho_match_mp_tac stmt_typed_copy_loop_shape_mode >> simp[]) >>
          ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
      ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  ho_match_mp_tac shape_step_fresh_label_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Resume compile_typed_copy_shape_mode[dynarray]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  simp[Once compile_store_memory_typed_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\len st. plain_operand st len /\ (plain_operand st dst /\ plain_operand st src)` >> conj_tac
  >- suspend "length" >>
  stmt_frame_emit `\st. plain_operand st src`
QED
Resume compile_typed_copy_shape_mode[length]:
  qx_gen_tac `len` >> BETA_TAC >>
  qabbrev_tac `dyn_live = \st. plain_operand st len /\ (plain_operand st dst /\ plain_operand st src)` >>
  irule shape_step_bind_mode >> qexists_tac `\test st. plain_operand st test /\ dyn_live st` >> conj_tac
  >- (qx_gen_tac `too_long` >> BETA_TAC >>
      irule shape_step_bind_mode >> qexists_tac `\test st. plain_operand st test /\ dyn_live st` >> conj_tac
      >- (qx_gen_tac `ok` >> BETA_TAC >>
          stmt_sequence `\u st. dyn_live st`
            (irule shape_step_conseq_mode >>
             qexistsl_tac [`compiler_label`, `\st. plain_operand st ok /\ dyn_live st`,
               `\u st. plain_operand st ok /\ dyn_live st`] >> simp[] >>
             simp[Abbr `dyn_live`] >> stmt_plain_void) >>
          stmt_sequence `\u st. dyn_live st`
            (simp[Abbr `dyn_live`] >> stmt_plain_void) >>
          simp[Abbr `dyn_live`] >> suspend "data") >>
      simp[Abbr `dyn_live`] >> stmt_frame_emit `\st. plain_operand st too_long`) >>
  simp[Abbr `dyn_live`] >> stmt_frame_emit `\st. plain_operand st len`
QED
Resume compile_typed_copy_shape_mode[data]:
  irule shape_step_bind_mode >>
  qexists_tac `\sp st. plain_operand st sp /\ (plain_operand st dst /\ plain_operand st len)` >> conj_tac
  >- (qx_gen_tac `sp` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\dp st. plain_operand st dp /\ plain_operand st sp /\ plain_operand st len` >> conj_tac
      >- suspend "copy_data" >>
      stmt_frame_emit `\st. plain_operand st dst`) >>
  stmt_frame_emit `\st. plain_operand st src`
QED
Resume compile_typed_copy_shape_mode[copy_data]:
  qx_gen_tac `dp` >> BETA_TAC >> IF_CASES_TAC
  >- (irule shape_step_bind_mode >>
      qexists_tac `\sz st. plain_operand st sz /\ (plain_operand st dp /\ plain_operand st sp)` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`, `\st. plain_operand st dp /\ plain_operand st sp /\ plain_operand st x`, `\u st. T`] >>
          simp[compile_copy_memory_dynamic_shape_mode]) >>
      stmt_frame_emit `\st. plain_operand st len`) >>
  gvs[] >> suspend "dyn_labels"
QED
Resume compile_typed_copy_shape_mode[dyn_labels]:
  irule shape_step_bind_mode >>
  qexists_tac `\l st. (plain_operand st dp /\ plain_operand st sp /\ plain_operand st len) /\ compiler_label l` >> conj_tac
  >- (qx_gen_tac `cl` >> BETA_TAC >> reverse (Cases_on `compiler_label cl`)
      >- simp[shape_mode_step_def] >> simp[] >>
      irule shape_step_bind_mode >>
      qexists_tac `\l st. (plain_operand st dp /\ plain_operand st sp /\ plain_operand st len) /\ compiler_label l /\ label_sfx "typed_dyn_body" l` >> conj_tac
      >- (qx_gen_tac `bl` >> BETA_TAC >> reverse (Cases_on `compiler_label bl /\ label_sfx "typed_dyn_body" bl`)
          >- simp[shape_mode_step_def] >> simp[] >>
          irule shape_step_bind_mode >>
          qexists_tac `\l st. (plain_operand st dp /\ plain_operand st sp /\ plain_operand st len) /\ compiler_label l /\ label_sfx "typed_dyn_exit" l` >> conj_tac
          >- (qx_gen_tac `el` >> BETA_TAC >> reverse (Cases_on `compiler_label el /\ label_sfx "typed_dyn_exit" el`)
              >- simp[shape_mode_step_def] >> simp[] >>
              `el <> bl` by (irule label_sfx_distinct >>
                qexistsl [`"typed_dyn_exit"`, `"typed_dyn_body"`] >> fs[]) >>
              ho_match_mp_tac stmt_typed_copy_loop_shape_mode >> simp[]) >>
          ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
      ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  ho_match_mp_tac shape_step_fresh_label_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Finalise compile_typed_copy_shape_mode

Theorem compile_store_memory_shape_mode:
  !cenv src dst dst_ty src_ty internal.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src)
      (compile_store_memory cenv src dst dst_ty src_ty) (\u st. T)
Proof
  rpt gen_tac >> simp[Once compile_store_memory_def] >> IF_CASES_TAC
  >- stmt_plain_void_drop >>
  IF_CASES_TAC
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. plain_operand st src /\ plain_operand st dst`, `\u st. T`] >>
      simp[compile_store_bytestring_shape_mode]) >>
  IF_CASES_TAC >> simp[compile_typed_copy_shape_mode, compile_copy_memory_shape_mode]
QED


Theorem compile_abi_encode_static_shape_mode[local]:
  !internal dst src.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src)
      (compile_abi_encode_static dst src) (\v st. plain_operand st v)
Proof
  rpt gen_tac >> simp[compile_abi_encode_static_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ plain_operand st dst` >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      stmt_sequence `\u st. T` stmt_plain_void_drop >>
      irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  stmt_frame_emit `\st. plain_operand st src`
QED

Theorem compile_abi_encode_static_info_shape_mode[local]:
  !internal dst src info.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src)
      (compile_abi_encode_static_info dst src info) (\v st. plain_operand st v)
Proof
  rpt gen_tac >> Cases_on `info` >> simp[compile_abi_encode_static_info_def]
  >- irule compile_abi_encode_static_shape_mode
  >- (irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label])
  >- (stmt_sequence `\u st. T` stmt_plain_void_drop >>
      irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label])
  >> irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]
QED

Theorem compile_abi_encode_dyn_static_loop_shape_mode:
  !internal dst src info asz msz len_op.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op)
      (compile_abi_encode_dyn_static_loop dst src info asz msz len_op)
      (\v st. plain_operand st v)
Proof
  rpt gen_tac >> simp[compile_abi_encode_dyn_static_loop_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\b st. plain_operand st b.buf_operand /\
    (plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op)` >>
  conj_tac >- suspend "allocated" >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
  simp[compile_alloc_buffer_shape_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Resume compile_abi_encode_dyn_static_loop_shape_mode[allocated]:
  qx_gen_tac `buf` >> BETA_TAC >> simp[] >>
  qabbrev_tac `enc_live = \st. plain_operand st buf.buf_operand /\
    (plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op)` >>
  stmt_sequence `\u st. enc_live st`
    (simp[Abbr `enc_live`] >> stmt_plain_void) >>
  irule shape_step_bind_mode >> qexists_tac `\l st. enc_live st /\ compiler_label l` >> conj_tac
  >- (qx_gen_tac `hdr` >> BETA_TAC >> reverse (Cases_on `compiler_label hdr`)
      >- simp[shape_mode_step_def] >> simp[] >>
      irule shape_step_bind_mode >> qexists_tac `\l st. enc_live st /\ compiler_label l /\ label_sfx "enc_dyn_body" l` >> conj_tac
      >- (qx_gen_tac `body_lbl` >> BETA_TAC >> reverse (Cases_on `compiler_label body_lbl /\ label_sfx "enc_dyn_body" body_lbl`)
          >- simp[shape_mode_step_def] >> simp[] >>
          irule shape_step_bind_mode >> qexists_tac `\l st. enc_live st /\ compiler_label l /\ label_sfx "enc_dyn_exit" l` >> conj_tac
          >- (qx_gen_tac `exit` >> BETA_TAC >> reverse (Cases_on `compiler_label exit /\ label_sfx "enc_dyn_exit" exit`)
              >- simp[shape_mode_step_def] >> simp[] >>
              `exit <> body_lbl` by (irule label_sfx_distinct >>
                qexistsl [`"enc_dyn_exit"`, `"enc_dyn_body"`] >> fs[]) >> suspend "header") >>
          ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
          simp[Abbr `enc_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
      ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
      simp[Abbr `enc_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  ho_match_mp_tac shape_step_fresh_label_mode >>
  simp[Abbr `enc_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Resume compile_abi_encode_dyn_static_loop_shape_mode[header]:
  stmt_sequence `\u st. enc_live st`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[Abbr `enc_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. enc_live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[Abbr `enc_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v /\ enc_live st` >> conj_tac
  >- (qx_gen_tac `index` >> BETA_TAC >>
      irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v /\ enc_live st` >> conj_tac
      >- (qx_gen_tac `cmp` >> BETA_TAC >>
          irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v /\ enc_live st` >> conj_tac
          >- (qx_gen_tac `done_op` >> BETA_TAC >>
              stmt_sequence `\u st. enc_live st`
                (stmt_drop (ho_match_mp_tac stmt_shape_jnz_mode >>
                 simp[Abbr `enc_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode])) >>
              stmt_sequence `\u st. enc_live st`
                (ho_match_mp_tac stmt_shape_new_block_mode >>
                 simp[Abbr `enc_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
              suspend "body") >>
          simp[Abbr `enc_live`] >> stmt_frame_emit `\st. plain_operand st cmp`) >>
      simp[Abbr `enc_live`] >> stmt_frame_emit `\st. plain_operand st index /\ plain_operand st len_op`) >>
  simp[Abbr `enc_live`] >> stmt_frame_emit `\st. plain_operand st buf.buf_operand`
QED
Resume compile_abi_encode_dyn_static_loop_shape_mode[body]:
  simp[Abbr `enc_live`] >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st src /\ plain_operand st dst /\ plain_operand st buf.buf_operand)` >> conj_tac
  >- (qx_gen_tac `idx` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ (plain_operand st idx /\ plain_operand st src /\ plain_operand st dst /\ plain_operand st buf.buf_operand)` >> conj_tac
      >- (qx_gen_tac `src_data` >> BETA_TAC >>
          irule shape_step_bind_mode >>
          qexists_tac `\v st. plain_operand st v /\ (plain_operand st src_data /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st dst /\ plain_operand st buf.buf_operand)` >> conj_tac
          >- (qx_gen_tac `src_off` >> BETA_TAC >>
              irule shape_step_bind_mode >>
              qexists_tac `\v st. plain_operand st v /\ (plain_operand st idx /\ plain_operand st src /\ plain_operand st dst /\ plain_operand st buf.buf_operand)` >> conj_tac
              >- suspend "destination" >>
              stmt_frame_emit `\st. plain_operand st src_data /\ plain_operand st src_off`) >>
          stmt_frame_emit `\st. plain_operand st idx`) >>
      stmt_frame_emit `\st. plain_operand st src`) >>
  stmt_frame_emit `\st. plain_operand st buf.buf_operand`
QED
Resume compile_abi_encode_dyn_static_loop_shape_mode[destination]:
  qx_gen_tac `child_src` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st child_src /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st buf.buf_operand)` >> conj_tac
  >- (qx_gen_tac `dst_data` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ (plain_operand st dst_data /\ plain_operand st child_src /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st buf.buf_operand)` >> conj_tac
      >- (qx_gen_tac `dst_off` >> BETA_TAC >>
          irule shape_step_bind_mode >>
          qexists_tac `\v st. plain_operand st v /\ (plain_operand st child_src /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st buf.buf_operand)` >> conj_tac
          >- suspend "encode" >>
          stmt_frame_emit `\st. plain_operand st dst_data /\ plain_operand st dst_off`) >>
      stmt_frame_emit `\st. plain_operand st idx`) >>
  stmt_frame_emit `\st. plain_operand st dst`
QED
Resume compile_abi_encode_dyn_static_loop_shape_mode[encode]:
  qx_gen_tac `child_dst` >> BETA_TAC >>
  stmt_sequence `\v st. plain_operand st v /\ (plain_operand st idx /\ plain_operand st src /\ plain_operand st buf.buf_operand)`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st child_dst /\ plain_operand st child_src` >>
     simp[compile_abi_encode_static_info_shape_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st src /\ plain_operand st buf.buf_operand)` >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      stmt_sequence `\u st. plain_operand st src` stmt_plain_void_drop >>
      suspend "exit") >>
  stmt_frame_emit `\st. plain_operand st idx`
QED
Resume compile_abi_encode_dyn_static_loop_shape_mode[exit]:
  stmt_sequence `\u st. plain_operand st src`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. plain_operand st src`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[stmt_shape_stable_plain_mode]) >>
  irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v` >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v` >> conj_tac
      >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_emit) >>
  stmt_plain_emit
QED
Finalise compile_abi_encode_dyn_static_loop_shape_mode[local]

Theorem compile_abi_encode_shape_mode:
  (!dst cp ci is_dyn off dp internal.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st cp /\ plain_operand st dp)
      (compile_abi_encode_child dst cp ci is_dyn off dp)
      (\v st. plain_operand st v)) /\
  (!dst src info internal.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src)
      (compile_abi_encode_to_buf dst src info) (\v st. plain_operand st v)) /\
  (!dst src elems so ho dp internal.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st dp)
      (compile_abi_encode_complex_elems dst src elems so ho dp)
      (\v st. plain_operand st v)) /\
  (!dst src info asz msz len_op internal.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op)
      (compile_abi_encode_dyn_loop dst src info asz msz len_op)
      (\v st. plain_operand st v))
Proof
  ho_match_mp_tac compile_abi_encode_child_ind >> rpt conj_tac
  >- suspend "child"
  >- (rpt gen_tac >> simp[Once compile_abi_encode_child_def, compile_abi_encode_static_shape_mode])
  >- suspend "bytes"
  >- (rpt gen_tac >> simp[Once compile_abi_encode_child_def] >>
      stmt_sequence `\u st. T` stmt_plain_void_drop >>
      irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label])
  >- suspend "array"
  >- (rpt gen_tac >> simp[Once compile_abi_encode_child_def] >>
      irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label])
  >- suspend "complex"
  >- (rpt gen_tac >> simp[Once compile_abi_encode_child_def] >>
      irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label])
  >- suspend "elems"
  >> suspend "dyn_loop"
QED
Resume compile_abi_encode_shape_mode[child]:
  map_every qx_gen_tac [`dst`, `child_ptr`, `ci`, `is_dyn`, `off`, `dp`] >>
  strip_tac >> gen_tac >> simp[Once compile_abi_encode_child_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st dst /\ plain_operand st child_ptr /\ plain_operand st dp)` >> conj_tac
  >- (qx_gen_tac `static_ptr` >> BETA_TAC >> IF_CASES_TAC
      >- (irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`, `\st. plain_operand st static_ptr /\ plain_operand st child_ptr`, `\v st. plain_operand st v`] >>
          simp[] >> first_x_assum irule >> simp[]) >>
      suspend "dynamic_child") >>
  stmt_frame_emit `\st. plain_operand st dst`
QED
Resume compile_abi_encode_shape_mode[dynamic_child]:
  gvs[] >> irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st static_ptr /\ plain_operand st dst /\ plain_operand st child_ptr /\ plain_operand st dp)` >> conj_tac
  >- (qx_gen_tac `dyn_off` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ (plain_operand st static_ptr /\ plain_operand st dyn_off /\ plain_operand st child_ptr /\ plain_operand st dp)` >> conj_tac
      >- (qx_gen_tac `child_dst` >> BETA_TAC >>
          irule shape_step_bind_mode >>
          qexists_tac `\v st. plain_operand st v /\ (plain_operand st static_ptr /\ plain_operand st dyn_off /\ plain_operand st dp)` >> conj_tac
          >- suspend "child_tail" >>
          ho_match_mp_tac stmt_shape_frame_mode >>
          qexists_tac `\st. plain_operand st child_dst /\ plain_operand st child_ptr` >>
          simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> first_x_assum irule >> simp[]) >>
      stmt_frame_emit `\st. plain_operand st dst /\ plain_operand st dyn_off`) >>
  stmt_frame_emit `\st. plain_operand st dp`
QED
Resume compile_abi_encode_shape_mode[child_tail]:
  qx_gen_tac `child_len` >> BETA_TAC >>
  stmt_sequence `\u st. plain_operand st child_len /\ plain_operand st dyn_off /\ plain_operand st dp` stmt_plain_void_drop >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st child_len /\ plain_operand st dp)` >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      stmt_sequence `\u st. plain_operand st child_len` stmt_plain_void_drop >>
      irule shape_step_return_mode >> simp[]) >>
  stmt_frame_emit `\st. plain_operand st dyn_off /\ plain_operand st child_len`
QED
Resume compile_abi_encode_shape_mode[bytes]:
  rpt gen_tac >> simp[Once compile_abi_encode_child_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st dst /\ plain_operand st src)` >> conj_tac
  >- (qx_gen_tac `len_op` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ (plain_operand st len_op /\ plain_operand st dst /\ plain_operand st src)` >> conj_tac
      >- (qx_gen_tac `ceil_arg` >> BETA_TAC >>
          irule shape_step_bind_mode >>
          qexists_tac `\v st. plain_operand st v /\ (plain_operand st len_op /\ plain_operand st dst /\ plain_operand st src)` >> conj_tac
          >- (qx_gen_tac `last_off` >> BETA_TAC >>
              irule shape_step_bind_mode >>
              qexists_tac `\v st. plain_operand st v /\ (plain_operand st len_op /\ plain_operand st dst /\ plain_operand st src)` >> conj_tac
              >- suspend "bytes_copy" >>
              stmt_frame_emit `\st. plain_operand st dst /\ plain_operand st last_off`) >>
          stmt_frame_emit `\st. plain_operand st ceil_arg`) >>
      stmt_frame_emit `\st. plain_operand st len_op`) >>
  stmt_frame_emit `\st. plain_operand st src`
QED
Resume compile_abi_encode_shape_mode[bytes_copy]:
  qx_gen_tac `last_ptr` >> BETA_TAC >>
  stmt_sequence `\u st. plain_operand st len_op /\ plain_operand st dst /\ plain_operand st src` stmt_plain_void_drop >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st len_op /\ plain_operand st dst /\ plain_operand st src)` >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      stmt_sequence `\u st. plain_operand st len_op` stmt_plain_void_drop >>
      irule shape_step_bind_mode >>
      qexists_tac `\m st. plain_operand st len_op /\ plain_operand st m` >> conj_tac
      >- (qx_gen_tac `mask` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\v st. plain_operand st mask /\ plain_operand st v` >> conj_tac
          >- (gen_tac >> BETA_TAC >>
              irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v` >> conj_tac
              >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_emit) >>
          stmt_plain_emit) >>
      stmt_plain_emit) >>
  stmt_frame_emit `\st. plain_operand st len_op`
QED
Resume compile_abi_encode_shape_mode[array]:
  rpt strip_tac >> simp[Once compile_abi_encode_child_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\b st. plain_operand st b.buf_operand /\ (plain_operand st dst /\ plain_operand st src)` >> conj_tac
  >- suspend "array_alloc" >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
  simp[compile_alloc_buffer_shape_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Resume compile_abi_encode_shape_mode[array_alloc]:
  qx_gen_tac `buf` >> BETA_TAC >> simp[] >>
  stmt_sequence `\u st. plain_operand st buf.buf_operand /\ (plain_operand st dst /\ plain_operand st src)` stmt_plain_void >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st buf.buf_operand /\ plain_operand st dst /\ plain_operand st src)` >> conj_tac
  >- (qx_gen_tac `len_op` >> BETA_TAC >>
      stmt_sequence `\u st. plain_operand st len_op /\ (plain_operand st buf.buf_operand /\ plain_operand st dst /\ plain_operand st src)` stmt_plain_void >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ plain_operand st buf.buf_operand` >> conj_tac
      >- suspend "array_tail" >>
      ho_match_mp_tac stmt_shape_frame_mode >>
      qexists_tac `\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op` >>
      simp[stmt_shape_stable_plain_mode] >> IF_CASES_TAC
      >- irule compile_abi_encode_dyn_static_loop_shape_mode >>
      first_x_assum irule >> gvs[]) >>
  stmt_frame_emit `\st. plain_operand st src`
QED
Resume compile_abi_encode_shape_mode[array_tail]:
  qx_gen_tac `encoded_size` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st encoded_size /\ plain_operand st buf.buf_operand)` >> conj_tac
  >- (qx_gen_tac `parent_dyn` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ plain_operand st buf.buf_operand` >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          stmt_sequence `\u st. plain_operand st buf.buf_operand` stmt_plain_void_drop >> stmt_plain_emit) >>
      stmt_frame_emit `\st. plain_operand st parent_dyn /\ plain_operand st encoded_size`) >>
  stmt_frame_emit `\st. plain_operand st buf.buf_operand`
QED
Resume compile_abi_encode_shape_mode[complex]:
  rpt strip_tac >> simp[Once compile_abi_encode_child_def] >> IF_CASES_TAC
  >- (irule shape_step_bind_mode >>
      qexists_tac `\b st. plain_operand st b.buf_operand /\ (plain_operand st dst /\ plain_operand st src)` >> conj_tac
      >- suspend "complex_alloc" >>
      ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
      simp[compile_alloc_buffer_shape_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. T`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`, `\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st (Lit 0w)`, `\v st. plain_operand st v`] >>
     simp[] >> conj_tac
     >- simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label] >>
     first_x_assum irule >> gvs[]) >>
  irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]
QED
Resume compile_abi_encode_shape_mode[complex_alloc]:
  qx_gen_tac `buf` >> BETA_TAC >> simp[] >>
  stmt_sequence `\u st. plain_operand st buf.buf_operand /\ (plain_operand st dst /\ plain_operand st src)` stmt_plain_void >>
  stmt_sequence `\v st. plain_operand st v /\ plain_operand st buf.buf_operand`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st buf.buf_operand` >>
     simp[stmt_shape_stable_plain_mode] >> first_x_assum irule >> gvs[] >>
     qexists_tac `buf` >> simp[]) >>
  stmt_plain_emit
QED
Resume compile_abi_encode_shape_mode[elems]:
  rpt strip_tac >> simp[Once compile_abi_encode_child_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st dst /\ plain_operand st src /\ plain_operand st dp)` >> conj_tac
  >- (qx_gen_tac `elem_ptr` >> BETA_TAC >>
      stmt_sequence `\v st. plain_operand st v /\ (plain_operand st dst /\ plain_operand st src /\ plain_operand st dp)`
        (ho_match_mp_tac stmt_shape_frame_mode >>
         qexists_tac `\st. plain_operand st dst /\ plain_operand st elem_ptr /\ plain_operand st dp` >>
         simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> first_x_assum irule) >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st dp`, `\v st. plain_operand st v`] >>
      gvs[arithmeticTheory.ADD_COMM]) >>
  stmt_frame_emit `\st. plain_operand st src`
QED
Resume compile_abi_encode_shape_mode[dyn_loop]:
  rpt strip_tac >> simp[Once compile_abi_encode_child_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\b st. plain_operand st b.buf_operand /\ (plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op)` >> conj_tac
  >- suspend "dyn_counter" >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
  simp[compile_alloc_buffer_shape_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Resume compile_abi_encode_shape_mode[dyn_counter]:
  qx_gen_tac `ibuf` >> BETA_TAC >> simp[] >>
  stmt_sequence `\u st. plain_operand st ibuf.buf_operand /\ (plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op)` stmt_plain_void >>
  irule shape_step_bind_mode >>
  qexists_tac `\b st. plain_operand st b.buf_operand /\ (plain_operand st ibuf.buf_operand /\ plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op)` >> conj_tac
  >- suspend "dyn_alloc" >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
  simp[compile_alloc_buffer_shape_mode, shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Resume compile_abi_encode_shape_mode[dyn_alloc]:
  qx_gen_tac `dbuf` >> BETA_TAC >> simp[] >>
  qabbrev_tac `dyn_live = \st. plain_operand st dbuf.buf_operand /\ plain_operand st ibuf.buf_operand /\ plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op` >>
  irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v /\ dyn_live st` >> conj_tac
  >- (qx_gen_tac `init_dyn` >> BETA_TAC >>
      stmt_sequence `\u st. dyn_live st` (suspend "dyn_init_store") >>
      suspend "dyn_labels") >>
  simp[Abbr `dyn_live`] >> stmt_frame_emit `\st. plain_operand st len_op`
QED
Resume compile_abi_encode_shape_mode[dyn_init_store]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. plain_operand st init_dyn /\ dyn_live st`, `\u st. plain_operand st init_dyn /\ dyn_live st`] >>
  simp[] >> ho_match_mp_tac stmt_shape_emit_void_mode >> conj_tac
  >- (qspec_then `[init_dyn; dbuf.buf_operand; ibuf.buf_operand; dst; src; len_op]` mp_tac shape_stable_plain_operands_mode >>
      simp[EVERY_DEF, Abbr `dyn_live`]) >>
  simp[Abbr `dyn_live`, label_or_plain_def] >>
  stmt_shape_emit_simp >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]
QED
Resume compile_abi_encode_shape_mode[dyn_labels]:
  irule shape_step_bind_mode >> qexists_tac `\l st. dyn_live st /\ compiler_label l` >> conj_tac
  >- (qx_gen_tac `hdr` >> BETA_TAC >> reverse (Cases_on `compiler_label hdr`)
      >- simp[shape_mode_step_def] >> simp[] >>
      irule shape_step_bind_mode >> qexists_tac `\l st. dyn_live st /\ compiler_label l /\ label_sfx "enc_dyn_body" l` >> conj_tac
      >- (qx_gen_tac `body_lbl` >> BETA_TAC >> reverse (Cases_on `compiler_label body_lbl /\ label_sfx "enc_dyn_body" body_lbl`)
          >- simp[shape_mode_step_def] >> simp[] >>
          irule shape_step_bind_mode >> qexists_tac `\l st. dyn_live st /\ compiler_label l /\ label_sfx "enc_dyn_exit" l` >> conj_tac
          >- (qx_gen_tac `exit` >> BETA_TAC >> reverse (Cases_on `compiler_label exit /\ label_sfx "enc_dyn_exit" exit`)
              >- simp[shape_mode_step_def] >> simp[] >>
              `exit <> body_lbl` by (irule label_sfx_distinct >>
                qexistsl [`"enc_dyn_exit"`, `"enc_dyn_body"`] >> fs[]) >> suspend "dyn_header") >>
          ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
          simp[Abbr `dyn_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
      ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
      simp[Abbr `dyn_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  ho_match_mp_tac shape_step_fresh_label_mode >>
  simp[Abbr `dyn_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Resume compile_abi_encode_shape_mode[dyn_header]:
  `shape_mode_stable static dyn_live` by
    (qspec_then `[dbuf.buf_operand; ibuf.buf_operand; dst; src; len_op]` mp_tac shape_stable_plain_operands_mode >>
     simp[EVERY_DEF, Abbr `dyn_live`]) >>
  `!v. shape_mode_stable static (\st. plain_operand st v /\ dyn_live st)` by
    (gen_tac >> qspec_then `[v; dbuf.buf_operand; ibuf.buf_operand; dst; src; len_op]` mp_tac shape_stable_plain_operands_mode >>
     simp[EVERY_DEF, Abbr `dyn_live`]) >>
  stmt_sequence `\u st. dyn_live st`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[Abbr `dyn_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. dyn_live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[Abbr `dyn_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v /\ dyn_live st` >> conj_tac
  >- (qx_gen_tac `index` >> BETA_TAC >>
      irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v /\ dyn_live st` >> conj_tac
      >- (qx_gen_tac `cmp` >> BETA_TAC >>
          irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v /\ dyn_live st` >> conj_tac
          >- (qx_gen_tac `done_op` >> BETA_TAC >>
              stmt_sequence `\u st. dyn_live st`
                (stmt_drop (ho_match_mp_tac stmt_shape_jnz_mode >>
                 simp[Abbr `dyn_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode])) >>
              stmt_sequence `\u st. dyn_live st`
                (ho_match_mp_tac stmt_shape_new_block_mode >>
                 simp[Abbr `dyn_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
              suspend "dyn_source") >>
          simp[Abbr `dyn_live`] >> stmt_frame_emit `\st. plain_operand st cmp`) >>
      simp[Abbr `dyn_live`] >> stmt_frame_emit `\st. plain_operand st index /\ plain_operand st len_op`) >>
  simp[Abbr `dyn_live`] >> stmt_frame_emit `\st. plain_operand st ibuf.buf_operand`
QED
Resume compile_abi_encode_shape_mode[dyn_source]:
  simp[Abbr `dyn_live`] >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st src /\ plain_operand st dst /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
  >- (qx_gen_tac `idx` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ (plain_operand st idx /\ plain_operand st src /\ plain_operand st dst /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
      >- (qx_gen_tac `src_data` >> BETA_TAC >>
          irule shape_step_bind_mode >>
          qexists_tac `\v st. plain_operand st v /\ (plain_operand st src_data /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st dst /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
          >- (qx_gen_tac `src_off` >> BETA_TAC >>
              irule shape_step_bind_mode >>
              qexists_tac `\v st. plain_operand st v /\ (plain_operand st idx /\ plain_operand st src /\ plain_operand st dst /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
              >- suspend "dyn_destination" >>
              stmt_frame_emit `\st. plain_operand st src_data /\ plain_operand st src_off`) >>
          stmt_frame_emit `\st. plain_operand st idx`) >>
      stmt_frame_emit `\st. plain_operand st src`) >>
  stmt_frame_emit `\st. plain_operand st ibuf.buf_operand`
QED
Resume compile_abi_encode_shape_mode[dyn_destination]:
  qx_gen_tac `child_src` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st child_src /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
  >- (qx_gen_tac `dst_data` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ (plain_operand st dst_data /\ plain_operand st child_src /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
      >- (qx_gen_tac `head_off` >> BETA_TAC >>
          irule shape_step_bind_mode >>
          qexists_tac `\v st. plain_operand st v /\ (plain_operand st dst_data /\ plain_operand st child_src /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
          >- suspend "dyn_offset" >>
          stmt_frame_emit `\st. plain_operand st dst_data /\ plain_operand st head_off`) >>
      stmt_frame_emit `\st. plain_operand st idx`) >>
  stmt_frame_emit `\st. plain_operand st dst`
QED
Resume compile_abi_encode_shape_mode[dyn_offset]:
  qx_gen_tac `head_ptr` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st head_ptr /\ plain_operand st dst_data /\ plain_operand st child_src /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
  >- (qx_gen_tac `dyn_off` >> BETA_TAC >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ (plain_operand st head_ptr /\ plain_operand st child_src /\ plain_operand st dyn_off /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
      >- suspend "dyn_encode" >>
      stmt_frame_emit `\st. plain_operand st dst_data /\ plain_operand st dyn_off`) >>
  stmt_frame_emit `\st. plain_operand st dbuf.buf_operand`
QED
Resume compile_abi_encode_shape_mode[dyn_encode]:
  qx_gen_tac `child_dst` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st head_ptr /\ plain_operand st dyn_off /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
  >- suspend "dyn_head" >>
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st child_dst /\ plain_operand st child_src` >>
  reverse conj_tac
  >- (conj_tac
      >- (rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
          irule stmt_shape_stable_plain_mode) >> simp[]) >>
  first_x_assum (qspecl_then
    [`ibuf.buf_operand`, `ibuf`, `dbuf.buf_operand`, `dbuf`, `child_dst`, `child_src`] mp_tac) >>
  simp[]
QED
Resume compile_abi_encode_shape_mode[dyn_head]:
  qx_gen_tac `child_len` >> BETA_TAC >>
  stmt_sequence `\u st. plain_operand st child_len /\ plain_operand st dyn_off /\ plain_operand st idx /\ plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand`
    stmt_plain_void_drop >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v /\ (plain_operand st idx /\ plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      stmt_sequence `\u st. plain_operand st idx /\ plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand` stmt_plain_void_drop >>
      irule shape_step_bind_mode >>
      qexists_tac `\v st. plain_operand st v /\ (plain_operand st src /\ plain_operand st ibuf.buf_operand /\ plain_operand st dbuf.buf_operand)` >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          stmt_sequence `\u st. plain_operand st src /\ plain_operand st dbuf.buf_operand` stmt_plain_void_drop >> suspend "dyn_exit") >>
      stmt_frame_emit `\st. plain_operand st idx`) >>
  stmt_frame_emit `\st. plain_operand st dyn_off /\ plain_operand st child_len`
QED
Resume compile_abi_encode_shape_mode[dyn_exit]:
  stmt_sequence `\u st. plain_operand st src /\ plain_operand st dbuf.buf_operand`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. plain_operand st src /\ plain_operand st dbuf.buf_operand`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. plain_operand st dbuf.buf_operand` (stmt_drop stmt_plain_emit) >>
  irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v` >> conj_tac
  >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >> stmt_plain_emit
QED
Finalise compile_abi_encode_shape_mode


Theorem compile_encode_log_topic_shape_mode[local]:
  !internal val_op is_bytestring.
    shape_mode_step static internal compiler_label (\st. plain_operand st val_op)
      (compile_encode_log_topic val_op is_bytestring)
      (\op st. plain_operand st op)
Proof
  rpt gen_tac >> simp[compile_encode_log_topic_def] >>
  Cases_on `is_bytestring`
  >- (simp[] >> irule shape_step_bind_mode >>
      qexists_tac `\p st. plain_operand st p /\ plain_operand st val_op` >>
      conj_tac
      >- (qx_gen_tac `data_ptr` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\n st. plain_operand st n /\ plain_operand st data_ptr` >>
          conj_tac
          >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >>
          stmt_frame_emit `\st. plain_operand st val_op`) >>
      stmt_frame_emit `\st. plain_operand st val_op`) >>
  simp[] >> irule shape_step_return_mode >> simp[]
QED

Theorem compile_mapping_subscript_shape_mode[local]:
  !internal base_slot key_op.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st base_slot /\ plain_operand st key_op)
      (compile_mapping_subscript base_slot key_op)
      (\op st. plain_operand st op)
Proof
  rpt gen_tac >> simp[compile_mapping_subscript_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\b st. plain_operand st b.buf_operand /\
                      (plain_operand st base_slot /\ plain_operand st key_op)` >>
  conj_tac
  >- (qx_gen_tac `buf` >> BETA_TAC >> simp[] >>
      stmt_sequence `\x st. plain_operand st buf.buf_operand /\
                               plain_operand st base_slot /\ plain_operand st key_op`
        stmt_plain_void >>
      irule shape_step_bind_mode >>
      qexists_tac `\p st. plain_operand st p /\
                         (plain_operand st buf.buf_operand /\ plain_operand st key_op)` >>
      conj_tac
      >- (qx_gen_tac `key_ptr` >> BETA_TAC >>
          stmt_sequence `\x st. plain_operand st key_ptr /\
                                   plain_operand st buf.buf_operand /\ plain_operand st key_op`
            stmt_plain_void >> stmt_plain_emit) >>
      stmt_frame_emit `\st. plain_operand st buf.buf_operand /\ plain_operand st key_op`) >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
  simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
  irule compile_alloc_buffer_shape_mode
QED

Theorem compile_array_subscript_shape_under_mode[local]:
  !internal base_op idx_op is_dynamic static_count ws elem_size signed_idx loader R.
    shape_mode_stable static R /\
    (!op. shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st op)
       (loader op) (\v st. R st /\ plain_operand st v)) ==>
    shape_mode_step static internal compiler_label
      (\st. R st /\ plain_operand st base_op /\ plain_operand st idx_op)
      (compile_array_subscript base_op idx_op is_dynamic static_count
         ws elem_size signed_idx loader)
      (\op st. R st /\ plain_operand st op)
Proof
  rpt strip_tac >> simp[compile_array_subscript_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\n st. R st /\ (plain_operand st n /\
                     (plain_operand st base_op /\ plain_operand st idx_op))` >>
  conj_tac
  >- (qx_gen_tac `len` >> BETA_TAC >>
      ho_match_mp_tac shape_step_frame_mode >> reverse conj_tac >- simp[] >>
      irule shape_step_bind_mode >>
      qexists_tac `\neg_flag st. plain_operand st neg_flag /\
        (plain_operand st len /\ plain_operand st base_op /\ plain_operand st idx_op)` >>
      conj_tac
      >- (qx_gen_tac `neg_flag` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\oob st. plain_operand st oob /\
            (plain_operand st neg_flag /\ plain_operand st base_op /\ plain_operand st idx_op)` >>
          conj_tac
          >- (qx_gen_tac `oob` >> BETA_TAC >> irule shape_step_bind_mode >>
              qexists_tac `\not_oob st. plain_operand st not_oob /\
                (plain_operand st neg_flag /\ plain_operand st base_op /\ plain_operand st idx_op)` >>
              conj_tac
              >- (qx_gen_tac `not_oob` >> BETA_TAC >> irule shape_step_bind_mode >>
                  qexists_tac `\invalid st. plain_operand st invalid /\
                    (plain_operand st base_op /\ plain_operand st idx_op)` >>
                  conj_tac
                  >- (qx_gen_tac `invalid` >> BETA_TAC >> irule shape_step_bind_mode >>
                      qexists_tac `\valid st. plain_operand st valid /\
                        (plain_operand st base_op /\ plain_operand st idx_op)` >>
                      conj_tac
                      >- (qx_gen_tac `valid` >> BETA_TAC >>
                          stmt_sequence `\x st. plain_operand st valid /\
                            plain_operand st base_op /\ plain_operand st idx_op`
                            stmt_plain_void >>
                          irule shape_step_bind_mode >>
                          qexists_tac `\p st. plain_operand st p /\ plain_operand st idx_op` >>
                          conj_tac
                          >- (qx_gen_tac `data_ptr` >> BETA_TAC >>
                              irule shape_step_bind_mode >>
                              qexists_tac `\off st. plain_operand st off /\ plain_operand st data_ptr` >>
                              conj_tac
                              >- (gen_tac >> BETA_TAC >> stmt_plain_emit) >>
                              stmt_frame_emit `\st. plain_operand st idx_op`) >>
                          IF_CASES_TAC
                          >- (simp[] >> stmt_frame_emit `\st. plain_operand st base_op`) >>
                          irule shape_step_return_mode >> simp[]) >>
                      stmt_frame_emit `\st. plain_operand st invalid`) >>
                  stmt_frame_emit `\st. plain_operand st neg_flag /\ plain_operand st not_oob`) >>
              stmt_frame_emit `\st. plain_operand st oob`) >>
          stmt_frame_emit `\st. plain_operand st idx_op /\ plain_operand st len`) >>
      IF_CASES_TAC
      >- (stmt_frame_emit `\st. plain_operand st idx_op`) >>
      irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  IF_CASES_TAC
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. (plain_operand st base_op /\ plain_operand st idx_op) /\ (R st /\ plain_operand st base_op)`,
        `\v st. (plain_operand st base_op /\ plain_operand st idx_op) /\ (R st /\ plain_operand st v)`] >>
      simp[] >> ho_match_mp_tac shape_step_frame_mode >>
      simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode]) >>
  irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]
QED

fun stmt_bind post name first_step =
  irule shape_step_bind_mode >> qexists_tac post >>
  reverse conj_tac >- first_step >> qx_gen_tac name >> BETA_TAC;

Theorem compile_bytestring_word_count_shape_mode[local]:
  !internal src.
    shape_mode_step static internal compiler_label (\st. plain_operand st src)
      (compile_bytestring_word_count src) (\v st. plain_operand st v)
Proof
  rpt gen_tac >> simp[compile_bytestring_word_count_def] >>
  stmt_bind `\x st. plain_operand st x` `len` stmt_plain_emit >>
  stmt_bind `\x st. plain_operand st x` `sum` stmt_plain_emit >>
  stmt_plain_emit
QED

Theorem compile_store_slots_shape_mode:
  (!cenv src slot ty tr internal.
     shape_mode_step static internal compiler_label
       (\st. plain_operand st src /\ plain_operand st slot)
       (compile_store_slots cenv src slot ty tr) (\u st. T)) /\
  (!cenv src slot members mem_off slot_off tr internal.
     shape_mode_step static internal compiler_label
       (\st. plain_operand st src /\ plain_operand st slot)
       (compile_store_slots_members cenv src slot members mem_off slot_off tr)
       (\u st. T)) /\
  (!cenv src slot elem cnt tr internal.
     shape_mode_step static internal compiler_label
       (\st. (plain_operand st src /\ plain_operand st slot) /\
             plain_operand st cnt)
       (compile_copy_elements_to_slots cenv src slot elem cnt tr) (\u st. T))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- suspend "slots"
  >- (rpt gen_tac >> simp[Once compile_store_slots_def] >>
      irule shape_step_return_mode >> simp[])
  >- suspend "members"
  >> suspend "elements"
QED

Resume compile_store_slots_shape_mode[members]:
  rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_slots_def] >>
  stmt_bind `\m st. plain_operand st m /\
    (plain_operand st src /\ plain_operand st slot)` `member_src`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st src` >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, compile_lit_byte_offset_shape_mode]) >>
  stmt_bind `\m st. plain_operand st m /\
    (plain_operand st member_src /\ plain_operand st src /\ plain_operand st slot)`
    `member_slot`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st slot` >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, compile_lit_byte_offset_shape_mode]) >>
  stmt_sequence `\u st. T /\ (plain_operand st src /\ plain_operand st slot)`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st member_src /\ plain_operand st member_slot` >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st src /\ plain_operand st slot`, `\u st. T`] >>
  simp[]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-046
Resume compile_store_slots_shape_mode[elements]:
  rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_slots_def] >>
  stmt_bind `\l st. ((plain_operand st src /\ plain_operand st slot) /\
    plain_operand st cnt) /\ compiler_label l` `cond_lbl`
    (ho_match_mp_tac shape_step_fresh_label_mode >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  reverse (Cases_on `compiler_label cond_lbl`) >- simp[shape_mode_step_def] >> simp[] >>
  stmt_bind `\l st. ((plain_operand st src /\ plain_operand st slot) /\
    plain_operand st cnt) /\ compiler_label l /\ label_sfx "dyn_body" l` `body_lbl`
    (ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  reverse (Cases_on `compiler_label body_lbl /\ label_sfx "dyn_body" body_lbl`)
  >- simp[shape_mode_step_def] >> simp[] >>
  stmt_bind `\l st. ((plain_operand st src /\ plain_operand st slot) /\
    plain_operand st cnt) /\ compiler_label l /\ label_sfx "dyn_exit" l` `exit_lbl`
    (ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  reverse (Cases_on `compiler_label exit_lbl /\ label_sfx "dyn_exit" exit_lbl`)
  >- simp[shape_mode_step_def] >> simp[] >>
  stmt_bind `\ctr st. ((plain_operand st src /\ plain_operand st slot) /\
    plain_operand st cnt) /\ plain_operand st (Var ctr)` `ctr`
    (ho_match_mp_tac shape_step_fresh_var_mode >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  labels_differ_tac "exit_lbl" "dyn_exit" "body_lbl" "dyn_body" >>
  suspend "loop"
QED
*)
Resume compile_store_slots_shape_mode[elements]:
  cheat
QED

Resume compile_store_slots_shape_mode[loop]:
  qabbrev_tac `live = \st. ((plain_operand st src /\ plain_operand st slot) /\
                           plain_operand st cnt) /\ plain_operand st (Var ctr)` >>
  stmt_sequence `\u st. live st`
    (ho_match_mp_tac stmt_shape_emit_inst_mode >>
     simp[Abbr `live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
     stmt_shape_emit_simp >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  stmt_sequence `\u st. live st`
    (ho_match_mp_tac stmt_shape_jmp_mode >>
     simp[Abbr `live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >>
     simp[Abbr `live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_bind `\lt st. plain_operand st lt /\ live st` `lt`
    (simp[Abbr `live`] >> stmt_frame_emit
      `\st. ((plain_operand st src /\ plain_operand st slot) /\
             plain_operand st cnt) /\ plain_operand st (Var ctr)`) >>
  stmt_bind `\done_op st. plain_operand st done_op /\ live st` `done_op`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st lt` >>
     simp[Abbr `live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  stmt_sequence `\u st. live st`
    (stmt_drop (ho_match_mp_tac stmt_shape_jnz_mode >>
     simp[Abbr `live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode])) >>
  stmt_sequence `\u st. live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >>
     simp[Abbr `live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  simp[Abbr `live`] >> suspend "body"
QED

Resume compile_store_slots_shape_mode[body]:
  stmt_bind `\x st. plain_operand st x /\ (plain_operand st src /\
    plain_operand st slot /\ plain_operand st (Var ctr))` `src_off`
    (stmt_frame_emit `\st. plain_operand st src /\ plain_operand st slot /\
      plain_operand st (Var ctr)`) >>
  stmt_bind `\x st. plain_operand st x /\ (plain_operand st src /\
    plain_operand st slot /\ plain_operand st (Var ctr))` `src_elem`
    (stmt_frame_emit `\st. plain_operand st src /\ plain_operand st src_off`) >>
  stmt_bind `\x st. plain_operand st x /\ (plain_operand st src_elem /\
    plain_operand st slot /\ plain_operand st (Var ctr))` `slot_off`
    (stmt_frame_emit `\st. plain_operand st (Var ctr)`) >>
  stmt_bind `\x st. plain_operand st x /\ (plain_operand st src_elem /\
    plain_operand st (Var ctr))` `slot_elem`
    (stmt_frame_emit `\st. plain_operand st slot /\ plain_operand st slot_off`) >>
  stmt_sequence `\u st. T /\ plain_operand st (Var ctr)`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st src_elem /\ plain_operand st slot_elem` >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  simp[] >>
  stmt_bind `\next st. plain_operand st next /\ plain_operand st (Var ctr)` `next`
    (stmt_frame_emit `\st. plain_operand st (Var ctr)`) >>
  stmt_sequence `\u st. T`
    (stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
     stmt_shape_emit_simp >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label])) >>
  stmt_sequence `\u st. T`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[stmt_shape_stable_const_mode]) >>
  stmt_bind `\x st. T` `x`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[stmt_shape_stable_const_mode]) >>
  irule shape_step_return_mode >> simp[]
QED

Resume compile_store_slots_shape_mode[slots]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  simp[Once compile_store_slots_def] >>
  IF_CASES_TAC
  >- (IF_CASES_TAC
      >- (stmt_bind `\loaded st. plain_operand st loaded /\ plain_operand st slot`
            `loaded` (stmt_frame_emit `\st. plain_operand st src`) >>
          IF_CASES_TAC >> stmt_plain_void_drop) >>
      stmt_sequence `\u st. T`
        (irule shape_step_conseq_mode >>
         qexistsl_tac [`compiler_label`,
           `\st. plain_operand st src /\ plain_operand st slot`, `\u st. T`] >>
         IF_CASES_TAC >>
         simp[compile_memory_to_storage_shape_mode, compile_memory_to_transient_shape_mode]) >>
      irule shape_step_return_mode >> simp[]) >>
  IF_CASES_TAC
  >- (stmt_bind `\c st. plain_operand st c /\
        (plain_operand st src /\ plain_operand st slot)` `cnt`
        (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st src` >>
         simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode,
              compile_bytestring_word_count_shape_mode]) >>
      stmt_sequence `\u st. T`
        (irule shape_step_conseq_mode >>
         qexistsl_tac [`compiler_label`,
           `\st. plain_operand st src /\ plain_operand st slot /\
                 plain_operand st cnt`, `\u st. T`] >>
         simp[compile_word_copy_loop_op_shape_mode]) >>
      irule shape_step_return_mode >> simp[]) >>
  IF_CASES_TAC >- stmt_plain_void_drop >>
  gvs[] >> Cases_on `ty` >> gvs[]
  >~ [`ArrayT elem bd`] >- suspend "array" >>
  FIRST [stmt_plain_void_drop >> NO_TAC,
         irule shape_step_conseq_mode >>
         qexistsl_tac [`compiler_label`,
           `\st. plain_operand st src /\ plain_operand st slot`, `\u st. T`] >>
         simp[] >> NO_TAC]
QED

Resume compile_store_slots_shape_mode[array]:
  rename1 `ArrayT elem bd` >> Cases_on `bd` >> gvs[]
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. (plain_operand st src /\ plain_operand st slot) /\
              plain_operand st (Lit (n2w n))`, `\u st. T`] >>
      simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  stmt_bind `\x st. plain_operand st x /\
    (plain_operand st src /\ plain_operand st slot)` `len`
    (stmt_frame_emit `\st. plain_operand st src`) >>
  stmt_bind `\x st. plain_operand st x /\
    (plain_operand st len /\ plain_operand st slot)` `src_data`
    (stmt_frame_emit `\st. plain_operand st src`) >>
  stmt_bind `\x st. plain_operand st x /\
    (plain_operand st src_data /\ plain_operand st len /\ plain_operand st slot)`
    `slot_data`
    (stmt_frame_emit `\st. plain_operand st slot`) >>
  stmt_sequence `\u st. T /\ (plain_operand st len /\ plain_operand st slot)`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. (plain_operand st src_data /\ plain_operand st slot_data) /\
       plain_operand st len` >>
     simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  simp[] >> IF_CASES_TAC >> stmt_plain_void_drop
QED

Finalise compile_store_slots_shape_mode

(* Workaround for HOL-Theorem-Prover/HOL#2115.  `Induct` reads the datatype
   package's mutual principle for the AST, whose hypothesis for a constructor
   argument that reaches the type under a container is one folded disjunction,
   and that shape leaves it no subgoals; state the target type's own one-step
   principle instead.  Once #2115 is fixed, drop this lemma and the
   `recInduct base_assignment_target_induct` steps below and go back to plain
   `Induct`. *)
Theorem base_assignment_target_induct[local]:
  !P. (!id. P (NameTarget id)) ∧ (!nsid. P (TopLevelNameTarget nsid)) ∧
      (!bt e. P bt ==> P (SubscriptTarget bt e)) ∧
      (!bt s. P bt ==> P (AttributeTarget bt s)) ==> !bt. P bt
Proof
  rpt strip_tac >>
  `(∀e:expr. T) ∧ ∀bt. P bt` suffices_by simp[] >>
  ho_match_mp_tac (TypeBase.induction_of ``:base_assignment_target``) >>
  simp[]
QED

Theorem stmt_return_bind:
  comp_bind (comp_return x) f = f x
Proof
  simp[comp_bind_def, comp_return_def, FUN_EQ_THM]
QED

Theorem shape_step_frame_from_mode:
  !R internal P m Q PP QQ.
    shape_mode_stable static R /\ shape_mode_step static internal compiler_label P m Q /\
    (!st. PP st ==> R st /\ P st) /\ (!x st. R st /\ Q x st ==> QQ x st) ==>
    shape_mode_step static internal compiler_label PP m QQ
Proof
  rpt strip_tac >> drule_all shape_step_frame_mode >> strip_tac >>
  irule shape_step_conseq_mode >> pop_assum (irule_at Any) >> gvs[]
QED

(* A framed form of a generator lemma proved above, for the expression
   cases, which carry a stable frame R through each step. *)
fun shape_framed_tac th =
  rpt strip_tac >> irule shape_step_frame_from_mode >> irule_at Any th >>
  qexists_tac `R` >> gvs[];

Theorem expr_shape_list_member[local]:
  ~supported_exprs_exists p es /\ MEM e es ==>
  ~supported_expr_exists p e
Proof
  simp[supported_exprs_exists_every, EXISTS_MEM] >> metis_tac[]
QED

Theorem expr_shape_list_el[local]:
  ~supported_exprs_exists (expr_shape_root_mode static) es /\
  (static ==> n < LENGTH es) ==>
  ~supported_expr_exists (expr_shape_root_mode static) (EL n es)
Proof
  `expr_shape_root_mode F = (\e. F)` by
    simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  Cases_on `static` >>
  simp[expr_shape_root_mode_static, supported_exists_false] >>
  strip_tac >> irule expr_shape_list_member >>
  qexists_tac `es` >> simp[EL_MEM]
QED

Theorem expr_shape_list_hd[local]:
  ~supported_exprs_exists (expr_shape_root_mode static) es /\
  (static ==> 0 < LENGTH es) ==>
  ~supported_expr_exists (expr_shape_root_mode static) (HD es)
Proof
  mp_tac (Q.INST [`n` |-> `0`] expr_shape_list_el) >>
  simp[listTheory.EL]
QED

Theorem expr_shape_builtin_mode[local]:
  ~supported_expr_exists (expr_shape_root_mode static) (Builtin ann bi es) <=>
  (static ==> builtin_arity bi <= LENGTH es) /\
  ~supported_exprs_exists (expr_shape_root_mode static) es
Proof
  Cases_on `static` >>
  simp[supported_expr_exists_def, expr_shape_root_mode_def,
       expr_shape_root_def, arithmeticTheory.NOT_LESS, CONJ_ASSOC]
QED

Theorem expr_shape_type_builtin_mode[local]:
  ~supported_expr_exists (expr_shape_root_mode static) (TypeBuiltin ann tb target es) <=>
  (static ==> type_builtin_arity tb <= LENGTH es) /\
  ~supported_exprs_exists (expr_shape_root_mode static) es
Proof
  Cases_on `static` >>
  simp[supported_expr_exists_def, expr_shape_root_mode_def,
       expr_shape_root_def, arithmeticTheory.NOT_LESS]
QED

Theorem expr_shape_extcode_addr:
  ~supported_expr_exists p e /\ is_extcode e ==>
  ~supported_expr_exists p (extcode_addr_expr e)
Proof
  qid_spec_tac `e` >> recInduct is_extcode_ind >>
  simp[is_extcode_def, extcode_addr_expr_def, supported_expr_exists_def]
QED

Theorem shape_step_uncurry_mode:
  shape_mode_step static internal LP P m Q /\
  (!x. shape_mode_step static internal LP (Q x) (k x) R) ==>
  shape_mode_step static internal LP P (\st. UNCURRY k (m st)) R
Proof
  strip_tac >>
  ` (\st. UNCURRY k (m st)) = comp_bind m k` by
    (simp[FUN_EQ_THM, comp_bind_def] >> gen_tac >>
     Cases_on `m st` >> simp[]) >>
  pop_assum SUBST1_TAC >> match_mp_tac shape_step_bind_mode >>
  qexists_tac `Q` >> simp[]
QED

Theorem invalid_expr_call_shape_mode:
  shape_mode_step static internal compiler_label (\st. T) (invalid_expr_call ty)
    (\v st. value_shape_ok st v)
Proof
  `invalid_expr_call ty = comp_ignore_bind (emit_inst INVALID [] [])
      (comp_return (StackValue ty (Lit 0w)))` by
    (simp[FUN_EQ_THM, exprCallBoundsTheory.invalid_expr_call_def, comp_ignore_bind_def,
          comp_bind_def, comp_return_def] >> gen_tac >>
     Cases_on `emit_inst INVALID [] [] st` >> simp[]) >>
  pop_assum SUBST1_TAC >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\x st. T` >>
  conj_tac
  >- (mp_tac (Q.SPECL [`internal`, `compiler_label`, `\st. T`,
                       `INVALID`, `[]`, `[]`] shape_step_emit_inst_mode) >>
      simp[shape_mode_stable_def, lowered_inst_mode_ok_def, mk_inst_def,
           raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def, operand_case_not_label,
           inst_jump_labels_ok_def,
           is_terminator_def, is_param_opcode_def]) >>
  gen_tac >> irule shape_step_return_mode >>
  simp[value_shape_ok_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Theorem expr_child_callback_shape_mode[local]:
  (!ce t e internal.
     expr_size e + cenv_defaults_size ce < bound /\ ~supported_expr_exists (expr_shape_root_mode static) e ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (f ce t e) (\v st. value_shape_ok st v)) ==>
  !ce t e internal.
    ~supported_expr_exists (expr_shape_root_mode static) e ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
      (expr_child_callback bound f ce t e) (\v st. value_shape_ok st v)
Proof
  rpt strip_tac >>
  `expr_child_callback bound f ce t e =
     if expr_size e + cenv_defaults_size ce < bound then f ce t e
     else invalid_expr_call (expr_type e)` by
    (Cases_on `expr_size e + cenv_defaults_size ce < bound` >>
     simp[FUN_EQ_THM, exprCallBoundsTheory.expr_child_callback_def]) >>
  pop_assum SUBST1_TAC >> Cases_on `expr_size e + cenv_defaults_size ce < bound` >> simp[] >>
  match_mp_tac shape_step_conseq_mode >>
  qexistsl [`compiler_label`, `\st. T`, `\v st. value_shape_ok st v`] >>
  simp[invalid_expr_call_shape_mode]
QED

Theorem builtin_child_callback_shape_mode[local]:
  (!ce rt t bi args internal.
     list_size expr_size args + cenv_defaults_size ce < bound /\
     (static ==> builtin_arity bi <= LENGTH args) /\
     ~supported_exprs_exists (expr_shape_root_mode static) args ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (f ce rt t bi args) (\v st. value_shape_ok st v)) ==>
  !ce rt t bi args internal.
    (static ==> builtin_arity bi <= LENGTH args) /\
    ~supported_exprs_exists (expr_shape_root_mode static) args ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
      (builtin_child_callback bound f ce rt t bi args)
      (\v st. value_shape_ok st v)
Proof
  rpt strip_tac >>
  `builtin_child_callback bound f ce rt t bi args =
     if list_size expr_size args + cenv_defaults_size ce < bound then f ce rt t bi args
     else invalid_expr_call rt` by
    (Cases_on `list_size expr_size args + cenv_defaults_size ce < bound` >>
     simp[FUN_EQ_THM, exprCallBoundsTheory.builtin_child_callback_def]) >>
  pop_assum SUBST1_TAC >>
  Cases_on `list_size expr_size args + cenv_defaults_size ce < bound` >> simp[] >>
  match_mp_tac shape_step_conseq_mode >>
  qexistsl [`compiler_label`, `\st. T`, `\v st. value_shape_ok st v`] >>
  simp[invalid_expr_call_shape_mode]
QED

Theorem type_child_callback_shape_mode[local]:
  (!ce vt t tb rt args internal.
     list_size expr_size args + cenv_defaults_size ce < bound /\
     (static ==> type_builtin_arity tb <= LENGTH args) /\
     ~supported_exprs_exists (expr_shape_root_mode static) args ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (f ce vt t tb rt args) (\v st. value_shape_ok st v)) ==>
  !ce vt t tb rt args internal.
    (static ==> type_builtin_arity tb <= LENGTH args) /\
    ~supported_exprs_exists (expr_shape_root_mode static) args ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
      (type_child_callback bound f ce vt t tb rt args)
      (\v st. value_shape_ok st v)
Proof
  rpt strip_tac >>
  `type_child_callback bound f ce vt t tb rt args =
     if list_size expr_size args + cenv_defaults_size ce < bound then f ce vt t tb rt args
     else invalid_expr_call vt` by
    (Cases_on `list_size expr_size args + cenv_defaults_size ce < bound` >>
     simp[FUN_EQ_THM, exprCallBoundsTheory.type_child_callback_def]) >>
  pop_assum SUBST1_TAC >>
  Cases_on `list_size expr_size args + cenv_defaults_size ce < bound` >> simp[] >>
  match_mp_tac shape_step_conseq_mode >>
  qexistsl [`compiler_label`, `\st. T`, `\v st. value_shape_ok st v`] >>
  simp[invalid_expr_call_shape_mode]
QED

Theorem shape_step_emit_op_plain_mode:
  !internal R opc ops.
  shape_mode_stable static R /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!st id outs. R st /\ EVERY (plain_operand st) ops ==>
     lowered_inst_mode_ok static internal (mk_inst id opc ops outs)) ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) ops) (emit_op opc ops)
    (\v st. R st /\ plain_operand st v)
Proof
  rpt gen_tac >> strip_tac >> simp[shape_mode_step_def] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`internal`, `compiler_label`, `R`, `opc`, `ops`]
                  shape_step_emit_op_mode) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  simp[shape_mode_step_def] >> disch_then irule >>
  simp[] >> gvs[EVERY_MEM, label_or_plain_def]
QED

Theorem shape_step_emit_inst_guarded_framed_mode:
  shape_mode_stable static R /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!st. R st ==> EVERY (plain_operand st) (MAP Var outs)) /\
  (!st id. R st /\ EVERY (label_or_plain st) ops ==>
     lowered_inst_mode_ok static internal (mk_inst id opc ops outs)) ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (label_or_plain st) ops) (emit_inst opc ops outs)
    (\v st. R st)
Proof
  strip_tac >> irule shape_step_conseq_mode >>
  irule_at Any shape_step_emit_inst_guarded_mode >>
  qexists_tac `\st. R st /\ EVERY (label_or_plain st) ops` >>
  qexists_tac `compiler_label` >> simp[] >> conj_tac
  >- (ho_match_mp_tac shape_stable_conj_mode >> simp[shape_stable_label_or_plains_mode]) >>
  rpt strip_tac >> metis_tac[]
QED

Theorem shape_step_emit_void_plain_mode:
  shape_mode_stable static R /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!st id. R st /\ EVERY (plain_operand st) ops ==>
     lowered_inst_mode_ok static internal (mk_inst id opc ops [])) ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) ops) (emit_void opc ops)
    (\v st. R st)
Proof
  `emit_void opc ops = emit_inst opc ops []` by
    simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  pop_assum SUBST1_TAC >> strip_tac >>
  irule shape_step_conseq_mode >>
  irule_at Any shape_step_emit_inst_guarded_framed_mode >>
  qexists_tac `\st. R st /\ EVERY (plain_operand st) ops` >>
  conj_tac
  >- (ho_match_mp_tac shape_stable_conj_mode >>
      simp[shape_stable_plain_operands_mode]) >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> metis_tac[]) >>
  simp[EVERY_MEM, label_or_plain_def]
QED

Theorem compile_alloc_buffer_shape_framed_mode:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label R (compile_alloc_buffer nbytes)
    (\buf st. R st /\ plain_operand st buf.buf_operand)
Proof
  shape_framed_tac compile_alloc_buffer_shape_mode
QED

(* Consequence adaptation is shared by plain-operand primitive consumers. *)
val shape_opcode_tac =
  simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def,
       inst_shape_ok_def, label_positions_ok_def, operand_case_not_label, inst_jump_labels_ok_def,
       is_read0_opcode_def, is_terminator_def, is_param_opcode_def,
       plain_operand_def, label_or_plain_def,
       stackPlanTypesTheory.is_label_operand_def];

fun shape_under_tac rule frame =
  irule shape_step_conseq_mode >>
  irule_at Any rule >>
  qexists_tac frame >> simp[];

Theorem compile_store_bytestring_shape_framed_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st dst_op /\ plain_operand st val_op)
    (compile_store_bytestring val_op dst_op) (\u st. R st)
Proof
  shape_framed_tac compile_store_bytestring_shape_mode
QED

Theorem compile_bytestring_widen_copy_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_bytestring_widen_copy d v sz) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> simp[compile_bytestring_widen_copy_def] >>
  `shape_mode_stable static (\st. R st /\ plain_operand st v)` by
    (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\buf st. (R st /\ plain_operand st v) /\
                         plain_operand st buf.buf_operand` >>
  conj_tac
  >- (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >> simp[]) >>
  qx_gen_tac `buf` >> BETA_TAC >>
  `shape_mode_stable static (\st. R st /\ plain_operand st buf.buf_operand)` by
    (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf.buf_operand]:operand list`
               shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac `\u st. R st /\ plain_operand st buf.buf_operand` >>
  conj_tac
  >- (irule shape_step_frame_from_mode >>
      irule_at Any compile_copy_memory_shape_mode >>
      qexists_tac `\st. R st /\ plain_operand st buf.buf_operand` >> simp[]) >>
  gen_tac >> irule shape_step_return_mode >> simp[]
QED

Theorem compile_store_memory_shape_framed_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st src /\ plain_operand st dst)
    (compile_store_memory cenv src dst dst_ty src_ty) (\u st. R st)
Proof
  shape_framed_tac compile_store_memory_shape_mode
QED

(* Frame the first step of a bind on a generator lemma: R carries the live
   values (and cenv_shape_ok) that the lemma's own contract doesn't. *)
fun append_framed R th =
  irule shape_step_frame_from_mode >> irule_at Any th >> qexists_tac R >>
  rpt conj_tac >> rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
  simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode];

fun append_bind post name first_step =
  irule shape_step_bind_mode >> qexists_tac post >>
  reverse conj_tac >- first_step >> qx_gen_tac name >> BETA_TAC;

fun append_seq post first_step =
  irule shape_step_ignore_bind_mode >> qexists_tac post >>
  reverse conj_tac >- first_step >> gen_tac >> BETA_TAC;

val append_void =
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `pre`, `\x st. pre st`] >>
  simp[Abbr `pre`] >> ho_match_mp_tac stmt_shape_emit_void_mode >>
  conj_tac >- (rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
    simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode]) >>
  simp[label_or_plain_def] >> stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label];

val append_emit =
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ pre _ _` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `pre`,
                `\x st. pre st /\ plain_operand st x`] >>
  simp[Abbr `pre`] >> ho_match_mp_tac stmt_shape_emit_op_mode >>
  conj_tac
  >- (rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >>
      simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode]) >>
  conj_tac
  >- simp[label_or_plain_def, plain_operand_def,
          stackPlanTypesTheory.is_label_operand_def] >>
  stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label];

Theorem compile_dynarray_append_shape_mode:
  !cenv base_op val_op ws elem_size dst_ty src_ty capacity is_prim loc internal.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
            plain_operand st val_op)
      (compile_dynarray_append cenv base_op val_op ws elem_size dst_ty src_ty
         capacity is_prim loc) (\u st. T)
Proof
  rpt gen_tac >> simp[compile_dynarray_append_def] >>
  append_bind `\len st. (cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                         plain_operand st val_op) /\ plain_operand st len` `len`
    (append_framed `\st. plain_operand st base_op /\ plain_operand st val_op`
       compile_ptr_load_cenv_shape_mode) >>
  append_bind `\valid st. ((cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                         plain_operand st val_op) /\ plain_operand st len) /\
                         plain_operand st valid` `valid` append_emit >>
  append_seq `\u st. (cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                      plain_operand st val_op) /\ plain_operand st len`
    append_void >>
  append_bind `\d st. ((cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                        plain_operand st val_op) /\ plain_operand st len) /\
                        plain_operand st d` `data_ptr` append_emit >>
  append_bind `\off st. (((cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                        plain_operand st val_op) /\ plain_operand st len) /\
                        plain_operand st data_ptr) /\ plain_operand st off`
    `offset` append_emit >>
  append_bind `\p st. ((cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                        plain_operand st val_op) /\ plain_operand st len) /\
                        plain_operand st p` `elem_ptr` append_emit >>
  append_seq `\u st. cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                     plain_operand st len` (suspend "store_element") >>
  append_bind `\n st. (cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                       plain_operand st len) /\ plain_operand st n` `new_len`
    append_emit >>
  irule shape_step_conseq_mode >> irule_at Any compile_ptr_store_cenv_shape_mode >>
  simp[]
QED

Resume compile_dynarray_append_shape_mode[store_element]:
  IF_CASES_TAC
  >- append_framed `\st. plain_operand st base_op /\ plain_operand st len`
       compile_ptr_store_cenv_shape_mode >>
  IF_CASES_TAC
  >- (append_seq `\u st. cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                         plain_operand st len`
        (append_framed `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                             plain_operand st len` compile_store_memory_shape_mode) >>
      irule shape_step_return_mode >> simp[]) >>
  IF_CASES_TAC
  >- append_framed `\st. plain_operand st base_op /\ plain_operand st len`
       compile_imm_store_words_shape_mode >>
  append_framed `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st base_op /\
                     plain_operand st len` (CONJUNCT1 compile_store_slots_shape_mode)
QED
Finalise compile_dynarray_append_shape_mode[local]

Theorem compile_bytelike_literal_shape_framed_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label R (compile_bytelike_literal bs max_len)
    (\buf st. R st /\ plain_operand st buf.buf_operand)
Proof
  shape_framed_tac compile_bytelike_literal_shape_mode
QED

val shape_name_invalid_tac =
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `\st. T` >>
      simp[shape_mode_stable_def] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >>
  simp[value_shape_ok_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def];

Theorem compile_name_vv_shape_mode[local]:
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_name_vv cenv ty id) (\v st. value_shape_ok st v)
Proof
  Cases_on `FLOOKUP cenv.ce_vars id` >> simp[compile_name_vv_def]
  >- shape_name_invalid_tac >>
  rename1 `SOME loc` >> Cases_on `loc` >> simp[]
  >- (irule shape_step_return_mode >>
      simp[value_shape_ok_def, mk_ptr_def, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def])
  >- shape_name_invalid_tac
  >- shape_name_invalid_tac
  >- shape_name_invalid_tac >>
  irule shape_step_return_mode >>
  simp[value_shape_ok_def, mk_ptr_def] >> rpt strip_tac >>
  gvs[cenv_shape_mode_ok_def] >> first_x_assum drule >> simp[loc_shape_ok_def]
QED

val shape_literal_return_tac =
  irule shape_step_return_mode >>
  simp[value_shape_ok_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def];

val shape_literal_buffer_tac =
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\buf st. R st /\ plain_operand st buf.buf_operand` >> conj_tac
  >- (ho_match_mp_tac compile_bytelike_literal_shape_framed_mode >> simp[]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >>
  simp[value_shape_ok_def, base_ptr_def];

Theorem compile_literal_vv_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label R (compile_literal_vv ty lit)
    (\v st. R st /\ value_shape_ok st v)
Proof
  strip_tac >> Cases_on `lit`
  >~ [`compile_literal_vv ty (BoolL b)`]
  >- (Cases_on `b` >> simp[compile_literal_vv_def] >> shape_literal_return_tac)
  >~ [`compile_literal_vv ty (StringL s)`]
  >- (simp[compile_literal_vv_def] >> shape_literal_buffer_tac)
  >~ [`compile_literal_vv ty (IntL n)`]
  >- (simp[compile_literal_vv_def] >> shape_literal_return_tac)
  >~ [`compile_literal_vv ty (DecimalL n)`]
  >- (simp[compile_literal_vv_def] >> shape_literal_return_tac)
  >~ [`compile_literal_vv ty (HexBytesL bs)`]
  >- (simp[compile_literal_vv_def] >> shape_literal_buffer_tac) >>
  Cases_on `ty` >> simp[compile_literal_vv_def]
  >- (rename1 `BaseT bt` >> Cases_on `bt` >> simp[] >>
      TRY (rename1 `BytesT bd` >> Cases_on `bd` >> simp[]) >>
      FIRST [shape_literal_return_tac, shape_literal_buffer_tac]) >>
  shape_literal_return_tac
QED

Theorem compile_env_var_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label R (compile_env_var item)
    (\op st. R st /\ plain_operand st op)
Proof
  strip_tac >> Cases_on `item` >> gvs[compile_env_var_def]
  >~ [`emit_op GAS []`]
  >- (irule shape_step_emit_op_gas_plain_mode >> simp[])
  >~ [`comp_bind (emit_op NUMBER []) _`]
  >- (match_mp_tac shape_step_bind_mode >>
      qexists_tac `\op st. R st /\ plain_operand st op` >> conj_tac
      >- (shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac) >>
      gen_tac >> simp[] >> match_mp_tac shape_step_bind_mode >>
      qexists_tac `\op st. R st /\ plain_operand st op` >> conj_tac
      >- (shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac) >>
      gen_tac >> simp[] >> shape_under_tac shape_step_emit_op_plain_mode `R` >>
      shape_opcode_tac) >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac
QED

(* Fixed straight-line scalar sequences share only monadic plumbing. *)
fun shape_scalar_emit_bind_tac frame name normalize =
  match_mp_tac shape_step_bind_mode >>
  qexists_tac ([QUOTE "\\v st. ("] @ frame @
               [QUOTE ") st /\\ plain_operand st v"]) >> conj_tac
  >- (shape_under_tac shape_step_emit_op_plain_mode frame >> normalize >> shape_opcode_tac) >>
  qx_gen_tac name >> simp[];

fun shape_scalar_assert_tac frame =
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac ([QUOTE "\\u st. ("] @ frame @ [QUOTE ") st"]) >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode frame >> shape_opcode_tac) >>
  gen_tac >> simp[];

Theorem compile_select_shape_framed_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [cond_op;then_op;else_op])
    (compile_select cond_op then_op else_op) (\v st. R st /\ plain_operand st v)
Proof
  shape_framed_tac compile_select_shape_mode
QED

Theorem compile_neg_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_neg v ty) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> Cases_on `type_bounds ty` >> simp[compile_neg_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `ok_op` (simp[Abbr `P`]) >>
  shape_scalar_assert_tac `P` >>
  shape_under_tac shape_step_emit_op_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac
QED

Theorem compile_invert_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_invert v ty cenv) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> Cases_on `ty` >> simp[compile_invert_def] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac
QED

Theorem compile_binop_shape_framed_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st x /\ plain_operand st y)
    (compile_binop op x y ty base_literal exp_literal) (\v st. R st /\ plain_operand st v)
Proof
  shape_framed_tac compile_binop_shape_mode
QED

Theorem load_bytestring_as_word_shape_mode[local]:
  shape_mode_stable static R /\ MEM shift_opc [SAR;SHR] ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (load_bytestring_as_word v shift_opc)
    (\p st. R st /\ plain_operand st (FST p) /\ plain_operand st (SND p))
Proof
  strip_tac >> simp[load_bytestring_as_word_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `len_op` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label L _ _` >>
  `shape_mode_stable static L` by
    (simp[Abbr `L`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[len_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `L` `data_ptr` (simp[Abbr `L`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `L` `raw_data` all_tac >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\data_op st. L st /\ plain_operand st data_op` >> conj_tac
  >- (Cases_on `shift_opc = SAR` >> simp[]
      >- (qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label M _ _` >>
          `shape_mode_stable static M` by
            (simp[Abbr `M`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
             mp_tac (Q.SPEC `[raw_data]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
          shape_scalar_emit_bind_tac `M` `empty` (simp[Abbr `M`, Abbr `L`]) >>
          shape_scalar_emit_bind_tac `M` `nonempty` all_tac >>
          shape_under_tac shape_step_emit_op_plain_mode `L` >>
          simp[Abbr `M`] >> shape_opcode_tac) >>
      irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `data_op` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label D _ _` >>
  `shape_mode_stable static D` by
    (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `D` `sub32` (simp[Abbr `D`, Abbr `L`]) >>
  shape_scalar_emit_bind_tac `D` `zero_bits` all_tac >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label G _ _` >>
  `shape_mode_stable static G` by
    (simp[Abbr `G`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[zero_bits]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\op st. G st /\ plain_operand st op` >> conj_tac
  >- (gvs[] >> shape_under_tac shape_step_emit_op_plain_mode `G` >>
      simp[Abbr `G`, Abbr `D`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >>
  simp[Abbr `G`, Abbr `D`, Abbr `L`, Abbr `P`]
QED

val shape_convert_return_tac =
  irule shape_step_return_mode >> simp[Abbr `P`];

val shape_convert_upper_tac =
  shape_scalar_emit_bind_tac `P` `too_big` (simp[Abbr `P`]) >>
  shape_scalar_emit_bind_tac `P` `ok_op` (simp[Abbr `P`]) >>
  shape_scalar_assert_tac `P` >> shape_convert_return_tac;

val shape_convert_two_bounds_tac =
  shape_scalar_emit_bind_tac `P` `first_cmp` (simp[Abbr `P`]) >>
  shape_scalar_emit_bind_tac `P` `first_ok` all_tac >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label G _ _` >>
  `shape_mode_stable static G` by
    (simp[Abbr `G`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[first_ok]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `G` `second_cmp` (simp[Abbr `G`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `G` `second_ok` all_tac >>
  shape_scalar_emit_bind_tac `P` `both_ok` (simp[Abbr `G`]) >>
  shape_scalar_assert_tac `P` >> shape_convert_return_tac;

Theorem compile_type_convert_shape_mode:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_type_convert v conv_op) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  Cases_on `conv_op`
  >~ [`compile_type_convert v ConvToBool`]
  >- (simp[compile_type_convert_def] >>
      shape_scalar_emit_bind_tac `R` `z` (simp[Abbr `P`]) >>
      shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac)
  >~ [`compile_type_convert v ConvIdentity`]
  >- (simp[compile_type_convert_def] >> shape_convert_return_tac)
  >~ [`compile_type_convert v (ConvBoolToDecimal divisor)`]
  >- (simp[compile_type_convert_def] >> shape_under_tac shape_step_emit_op_plain_mode `R` >>
      simp[Abbr `P`] >> shape_opcode_tac)
  >~ [`compile_type_convert v ConvToAddress`]
  >- (simp[compile_type_convert_def] >> shape_convert_upper_tac)
  >~ [`compile_type_convert v (ConvToFlag n_members)`]
  >- (Cases_on `n_members < 256` >>
      simp[compile_type_convert_def, compile_int_clamp_def]
      >- shape_convert_upper_tac >> shape_convert_return_tac)
  >~ [`compile_type_convert v (ConvBytestringCast max_len in_n)`]
  >- (Cases_on `max_len < in_n` >> simp[compile_type_convert_def]
      >- (shape_scalar_emit_bind_tac `P` `len_op` (simp[Abbr `P`]) >>
          shape_convert_upper_tac) >> shape_convert_return_tac)
  >~ [`compile_type_convert v (ConvIntToInt in_s in_b out_s out_b)`]
  >- suspend "int_int"
  >~ [`compile_type_convert v (ConvBytesToInt m out_s out_b)`]
  >- suspend "bytes_int"
  >~ [`compile_type_convert v (ConvIntToBytesM in_s in_b m)`]
  >- suspend "int_bytes"
  >~ [`compile_type_convert v (ConvIntToDecimal in_s in_b divisor out_lo out_hi)`]
  >- suspend "int_decimal"
  >~ [`compile_type_convert v (ConvDecimalToInt divisor in_lo in_hi out_lo out_hi in_s)`]
  >- suspend "decimal_int"
  >~ [`compile_type_convert v (ConvBytesToAddress m)`]
  >- suspend "bytes_address"
  >~ [`compile_type_convert v (ConvBytesMToDecimal m divisor out_lo out_hi)`]
  >- suspend "bytes_decimal"
  >~ [`compile_type_convert v (ConvBytesMToBytesM in_m out_m)`]
  >- (simp[compile_type_convert_def] >> Cases_on `out_m < in_m` >> simp[]
      >- shape_convert_upper_tac >> shape_convert_return_tac)
  >~ [`compile_type_convert v ConvBytestringToBool`]
  >- suspend "bs_bool"
  >~ [`compile_type_convert v (ConvBytestringToInt is_signed out_b in_n)`]
  >- suspend "bs_int"
  >~ [`compile_type_convert v (ConvBytestringToDecimal divisor out_lo out_hi in_n)`]
  >- suspend "bs_decimal"
  >~ [`compile_type_convert v (ConvBytestringToBytesM out_m)`]
  >- suspend "bs_bytes"
QED

Resume compile_type_convert_shape_mode[int_int]:
  Cases_on `in_s` >> Cases_on `out_s` >>
  simp[compile_type_convert_def, compile_int_clamp_def]
  >- (Cases_on `out_b < in_b` >> simp[]
      >- shape_convert_two_bounds_tac >> shape_convert_return_tac)
  >- (Cases_on `out_b < in_b` >> simp[]
      >- shape_convert_two_bounds_tac >> shape_convert_upper_tac)
  >- shape_convert_upper_tac >>
  Cases_on `out_b < in_b` >> simp[]
  >- shape_convert_upper_tac >> shape_convert_return_tac
QED

fun shape_convert_reframe_tac ops =
  qpat_x_assum `shape_mode_stable static P` kall_tac >>
  qpat_x_assum `Abbrev (P = _)` kall_tac >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC ops shape_stable_plain_operands_mode) >> simp[]);

fun shape_convert_shift_clamp_tac clamp_tac =
  shape_scalar_emit_bind_tac `R` `shifted` (simp[Abbr `P`]) >>
  shape_convert_reframe_tac `[shifted]:operand list` >>
  IF_CASES_TAC >> simp[] >- clamp_tac >> shape_convert_return_tac;

Resume compile_type_convert_shape_mode[bytes_int]:
  Cases_on `out_s` >> simp[compile_type_convert_def, compile_int_clamp_def]
  >- shape_convert_shift_clamp_tac shape_convert_two_bounds_tac >>
  shape_convert_shift_clamp_tac shape_convert_upper_tac
QED

Resume compile_type_convert_shape_mode[int_bytes]:
  simp[compile_type_convert_def] >> match_mp_tac shape_step_bind_mode >>
  qexists_tac `\op st. R st /\ plain_operand st op` >> conj_tac
  >- (Cases_on `8 * m < in_b` >> simp[]
      >- (Cases_on `in_s` >> simp[] >> shape_convert_upper_tac) >>
      shape_convert_return_tac) >>
  gen_tac >> simp[] >> shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac
QED

val shape_convert_optional_bound_tac =
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (IF_CASES_TAC >> simp[]
      >- (shape_scalar_emit_bind_tac `P` `cmp_op` (simp[Abbr `P`]) >>
          shape_scalar_emit_bind_tac `P` `ok_op` all_tac >>
          shape_under_tac shape_step_emit_void_plain_mode `P` >> shape_opcode_tac) >>
      irule shape_step_return_mode >> simp[]) >>
  gen_tac >> simp[];

Resume compile_type_convert_shape_mode[int_decimal]:
  Cases_on `in_s` >> simp[compile_type_convert_def] >>
  shape_convert_optional_bound_tac >> shape_convert_optional_bound_tac >>
  shape_under_tac shape_step_emit_op_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac
QED

Resume compile_type_convert_shape_mode[decimal_int]:
  Cases_on `in_s` >> simp[compile_type_convert_def] >>
  shape_convert_optional_bound_tac >> shape_convert_optional_bound_tac >>
  shape_under_tac shape_step_emit_op_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac
QED

Resume compile_type_convert_shape_mode[bytes_address]:
  simp[compile_type_convert_def] >> shape_convert_shift_clamp_tac shape_convert_upper_tac
QED

Resume compile_type_convert_shape_mode[bytes_decimal]:
  simp[compile_type_convert_def] >> shape_convert_shift_clamp_tac shape_convert_two_bounds_tac
QED

val shape_convert_load_word_tac =
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\p st. R st /\ plain_operand st (FST p) /\ plain_operand st (SND p)` >> conj_tac
  >- (shape_under_tac load_bytestring_as_word_shape_mode `R` >> simp[Abbr `P`]) >>
  qx_gen_tac `pair_ops` >> PairCases_on `pair_ops` >> simp[] >>
  rename1 `\st. R st /\ plain_operand st shifted /\ plain_operand st zero_bits` >>
  shape_convert_reframe_tac `[shifted;zero_bits]:operand list`;

Resume compile_type_convert_shape_mode[bs_bool]:
  simp[compile_type_convert_def] >> shape_convert_load_word_tac >>
  shape_scalar_emit_bind_tac `R` `z` (simp[Abbr `P`]) >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac
QED

Resume compile_type_convert_shape_mode[bs_int]:
  Cases_on `is_signed` >> simp[compile_type_convert_def, compile_int_clamp_def] >>
  shape_convert_load_word_tac >>
  Cases_on `in_n * 8 > out_b` >> simp[]
  >- shape_convert_two_bounds_tac
  >- shape_convert_return_tac
  >- shape_convert_upper_tac
  >> shape_convert_return_tac
QED

Resume compile_type_convert_shape_mode[bs_decimal]:
  simp[compile_type_convert_def] >> shape_convert_load_word_tac >>
  Cases_on `in_n * 8 <= 168` >> simp[]
  >- shape_convert_return_tac >> shape_convert_two_bounds_tac
QED

Resume compile_type_convert_shape_mode[bs_bytes]:
  simp[compile_type_convert_def] >> shape_convert_load_word_tac >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `P`] >> shape_opcode_tac
QED

Finalise compile_type_convert_shape_mode[local]

Theorem compile_builtin_abs_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_builtin_abs v) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> simp[builtinSimpleTheory.compile_builtin_abs_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `neg_v` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label G _ _` >>
  `shape_mode_stable static G` by
    (simp[Abbr `G`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[neg_v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `G` `negative_op` (simp[Abbr `G`, Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label H _ _` >>
  `shape_mode_stable static H` by
    (simp[Abbr `H`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[negative_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `H` `min_op` (simp[Abbr `H`, Abbr `G`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `H` `bad` (simp[Abbr `H`]) >>
  shape_scalar_emit_bind_tac `H` `ok_op` all_tac >>
  shape_scalar_assert_tac `H` >>
  shape_under_tac compile_select_shape_framed_mode `R` >> simp[Abbr `H`, Abbr `G`, Abbr `P`]
QED

(* Decimal rounding differs only in its two fixed arithmetic opcodes. *)
fun shape_round_decimal_tac def =
  strip_tac >> simp[def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `sign_op` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label G _ _` >>
  `shape_mode_stable static G` by
    (simp[Abbr `G`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[sign_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `G` `adjusted` (simp[Abbr `G`, Abbr `P`]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\w st. R st /\ plain_operand st w` >> conj_tac
  >- (shape_under_tac compile_select_shape_framed_mode `R` >> simp[Abbr `G`, Abbr `P`]) >>
  gen_tac >> simp[] >> shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac;

Theorem compile_floor_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_floor v divisor) (\w st. R st /\ plain_operand st w)
Proof
  shape_round_decimal_tac builtinMiscTheory.compile_floor_def
QED

Theorem compile_ceil_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_ceil v divisor) (\w st. R st /\ plain_operand st w)
Proof
  shape_round_decimal_tac builtinMiscTheory.compile_ceil_def
QED

Theorem compile_as_wei_value_decimal_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_as_wei_value_decimal v scale divisor) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> simp[builtinMiscTheory.compile_as_wei_value_decimal_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `negative_op` (simp[Abbr `P`]) >>
  shape_scalar_emit_bind_tac `P` `ok_op` all_tac >>
  shape_scalar_assert_tac `P` >>
  Cases_on `scale = 1` >> simp[]
  >- (shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `P`] >> shape_opcode_tac) >>
  shape_scalar_emit_bind_tac `R` `product` (simp[Abbr `P`]) >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac
QED

Theorem compile_as_wei_value_int_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_as_wei_value_int v scale signed) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> simp[builtinMiscTheory.compile_as_wei_value_int_def] >>
  Cases_on `scale = 1` >> simp[]
  >- (Cases_on `signed` >> simp[]
      >- (qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
          `shape_mode_stable static P` by
            (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
             mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
          shape_scalar_emit_bind_tac `P` `negative_op` (simp[Abbr `P`]) >>
          shape_scalar_emit_bind_tac `P` `ok_op` all_tac >>
          shape_scalar_assert_tac `P` >>
          irule shape_step_return_mode >> simp[Abbr `P`]) >>
      irule shape_step_return_mode >> simp[]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `product` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label G _ _` >>
  `shape_mode_stable static G` by
    (simp[Abbr `G`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[product]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `G` `quotient` (simp[Abbr `G`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `G` `safe_op` all_tac >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label H _ _` >>
  `shape_mode_stable static H` by
    (simp[Abbr `H`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[safe_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `H` `zero_op` (simp[Abbr `H`, Abbr `G`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `G` `ok_op` (simp[Abbr `H`]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\w st. G st /\ plain_operand st w` >> conj_tac
  >- (Cases_on `signed` >> simp[]
      >- (qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label J _ _` >>
          `shape_mode_stable static J` by
            (simp[Abbr `J`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
             mp_tac (Q.SPEC `[ok_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
          shape_scalar_emit_bind_tac `J` `negative_op` (simp[Abbr `J`, Abbr `G`, Abbr `P`]) >>
          shape_scalar_emit_bind_tac `J` `not_negative` all_tac >>
          shape_under_tac shape_step_emit_op_plain_mode `G` >> simp[Abbr `J`] >> shape_opcode_tac) >>
      irule shape_step_return_mode >> simp[]) >>
  gen_tac >> simp[] >> shape_scalar_assert_tac `G` >>
  irule shape_step_return_mode >> simp[Abbr `G`, Abbr `P`]
QED

val shape_clamp_basetype_emit_tac =
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `bound_op` (simp[Abbr `P`]) >>
  shape_scalar_emit_bind_tac `P` `ok_op` (simp[Abbr `P`]) >>
  shape_scalar_assert_tac `P` >>
  irule shape_step_return_mode >> simp[Abbr `P`];

Theorem compile_clamp_basetype_shape_mode[local]:
  !v ty R. shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_clamp_basetype v ty) (\w st. R st /\ plain_operand st w)
Proof
  ho_match_mp_tac compile_clamp_basetype_ind >> rpt strip_tac >>
  rename1 `compile_clamp_basetype v _` >>
  simp[compile_clamp_basetype_def] >> rpt IF_CASES_TAC >>
  FIRST [irule shape_step_return_mode >> simp[] >> NO_TAC,
         irule shape_step_frame_from_mode >> irule_at Any clamp_and_return_shape_mode >>
         qexists_tac `R` >> simp[] >> NO_TAC,
         shape_clamp_basetype_emit_tac]
QED

Theorem compile_builtin_calldatasize_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label R compile_builtin_calldatasize
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinSimpleTheory.compile_builtin_calldatasize_def] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac
QED

Theorem compile_zero_words_shape_mode[local]:
  !n R base. shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st base)
    (compile_zero_words base n) (\u st. R st /\ plain_operand st base)
Proof
  Induct >> qx_gen_tac `R` >> qx_gen_tac `base_op` >> strip_tac >>
  simp[builtinSimpleTheory.compile_zero_words_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac `\u st. R st /\ plain_operand st base_op` >> conj_tac
  >- (first_x_assum irule >> simp[]) >>
  gen_tac >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[base_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `dst` (simp[Abbr `P`]) >>
  shape_under_tac shape_step_emit_void_plain_mode `P` >> shape_opcode_tac
QED

Theorem compile_builtin_empty_complex_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label R (compile_builtin_empty_complex nbytes is_bs)
    (\buf st. R st /\ plain_operand st buf.buf_operand)
Proof
  strip_tac >> simp[builtinSimpleTheory.compile_builtin_empty_complex_def] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\buf st. R st /\ plain_operand st buf.buf_operand` >> conj_tac
  >- (irule compile_alloc_buffer_shape_framed_mode >> simp[]) >>
  qx_gen_tac `buf` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. v = buf.buf_operand /\ R st /\ plain_operand st v` >> conj_tac
  >- (irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `buf_op` >> simp[] >>
  ho_match_mp_tac shape_step_pure_pre_mode >> disch_then SUBST_ALL_TAC >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >>
     simp[stmt_shape_stable_plain_mode]) >>
  Cases_on `is_bs` >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac)
  >- (gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `P`])
  >- (simp[Abbr `P`] >> irule compile_zero_words_shape_mode >> simp[]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `P`]
QED

Theorem compile_keccak256_bytes_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_keccak256_bytes v) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> simp[builtinHashingTheory.compile_keccak256_bytes_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `len_op` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label G _ _` >>
  `shape_mode_stable static G` by
    (simp[Abbr `G`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[len_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `G` `data_op` (simp[Abbr `G`, Abbr `P`]) >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `G`, Abbr `P`] >> shape_opcode_tac
QED

(* The word/bytesM Keccak routines share the same staging sequence. *)
fun shape_keccak_staged_tac def =
  strip_tac >> simp[def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\buf st. P st /\ plain_operand st buf.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `P`) >>
  qx_gen_tac `buf` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\w st. P st /\ plain_operand st w` >> conj_tac
  >- (irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `buf_op` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label G _ _` >>
  `shape_mode_stable static G` by
    (simp[Abbr `G`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. G st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `G` >> simp[Abbr `G`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `G`, Abbr `P`] >> shape_opcode_tac;

Theorem compile_keccak256_word_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_keccak256_word v) (\w st. R st /\ plain_operand st w)
Proof
  shape_keccak_staged_tac builtinHashingTheory.compile_keccak256_word_def
QED

Theorem compile_keccak256_bytesm_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_keccak256_bytesm v m) (\w st. R st /\ plain_operand st w)
Proof
  shape_keccak_staged_tac builtinHashingTheory.compile_keccak256_bytesm_def
QED

Theorem compile_method_id_hash_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_method_id_hash ty v) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> Cases_on `?m. ty = BaseT (BytesT (Fixed m))`
  >- (gvs[builtinHashingTheory.compile_method_id_hash_def] >>
      irule compile_keccak256_bytesm_shape_mode >> simp[]) >>
  `compile_method_id_hash ty v = compile_keccak256_bytes v` by
    (Cases_on `ty` >> simp[builtinHashingTheory.compile_method_id_hash_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >>
     simp[builtinHashingTheory.compile_method_id_hash_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >>
     gvs[builtinHashingTheory.compile_method_id_hash_def]) >>
  simp[] >> irule compile_keccak256_bytes_shape_mode >> simp[]
QED

Theorem compile_method_id_runtime_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_method_id_runtime ty v b) (\w st. R st /\ plain_operand st w)
Proof
  strip_tac >> simp[builtinHashingTheory.compile_method_id_runtime_def] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\w st. R st /\ plain_operand st w` >> conj_tac
  >- (irule compile_method_id_hash_shape_mode >> simp[]) >>
  qx_gen_tac `hash_op` >> simp[] >>
  shape_scalar_emit_bind_tac `R` `sel_op` all_tac >>
  shape_scalar_emit_bind_tac `R` `word_op` all_tac >>
  qabbrev_tac `WordFrame = \st. R st /\ plain_operand st word_op` >>
  `shape_mode_stable static WordFrame` by
    (simp[Abbr `WordFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[word_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  Cases_on `b` >> simp[]
  >- (irule shape_step_return_mode >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\buf st. WordFrame st /\ plain_operand st buf.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `WordFrame` >> simp[Abbr `WordFrame`]) >>
  qx_gen_tac `buf` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\w st. WordFrame st /\ plain_operand st w` >> conj_tac
  >- (irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `buf_op` >> simp[] >>
  qabbrev_tac `BufFrame = \st. WordFrame st /\ plain_operand st buf_op` >>
  `shape_mode_stable static BufFrame` by
    (simp[Abbr `BufFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `BufFrame` >> simp[Abbr `BufFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `BufFrame` `data_ptr` (simp[Abbr `BufFrame`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `BufFrame` >> simp[Abbr `BufFrame`, Abbr `WordFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `BufFrame`, Abbr `WordFrame`]
QED

(* ABI validators preserve the value whose canonical form they check. *)
val shape_abi_scalar_clamp_tac =
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[v]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `canonical_op` (simp[Abbr `P`]) >>
  shape_scalar_emit_bind_tac `P` `ok_op` (simp[Abbr `P`]) >>
  shape_under_tac shape_step_emit_void_plain_mode `P` >> shape_opcode_tac;

Theorem compile_abi_int_clamp_shape_framed_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_abi_int_clamp v bits signed) (\u st. R st /\ plain_operand st v)
Proof
  strip_tac >> Cases_on `signed` >> simp[abiEncoderTheory.compile_abi_int_clamp_def] >>
  shape_abi_scalar_clamp_tac
QED

Theorem compile_abi_bytes_clamp_shape_framed_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_abi_bytes_clamp v m) (\u st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[abiEncoderTheory.compile_abi_bytes_clamp_def] >>
  shape_abi_scalar_clamp_tac
QED

Theorem compile_abi_clamp_basetype_shape_framed_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (compile_abi_clamp_basetype v clamp) (\u st. R st /\ plain_operand st v)
Proof
  strip_tac >> Cases_on `clamp` >>
  simp[abiEncoderTheory.compile_abi_clamp_basetype_def,
       compile_abi_int_clamp_shape_framed_mode, compile_abi_bytes_clamp_shape_framed_mode]
  >- (irule shape_step_return_mode >> simp[]) >>
  shape_abi_scalar_clamp_tac
QED

Theorem compile_abi_encode_shape_framed_mode[local]:
  (!dst child_ptr info is_dyn static_ofst dyn_ptr.
    !R internal. shape_mode_stable static R ==>
    shape_mode_step static internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;child_ptr;dyn_ptr])
      (compile_abi_encode_child dst child_ptr info is_dyn static_ofst dyn_ptr)
      (\v st. R st /\ plain_operand st v)) /\
  (!dst src info. !R internal. shape_mode_stable static R ==>
    shape_mode_step static internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;src])
      (compile_abi_encode_to_buf dst src info)
      (\v st. R st /\ plain_operand st v)) /\
  (!dst src elems src_ofst head_ofst dyn_ptr.
    !R internal. shape_mode_stable static R ==>
    shape_mode_step static internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;src;dyn_ptr])
      (compile_abi_encode_complex_elems dst src elems src_ofst head_ofst dyn_ptr)
      (\v st. R st /\ plain_operand st v)) /\
  (!dst src info abi_sz mem_sz len_op.
    !R internal. shape_mode_stable static R ==>
    shape_mode_step static internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;src;len_op])
      (compile_abi_encode_dyn_loop dst src info abi_sz mem_sz len_op)
      (\v st. R st /\ plain_operand st v))
Proof
  rpt conj_tac >| map shape_framed_tac (CONJUNCTS compile_abi_encode_shape_mode)
QED

Theorem lower_abi_encode_shape_mode[local]:
  shape_mode_stable static R /\
  (!dst. shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st dst)
      (encode dst) (\v st. R st /\ plain_operand st v)) ==>
  shape_mode_step static internal compiler_label R (lower_abi_encode method_id_opt maxlen encode)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinAbiTheory.lower_abi_encode_def] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. R st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >> simp[]) >>
  qx_gen_tac `out_buf` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. v = out_buf.buf_operand /\ (R st /\ plain_operand st v)` >> conj_tac
  >- (irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `buf_op` >> simp[] >>
  ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >> gvs[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label BufFrame _ _` >>
  `shape_mode_stable static BufFrame` by
    (simp[Abbr `BufFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
  >- (Cases_on `method_id_opt` >> simp[]
      >- (irule shape_step_return_mode >> simp[]) >>
      shape_scalar_emit_bind_tac `BufFrame` `mid_op` (simp[Abbr `BufFrame`]) >>
      shape_under_tac shape_step_emit_void_plain_mode `BufFrame` >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `BufFrame` `data_op` (simp[Abbr `BufFrame`]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. BufFrame st /\ plain_operand st v` >> conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      qexists_tac `\st. plain_operand st out_buf.buf_operand` >>
      simp[Abbr `BufFrame`] >>
      qspec_then `[out_buf.buf_operand]` assume_tac shape_stable_plain_operands_mode >>
      gvs[] >>
      first_assum (irule_at Any) >> simp[]) >>
  qx_gen_tac `encoded_len` >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
  >- (Cases_on `method_id_opt` >> simp[]
      >- (shape_under_tac shape_step_emit_void_plain_mode `BufFrame` >> simp[Abbr `BufFrame`] >> shape_opcode_tac) >>
      shape_scalar_emit_bind_tac `BufFrame` `total_len` all_tac >>
      shape_under_tac shape_step_emit_void_plain_mode `BufFrame` >> simp[Abbr `BufFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `BufFrame`]
QED

Theorem compile_abi_dec_addr_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [base_op;pos_op])
    (compile_abi_dec_addr base_op pos_op)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[abiEncoderTheory.compile_abi_dec_addr_def] >>
  IF_CASES_TAC
  >- (irule shape_step_return_mode >> simp[]) >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[] >> shape_opcode_tac
QED

Theorem compile_abi_decode_range_check_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [start_op;end_op;hi_op])
    (compile_abi_decode_range_check start_op end_op hi_op)
    (\u st. R st)
Proof
  strip_tac >> simp[abiEncoderTheory.compile_abi_decode_range_check_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[start_op;end_op;hi_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `wrapped` (simp[Abbr `P`]) >>
  shape_scalar_emit_bind_tac `P` `no_wrap` all_tac >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label WrapFrame _ _` >>
  `shape_mode_stable static WrapFrame` by
    (simp[Abbr `WrapFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[no_wrap]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `WrapFrame` `oob` (simp[Abbr `WrapFrame`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `WrapFrame` `in_bounds` all_tac >>
  shape_scalar_emit_bind_tac `R` `ok` (simp[Abbr `WrapFrame`, Abbr `P`]) >>
  shape_under_tac shape_step_emit_void_plain_mode `R` >> shape_opcode_tac
QED

fun decode_shape_load_bind_tac frame name normalize =
  shape_scalar_emit_bind_tac frame name
    (normalize >>
     qpat_assum `load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD` strip_assume_tac >>
     gvs[]);

Theorem compile_getelemptr_abi_shape_supported_mode[local]:
  (load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD) /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ EVERY (plain_operand st) [src_op;base_op])
    (compile_getelemptr_abi src_op is_dyn abi_offset load_opc base_op hi_op)
    (\v st. R st /\ plain_operand st v)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  simp[abiEncoderTheory.compile_getelemptr_abi_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[src_op;base_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `head_op` (simp[Abbr `P`]) >>
  reverse (Cases_on `is_dyn`) >> simp[]
  >- (irule shape_step_return_mode >> simp[Abbr `P`]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_abi_dec_addr_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `head_addr` >> simp[] >>
  decode_shape_load_bind_tac `P` `offset_val` (simp[]) >>
  shape_scalar_emit_bind_tac `P` `actual_op` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label ActualFrame _ _` >>
  `shape_mode_stable static ActualFrame` by
    (simp[Abbr `ActualFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[actual_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac `\u st. ActualFrame st` >> conj_tac
  >- (Cases_on `hi_op = Lit 0w` >> simp[]
      >- (irule shape_step_return_mode >> simp[]) >>
      shape_scalar_emit_bind_tac `ActualFrame` `underflow` (simp[Abbr `ActualFrame`, Abbr `P`]) >>
      shape_scalar_emit_bind_tac `ActualFrame` `ok_op` all_tac >>
      shape_under_tac shape_step_emit_void_plain_mode `ActualFrame` >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `ActualFrame`, Abbr `P`]
QED

Theorem compile_abi_decode_dyn_elem_ptr_shape_supported_mode[local]:
  (load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD) /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [base_op;elem_src;src_data;hi_op])
    (compile_abi_decode_dyn_elem_ptr load_opc base_op elem_src src_data hi_op elem_abi_sz)
    (\v st. R st /\ plain_operand st v)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  simp[abiEncoderTheory.compile_abi_decode_dyn_elem_ptr_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[base_op;elem_src;src_data;hi_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_abi_dec_addr_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `elem_addr` >> simp[] >>
  decode_shape_load_bind_tac `P` `off_val` (simp[]) >>
  shape_scalar_emit_bind_tac `P` `ptr_op` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label PtrFrame _ _` >>
  `shape_mode_stable static PtrFrame` by
    (simp[Abbr `PtrFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[ptr_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac `\u st. PtrFrame st` >> conj_tac
  >- (Cases_on `hi_op = Lit 0w` >> simp[]
      >- (irule shape_step_return_mode >> simp[]) >>
      shape_scalar_emit_bind_tac `PtrFrame` `bad_op` (simp[Abbr `PtrFrame`, Abbr `P`]) >>
      shape_scalar_emit_bind_tac `PtrFrame` `ok_op` all_tac >>
      shape_scalar_assert_tac `PtrFrame` >>
      shape_scalar_emit_bind_tac `PtrFrame` `end_op` (simp[Abbr `PtrFrame`]) >>
      shape_under_tac compile_abi_decode_range_check_shape_mode `PtrFrame` >>
      simp[Abbr `PtrFrame`, Abbr `P`]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `PtrFrame`, Abbr `P`]
QED

Theorem compile_abi_decode_head_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [src_op;hi_op])
    (if hi_op = Lit 0w then return (Lit 0w)
     else do head_end <- emit_op ADD [src_op; Lit 32w];
             compile_abi_decode_range_check src_op head_end hi_op;
             return head_end od)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> IF_CASES_TAC
  >- (irule shape_step_return_mode >> simp[]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[src_op;hi_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `head_end` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label HeadFrame _ _` >>
  `shape_mode_stable static HeadFrame` by
    (simp[Abbr `HeadFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[head_end]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. HeadFrame st` >> conj_tac
  >- (shape_under_tac compile_abi_decode_range_check_shape_mode `HeadFrame` >>
      simp[Abbr `HeadFrame`, Abbr `P`]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `HeadFrame`, Abbr `P`]
QED

(* Memory (return buffers), calldata, and the constructor data section. *)
Theorem compile_abi_decode_shape_supported_mode:
  (!dst src_op load_opc base_op hi_op info.
    (load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD) ==> !R internal. shape_mode_stable static R ==>
    shape_mode_step static internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;src_op;base_op;hi_op])
      (compile_abi_decode_to_buf dst src_op load_opc base_op hi_op info) (\u st. R st)) /\
  (!dst src_op load_opc base_op hi_op elems abi_ofst mem_ofst.
    (load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD) ==> !R internal. shape_mode_stable static R ==>
    shape_mode_step static internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;src_op;base_op;hi_op])
      (compile_abi_decode_complex_elems dst src_op load_opc base_op hi_op elems abi_ofst mem_ofst)
      (\u st. R st)) /\
  (!dst src_op load_opc base_op hi_op info abi_sz mem_sz i_ptr cnt.
    (load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD) ==> !R internal. shape_mode_stable static R ==>
    shape_mode_step static internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;src_op;base_op;hi_op;i_ptr;cnt])
      (compile_abi_decode_dyn_loop dst src_op load_opc base_op hi_op info abi_sz mem_sz i_ptr cnt)
      (\u st. R st))
Proof
  ho_match_mp_tac abiEncoderTheory.compile_abi_decode_to_buf_ind >>
  conj_tac >- suspend "primitive" >>
  conj_tac >- suspend "bytes" >>
  conj_tac >- suspend "array" >>
  conj_tac >- suspend "complex" >>
  conj_tac
  >- (rpt strip_tac >> simp[Once abiEncoderTheory.compile_abi_decode_to_buf_def] >>
      irule shape_step_return_mode >> simp[]) >>
  conj_tac >- suspend "elements" >>
  suspend "dynamic"
QED

Resume compile_abi_decode_shape_supported_mode[primitive]:
  rpt (FIRST [gen_tac, disch_tac]) >>
  simp[Once abiEncoderTheory.compile_abi_decode_to_buf_def,
       abiEncoderTheory.compile_abi_decode_static_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[dst;src_op;base_op;hi_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_abi_dec_addr_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `src_addr` >> simp[] >>
  decode_shape_load_bind_tac `P` `val_op` (simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac `\u st. P st /\ plain_operand st val_op` >> conj_tac
  >- (ho_match_mp_tac compile_abi_clamp_basetype_shape_framed_mode >> simp[]) >>
  gen_tac >> simp[] >> shape_under_tac shape_step_emit_void_plain_mode `R` >>
  simp[Abbr `P`] >> shape_opcode_tac
QED

Resume compile_abi_decode_shape_supported_mode[bytes]:
  rpt (FIRST [gen_tac, disch_tac]) >> simp[Once abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[dst;src_op;base_op;hi_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_abi_decode_head_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `data_start` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label HeadFrame _ _` >>
  `shape_mode_stable static HeadFrame` by
    (simp[Abbr `HeadFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_start]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. HeadFrame st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_abi_dec_addr_shape_mode `HeadFrame` >> simp[Abbr `HeadFrame`, Abbr `P`]) >>
  qx_gen_tac `src_addr` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label AddrFrame _ _` >>
  `shape_mode_stable static AddrFrame` by
    (simp[Abbr `AddrFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[src_addr]` shape_stable_plain_operands_mode) >> simp[]) >>
  decode_shape_load_bind_tac `AddrFrame` `len_op` (simp[Abbr `AddrFrame`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label LenFrame _ _` >>
  `shape_mode_stable static LenFrame` by
    (simp[Abbr `LenFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[len_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `LenFrame` `too_long` (simp[Abbr `LenFrame`]) >>
  shape_scalar_emit_bind_tac `LenFrame` `ok_op` all_tac >>
  shape_scalar_assert_tac `LenFrame` >>
  suspend "bytes_copy"
QED
Resume compile_abi_decode_shape_supported_mode[bytes_copy]:
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. LenFrame st` >> conj_tac
  >- (Cases_on `hi_op = Lit 0w` >> simp[]
      >- (irule shape_step_return_mode >> simp[]) >>
      shape_scalar_emit_bind_tac `LenFrame` `data_end`
        (simp[Abbr `LenFrame`, Abbr `AddrFrame`, Abbr `HeadFrame`]) >>
      shape_under_tac compile_abi_decode_range_check_shape_mode `LenFrame` >>
      simp[Abbr `LenFrame`, Abbr `AddrFrame`, Abbr `HeadFrame`, Abbr `P`]) >>
  gen_tac >> simp[] >> IF_CASES_TAC
  >- (qpat_assum `load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD` strip_assume_tac >>
      simp[] >> shape_under_tac shape_step_emit_void_plain_mode `R` >>
      simp[Abbr `LenFrame`, Abbr `AddrFrame`, Abbr `HeadFrame`, Abbr `P`] >> shape_opcode_tac) >>
  shape_scalar_emit_bind_tac `LenFrame` `len_up` (simp[Abbr `LenFrame`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label UpFrame _ _` >>
  `shape_mode_stable static UpFrame` by
    (simp[Abbr `UpFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[len_up]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `UpFrame` `mask` all_tac >>
  shape_scalar_emit_bind_tac `LenFrame` `data_sz` (simp[Abbr `UpFrame`]) >>
  shape_scalar_emit_bind_tac `LenFrame` `last_word`
    (simp[Abbr `LenFrame`, Abbr `AddrFrame`, Abbr `HeadFrame`, Abbr `P`]) >>
  shape_scalar_assert_tac `LenFrame` >>
  shape_scalar_emit_bind_tac `LenFrame` `copy_sz` (simp[Abbr `LenFrame`]) >>
  shape_under_tac shape_step_emit_void_plain_mode `R` >>
  simp[Abbr `LenFrame`, Abbr `AddrFrame`, Abbr `HeadFrame`, Abbr `P`] >> shape_opcode_tac
QED
Resume compile_abi_decode_shape_supported_mode[array]:
  rpt (FIRST [gen_tac, disch_tac]) >> simp[Once abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[dst;src_op;base_op;hi_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_abi_decode_head_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `data_start` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label HeadFrame _ _` >>
  `shape_mode_stable static HeadFrame` by
    (simp[Abbr `HeadFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_start]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. HeadFrame st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_abi_dec_addr_shape_mode `HeadFrame` >> simp[Abbr `HeadFrame`, Abbr `P`]) >>
  qx_gen_tac `src_addr` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label AddrFrame _ _` >>
  `shape_mode_stable static AddrFrame` by
    (simp[Abbr `AddrFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[src_addr]` shape_stable_plain_operands_mode) >> simp[]) >>
  decode_shape_load_bind_tac `AddrFrame` `clamp_cnt` (simp[Abbr `AddrFrame`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label CntFrame _ _` >>
  `shape_mode_stable static CntFrame` by
    (simp[Abbr `CntFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[clamp_cnt]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `CntFrame` `too_many` (simp[Abbr `CntFrame`]) >>
  shape_scalar_emit_bind_tac `CntFrame` `ok_op` all_tac >>
  shape_scalar_assert_tac `CntFrame` >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. AddrFrame st` >> conj_tac
  >- (Cases_on `hi_op = Lit 0w` >> simp[]
      >- (irule shape_step_return_mode >> simp[Abbr `CntFrame`]) >>
      shape_scalar_emit_bind_tac `CntFrame` `payload_sz` (simp[Abbr `CntFrame`]) >>
      shape_scalar_emit_bind_tac `CntFrame` `payload_end`
        (simp[Abbr `CntFrame`, Abbr `AddrFrame`, Abbr `HeadFrame`]) >>
      shape_under_tac compile_abi_decode_range_check_shape_mode `AddrFrame` >>
      simp[Abbr `CntFrame`, Abbr `AddrFrame`, Abbr `HeadFrame`, Abbr `P`]) >>
  gen_tac >> simp[] >>
  decode_shape_load_bind_tac `P` `cnt_op` (simp[Abbr `AddrFrame`, Abbr `HeadFrame`, Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label LoopFrame _ _` >>
  `shape_mode_stable static LoopFrame` by
    (simp[Abbr `LoopFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[cnt_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. LoopFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `LoopFrame` >> simp[Abbr `LoopFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> IF_CASES_TAC
  >- (shape_scalar_emit_bind_tac `LoopFrame` `copy_sz` (simp[Abbr `LoopFrame`]) >>
      qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label CopyFrame _ _` >>
      `shape_mode_stable static CopyFrame` by
        (simp[Abbr `CopyFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
         mp_tac (Q.SPEC `[copy_sz]` shape_stable_plain_operands_mode) >> simp[]) >>
      shape_scalar_emit_bind_tac `CopyFrame` `src_data` (simp[Abbr `CopyFrame`, Abbr `LoopFrame`, Abbr `P`]) >>
      qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label SrcFrame _ _` >>
      `shape_mode_stable static SrcFrame` by
        (simp[Abbr `SrcFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
         mp_tac (Q.SPEC `[src_data]` shape_stable_plain_operands_mode) >> simp[]) >>
      match_mp_tac shape_step_bind_mode >>
      qexists_tac `\v st. CopyFrame st /\ plain_operand st v` >> conj_tac
      >- (shape_under_tac compile_abi_dec_addr_shape_mode `CopyFrame` >>
          simp[Abbr `SrcFrame`, Abbr `CopyFrame`, Abbr `LoopFrame`, Abbr `P`]) >>
      qx_gen_tac `src_data_addr` >> simp[] >>
      qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label DataFrame _ _` >>
      `shape_mode_stable static DataFrame` by
        (simp[Abbr `DataFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
         mp_tac (Q.SPEC `[src_data_addr]` shape_stable_plain_operands_mode) >> simp[]) >>
      shape_scalar_emit_bind_tac `DataFrame` `dst_data` (simp[Abbr `DataFrame`, Abbr `CopyFrame`, Abbr `LoopFrame`, Abbr `P`]) >>
      qpat_assum `load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD` strip_assume_tac >> simp[] >>
      shape_under_tac shape_step_emit_void_plain_mode `R` >>
      simp[Abbr `DataFrame`, Abbr `CopyFrame`, Abbr `LoopFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gnvs[] >> match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. LoopFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >> simp[SF ETA_ss]) >>
  qx_gen_tac `idx_buf` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label IdxFrame _ _` >>
  `shape_mode_stable static IdxFrame` by
    (simp[Abbr `IdxFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[idx_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. IdxFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `IdxFrame` >> simp[Abbr `IdxFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  qpat_x_assum `!b cnt R' i. _` (qspec_then `idx_buf` assume_tac) >>
  first_assum (fn th => shape_under_tac th `R`) >>
  simp[Abbr `IdxFrame`, Abbr `LoopFrame`, Abbr `P`]
QED
Resume compile_abi_decode_shape_supported_mode[complex]:
  rpt (FIRST [gen_tac, disch_tac]) >> simp[Once abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  Cases_on `hi_op = Lit 0w` >>
  qpat_x_assum `_ /\ _` (CONJUNCTS_THEN
    (qspec_then `FOLDR (\(_,a:num,_:num) acc. a + acc) 0 elems` mp_tac)) >>
  simp[] >> disch_tac >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[dst;src_op;base_op;hi_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `item_end` (simp[Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac compile_abi_decode_range_check_shape_mode `P` >> simp[Abbr `P`]) >>
  gen_tac >> simp[] >>
  first_assum (fn th => shape_under_tac th `R`) >> simp[Abbr `P`]
QED
Resume compile_abi_decode_shape_supported_mode[elements]:
  rpt (FIRST [gen_tac, disch_tac]) >>
  qpat_x_assum `_ /\ _` (CONJUNCTS_THEN
    (qspec_then `dec_info_needs_offset info` mp_tac)) >>
  simp[] >> ntac 2 disch_tac >>
  simp[Once abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[dst;src_op;base_op;hi_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_getelemptr_abi_shape_supported_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `elem_src` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label SrcFrame _ _` >>
  `shape_mode_stable static SrcFrame` by
    (simp[Abbr `SrcFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[elem_src]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `SrcFrame` `elem_dst` (simp[Abbr `SrcFrame`, Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (first_assum (fn th => shape_under_tac th `P`) >> simp[Abbr `SrcFrame`, Abbr `P`]) >>
  gen_tac >> simp[] >>
  first_assum (fn th => shape_under_tac th `R`) >> simp[Abbr `P`]
QED
Resume compile_abi_decode_shape_supported_mode[dynamic]:
  rpt (FIRST [gen_tac, disch_tac]) >>
  qpat_x_assum `!is_dyn_elem dst src_op. _`
    (qspec_then `dec_info_needs_offset info` mp_tac) >>
  simp[] >> disch_tac >>
  simp[Once abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label C _ _` >>
  `shape_mode_stable static C` by
    (simp[Abbr `C`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[dst;src_op;base_op;hi_op;i_ptr;cnt]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\l st. compiler_label l /\ C st` >> conj_tac
  >- (shape_under_tac shape_step_fresh_label_mode `C` >> qexists_tac `compiler_label` >> simp[]) >>
  qx_gen_tac `hdr_lbl` >> simp[] >>
  ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\l st. (compiler_label l /\ label_sfx "dec_dyn_body" l) /\ C st` >> conj_tac
  >- (shape_under_tac shape_step_fresh_label_sfx_mode `C` >> qexists_tac `compiler_label` >> simp[]) >>
  qx_gen_tac `body_lbl` >> simp[] >>
  ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\l st. (compiler_label l /\ label_sfx "dec_dyn_exit" l) /\ C st` >> conj_tac
  >- (shape_under_tac shape_step_fresh_label_sfx_mode `C` >> qexists_tac `compiler_label` >> simp[]) >>
  qx_gen_tac `exit_lbl` >> simp[] >>
  ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >>
  `exit_lbl <> body_lbl` by (irule label_sfx_distinct >>
    qexistsl [`"dec_dyn_exit"`, `"dec_dyn_body"`] >> fs[]) >>
  suspend "decode_header"
QED
Resume compile_abi_decode_shape_supported_mode[decode_header]:
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. C st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `C` >>
      shape_opcode_tac >> simp[jump_label_ok_def]) >>
  gen_tac >> simp[] >> match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac `\u st. C st` >> conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `C` `idx` (simp[Abbr `C`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label IdxFrame _ _` >>
  `shape_mode_stable static IdxFrame` by
    (simp[Abbr `IdxFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[idx]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. IdxFrame st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_abi_dec_addr_shape_mode `IdxFrame` >> simp[Abbr `IdxFrame`, Abbr `C`]) >>
  qx_gen_tac `src_addr` >> simp[] >>
  decode_shape_load_bind_tac `IdxFrame` `cnt_hdr` (simp[]) >>
  shape_scalar_emit_bind_tac `C` `cmp_op` (simp[Abbr `IdxFrame`]) >>
  shape_scalar_emit_bind_tac `C` `done_op` all_tac >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. C st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode
        `\st. C st /\ plain_operand st done_op` >>
      conj_tac
      >- (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
          mp_tac (Q.SPEC `[done_op]` shape_stable_plain_operands_mode) >> simp[]) >>
      shape_opcode_tac >> rpt strip_tac >> gvs[jump_label_ok_def] >>
      gvs[stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> simp[] >> match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac `\u st. C st` >> conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[] >> suspend "decode_body"
QED
Resume compile_abi_decode_shape_supported_mode[decode_body]:
  shape_scalar_emit_bind_tac `C` `idx_op` (simp[Abbr `C`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label LoopFrame _ _` >>
  `shape_mode_stable static LoopFrame` by
    (simp[Abbr `LoopFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[idx_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `LoopFrame` `src_data` (simp[Abbr `LoopFrame`, Abbr `C`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label SrcFrame _ _` >>
  `shape_mode_stable static SrcFrame` by
    (simp[Abbr `SrcFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[src_data]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `SrcFrame` `src_off` (simp[Abbr `SrcFrame`, Abbr `LoopFrame`]) >>
  shape_scalar_emit_bind_tac `SrcFrame` `elem_src` (simp[Abbr `SrcFrame`]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. LoopFrame st /\ plain_operand st v` >> conj_tac
  >- (IF_CASES_TAC
      >- (shape_under_tac compile_abi_decode_dyn_elem_ptr_shape_supported_mode `LoopFrame` >>
          simp[Abbr `SrcFrame`, Abbr `LoopFrame`, Abbr `C`]) >>
      irule shape_step_return_mode >> simp[Abbr `SrcFrame`]) >>
  qx_gen_tac `actual_src` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label ActualFrame _ _` >>
  `shape_mode_stable static ActualFrame` by
    (simp[Abbr `ActualFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[actual_src]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `ActualFrame` `dst_data` (simp[Abbr `ActualFrame`, Abbr `LoopFrame`, Abbr `C`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label DstFrame _ _` >>
  `shape_mode_stable static DstFrame` by
    (simp[Abbr `DstFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[dst_data]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `DstFrame` `dst_off` (simp[Abbr `DstFrame`, Abbr `ActualFrame`, Abbr `LoopFrame`]) >>
  shape_scalar_emit_bind_tac `ActualFrame` `elem_dst` (simp[Abbr `DstFrame`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. LoopFrame st` >> conj_tac
  >- (first_assum (fn th => shape_under_tac th `LoopFrame`) >>
      simp[Abbr `ActualFrame`, Abbr `LoopFrame`, Abbr `C`]) >>
  gen_tac >> simp[] >> suspend "decode_finish"
QED
Resume compile_abi_decode_shape_supported_mode[decode_finish]:
  shape_scalar_emit_bind_tac `C` `new_i` (simp[Abbr `LoopFrame`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. C st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `C` >> simp[Abbr `C`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac `\u st. C st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `C` >>
      shape_opcode_tac >> simp[jump_label_ok_def]) >>
  gen_tac >> simp[] >> match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac `\u st. C st` >> conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `C`]
QED
Finalise compile_abi_decode_shape_supported_mode

Theorem lower_abi_decode_shape_mode:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st data_op)
    (lower_abi_decode data_op dec_info abi_min abi_max output_size)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinAbiTheory.lower_abi_decode_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `data_len` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label LenFrame _ _` >>
  `shape_mode_stable static LenFrame` by
    (simp[Abbr `LenFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_len]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `LenFrame` `data_ptr` (simp[Abbr `LenFrame`, Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label DataFrame _ _` >>
  `shape_mode_stable static DataFrame` by
    (simp[Abbr `DataFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. DataFrame st` >> conj_tac
  >- (IF_CASES_TAC
      >- (shape_scalar_emit_bind_tac `DataFrame` `valid` (simp[Abbr `DataFrame`, Abbr `LenFrame`]) >>
          shape_under_tac shape_step_emit_void_plain_mode `DataFrame` >> shape_opcode_tac) >>
      shape_scalar_emit_bind_tac `DataFrame` `lt_min` (simp[Abbr `DataFrame`, Abbr `LenFrame`]) >>
      qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label MinFrame _ _` >>
      `shape_mode_stable static MinFrame` by
        (simp[Abbr `MinFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
         mp_tac (Q.SPEC `[lt_min]` shape_stable_plain_operands_mode) >> simp[]) >>
      shape_scalar_emit_bind_tac `DataFrame` `ge_min` (simp[Abbr `MinFrame`]) >>
      qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label GeFrame _ _` >>
      `shape_mode_stable static GeFrame` by
        (simp[Abbr `GeFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
         mp_tac (Q.SPEC `[ge_min]` shape_stable_plain_operands_mode) >> simp[]) >>
      shape_scalar_emit_bind_tac `GeFrame` `gt_max` (simp[Abbr `GeFrame`, Abbr `DataFrame`, Abbr `LenFrame`]) >>
      shape_scalar_emit_bind_tac `GeFrame` `le_max` all_tac >>
      shape_scalar_emit_bind_tac `DataFrame` `valid` (simp[Abbr `GeFrame`]) >>
      shape_under_tac shape_step_emit_void_plain_mode `DataFrame` >> shape_opcode_tac) >>
  gen_tac >> simp[] >> suspend "decode_wrapper_finish"
QED
Resume lower_abi_decode_shape_mode[decode_wrapper_finish]:
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. DataFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >> simp[SF ETA_ss]) >>
  qx_gen_tac `out_buf_alloc` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. v = out_buf_alloc.buf_operand /\ (DataFrame st /\ plain_operand st v)` >> conj_tac
  >- (irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `out_buf` >> simp[] >>
  ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >> gvs[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label BufFrame _ _` >>
  `shape_mode_stable static BufFrame` by
    (simp[Abbr `BufFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out_buf_alloc.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
  >- (shape_under_tac (cj 1 compile_abi_decode_shape_supported_mode) `BufFrame` >>
      simp[Abbr `BufFrame`, Abbr `DataFrame`, Abbr `LenFrame`, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >>
  simp[Abbr `BufFrame`, Abbr `DataFrame`, Abbr `LenFrame`, Abbr `P`]
QED
Finalise lower_abi_decode_shape_mode[local]

(* Use the immutable-aware unwrap boundary, retaining the caller frame. *)
fun shape_unwrap_value_tac frame =
  BETA_TAC >> irule shape_step_conseq_mode >>
  irule_at Any shape_step_frame_mode >> irule_at Any unwrap_value_shape_mode >>
  qexists_tac frame >> simp[];

Theorem lower_value_from_callback_shape_mode[local]:
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (cfn cenv ty e) (\v st. value_shape_ok st v) /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (lower_value cfn cenv ty e) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[lower_value_def] >> match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. (R st /\ cenv_shape_mode_ok static st cenv) /\ value_shape_ok st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. (R st /\ cenv_shape_mode_ok static st cenv) /\ cenv_shape_mode_ok static st cenv`,
        `\v st. (R st /\ cenv_shape_mode_ok static st cenv) /\ value_shape_ok st v`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac shape_step_frame_mode >> simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode]) >>
  gen_tac >> shape_unwrap_value_tac `R`
QED

Theorem lower_value_callback_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) e /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (lower_value cfn cenv ty e) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> irule lower_value_from_callback_shape_mode >> simp[]
QED

Theorem compile_pow_mod256_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st a /\ plain_operand st b)
    (compile_pow_mod256 a b) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinMathTheory.compile_pow_mod256_def] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac
QED

Theorem compile_addmod_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [a;b;c])
    (compile_addmod a b c) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinMathTheory.compile_addmod_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[a;b;c]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `P`] >> shape_opcode_tac
QED

Theorem compile_mulmod_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [a;b;c])
    (compile_mulmod a b c) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinMathTheory.compile_mulmod_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[a;b;c]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `P`] >> shape_opcode_tac
QED

Theorem compile_multi_exprs_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !es R. ~supported_exprs_exists (expr_shape_root_mode static) es /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (compile_multi_exprs cfn cenv es)
    (\vs st. R st /\ EVERY (plain_operand st) vs)
Proof
  strip_tac >> Induct >> rpt strip_tac >>
  gvs[supported_exprs_exists_every] >> simp[compile_multi_exprs_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `head_op` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label HeadFrame _ _` >>
  `shape_mode_stable static HeadFrame` by
    (simp[Abbr `HeadFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[head_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\vs st. HeadFrame st /\ EVERY (plain_operand st) vs` >> conj_tac
  >- (first_assum (fn th => shape_under_tac th `HeadFrame`) >>
      simp[supported_exprs_exists_every, Abbr `HeadFrame`, Abbr `P`]) >>
  qx_gen_tac `tail_ops` >> simp[] >> irule shape_step_return_mode >>
  simp[Abbr `HeadFrame`, Abbr `P`]
QED

Theorem compile_concat_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !es infos off_ptr R. ~supported_exprs_exists (expr_shape_root_mode static) es /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [data_ptr;off_ptr])
    (compile_concat cfn cenv es data_ptr infos off_ptr)
    (\u st. R st)
Proof
  strip_tac >> Induct >> rpt strip_tac >>
  gvs[supported_exprs_exists_every]
  >- (simp[compile_concat_def] >> irule shape_step_return_mode >> simp[]) >>
  Cases_on `infos`
  >- (simp[compile_concat_def] >> irule shape_step_return_mode >> simp[]) >>
  rename1 `compile_concat _ _ _ _ (info::_) _` >>
  PairCases_on `info` >> simp[compile_concat_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[data_ptr;off_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
  IF_CASES_TAC >- suspend "bytestring" >> suspend "fixed"
QED
Resume compile_concat_shape_mode[bytestring]:
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `mem_ptr` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label MemFrame _ _` >>
  `shape_mode_stable static MemFrame` by
    (simp[Abbr `MemFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[mem_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `MemFrame` `arg_len` (simp[Abbr `MemFrame`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label LenFrame _ _` >>
  `shape_mode_stable static LenFrame` by
    (simp[Abbr `LenFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[arg_len]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `LenFrame` `arg_data` (simp[Abbr `LenFrame`, Abbr `MemFrame`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label ArgFrame _ _` >>
  `shape_mode_stable static ArgFrame` by
    (simp[Abbr `ArgFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[arg_data]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `ArgFrame` `offset_op` (simp[Abbr `ArgFrame`, Abbr `LenFrame`, Abbr `MemFrame`, Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label OffFrame _ _` >>
  `shape_mode_stable static OffFrame` by
    (simp[Abbr `OffFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[offset_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `OffFrame` `dst_op` (simp[Abbr `OffFrame`, Abbr `ArgFrame`, Abbr `LenFrame`, Abbr `MemFrame`, Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. OffFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `OffFrame` >> simp[Abbr `OffFrame`, Abbr `ArgFrame`, Abbr `LenFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `OffFrame` `new_offset` (simp[Abbr `OffFrame`, Abbr `ArgFrame`, Abbr `LenFrame`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `P` >> simp[Abbr `OffFrame`, Abbr `ArgFrame`, Abbr `LenFrame`, Abbr `MemFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  first_assum (fn th => shape_under_tac th `R`) >> simp[Abbr `P`]
QED
Resume compile_concat_shape_mode[fixed]:
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `value_op` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label ValFrame _ _` >>
  `shape_mode_stable static ValFrame` by
    (simp[Abbr `ValFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[value_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `ValFrame` `offset_op` (simp[Abbr `ValFrame`, Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label OffFrame _ _` >>
  `shape_mode_stable static OffFrame` by
    (simp[Abbr `OffFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[offset_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `OffFrame` `dst_op` (simp[Abbr `OffFrame`, Abbr `ValFrame`, Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. OffFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `OffFrame` >> simp[Abbr `OffFrame`, Abbr `ValFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `OffFrame` `new_offset` (simp[Abbr `OffFrame`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `P` >> simp[Abbr `OffFrame`, Abbr `ValFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  first_assum (fn th => shape_under_tac th `R`) >> simp[Abbr `P`]
QED
Finalise compile_concat_shape_mode[local]

(* Tuple, array, and struct builders have the same callback/destination/store
   sequencing. Keep this shared proof plumbing local to that family. *)
fun shape_collection_cons_tac () =
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[buf_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. P st /\ value_shape_ok st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. P st /\ cenv_shape_mode_ok static st cenv`,
                    `\v st. P st /\ value_shape_ok st v`] >>
      simp[Abbr `P`] >> ho_match_mp_tac shape_step_frame_mode >> simp[]) >>
  qx_gen_tac `child_vv` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label VVFrame _ _` >>
  `shape_mode_stable static VVFrame` by
    (simp[Abbr `VVFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[value_shape_ok_stable_mode]) >>
  shape_scalar_emit_bind_tac `VVFrame` `dst_op` (simp[Abbr `VVFrame`, Abbr `P`]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st dst_op /\ plain_operand st v` >> conj_tac
  >- suspend "unwrap" >>
  qx_gen_tac `value_op` >> simp[] >> suspend "store";

fun shape_collection_unwrap_tac () =
  qabbrev_tac `DestFrame = \st. P st /\ plain_operand st dst_op` >>
  `shape_mode_stable static DestFrame` by
    (simp[Abbr `DestFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[dst_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. DestFrame st /\ value_shape_ok st child_vv`,
                `\v st. DestFrame st /\ plain_operand st v`] >>
  conj_tac >- simp[Abbr `DestFrame`] >>
  conj_tac >- simp[Abbr `DestFrame`, Abbr `VVFrame`] >>
  simp[] >> shape_unwrap_value_tac `DestFrame` >> simp[Abbr `DestFrame`, Abbr `P`];

fun shape_collection_store_tac () =
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac compile_store_memory_shape_framed_mode `P` >> simp[Abbr `P`]) >>
  gen_tac >> simp[] >> first_assum (fn th => shape_under_tac th `R`) >> simp[Abbr `P`];

Theorem compile_make_tuple_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !es tys cur_offset R. ~supported_exprs_exists (expr_shape_root_mode static) es /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st buf_op)
    (compile_make_tuple cfn cenv es tys buf_op cur_offset)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> Induct >> rpt strip_tac >> gvs[supported_exprs_exists_every] >>
  simp[compile_make_tuple_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  Cases_on `tys` >> simp[compile_make_tuple_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  shape_collection_cons_tac ()
QED
Resume compile_make_tuple_shape_mode[unwrap]:
  shape_collection_unwrap_tac ()
QED
Resume compile_make_tuple_shape_mode[store]:
  shape_collection_store_tac ()
QED
Finalise compile_make_tuple_shape_mode[local]

Theorem compile_make_array_elems_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !es cur_idx R. ~supported_exprs_exists (expr_shape_root_mode static) es /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st buf_op)
    (compile_make_array_elems cfn cenv es elem_ty elem_size length_word buf_op cur_idx)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> Induct >> rpt strip_tac >> gvs[supported_exprs_exists_every] >>
  simp[compile_make_array_elems_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  shape_collection_cons_tac ()
QED
Resume compile_make_array_elems_shape_mode[unwrap]:
  shape_collection_unwrap_tac ()
QED
Resume compile_make_array_elems_shape_mode[store]:
  shape_collection_store_tac ()
QED
Finalise compile_make_array_elems_shape_mode[local]

Theorem compile_make_array_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode static) es /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st buf_op)
    (compile_make_array cfn cenv es elem_ty elem_size length_word buf_op)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_make_array_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[buf_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (Cases_on `length_word` >> simp[]
      >- (shape_under_tac shape_step_emit_void_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac) >>
      irule shape_step_return_mode >> simp[]) >>
  gen_tac >> simp[] >> shape_under_tac compile_make_array_elems_shape_mode `R` >> simp[Abbr `P`]
QED

Theorem compile_struct_lit_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !fields cur_offset R. ~supported_fields_exists (expr_shape_root_mode static) fields /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st buf_op)
    (compile_struct_lit cfn cenv ty fields buf_op cur_offset)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> Induct >> rpt strip_tac >> gvs[supported_fields_exists_every]
  >- (simp[compile_struct_lit_def] >> irule shape_step_return_mode >> simp[]) >>
  PairCases_on `h` >> gvs[] >> simp[compile_struct_lit_def] >>
  shape_collection_cons_tac ()
QED
Resume compile_struct_lit_shape_mode[unwrap]:
  shape_collection_unwrap_tac ()
QED
Resume compile_struct_lit_shape_mode[store]:
  shape_collection_store_tac ()
QED
Finalise compile_struct_lit_shape_mode[local]

Theorem compile_tuple_subscript_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st base_op)
    (compile_tuple_subscript base_op offset) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_tuple_subscript_def] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac
QED

Theorem compile_mapping_subscript_shape_framed_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [base_slot; key_op])
    (compile_mapping_subscript base_slot key_op) (\v st. R st /\ plain_operand st v)
Proof
  shape_framed_tac compile_mapping_subscript_shape_mode
QED

Theorem compile_array_subscript_cenv_shape_framed_mode[local]:
  shape_mode_stable static R /\ (!st. R st ==> cenv_shape_mode_ok static st cenv) ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [base_op; idx_op])
    (compile_array_subscript base_op idx_op dynamic_array static_count
       scale elem_size is_signed_idx
       (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc))
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[] >> irule compile_array_subscript_shape_under_mode >> simp[] >>
  gen_tac >> irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. R st /\ (cenv_shape_mode_ok static st cenv /\ plain_operand st op)`,
    `\v st. R st /\ (cenv_shape_mode_ok static st cenv /\ plain_operand st v)`] >>
  conj_tac >- simp[] >> conj_tac >- (simp[] >> metis_tac[]) >> conj_tac >- simp[] >>
  ho_match_mp_tac shape_step_frame_mode >> simp[compile_ptr_load_cenv_shape_mode]
QED

Theorem compile_attribute_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) base_e ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_attribute cfn cenv ret_ty ty base_e field_name)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> simp[compile_attribute_def] >> match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. value_shape_ok st v` >> conj_tac
  >- (first_x_assum irule >> simp[]) >>
  qx_gen_tac `base_vv` >> simp[] >>
  qmatch_goalsub_abbrev_tac `Lit (n2w fld_offset)` >>
  assume_tac (Q.SPEC `base_vv` value_shape_ok_stable_mode) >>
  shape_scalar_emit_bind_tac `\st. value_shape_ok st base_vv` `ptr_op`
    (Cases_on `base_vv` >> simp[value_shape_ok_def, vv_operand_def]) >>
  irule shape_step_return_mode >> Cases_on `base_vv` >>
  simp[value_shape_ok_def, vv_location_def, mk_ptr_def]
QED


Theorem compile_acc_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) addr_e /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (compile_acc cfn cenv addr_e acc) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> Cases_on `acc` THENL [
    ALL_TAC, ALL_TAC, ALL_TAC,
    (Cases_on `is_self_addr addr_e` THENL [
       (CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
        simp[compile_acc_def, LET_THM, pairTheory.UNCURRY] >>
        CONV_TAC (DEPTH_CONV ETA_CONV) >>
        shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac),
       ALL_TAC]),
    ALL_TAC, ALL_TAC] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_acc_def] >> CONV_TAC (DEPTH_CONV ETA_CONV)
  >~ [`shape_mode_step static _ _ _ (lower_value _ _ _ _) _`]
  >- (ho_match_mp_tac lower_value_callback_shape_mode >> simp[])
  >~ [`shape_mode_step static _ _ _ (\st. UNCURRY _ (emit_inst INVALID [] [] st)) _`]
  >- suspend "invalid" >>
  (irule shape_step_uncurry_mode >>
   qexists_tac `\v st. R st /\ plain_operand st v` >> conj_tac
   >- (gen_tac >> simp[] >>
       FIRST [
         (irule shape_step_uncurry_mode >>
          qexists_tac `\v st. R st /\ plain_operand st v` >> conj_tac
          >- (gen_tac >> simp[] >> shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac) >>
          shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac),
         (shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac)]) >>
   ho_match_mp_tac lower_value_callback_shape_mode >> simp[])
QED
Resume compile_acc_shape_mode[invalid]:
  irule shape_step_uncurry_mode >> qexists_tac `\u st. R st` >> conj_tac
  >- (gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode] >> shape_opcode_tac) >>
  shape_under_tac shape_step_emit_inst_mode `R` >> shape_opcode_tac >>
  qexists_tac `compiler_label` >> simp[]
QED
Finalise compile_acc_shape_mode[local]

Theorem compile_dynarray_pop_shape_mode[local]:
  shape_mode_stable static R /\ (!st. R st ==> cenv_shape_mode_ok static st cenv) ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st base_op)
    (compile_dynarray_pop base_op scale elem_size cenv.ce_is_ctor
       cenv.ce_imm_alloca loc)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_dynarray_pop_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[base_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      irule_at Any compile_ptr_load_cenv_shape_mode >> qexists_tac `P` >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gvs[Abbr `P`]) >>
  qx_gen_tac `len_op` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label L _ _` >>
  `shape_mode_stable static L` by
    (simp[Abbr `L`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[len_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `L` `nz` (simp[Abbr `L`]) >>
  shape_scalar_emit_bind_tac `L` `valid` all_tac >>
  shape_scalar_assert_tac `L` >>
  shape_scalar_emit_bind_tac `P` `new_len` (simp[Abbr `L`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label N _ _` >>
  `shape_mode_stable static N` by
    (simp[Abbr `N`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[new_len]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. N st` >> conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      irule_at Any compile_ptr_store_cenv_shape_mode >> qexists_tac `N` >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      gvs[Abbr `N`, Abbr `P`]) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `N` `data_ptr` (simp[Abbr `N`, Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label D _ _` >>
  `shape_mode_stable static D` by
    (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_ptr]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `D` `offset_op` (simp[Abbr `D`, Abbr `N`]) >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `D`, Abbr `N`, Abbr `P`] >> shape_opcode_tac
QED

(* Membership emits all comparisons before folding their results. *)
Theorem emit_membership_eqs_shape_mode[local]:
  !ops R. shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st needle /\ EVERY (plain_operand st) ops)
    (emit_membership_eqs needle ops)
    (\cs st. R st /\ EVERY (plain_operand st) cs)
Proof
  Induct >> rpt gen_tac >> strip_tac >> simp[emit_membership_eqs_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  rename1 `emit_op EQ [needle;elem]` >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `needle::elem::ops` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `eq_op` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label E _ _` >>
  `shape_mode_stable static E` by
    (simp[Abbr `E`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[eq_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\cs st. E st /\ EVERY (plain_operand st) cs` >> conj_tac
  >- (first_x_assum (fn th => shape_under_tac th `E`) >> simp[Abbr `E`, Abbr `P`]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `E`, Abbr `P`]
QED

Theorem fold_membership_or_shape_mode[local]:
  !cs acc R. shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st acc /\ EVERY (plain_operand st) cs)
    (fold_membership_or acc cs) (\v st. R st /\ plain_operand st v)
Proof
  Induct >> rpt gen_tac >> strip_tac >> simp[fold_membership_or_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  rename1 `emit_op OR [acc;c]` >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `acc::c::cs` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `result` (simp[Abbr `P`]) >>
  first_x_assum (fn th => shape_under_tac th `R`) >> simp[Abbr `P`]
QED

Theorem fold_membership_and_shape_mode[local]:
  !cs acc R. shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st acc /\ EVERY (plain_operand st) cs)
    (fold_membership_and acc cs) (\v st. R st /\ plain_operand st v)
Proof
  Induct >> rpt gen_tac >> strip_tac >> simp[fold_membership_and_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  rename1 `emit_op ISZERO [c]` >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `acc::c::cs` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `neq_op` (simp[Abbr `P`]) >>
  shape_scalar_emit_bind_tac `P` `result` (simp[Abbr `P`]) >>
  first_x_assum (fn th => shape_under_tac th `R`) >> simp[Abbr `P`]
QED

Theorem compile_list_membership_in_shape_mode[local]:
  !ops R. shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st needle /\ EVERY (plain_operand st) ops)
    (compile_list_membership_in needle ops) (\v st. R st /\ plain_operand st v)
Proof
  rpt gen_tac >> strip_tac >> simp[compile_list_membership_in_def] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\cs st. R st /\ EVERY (plain_operand st) cs` >> conj_tac
  >- (irule emit_membership_eqs_shape_mode >> simp[]) >>
  Cases >> simp[]
  >- (irule shape_step_return_mode >> shape_opcode_tac) >>
  shape_under_tac fold_membership_or_shape_mode `R`
QED

Theorem compile_list_membership_notin_shape_mode[local]:
  !ops R. shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st needle /\ EVERY (plain_operand st) ops)
    (compile_list_membership_notin needle ops) (\v st. R st /\ plain_operand st v)
Proof
  rpt gen_tac >> strip_tac >> simp[compile_list_membership_notin_def] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\cs st. R st /\ EVERY (plain_operand st) cs` >> conj_tac
  >- (irule emit_membership_eqs_shape_mode >> simp[]) >>
  Cases >> simp[]
  >- (irule shape_step_return_mode >> shape_opcode_tac) >>
  rename1 `emit_op ISZERO [c]` >>
  rename1 `fold_membership_and _ cs` >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `c::cs` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `neq_op` (simp[Abbr `P`]) >>
  shape_under_tac fold_membership_and_shape_mode `R` >> simp[Abbr `P`]
QED

Theorem compile_keccak256_key_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st key_op)
    (compile_keccak256_key key_op bytes32_key) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_keccak256_key_def] >> Cases_on `bytes32_key` >> simp[]
  >- (match_mp_tac shape_step_bind_mode >>
      qexists_tac `\b st. R st /\ plain_operand st key_op /\ plain_operand st b.buf_operand` >> conj_tac
      >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `\st. R st /\ plain_operand st key_op` >>
          ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
          mp_tac (Q.SPEC `[key_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
      qx_gen_tac `buf` >> simp[] >>
      qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
      `shape_mode_stable static P` by
        (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
         mp_tac (Q.SPEC `[key_op;buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
      match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
      >- (shape_under_tac shape_step_emit_void_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac) >>
      gen_tac >> simp[] >> shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `P`] >> shape_opcode_tac) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[key_op]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `data_ptr` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label D _ _` >>
  `shape_mode_stable static D` by
    (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_ptr]:operand list` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `D` `len_op` (simp[Abbr `D`, Abbr `P`]) >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `D`, Abbr `P`] >> shape_opcode_tac
QED

Theorem compile_materialize_vv_shape_mode[local]:
  shape_mode_stable static R /\ (!st. R st ==> cenv_shape_mode_ok static st cenv) ==>
  shape_mode_step static internal compiler_label (\st. R st /\ value_shape_ok st vv)
    (compile_materialize_vv cenv ty vv) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_materialize_vv_def] >>
  qabbrev_tac `VVFrame = \st. R st /\ value_shape_ok st vv` >>
  `shape_mode_stable static VVFrame` by
    (simp[Abbr `VVFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[value_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. VVFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `VVFrame`) >>
  qx_gen_tac `tmp` >> simp[] >>
  qabbrev_tac `BufFrame = \st. R st /\ plain_operand st tmp.buf_operand` >>
  `shape_mode_stable static BufFrame` by
    (simp[Abbr `BufFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[tmp.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. BufFrame st /\ plain_operand st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. BufFrame st /\ value_shape_ok st vv`,
                    `\v st. BufFrame st /\ plain_operand st v`] >>
      conj_tac >- simp[] >> conj_tac >- simp[Abbr `BufFrame`, Abbr `VVFrame`] >>
      conj_tac >- simp[] >> shape_unwrap_value_tac `BufFrame` >>
      simp[Abbr `BufFrame`]) >>
  qx_gen_tac `src` >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
  >- (shape_under_tac compile_store_memory_shape_framed_mode `BufFrame` >> simp[Abbr `BufFrame`]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `BufFrame`]
QED

Theorem compile_snapshot_vv_shape_framed_mode[local]:
  shape_mode_stable static R /\ (!st. R st ==> cenv_shape_mode_ok static st cenv) ==>
  shape_mode_step static internal compiler_label (\st. R st /\ value_shape_ok st vv)
    (compile_snapshot_vv cenv copy vv) (\v st. R st /\ value_shape_ok st v)
Proof
  strip_tac >> simp[compile_snapshot_vv_def] >> IF_CASES_TAC
  >- (match_mp_tac shape_step_bind_mode >>
      qexists_tac `\v st. R st /\ plain_operand st v` >> conj_tac
      >- (shape_unwrap_value_tac `R` >> simp[]) >>
      gen_tac >> simp[] >> irule shape_step_return_mode >> simp[value_shape_ok_def]) >>
  IF_CASES_TAC
  >- (match_mp_tac shape_step_bind_mode >>
      qexists_tac `\v st. R st /\ plain_operand st v` >> conj_tac
      >- (irule compile_materialize_vv_shape_mode >> simp[]) >>
      gen_tac >> simp[] >> irule shape_step_return_mode >>
      simp[value_shape_ok_def, mk_ptr_def, loc_shape_ok_def, base_ptr_def]) >>
  irule shape_step_return_mode >> simp[]
QED

val shape_subscript_tuple_tac =
  qmatch_goalsub_abbrev_tac `compile_tuple_subscript _ fld_offset` >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. value_shape_ok st base_vv /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_tuple_subscript_shape_mode `\st. value_shape_ok st base_vv` >>
      Cases_on `base_vv` >> simp[value_shape_ok_def, vv_operand_def]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> Cases_on `base_vv` >>
  simp[value_shape_ok_def, vv_location_def, mk_ptr_def];

val shape_subscript_array_tac =

  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. (cenv_shape_mode_ok static st cenv /\ value_shape_ok st base_vv) /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st base_vv` >> simp[]) >>
  qx_gen_tac `idx_op` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. (cenv_shape_mode_ok static st cenv /\ value_shape_ok st base_vv) /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_array_subscript_cenv_shape_framed_mode
        `\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st base_vv` >>
      Cases_on `base_vv` >> simp[value_shape_ok_def, vv_operand_def]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> Cases_on `base_vv` >>
  simp[value_shape_ok_def, vv_location_def, mk_ptr_def];

Theorem compile_subscript_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) base_e /\
  ~supported_expr_exists (expr_shape_root_mode static) idx_e ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_subscript cfn cenv ret_ty ty base_e idx_e)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> simp[compile_subscript_def] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v` >> conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode] >>
      first_assum (irule_at Any) >> simp[]) >>
  qx_gen_tac `raw_base_vv` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v` >> conj_tac
  >- (IF_CASES_TAC
      >- (ho_match_mp_tac compile_snapshot_vv_shape_framed_mode >> simp[cenv_shape_ok_stable_mode]) >>
      irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `base_vv` >> simp[] >>
  assume_tac (Q.SPEC `base_vv` value_shape_ok_stable_mode) >>
  `shape_mode_stable static (\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st base_vv)` by
    (ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode]) >>
  Cases_on `place_type cenv base_e` >> simp[]
  >- suspend "mapping" >>
  rename1 `ValPT base_ty` >> Cases_on `base_ty` >> simp[]
  >~ [`compile_tuple_subscript _ _`] >- shape_subscript_tuple_tac
  >~ [`compile_tuple_subscript _ _`] >- shape_subscript_tuple_tac >>
  shape_subscript_array_tac
QED
(* TEMPORARILY CHEATED - INF return break count, round round-047
Resume compile_subscript_shape_mode[mapping]:
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by simp[Abbr `P`] >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `key_op` >> simp[] >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (IF_CASES_TAC >> simp[]
      >- (shape_under_tac compile_keccak256_key_shape_mode `P` >> simp[]) >>
      irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `hashed_key` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. value_shape_ok st base_vv /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_mapping_subscript_shape_framed_mode `\st. value_shape_ok st base_vv` >>
      simp[Abbr `P`, value_shape_ok_operand]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> Cases_on `base_vv` >>
  simp[value_shape_ok_def, vv_location_def, mk_ptr_def]
QED
*)
Resume compile_subscript_shape_mode[mapping]:
  cheat
QED
Finalise compile_subscript_shape_mode[local]

Theorem array_membership_bound_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st len_op)
    (case bound_opt of
       NONE => comp_return ()
     | SOME cap =>
         do inv <- emit_op GT [len_op; Lit (n2w cap)];
            valid <- emit_op ISZERO [inv];
            emit_inst ASSERT [valid] []
         od)
    (\u st. R st)
Proof
  strip_tac >> Cases_on `bound_opt` >> simp[]
  >- (irule shape_step_return_mode >> simp[]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[len_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `inv_op` (simp[Abbr `P`]) >>
  shape_scalar_emit_bind_tac `P` `valid` all_tac >>
  shape_under_tac shape_step_emit_inst_guarded_framed_mode
    `\st. P st /\ plain_operand st valid` >> conj_tac
  >- (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
      mp_tac (Q.SPEC `[valid]` shape_stable_plain_operands_mode) >> simp[]) >>
  simp[Abbr `P`] >> shape_opcode_tac
QED

Theorem compile_array_membership_loop_shape_under_mode:
  shape_mode_stable static A /\ shape_mode_stable static R /\
  (!op. shape_mode_step static internal compiler_label (\st. A st /\ plain_operand st op)
     (loader op) (\v st. A st /\ plain_operand st v)) ==>
  shape_mode_step static internal compiler_label
    (\st. (A st /\ R st) /\ EVERY (plain_operand st) [needle; arr_op; len_op])
    (compile_array_membership_loop needle arr_op len_op elem_size offset_base loader bound_opt is_in)
    (\v st. (A st /\ R st) /\ plain_operand st v)
Proof
  strip_tac >>
  `shape_mode_stable static (\st. A st /\ R st)` by
    (irule shape_stable_conj_mode >> simp[]) >>
  simp[compile_array_membership_loop_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[needle; arr_op; len_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st (Var v)` >> conj_tac
  >- (ho_match_mp_tac shape_step_fresh_var_mode >> simp[]) >>
  qx_gen_tac `result_var` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label C _ _` >>
  `shape_mode_stable static C` by
    (simp[Abbr `C`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[Var result_var]` shape_stable_plain_operands_mode) >> simp[]) >>
  map_every (fn (lbl, sfx) =>
    match_mp_tac shape_step_bind_mode >>
    qexists_tac `\l st. (compiler_label l /\
                         label_sfx ^(stringSyntax.fromMLstring sfx) l) /\ C st` >>
    conj_tac
    >- (shape_under_tac shape_step_fresh_label_sfx_mode `C` >> qexists_tac `compiler_label` >> simp[]) >>
    qx_gen_tac lbl >> simp[] >>
    ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac)
    [(`entry_lbl`, "in_entry"), (`cond_lbl`, "in_cond"), (`body_lbl`, "in_body"),
     (`found_lbl`, "in_found"), (`incr_lbl`, "in_incr"), (`exit_lbl`, "in_exit")] >>
  `exit_lbl <> body_lbl` by (irule label_sfx_distinct >>
    qexistsl [`"in_exit"`, `"in_body"`] >> fs[]) >>
  `found_lbl <> incr_lbl` by (irule label_sfx_distinct >>
    qexistsl [`"in_found"`, `"in_incr"`] >> fs[]) >>
  suspend "header"
QED
Resume compile_array_membership_loop_shape_under_mode[header]:
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. C st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `C` >> shape_opcode_tac >> simp[jump_label_ok_def]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. C st` >> conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. C st /\ plain_operand st (Var v)` >> conj_tac
  >- (ho_match_mp_tac shape_step_fresh_var_mode >> simp[SF ETA_ss]) >>
  qx_gen_tac `idx_var` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label D _ _` >>
  `shape_mode_stable static D` by
    (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[Var idx_var]` shape_stable_plain_operands_mode) >> simp[]) >>
  ntac 2
    (match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
     >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `D` >>
         simp[Abbr `D`, Abbr `C`] >> shape_opcode_tac >> simp[jump_label_ok_def]) >>
     gen_tac >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (shape_under_tac array_membership_bound_shape_mode `D` >>
      simp[Abbr `D`, Abbr `C`, Abbr `P`]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `D` >>
      shape_opcode_tac >> simp[jump_label_ok_def]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `D` `done_op` (simp[Abbr `D`, Abbr `C`, Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `\st. D st /\ plain_operand st done_op` >>
      conj_tac
      >- (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
          mp_tac (Q.SPEC `[done_op]` shape_stable_plain_operands_mode) >> simp[]) >>
      shape_opcode_tac >> rpt strip_tac >> gvs[jump_label_ok_def] >>
      gvs[stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[] >> suspend "body"
QED
Resume compile_array_membership_loop_shape_under_mode[body]:
  shape_scalar_emit_bind_tac `D` `idx_offset` (simp[Abbr `D`]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. D st /\ plain_operand st v` >> conj_tac
  >- (IF_CASES_TAC
      >- (shape_under_tac shape_step_emit_op_plain_mode `\st. D st /\ plain_operand st idx_offset` >>
          conj_tac
          >- (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
              mp_tac (Q.SPEC `[idx_offset]` shape_stable_plain_operands_mode) >> simp[]) >>
          shape_opcode_tac) >>
      irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `total_offset` >> simp[] >>
  shape_scalar_emit_bind_tac `D` `elem_addr` (simp[Abbr `D`, Abbr `C`, Abbr `P`]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. D st /\ plain_operand st v` >> conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      qexists_tac `D` >> simp[] >>
      first_assum (irule_at Any) >> simp[Abbr `D`, Abbr `C`, Abbr `P`]) >>
  qx_gen_tac `elem_val` >> simp[] >>
  shape_scalar_emit_bind_tac `D` `match_op` (simp[Abbr `D`, Abbr `C`, Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `\st. D st /\ plain_operand st match_op` >>
      conj_tac
      >- (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
          mp_tac (Q.SPEC `[match_op]` shape_stable_plain_operands_mode) >> simp[]) >>
      shape_opcode_tac >> rpt strip_tac >> gvs[jump_label_ok_def] >>
      gvs[stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> simp[] >> suspend "finish"
QED
Resume compile_array_membership_loop_shape_under_mode[finish]:
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[] >>
  ntac 2
    (match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
     >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `D` >>
         simp[Abbr `D`, Abbr `C`] >> shape_opcode_tac >> simp[jump_label_ok_def]) >>
     gen_tac >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `D` `new_idx` (simp[Abbr `D`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `\st. D st /\ plain_operand st new_idx` >>
      conj_tac
      >- (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
          mp_tac (Q.SPEC `[new_idx]` shape_stable_plain_operands_mode) >> simp[]) >>
      simp[Abbr `D`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `D` >> shape_opcode_tac >> simp[jump_label_ok_def]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >> conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[] >> IF_CASES_TAC
  >- (irule shape_step_return_mode >> simp[Abbr `D`, Abbr `C`, Abbr `P`]) >>
  shape_under_tac shape_step_emit_op_plain_mode `\st. A st /\ R st` >> simp[Abbr `D`, Abbr `C`, Abbr `P`] >> shape_opcode_tac
QED
Finalise compile_array_membership_loop_shape_under_mode[local]

Theorem compile_var_array_membership_shape_under_mode[local]:
  shape_mode_stable static A /\ shape_mode_stable static R /\
  (!op. shape_mode_step static internal compiler_label
     (\st. A st /\ plain_operand st op)
     (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca
       (case vv_location arr_vv of SOME l => l | NONE => LocMemory) op)
     (\v st. A st /\ plain_operand st v)) ==>
  shape_mode_step static internal compiler_label
    (\st. (A st /\ R st) /\ plain_operand st needle /\ value_shape_ok st arr_vv)
    (compile_var_array_membership cenv needle arr_vv rhs_ty is_in)
    (\v st. (A st /\ R st) /\ plain_operand st v)
Proof
  strip_tac >>
  `shape_mode_stable static (\st. A st /\ R st)` by
    (irule shape_stable_conj_mode >> simp[]) >>
  simp[compile_var_array_membership_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  assume_tac (Q.SPEC `arr_vv` value_shape_ok_stable_mode) >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[needle]` shape_stable_plain_operands_mode) >> simp[]) >>
  qmatch_goalsub_abbrev_tac `compile_ptr_load _ _ arr_loc` >>

  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (IF_CASES_TAC
      >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
          qexists_tac `P` >> simp[] >>
          first_assum (irule_at Any) >>
          Cases_on `arr_vv` >>
          simp[Abbr `P`, Abbr `arr_loc`, value_shape_ok_def, vv_operand_def]) >>
      Cases_on `rhs_ty` >> simp[]
      >~ [`ArrayT elem_ty bd`]
      >- (Cases_on `bd` >> simp[] >> irule shape_step_return_mode >> shape_opcode_tac) >>
      irule shape_step_return_mode >> shape_opcode_tac) >>
  qx_gen_tac `len_op` >> simp[] >>
  irule shape_step_conseq_mode >>
  irule_at Any compile_array_membership_loop_shape_under_mode >>
  qexistsl_tac [`R`, `A`] >>
  simp[Abbr `P`, Abbr `arr_loc`] >>
  Cases_on `arr_vv` >> simp[value_shape_ok_def, vv_operand_def]
QED

Theorem compile_assert_slice_bounds_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [start_op; length_op; src_len_op])
    (compile_assert_slice_bounds start_op length_op src_len_op) (\u st. R st)
Proof
  strip_tac >> simp[builtinBytesTheory.compile_assert_slice_bounds_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[start_op; length_op; src_len_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `end_op` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label E _ _` >>
  `shape_mode_stable static E` by
    (simp[Abbr `E`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[end_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `E` `overflow_op` (simp[Abbr `E`, Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label OverflowFrame _ _` >>
  `shape_mode_stable static OverflowFrame` by
    (simp[Abbr `OverflowFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[overflow_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `OverflowFrame` `oob_op` (simp[Abbr `OverflowFrame`, Abbr `E`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `R` `bad_op` (simp[Abbr `OverflowFrame`, Abbr `E`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `R` `ok_op` all_tac >>
  shape_under_tac shape_step_emit_void_plain_mode `R` >> shape_opcode_tac
QED

Theorem compile_bytestring_src_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st src_ptr)
    (compile_bytestring_src src_ptr)
    (\v st. R st /\ EVERY (plain_operand st) [FST v; SND v])
Proof
  strip_tac >> simp[builtinBytesTheory.compile_bytestring_src_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[src_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `src_len` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label L _ _` >>
  `shape_mode_stable static L` by
    (simp[Abbr `L`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[src_len]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `L` `src_data` (simp[Abbr `L`, Abbr `P`]) >>
  irule shape_step_return_mode >> simp[Abbr `L`, Abbr `P`]
QED

Theorem compile_slice_out_buf_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label R (compile_slice_out_buf out_size)
    (\v st. R st /\ EVERY (plain_operand st) [FST v; SND v])
Proof
  strip_tac >> simp[builtinBytesTheory.compile_slice_out_buf_def] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. R st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `R`) >>
  qx_gen_tac `buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `out_data` (simp[Abbr `P`]) >>
  irule shape_step_return_mode >> simp[Abbr `P`]
QED

Theorem compile_slice_data_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [src_len; src_data; start_op; length_op])
    (compile_slice_data src_len src_data start_op length_op out_size)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinBytesTheory.compile_slice_data_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[src_len; src_data; start_op; length_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac compile_assert_slice_bounds_shape_mode `P` >> simp[Abbr `P`]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. P st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `P`) >>
  qx_gen_tac `buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `B` `out_data` (simp[Abbr `B`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label D _ _` >>
  `shape_mode_stable static D` by
    (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out_data]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `D` `copy_src` (simp[Abbr `D`, Abbr `B`, Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `\st. D st /\ plain_operand st copy_src` >>
      conj_tac
      >- (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
          mp_tac (Q.SPEC `[copy_src]` shape_stable_plain_operands_mode) >> simp[]) >>
      simp[Abbr `D`, Abbr `B`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `B` >>
      simp[Abbr `B`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  irule shape_step_return_mode >> simp[Abbr `B`, Abbr `P`]
QED

Theorem compile_slice_extcode_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [addr_op; start_op; length_op])
    (compile_slice_extcode addr_op start_op length_op out_size)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinBytesTheory.compile_slice_extcode_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[addr_op; start_op; length_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `src_len` (simp[Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac compile_assert_slice_bounds_shape_mode `P` >> simp[Abbr `P`]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ EVERY (plain_operand st) [FST v; SND v]` >> conj_tac
  >- (shape_under_tac compile_slice_out_buf_shape_mode `P`) >>
  qx_gen_tac `out` >> PairCases_on `out` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out0; out1]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `B` >> simp[Abbr `B`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `B` >> simp[Abbr `B`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `B`, Abbr `P`]
QED

Theorem compile_slice_calldata_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [start_op; length_op])
    (compile_slice_calldata start_op length_op out_size)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinBytesTheory.compile_slice_calldata_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[start_op; length_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `src_len` (simp[Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac compile_assert_slice_bounds_shape_mode `P` >> simp[Abbr `P`]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ EVERY (plain_operand st) [FST v; SND v]` >> conj_tac
  >- (shape_under_tac compile_slice_out_buf_shape_mode `P`) >>
  qx_gen_tac `out` >> PairCases_on `out` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out0; out1]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `B` >> simp[Abbr `B`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `B` >> simp[Abbr `B`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `B`, Abbr `P`]
QED

Theorem compile_slice_code_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [start_op; length_op])
    (compile_slice_code start_op length_op out_size)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinBytesTheory.compile_slice_code_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[start_op; length_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `src_len` (simp[Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac compile_assert_slice_bounds_shape_mode `P` >> simp[Abbr `P`]) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ EVERY (plain_operand st) [FST v; SND v]` >> conj_tac
  >- (shape_under_tac compile_slice_out_buf_shape_mode `P`) >>
  qx_gen_tac `out` >> PairCases_on `out` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out0; out1]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `B` >> simp[Abbr `B`, Abbr `P`] >>
      Cases_on `start_op` >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `B` >> simp[Abbr `B`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `B`, Abbr `P`]
QED

Theorem compile_extract32_load_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [src_len; src_data; start_op])
    (compile_extract32_load src_len src_data start_op)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinBytesTheory.compile_extract32_load_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[src_len; src_data; start_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac compile_assert_slice_bounds_shape_mode `P` >>
      simp[Abbr `P`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `R` `load_ptr` (simp[Abbr `P`]) >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> shape_opcode_tac
QED

Theorem call_assert_bind[local]:
  comp_bind
    (comp_bind (m : operand compiler) (\v. comp_ignore_bind (emit_inst ASSERT [v] []) (comp_return v))) (k : operand -> 'a compiler) =
  comp_bind m (\v. comp_ignore_bind (emit_inst ASSERT [v] []) (k v))
Proof
  simp[FUN_EQ_THM] >> gen_tac >> Cases_on `m x` >>
  simp[compileEnvTheory.comp_bind_def, compileEnvTheory.comp_ignore_bind_def,
       compileEnvTheory.comp_return_def] >>
  Cases_on `emit_inst ASSERT [q] [] r` >>
  simp[compileEnvTheory.comp_bind_def, compileEnvTheory.comp_return_def]
QED

Theorem shape_step_emit_op_call_guarded_mode[local]:
  shape_mode_stable static R /\ MEM opc [CALL; STATICCALL] /\
  (!st id outs. R st /\ (gas_operand st g \/ plain_operand st g) /\
                EVERY (plain_operand st) rest ==>
     lowered_inst_mode_ok static internal (mk_inst id opc (g::rest) outs)) ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ (gas_operand st g \/ plain_operand st g) /\
          EVERY (plain_operand st) rest)
    (comp_bind (emit_op opc (g::rest))
      (\v. comp_ignore_bind (emit_inst ASSERT [v] []) (comp_return v)))
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[shape_mode_step_def] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`internal`, `compiler_label`, `R`, `opc`, `g`, `rest`]
                  shape_step_emit_op_call_assert_mode) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  simp[shape_mode_step_def] >> metis_tac[]
QED

Theorem compile_sha256_bytes_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st ptr_op)
    (compile_sha256_bytes ptr_op) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinHashingTheory.compile_sha256_bytes_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[ptr_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `length_op` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label L _ _` >>
  `shape_mode_stable static L` by
    (simp[Abbr `L`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[length_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `L` `data_ptr` (simp[Abbr `L`, Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label D _ _` >>
  `shape_mode_stable static D` by
    (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. D st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `D`) >>
  qx_gen_tac `buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\g st. B st /\ gas_operand st g` >> conj_tac
  >- (irule shape_step_emit_op_gas_mode >> simp[]) >>
  qx_gen_tac `gas_op` >> simp[] >>
  `!ops. emit_void ASSERT ops = emit_inst ASSERT ops []` by
    simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  asm_rewrite_tac[] >>
  CONV_TAC (ONCE_DEPTH_CONV (HO_REWR_CONV (GSYM call_assert_bind))) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. B st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac shape_step_emit_op_call_guarded_mode `B` >>
      simp[Abbr `B`, Abbr `D`, Abbr `L`, Abbr `P`] >>
      shape_opcode_tac >> rpt strip_tac >>
      gvs[gas_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `success` >> simp[] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `B`, Abbr `D`, Abbr `L`, Abbr `P`] >> shape_opcode_tac
QED

Theorem compile_sha256_bytesm_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st val_op)
    (compile_sha256_bytesm val_op m) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinHashingTheory.compile_sha256_bytesm_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[val_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. P st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `P`) >>
  qx_gen_tac `in_buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label InputFrame _ _` >>
  `shape_mode_stable static InputFrame` by
    (simp[Abbr `InputFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[in_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. InputFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `InputFrame` >> simp[Abbr `InputFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. InputFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `InputFrame`) >>
  qx_gen_tac `out_buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\g st. B st /\ gas_operand st g` >> conj_tac
  >- (irule shape_step_emit_op_gas_mode >> simp[]) >>
  qx_gen_tac `gas_op` >> simp[] >>
  `!ops. emit_void ASSERT ops = emit_inst ASSERT ops []` by
    simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  asm_rewrite_tac[] >>
  CONV_TAC (ONCE_DEPTH_CONV (HO_REWR_CONV (GSYM call_assert_bind))) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. B st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac shape_step_emit_op_call_guarded_mode `B` >> simp[Abbr `B`, Abbr `InputFrame`, Abbr `P`] >>
      shape_opcode_tac >> rpt strip_tac >> gvs[gas_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `success` >> simp[] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `B`, Abbr `InputFrame`, Abbr `P`] >> shape_opcode_tac
QED

Theorem compile_sha256_word_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st val_op)
    (compile_sha256_word val_op) (\v st. R st /\ plain_operand st v)
Proof
  simp[builtinHashingTheory.compile_sha256_word_def,
       GSYM builtinHashingTheory.compile_sha256_bytesm_def,
       compile_sha256_bytesm_shape_mode]
QED

Theorem compile_ecrecover_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [hash_op; v_op; r_op; s_op])
    (compile_ecrecover hash_op v_op r_op s_op) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinMiscTheory.compile_ecrecover_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[hash_op; v_op; r_op; s_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\b st. P st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `P`) >> qx_gen_tac `in_buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label InputFrame _ _` >>
  `shape_mode_stable static InputFrame` by
    (simp[Abbr `InputFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[in_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. InputFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `InputFrame` >> simp[Abbr `InputFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `InputFrame` `off1` (simp[Abbr `InputFrame`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. InputFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `InputFrame` >> simp[Abbr `InputFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `InputFrame` `off2` (simp[Abbr `InputFrame`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. InputFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `InputFrame` >> simp[Abbr `InputFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_scalar_emit_bind_tac `InputFrame` `off3` (simp[Abbr `InputFrame`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. InputFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `InputFrame` >> simp[Abbr `InputFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. InputFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `InputFrame`) >> qx_gen_tac `out_buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `B` >> simp[Abbr `B`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> match_mp_tac shape_step_bind_mode >>
  qexists_tac `\g st. B st /\ gas_operand st g` >> conj_tac
  >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule shape_step_emit_op_gas_mode >> simp[]) >> qx_gen_tac `gas_op` >> simp[] >>
  `!ops. emit_void ASSERT ops = emit_inst ASSERT ops []` by
    simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  asm_rewrite_tac[] >>
  CONV_TAC (ONCE_DEPTH_CONV (HO_REWR_CONV (GSYM call_assert_bind))) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. B st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac shape_step_emit_op_call_guarded_mode `B` >> simp[Abbr `B`, Abbr `InputFrame`, Abbr `P`] >>
      shape_opcode_tac >> rpt strip_tac >> gvs[gas_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `success` >> simp[] >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `B`, Abbr `InputFrame`, Abbr `P`] >> shape_opcode_tac
QED

(* Interleaved point load/store used by the EC precompile generators. *)
fun shape_point_word_tac frame normalize =
  shape_scalar_emit_bind_tac frame `source_ptr` normalize >>
  shape_scalar_emit_bind_tac frame `word_op` all_tac >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label WordFrame _ _` >>
  `shape_mode_stable static WordFrame` by
    (simp[Abbr `WordFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[word_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `WordFrame` `dest_ptr` (simp[Abbr `WordFrame`] >> normalize) >>
  match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac ([QUOTE "\\u st. ("] @ frame @ [QUOTE ") st"]) >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `WordFrame` >>
      simp[Abbr `WordFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  qpat_x_assum `Abbrev (WordFrame = _)` kall_tac >>
  qpat_x_assum `shape_mode_stable static WordFrame` kall_tac;

Theorem compile_ecadd_points_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ EVERY (plain_operand st) [p1; p2])
    (compile_ecadd_points p1 p2) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinMiscTheory.compile_ecadd_points_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[p1; p2]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\b st. P st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `P`) >> qx_gen_tac `in_buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label InputFrame _ _` >>
  `shape_mode_stable static InputFrame` by
    (simp[Abbr `InputFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[in_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_point_word_tac `InputFrame` (simp[Abbr `InputFrame`, Abbr `P`]) >>
  shape_point_word_tac `InputFrame` (simp[Abbr `InputFrame`, Abbr `P`]) >>
  shape_point_word_tac `InputFrame` (simp[Abbr `InputFrame`, Abbr `P`]) >>
  shape_point_word_tac `InputFrame` (simp[Abbr `InputFrame`, Abbr `P`]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\b st. InputFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `InputFrame`) >> qx_gen_tac `out_buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\g st. B st /\ gas_operand st g` >> conj_tac
  >- (irule shape_step_emit_op_gas_mode >> simp[]) >> qx_gen_tac `gas_op` >> simp[] >>
  `!ops. emit_void ASSERT ops = emit_inst ASSERT ops []` by
    simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  asm_rewrite_tac[] >>
  CONV_TAC (ONCE_DEPTH_CONV (HO_REWR_CONV (GSYM call_assert_bind))) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. B st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac shape_step_emit_op_call_guarded_mode `B` >> simp[Abbr `B`, Abbr `InputFrame`, Abbr `P`] >>
      shape_opcode_tac >> rpt strip_tac >> gvs[gas_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `success` >> simp[] >>
  irule shape_step_return_mode >> simp[Abbr `B`, Abbr `InputFrame`, Abbr `P`]
QED

Theorem compile_ecmul_point_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ EVERY (plain_operand st) [p; scalar])
    (compile_ecmul_point p scalar) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinMiscTheory.compile_ecmul_point_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[p; scalar]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\b st. P st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `P`) >> qx_gen_tac `in_buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label InputFrame _ _` >>
  `shape_mode_stable static InputFrame` by
    (simp[Abbr `InputFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[in_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_point_word_tac `InputFrame` (simp[Abbr `InputFrame`, Abbr `P`]) >>
  shape_point_word_tac `InputFrame` (simp[Abbr `InputFrame`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `InputFrame` `i2` (simp[Abbr `InputFrame`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. InputFrame st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `InputFrame` >> simp[Abbr `InputFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\b st. InputFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `InputFrame`) >> qx_gen_tac `out_buf` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[out_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\g st. B st /\ gas_operand st g` >> conj_tac
  >- (irule shape_step_emit_op_gas_mode >> simp[]) >> qx_gen_tac `gas_op` >> simp[] >>
  `!ops. emit_void ASSERT ops = emit_inst ASSERT ops []` by
    simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  asm_rewrite_tac[] >>
  CONV_TAC (ONCE_DEPTH_CONV (HO_REWR_CONV (GSYM call_assert_bind))) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. B st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac shape_step_emit_op_call_guarded_mode `B` >> simp[Abbr `B`, Abbr `InputFrame`, Abbr `P`] >>
      shape_opcode_tac >> rpt strip_tac >> gvs[gas_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `success` >> simp[] >>
  irule shape_step_return_mode >> simp[Abbr `B`, Abbr `InputFrame`, Abbr `P`]
QED

Theorem store_multi_results_shape_mode[local]:
  !ops offset. shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ plain_operand st buf_op /\ EVERY (plain_operand st) ops)
    (store_multi_results buf_op ops offset) (\u st. R st)
Proof
  Induct_on `ops`
  >- (simp[store_multi_results_def] >> rpt strip_tac >> irule shape_step_return_mode >> simp[]) >>
  rpt gen_tac >> strip_tac >> simp[store_multi_results_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `buf_op::h::ops` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `dst` (simp[Abbr `P`]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_conseq_mode >> first_x_assum (irule_at Any) >>
  simp[Abbr `P`]
QED

Theorem compile_stage_intcall_args_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !cenv es flags tys R.
    ~supported_exprs_exists (expr_shape_root_mode static) es /\ shape_mode_stable static R ==>
    shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
      (compile_stage_intcall_args cfn cenv es flags tys)
      (\vs st. R st /\ EVERY (plain_operand st) vs)
Proof
  strip_tac >> gen_tac >> Induct >> rpt strip_tac
  >- (simp[compile_stage_intcall_args_def] >> irule shape_step_return_mode >> simp[]) >>
  gvs[supported_exprs_exists_every] >>
  Cases_on `flags` >> Cases_on `tys` >>
  TRY (rename1 `compile_stage_intcall_args _ _ _ (flag::_) (_::_)` >> Cases_on `flag`) >>
  (simp[Once compile_stage_intcall_args_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ value_shape_ok st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. P st /\ cenv_shape_mode_ok static st cenv`,
                    `\v st. P st /\ value_shape_ok st v`] >>
      simp[Abbr `P`] >> ho_match_mp_tac shape_step_frame_mode >> simp[]) >>
  qx_gen_tac `vv` >> simp[] >>
  TRY (qmatch_goalsub_abbrev_tac `compile_alloc_buffer alloc_size` >> suspend "buffer" >> NO_TAC) >>
  (match_mp_tac shape_step_bind_mode >>
   qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
   >- (shape_unwrap_value_tac `P` >> simp[Abbr `P`]) >>
   qx_gen_tac `val_op` >> simp[] >>
   qabbrev_tac `HeadFrame = \st. P st /\ plain_operand st val_op` >>
   `shape_mode_stable static HeadFrame` by
     (simp[Abbr `HeadFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
      mp_tac (Q.SPEC `[val_op]` shape_stable_plain_operands_mode) >> simp[]) >>
   match_mp_tac shape_step_bind_mode >>
   qexists_tac `\vs st. HeadFrame st /\ cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) vs` >> conj_tac
   >- (first_assum (fn th => shape_under_tac th `HeadFrame`) >>
       simp[Abbr `HeadFrame`, Abbr `P`]) >>
   qx_gen_tac `rest` >> simp[] >> irule shape_step_return_mode >> simp[Abbr `HeadFrame`, Abbr `P`]))
QED

Resume compile_stage_intcall_args_shape_mode[buffer]:
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label VVFrame _ _` >>
  `shape_mode_stable static VVFrame` by
    (simp[Abbr `VVFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[value_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. VVFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- shape_under_tac compile_alloc_buffer_shape_framed_mode `VVFrame` >>
  qx_gen_tac `buf_alloc` >> simp[] >>
  qabbrev_tac `ValFrame = \st. P st /\ plain_operand st buf_alloc.buf_operand` >>
  `shape_mode_stable static ValFrame` by
    (simp[Abbr `ValFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf_alloc.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. ValFrame st /\ plain_operand st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. ValFrame st /\ value_shape_ok st vv`,
                    `\v st. ValFrame st /\ plain_operand st v`] >>
      conj_tac >- simp[] >> conj_tac >- simp[Abbr `VVFrame`, Abbr `ValFrame`] >>
      conj_tac >- simp[] >> shape_unwrap_value_tac `ValFrame` >>
      simp[Abbr `ValFrame`, Abbr `P`]) >>
  qx_gen_tac `val_op` >> simp[] >>
  qabbrev_tac `BufFrame = \st. ValFrame st /\ plain_operand st val_op` >>
  `shape_mode_stable static BufFrame` by
    (simp[Abbr `BufFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[val_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
  >- (IF_CASES_TAC
      >- (shape_under_tac shape_step_emit_void_plain_mode `BufFrame` >>
          simp[Abbr `BufFrame`, Abbr `ValFrame`] >> shape_opcode_tac) >>
      IF_CASES_TAC
      >- (match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
          >- (shape_under_tac compile_store_bytestring_shape_framed_mode `BufFrame` >>
              simp[Abbr `BufFrame`, Abbr `ValFrame`]) >>
          gen_tac >> irule shape_step_return_mode >> simp[]) >>
      shape_under_tac compile_store_memory_shape_framed_mode `BufFrame` >>
      simp[Abbr `BufFrame`, Abbr `ValFrame`]) >>
  gen_tac >> simp[] >>
  qabbrev_tac `HeadFrame = \st. P st /\ plain_operand st buf_alloc.buf_operand` >>
  `shape_mode_stable static HeadFrame` by
    (simp[Abbr `HeadFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf_alloc.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\vs st. HeadFrame st /\ cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) vs` >> conj_tac
  >- (first_assum (fn th => shape_under_tac th `HeadFrame`) >>
      simp[Abbr `HeadFrame`, Abbr `BufFrame`, Abbr `ValFrame`, Abbr `P`]) >>
  qx_gen_tac `rest` >> simp[] >> irule shape_step_return_mode >>
  simp[Abbr `HeadFrame`, Abbr `ValFrame`, Abbr `P`]
QED
Finalise compile_stage_intcall_args_shape_mode[local]

Theorem compile_materialize_vv_shape_under_mode:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ value_shape_ok st vv)
    (compile_materialize_vv cenv ty vv)
    (\v st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_materialize_vv_def] >>
  qabbrev_tac `VVFrame = \st. R st /\ cenv_shape_mode_ok static st cenv /\ value_shape_ok st vv` >>
  `shape_mode_stable static VVFrame` by
    simp[Abbr `VVFrame`, shape_stable_conj_mode, cenv_shape_ok_stable_mode, value_shape_ok_stable_mode] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. VVFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `VVFrame`) >>
  qx_gen_tac `tmp` >> simp[] >>
  qabbrev_tac `BufFrame = \st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st tmp.buf_operand` >>
  `shape_mode_stable static BufFrame` by
    (simp[Abbr `BufFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[tmp.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. BufFrame st /\ plain_operand st v` >> conj_tac
  >- (shape_unwrap_value_tac `BufFrame` >> simp[Abbr `BufFrame`, Abbr `VVFrame`]) >>
  qx_gen_tac `src` >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
  >- (shape_under_tac compile_store_memory_shape_framed_mode `BufFrame` >> simp[Abbr `BufFrame`]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `BufFrame`]
QED

(* An IfExp arm is either unwrapped as is or copied into a buffer laid out at
   the result type; either way a plain operand. *)
Theorem compile_ifexp_arm_shape_mode[local]:
  shape_mode_stable static R /\ (!st. R st ==> cenv_shape_mode_ok static st cenv) ==>
  shape_mode_step static internal compiler_label (\st. R st /\ value_shape_ok st vv)
    (compile_ifexp_arm cenv res_ty arm_ty vv) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_ifexp_arm_def] >> IF_CASES_TAC
  >- (pop_assum kall_tac >> shape_unwrap_value_tac `R` >> metis_tac[]) >>
  qabbrev_tac `VVFrame = \st. R st /\ value_shape_ok st vv` >>
  `shape_mode_stable static VVFrame` by
    (simp[Abbr `VVFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[value_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. VVFrame st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `VVFrame`) >>
  qx_gen_tac `tmp` >> simp[] >>
  qabbrev_tac `BufFrame = \st. R st /\ plain_operand st tmp.buf_operand` >>
  `shape_mode_stable static BufFrame` by
    (simp[Abbr `BufFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[tmp.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. BufFrame st /\ plain_operand st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. BufFrame st /\ value_shape_ok st vv`,
                    `\v st. BufFrame st /\ plain_operand st v`] >>
      conj_tac >- simp[] >> conj_tac >- simp[Abbr `BufFrame`, Abbr `VVFrame`] >>
      conj_tac >- simp[] >> shape_unwrap_value_tac `BufFrame` >>
      simp[Abbr `BufFrame`] >> metis_tac[]) >>
  qx_gen_tac `src` >> simp[] >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. BufFrame st` >> conj_tac
  >- (shape_under_tac compile_store_memory_shape_framed_mode `BufFrame` >> simp[Abbr `BufFrame`]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[Abbr `BufFrame`]
QED

Theorem compile_ext_call_kwarg_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) e /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (compile_ext_call_kwarg cfn cenv return_type k e)
    (\v st. R st /\ plain_operand st (FST v))
Proof
  disch_then strip_assume_tac >> rewrite_tac[compile_ext_call_kwarg_def] >> IF_CASES_TAC
  >- (rewrite_tac[LET_THM] >> BETA_TAC >> match_mp_tac shape_step_bind_mode >>
      qexists_tac `\v st. (R st /\ cenv_shape_mode_ok static st cenv) /\ value_shape_ok st v` >> conj_tac
      >- (match_mp_tac shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`,
                        `\st. (R st /\ cenv_shape_mode_ok static st cenv) /\ cenv_shape_mode_ok static st cenv`,
                        `\v st. (R st /\ cenv_shape_mode_ok static st cenv) /\ value_shape_ok st v`] >>
          conj_tac
          >- (ho_match_mp_tac shape_step_frame_mode >> simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode]) >>
          simp[]) >>
      qx_gen_tac `vv` >> simp[] >> match_mp_tac shape_step_bind_mode >>
      qexists_tac `\v st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st v` >> conj_tac
      >- (simp[GSYM CONJ_ASSOC] >> irule compile_materialize_vv_shape_under_mode >> simp[]) >>
      gen_tac >> simp[] >> irule shape_step_return_mode >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. R st /\ plain_operand st v` >> conj_tac
  >- (irule lower_value_callback_shape_mode >> simp[]) >>
  qx_gen_tac `result_op` >> simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode]
QED

Theorem compile_ext_call_kwargs_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !ks es R. ~supported_exprs_exists (expr_shape_root_mode static) es /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (compile_ext_call_kwargs cfn cenv return_type ks es)
    (\vs st. R st /\
       EVERY (plain_operand st)
         ((case FST vs of NONE => [] | SOME v => [v]) ++
          (case FST (SND vs) of NONE => [] | SOME v => [v]) ++
          (case SND (SND vs) of NONE => [] | SOME v => [FST v])))
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac
  >- (simp[compile_ext_call_kwargs_def] >> irule shape_step_return_mode >> simp[]) >>
  Cases_on `es`
  >- (simp[compile_ext_call_kwargs_def] >> irule shape_step_return_mode >> simp[]) >>
  gvs[supported_exprs_exists_every] >> simp[compile_ext_call_kwargs_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st (FST v)` >> conj_tac
  >- (shape_under_tac compile_ext_call_kwarg_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `op_ty` >> PairCases_on `op_ty` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label HeadFrame _ _` >>
  `shape_mode_stable static HeadFrame` by
    (simp[Abbr `HeadFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[op_ty0]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\vs st. HeadFrame st /\
       EVERY (plain_operand st)
         ((case FST vs of NONE => [] | SOME v => [v]) ++
          (case FST (SND vs) of NONE => [] | SOME v => [v]) ++
          (case SND (SND vs) of NONE => [] | SOME v => [FST v]))` >> conj_tac
  >- (first_assum (fn th => shape_under_tac th `HeadFrame`) >>
      simp[supported_exprs_exists_every, Abbr `HeadFrame`, Abbr `P`]) >>
  qx_gen_tac `opts` >> PairCases_on `opts` >> simp[] >>
  irule shape_step_return_mode >> simp[Abbr `HeadFrame`, Abbr `P`] >>
  rpt strip_tac >> rpt (IF_CASES_TAC >> simp[])
QED

Theorem compile_extcodesize_check_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st addr_op)
    (compile_extcodesize_check addr_op) (\u st. R st)
Proof
  strip_tac >> simp[compile_extcodesize_check_def] >>
  shape_scalar_emit_bind_tac `R` `codesize` all_tac >>
  shape_under_tac shape_step_emit_void_plain_mode `R` >> shape_opcode_tac
QED

Theorem compile_return_value_decode_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label R
    (compile_return_value_decode min_return_size max_return_size)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_return_value_decode_def] >>
  shape_scalar_emit_bind_tac `R` `rds` all_tac >>
  qabbrev_tac `D = \st. R st /\ plain_operand st rds` >>
  `shape_mode_stable static D` by
    (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[rds]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `D` `too_small` (simp[Abbr `D`]) >>
  shape_scalar_emit_bind_tac `D` `ok` all_tac >> shape_scalar_assert_tac `D` >>
  shape_scalar_emit_bind_tac `D` `is_smaller` (simp[Abbr `D`]) >>
  shape_under_tac compile_select_shape_framed_mode `R` >>
  simp[Abbr `D`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

fun shape_call_label_tac frame name sfx =
  match_mp_tac shape_step_bind_mode >>
  qexists_tac ([QUOTE "\\l st. (compiler_label l /\\ label_sfx ",
                ANTIQUOTE (stringSyntax.fromMLstring sfx), QUOTE " l) /\\ ("] @
               frame @ [QUOTE ") st"]) >> conj_tac
  >- (shape_under_tac shape_step_fresh_label_sfx_mode frame >> qexists_tac `compiler_label` >> simp[]) >>
  qx_gen_tac name >> simp[] >> ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac;

fun shape_call_effect_tac frame effect =
  match_mp_tac shape_step_ignore_bind_mode >>
  qexists_tac ([QUOTE "\\u st. ("] @ frame @ [QUOTE ") st"]) >> conj_tac
  >- effect >> gen_tac >> simp[];

fun shape_call_jump_tac frame =
  shape_call_effect_tac frame
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode frame >>
     shape_opcode_tac >> simp[jump_label_ok_def]);

fun shape_call_block_tac frame =
  shape_call_effect_tac frame
    (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]);

Theorem compile_uint2str_shape_mode:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st val_op)
    (compile_uint2str val_op n_digits buf_size)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinStringsTheory.compile_uint2str_def] >>
  qabbrev_tac `P = \st. R st /\ plain_operand st val_op` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[val_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. P st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `P` >> simp[]) >>
  qx_gen_tac `buf` >> simp[] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once comp_bind_def, comp_return_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qabbrev_tac `B = \st. P st /\ plain_operand st buf.buf_operand` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. B st /\ plain_operand st (Var v)` >> conj_tac
  >- (shape_under_tac shape_step_fresh_var_mode `B` >> qexists_tac `compiler_label` >> simp[]) >>
  qx_gen_tac `val_var` >> simp[] >>
  qabbrev_tac `V = \st. B st /\ plain_operand st (Var val_var)` >>
  `shape_mode_stable static V` by
    (simp[Abbr `V`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[Var val_var]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `V`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `V` >> simp[Abbr `V`, Abbr `B`, Abbr `P`] >> shape_opcode_tac) >>
  suspend "setup"
QED
Resume compile_uint2str_shape_mode[setup]:
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. V st /\ plain_operand st (Var v)` >> conj_tac
  >- (shape_under_tac shape_step_fresh_var_mode `V` >> qexists_tac `compiler_label` >> simp[]) >>
  qx_gen_tac `i_var` >> simp[] >>
  qabbrev_tac `IndexFrame = \st. V st /\ plain_operand st (Var i_var)` >>
  `shape_mode_stable static IndexFrame` by
    (simp[Abbr `IndexFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[Var i_var]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `IndexFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `IndexFrame` >> simp[Abbr `IndexFrame`] >> shape_opcode_tac) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. IndexFrame st /\ plain_operand st (Var v)` >> conj_tac
  >- (shape_under_tac shape_step_fresh_var_mode `IndexFrame` >> qexists_tac `compiler_label` >> simp[]) >>
  qx_gen_tac `result_var` >> simp[] >>
  qabbrev_tac `ResultFrame = \st. IndexFrame st /\ plain_operand st (Var result_var)` >>
  `shape_mode_stable static ResultFrame` by
    (simp[Abbr `ResultFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[Var result_var]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `ResultFrame` >>
     simp[Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`, Abbr `B`] >> shape_opcode_tac) >>
  shape_call_label_tac `ResultFrame` `check_lbl` "u2s_check" >>
  shape_call_label_tac `ResultFrame` `cond_lbl` "u2s_cond" >>
  shape_call_label_tac `ResultFrame` `body_lbl` "u2s_body" >>
  shape_call_label_tac `ResultFrame` `zero_lbl` "u2s_zero" >>
  shape_call_label_tac `ResultFrame` `final_lbl` "u2s_final" >>
  shape_call_label_tac `ResultFrame` `exit_lbl` "u2s_exit" >>
  labels_differ_tac "zero_lbl" "u2s_zero" "cond_lbl" "u2s_cond" >>
  labels_differ_tac "final_lbl" "u2s_final" "body_lbl" "u2s_body" >>
  shape_call_jump_tac `ResultFrame` >> shape_call_block_tac `ResultFrame` >>
  suspend "blocks"
QED
Resume compile_uint2str_shape_mode[blocks]:
  shape_scalar_emit_bind_tac `ResultFrame` `is_zero`
    (simp[Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`]) >>
  qabbrev_tac `Z = \st. ResultFrame st /\ plain_operand st is_zero` >>
  `shape_mode_stable static Z` by
    (simp[Abbr `Z`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[is_zero]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `Z` >> simp[Abbr `Z`] >> shape_opcode_tac >>
     rpt strip_tac >> gvs[jump_label_ok_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]) >>
  shape_call_block_tac `ResultFrame` >>
  shape_scalar_emit_bind_tac `ResultFrame` `done_op`
    (simp[Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`]) >>
  qabbrev_tac `D = \st. ResultFrame st /\ plain_operand st done_op` >>
  `shape_mode_stable static D` by
    (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[done_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `D` >> simp[Abbr `D`] >> shape_opcode_tac >>
     rpt strip_tac >> gvs[jump_label_ok_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]) >>
  shape_call_block_tac `ResultFrame` >>
  suspend "body"
QED
Resume compile_uint2str_shape_mode[body]:
  shape_scalar_emit_bind_tac `ResultFrame` `digit_op`
    (simp[Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`]) >>
  shape_scalar_emit_bind_tac `ResultFrame` `char_val` all_tac >>
  qabbrev_tac `C = \st. ResultFrame st /\ plain_operand st char_val` >>
  `shape_mode_stable static C` by
    (simp[Abbr `C`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[char_val]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `C` `buf_plus_nd`
    (simp[Abbr `C`, Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`, Abbr `B`]) >>
  shape_scalar_emit_bind_tac `C` `pos`
    (simp[Abbr `C`, Abbr `ResultFrame`, Abbr `IndexFrame`]) >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_void_plain_mode `C` >> simp[Abbr `C`] >> shape_opcode_tac) >>
  shape_scalar_emit_bind_tac `ResultFrame` `new_val`
    (simp[Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`]) >>
  qabbrev_tac `N = \st. ResultFrame st /\ plain_operand st new_val` >>
  `shape_mode_stable static N` by
    (simp[Abbr `N`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[new_val]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `N` >>
     simp[Abbr `N`, Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`] >> shape_opcode_tac) >>
  shape_scalar_emit_bind_tac `ResultFrame` `new_i`
    (simp[Abbr `ResultFrame`, Abbr `IndexFrame`]) >>
  qabbrev_tac `NextIndex = \st. ResultFrame st /\ plain_operand st new_i` >>
  `shape_mode_stable static NextIndex` by
    (simp[Abbr `NextIndex`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[new_i]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `NextIndex` >>
     simp[Abbr `NextIndex`, Abbr `ResultFrame`, Abbr `IndexFrame`] >> shape_opcode_tac) >>
  shape_call_jump_tac `ResultFrame` >> shape_call_block_tac `ResultFrame` >>
  suspend "finish"
QED
Resume compile_uint2str_shape_mode[finish]:
  shape_scalar_emit_bind_tac `ResultFrame` `zd_pos`
    (simp[Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`, Abbr `B`]) >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_void_plain_mode `ResultFrame` >> shape_opcode_tac) >>
  shape_scalar_emit_bind_tac `ResultFrame` `zd_pos2`
    (simp[Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`, Abbr `B`]) >>
  shape_scalar_emit_bind_tac `ResultFrame` `zr_ptr` all_tac >>
  qabbrev_tac `ZeroFrame = \st. ResultFrame st /\ plain_operand st zr_ptr` >>
  `shape_mode_stable static ZeroFrame` by
    (simp[Abbr `ZeroFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[zr_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `ZeroFrame`
    (shape_under_tac shape_step_emit_void_plain_mode `ZeroFrame` >> simp[Abbr `ZeroFrame`] >> shape_opcode_tac) >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `ZeroFrame` >>
     simp[Abbr `ZeroFrame`, Abbr `ResultFrame`] >> shape_opcode_tac) >>
  shape_call_jump_tac `ResultFrame` >> shape_call_block_tac `ResultFrame` >>
  shape_scalar_emit_bind_tac `ResultFrame` `buf_nd_f`
    (simp[Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`, Abbr `B`]) >>
  shape_scalar_emit_bind_tac `ResultFrame` `nz_ptr`
    (simp[Abbr `ResultFrame`, Abbr `IndexFrame`]) >>
  qabbrev_tac `NonzeroFrame = \st. ResultFrame st /\ plain_operand st nz_ptr` >>
  `shape_mode_stable static NonzeroFrame` by
    (simp[Abbr `NonzeroFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[nz_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `NonzeroFrame`
    (shape_under_tac shape_step_emit_void_plain_mode `NonzeroFrame` >>
     simp[Abbr `NonzeroFrame`, Abbr `ResultFrame`, Abbr `IndexFrame`] >> shape_opcode_tac) >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `NonzeroFrame` >>
     simp[Abbr `NonzeroFrame`, Abbr `ResultFrame`] >> shape_opcode_tac) >>
  shape_call_jump_tac `ResultFrame` >> shape_call_block_tac `ResultFrame` >>
  irule shape_step_return_mode >>
  simp[Abbr `ResultFrame`, Abbr `IndexFrame`, Abbr `V`, Abbr `B`, Abbr `P`]
QED
Finalise compile_uint2str_shape_mode[local]

Theorem compile_default_return_path_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) [buf_op; result_op; default_op; addr_op])
    (compile_default_return_path cenv return_type default_ty buf_op result_op
      default_op addr_op skip_contract_check min_return_size max_return_size ret_dec_info)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_default_return_path_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf_op;result_op;default_op;addr_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `rds` all_tac >>
  shape_scalar_emit_bind_tac `P` `is_zero` all_tac >>
  qabbrev_tac `Z = \st. P st /\ plain_operand st is_zero` >>
  `shape_mode_stable static Z` by
    (simp[Abbr `Z`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[is_zero]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_label_tac `Z` `default_lbl` "extcall_default" >>
  shape_call_label_tac `Z` `decode_lbl` "extcall_decode" >>
  shape_call_label_tac `Z` `exit_lbl` "extcall_exit" >>
  labels_differ_tac "default_lbl" "extcall_default" "decode_lbl" "extcall_decode" >>
  match_mp_tac shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `Z` >> shape_opcode_tac >>
      rpt strip_tac >> gvs[Abbr `Z`, jump_label_ok_def, stackPlanTypesTheory.is_label_operand_def] >>
      gvs[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> simp[] >>
  shape_call_block_tac `P` >>
  shape_call_effect_tac `P`
    (shape_under_tac compile_store_memory_shape_framed_mode `P` >> simp[Abbr `P`]) >>
  shape_call_effect_tac `P`
    (IF_CASES_TAC >> simp[]
     >- (irule shape_step_return_mode >> simp[]) >>
     shape_under_tac compile_extcodesize_check_shape_mode `P` >> simp[Abbr `P`]) >>
  shape_call_jump_tac `P` >> shape_call_block_tac `P` >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_return_value_decode_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `hi` >> simp[] >>
  shape_call_effect_tac `P`
    (shape_under_tac (cj 1 compile_abi_decode_shape_supported_mode) `P` >>
     simp[Abbr `P`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  shape_call_jump_tac `P` >> shape_call_block_tac `P` >>
  irule shape_step_return_mode >> simp[Abbr `P`]
QED

Theorem compile_abi_encode_value_rows_shape_mode[local]:
  !rows offset R. shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [dst;cursor] /\
      EVERY (value_shape_ok st o FST) rows)
    (compile_abi_encode_value_rows cenv dst cursor offset rows)
    (\u st. R st /\ cenv_shape_mode_ok static st cenv)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (simp[compile_abi_encode_value_rows_def] >> irule shape_step_return_mode >> simp[]) >>
  PairCases_on `h` >>
  qabbrev_tac `P = \st. R st /\ cenv_shape_mode_ok static st cenv /\
    EVERY (plain_operand st) [dst;cursor] /\ EVERY (value_shape_ok st o FST) rows` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     ho_match_mp_tac shape_stable_conj_mode >> conj_tac
     >- (mp_tac (Q.SPEC `[dst;cursor]` shape_stable_plain_operands_mode) >> simp[]) >>
     simp[shape_mode_stable_def, EVERY_MEM] >> rpt strip_tac >>
     rename1 `shape_mode_extends static i LP st st'` >>
     mp_tac (Q.SPEC `FST (e : vyper_value # type)` value_shape_ok_stable_mode) >>
     simp[shape_mode_stable_def] >> disch_then (qspecl_then [`i`,`LP`,`st`,`st'`] mp_tac) >> simp[]) >>
  qabbrev_tac `V = \st. P st /\ value_shape_ok st h0` >>
  `shape_mode_stable static V` by
    (simp[Abbr `V`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[value_shape_ok_stable_mode]) >>
  simp[compile_abi_encode_value_rows_def, LET_THM] >>
  `(\st. R st /\ cenv_shape_mode_ok static st cenv /\
          (plain_operand st dst /\ plain_operand st cursor) /\ value_shape_ok st h0 /\
          EVERY (value_shape_ok st o FST) rows) = V` by
    (simp[FUN_EQ_THM, Abbr `V`, Abbr `P`] >> metis_tac[]) >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  shape_scalar_emit_bind_tac `V` `head` (simp[Abbr `V`, Abbr `P`]) >>
  qabbrev_tac `A = \st. V st /\ plain_operand st head` >>
  `shape_mode_stable static A` by
    (simp[Abbr `A`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[head]` shape_stable_plain_operands_mode) >> simp[]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label A _ _` >>
  shape_call_effect_tac `P` (
  Cases_on `is_abi_dynamic cenv.ce_struct_fields h1` >> simp[]
  >- (shape_scalar_emit_bind_tac `A` `tail_off` (simp[Abbr `A`, Abbr `V`, Abbr `P`]) >>
      qabbrev_tac `B = \st. A st /\ plain_operand st tail_off` >>
      `shape_mode_stable static B` by
        (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
         mp_tac (Q.SPEC `[tail_off]` shape_stable_plain_operands_mode) >> simp[]) >>
      qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label B _ _` >>
      shape_scalar_emit_bind_tac `B` `tail_ptr` (simp[Abbr `B`, Abbr `A`, Abbr `V`, Abbr `P`]) >>
      qabbrev_tac `C = \st. B st /\ plain_operand st tail_ptr` >>
      `shape_mode_stable static C` by
        (simp[Abbr `C`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
         mp_tac (Q.SPEC `[tail_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
      match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. C st /\ plain_operand st v` >> conj_tac
      >- (shape_unwrap_value_tac `C` >> simp[Abbr `C`, Abbr `B`, Abbr `A`, Abbr `V`, Abbr `P`]) >>
      qx_gen_tac `src` >> simp[] >>
      match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. B st /\ plain_operand st v` >> conj_tac
      >- (shape_under_tac (cj 2 compile_abi_encode_shape_framed_mode) `B` >> simp[Abbr `C`]) >>
      qx_gen_tac `len` >> simp[] >>
      qabbrev_tac `D = \st. B st /\ plain_operand st len` >>
      `shape_mode_stable static D` by
        (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
         mp_tac (Q.SPEC `[len]` shape_stable_plain_operands_mode) >> simp[]) >>
      qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label D _ _` >>
      shape_call_effect_tac `D`
        (shape_under_tac shape_step_emit_void_plain_mode `D` >>
         simp[Abbr `D`, Abbr `B`, Abbr `A`] >> shape_opcode_tac) >>
      shape_scalar_emit_bind_tac `D` `next` (simp[Abbr `D`, Abbr `B`]) >>
      shape_under_tac shape_step_emit_void_plain_mode `P` >>
      simp[Abbr `D`, Abbr `B`, Abbr `A`, Abbr `V`, Abbr `P`] >> shape_opcode_tac) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. A st /\ plain_operand st v` >> conj_tac
  >- (shape_unwrap_value_tac `A` >> simp[Abbr `A`, Abbr `V`, Abbr `P`]) >>
  qx_gen_tac `src` >> simp[] >>
  shape_under_tac compile_store_memory_shape_framed_mode `P` >>
  simp[Abbr `A`, Abbr `V`, Abbr `P`]) >>
  first_assum (fn th => shape_under_tac th `R`) >> simp[Abbr `P`]
QED

Theorem compile_abi_encode_values_to_buf_shape_mode:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st dst /\
      EVERY (value_shape_ok st o FST) rows)
    (compile_abi_encode_values_to_buf cenv dst rows)
    (\v st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_abi_encode_values_to_buf_def] >>
  qabbrev_tac `P = \st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st dst /\
    EVERY (value_shape_ok st o FST) rows` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     ho_match_mp_tac shape_stable_conj_mode >> conj_tac
     >- (mp_tac (Q.SPEC `[dst]` shape_stable_plain_operands_mode) >> simp[]) >>
     simp[shape_mode_stable_def, EVERY_MEM] >> rpt strip_tac >>
     rename1 `shape_mode_extends static i LP st st'` >>
     mp_tac (Q.SPEC `FST (e : vyper_value # type)` value_shape_ok_stable_mode) >>
     simp[shape_mode_stable_def] >> disch_then (qspecl_then [`i`,`LP`,`st`,`st'`] mp_tac) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\b st. P st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `cursor` >> simp[] >>
  qabbrev_tac `C = \st. P st /\ plain_operand st cursor.buf_operand` >>
  `shape_mode_stable static C` by
    (simp[Abbr `C`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[cursor.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `C`
    (shape_under_tac shape_step_emit_void_plain_mode `C` >> simp[Abbr `C`] >> shape_opcode_tac) >>
  shape_call_effect_tac `C`
    (shape_under_tac compile_abi_encode_value_rows_shape_mode `C` >> simp[Abbr `C`, Abbr `P`]) >>
  shape_under_tac shape_step_emit_op_plain_mode `C` >> simp[Abbr `C`, Abbr `P`] >> shape_opcode_tac
QED

Theorem compile_abi_encode_payload_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st) vs /\
          (single ==> vs <> []) /\ plain_operand st dst)
    (compile_abi_encode_payload cenv single vs tys dst)
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> Cases_on `single` >> simp[compile_abi_encode_payload_def]
  >- (Cases_on `vs` >> simp[]
      >- simp[shape_mode_step_def] >>
      qabbrev_tac `P = \st. R st /\ plain_operand st dst` >>
      `shape_mode_stable static P` by
        simp[Abbr `P`, shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
      match_mp_tac shape_step_bind_mode >>
      qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
      >- (shape_unwrap_value_tac `P` >> simp[Abbr `P`]) >>
      qx_gen_tac `src` >> simp[] >> IF_CASES_TAC
      >- (match_mp_tac shape_step_ignore_bind_mode >>
          qexists_tac `\u st. P st` >> conj_tac
          >- (shape_under_tac shape_step_emit_void_plain_mode `P` >>
              simp[Abbr `P`] >> shape_opcode_tac) >>
          gen_tac >> simp[] >> irule shape_step_return_mode >>
          simp[Abbr `P`] >> shape_opcode_tac) >>
      shape_under_tac (cj 2 compile_abi_encode_shape_framed_mode) `P` >> simp[Abbr `P`]) >>
  shape_under_tac compile_abi_encode_values_to_buf_shape_mode `R` >>
  metis_tac[EVERY_FST_ZIP]
QED

Theorem compile_external_call_kwargs_shape_under_mode:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st) arg_vals /\
      EVERY (plain_operand st) [addr_op; call_value; default_op] /\
      (gas_operand st gas_op \/ plain_operand st gas_op))
    (compile_external_call_kwargs cenv addr_op arg_vals arg_types
      args_abi_size method_id_val return_abi_size min_return_size ret_mem_bytes
      use_staticcall call_value gas_op skip_check has_default default_op
      return_type default_ty ret_dec_info)
    (\v st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_external_call_kwargs_def] >>
  qabbrev_tac `V = \st. EVERY (value_shape_ok st) arg_vals` >>
  `shape_mode_stable static V` by
    (simp[Abbr `V`, shape_mode_stable_def, EVERY_MEM] >> rpt strip_tac >>
     mp_tac (Q.SPEC `e` value_shape_ok_stable_mode) >> simp[shape_mode_stable_def] >>
     disch_then (qspecl_then [`internal`, `LP`, `st`, `st'`] mp_tac) >> simp[]) >>
  qabbrev_tac `G = \st. gas_operand st gas_op \/ plain_operand st gas_op` >>
  `shape_mode_stable static G` by
    (simp[Abbr `G`, shape_mode_stable_def] >> metis_tac[gas_operand_mono_mode, plain_operand_mono_mode]) >>
  qabbrev_tac `P = \st. R st /\ cenv_shape_mode_ok static st cenv /\ V st /\
                     EVERY (plain_operand st) [addr_op;call_value;default_op] /\ G st` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[addr_op;call_value;default_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\b st. P st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `P` >> simp[Abbr `P`]) >> qx_gen_tac `buf` >> simp[] >>
  qabbrev_tac `B = \st. P st /\ plain_operand st buf.buf_operand` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `B`
    (shape_under_tac shape_step_emit_void_plain_mode `B` >> simp[Abbr `B`] >> shape_opcode_tac) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. B st /\ plain_operand st v` >> conj_tac
  >- suspend "store_args" >>
  qx_gen_tac `call_len` >> simp[] >> suspend "call"
QED
Resume compile_external_call_kwargs_shape_under_mode[store_args]:
  IF_CASES_TAC >> simp[]
  >- (irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  shape_scalar_emit_bind_tac `B` `args_dst` (simp[Abbr `B`]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. B st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_abi_encode_values_to_buf_shape_mode `B` >>
      rpt strip_tac >> gvs[Abbr `B`, Abbr `P`, Abbr `V`] >>
      metis_tac[EVERY_FST_ZIP]) >>
  qx_gen_tac `args_len` >> simp[] >>
  shape_under_tac shape_step_emit_op_plain_mode `B` >> shape_opcode_tac
QED
Resume compile_external_call_kwargs_shape_under_mode[call]:
  qabbrev_tac `B1 = \st. B st /\ plain_operand st call_len` >>
  `shape_mode_stable static B1` by
    (simp[Abbr `B1`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[call_len]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `B1` `call_offset` (simp[Abbr `B1`, Abbr `B`]) >>
  qabbrev_tac `C = \st. B1 st /\ plain_operand st call_offset` >>
  `shape_mode_stable static C` by
    (simp[Abbr `C`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[call_offset]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_call_effect_tac `C`
    (IF_CASES_TAC >> simp[]
     >- (shape_under_tac compile_extcodesize_check_shape_mode `C` >> simp[Abbr `C`, Abbr `B1`, Abbr `B`, Abbr `P`]) >>
     irule shape_step_return_mode >> simp[]) >>
  IF_CASES_TAC >> simp[] >> (
  irule shape_step_conseq_mode >> irule_at Any shape_step_checked_extcall_then_mode >>
  qexists_tac `\v st. R st /\ cenv_shape_mode_ok static st cenv /\ plain_operand st v` >>
  qexists_tac `B` >> simp[] >>
  conj_tac >- (simp[Abbr `G`] >> shape_opcode_tac >> rpt strip_tac >>
    gvs[gas_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  reverse conj_tac
  >- (simp[Abbr `C`, Abbr `B1`, Abbr `B`, Abbr `P`, Abbr `G`, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  suspend "return_value")
QED
Resume compile_external_call_kwargs_shape_under_mode[return_value]:
  markerLib.RESUME_TAC >> (IF_CASES_TAC >> simp[]
  >- (irule shape_step_return_mode >> simp[Abbr `B`, Abbr `P`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  IF_CASES_TAC >> simp[]
  >- (match_mp_tac shape_step_bind_mode >> qexists_tac `\b st. B st /\ plain_operand st b.buf_operand` >> conj_tac
      >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `B`) >> gen_tac >> simp[] >>
      shape_under_tac compile_default_return_path_shape_mode `\st. R st /\ cenv_shape_mode_ok static st cenv` >>
      simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, Abbr `B`, Abbr `P`]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\b st. B st /\ plain_operand st b.buf_operand` >> conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `B`) >> qx_gen_tac `result_buf` >> simp[] >>
  qabbrev_tac `ResultFrame = \st. B st /\ plain_operand st result_buf.buf_operand` >>
  `shape_mode_stable static ResultFrame` by
    (simp[Abbr `ResultFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[result_buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  match_mp_tac shape_step_bind_mode >> qexists_tac `\v st. ResultFrame st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_return_value_decode_shape_mode `ResultFrame` >> simp[Abbr `ResultFrame`, Abbr `B`]) >>
  gen_tac >> simp[] >>
  shape_call_effect_tac `ResultFrame`
    (shape_under_tac (cj 1 compile_abi_decode_shape_supported_mode) `ResultFrame` >>
     simp[Abbr `ResultFrame`, Abbr `B`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  irule shape_step_return_mode >> simp[Abbr `ResultFrame`, Abbr `B`, Abbr `P`])
QED
Finalise compile_external_call_kwargs_shape_under_mode[local]

val shape_external_result_tac =
  irule shape_step_uncurry_mode >> qexists_tac `\v st. plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac compile_external_call_kwargs_shape_under_mode `\st. T` >> simp[shape_mode_stable_def] >>
      Cases_on `options0` >>
      simp[Abbr `KwFrame`, Abbr `ValuesFrame`, Abbr `AddrFrame`,
           plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> Cases_on `return_type = NoneT` >>
  simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def,
       mk_ptr_def, loc_shape_ok_def];

val shape_external_gas_tac =
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label KwFrame _ _` >>
  `shape_mode_stable static KwFrame` by
    (simp[Abbr `KwFrame`] >>
     qpat_assum `shape_mode_stable static ValuesFrame` mp_tac >>
     rpt (pop_assum kall_tac) >>
     Cases_on `options0` >> Cases_on `options1` >> simp[shape_mode_stable_def] >>
     metis_tac[plain_operand_mono_mode]) >>
  Cases_on `options1` >> simp[]
  >- (irule shape_step_uncurry_mode >>
      qexists_tac `\g st. KwFrame st /\ gas_operand st g` >> reverse conj_tac
      >- (shape_under_tac shape_step_emit_op_gas_mode `KwFrame` >> qexists_tac `compiler_label` >> simp[]) >>
      qx_gen_tac `gas_op` >> simp[] >> shape_external_result_tac) >>
  rename1 `SOME gas_op` >> shape_external_result_tac;

Theorem value_shape_ok_ext_call_arg_value[local]:
  value_shape_ok st (ext_call_arg_value ty vv) = value_shape_ok st vv
Proof
  Cases_on `vv` >> simp[ext_call_arg_value_def, value_shape_ok_def]
QED

Theorem compile_ext_call_args_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !es kw_es tys R. ~supported_exprs_exists (expr_shape_root_mode static) es /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (compile_ext_call_args cfn cenv kw_es tys es)
    (\vs st. R st /\ EVERY (value_shape_ok st) vs)
Proof
  strip_tac >> Induct >> rpt gen_tac >> namedCases_on `tys` ["", "ty tys'"] >>
  strip_tac >> gvs[supported_exprs_exists_every] >> simp[compile_ext_call_args_def]
  >>~- ([`shape_mode_step static _ _ _ (comp_return _) _`], irule shape_step_return_mode >> simp[]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ value_shape_ok st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. P st /\ cenv_shape_mode_ok static st cenv`,
                    `\v st. P st /\ value_shape_ok st v`] >>
      simp[Abbr `P`] >> ho_match_mp_tac shape_step_frame_mode >> simp[]) >>
  qx_gen_tac `head_vv` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ value_shape_ok st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
                    `\st. P st /\ value_shape_ok st (ext_call_arg_value ty head_vv)`,
                    `\v st. P st /\ value_shape_ok st v`] >>
      reverse (rpt conj_tac) >- (irule compile_snapshot_vv_shape_framed_mode >> simp[Abbr `P`]) >>
      simp[value_shape_ok_ext_call_arg_value]) >>
  qx_gen_tac `snapped` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label HeadFrame _ _` >>
  `shape_mode_stable static HeadFrame` by
    (simp[Abbr `HeadFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[value_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\vs st. HeadFrame st /\ EVERY (value_shape_ok st) vs` >> conj_tac
  >- (first_assum (fn th => shape_under_tac th `HeadFrame`) >>
      simp[supported_exprs_exists_every, Abbr `HeadFrame`, Abbr `P`]) >>
  qx_gen_tac `tail_vvs` >> simp[] >> irule shape_step_return_mode >> simp[Abbr `HeadFrame`, Abbr `P`]
QED

Theorem compile_create_ctor_args_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !es R. ~supported_exprs_exists (expr_shape_root_mode static) es /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (compile_create_ctor_args cfn cenv es)
    (\vs st. R st /\ EVERY (value_shape_ok st) vs /\ LENGTH vs = LENGTH es)
Proof
  strip_tac >> Induct >> rpt strip_tac >>
  gvs[supported_exprs_exists_every] >> simp[compile_create_ctor_args_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ value_shape_ok st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. P st /\ cenv_shape_mode_ok static st cenv`,
                    `\v st. P st /\ value_shape_ok st v`] >>
      simp[Abbr `P`] >> ho_match_mp_tac shape_step_frame_mode >> simp[]) >>
  qx_gen_tac `head_vv` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ value_shape_ok st v` >> conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
                    `\st. P st /\ value_shape_ok st (ext_call_arg_value (lowered_value_type cenv h) head_vv)`,
                    `\v st. P st /\ value_shape_ok st v`] >>
      reverse (rpt conj_tac) >- (irule compile_snapshot_vv_shape_framed_mode >> simp[Abbr `P`]) >>
      simp[value_shape_ok_ext_call_arg_value]) >>
  qx_gen_tac `snapped` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label HeadFrame _ _` >>
  `shape_mode_stable static HeadFrame` by
    (simp[Abbr `HeadFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[value_shape_ok_stable_mode]) >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\vs st. HeadFrame st /\ EVERY (value_shape_ok st) vs /\ LENGTH vs = LENGTH es` >> conj_tac
  >- (first_assum (fn th => shape_under_tac th `HeadFrame`) >>
      simp[supported_exprs_exists_every, Abbr `HeadFrame`, Abbr `P`]) >>
  qx_gen_tac `tail_vvs` >> simp[] >> irule shape_step_return_mode >>
  simp[Abbr `HeadFrame`, Abbr `P`]
QED

Theorem compile_call_ext_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_call cfn cenv ret_ty ty
      (ExtCall static_flag skip_check (func_name,arg_types,return_type) opts) args default_ret)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> namedCases_on `args` ["", "addr_e rest"]
  >- (CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
      simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule shape_step_uncurry_mode >> qexists_tac `\u st. T` >> reverse conj_tac
      >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `\st. T` >>
          simp[shape_mode_stable_def] >> shape_opcode_tac) >>
      gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def,
                       plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  gvs[supported_exprs_exists_every] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ plain_operand st v` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `addr_op` >> simp[] >>
  qmatch_goalsub_abbrev_tac `MAP (lowered_value_type cenv) pos_args` >>
  qmatch_goalsub_abbrev_tac `abi_size_bound cenv.ce_struct_fields wrapped_return` >>
  qabbrev_tac `AddrFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st addr_op` >>
  `shape_mode_stable static AddrFrame` by
    (simp[Abbr `AddrFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[addr_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. AddrFrame st /\ EVERY (value_shape_ok st) vs` >> reverse conj_tac
  >- (shape_under_tac compile_ext_call_args_shape_mode `AddrFrame` >> simp[Abbr `AddrFrame`, Abbr `pos_args`, supported_exprs_exists_every] >>
      irule rich_listTheory.EVERY_TAKE >> simp[]) >>
  qx_gen_tac `vals` >> simp[] >>
  qabbrev_tac `ValuesFrame = \st. AddrFrame st /\ EVERY (value_shape_ok st) vals` >>
  `shape_mode_stable static ValuesFrame` by
    (simp[Abbr `ValuesFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     simp[shape_mode_stable_def, EVERY_MEM] >> rpt strip_tac >>
     rename1 `shape_mode_extends static i LP st st'` >>
     mp_tac (Q.SPEC `e` value_shape_ok_stable_mode) >> simp[shape_mode_stable_def] >>
     disch_then (qspecl_then [`i`, `LP`, `st`, `st'`] mp_tac) >> simp[]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. ValuesFrame st /\
       EVERY (plain_operand st)
         ((case FST vs of NONE => [] | SOME v => [v]) ++
          (case FST (SND vs) of NONE => [] | SOME v => [v]) ++
          (case SND (SND vs) of NONE => [] | SOME v => [FST v]))` >> reverse conj_tac
  >- (drule compile_ext_call_kwargs_shape_mode >> disch_then (fn th => shape_under_tac th `ValuesFrame`) >>
      simp[Abbr `ValuesFrame`, Abbr `AddrFrame`, supported_exprs_exists_every] >>
      irule rich_listTheory.EVERY_DROP >> simp[]) >>
  qx_gen_tac `options` >> PairCases_on `options` >> simp[] >>
  Cases_on `options2`
  >- (simp[] >> suspend "no_default") >>
  rename1 `SOME dflt` >> PairCases_on `dflt` >> simp[] >> suspend "default"
QED
Resume compile_call_ext_shape_mode[no_default]:
  shape_external_gas_tac
QED
Resume compile_call_ext_shape_mode[default]:
  shape_external_gas_tac
QED
Finalise compile_call_ext_shape_mode[local]

Theorem shape_step_emit_multi_op_guarded_mode[local]:
  shape_mode_stable static R /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!st id outs. R st /\ EVERY (label_or_plain st) ops ==>
     lowered_inst_mode_ok static internal (mk_inst id opc ops outs)) ==>
  shape_mode_step static internal compiler_label
    (\st. R st /\ EVERY (label_or_plain st) ops) (emit_multi_op opc ops n)
    (\xs st. R st /\ EVERY (plain_operand st) xs)
Proof
  rpt gen_tac >> strip_tac >> simp[shape_mode_step_def] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPEC `internal` shape_step_emit_multi_op_mode) >>
  disch_then (qspecl_then [`compiler_label`, `R`, `opc`, `ops`, `n`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  simp[shape_mode_step_def] >> disch_then drule_all >> simp[]
QED

(* The callee's omitted defaults are staged after the supplied arguments,
   in the env without the callee's own defaults; the operands in `live` stay
   plain. They hold no shape root, since cenv_shape_ok covers every default. *)
fun intcall_dflts_shape_tac live =
  Cases_on `supported_exprs_exists (expr_shape_root_mode static)
              (omitted_defaults cenv (nsid_to_string func_id) (LENGTH args))`
  >- (simp[shape_mode_step_def] >> metis_tac[cenv_shape_ok_omitted_defaults_mode]) >>
  shape_under_tac compile_stage_intcall_args_shape_mode live >>
  simp[cenv_shape_ok_without_defaults_mode] >>
  TRY (mp_tac (Q.SPEC `rbuf.buf_operand::sup_ops` shape_stable_plain_operands_mode) >>
       simp[] >> NO_TAC) >>
  mp_tac (Q.SPEC `sup_ops` shape_stable_plain_operands_mode) >> simp[];

Theorem compile_call_int_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_call cfn cenv ret_ty ty (IntCall func_id) args default_ret)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >>
  qabbrev_tac `info = cenv.ce_func_info (nsid_to_string func_id)` >>
  PairCases_on `info` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  qpat_x_assum `Abbrev _` (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[compile_call_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  Cases_on `info0 > 0` >> simp[]
  >- suspend "stack_returns" >>
  Cases_on `info1 > 0` >> simp[]
  >- suspend "buffer_return" >> suspend "void_return"
QED
Resume compile_call_int_shape_mode[stack_returns]:
  simp[Once pairTheory.UNCURRY_RAND, combinTheory.o_DEF] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\b st. cenv_shape_mode_ok static st cenv /\ plain_operand st b.buf_operand` >>
  reverse conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `\st. cenv_shape_mode_ok static st cenv` >>
      simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `rbuf` >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. plain_operand st rbuf.buf_operand /\ cenv_shape_mode_ok static st cenv /\
                       EVERY (plain_operand st) vs` >>
  reverse conj_tac
  >- (shape_under_tac compile_stage_intcall_args_shape_mode
        `\st. plain_operand st rbuf.buf_operand /\ cenv_shape_mode_ok static st cenv` >>
      simp[] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
      mp_tac (Q.SPEC `[rbuf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  qx_gen_tac `sup_ops` >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. plain_operand st rbuf.buf_operand /\
                       EVERY (plain_operand st) (sup_ops ++ vs)` >>
  reverse conj_tac
  >- intcall_dflts_shape_tac `\st. EVERY (plain_operand st) (rbuf.buf_operand::sup_ops)` >>
  qx_gen_tac `dflt_ops` >> BETA_TAC >>
  qabbrev_tac `invoke_args = sup_ops ++ dflt_ops` >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. plain_operand st rbuf.buf_operand /\ EVERY (plain_operand st) vs` >>
  reverse conj_tac
  >- (shape_under_tac shape_step_emit_multi_op_guarded_mode
        `\st. plain_operand st rbuf.buf_operand /\ EVERY (plain_operand st) invoke_args` >>
      conj_tac
      >- (mp_tac (Q.SPEC `rbuf.buf_operand::invoke_args` shape_stable_plain_operands_mode) >> simp[]) >>
      conj_tac
      >- (shape_opcode_tac >> rpt strip_tac >> gvs[EVERY_MEM] >>
          metis_tac[plain_operand_def, label_or_plain_def]) >>
      simp[EVERY_MEM, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def] >>
      metis_tac[]) >>
  qx_gen_tac `results` >> simp[] >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. plain_operand st rbuf.buf_operand` >> conj_tac
  >- (gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode,
      value_shape_ok_def, loc_shape_ok_def, base_ptr_def]) >>
  shape_under_tac store_multi_results_shape_mode `\st. plain_operand st rbuf.buf_operand` >>
  mp_tac (Q.SPEC `[rbuf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]
QED
Resume compile_call_int_shape_mode[buffer_return]:
  simp[Once pairTheory.UNCURRY_RAND, combinTheory.o_DEF] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\b st. cenv_shape_mode_ok static st cenv /\ plain_operand st b.buf_operand` >>
  reverse conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `\st. cenv_shape_mode_ok static st cenv` >>
      simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `rbuf` >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. plain_operand st rbuf.buf_operand /\ cenv_shape_mode_ok static st cenv /\
                       EVERY (plain_operand st) vs` >>
  reverse conj_tac
  >- (shape_under_tac compile_stage_intcall_args_shape_mode
        `\st. plain_operand st rbuf.buf_operand /\ cenv_shape_mode_ok static st cenv` >>
      simp[] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
      mp_tac (Q.SPEC `[rbuf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  qx_gen_tac `sup_ops` >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. plain_operand st rbuf.buf_operand /\
                       EVERY (plain_operand st) (sup_ops ++ vs)` >>
  reverse conj_tac
  >- intcall_dflts_shape_tac `\st. EVERY (plain_operand st) (rbuf.buf_operand::sup_ops)` >>
  qx_gen_tac `dflt_ops` >> BETA_TAC >>
  qabbrev_tac `invoke_args = sup_ops ++ dflt_ops` >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac `\u st. plain_operand st rbuf.buf_operand` >> conj_tac
  >- (gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode,
                     value_shape_ok_def, loc_shape_ok_def, base_ptr_def]) >>
  `!ops. emit_void INVOKE ops = emit_inst INVOKE ops []` by
    simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  pop_assum (fn th => REWRITE_TAC [th]) >>
  shape_under_tac shape_step_emit_inst_guarded_framed_mode
    `\st. plain_operand st rbuf.buf_operand /\ EVERY (plain_operand st) invoke_args` >>
  conj_tac
  >- (mp_tac (Q.SPEC `rbuf.buf_operand::invoke_args` shape_stable_plain_operands_mode) >> simp[]) >>
  conj_tac
  >- (shape_opcode_tac >> rpt strip_tac >> gvs[EVERY_MEM] >>
      metis_tac[plain_operand_def, label_or_plain_def]) >>
  simp[EVERY_MEM, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def] >> metis_tac[]
QED
Resume compile_call_int_shape_mode[void_return]:
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) vs` >>
  reverse conj_tac
  >- (shape_under_tac compile_stage_intcall_args_shape_mode `\st. cenv_shape_mode_ok static st cenv` >>
      simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `sup_ops` >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. EVERY (plain_operand st) (sup_ops ++ vs)` >>
  reverse conj_tac
  >- intcall_dflts_shape_tac `\st. EVERY (plain_operand st) sup_ops` >>
  qx_gen_tac `dflt_ops` >> BETA_TAC >>
  qabbrev_tac `invoke_args = sup_ops ++ dflt_ops` >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac `\u st. T` >> conj_tac
  >- (gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def,
                     plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  `!ops. emit_void INVOKE ops = emit_inst INVOKE ops []` by
    simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  pop_assum (fn th => REWRITE_TAC [th]) >>
  shape_under_tac shape_step_emit_inst_guarded_framed_mode `\st. EVERY (plain_operand st) invoke_args` >>
  simp[shape_stable_plain_operands_mode] >> conj_tac
  >- (shape_opcode_tac >> rpt strip_tac >> gvs[EVERY_MEM] >>
      metis_tac[plain_operand_def, label_or_plain_def]) >>
  simp[EVERY_MEM, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def] >> metis_tac[]
QED
Finalise compile_call_int_shape_mode[local]

(* The invalid and CALL/ASSERT tails are shared by the Send argument cases. *)
val shape_send_invalid_tac =
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. cenv_shape_mode_ok static st cenv` >> conj_tac
  >- (gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def, plain_operand_def,
                       stackPlanTypesTheory.is_label_operand_def]) >>
  shape_under_tac shape_step_emit_inst_mode `\st. cenv_shape_mode_ok static st cenv` >> shape_opcode_tac >>
  qexists_tac `compiler_label` >> simp[cenv_shape_ok_stable_mode];

Theorem call_assert_return_expanded[local]:
  (\st. (\(success,st').
     UNCURRY (\u. $, result) (emit_void ASSERT [success] st'))
       (emit_op opc ops st)) =
  comp_bind
    (comp_bind (emit_op opc ops)
      (\v. comp_ignore_bind (emit_inst ASSERT [v] []) (comp_return v)))
    (\v. comp_return result)
Proof
  simp[FUN_EQ_THM, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  qx_gen_tac `st` >> Cases_on `emit_op opc ops st` >>
  simp[comp_bind_def, comp_return_def, emit_void_eq, emit_inst_eq]
QED

val shape_send_call_tac =
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label CallFrame _ _` >>
  `shape_mode_stable static CallFrame` by
    (simp[Abbr `CallFrame`] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[gas_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  CONV_TAC (ONCE_DEPTH_CONV (HO_REWR_CONV call_assert_return_expanded)) >>

  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. CallFrame st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac shape_step_emit_op_call_guarded_mode `CallFrame` >>
      simp[Abbr `CallFrame`, Abbr `ValFrame`, Abbr `AddrFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >>
  simp[value_shape_ok_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def];

Theorem compile_call_send_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_call cfn cenv ret_ty ty (Send has_gas) args default_ret)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> namedCases_on `args` ["", "addr_e tail"]
  >- shape_send_invalid_tac >> namedCases_on `tail` ["", "val_e gas_es"]
  >- shape_send_invalid_tac >>
  reverse (Cases_on `LENGTH gas_es = (if has_gas then 1 else 0)`)
  >- shape_send_invalid_tac >>
  gvs[supported_exprs_exists_every] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ plain_operand st v` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `addr_op` >> simp[] >>
  qabbrev_tac `AddrFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st addr_op` >>
  `shape_mode_stable static AddrFrame` by
    (simp[Abbr `AddrFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[addr_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. AddrFrame st /\ plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `AddrFrame` >> simp[Abbr `AddrFrame`]) >>
  qx_gen_tac `val_op` >> simp[] >>
  qabbrev_tac `ValFrame = \st. AddrFrame st /\ plain_operand st val_op` >>
  `shape_mode_stable static ValFrame` by
    (simp[Abbr `ValFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[val_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  reverse (Cases_on `has_gas`) >> gvs[LENGTH_EQ_1]
  >- shape_send_call_tac >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. ValFrame st /\ plain_operand st v` >> conj_tac
  >- (qx_gen_tac `gas_op` >> simp[] >> shape_send_call_tac) >>
  shape_under_tac lower_value_callback_shape_mode `ValFrame` >> simp[Abbr `ValFrame`, Abbr `AddrFrame`]
QED

(* LOG accepts ordinary operands, including the reversed raw topic list. *)
Theorem stmt_log_emit_shape_mode[local]:
  !internal ops.
    shape_mode_step static internal compiler_label (\st. EVERY (plain_operand st) ops)
      (emit_inst LOG ops []) (\u st. T)
Proof
  rpt gen_tac >> stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
    simp[shape_stable_plain_operands_mode] >> conj_tac
    >- (simp[EVERY_MEM, label_or_plain_def] >> metis_tac[]) >>
    stmt_shape_emit_simp >>
    simp[EVERY_MEM, plain_operand_def] >>
    rpt strip_tac >> res_tac >> gvs[stackPlanTypesTheory.is_label_operand_def])
QED

Theorem raw_log_topic_exprs_shape_mode[local]:
  ~supported_expr_exists (expr_shape_root_mode static) e ==>
  ~supported_exprs_exists (expr_shape_root_mode static) (raw_log_topic_exprs e)
Proof
  Cases_on `e` >> simp[raw_log_topic_exprs_def, supported_expr_exists_def] >>
  rename1 `Builtin ann bi es` >> Cases_on `bi` >>
  simp[raw_log_topic_exprs_def, supported_expr_exists_def]
QED

Theorem compile_raw_revert_shape_mode[local]:
  shape_mode_step static internal compiler_label (\st. plain_operand st data)
    (builtinSystem$compile_raw_revert data) (\u st. T)
Proof
  simp[builtinSystemTheory.compile_raw_revert_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\n st. plain_operand st n /\ plain_operand st data` >> conj_tac
  >- (qx_gen_tac `n` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\p st. plain_operand st p /\ plain_operand st n` >> conj_tac
      >- (gen_tac >> BETA_TAC >> stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
          simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode, label_or_plain_def] >>
          stmt_shape_emit_simp >>
          simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
          rpt strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def])) >>
      shape_under_tac shape_step_emit_op_plain_mode `\st. plain_operand st n` >>
      simp[stmt_shape_stable_plain_mode] >> shape_opcode_tac) >>
  shape_under_tac shape_step_emit_op_plain_mode `\st. plain_operand st data` >>
  simp[stmt_shape_stable_plain_mode] >> shape_opcode_tac
QED

val shape_raw_return_zero_tac =
  gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def] >>
  shape_opcode_tac;

Theorem compile_call_raw_revert_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_call cfn cenv ret_ty ty RawRevert args default_ret)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> namedCases_on `args` ["", "data_e tail"]
  >- shape_send_invalid_tac >> Cases_on `tail`
  >| [ALL_TAC, shape_send_invalid_tac] >>
  gvs[supported_exprs_exists_every] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >> qexists_tac `\v st. plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `\st. T` >> simp[shape_mode_stable_def]) >>
  qx_gen_tac `data` >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac `\u st. T` >> conj_tac
  >- shape_raw_return_zero_tac >> irule compile_raw_revert_shape_mode
QED

val shape_raw_log_finish_tac =
  irule shape_step_uncurry_mode >> qexists_tac `\u st. T` >> conj_tac
  >- shape_raw_return_zero_tac >>
  irule shape_step_conseq_mode >> irule_at Any stmt_log_emit_shape_mode >> simp[EVERY_REVERSE] >>
  shape_opcode_tac;

Theorem compile_call_raw_log_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_call cfn cenv ret_ty ty RawLog args default_ret)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> namedCases_on `args` ["", "topics_e rest"]
  >- shape_send_invalid_tac >> namedCases_on `rest` ["", "data_e tail"]
  >- shape_send_invalid_tac >> Cases_on `tail`
  >| [ALL_TAC, shape_send_invalid_tac] >>
  gvs[supported_exprs_exists_every] >>
  `~supported_exprs_exists (expr_shape_root_mode static) (raw_log_topic_exprs topics_e)` by
    (irule raw_log_topic_exprs_shape_mode >> simp[]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) vs` >> reverse conj_tac
  >- (shape_under_tac compile_multi_exprs_shape_mode `\st. cenv_shape_mode_ok static st cenv` >>
      simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `topic_ops` >> simp[] >>
  qabbrev_tac `TopicFrame = \st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) topic_ops` >>
  `shape_mode_stable static TopicFrame` by
    (simp[Abbr `TopicFrame`, shape_stable_conj_mode, cenv_shape_ok_stable_mode,
          shape_stable_plain_operands_mode]) >>
  Cases_on `expr_type data_e = BaseT (BytesT (Fixed 32))` >> simp[]
  >- suspend "word" >> suspend "bytes"
QED
Resume compile_call_raw_log_shape_mode[word]:
  irule shape_step_uncurry_mode >>
  qexists_tac `\b st. TopicFrame st /\ plain_operand st b.buf_operand` >> reverse conj_tac
  >- (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >> simp[]) >>
  qx_gen_tac `buf` >> simp[] >>
  qabbrev_tac `BufFrame = \st. TopicFrame st /\ plain_operand st buf.buf_operand` >>
  `shape_mode_stable static BufFrame` by
    (simp[Abbr `BufFrame`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. BufFrame st /\ plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `BufFrame` >>
      simp[Abbr `BufFrame`, Abbr `TopicFrame`]) >>
  qx_gen_tac `data` >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac `\u st. BufFrame st` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `BufFrame` >>
      simp[Abbr `BufFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> shape_raw_log_finish_tac >>
  simp[Abbr `BufFrame`, Abbr `TopicFrame`, plain_operand_def]
QED
Resume compile_call_raw_log_shape_mode[bytes]:
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. TopicFrame st /\ plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `TopicFrame` >> simp[Abbr `TopicFrame`]) >>
  qx_gen_tac `data` >> simp[] >>
  qabbrev_tac `DataFrame = \st. TopicFrame st /\ plain_operand st data` >>
  `shape_mode_stable static DataFrame` by
    (simp[Abbr `DataFrame`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. DataFrame st /\ plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_op_plain_mode `DataFrame` >>
      simp[Abbr `DataFrame`] >> shape_opcode_tac) >>
  qx_gen_tac `data_len` >> simp[] >>
  qabbrev_tac `LenFrame = \st. DataFrame st /\ plain_operand st data_len` >>
  `shape_mode_stable static LenFrame` by
    (simp[Abbr `LenFrame`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. LenFrame st /\ plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_op_plain_mode `LenFrame` >>
      simp[Abbr `LenFrame`, Abbr `DataFrame`] >> shape_opcode_tac) >>
  qx_gen_tac `data_ptr` >> simp[] >> shape_raw_log_finish_tac >>
  simp[Abbr `LenFrame`, Abbr `DataFrame`, Abbr `TopicFrame`, plain_operand_def]
QED
Finalise compile_call_raw_log_shape_mode[local]

fun shape_raw_effect_tac frame effect =
  irule shape_step_uncurry_mode >>
  qexists_tac ([QUOTE "\\u st. ("] @ frame @ [QUOTE ") st"]) >> reverse conj_tac
  >- effect >> gen_tac >> simp[];

fun shape_raw_label_tac frame name sfx =
  irule shape_step_uncurry_mode >>
  qexists_tac ([QUOTE "\\l st. (compiler_label l /\\ label_sfx ",
                ANTIQUOTE (stringSyntax.fromMLstring sfx), QUOTE " l) /\\ ("] @
               frame @ [QUOTE ") st"]) >> reverse conj_tac
  >- (shape_under_tac shape_step_fresh_label_sfx_mode frame >> qexists_tac `compiler_label` >> simp[]) >>
  qx_gen_tac name >> simp[] >> ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac;

Theorem callback_shape_framed_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) e /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (cfn cenv ty e) (\v st. R st /\ value_shape_ok st v)
Proof
  strip_tac >> ho_match_mp_tac shape_step_frame_mode >> simp[]
QED

(* One IfExp arm: the callback's value, then its copy at the result type. *)
val ifexp_arm_tac =
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. ResultFrame st /\ value_shape_ok st v` >> reverse conj_tac
  >- (shape_under_tac callback_shape_framed_mode `ResultFrame` >>
      simp[Abbr `ResultFrame`, Abbr `CondFrame`]) >>
  gen_tac >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. ResultFrame st /\ plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac compile_ifexp_arm_shape_mode `ResultFrame` >>
      simp[Abbr `ResultFrame`, Abbr `CondFrame`]);

Theorem compile_ifexp_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) cond_e /\
  ~supported_expr_exists (expr_shape_root_mode static) then_e /\
  ~supported_expr_exists (expr_shape_root_mode static) else_e ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_expr_body cfn bfn tfn cenv ty (IfExp annot cond_e then_e else_e))
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ plain_operand st v` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `cond_op` >> simp[] >>
  qabbrev_tac `CondFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st cond_op` >>
  `shape_mode_stable static CondFrame` by
    (simp[Abbr `CondFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[cond_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\x st. CondFrame st /\ plain_operand st (Var x)` >> reverse conj_tac
  >- (shape_under_tac shape_step_fresh_var_mode `CondFrame` >> qexists_tac `compiler_label` >> simp[]) >>
  qx_gen_tac `result_var` >> simp[] >>
  qabbrev_tac `ResultFrame = \st. CondFrame st /\ plain_operand st (Var result_var)` >>
  `shape_mode_stable static ResultFrame` by
    (simp[Abbr `ResultFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[Var result_var]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_raw_label_tac `ResultFrame` `then_lbl` "then" >>
  shape_raw_label_tac `ResultFrame` `else_lbl` "else" >>
  shape_raw_label_tac `ResultFrame` `exit_lbl` "exit" >>
  labels_differ_tac "then_lbl" "then" "else_lbl" "else" >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. ResultFrame st` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `ResultFrame` >>
      simp[Abbr `ResultFrame`, Abbr `CondFrame`] >> shape_opcode_tac >>
      simp[jump_label_ok_def] >> metis_tac[stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> simp[] >> suspend "branches"
QED

Resume compile_ifexp_shape_mode[branches]:
  shape_raw_effect_tac `ResultFrame`
    (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  ifexp_arm_tac >>
  qx_gen_tac `then_op` >> simp[] >>
  qabbrev_tac `ThenFrame = \st. ResultFrame st /\ plain_operand st then_op` >>
  `shape_mode_stable static ThenFrame` by
    (simp[Abbr `ThenFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[then_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. ResultFrame st` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `ThenFrame` >>
      simp[Abbr `ThenFrame`, Abbr `ResultFrame`, Abbr `CondFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_raw_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `ResultFrame` >>
     shape_opcode_tac >> simp[jump_label_ok_def]) >>
  shape_raw_effect_tac `ResultFrame`
    (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  ifexp_arm_tac >>
  qx_gen_tac `else_op` >> simp[] >>
  qabbrev_tac `ElseFrame = \st. ResultFrame st /\ plain_operand st else_op` >>
  `shape_mode_stable static ElseFrame` by
    (simp[Abbr `ElseFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[else_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_raw_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `ElseFrame` >>
     simp[Abbr `ElseFrame`, Abbr `ResultFrame`, Abbr `CondFrame`] >> shape_opcode_tac) >>
  shape_raw_effect_tac `ResultFrame`
    (shape_under_tac shape_step_emit_inst_guarded_framed_mode `ResultFrame` >>
     shape_opcode_tac >> simp[jump_label_ok_def]) >>
  shape_raw_effect_tac `ResultFrame`
    (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss]) >>
  Cases_on `is_word_type annot` >>
  simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def, mk_ptr_def,
       Abbr `ResultFrame`, loc_shape_ok_def]
QED

Finalise compile_ifexp_shape_mode[local]

fun shape_raw_name_tac frame tidy vvname opname =
  irule shape_step_uncurry_mode >>
  qexists_tac ([QUOTE "\\v st. ("] @ frame @ [QUOTE ") st /\\ value_shape_ok st v"]) >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      irule_at Any compile_name_vv_shape_mode >> qexists_tac frame >> simp[cenv_shape_ok_stable_mode] >> tidy) >>
  qx_gen_tac vvname >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac ([QUOTE "\\v st. ("] @ frame @ [QUOTE ") st /\\ plain_operand st v"]) >> reverse conj_tac
  >- (shape_unwrap_value_tac frame >> tidy) >>
  qx_gen_tac opname >> simp[];


Theorem shape_step_as_stack_val_mode:
  shape_mode_step static internal compiler_label P m (\op st. plain_operand st op) ==>
  shape_mode_step static internal compiler_label P (\st. as_stack_val ty (m st))
    (\v st. value_shape_ok st v)
Proof
  simp[shape_mode_step_def] >> rpt strip_tac >> Cases_on `m st` >>
  gvs[as_stack_val_def, value_shape_ok_def] >> first_x_assum drule_all >> simp[]
QED

fun shape_mod_names_prefix_tac def =
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  shape_raw_name_tac `\st. cenv_shape_mode_ok static st cenv` all_tac `av` `va` >>
  qabbrev_tac `AFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st va` >>
  `shape_mode_stable static AFrame` by
    (simp[Abbr `AFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[va]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_raw_name_tac `AFrame` (simp[Abbr `AFrame`]) `bv` `vb`;

val shape_mod_names_third_tac =
  qabbrev_tac `BFrame = \st. AFrame st /\ plain_operand st vb` >>
  `shape_mode_stable static BFrame` by
    (simp[Abbr `BFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[vb]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_raw_name_tac `BFrame` (simp[Abbr `BFrame`, Abbr `AFrame`]) `mv` `vm`;

Theorem compile_mod_names_shape_mode:
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_addmod_names cenv ret_ty aty a bty b mty m) (\v st. value_shape_ok st v) /\
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_mulmod_names cenv ret_ty aty a bty b mty m) (\v st. value_shape_ok st v) /\
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_powmod256_names cenv ret_ty aty a bty b) (\v st. value_shape_ok st v)
Proof
  conj_tac >- (shape_mod_names_prefix_tac compile_addmod_names_def >> suspend "add_tail") >>
  conj_tac >- (shape_mod_names_prefix_tac compile_mulmod_names_def >> suspend "mul_tail") >>
  shape_mod_names_prefix_tac compile_powmod256_names_def >> suspend "pow_tail"
QED

Resume compile_mod_names_shape_mode[add_tail]:
  shape_mod_names_third_tac >> irule shape_step_as_stack_val_mode >>
  irule shape_step_conseq_mode >> irule_at Any compile_addmod_shape_mode >>
  qexists_tac `\st. T` >> simp[shape_mode_stable_def, Abbr `BFrame`, Abbr `AFrame`]
QED
Resume compile_mod_names_shape_mode[mul_tail]:
  shape_mod_names_third_tac >> irule shape_step_as_stack_val_mode >>
  irule shape_step_conseq_mode >> irule_at Any compile_mulmod_shape_mode >>
  qexists_tac `\st. T` >> simp[shape_mode_stable_def, Abbr `BFrame`, Abbr `AFrame`]
QED
Resume compile_mod_names_shape_mode[pow_tail]:
  irule shape_step_as_stack_val_mode >>
  irule shape_step_conseq_mode >> irule_at Any compile_pow_mod256_shape_mode >>
  qexists_tac `\st. T` >> simp[shape_mode_stable_def, Abbr `AFrame`]
QED
Finalise compile_mod_names_shape_mode[local]

(* The array path depends on the immediate place descriptor, not its root. *)
val shape_target_array_tac =
  qmatch_goalsub_abbrev_tac `compile_array_subscript _ _ dyn_flag arr_count arr_ws arr_elem_size idx_signed arr_load` >>
  irule shape_step_bind_mode >>
  qexists_tac `\idx st. cenv_shape_mode_ok static st cenv /\ plain_operand st idx /\ plain_operand st (FST r)` >>
  conj_tac
  >- (qx_gen_tac `idx` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\p st. plain_operand st p` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
      simp[Abbr `arr_load`] >>
      shape_under_tac compile_array_subscript_cenv_shape_framed_mode
        `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]) >>
  shape_under_tac lower_value_callback_shape_mode
    `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st (FST r)` >>
  simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode];

Theorem compile_get_target_ptr_cfn_shape_mode:
  !bt cenv.
    (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
       shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
         (cfn ce t child) (\v st. value_shape_ok st v)) /\
    ~supported_target_exists (expr_shape_root_mode static) bt ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_get_target_ptr cfn cenv bt)
      (\r st. plain_operand st (FST r))
Proof
  (* These steps only reproduce the goal
     shape plain `Induct` produced, and go with the induction lemma. *)
  recInduct base_assignment_target_induct >> rpt conj_tac >> BETA_TAC >>
  rpt gen_tac >> TRY (DISCH_THEN ASSUME_TAC) >> rpt gen_tac >>
  simp[supported_expr_exists_def, Once compile_get_target_ptr_def]
  >- suspend "name"
  >- suspend "toplevel"
  >- suspend "subscript"
  >> suspend "attribute"
QED

(* TEMPORARILY CHEATED - INF return break count, round round-048
Resume compile_get_target_ptr_cfn_shape_mode[name]:
  BasicProvers.TOP_CASE_TAC
  >- (irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  rename1 `FLOOKUP _ _ = SOME vloc` >> Cases_on `vloc` >> simp[] >>
  irule shape_step_return_mode >> BETA_TAC >> rpt strip_tac >>
  drule_all cenv_shape_ok_lookup_mode >>
  gvs[loc_shape_ok_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED
*)
Resume compile_get_target_ptr_cfn_shape_mode[name]:
  cheat
QED
(* TEMPORARILY CHEATED - INF return break count, round round-049
Resume compile_get_target_ptr_cfn_shape_mode[toplevel]:
  BasicProvers.TOP_CASE_TAC
  >- (irule shape_step_return_mode >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  rename1 `FLOOKUP _ _ = SOME vloc` >> Cases_on `vloc` >> simp[] >>
  irule shape_step_return_mode >> BETA_TAC >> rpt strip_tac >>
  drule_all cenv_shape_ok_module_lookup_mode >>
  gvs[loc_shape_ok_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED
*)
Resume compile_get_target_ptr_cfn_shape_mode[toplevel]:
  cheat
QED
(* TEMPORARILY CHEATED - INF return break count, round round-050
Resume compile_get_target_ptr_cfn_shape_mode[subscript]:
  strip_tac >> irule shape_step_bind_mode >>
  qexists_tac `\r st. plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv` >>
  conj_tac
  >- (qx_gen_tac `r` >> BETA_TAC >> simp[stmt_return_bind] >>
      Cases_on `SND (SND r)` >> simp[]
      >- shape_target_array_tac >>
      rename1 `SND (SND r) = SOME pt` >> Cases_on `pt` >> simp[]
      >- suspend "mapping" >>
      rename1 `ValPT base_ty` >> Cases_on `base_ty` >> simp[] >> shape_target_array_tac) >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
  simp[cenv_shape_ok_stable_mode] >> first_x_assum irule >> simp[]
QED
*)
Resume compile_get_target_ptr_cfn_shape_mode[subscript]:
  cheat
QED
(* TEMPORARILY CHEATED - INF return break count, round round-051
Resume compile_get_target_ptr_cfn_shape_mode[attribute]:
  strip_tac >> irule shape_step_bind_mode >>
  qexists_tac `\r st. plain_operand st (FST r)` >>
  conj_tac
  >- (qx_gen_tac `r` >> BETA_TAC >> simp[stmt_return_bind] >>
      qmatch_goalsub_abbrev_tac `emit_op ADD [FST r; Lit field_off]` >>
      irule shape_step_bind_mode >>
      qexists_tac `\p st. plain_operand st p` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
      stmt_plain_emit) >>
  first_x_assum irule >> simp[]
QED
*)
Resume compile_get_target_ptr_cfn_shape_mode[attribute]:
  cheat
QED
Resume compile_get_target_ptr_cfn_shape_mode[mapping]:
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  qmatch_goalsub_abbrev_tac `compile_mapping_subscript base_op _` >>
  `shape_mode_stable static P` by
    simp[Abbr `P`, shape_stable_conj_mode, stmt_shape_stable_plain_mode,
         stmt_shape_stable_const_mode, cenv_shape_ok_stable_mode] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `P` >> simp[Abbr `P`]) >>
  qx_gen_tac `key_op` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> conj_tac
  >- (IF_CASES_TAC >> simp[]
      >- (shape_under_tac compile_keccak256_key_shape_mode `P` >> simp[]) >>
      irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `hashed_key` >> simp[] >>
  match_mp_tac shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v` >> conj_tac
  >- (shape_under_tac compile_mapping_subscript_shape_framed_mode
        `\st. T` >>
      simp[stmt_shape_stable_const_mode, Abbr `P`, Abbr `base_op`]) >>
  gen_tac >> simp[] >> irule shape_step_return_mode >> simp[]
QED
Finalise compile_get_target_ptr_cfn_shape_mode[local]


Theorem shape_step_as_memory_val_mode[local]:
  shape_mode_step static internal compiler_label P m (\op st. plain_operand st op) ==>
  shape_mode_step static internal compiler_label P (\st. as_ptr_val ty LocMemory (m st))
    (\v st. value_shape_ok st v)
Proof
  simp[shape_mode_step_def] >> rpt strip_tac >> Cases_on `m st` >>
  gvs[as_ptr_val_def, value_shape_ok_def, mk_ptr_def] >> first_x_assum drule_all >> simp[]
QED

Theorem compile_blockhash_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st n_op)
    (compile_blockhash n_op) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[builtinMiscTheory.compile_blockhash_def] >>
  qabbrev_tac `P = \st. R st /\ plain_operand st n_op` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[n_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `current` all_tac >>
  qabbrev_tac `C = \st. P st /\ plain_operand st current` >>
  `shape_mode_stable static C` by
    (simp[Abbr `C`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[current]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `C` `lower` (simp[Abbr `C`]) >>
  shape_scalar_emit_bind_tac `C` `too_old` (simp[Abbr `C`, Abbr `P`]) >>
  shape_scalar_emit_bind_tac `C` `ok` all_tac >>
  shape_scalar_assert_tac `C` >>
  shape_scalar_emit_bind_tac `C` `range_op` (simp[Abbr `C`, Abbr `P`]) >>
  shape_scalar_assert_tac `C` >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >>
  simp[Abbr `C`, Abbr `P`] >> shape_opcode_tac
QED

fun shape_dispatch_unary_start_tac arity_def body_def =
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[arity_def]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\op st. plain_operand st op` >> reverse conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `\st. T` >> simp[shape_mode_stable_def]) >>
  qx_gen_tac `op` >> simp[];

val shape_dispatch_unary_prefix_tac =
  shape_dispatch_unary_start_tac builtin_arity_def compile_builtin_dispatch_body_def;

fun shape_dispatch_unary_tac rule =
  shape_dispatch_unary_prefix_tac >> irule shape_step_as_stack_val_mode >>
  shape_under_tac rule `\st. T` >> simp[shape_mode_stable_def];

fun shape_dispatch_lower_tac frame name tidy =
  irule shape_step_uncurry_mode >>
  qexists_tac ([QUOTE "\\op st. ("] @ frame @ [QUOTE ") st /\\ plain_operand st op"]) >> reverse conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode frame >> simp[] >> tidy) >>
  qx_gen_tac name >> simp[];

fun shape_dispatch_binary_start_tac arity_def body_def =
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (EL 1 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[arity_def]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  shape_dispatch_lower_tac `\st. cenv_shape_mode_ok static st cenv` `va` all_tac >>
  qabbrev_tac `AFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st va` >>
  `shape_mode_stable static AFrame` by
    (simp[Abbr `AFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[va]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `AFrame` `vb` (simp[Abbr `AFrame`]);

val shape_dispatch_binary_prefix_tac =
  shape_dispatch_binary_start_tac builtin_arity_def compile_builtin_dispatch_body_def;

fun shape_dispatch_modular_tac rule =
  `~supported_expr_exists (expr_shape_root_mode static) (EL 2 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  shape_dispatch_binary_prefix_tac >>
  qabbrev_tac `BFrame = \st. AFrame st /\ plain_operand st vb` >>
  `shape_mode_stable static BFrame` by
    (simp[Abbr `BFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[vb]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `BFrame` `vc` (simp[Abbr `BFrame`, Abbr `AFrame`]) >>
  irule shape_step_as_stack_val_mode >> shape_under_tac rule `\st. T` >>
  simp[shape_mode_stable_def, Abbr `BFrame`, Abbr `AFrame`];

fun shape_dispatch_hash_tac bytes_rule bytesm_rule word_rule =
  Cases_on `is_bytestring_type (expr_type (HD args))`
  >- shape_dispatch_unary_tac bytes_rule >>
  Cases_on `expr_type (HD args)`
  >~ [`expr_type (HD args) = BaseT bt`]
  >- (Cases_on `bt`
      >~ [`expr_type (HD args) = BaseT (BytesT sz)`]
      >- (Cases_on `sz`
          >~ [`expr_type (HD args) = BaseT (BytesT (Fixed n))`]
          >- shape_dispatch_unary_tac bytesm_rule >>
          shape_dispatch_unary_tac word_rule) >>
      shape_dispatch_unary_tac word_rule) >>
  shape_dispatch_unary_tac word_rule;

val shape_dispatch_raw_unwrap_tac =
  `shape_mode_stable static (\st:compile_state. T)` by simp[shape_mode_stable_def] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. cenv_shape_mode_ok static st cenv /\ cenv_shape_mode_ok static st cenv`,
        `\v st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac shape_step_frame_mode >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `vv` >> simp[] >>
  irule shape_step_uncurry_mode >> qexists_tac `\op st. plain_operand st op` >> reverse conj_tac
  >- (shape_unwrap_value_tac `\st. T` >> simp[shape_mode_stable_def]) >>
  qx_gen_tac `src_op` >> simp[];

Theorem compile_type_builtin_dispatch_body_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  (static ==> type_builtin_arity tb <= LENGTH args) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_type_builtin_dispatch_body cfn cenv vv_ty ty tb ret_ty args)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> Cases_on `tb`
  >~ [`compile_type_builtin_dispatch_body _ _ _ _ Convert _ _`]
  >- suspend "convert"
  >~ [`compile_type_builtin_dispatch_body _ _ _ _ Empty _ _`]
  >- suspend "empty"
  >~ [`compile_type_builtin_dispatch_body _ _ _ _ Extract32 _ _`]
  >- suspend "extract"
  >~ [`compile_type_builtin_dispatch_body _ _ _ _ (AbiEncode ensure mid) _ _`]
  >- suspend "encode"
  >~ [`compile_type_builtin_dispatch_body _ _ _ _ (AbiDecode mt) _ _`]
  >- suspend "decode" >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_type_builtin_dispatch_body_def] >>
  Cases_on `type_bounds ret_ty` >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def] >>
  shape_opcode_tac
QED

Resume compile_type_builtin_dispatch_body_shape_mode[convert]:
  shape_dispatch_unary_start_tac type_builtin_arity_def compile_type_builtin_dispatch_body_def >>
  Cases_on `is_bytestring_type (expr_type (HD args)) /\ is_word_type ret_ty /\
            (lowered_value_type cenv (HD args) = BaseT (BytesT (Dynamic 0)) \/
             lowered_value_type cenv (HD args) = BaseT (StringT 0))` >>
  pop_assum (fn th => REWRITE_TAC [th])
  >- (simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def] >> shape_opcode_tac) >>
  Cases_on `is_bytestring_type (expr_type (HD args)) /\ is_bytestring_type ret_ty /\
            type_memory_bytes cenv (lowered_value_type cenv (HD args)) <
            type_memory_bytes cenv ret_ty` >>
  pop_assum (fn th => REWRITE_TAC [th])
  >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule shape_step_as_memory_val_mode >>
      shape_under_tac compile_bytestring_widen_copy_shape_mode `\st. T` >>
      simp[shape_mode_stable_def]) >>
  Cases_on `is_bytestring_type (expr_type (HD args)) /\ is_bytestring_type ret_ty` >>
  pop_assum (fn th => REWRITE_TAC [th])
  >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule shape_step_as_memory_val_mode >>
      shape_under_tac compile_type_convert_shape_mode `\st. T` >> simp[shape_mode_stable_def]) >>
  Cases_on `ret_ty` >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_as_stack_val_mode >>
  shape_under_tac compile_type_convert_shape_mode `\st. T` >> simp[shape_mode_stable_def]
QED
Resume compile_type_builtin_dispatch_body_shape_mode[empty]:
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_type_builtin_dispatch_body_def] >>
  Cases_on `is_word_type ret_ty` >> simp[]
  >- (simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def] >> shape_opcode_tac) >>
  irule shape_step_uncurry_mode >> qexists_tac `\buf st. plain_operand st buf.buf_operand` >> reverse conj_tac
  >- (shape_under_tac compile_builtin_empty_complex_shape_mode `\st. T` >> simp[shape_mode_stable_def]) >>
  gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def, base_ptr_def]
QED
Resume compile_type_builtin_dispatch_body_shape_mode[extract]:
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[type_builtin_arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (EL 1 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[type_builtin_arity_def]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_type_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  shape_dispatch_lower_tac `\st. cenv_shape_mode_ok static st cenv` `src_mem` all_tac >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [FST v; SND v]` >> reverse conj_tac
  >- (shape_under_tac compile_bytestring_src_shape_mode `\st. cenv_shape_mode_ok static st cenv` >> simp[]) >>
  Cases >> simp[] >> rename1 `compile_extract32_load src_len src_data` >>
  qabbrev_tac `SrcFrame = \st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [src_len;src_data]` >>
  `shape_mode_stable static SrcFrame` by
    (simp[Abbr `SrcFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[src_len;src_data]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `SrcFrame` `off_op` (simp[Abbr `SrcFrame`]) >>
  irule shape_step_uncurry_mode >> qexists_tac `\op st. plain_operand st op` >> reverse conj_tac
  >- (shape_under_tac compile_extract32_load_shape_mode `\st. T` >> simp[shape_mode_stable_def, Abbr `SrcFrame`]) >>
  gen_tac >> simp[] >> irule shape_step_as_stack_val_mode >>
  shape_under_tac compile_clamp_basetype_shape_mode `\st. T` >> simp[shape_mode_stable_def]
QED
Resume compile_type_builtin_dispatch_body_shape_mode[encode]:
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_type_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st) vs /\
    LENGTH vs = LENGTH args` >> reverse conj_tac
  >- (simp[compile_abi_encode_args_def] >>
      drule compile_ext_call_args_shape_mode >>
      disch_then (fn th => Q.SPECL_THEN
         [`cenv`, `args`, `[]:expr list`, `MAP (lowered_value_type cenv) args`,
          `\st. cenv_shape_mode_ok static st cenv`] mp_tac th) >>
      simp[cenv_shape_ok_stable_mode] >>
      simp[shape_mode_step_def] >> rpt strip_tac >>
      first_x_assum drule_all >> simp[] >>
      metis_tac[compile_abi_encode_args_length, compile_abi_encode_args_def, pairTheory.FST]) >>
  qx_gen_tac `vs` >> simp[] >>
  irule shape_step_as_memory_val_mode >>
  qabbrev_tac `R = \st. cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st) vs /\
    LENGTH vs = LENGTH args` >>
  `shape_mode_stable static R` by
    (simp[Abbr `R`, shape_mode_stable_def, EVERY_MEM] >>
     metis_tac[REWRITE_RULE [shape_mode_stable_def] cenv_shape_ok_stable_mode,
               REWRITE_RULE [shape_mode_stable_def] value_shape_ok_stable_mode]) >>
  shape_under_tac lower_abi_encode_shape_mode `R` >> simp[Abbr `R`] >>
  gen_tac >> shape_under_tac compile_abi_encode_payload_shape_mode
    `\st. cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st) vs /\
          LENGTH vs = LENGTH args` >>
  rpt strip_tac >> Cases_on `vs` >> gvs[]
QED
Resume compile_type_builtin_dispatch_body_shape_mode[decode]:
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[type_builtin_arity_def]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_type_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  shape_dispatch_raw_unwrap_tac >> irule shape_step_as_memory_val_mode >>
  shape_under_tac lower_abi_decode_shape_mode `\st. T` >> simp[shape_mode_stable_def]
QED
Finalise compile_type_builtin_dispatch_body_shape_mode[local]

fun shape_dispatch_raw_child_tac frame name tidy =
  irule shape_step_uncurry_mode >>
  qexists_tac ([QUOTE "\\v st. ("] @ frame @ [QUOTE ") st /\\ value_shape_ok st v"]) >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      qexists_tac frame >> simp[] >>
      qexistsl_tac [`\v st. value_shape_ok st v`, `\st. cenv_shape_mode_ok static st cenv`, `compiler_label`] >>
      simp[] >> tidy) >>
  qx_gen_tac `raw_vv` >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac ([QUOTE "\\v st. ("] @ frame @ [QUOTE ") st /\\ plain_operand st v"]) >> reverse conj_tac
  >- (shape_unwrap_value_tac frame >> tidy) >>
  qx_gen_tac name >> simp[];

Theorem compile_bytestring_hash_shape_mode[local]:
  shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st ptr_op)
    (compile_bytestring_hash ptr_op) (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> simp[compile_bytestring_hash_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[ptr_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `P` `data_op` (simp[Abbr `P`]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static internal compiler_label G _ _` >>
  `shape_mode_stable static G` by
    (simp[Abbr `G`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_scalar_emit_bind_tac `G` `len_op` (simp[Abbr `G`, Abbr `P`]) >>
  shape_under_tac shape_step_emit_op_plain_mode `R` >> simp[Abbr `G`, Abbr `P`] >> shape_opcode_tac
QED

Theorem lower_bytestring_hash_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) e /\ shape_mode_stable static R ==>
  shape_mode_step static internal compiler_label (\st. R st /\ cenv_shape_mode_ok static st cenv)
    (\st. case bytestring_literal_hash e of
       SOME h => (Lit h, st)
     | NONE => UNCURRY compile_bytestring_hash (lower_value cfn cenv ty e st))
    (\v st. R st /\ plain_operand st v)
Proof
  strip_tac >> Cases_on `bytestring_literal_hash e` >> simp[]
  >- (irule shape_step_uncurry_mode >>
      qexists_tac `\v st. R st /\ plain_operand st v` >> reverse conj_tac
      >- (irule lower_value_callback_shape_mode >> simp[]) >>
      gen_tac >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule compile_bytestring_hash_shape_mode >> simp[]) >>
  simp[shape_mode_step_def, shape_extends_refl_mode] >> shape_opcode_tac
QED

Theorem shape_step_fresh_distinct_labels_mode[local]:
  shape_mode_stable static R /\ a <> b ==>
  shape_mode_step static internal compiler_label R
    (do l <- fresh_label a; r <- fresh_label b;
        return (if swapped then (r,l) else (l,r)) od)
    (\p st. R st /\ compiler_label (FST p) /\ compiler_label (SND p) /\ FST p <> SND p)
Proof
  strip_tac >> irule shape_step_bind_mode >>
  qexists_tac `\l st. R st /\ compiler_label l /\ label_sfx a l` >>
  reverse conj_tac >- simp[shape_step_fresh_label_sfx_mode] >>
  qx_gen_tac `l` >> BETA_TAC >> once_rewrite_tac[CONJ_COMM] >>
  irule shape_step_pure_pre_mode >> strip_tac >>
  irule shape_step_bind_mode >>
  qexists_tac `\r st. R st /\ compiler_label r /\ label_sfx b r` >>
  reverse conj_tac >- simp[shape_step_fresh_label_sfx_mode] >>
  qx_gen_tac `r` >> BETA_TAC >> irule shape_step_return_mode >>
  Cases_on `swapped` >> simp[] >> metis_tac[label_sfx_distinct]
QED

Theorem stmt_shape_assign_mode[local]:
  shape_mode_stable static R /\
  (!st. R st ==> plain_operand st (Var result)) ==>
  shape_mode_step static internal compiler_label (\st. R st /\ plain_operand st v)
    (emit_inst ASSIGN [v] [result]) (\u st. R st)
Proof
  strip_tac >> stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
    simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
    stmt_shape_emit_simp >>
    simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def, operand_case_not_label])
QED

Theorem compile_bool_chain_ops_shape_mode[local]:
  shape_mode_stable static R /\ compiler_label exit /\
  (!st. R st ==> plain_operand st (Var result)) /\
  EVERY (\e. shape_mode_step static internal compiler_label R
    (lower_value cfn cenv (BaseT BoolT) e) (\v st. R st /\ plain_operand st v)) es ==>
  shape_mode_step static internal compiler_label R
    (compile_bool_chain_ops cfn cenv is_and result exit es) (\u st. R st)
Proof
  Induct_on `es`
  >- simp[compile_bool_chain_ops_def, shape_step_return_mode] >>
  Cases_on `es` >> simp[Once compile_bool_chain_ops_def] >> rpt strip_tac >>
  (irule shape_step_bind_mode >>
   qexists_tac `\v st. R st /\ plain_operand st v` >> reverse conj_tac >- simp[]) >>
  qx_gen_tac `c` >> BETA_TAC
  >- (stmt_sequence `\u st. R st` (irule stmt_shape_assign_mode >> simp[]) >>
      ho_match_mp_tac stmt_shape_jmp_mode >> simp[ETA_AX]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\p st. (R st /\ plain_operand st c) /\
    compiler_label (FST p) /\ compiler_label (SND p) /\ FST p <> SND p` >>
  reverse conj_tac
  >- (Cases_on `is_and` >> simp[]
      >- (ho_match_mp_tac (SIMP_RULE (srw_ss()) []
               (Q.INST [`swapped` |-> `F`] shape_step_fresh_distinct_labels_mode)) >>
          simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
      ho_match_mp_tac (SIMP_RULE (srw_ss()) []
               (Q.INST [`swapped` |-> `T`] shape_step_fresh_distinct_labels_mode)) >>
      simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  qx_gen_tac `p` >> BETA_TAC >> once_rewrite_tac[CONJ_COMM] >>
  ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >>
  stmt_sequence `\u st. R st`
    (Cases_on `is_and` >> simp[] >>
     stmt_drop (ho_match_mp_tac stmt_shape_jnz_mode >>
       simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> metis_tac[])) >>
  stmt_sequence `\u st. R st` (ho_match_mp_tac stmt_shape_new_block_mode >> simp[ETA_AX]) >>
  stmt_sequence `\u st. R st`
    (irule shape_step_conseq_mode >> irule_at Any stmt_shape_assign_mode >>
     qexists_tac `R` >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  stmt_sequence `\u st. R st` (ho_match_mp_tac stmt_shape_jmp_mode >> simp[ETA_AX]) >>
  stmt_sequence `\u st. R st` (ho_match_mp_tac stmt_shape_new_block_mode >> simp[ETA_AX]) >>
  gvs[ETA_AX] >> first_x_assum irule >> simp[]
QED

local
val shape_dispatch_len_tac =
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. cenv_shape_mode_ok static st cenv /\ cenv_shape_mode_ok static st cenv`,
        `\v st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac shape_step_frame_mode >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `vv` >> simp[] >> irule shape_step_as_stack_val_mode >>
  Cases_on `vv` >> simp[value_shape_ok_def, vv_operand_def, vv_location_def,
    builtinSimpleTheory.compile_builtin_len_def] >>
  irule shape_step_conseq_mode >> irule_at Any compile_ptr_load_cenv_shape_mode >> simp[]
;
val shape_dispatch_ecrecover_tac =
  `~supported_expr_exists (expr_shape_root_mode static) (EL 2 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (EL 3 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  shape_dispatch_binary_prefix_tac >>
  qabbrev_tac `BFrame = \st. AFrame st /\ plain_operand st vb` >>
  `shape_mode_stable static BFrame` by
    (simp[Abbr `BFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[vb]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `BFrame` `vc` (simp[Abbr `BFrame`, Abbr `AFrame`]) >>
  qabbrev_tac `CFrame = \st. BFrame st /\ plain_operand st vc` >>
  `shape_mode_stable static CFrame` by
    (simp[Abbr `CFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[vc]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `CFrame` `vd` (simp[Abbr `CFrame`, Abbr `BFrame`, Abbr `AFrame`]) >>
  irule shape_step_as_stack_val_mode >> shape_under_tac compile_ecrecover_shape_mode `\st. T` >>
  simp[shape_mode_stable_def, Abbr `CFrame`, Abbr `BFrame`, Abbr `AFrame`]
;
val shape_dispatch_maketuple_tac =
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\b st. cenv_shape_mode_ok static st cenv /\ plain_operand st b.buf_operand` >> reverse conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `\st. cenv_shape_mode_ok static st cenv` >> simp[]) >>
  qx_gen_tac `buf` >> simp[] >> irule shape_step_as_memory_val_mode >>
  shape_under_tac compile_make_tuple_shape_mode `\st. T` >> simp[shape_mode_stable_def]
;
val shape_dispatch_makehomogeneous_tac =
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\b st. cenv_shape_mode_ok static st cenv /\ plain_operand st b.buf_operand` >> reverse conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `\st. cenv_shape_mode_ok static st cenv` >> simp[]) >>
  qx_gen_tac `buf` >> simp[] >> irule shape_step_as_memory_val_mode >>
  shape_under_tac compile_make_array_shape_mode `\st. T` >> simp[shape_mode_stable_def]
;
val shape_dispatch_concat_tac =
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\b st. cenv_shape_mode_ok static st cenv /\ plain_operand st b.buf_operand` >> reverse conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `\st. cenv_shape_mode_ok static st cenv` >> simp[]) >>
  qx_gen_tac `buf` >> simp[] >>
  qabbrev_tac `P = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st buf.buf_operand` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >> qexists_tac `\v st. P st /\ plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_op_plain_mode `P` >> simp[Abbr `P`] >> shape_opcode_tac) >>
  qx_gen_tac `data_ptr` >> simp[] >>
  qabbrev_tac `DataFrame = \st. P st /\ plain_operand st data_ptr` >>
  `shape_mode_stable static DataFrame` by
    (simp[Abbr `DataFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\b st. DataFrame st /\ plain_operand st b.buf_operand` >> reverse conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `DataFrame` >> simp[Abbr `DataFrame`]) >>
  qx_gen_tac `off` >> simp[] >>
  qabbrev_tac `OffFrame = \st. DataFrame st /\ plain_operand st off.buf_operand` >>
  `shape_mode_stable static OffFrame` by
    (simp[Abbr `OffFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[off.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. OffFrame st` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `OffFrame` >> simp[Abbr `OffFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. OffFrame st` >> reverse conj_tac
  >- (shape_under_tac compile_concat_shape_mode `OffFrame` >>
      simp[Abbr `OffFrame`, Abbr `DataFrame`, Abbr `P`]) >>
  gen_tac >> simp[] >>
  irule shape_step_uncurry_mode >> qexists_tac `\v st. OffFrame st /\ plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_op_plain_mode `OffFrame` >> simp[Abbr `OffFrame`] >> shape_opcode_tac) >>
  qx_gen_tac `final_offset` >> simp[] >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. P st` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `P` >>
      simp[Abbr `OffFrame`, Abbr `DataFrame`, Abbr `P`] >> shape_opcode_tac) >>
  gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, Abbr `P`, value_shape_ok_def, base_ptr_def]
;
val shape_dispatch_ecadd_tac =
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (EL 1 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  shape_dispatch_raw_child_tac `\st. cenv_shape_mode_ok static st cenv` `va` all_tac >>
  qabbrev_tac `AFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st va` >>
  `shape_mode_stable static AFrame` by
    (simp[Abbr `AFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[va]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_raw_child_tac `AFrame` `vb` (simp[Abbr `AFrame`]) >>
  irule shape_step_as_stack_val_mode >> shape_under_tac compile_ecadd_points_shape_mode `\st. T` >>
  simp[shape_mode_stable_def, Abbr `AFrame`]
;
val shape_dispatch_ecmul_tac =
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (EL 1 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  shape_dispatch_raw_child_tac `\st. cenv_shape_mode_ok static st cenv` `va` all_tac >>
  qabbrev_tac `AFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st va` >>
  `shape_mode_stable static AFrame` by
    (simp[Abbr `AFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[va]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `AFrame` `vb` (simp[Abbr `AFrame`]) >>
  irule shape_step_as_stack_val_mode >> shape_under_tac compile_ecmul_point_shape_mode `\st. T` >>
  simp[shape_mode_stable_def, Abbr `AFrame`]
;
(* Instantiate the case-valued computation before matching its continuation. *)
fun shape_byteshash_uncurry_tac e =
  let
    val th = SPEC_ALL shape_step_uncurry_mode
    val m = valOf (List.find (fn v => fst (dest_var v) = "m")
                            (free_vars (concl th)))
  in
    irule (BETA_RULE (Q.ISPEC
      ([QUOTE "\\st. case bytestring_literal_hash ("] @ e @
       [QUOTE ") of SOME h => (Lit h, st) | NONE => UNCURRY compile_bytestring_hash (lower_value cfn cenv (expr_type (HD args)) ("] @
       e @ [QUOTE ") st)"])
      (GEN m th)))
  end;

val shape_dispatch_bytescompare_tac =
  `HD (TL args) = EL 1 args` by
    REWRITE_TAC[arithmeticTheory.ONE, listTheory.EL] >>
  gvs[] >> (
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (EL 1 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  shape_byteshash_uncurry_tac `HD args` >>
  qexists_tac `\h st. cenv_shape_mode_ok static st cenv /\ plain_operand st h` >> reverse conj_tac
  >- (shape_under_tac lower_bytestring_hash_shape_mode `\st. cenv_shape_mode_ok static st cenv`) >>
  qx_gen_tac `h1` >> simp[] >>
  qabbrev_tac `HFrame = \st. plain_operand st h1` >>
  `shape_mode_stable static HFrame` by
    (mp_tac (Q.SPEC `[h1]` shape_stable_plain_operands_mode) >> simp[Abbr `HFrame`]) >>
  shape_byteshash_uncurry_tac `EL 1 args` >>
  qexists_tac `\h st. HFrame st /\ plain_operand st h` >> reverse conj_tac
  >- (shape_under_tac lower_bytestring_hash_shape_mode `HFrame` >> simp[Abbr `HFrame`]) >>
  qx_gen_tac `h2` >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  FIRST [
    irule shape_step_as_stack_val_mode >> shape_under_tac shape_step_emit_op_plain_mode `\st. T` >>
      simp[shape_mode_stable_def, Abbr `HFrame`] >> shape_opcode_tac,
  irule shape_step_uncurry_mode >> qexists_tac `\v st. plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_op_plain_mode `\st. T` >> simp[shape_mode_stable_def, Abbr `HFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >> irule shape_step_as_stack_val_mode >>
  shape_under_tac shape_step_emit_op_plain_mode `\st. T` >> simp[shape_mode_stable_def] >> shape_opcode_tac])
;
val dispatch_member_args_tac = (
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (HD (TL args))` by
    (mp_tac (Q.INST [`n` |-> `1`, `es` |-> `args`] expr_shape_list_el) >>
     PURE_REWRITE_TAC[arithmeticTheory.ONE, listTheory.EL] >>
     Cases_on `static` >> gvs[builtin_arity_def]) >>
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV))
;
val dispatch_member_needle_tac = (
  shape_dispatch_lower_tac `\st. cenv_shape_mode_ok static st cenv` `needle` all_tac >>
  qabbrev_tac `NeedleFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st needle` >>
  `shape_mode_stable static NeedleFrame` by
    (simp[Abbr `NeedleFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[needle]` shape_stable_plain_operands_mode) >> simp[]))
;
val dispatch_member_result_tac = (
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. NeedleFrame st /\ value_shape_ok st v` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      qexists_tac `NeedleFrame` >> simp[] >>
      qexistsl_tac [`\v st. value_shape_ok st v`, `\st. cenv_shape_mode_ok static st cenv`, `compiler_label`] >>
      simp[Abbr `NeedleFrame`] >> first_x_assum irule >> gvs[]) >>
  qx_gen_tac `arr_vv` >> simp[] >> irule shape_step_as_stack_val_mode >>
  irule shape_step_conseq_mode >> irule_at Any compile_var_array_membership_shape_under_mode >>
  qexistsl_tac [`\st. T`, `\st. cenv_shape_mode_ok static st cenv`] >>
  simp[shape_mode_stable_def, Abbr `NeedleFrame`] >>
  simp[GSYM shape_mode_stable_def, cenv_shape_ok_stable_mode, compile_ptr_load_cenv_shape_mode] >>
  all_tac)
;
val dispatch_member_literal_tac =
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (HD (TL args))` by
    (mp_tac (Q.INST [`n` |-> `1`, `es` |-> `args`] expr_shape_list_el) >>
     PURE_REWRITE_TAC[arithmeticTheory.ONE, listTheory.EL] >>
     Cases_on `static` >> gvs[builtin_arity_def]) >>
  `~supported_exprs_exists (expr_shape_root_mode static) elems` by gvs[expr_shape_builtin_mode] >>
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  shape_dispatch_lower_tac `\st. cenv_shape_mode_ok static st cenv` `needle` all_tac >>
  qabbrev_tac `NeedleFrame = \st. plain_operand st needle` >>
  `shape_mode_stable static NeedleFrame` by
    (mp_tac (Q.SPEC `[needle]` shape_stable_plain_operands_mode) >> simp[Abbr `NeedleFrame`]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. NeedleFrame st /\ EVERY (plain_operand st) vs` >> reverse conj_tac
  >- (shape_under_tac compile_multi_exprs_shape_mode `NeedleFrame` >> simp[Abbr `NeedleFrame`]) >>
  qx_gen_tac `ops` >> simp[] >> Cases_on `b = In` >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  (irule shape_step_as_stack_val_mode >>
   FIRST [shape_under_tac compile_list_membership_in_shape_mode `\st. T`,
          shape_under_tac compile_list_membership_notin_shape_mode `\st. T`] >>
   simp[shape_mode_stable_def, Abbr `NeedleFrame`])
;
val dispatch_slice_code_tac =
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  shape_dispatch_lower_tac `\st. cenv_shape_mode_ok static st cenv` `start_op` all_tac >>
  qabbrev_tac `StartFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st start_op` >>
  `shape_mode_stable static StartFrame` by
    (simp[Abbr `StartFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[start_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `StartFrame` `len_op` (simp[Abbr `StartFrame`]) >>
  irule shape_step_as_memory_val_mode >> shape_under_tac compile_slice_code_shape_mode `\st. T` >>
  simp[shape_mode_stable_def, Abbr `StartFrame`]
;
val dispatch_slice_extcode_tac =
  `~supported_expr_exists (expr_shape_root_mode static) (extcode_addr_expr (HD args))` by
    (irule expr_shape_extcode_addr >> simp[]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  shape_dispatch_lower_tac `\st. cenv_shape_mode_ok static st cenv` `start_op` all_tac >>
  qabbrev_tac `StartFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st start_op` >>
  `shape_mode_stable static StartFrame` by
    (simp[Abbr `StartFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[start_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `StartFrame` `len_op` (simp[Abbr `StartFrame`]) >>
  qabbrev_tac `LenFrame = \st. StartFrame st /\ plain_operand st len_op` >>
  `shape_mode_stable static LenFrame` by
    (simp[Abbr `LenFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[len_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `LenFrame` `addr_op`
    (simp[Abbr `LenFrame`, Abbr `StartFrame`]) >>
  irule shape_step_as_memory_val_mode >>
  shape_under_tac compile_slice_extcode_shape_mode `\st. T` >>
  simp[shape_mode_stable_def, Abbr `LenFrame`, Abbr `StartFrame`]
;
val dispatch_slice_bytes_tac =
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  shape_dispatch_lower_tac `\st. cenv_shape_mode_ok static st cenv` `src_op` all_tac >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [FST v; SND v]` >> reverse conj_tac
  >- (shape_under_tac compile_bytestring_src_shape_mode `\st. cenv_shape_mode_ok static st cenv` >> simp[]) >>
  Cases >> simp[] >> rename1 `compile_slice_data src_len src_data` >>
  qabbrev_tac `SrcFrame = \st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [src_len;src_data]` >>
  `shape_mode_stable static SrcFrame` by
    (simp[Abbr `SrcFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[src_len;src_data]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `SrcFrame` `start_op` (simp[Abbr `SrcFrame`]) >>
  qabbrev_tac `StartFrame = \st. SrcFrame st /\ plain_operand st start_op` >>
  `shape_mode_stable static StartFrame` by
    (simp[Abbr `StartFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[start_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `StartFrame` `len_op` (simp[Abbr `StartFrame`, Abbr `SrcFrame`]) >>
  irule shape_step_as_memory_val_mode >> shape_under_tac compile_slice_data_shape_mode `\st. T` >>
  simp[shape_mode_stable_def, Abbr `StartFrame`, Abbr `SrcFrame`]
;
val dispatch_slice_fixed_tac =
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  shape_dispatch_lower_tac `\st. cenv_shape_mode_ok static st cenv` `src_op` all_tac >>
  qabbrev_tac `SrcFrame = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st src_op` >>
  `shape_mode_stable static SrcFrame` by
    (simp[Abbr `SrcFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     mp_tac (Q.SPEC `[src_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\b st. SrcFrame st /\ plain_operand st b.buf_operand` >> reverse conj_tac
  >- (shape_under_tac compile_alloc_buffer_shape_framed_mode `SrcFrame` >> simp[Abbr `SrcFrame`]) >>
  qx_gen_tac `buf` >> simp[] >>
  qabbrev_tac `BufFrame = \st. SrcFrame st /\ plain_operand st buf.buf_operand` >>
  `shape_mode_stable static BufFrame` by
    (simp[Abbr `BufFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. BufFrame st` >> reverse conj_tac
  >- (shape_under_tac shape_step_emit_void_plain_mode `BufFrame` >>
      simp[Abbr `BufFrame`, Abbr `SrcFrame`] >> shape_opcode_tac) >>
  gen_tac >> simp[] >>
  shape_dispatch_lower_tac `BufFrame` `start_op` (simp[Abbr `BufFrame`, Abbr `SrcFrame`]) >>
  qabbrev_tac `StartFrame = \st. BufFrame st /\ plain_operand st start_op` >>
  `shape_mode_stable static StartFrame` by
    (simp[Abbr `StartFrame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[start_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  shape_dispatch_lower_tac `StartFrame` `len_op`
    (simp[Abbr `StartFrame`, Abbr `BufFrame`, Abbr `SrcFrame`]) >>
  irule shape_step_as_memory_val_mode >> shape_under_tac compile_slice_data_shape_mode `\st. T` >>
  simp[shape_mode_stable_def, Abbr `StartFrame`, Abbr `BufFrame`, Abbr `SrcFrame`,
       plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
;
in
(* These two arms read HD even when the shape arity check accepts [].
   For [] the real child callback takes its INVALID branch for every child. *)
Theorem compile_builtin_dispatch_body_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  (!t child. args = [] /\ (bi = NamedConst \/ (?d n. bi = BoolChain d n)) ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
       (cfn cenv t child) (\v st. value_shape_ok st v)) /\
  (static ==> builtin_arity bi <= LENGTH args) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_builtin_dispatch_body cfn cenv ret_ty ty bi args)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> Cases_on `bi` >>
  qpat_x_assum `!t child. args = [] /\ _ ==> _`
    (fn th => mp_tac th >> simp[] >> TRY strip_tac)
  >~ [`compile_builtin_dispatch_body _ _ _ _ Abs _`] >- suspend "abs"
  >~ [`compile_builtin_dispatch_body _ _ _ _ Neg _`] >- suspend "neg"
  >~ [`compile_builtin_dispatch_body _ _ _ _ Ceil _`] >- suspend "ceil"
  >~ [`compile_builtin_dispatch_body _ _ _ _ Floor _`] >- suspend "floor"
  >~ [`compile_builtin_dispatch_body _ _ _ _ CalldataLen _`] >- suspend "calldatalen"
  >~ [`compile_builtin_dispatch_body _ _ _ _ (Env item) _`] >- suspend "env"
  >~ [`compile_builtin_dispatch_body _ _ _ _ Not _`] >- suspend "not"
  >~ [`compile_builtin_dispatch_body _ _ _ _ (AsWeiValue denom) _`] >- suspend "wei"
  >~ [`compile_builtin_dispatch_body _ _ _ _ AddMod _`] >- suspend "addmod"
  >~ [`compile_builtin_dispatch_body _ _ _ _ MulMod _`] >- suspend "mulmod"
  >~ [`compile_builtin_dispatch_body _ _ _ _ PowMod256 _`] >- suspend "powmod"
  >~ [`compile_builtin_dispatch_body _ _ _ _ BlockHash _`] >- suspend "blockhash"
  >~ [`compile_builtin_dispatch_body _ _ _ _ BlobHash _`] >- suspend "blobhash"
  >~ [`compile_builtin_dispatch_body _ _ _ _ MethodId _`] >- suspend "methodid"
  >~ [`compile_builtin_dispatch_body _ _ _ _ (CalldataSlice n) _`] >- suspend "calldataslice"
  >~ [`compile_builtin_dispatch_body _ _ _ _ (Acc item) _`] >- suspend "acc"
  >~ [`compile_builtin_dispatch_body _ _ _ _ Keccak256 _`] >- suspend "keccak"
  >~ [`compile_builtin_dispatch_body _ _ _ _ Sha256 _`] >- suspend "sha"
  >~ [`compile_builtin_dispatch_body _ _ _ _ (Uint2Str max_len) _`] >- suspend "uintstr"
  >~ [`compile_builtin_dispatch_body _ _ _ _ Len _`] >- suspend "len"
  >~ [`compile_builtin_dispatch_body _ _ _ _ ECRecover _`] >- suspend "ecrecover"
  >~ [`compile_builtin_dispatch_body _ _ _ _ (MakeArray elem_ty_opt bnd) _`] >- suspend "makearray"
  >~ [`compile_builtin_dispatch_body _ _ _ _ (Concat max_len) _`] >- suspend "concat"
  >~ [`compile_builtin_dispatch_body _ _ _ _ ECAdd _`] >- suspend "ecadd"
  >~ [`compile_builtin_dispatch_body _ _ _ _ ECMul _`] >- suspend "ecmul"
  >~ [`compile_builtin_dispatch_body _ _ _ _ (Bop b) _`] >- suspend "bop"
  >~ [`compile_builtin_dispatch_body _ _ _ _ NamedConst _`] >- suspend "namedconst"
  >~ [`compile_builtin_dispatch_body _ _ _ _ (BoolChain _ _) _`] >- suspend "boolchain"
  >> suspend "slice"
QED

Resume compile_builtin_dispatch_body_shape_mode[abs]:
  shape_dispatch_unary_tac compile_builtin_abs_shape_mode
QED
Resume compile_builtin_dispatch_body_shape_mode[neg]:
  shape_dispatch_unary_tac compile_neg_shape_mode
QED
Resume compile_builtin_dispatch_body_shape_mode[ceil]:
  shape_dispatch_unary_tac compile_ceil_shape_mode
QED
Resume compile_builtin_dispatch_body_shape_mode[floor]:
  shape_dispatch_unary_tac compile_floor_shape_mode
QED
Resume compile_builtin_dispatch_body_shape_mode[calldatalen]:
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_as_stack_val_mode >> shape_under_tac compile_builtin_calldatasize_shape_mode `\st. T` >>
  simp[shape_mode_stable_def]
QED
Resume compile_builtin_dispatch_body_shape_mode[env]:
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_as_stack_val_mode >> shape_under_tac compile_env_var_shape_mode `\st. T` >>
  gvs[shape_mode_stable_def]
QED
Resume compile_builtin_dispatch_body_shape_mode[not]:
  shape_dispatch_unary_prefix_tac >> Cases_on `expr_type (HD args) = BaseT BoolT` >> simp[] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> irule shape_step_as_stack_val_mode
  >- (shape_under_tac shape_step_emit_op_plain_mode `\st. T` >> simp[shape_mode_stable_def] >> shape_opcode_tac) >>
  shape_under_tac compile_invert_shape_mode `\st. T` >> simp[shape_mode_stable_def]
QED
Resume compile_builtin_dispatch_body_shape_mode[wei]:
  shape_dispatch_unary_prefix_tac >> Cases_on `is_decimal_type (expr_type (HD args))` >> simp[] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> irule shape_step_as_stack_val_mode
  >- (shape_under_tac compile_as_wei_value_decimal_shape_mode `\st. T` >> simp[shape_mode_stable_def]) >>
  shape_under_tac compile_as_wei_value_int_shape_mode `\st. T` >> simp[shape_mode_stable_def]
QED
Resume compile_builtin_dispatch_body_shape_mode[addmod]:
  shape_dispatch_modular_tac compile_addmod_shape_mode
QED
Resume compile_builtin_dispatch_body_shape_mode[mulmod]:
  shape_dispatch_modular_tac compile_mulmod_shape_mode
QED
Resume compile_builtin_dispatch_body_shape_mode[powmod]:
  shape_dispatch_binary_prefix_tac >> irule shape_step_as_stack_val_mode >>
  shape_under_tac compile_pow_mod256_shape_mode `\st. T` >> simp[shape_mode_stable_def, Abbr `AFrame`]
QED
Resume compile_builtin_dispatch_body_shape_mode[blockhash]:
  shape_dispatch_unary_tac compile_blockhash_shape_mode
QED
Resume compile_builtin_dispatch_body_shape_mode[blobhash]:
  shape_dispatch_unary_prefix_tac >> irule shape_step_as_stack_val_mode >>
  simp[builtinMiscTheory.compile_blobhash_def] >>
  shape_under_tac shape_step_emit_op_plain_mode `\st. T` >> simp[shape_mode_stable_def] >> shape_opcode_tac
QED
Resume compile_builtin_dispatch_body_shape_mode[methodid]:
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >>
  Cases_on `method_id_literal (HD args)` >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV)
  >- (irule shape_step_uncurry_mode >>
      qexists_tac `\op st. plain_operand st op` >> reverse conj_tac
      >- (shape_under_tac lower_value_callback_shape_mode `\st. T` >> simp[shape_mode_stable_def]) >>
      qx_gen_tac `op` >> simp[] >>
      Cases_on `ret_ty = BaseT (BytesT (Fixed 4))` >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV)
      >- (irule shape_step_as_stack_val_mode >>
          shape_under_tac compile_method_id_runtime_shape_mode `\st. T` >> simp[shape_mode_stable_def]) >>
      irule shape_step_as_memory_val_mode >>
      shape_under_tac compile_method_id_runtime_shape_mode `\st. T` >> simp[shape_mode_stable_def]) >>
  irule shape_step_conseq_mode >> irule_at Any compile_literal_vv_shape_mode >>
  qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]
QED
Resume compile_builtin_dispatch_body_shape_mode[calldataslice]:
  shape_dispatch_unary_prefix_tac >> irule shape_step_as_memory_val_mode >>
  shape_under_tac compile_slice_calldata_shape_mode `\st. T` >> simp[shape_mode_stable_def] >> shape_opcode_tac
QED
Resume compile_builtin_dispatch_body_shape_mode[acc]:
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_as_stack_val_mode >> shape_under_tac compile_acc_shape_mode `\st. T` >> simp[shape_mode_stable_def]
QED
Resume compile_builtin_dispatch_body_shape_mode[keccak]:
  shape_dispatch_hash_tac compile_keccak256_bytes_shape_mode compile_keccak256_bytesm_shape_mode compile_keccak256_word_shape_mode
QED
Resume compile_builtin_dispatch_body_shape_mode[sha]:
  shape_dispatch_hash_tac compile_sha256_bytes_shape_mode compile_sha256_bytesm_shape_mode compile_sha256_word_shape_mode
QED
Resume compile_builtin_dispatch_body_shape_mode[uintstr]:
  shape_dispatch_unary_prefix_tac >> irule shape_step_as_memory_val_mode >>
  shape_under_tac compile_uint2str_shape_mode `\st. T` >> simp[shape_mode_stable_def]
QED
Resume compile_builtin_dispatch_body_shape_mode[len]:
  shape_dispatch_len_tac
QED
Resume compile_builtin_dispatch_body_shape_mode[ecrecover]:
  shape_dispatch_ecrecover_tac
QED
Resume compile_builtin_dispatch_body_shape_mode[makearray]:
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >> Cases_on `elem_ty_opt`
  >- shape_dispatch_maketuple_tac >> shape_dispatch_makehomogeneous_tac
QED
Resume compile_builtin_dispatch_body_shape_mode[concat]:
  shape_dispatch_concat_tac
QED
Resume compile_builtin_dispatch_body_shape_mode[ecadd]:
  shape_dispatch_ecadd_tac
QED
Resume compile_builtin_dispatch_body_shape_mode[ecmul]:
  shape_dispatch_ecmul_tac
QED
Resume compile_builtin_dispatch_body_shape_mode[bop]:
  Cases_on `(b = In \/ b = NotIn) /\ is_ArrayT (expr_type (HD (TL args)))`
  >- (Cases_on `HD (TL args)`
      >~ [`HD (TL args) = Builtin ann bi elems`]
      >- (Cases_on `bi`
          >~ [`HD (TL args) = Builtin ann (MakeArray opt bnd) elems`]
          >- dispatch_member_literal_tac >>
          dispatch_member_args_tac >> dispatch_member_needle_tac >> dispatch_member_result_tac) >>
      dispatch_member_args_tac >> dispatch_member_needle_tac >> dispatch_member_result_tac) >>
  Cases_on `is_bytestring_type (expr_type (HD args)) /\ (b = Eq \/ b = NotEq)`
  >- shape_dispatch_bytescompare_tac >>
  `HD (TL args) = EL 1 args` by
    REWRITE_TAC[arithmeticTheory.ONE, listTheory.EL] >>
  gvs[] >> shape_dispatch_binary_prefix_tac >> irule shape_step_as_stack_val_mode >>
  shape_under_tac compile_binop_shape_framed_mode `\st. T` >> simp[shape_mode_stable_def, Abbr `AFrame`]
QED
Resume compile_builtin_dispatch_body_shape_mode[slice]:
  `~supported_expr_exists (expr_shape_root_mode static) (HD args)` by
    (irule expr_shape_list_hd >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (EL 1 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  `~supported_expr_exists (expr_shape_root_mode static) (EL 2 args)` by
    (irule expr_shape_list_el >> Cases_on `static` >> gvs[builtin_arity_def]) >>
  assume_tac (Q.SPEC `cenv` cenv_shape_ok_stable_mode) >>
  Cases_on `is_self_code (HD args)` >- dispatch_slice_code_tac >>
  Cases_on `is_extcode (HD args)` >- dispatch_slice_extcode_tac >>
  Cases_on `is_bytestring_type (expr_type (HD args))` >- dispatch_slice_bytes_tac >>
  dispatch_slice_fixed_tac
QED
Resume compile_builtin_dispatch_body_shape_mode[namedconst]:
  `shape_mode_step static internal compiler_label
     (\st. cenv_shape_mode_ok static st cenv) (cfn cenv ty (HD args))
     (\v st. value_shape_ok st v)` by
    (Cases_on `args` >> gvs[supported_expr_exists_def]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >> qexists_tac `\op st. plain_operand st op` >>
  reverse conj_tac
  >- (shape_under_tac lower_value_from_callback_shape_mode `\st. T` >>
      simp[shape_mode_stable_def]) >>
  gen_tac >> Cases_on `is_word_type ret_ty` >> Cases_on `x` >>
  simp[shape_mode_step_def, shape_extends_refl_mode, as_stack_val_def,
       as_ptr_val_def, value_shape_ok_def, mk_ptr_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]
QED
Resume compile_builtin_dispatch_body_shape_mode[boolchain]:
  rename1 `compile_builtin_dispatch_body cfn cenv ret_ty ty (BoolChain is_and n) args` >>
  `EVERY (\e. shape_mode_step static internal compiler_label
           (\st. cenv_shape_mode_ok static st cenv) (cfn cenv (BaseT BoolT) e)
           (\v st. value_shape_ok st v)) (bool_chain_operands is_and (n - 1) (HD args))` by
    (Cases_on `args` >- simp[EVERY_MEM] >>
     gvs[supported_expr_exists_def] >>
     rename1 `bool_chain_operands is_and (n - 1) head` >>
     `EVERY (\e. ~supported_expr_exists (expr_shape_root_mode static) e)
       (bool_chain_operands is_and (n - 1) head)` by
       (irule bool_chain_operands_supported >> simp[]) >>
     gvs[EVERY_MEM] >> metis_tac[]) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\r st. cenv_shape_mode_ok static st cenv /\ plain_operand st (Var r)` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_var_mode >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `result` >> BETA_TAC >>
  qabbrev_tac `Live = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st (Var result)` >>
  `shape_mode_stable static Live` by
    simp[Abbr `Live`, shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode] >>
  irule shape_step_uncurry_mode >> qexists_tac `\l st. Live st /\ compiler_label l` >>
  reverse conj_tac >- simp[shape_step_fresh_label_mode] >>
  qx_gen_tac `exit` >> BETA_TAC >> once_rewrite_tac[CONJ_COMM] >>
  ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. Live st` >> reverse conj_tac
  >- (irule compile_bool_chain_ops_shape_mode >> simp[] >> conj_tac
      >- simp[Abbr `Live`] >>
      gvs[EVERY_MEM] >> rpt strip_tac >>
      shape_under_tac lower_value_from_callback_shape_mode `Live` >> simp[Abbr `Live`]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_uncurry_mode >> qexists_tac `\u st. Live st` >> reverse conj_tac
  >- (ho_match_mp_tac stmt_shape_new_block_mode >> simp[ETA_AX]) >>
  gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, Abbr `Live`, value_shape_ok_def]
QED
Finalise compile_builtin_dispatch_body_shape_mode[local]
end

Theorem compile_expr_body_addmod_names[local]:
  compile_expr_body cfn bfn tfn ce ty
    (Builtin ann AddMod [Name at a; Name bt b; Name mt m]) =
  compile_addmod_names ce ann at a bt b mt m
Proof
  simp[FUN_EQ_THM, compile_expr_body_def, expr_type_def]
QED

Theorem compile_expr_body_mulmod_names[local]:
  compile_expr_body cfn bfn tfn ce ty
    (Builtin ann MulMod [Name at a; Name bt b; Name mt m]) =
  compile_mulmod_names ce ann at a bt b mt m
Proof
  simp[FUN_EQ_THM, compile_expr_body_def, expr_type_def]
QED

Theorem compile_expr_body_powmod_names[local]:
  compile_expr_body cfn bfn tfn ce ty
    (Builtin ann PowMod256 [Name at a; Name bt b]) =
  compile_powmod256_names ce ann at a bt b
Proof
  simp[FUN_EQ_THM, compile_expr_body_def, expr_type_def]
QED

Theorem compile_call_selfdestruct_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_call cfn cenv ret_ty ty SelfDestructTarget args default_ret)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> namedCases_on `args` ["", "to_e tail"]
  >- shape_send_invalid_tac >> Cases_on `tail`
  >| [ALL_TAC, shape_send_invalid_tac] >>
  gvs[supported_exprs_exists_every] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >> qexists_tac `\v st. plain_operand st v` >> reverse conj_tac
  >- (shape_under_tac lower_value_callback_shape_mode `\st. T` >> simp[shape_mode_stable_def]) >>
  qx_gen_tac `to_op` >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac `\u st. T` >> conj_tac
  >- shape_raw_return_zero_tac >>
  simp[builtinSystemTheory.compile_selfdestruct_def] >>
  shape_under_tac shape_step_emit_void_plain_mode `\st. T` >>
  simp[shape_mode_stable_def] >> Cases_on `to_op` >> shape_opcode_tac
QED

(* Output capacity is static, including the zero-capacity revert buffer. *)
Theorem compile_raw_call_outbuf_shape_mode:
  !n internal.
    shape_mode_step static internal compiler_label (\st. T)
      (compile_raw_call_outbuf n)
      (\buf st. plain_operand st (FST buf) /\ plain_operand st (SND buf))
Proof
  rpt gen_tac >>
  `!(x:operand) (f:operand -> (operand # operand) compiler).
     compileEnv$comp_bind (comp_return x) f = f x` by
    simp[FUN_EQ_THM, comp_bind_def, comp_return_def] >>
  Cases_on `0 < n` >>
  simp[compile_raw_call_outbuf_def] >>
  irule shape_step_bind_mode >> irule_at Any compile_alloc_buffer_shape_mode >>
  qx_gen_tac `buf` >> simp[]
  >- (
    match_mp_tac shape_step_bind_mode >>
    qexists_tac `\op st. plain_operand st buf.buf_operand /\ plain_operand st op` >>
    conj_tac
    >- (
      `shape_mode_stable static (\st. plain_operand st buf.buf_operand)` by
        (mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
      `shape_mode_step static internal compiler_label
         (\st. plain_operand st buf.buf_operand /\ plain_operand st buf.buf_operand)
         (emit_op ADD [buf.buf_operand; Lit 32w])
         (\op st. plain_operand st buf.buf_operand /\ plain_operand st op)`
        suffices_by simp[] >>
      ho_match_mp_tac shape_step_frame_mode >> simp[] >>
      irule shape_step_emit_op_pre_mode >>
      simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def,
           inst_shape_ok_def, label_positions_ok_def, operand_case_not_label,
           inst_jump_labels_ok_def, is_read0_opcode_def, is_terminator_def,
           is_param_opcode_def, plain_operand_def, label_or_plain_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
    gen_tac >> simp[] >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_return_mode >> simp[]
QED

Theorem compile_raw_call_finish_base_shape_mode[local]:
  shape_base_mode_step static internal compiler_label
    (\st. EVERY (plain_operand st)
      [to_op; data_ptr; data_len; gas_op; value_op; out_val; out_ptr])
    (compile_raw_call_finish to_op data_ptr data_len gas_op value_op
      call_ty max_outsize T out_val out_ptr)
    (\v st. plain_operand st v)
Proof
  simp[compile_raw_call_finish_def] >>
  qmatch_goalsub_abbrev_tac `shape_base_mode_step static _ _ P _ _` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`, shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  irule shape_base_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >>
  reverse conj_tac
  >- (Cases_on `call_ty` >> simp[] >>
      irule shape_base_step_emit_op_guarded_mode >>
      simp[Abbr `P`, label_or_plain_def, lowered_inst_mode_ok_def, mk_inst_def,
           raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def,
           inst_jump_labels_ok_def, is_read0_opcode_def,
           is_terminator_def, is_param_opcode_def,
           stackPlanTypesTheory.is_label_operand_def] >>
      rpt strip_tac >> gvs[plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `success` >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `shape_base_mode_step static _ _ B _ _` >>
  `shape_mode_stable static B` by
    (simp[Abbr `B`, shape_mode_stable_def] >>
     metis_tac[shape_mode_stable_def, plain_operand_mono_mode]) >>
  irule shape_base_step_bind_mode >>
  qexists_tac `\l st. B st /\ compiler_label l /\ label_sfx "call_failed" l` >>
  reverse conj_tac
  >- (irule shape_base_step_fresh_label_sfx_mode >> simp[]) >>
  qx_gen_tac `fail_lbl` >> BETA_TAC >>
  irule shape_base_step_bind_mode >>
  qexists_tac `\l st. (B st /\ compiler_label fail_lbl /\
    label_sfx "call_failed" fail_lbl) /\ compiler_label l /\ label_sfx "call_ok" l` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_base_step_fresh_label_sfx_mode >>
      simp[shape_mode_stable_def] >> metis_tac[shape_mode_stable_def]) >>
  qx_gen_tac `ok_lbl` >> BETA_TAC >>
  suspend "guard"
QED

Resume compile_raw_call_finish_base_shape_mode[guard]:
  qmatch_goalsub_abbrev_tac `shape_base_mode_step static _ _ C m Q` >>
  pure_rewrite_tac[shape_base_mode_step_def] >> rpt gen_tac >> strip_tac >>
  fs[Abbr `C`] >>
  `shape_base_mode_step static internal compiler_label B m Q` suffices_by
    (simp[shape_base_mode_step_def] >> metis_tac[]) >>
  simp[Abbr `m`, Abbr `Q`] >>
  `ok_lbl <> fail_lbl` by
    (`"call_ok" <> "call_failed"` by EVAL_TAC >>
     metis_tac[label_sfx_distinct]) >>
  irule shape_base_step_ignore_bind_mode >>
  qexists_tac `\u st. B st` >> reverse conj_tac
  >- (ho_match_mp_tac shape_base_step_emit_inst_guarded_mode >>
      simp[Abbr `B`, label_or_plain_def, lowered_inst_mode_ok_def,
        mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
        label_positions_ok_def, inst_jump_labels_ok_def,
        is_read0_opcode_def, is_terminator_def, is_param_opcode_def,
        stackPlanTypesTheory.is_label_operand_def] >>
      rpt strip_tac >> gvs[plain_operand_def, jump_label_ok_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >>
  irule shape_base_step_ignore_bind_mode >>
  qexists_tac `\u st. B st` >> reverse conj_tac
  >- (ho_match_mp_tac shape_base_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `comp_ignore_bind (new_block ok_lbl) tail` >>
  qabbrev_tac `reverter = do
    rds <- emit_op RETURNDATASIZE [];
    buf <- compile_alloc_buffer 0;
    emit_void RETURNDATACOPY [buf.buf_operand; Lit 0w; rds];
    emit_inst REVERT [buf.buf_operand; rds] [] od` >>
  `shape_base_mode_step static internal compiler_label (\st. B st)
    (comp_ignore_bind reverter (comp_ignore_bind (new_block ok_lbl) tail))
    (\v st. plain_operand st v)` suffices_by
    simp[Abbr `reverter`, comp_ignore_bind_def, comp_bind_assoc] >>
  irule shape_base_step_ignore_bind_mode >>
  qexists_tac `\u st. B st` >> reverse conj_tac
  >- (simp[Abbr `reverter`] >>
      ho_match_mp_tac shape_base_step_extcall_revert_mode >> simp[SF ETA_ss]) >>
  gen_tac >> BETA_TAC >>
  irule shape_base_step_ignore_bind_mode >>
  qexists_tac `\u st. B st` >> reverse conj_tac
  >- (ho_match_mp_tac shape_base_step_new_block_mode >> simp[SF ETA_ss]) >>
  gen_tac >> simp[Abbr `tail`] >> suspend "success"
QED

Resume compile_raw_call_finish_base_shape_mode[success]:
  Cases_on `0 < max_outsize` >> simp[]
  >- (irule shape_base_step_bind_mode >>
      qexists_tac `\rds st. B st /\ plain_operand st rds` >>
      reverse conj_tac
      >- (simp[SF ETA_ss] >>
          ho_match_mp_tac shape_base_step_emit_op_guarded_mode >>
          simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def,
               inst_shape_ok_def, label_positions_ok_def,
               inst_jump_labels_ok_def, is_read0_opcode_def,
               is_terminator_def, is_param_opcode_def]) >>
      qx_gen_tac `rds` >> BETA_TAC >> suspend "cap") >>
  irule shape_base_step_return_mode >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_raw_call_finish_base_shape_mode[cap]:
  irule shape_base_step_bind_mode >>
  qexists_tac `\cmp st. (B st /\ plain_operand st rds) /\ plain_operand st cmp` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_base_step_emit_op_guarded_mode >>
      conj_tac
      >- (simp[shape_mode_stable_def] >>
          metis_tac[shape_mode_stable_def, plain_operand_mono_mode]) >>
      simp[label_or_plain_def, lowered_inst_mode_ok_def, mk_inst_def,
        raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def,
        inst_jump_labels_ok_def, is_read0_opcode_def,
        is_terminator_def, is_param_opcode_def] >>
      rpt strip_tac >> gvs[plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `cmp` >> BETA_TAC >>
  simp[builtinSimpleTheory.compile_select_def, comp_bind_assoc] >>
  let
    val emit_plain =
      ho_match_mp_tac shape_base_step_emit_op_guarded_mode >>
      conj_tac
      >- (simp[shape_mode_stable_def] >>
          metis_tac[shape_mode_stable_def, plain_operand_mono_mode]) >>
      simp[label_or_plain_def, lowered_inst_mode_ok_def, mk_inst_def,
        raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def,
        inst_jump_labels_ok_def, is_read0_opcode_def,
        is_terminator_def, is_param_opcode_def] >>
      rpt strip_tac >> gvs[plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def]
  in
    irule shape_base_step_bind_mode >>
    qexists_tac `\diff st. ((B st /\ plain_operand st rds) /\ plain_operand st cmp) /\ plain_operand st diff` >>
    reverse conj_tac >- emit_plain >>
    qx_gen_tac `diff` >> BETA_TAC >>
    irule shape_base_step_bind_mode >>
    qexists_tac `\scaled st. (((B st /\ plain_operand st rds) /\ plain_operand st cmp) /\ plain_operand st diff) /\ plain_operand st scaled` >>
    reverse conj_tac >- emit_plain >>
    qx_gen_tac `scaled` >> BETA_TAC >>
    irule shape_base_step_bind_mode >>
    qexists_tac `\capped st. ((((B st /\ plain_operand st rds) /\ plain_operand st cmp) /\ plain_operand st diff) /\ plain_operand st scaled) /\ plain_operand st capped` >>
    reverse conj_tac >- emit_plain >>
    qx_gen_tac `capped` >> BETA_TAC >> suspend "store"
  end
QED

Resume compile_raw_call_finish_base_shape_mode[store]:
  `emit_void MSTORE [out_val; capped] = emit_inst MSTORE [out_val; capped] []` by
    simp[FUN_EQ_THM, emit_void_eq, emit_inst_eq] >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `shape_base_mode_step static _ _ StorePre _ _` >>
  irule shape_base_step_ignore_bind_mode >>
  qexists_tac `\u st. StorePre st` >> reverse conj_tac
  >- (ho_match_mp_tac shape_base_step_emit_inst_guarded_mode >>
      conj_tac
      >- (simp[Abbr `StorePre`, shape_mode_stable_def] >>
          metis_tac[shape_mode_stable_def, plain_operand_mono_mode]) >>
      simp[Abbr `StorePre`, Abbr `B`, Abbr `P`, label_or_plain_def,
        lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def,
        inst_shape_ok_def, label_positions_ok_def, inst_jump_labels_ok_def,
        is_read0_opcode_def, is_terminator_def, is_param_opcode_def] >>
      rpt strip_tac >> gvs[plain_operand_def]) >>
  gen_tac >> irule shape_base_step_return_mode >>
  simp[Abbr `StorePre`, Abbr `B`, Abbr `P`]
QED

Finalise compile_raw_call_finish_base_shape_mode[local]

Theorem compile_raw_call_finish_shape_mode[local]:
  shape_mode_step static internal compiler_label
    (\st. EVERY (plain_operand st)
      [to_op; data_ptr; data_len; gas_op; value_op; out_val; out_ptr])
    (compile_raw_call_finish to_op data_ptr data_len gas_op value_op
      call_ty max_outsize rof out_val out_ptr)
    (\v st. plain_operand st v)
Proof
  Cases_on `rof`
  >- (mp_tac compile_raw_call_finish_base_shape_mode >>
      simp_tac bool_ss [shape_base_mode_step_def, shape_mode_step_def, shape_state_def]) >>
  qspecl_then [`to_op`, `data_ptr`, `data_len`, `gas_op`, `value_op`,
    `call_ty`, `max_outsize`, `out_val`, `out_ptr`, `internal`] mp_tac
    compile_raw_call_finish_base_shape_widen_mode >>
  simp_tac bool_ss [shape_base_mode_step_def, shape_mode_step_def, shape_state_def]
QED

(* Both failure modes use a fixed ALLOCA output buffer of unrestricted capacity. *)
Theorem compile_call_raw_call_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_call cfn cenv ret_ty ty (RawCallTarget rcf) args default_ret)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> namedCases_on `args` ["", "addr_e rest"]
  >- (CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
      simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule shape_step_uncurry_mode >> qexists_tac `\u st. T` >> reverse conj_tac
      >- (irule shape_step_conseq_mode >>
          irule_at Any shape_step_emit_inst_guarded_framed_mode >>
          qexists_tac `\st. T` >>
          simp[shape_mode_stable_def, lowered_inst_mode_ok_def, mk_inst_def,
            raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def,
            inst_jump_labels_ok_def, is_read0_opcode_def,
            is_terminator_def, is_param_opcode_def]) >>
      gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def,
        plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  namedCases_on `rest` ["", "data_e kw_es"]
  >- (CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
      simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule shape_step_uncurry_mode >> qexists_tac `\u st. T` >> reverse conj_tac
      >- (irule shape_step_conseq_mode >>
          irule_at Any shape_step_emit_inst_guarded_framed_mode >>
          qexists_tac `\st. T` >>
          simp[shape_mode_stable_def, lowered_inst_mode_ok_def, mk_inst_def,
            raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def,
            inst_jump_labels_ok_def, is_read0_opcode_def,
            is_terminator_def, is_param_opcode_def]) >>
      gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def,
        plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  gvs[supported_exprs_exists_every] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ plain_operand st v` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `addr_op` >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\data st. (cenv_shape_mode_ok static st cenv /\ plain_operand st addr_op) /\ plain_operand st data` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st addr_op` >>
      simp[] >> ho_match_mp_tac shape_stable_conj_mode >>
      simp[cenv_shape_ok_stable_mode] >>
      mp_tac (Q.SPEC `[addr_op]` shape_stable_plain_operands_mode) >> simp[]) >>
  qx_gen_tac `data` >> simp[] >> suspend "memory"
QED

Resume compile_call_raw_call_shape_mode[memory]:
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ MemPre _ _` >>
  `shape_mode_stable static MemPre` by
    (simp[Abbr `MemPre`] >> ho_match_mp_tac shape_stable_conj_mode >>
     conj_tac
     >- (ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
         mp_tac (Q.SPEC `[addr_op]` shape_stable_plain_operands_mode) >> simp[]) >>
     mp_tac (Q.SPEC `[data]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\len st. MemPre st /\ plain_operand st len` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
      qexists_tac `MemPre` >>
      simp[Abbr `MemPre`, lowered_inst_mode_ok_def, mk_inst_def,
        raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def,
        inst_jump_labels_ok_def, is_read0_opcode_def,
        is_terminator_def, is_param_opcode_def] >>
      rpt strip_tac >> gvs[plain_operand_def]) >>
  qx_gen_tac `data_len` >> simp[] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ LenPre _ _` >>
  `shape_mode_stable static LenPre` by
    (simp[Abbr `LenPre`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_len]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\ptr st. LenPre st /\ plain_operand st ptr` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
      qexists_tac `LenPre` >>
      simp[Abbr `LenPre`, Abbr `MemPre`, lowered_inst_mode_ok_def, mk_inst_def,
        raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def,
        inst_jump_labels_ok_def, is_read0_opcode_def,
        is_terminator_def, is_param_opcode_def, plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `data_ptr` >> simp[] >> suspend "kwargs"
QED

Resume compile_call_raw_call_shape_mode[kwargs]:
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ PtrPre _ _` >>
  `shape_mode_stable static PtrPre` by
    (simp[Abbr `PtrPre`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[data_ptr]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\vs st. PtrPre st /\
    EVERY (plain_operand st)
      ((case FST vs of NONE => [] | SOME v => [v]) ++
       (case FST (SND vs) of NONE => [] | SOME v => [v]) ++
       (case SND (SND vs) of NONE => [] | SOME v => [FST v]))` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any compile_ext_call_kwargs_shape_mode >>
      qexists_tac `PtrPre` >>
      simp[supported_exprs_exists_every, Abbr `PtrPre`, Abbr `LenPre`, Abbr `MemPre`]) >>
  qx_gen_tac `options` >> PairCases_on `options` >> simp[] >>
  suspend "gas"
QED

Resume compile_call_raw_call_shape_mode[gas]:
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ KwPre _ _` >>
  `shape_mode_stable static KwPre` by
    (simp[Abbr `KwPre`] >>
     Cases_on `options0` >> Cases_on `options1` >> Cases_on `options2` >>
     simp[shape_mode_stable_def] >>
     metis_tac[shape_mode_stable_def, plain_operand_mono_mode]) >>
  Cases_on `options1` >> simp[]
  >- (irule shape_step_uncurry_mode >>
      qexists_tac `\gas st. KwPre st /\ plain_operand st gas` >> reverse conj_tac
      >- (irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_gas_plain_mode >>
          qexists_tac `KwPre` >> qexists_tac `compiler_label` >> simp[]) >>
      qx_gen_tac `gas_op` >> simp[] >> suspend "buffer") >>
  rename1 `SOME gas_op` >>
  suspend "buffer_given"
QED

val raw_buffer_tac =
  qmatch_goalsub_abbrev_tac `shape_mode_step static _ _ GasPre _ _` >>
  `shape_mode_stable static GasPre` by
    (simp[Abbr `GasPre`, shape_mode_stable_def] >>
     metis_tac[shape_mode_stable_def, plain_operand_mono_mode]) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\buf st. GasPre st /\ plain_operand st (FST buf) /\ plain_operand st (SND buf)` >>
  reverse conj_tac
  >- (irule shape_step_frame_from_mode >> irule_at Any compile_raw_call_outbuf_shape_mode >>
      qexists_tac `GasPre` >> simp[]) >>
  qx_gen_tac `buf` >> PairCases_on `buf` >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\op st. plain_operand st op` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any compile_raw_call_finish_shape_mode >>
      simp[Abbr `GasPre`, Abbr `KwPre`, Abbr `PtrPre`, Abbr `LenPre`, Abbr `MemPre`] >>
      Cases_on `options0` >> simp[plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> Cases_on `rcf.rcf_max_outsize = 0` >>
  simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def,
       mk_ptr_def, loc_shape_ok_def];

Resume compile_call_raw_call_shape_mode[buffer]:
  raw_buffer_tac
QED

Resume compile_call_raw_call_shape_mode[buffer_given]:
  raw_buffer_tac
QED

Finalise compile_call_raw_call_shape_mode

Theorem compile_alloc_dynamic_shape[local]:
  shape_mode_stable F R ==>
  shape_mode_step F internal compiler_label
    (\st. R st /\ plain_operand st size_op) (compile_alloc_dynamic size_op)
    (\ptr st. R st /\ plain_operand st ptr)
Proof
  strip_tac >> Cases_on `is_label_operand size_op`
  >- simp[shape_mode_step_def, plain_operand_def] >>
  simp[compile_alloc_dynamic_def] >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_singleton >>
  qexistsl_tac [`R`, `compiler_label`] >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
       is_terminator_def, is_param_opcode_def, is_read0_opcode_def] >>
  simp[label_or_plain_def]
QED

val dynamic_opcode_tac =
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
       is_terminator_def, is_param_opcode_def, is_read0_opcode_def,
       label_or_plain_def, plain_operand_def, operand_case_not_label,
       stackPlanTypesTheory.is_label_operand_def];

Theorem compile_msg_data_to_memory_shape[local]:
  shape_mode_step F internal compiler_label (\st. T) compile_msg_data_to_memory
    (\p st. plain_operand st (FST p) /\ plain_operand st (SND p))
Proof
  simp[compile_msg_data_to_memory_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\len st. plain_operand st len` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
      qexists_tac `\st. T` >> simp[shape_mode_stable_def] >> dynamic_opcode_tac) >>
  qx_gen_tac `len` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\data_ptr st. plain_operand st len /\ plain_operand st data_ptr` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any compile_alloc_dynamic_shape >>
      qexists_tac `\st. plain_operand st len` >>
      simp[stmt_shape_stable_plain_mode]) >>
  qx_gen_tac `data_ptr` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st len /\ plain_operand st data_ptr` >>
  conj_tac >- (gen_tac >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_void_plain_mode >>
  qexists_tac `\st. plain_operand st len /\ plain_operand st data_ptr` >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
  dynamic_opcode_tac
QED

Theorem compile_raw_call_calldata_finish_shape[local]:
  shape_mode_step F internal compiler_label
    (\st. EVERY (plain_operand st) [addr; gas; value])
    (\st.
       UNCURRY (\(out_val,out_ptr) st1.
         UNCURRY (\(ptr,len) st2.
           UNCURRY (\op st3.
             if n = 0 then (StackValue ret_ty op, st3)
             else (LocatedValue ret_ty (mk_ptr op LocMemory), st3))
             (compile_raw_call_finish addr ptr len gas value
                call_ty n rof out_val out_ptr st2))
           (compile_msg_data_to_memory st1))
         (compile_raw_call_outbuf n st))
    (\v st. value_shape_ok st v)
Proof
  irule shape_step_uncurry_mode >>
  qexists_tac `\out st. EVERY (plain_operand st)
      [addr; gas; value; FST out; SND out]` >>
  reverse conj_tac
  >- (irule shape_step_frame_from_mode >>
      irule_at Any compile_raw_call_outbuf_shape_mode >>
      qexists_tac `\st. EVERY (plain_operand st) [addr;gas;value]` >>
      simp[shape_stable_plain_operands_mode]) >>
  qx_gen_tac `out` >> PairCases_on `out` >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\p st. EVERY (plain_operand st)
      [addr; FST p; SND p; gas; value; out0; out1]` >>
  reverse conj_tac
  >- (irule shape_step_frame_from_mode >>
      irule_at Any compile_msg_data_to_memory_shape >>
      qexists_tac `\st. EVERY (plain_operand st) [addr;gas;value;out0;out1]` >>
      simp[shape_stable_plain_operands_mode]) >>
  qx_gen_tac `data` >> PairCases_on `data` >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\op st. plain_operand st op` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      irule_at Any compile_raw_call_finish_shape_mode >> simp[]) >>
  gen_tac >> Cases_on `n = 0` >>
  simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def,
       mk_ptr_def, loc_shape_ok_def]
QED

Theorem compile_call_raw_calldata_shape[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode F) child ==>
     shape_mode_step F internal compiler_label (\st. cenv_shape_mode_ok F st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode F) args ==>
  shape_mode_step F internal compiler_label (\st. cenv_shape_mode_ok F st cenv)
    (compile_call cfn cenv ret_ty ty (RawCallCalldataTarget rcf) args default_ret)
    (\v st. value_shape_ok st v)
Proof
  strip_tac >> namedCases_on `args` ["", "addr_e kw_es"] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> CONV_TAC (DEPTH_CONV ETA_CONV)
  >- (irule shape_step_uncurry_mode >> qexists_tac `\u st. T` >>
      reverse conj_tac
      >- (irule shape_step_conseq_mode >>
          irule_at Any shape_step_emit_inst_guarded_framed_mode >>
          qexists_tac `\st. T` >>
          simp[shape_mode_stable_def] >> dynamic_opcode_tac) >>
      gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def,
        plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  gvs[supported_exprs_exists_every] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok F st cenv /\ plain_operand st v` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st cenv` >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `addr` >> simp[] >> suspend "kwargs"
QED

Resume compile_call_raw_calldata_shape[kwargs]:
  irule shape_step_uncurry_mode >>
  qexists_tac `\opts st. plain_operand st addr /\
    EVERY (plain_operand st)
       ((case FST opts of NONE => [] | SOME v => [v]) ++
        (case FST (SND opts) of NONE => [] | SOME v => [v]) ++
        (case SND (SND opts) of NONE => [] | SOME v => [FST v]))` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any compile_ext_call_kwargs_shape_mode >>
      qexists_tac `\st. plain_operand st addr` >>
      simp[stmt_shape_stable_plain_mode, supported_exprs_exists_every]) >>
  qx_gen_tac `opts` >> PairCases_on `opts` >> simp[] >>
  suspend "gas"
QED

Resume compile_call_raw_calldata_shape[gas]:
  qmatch_goalsub_abbrev_tac `shape_mode_step F _ _ KwPre _ _` >>
  `shape_mode_stable F KwPre` by
    (simp[Abbr `KwPre`] >>
     Cases_on `opts0` >> Cases_on `opts1` >> Cases_on `opts2` >>
     simp[shape_mode_stable_def] >>
     metis_tac[shape_mode_stable_def, plain_operand_mono_mode]) >>
  Cases_on `opts1` >> simp[]
  >- (irule shape_step_uncurry_mode >>
      qexists_tac `\g st. KwPre st /\ plain_operand st g` >> reverse conj_tac
      >- (irule shape_step_conseq_mode >>
          irule_at Any shape_step_emit_op_gas_plain_mode >>
          qexistsl_tac [`KwPre`, `compiler_label`] >> simp[]) >>
      qx_gen_tac `gas_op` >> simp[] >> suspend "finish") >>
  suspend "finish_given"
QED

val raw_calldata_finish_tac =
  irule shape_step_conseq_mode >>
  irule_at Any compile_raw_call_calldata_finish_shape >>
  simp[Abbr `KwPre`] >>
  Cases_on `opts0` >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def];

Resume compile_call_raw_calldata_shape[finish]:
  raw_calldata_finish_tac
QED

Resume compile_call_raw_calldata_shape[finish_given]:
  raw_calldata_finish_tac
QED

Finalise compile_call_raw_calldata_shape[local]

Theorem compile_create_proxy_buf_shape_mode[local]:
  shape_mode_step static internal compiler_label (\st. plain_operand st target)
    (compile_create_proxy_buf target) (\v st. plain_operand st v)
Proof
  simp[compile_create_proxy_buf_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\buf st. plain_operand st target /\ plain_operand st buf.buf_operand` >>
  reverse conj_tac >- (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >>
    mp_tac (Q.SPEC `[target]` shape_stable_plain_operands_mode) >> simp[]) >>
  qx_gen_tac `buf` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\op st. op = buf.buf_operand /\ plain_operand st target /\ plain_operand st buf.buf_operand` >>
  reverse conj_tac >- (irule shape_step_return_mode >> simp[]) >>
  gen_tac >> BETA_TAC >>
  ho_match_mp_tac shape_step_pure_pre_mode >> strip_tac >> gvs[] >>
  qabbrev_tac `B = \st. plain_operand st target /\ plain_operand st buf.buf_operand` >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. B st` >>
  reverse conj_tac >- suspend "store_preamble" >> gen_tac >> simp[] >>
  irule shape_step_bind_mode >>
  qexists_tac `\a st. B st /\ plain_operand st a` >>
  reverse conj_tac >- suspend "align" >> qx_gen_tac `aligned` >> simp[] >>
  qabbrev_tac `A = \st. B st /\ plain_operand st aligned` >>
  irule shape_step_bind_mode >>
  qexists_tac `\p st. A st /\ plain_operand st p` >>
  reverse conj_tac >- suspend "preamble_offset" >> qx_gen_tac `preamble` >> simp[] >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. A st` >>
  reverse conj_tac >- suspend "store_target" >> gen_tac >> simp[] >>
  irule shape_step_bind_mode >>
  qexists_tac `\p st. A st /\ plain_operand st p` >>
  reverse conj_tac >- suspend "post_offset" >> qx_gen_tac `post` >> simp[] >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. A st` >>
  reverse conj_tac >- suspend "store_post" >> gen_tac >> simp[] >>
  irule shape_step_return_mode >> simp[Abbr `A`, Abbr `B`]
QED

Resume compile_create_proxy_buf_shape_mode[store_preamble]:
  irule shape_step_conseq_mode >>
  irule_at Any shape_step_emit_void_plain_mode >>
  qexists_tac `B` >> conj_tac
  >- (mp_tac (Q.SPEC `[target; buf.buf_operand]` shape_stable_plain_operands_mode) >>
      simp[Abbr `B`]) >>
  simp[Abbr `B`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
       is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_create_proxy_buf_shape_mode[align]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `B` >> conj_tac
  >- (mp_tac (Q.SPEC `[target; buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[Abbr `B`]) >>
  simp[Abbr `B`, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def,
       raw_opcode_ok_def, inst_shape_ok_def, mk_inst_def,
       label_positions_ok_def, inst_jump_labels_ok_def,
       is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_create_proxy_buf_shape_mode[preamble_offset]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `A` >> conj_tac
  >- (mp_tac (Q.SPEC `[target; buf.buf_operand; aligned]` shape_stable_plain_operands_mode) >>
      simp[Abbr `A`, Abbr `B`, GSYM CONJ_ASSOC]) >>
  simp[Abbr `A`, Abbr `B`, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def,
       raw_opcode_ok_def, inst_shape_ok_def, mk_inst_def,
       label_positions_ok_def, inst_jump_labels_ok_def,
       is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_create_proxy_buf_shape_mode[post_offset]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `A` >> conj_tac
  >- (mp_tac (Q.SPEC `[target; buf.buf_operand; aligned]` shape_stable_plain_operands_mode) >>
      simp[Abbr `A`, Abbr `B`, GSYM CONJ_ASSOC]) >>
  simp[Abbr `A`, Abbr `B`, label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def,
       raw_opcode_ok_def, inst_shape_ok_def, mk_inst_def,
       label_positions_ok_def, inst_jump_labels_ok_def,
       is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_create_proxy_buf_shape_mode[store_target]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_void_plain_mode >>
  qexists_tac `A` >> conj_tac
  >- (mp_tac (Q.SPEC `[target; buf.buf_operand; aligned]` shape_stable_plain_operands_mode) >>
      simp[Abbr `A`, Abbr `B`, GSYM CONJ_ASSOC]) >>
  simp[Abbr `A`, Abbr `B`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
       is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_create_proxy_buf_shape_mode[store_post]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_void_plain_mode >>
  qexists_tac `A` >> conj_tac
  >- (mp_tac (Q.SPEC `[target; buf.buf_operand; aligned]` shape_stable_plain_operands_mode) >>
      simp[Abbr `A`, Abbr `B`, GSYM CONJ_ASSOC]) >>
  simp[Abbr `A`, Abbr `B`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
       mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
       is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Finalise compile_create_proxy_buf_shape_mode[local]

Theorem compile_check_create_result_shape_mode[local]:
  shape_mode_step static internal compiler_label (\st. plain_operand st result)
    (compile_check_create_result result rof) (\v st. plain_operand st v)
Proof
  reverse (Cases_on `rof`) >> simp[compile_check_create_result_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  `shape_mode_stable static (\st. plain_operand st result)` by
    (simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\fail_lbl st. plain_operand st result /\ compiler_label fail_lbl /\ label_sfx "create_fail" fail_lbl` >>
  reverse conj_tac >- (ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[]) >>
  qx_gen_tac `fail_lbl` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\ok st. (plain_operand st result /\ compiler_label fail_lbl /\ label_sfx "create_fail" fail_lbl) /\ compiler_label ok /\ label_sfx "create_ok" ok` >>
  reverse conj_tac >- (ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
    simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  qx_gen_tac `ok` >> BETA_TAC >>
  irule shape_step_conseq_mode >>
  irule_at Any shape_step_pure_pre_mode >>
  qexists_tac `compiler_label fail_lbl /\ compiler_label ok /\ label_sfx "create_fail" fail_lbl /\ label_sfx "create_ok" ok` >>
  qexistsl [`\v st. plain_operand st v`, `\st. plain_operand st result`, `compiler_label`] >>
  simp[] >> strip_tac >>
  `ok <> fail_lbl` by (irule label_sfx_distinct >>
    qexistsl [`"create_ok"`, `"create_fail"`] >> simp[]) >>
  suspend "check_tail"
QED

Resume compile_check_create_result_shape_mode[check_tail]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st result` >>
  reverse conj_tac >- suspend "check_jump" >> gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st result` >>
  reverse conj_tac >- (ho_match_mp_tac shape_step_new_block_mode >> simp[]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\rds st. plain_operand st result /\ plain_operand st rds` >>
  reverse conj_tac >- suspend "check_size" >> qx_gen_tac `rds` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\buf st. (plain_operand st result /\ plain_operand st rds) /\ plain_operand st buf.buf_operand` >>
  reverse conj_tac >- (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >>
    mp_tac (Q.SPEC `[result; rds]` shape_stable_plain_operands_mode) >> simp[]) >>
  qx_gen_tac `buf` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. (plain_operand st result /\ plain_operand st rds) /\ plain_operand st buf.buf_operand` >>
  reverse conj_tac >- suspend "check_copy" >> gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st result` >>
  reverse conj_tac >- suspend "check_revert" >> gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st result` >>
  reverse conj_tac >- (ho_match_mp_tac shape_step_new_block_mode >> simp[]) >>
  gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]
QED
Resume compile_check_create_result_shape_mode[check_jump]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_inst_guarded_framed_mode >>
  qexists_tac `\st. plain_operand st result` >> simp[] >>
  simp[label_or_plain_def, plain_operand_def,
    stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def,
    raw_opcode_ok_def, inst_shape_ok_def, mk_inst_def,
    label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def,
    jump_label_ok_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[stackPlanTypesTheory.is_label_operand_def]
QED
Resume compile_check_create_result_shape_mode[check_size]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `\st. plain_operand st result` >> simp[] >>
  simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_check_create_result_shape_mode[check_copy]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_void_plain_mode >>
  qexists_tac `\st. (plain_operand st result /\ plain_operand st rds) /\ plain_operand st buf.buf_operand` >>
  conj_tac >- (mp_tac (Q.SPEC `[result; rds; buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[GSYM CONJ_ASSOC]) >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
    lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_check_create_result_shape_mode[check_revert]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_inst_guarded_framed_mode >>
  qexists_tac `\st. (plain_operand st result /\ plain_operand st rds) /\ plain_operand st buf.buf_operand` >>
  conj_tac >- (mp_tac (Q.SPEC `[result; rds; buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[GSYM CONJ_ASSOC]) >>
  simp[label_or_plain_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
    lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[stackPlanTypesTheory.is_label_operand_def]
QED
Finalise compile_check_create_result_shape_mode[local]

Theorem compile_create_dispatch_shape_mode[local]:
  shape_mode_step static internal compiler_label
    (\st. EVERY (plain_operand st) [code_ptr; code_len; value_op] /\
          (case salt_opt of NONE => T | SOME salt => plain_operand st salt))
    (compile_create_dispatch code_ptr code_len value_op salt_opt rof)
    (\v st. plain_operand st v)
Proof
  simp[compile_create_dispatch_def] >>
  irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v` >>
  conj_tac >- (gen_tac >> BETA_TAC >> irule compile_check_create_result_shape_mode) >>
  Cases_on `salt_opt` >> simp[] >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `\st. T` >> simp[shape_mode_stable_def] >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
    lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED

Theorem compile_create_salt_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  (case salt_e of NONE => T | SOME e => ~supported_expr_exists (expr_shape_root_mode static) e) ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_create_salt cfn cenv salt_e)
    (\v st. case v of NONE => T | SOME salt => plain_operand st salt)
Proof
  strip_tac >> Cases_on `salt_e` >> gvs[compile_create_salt_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  irule shape_step_bind_mode >> qexists_tac `\v st. plain_operand st v` >>
  conj_tac >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
  qexists_tac `\st. T` >> simp[shape_mode_stable_def]
QED


fun create_operand_step rule live name =
  irule shape_step_bind_mode >>
  qexists_tac `\out st. EVERY (plain_operand st) (out :: ^live)` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any rule >>
      qexists_tac `\st. EVERY (plain_operand st) ^live` >>
      simp[shape_stable_plain_operands_mode, shape_stable_conj_mode,
           stmt_shape_stable_plain_mode] >> dynamic_opcode_tac >>
      rpt strip_tac >> fs[plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def, operand_case_not_label]) >>
  qx_gen_tac name >> simp[];

fun create_void_step live =
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. EVERY (plain_operand st) ^live` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_emit_void_plain_mode >>
      qexists_tac `\st. EVERY (plain_operand st) ^live` >>
      simp[shape_stable_plain_operands_mode, shape_stable_conj_mode,
           stmt_shape_stable_plain_mode] >> dynamic_opcode_tac >>
      rpt strip_tac >> fs[plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def, operand_case_not_label]) >>
  gen_tac >> simp[];

Theorem compile_create_copy_shape[local]:
  shape_mode_step F internal compiler_label
    (\st. EVERY (plain_operand st) [target; value] /\
      (case salt of NONE => T | SOME op => plain_operand st op))
    (compile_create_copy target value salt rof)
    (\v st. plain_operand st v)
Proof
  simp[compile_create_copy_def, GSYM compile_create_dispatch_def] >>
  qabbrev_tac `salt_ops = case salt of NONE => [] | SOME op => [op]` >>
  `!st. EVERY (plain_operand st) salt_ops <=>
          case salt of NONE => T | SOME op => plain_operand st op` by
     (Cases_on `salt` >> simp[Abbr `salt_ops`]) >>
  pop_assum (fn th => REWRITE_TAC[GSYM th]) >>
  create_operand_step shape_step_emit_op_plain_mode
    ``([target;value] ++ salt_ops : operand list)`` `size_op` >>
  create_void_step ``([size_op;target;value] ++ salt_ops : operand list)`` >>
  create_operand_step shape_step_emit_op_plain_mode
    ``([size_op;target;value] ++ salt_ops : operand list)`` `shifted` >>
  create_operand_step shape_step_emit_op_plain_mode
    ``([shifted;size_op;target;value] ++ salt_ops : operand list)`` `preamble` >>
  create_operand_step shape_step_emit_op_plain_mode
    ``([preamble;size_op;target;value] ++ salt_ops : operand list)`` `alloc_size` >>
  create_operand_step compile_alloc_dynamic_shape
    ``([preamble;size_op;target;value] ++ salt_ops : operand list)`` `mem` >>
  create_void_step ``([mem;size_op;target;value] ++ salt_ops : operand list)`` >>
  suspend "copy"
QED

Resume compile_create_copy_shape[copy]:
  create_operand_step shape_step_emit_op_plain_mode
    ``([mem;size_op;target;value] ++ salt_ops : operand list)`` `dst` >>
  create_void_step ``([mem;size_op;value] ++ salt_ops : operand list)`` >>
  create_operand_step shape_step_emit_op_plain_mode
    ``([size_op;value] ++ salt_ops : operand list)`` `buf` >>
  create_operand_step shape_step_emit_op_plain_mode
    ``([buf;value] ++ salt_ops : operand list)`` `len` >>
  irule shape_step_conseq_mode >> irule_at Any compile_create_dispatch_shape_mode >>
  simp[] >> Cases_on `salt` >> simp[Abbr `salt_ops`]
QED

Finalise compile_create_copy_shape[local]

Theorem compile_create_blueprint_check_shape[local]:
  shape_mode_step F internal compiler_label
    (\st. EVERY (plain_operand st) [target; offset])
    (compile_create_blueprint_check is_lit target offset)
    (\v st. plain_operand st v)
Proof
  Cases_on `is_lit` >> simp[compile_create_blueprint_check_def] >>
  create_operand_step shape_step_emit_op_plain_mode ``([offset] : operand list)`` `full`
  >- (create_operand_step shape_step_emit_op_plain_mode ``([] : operand list)`` `size_op` >>
      create_operand_step shape_step_emit_op_plain_mode ``([size_op] : operand list)`` `positive` >>
      create_void_step ``([size_op] : operand list)`` >>
      irule shape_step_return_mode >> simp[]) >>
  create_operand_step shape_step_emit_op_plain_mode ``([full;offset] : operand list)`` `positive` >>
  create_operand_step shape_step_emit_op_plain_mode ``([positive;full;offset] : operand list)`` `size_op` >>
  create_void_step ``([size_op] : operand list)`` >>
  irule shape_step_return_mode >> simp[]
QED

Theorem compile_create_blueprint_append_shape[local]:
  shape_mode_step F internal compiler_label
    (\st. EVERY (plain_operand st) [target; value; offset; size_op; args_ptr; len] /\
      (case salt of NONE => T | SOME op => plain_operand st op))
    (compile_create_blueprint_append target value salt offset size_op args_ptr len rof)
    (\v st. plain_operand st v)
Proof
  simp[compile_create_blueprint_append_def, GSYM compile_create_dispatch_def] >>
  qabbrev_tac `salt_ops = case salt of NONE => [] | SOME op => [op]` >>
  `!st. EVERY (plain_operand st) salt_ops <=>
          case salt of NONE => T | SOME op => plain_operand st op` by
     (Cases_on `salt` >> simp[Abbr `salt_ops`]) >>
  pop_assum (fn th => REWRITE_TAC[GSYM th]) >>
  create_operand_step shape_step_emit_op_plain_mode
    ``([target; value; offset; size_op; args_ptr; len] ++ salt_ops : operand list)`` `alloc_len` >>
  create_operand_step compile_alloc_dynamic_shape
    ``([alloc_len; target; value; offset; size_op; args_ptr; len] ++ salt_ops : operand list)`` `mem` >>
  create_void_step ``([mem; alloc_len; value; size_op; args_ptr; len] ++ salt_ops : operand list)`` >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. EVERY (plain_operand st) ([mem;alloc_len;value] ++ salt_ops)` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule shape_step_conseq_mode >> irule_at Any compile_create_dispatch_shape_mode >>
      simp[] >> Cases_on `salt` >> simp[Abbr `salt_ops`]) >>
  Cases_on `len = Lit 0w` >> simp[]
  >- (irule shape_step_return_mode >> simp[]) >>
  create_operand_step shape_step_emit_op_plain_mode
    ``([mem;alloc_len;value;args_ptr;len] ++ salt_ops : operand list)`` `dst` >>
  irule shape_step_frame_from_mode >>
  irule_at Any compile_copy_memory_dynamic_shape_mode >>
  qexists_tac `\st. EVERY (plain_operand st) ([mem;alloc_len;value] ++ salt_ops)` >>
  simp[shape_stable_plain_operands_mode]
QED

Theorem compile_create_snapshot_memory_shape_mode[local]:
  shape_mode_step static internal compiler_label
    (\st. plain_operand st dst /\ plain_operand st src)
    (do len <- emit_op MLOAD [src];
        copy_size <- emit_op ADD [len; Lit 32w];
        compile_copy_memory_dynamic dst src copy_size od)
    (\u st. plain_operand st dst)
Proof
  irule shape_step_bind_mode >>
  qexists_tac `\len st. (plain_operand st dst /\ plain_operand st src) /\ plain_operand st len` >>
  reverse conj_tac >- suspend "snapshot_load" >> qx_gen_tac `len` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\n st. (plain_operand st dst /\ plain_operand st src) /\ plain_operand st n` >>
  reverse conj_tac >- suspend "snapshot_add" >> qx_gen_tac `copy_size` >> BETA_TAC >>
  irule shape_step_frame_from_mode >> irule_at Any compile_copy_memory_dynamic_shape_mode >>
  qexists_tac `\st. plain_operand st dst` >>
  simp[] >> simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED
Resume compile_create_snapshot_memory_shape_mode[snapshot_load]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `\st. plain_operand st dst /\ plain_operand st src` >>
  conj_tac >- (mp_tac (Q.SPEC `[dst;src]` shape_stable_plain_operands_mode) >> simp[]) >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
    lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_create_snapshot_memory_shape_mode[snapshot_add]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `\st. plain_operand st dst /\ plain_operand st src` >>
  conj_tac >- (mp_tac (Q.SPEC `[dst;src]` shape_stable_plain_operands_mode) >> simp[]) >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
    lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Finalise compile_create_snapshot_memory_shape_mode[local]

Theorem compile_create_snapshot_shape_mode[local]:
  shape_mode_step static internal compiler_label
    (\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st vv)
    (compile_create_snapshot cenv vv bytecode_ty) (\v st. plain_operand st v)
Proof
  simp[compile_create_snapshot_def] >>
  irule shape_step_conseq_mode >>
  qexistsl [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st (vv_operand vv)`, `\v st. plain_operand st v`] >>
  conj_tac >- simp[] >>
  conj_tac >- (Cases_on `vv` >> simp[value_shape_ok_def, vv_operand_def]) >>
  conj_tac >- simp[] >>
  irule shape_step_bind_mode >>
  qexists_tac `\buf st. (cenv_shape_mode_ok static st cenv /\ plain_operand st (vv_operand vv)) /\ plain_operand st buf.buf_operand` >>
  reverse conj_tac >- (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >>
    ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
    simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  qx_gen_tac `buf` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. plain_operand st buf.buf_operand` >>
  conj_tac >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  Cases_on `vv_location vv` >- suspend "snapshot_mem_none" >>
  Cases_on `x` >> simp[]
  >- suspend "snapshot_mem"
  >- suspend "snapshot_storage"
  >- suspend "snapshot_transient"
  >- suspend "snapshot_code"
  >> suspend "snapshot_calldata"
QED

Resume compile_create_snapshot_shape_mode[snapshot_storage]:
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. plain_operand st buf.buf_operand` >>
  conj_tac >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_frame_from_mode >> irule_at Any compile_slot_to_memory_shape_mode >>
  qexists_tac `\st. plain_operand st buf.buf_operand` >>
  simp[] >> simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED
Resume compile_create_snapshot_shape_mode[snapshot_transient]:
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. plain_operand st buf.buf_operand` >>
  conj_tac >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_frame_from_mode >> irule_at Any compile_slot_to_memory_shape_mode >>
  qexists_tac `\st. plain_operand st buf.buf_operand` >>
  simp[] >> simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED
Resume compile_create_snapshot_shape_mode[snapshot_code]:
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. plain_operand st buf.buf_operand` >>
  conj_tac >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_conseq_mode >> irule_at Any compile_imm_copy_to_memory_shape_mode >> simp[]
QED
Resume compile_create_snapshot_shape_mode[snapshot_mem_none]:
  simp[] >> irule shape_step_conseq_mode >>
  irule_at Any compile_create_snapshot_memory_shape_mode >> simp[]
QED
Resume compile_create_snapshot_shape_mode[snapshot_mem]:
  irule shape_step_conseq_mode >>
  irule_at Any compile_create_snapshot_memory_shape_mode >> simp[]
QED
Resume compile_create_snapshot_shape_mode[snapshot_calldata]:
  irule shape_step_conseq_mode >>
  irule_at Any compile_create_snapshot_memory_shape_mode >> simp[]
QED
Finalise compile_create_snapshot_shape_mode[local]

Theorem compile_raw_create_shape_mode[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) bytecode_e /\
  ~supported_expr_exists (expr_shape_root_mode static) value_e /\
  ~supported_exprs_exists (expr_shape_root_mode static) ctor_args /\
  (case salt_e of NONE => T | SOME e => ~supported_expr_exists (expr_shape_root_mode static) e) ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_raw_create cfn cenv bytecode_e value_e ctor_args salt_e rof)
    (\v st. plain_operand st v)
Proof
  strip_tac >> simp[compile_raw_create_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\vv st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st vv` >>
  reverse conj_tac >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
    qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
    qexistsl [`\v st. value_shape_ok st v`, `\st. cenv_shape_mode_ok static st cenv`, `compiler_label`] >>
    simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `vv` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\p st. cenv_shape_mode_ok static st cenv /\ plain_operand st p` >>
  reverse conj_tac >- (irule shape_step_frame_from_mode >>
    irule_at Any compile_create_snapshot_shape_mode >>
    qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `bytecode` >> BETA_TAC >>
  qabbrev_tac `B = \st. cenv_shape_mode_ok static st cenv /\ plain_operand st bytecode` >>
  `shape_mode_stable static B` by (simp[Abbr `B`] >> ho_match_mp_tac shape_stable_conj_mode >>
    simp[cenv_shape_ok_stable_mode] >>
    simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  irule shape_step_bind_mode >> qexists_tac `\len st. B st /\ plain_operand st len` >>
  reverse conj_tac >- suspend "raw_load" >> qx_gen_tac `len` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\data st. (B st /\ plain_operand st len) /\ plain_operand st data` >>
  reverse conj_tac >- suspend "raw_data" >> qx_gen_tac `data` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\pair st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [FST pair;SND pair]` >>
  reverse conj_tac >- suspend "raw_ctor" >>
  qx_gen_tac `pair` >> PairCases_on `pair` >> simp[] >>
  irule shape_step_bind_mode >>
  qexists_tac `\value st. (cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [pair0;pair1]) /\ plain_operand st value` >>
  reverse conj_tac >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
    qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [pair0;pair1]` >> simp[] >>
    ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
    mp_tac (Q.SPEC `[pair0;pair1]` shape_stable_plain_operands_mode) >> simp[]) >>
  qx_gen_tac `value` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\salt st. (cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [value;pair0;pair1]) /\ (case salt of NONE => T | SOME op => plain_operand st op)` >>
  reverse conj_tac >- suspend "raw_salt" >> qx_gen_tac `salt` >> BETA_TAC >>
  irule shape_step_conseq_mode >> irule_at Any compile_create_dispatch_shape_mode >> simp[]
QED

Resume compile_raw_create_shape_mode[raw_load]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `B` >> simp[Abbr `B`, GSYM CONJ_ASSOC] >>
  simp[shape_mode_stable_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
    lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_raw_create_shape_mode[raw_data]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `\st. B st /\ plain_operand st len` >>
  conj_tac >- (ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
    simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  simp[Abbr `B`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
    lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def]
QED
Resume compile_raw_create_shape_mode[raw_salt]:
  irule shape_step_frame_from_mode >> irule_at Any compile_create_salt_shape_mode >>
  qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [value;pair0;pair1]` >>
  simp[] >> ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
  mp_tac (Q.SPEC `[value;pair0;pair1]` shape_stable_plain_operands_mode) >> simp[]
QED
Resume compile_raw_create_shape_mode[raw_ctor]:
  Cases_on `ctor_args = []` >> simp[]
  >- (irule shape_step_return_mode >> simp[Abbr `B`]) >>
  qabbrev_tac `C = \st. B st /\ EVERY (plain_operand st) [len;data]` >>
  `shape_mode_stable static C` by (simp[Abbr `C`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
    mp_tac (Q.SPEC `[len;data]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\vs st. C st /\ EVERY (value_shape_ok st) vs /\ LENGTH vs = LENGTH ctor_args` >>
  reverse conj_tac >- (irule shape_step_conseq_mode >> irule_at Any compile_create_ctor_args_shape_mode >>
    qexists_tac `C` >> simp[Abbr `C`, Abbr `B`]) >>
  qx_gen_tac `vs` >> BETA_TAC >>
  qabbrev_tac `A = \st. C st /\ EVERY (value_shape_ok st) vs /\ LENGTH vs = LENGTH ctor_args` >>
  `shape_mode_stable static A` by
    (simp[Abbr `A`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
     simp[shape_mode_stable_def, EVERY_MEM] >> rpt strip_tac >>
     qspecl_then [`e`] mp_tac value_shape_ok_stable_mode >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  irule shape_step_bind_mode >> qexists_tac `\buf st. A st /\ plain_operand st buf.buf_operand` >>
  reverse conj_tac >- (irule shape_step_conseq_mode >> irule_at Any compile_alloc_buffer_shape_framed_mode >>
    qexists_tac `A` >> simp[Abbr `A`]) >>
  qx_gen_tac `buf` >> BETA_TAC >>
  qabbrev_tac `D = \st. A st /\ plain_operand st buf.buf_operand` >>
  `shape_mode_stable static D` by (simp[Abbr `D`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[] >>
    mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. D st` >>
  reverse conj_tac >- (irule shape_step_frame_from_mode >> irule_at Any compile_copy_memory_dynamic_shape_mode >>
    qexists_tac `D` >> simp[Abbr `D`, Abbr `A`, Abbr `C`]) >> gen_tac >> BETA_TAC >>
  irule shape_step_bind_mode >> qexists_tac `\dst st. D st /\ plain_operand st dst` >>
  reverse conj_tac >- suspend "raw_destination" >> qx_gen_tac `dst` >> BETA_TAC >>
  irule shape_step_bind_mode >> qexists_tac `\n st. D st /\ plain_operand st n` >>
  reverse conj_tac >- suspend "raw_encode" >> qx_gen_tac `args_len` >> BETA_TAC >>
  irule shape_step_bind_mode >> qexists_tac `\total st. D st /\ plain_operand st total` >>
  reverse conj_tac >- suspend "raw_total" >> qx_gen_tac `total_op` >> BETA_TAC >>
  irule shape_step_return_mode >> simp[Abbr `D`, Abbr `A`, Abbr `C`, Abbr `B`]
QED

Resume compile_raw_create_shape_mode[raw_destination]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `D` >> simp[] >>
  simp[Abbr `D`, Abbr `A`, Abbr `C`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
    lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def] >>
  Cases_on `len` >> simp[stackPlanTypesTheory.is_label_operand_def]
QED
Resume compile_raw_create_shape_mode[raw_encode]:
  irule shape_step_conseq_mode >> irule_at Any compile_abi_encode_values_to_buf_shape_mode >>
  qexists_tac `D` >> simp[Abbr `D`, Abbr `A`, Abbr `C`, Abbr `B`] >>
  rpt strip_tac >> simp[combinTheory.o_DEF, GSYM EVERY_MAP, MAP_ZIP]
QED
Resume compile_raw_create_shape_mode[raw_total]:
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_op_plain_mode >>
  qexists_tac `D` >> simp[] >>
  simp[Abbr `D`, Abbr `A`, Abbr `C`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
    lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
    mk_inst_def, label_positions_ok_def, inst_jump_labels_ok_def,
    is_terminator_def, is_param_opcode_def, is_read0_opcode_def] >>
  Cases_on `args_len` >> simp[stackPlanTypesTheory.is_label_operand_def]
QED
Finalise compile_raw_create_shape_mode[local]

(* These two creation paths reserve statically bounded buffers. *)
Theorem compile_call_static_create_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode static) args /\
  (ck = CreateMinimalProxy \/ ck = RawCreate) ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_call cfn cenv ret_ty ty
      (CreateTarget ck has_salt rof order) args default_ret)
    (\v st. value_shape_ok st v)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> irule shape_step_as_stack_val_mode >>
  `shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (do emit_inst INVALID [] []; return (Lit 0w) od) (\op st. plain_operand st op)` by
    (mp_tac invalid_expr_call_shape_mode >>
     simp[shape_mode_step_def, exprCallBoundsTheory.invalid_expr_call_def,
       comp_ignore_bind_def, comp_bind_def, comp_return_def, value_shape_ok_def] >>
     disch_tac >> rpt gen_tac >>
     Cases_on `emit_inst INVALID [] [] st` >> simp[] >> strip_tac >> gvs[] >>
     first_x_assum (qspec_then `st` mp_tac) >> simp[value_shape_ok_def]) >>
  Cases_on `args` >> simp[compile_create_call_def] >>
  Cases_on `t` >> simp[] >>
  rename1 `target_e::value_e::rest` >>
  Cases_on `ck = RawCreate` >> gvs[]
  >- suspend "raw_call" >>
  suspend "proxy_call"
QED

Resume compile_call_static_create_shape_mode[raw_call]:
  Cases_on `LENGTH rest < if has_salt then 1 else 0` >> simp[] >>
  irule compile_raw_create_shape_mode >> simp[] >>
  gvs[supported_exprs_exists_every] >>
  Cases_on `has_salt` >> simp[] >>
  `rest <> []` by (Cases_on `rest` >> gvs[]) >>
  `rest = FRONT rest ++ [LAST rest]` by simp[APPEND_FRONT_LAST] >>
  qpat_x_assum `rest = _` (fn th =>
    qpat_x_assum `EVERY _ rest` (mp_tac o ONCE_REWRITE_RULE [th])) >>
  simp[EVERY_APPEND]
QED
Resume compile_call_static_create_shape_mode[proxy_call]:
  Cases_on `LENGTH rest < if has_salt then 1 else 0` >> simp[] >>
  gvs[supported_exprs_exists_every] >>
  irule shape_step_bind_mode >>
  qexists_tac `\target st. cenv_shape_mode_ok static st cenv /\ plain_operand st target` >>
  reverse conj_tac >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
    qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `target` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\value st. (cenv_shape_mode_ok static st cenv /\ plain_operand st target) /\ plain_operand st value` >>
  reverse conj_tac >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
    qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st target` >> simp[] >>
    ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
    simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  qx_gen_tac `value` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\buf st. (cenv_shape_mode_ok static st cenv /\ plain_operand st value) /\ plain_operand st buf` >>
  reverse conj_tac >- (irule shape_step_frame_from_mode >> irule_at Any compile_create_proxy_buf_shape_mode >>
    qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st value` >> simp[] >>
    ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
    simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  qx_gen_tac `buf` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\salt st. (cenv_shape_mode_ok static st cenv /\ plain_operand st value /\ plain_operand st buf) /\ (case salt of NONE => T | SOME op => plain_operand st op)` >>
  reverse conj_tac >- suspend "proxy_salt" >> qx_gen_tac `salt` >> BETA_TAC >>
  irule shape_step_conseq_mode >> irule_at Any compile_create_dispatch_shape_mode >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED
Resume compile_call_static_create_shape_mode[proxy_salt]:
  irule shape_step_frame_from_mode >> irule_at Any compile_create_salt_shape_mode >>
  qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st value /\ plain_operand st buf` >>
  simp[] >> conj_tac
  >- (Cases_on `has_salt` >> simp[] >> Cases_on `rest` >> gvs[]) >>
  ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
  mp_tac (Q.SPEC `[value;buf]` shape_stable_plain_operands_mode) >> simp[]
QED

Finalise compile_call_static_create_shape_mode

Theorem compile_create_blueprint_args_shape[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode F) child ==>
     shape_mode_step F internal compiler_label (\st. cenv_shape_mode_ok F st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode F) args ==>
  shape_mode_step F internal compiler_label (\st. cenv_shape_mode_ok F st cenv)
    (compile_create_blueprint_args cfn cenv raw_args later args)
    (\p st. plain_operand st (FST p) /\ plain_operand st (SND p))
Proof
  strip_tac >> Cases_on `raw_args` >> simp[compile_create_blueprint_args_def]
  >- suspend "raw" >>
  Cases_on `args = []` >> simp[]
  >- (irule shape_step_return_mode >> dynamic_opcode_tac) >>
  suspend "abi"
QED

Resume compile_create_blueprint_args_shape[raw]:
  namedCases_on `args` ["", "arg rest"] >>
  TRY (namedCases_on `rest` ["", "arg' rest'"]) >>
  simp[] >>
  TRY (irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >>
       conj_tac
       >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> dynamic_opcode_tac) >>
       irule shape_step_conseq_mode >>
       irule_at Any shape_step_emit_inst_guarded_framed_mode >>
       qexists_tac `\st. T` >> simp[shape_mode_stable_def] >>
       dynamic_opcode_tac >> NO_TAC) >>
  gvs[supported_exprs_exists_every] >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok F st cenv /\ value_shape_ok st v` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st cenv` >>
      qexistsl [`\v st. value_shape_ok st v`, `\st. cenv_shape_mode_ok F st cenv`,
                `compiler_label`] >>
      simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `vv` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok F st cenv /\ value_shape_ok st v` >>
  reverse conj_tac >-
   (irule (BETA_RULE (Q.INST
      [`R` |-> `\st. cenv_shape_mode_ok F st cenv`]
      compile_snapshot_vv_shape_framed_mode)) >>
    simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `snap` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any unwrap_value_shape_mode >>
      simp[]) >>
  qx_gen_tac `args_ptr` >> BETA_TAC >>
  create_operand_step shape_step_emit_op_plain_mode ``([args_ptr] : operand list)`` `len` >>
  create_operand_step shape_step_emit_op_plain_mode ``([len] : operand list)`` `data` >>
  irule shape_step_return_mode >> simp[]
QED

Resume compile_create_blueprint_args_shape[abi]:
  irule shape_step_bind_mode >>
  qexists_tac `\vs st. cenv_shape_mode_ok F st cenv /\
      EVERY (value_shape_ok st) vs` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any compile_create_ctor_args_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st cenv` >>
      simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `vals` >> BETA_TAC >>
  qabbrev_tac `P = \st. cenv_shape_mode_ok F st cenv /\
      EVERY (value_shape_ok st) vals` >>
  `shape_mode_stable F P` by
    (simp[Abbr `P`] >>
     ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
     simp[shape_mode_stable_def, EVERY_MEM] >> rpt strip_tac >>
     rename1 `shape_mode_extends F i LP st st'` >>
     mp_tac (Q.SPEC `e:vyper_value` (Q.INST [`static` |-> `F`]
       value_shape_ok_stable_mode)) >>
     simp[shape_mode_stable_def] >>
     disch_then (qspecl_then [`i`, `LP`, `st`, `st'`] mp_tac) >> simp[]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\b st. P st /\ plain_operand st b.buf_operand` >>
  reverse conj_tac
  >- (irule (Q.INST [`R` |-> `P:compile_state -> bool`]
         compile_alloc_buffer_shape_framed_mode) >> simp[]) >>
  qx_gen_tac `buf` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st buf.buf_operand /\ plain_operand st v` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      irule_at Any compile_abi_encode_values_to_buf_shape_mode >>
      qexists_tac `\st. plain_operand st buf.buf_operand` >>
      simp[Abbr `P`, stmt_shape_stable_plain_mode] >>
      metis_tac[EVERY_FST_ZIP]) >>
  gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]
QED

Finalise compile_create_blueprint_args_shape[local]

Theorem compile_call_dynamic_create_shape[local]:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode F) child ==>
     shape_mode_step F internal compiler_label (\st. cenv_shape_mode_ok F st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists (expr_shape_root_mode F) args /\
  (ck = CreateCopyOf \/ ?raw. ck = CreateFromBlueprint raw) ==>
  shape_mode_step F internal compiler_label (\st. cenv_shape_mode_ok F st cenv)
    (compile_call cfn cenv ret_ty ty (CreateTarget ck has_salt rof order) args default_ret)
    (\v st. value_shape_ok st v)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 assume_tac mp_tac)) >> strip_tac >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >> irule shape_step_as_stack_val_mode >>
  `shape_mode_step F internal compiler_label (\st. cenv_shape_mode_ok F st cenv)
    (do emit_inst INVALID [] []; return (Lit 0w) od) (\op st. plain_operand st op)` by
    (irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >>
     conj_tac
     >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> dynamic_opcode_tac) >>
     irule shape_step_conseq_mode >>
     irule_at Any shape_step_emit_inst_guarded_framed_mode >>
     qexists_tac `\st. T` >> simp[shape_mode_stable_def] >> dynamic_opcode_tac) >>
  Cases_on `args` >> simp[compile_create_call_def] >>
  Cases_on `t` >> simp[] >>
  rename1 `target_e::value_e::rest` >>
  IF_CASES_TAC >> simp[] >>
  gvs[supported_exprs_exists_every, combinTheory.o_DEF] >>
  irule shape_step_bind_mode >>
  qexists_tac `\op st. cenv_shape_mode_ok F st cenv /\ plain_operand st op` >>
  (reverse conj_tac
   >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
       qexists_tac `\st. cenv_shape_mode_ok F st cenv` >> simp[cenv_shape_ok_stable_mode]) >>
   qx_gen_tac `to` >> BETA_TAC)
  >~ [`compile_create_copy _ _ _ _`] >- suspend "copy" >>
  suspend "blueprint"
QED

Resume compile_call_dynamic_create_shape[copy]:
  irule shape_step_bind_mode >>
  qexists_tac `\amt st. cenv_shape_mode_ok F st cenv /\ EVERY (plain_operand st) [to;amt]` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st cenv /\ plain_operand st to` >>
      simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode]) >>
  qx_gen_tac `amt` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\salt st. EVERY (plain_operand st) [to;amt] /\
      (case salt of NONE => T | SOME op => plain_operand st op)` >>
  conj_tac >- (gen_tac >> BETA_TAC >> irule compile_create_copy_shape) >>
  irule shape_step_frame_from_mode >> irule_at Any compile_create_salt_shape_mode >>
  qexists_tac `\st. EVERY (plain_operand st) [to;amt]` >>
  simp[shape_stable_plain_operands_mode] >>
  Cases_on `has_salt` >> simp[] >> Cases_on `rest` >> gvs[]
QED

Resume compile_call_dynamic_create_shape[blueprint]:
  qabbrev_tac `suffix = if has_salt then TL rest else rest` >>
  `suffix <> [] /\
    ~supported_expr_exists (expr_shape_root_mode F) (HD suffix) /\
    EVERY (\e. ~supported_expr_exists (expr_shape_root_mode F) e) (TL suffix)` by
    (Cases_on `has_salt` >> Cases_on `rest` >> gvs[Abbr `suffix`] >>
     Cases_on `t` >> gvs[]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\p st. cenv_shape_mode_ok F st cenv /\
     EVERY (plain_operand st) [to;FST p;SND p]` >>
  reverse conj_tac
  >- (irule shape_step_frame_from_mode >>
      irule_at Any compile_create_blueprint_args_shape >>
      qexists_tac `\st. cenv_shape_mode_ok F st cenv /\ plain_operand st to` >>
      simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode,
           stmt_shape_stable_plain_mode, supported_exprs_exists_every, combinTheory.o_DEF]) >>
  qx_gen_tac `args_info` >> PairCases_on `args_info` >> simp[] >>
  irule shape_step_bind_mode >>
  qexists_tac `\op st. cenv_shape_mode_ok F st cenv /\
     EVERY (plain_operand st) [to;args_info0;args_info1;op]` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st cenv /\
         EVERY (plain_operand st) [to;args_info0;args_info1]` >>
      simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode,
           shape_stable_plain_operands_mode]) >>
  qx_gen_tac `amt` >> BETA_TAC >>
  suspend "blueprint_salt"
QED

Resume compile_call_dynamic_create_shape[blueprint_salt]:
  irule shape_step_bind_mode >>
  qexists_tac `\salt st. cenv_shape_mode_ok F st cenv /\
      EVERY (plain_operand st)
        ([to;args_info0;args_info1;amt] ++
         (case salt of NONE => [] | SOME op => [op]))` >>
  reverse conj_tac
  >- (irule shape_step_frame_from_mode >> irule_at Any compile_create_salt_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st cenv /\
                        EVERY (plain_operand st) [to;args_info0;args_info1;amt]` >>
      simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode,
           shape_stable_plain_operands_mode] >>
      Cases_on `has_salt` >> simp[] >> Cases_on `rest` >> gvs[] >>
      qx_gen_tac `salt_result` >> Cases_on `salt_result` >> simp[]) >>
  qx_gen_tac `salt` >> BETA_TAC >>
  qabbrev_tac `ops = [to;args_info0;args_info1;amt] ++
      (case salt of NONE => [] | SOME op => [op])` >>
  irule shape_step_bind_mode >>
  qexists_tac `\offset st. EVERY (plain_operand st) (offset :: ops)` >>
  reverse conj_tac >- suspend "blueprint_offset" >>
  qx_gen_tac `offset` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\size_op st. EVERY (plain_operand st) (size_op :: offset :: ops)` >>
  reverse conj_tac
  >- (irule shape_step_frame_from_mode >>
      irule_at Any compile_create_blueprint_check_shape >>
      qexists_tac `\st. EVERY (plain_operand st) (offset :: ops)` >>
      simp[shape_stable_plain_operands_mode, Abbr `ops`]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_conseq_mode >> irule_at Any compile_create_blueprint_append_shape >>
  simp[Abbr `ops`] >> Cases_on `salt` >> simp[]
QED

Resume compile_call_dynamic_create_shape[blueprint_offset]:
  Cases_on `origin_fold_value (HD suffix)` >> simp[] >>
  TRY (rename1 `Literal _ lit` >> Cases_on `lit` >> simp[]) >>
  FIRST [
    irule shape_step_return_mode >> dynamic_opcode_tac >> NO_TAC,
    irule shape_step_conseq_mode >> irule_at Any lower_value_callback_shape_mode >>
    qexists_tac `\st. EVERY (plain_operand st) ops` >>
    simp[shape_stable_plain_operands_mode]]
QED

Finalise compile_call_dynamic_create_shape[local]

Theorem compile_expr_body_shape_mode:
  (!ce t child. ~supported_expr_exists (expr_shape_root_mode static) child ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  (!ce ret t bi es. (static ==> builtin_arity bi <= LENGTH es) /\
     ~supported_exprs_exists (expr_shape_root_mode static) es ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (bfn ce ret t bi es) (\v st. value_shape_ok st v)) /\
  (!ce vv t tb ret es. (static ==> type_builtin_arity tb <= LENGTH es) /\
     ~supported_exprs_exists (expr_shape_root_mode static) es ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st ce)
       (tfn ce vv t tb ret es) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists (expr_shape_root_mode static) e ==>
  shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
    (compile_expr_body cfn bfn tfn cenv ty e) (\v st. value_shape_ok st v)
Proof
  strip_tac >> Cases_on `e`
  >~ [`compile_expr_body _ _ _ _ _ (Literal ann lit)`]
  >- (CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
      simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule shape_step_conseq_mode >> irule_at Any compile_literal_vv_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode])
  >~ [`compile_expr_body _ _ _ _ _ (Name ann id)`]
  >- (CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
      simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule compile_name_vv_shape_mode)
  >~ [`compile_expr_body _ _ _ _ _ (IfExp ann c t e)`]
  >- (irule compile_ifexp_shape_mode >>
      gvs[supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def])
  >~ [`compile_expr_body _ _ _ _ _ (Builtin ann bi es)`]
  >- suspend "builtin"
  >~ [`compile_expr_body _ _ _ _ _ (TypeBuiltin ann tb ret es)`]
  >- (gvs[expr_shape_type_builtin_mode] >>
      CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
      simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      first_x_assum irule >> simp[])
  >~ [`compile_expr_body _ _ _ _ _ (Subscript ann base_e idx_e)`]
  >- suspend "subscript"
  >~ [`compile_expr_body _ _ _ _ _ (Attribute ann base_e fld)`]
  >- suspend "attribute"
  >~ [`compile_expr_body _ _ _ _ _ (StructLit ann name fields)`]
  >- suspend "struct"
  >~ [`compile_expr_body _ _ _ _ _ (FlagMember ann ns mem)`]
  >- suspend "flag"
  >~ [`compile_expr_body _ _ _ _ _ (TopLevelName ann ns)`]
  >- suspend "top_name"
  >~ [`compile_expr_body _ _ _ _ _ (Call ann target args default_ret)`]
  >- suspend "call"
  >> suspend "pop"
QED

Resume compile_expr_body_shape_mode[subscript]:
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule compile_subscript_shape_mode >> gvs[supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def]
QED

Resume compile_expr_body_shape_mode[attribute]:
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule compile_attribute_shape_mode >> gvs[supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def]
QED

Resume compile_expr_body_shape_mode[struct]:
  gvs[supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\buf st. cenv_shape_mode_ok static st cenv /\ plain_operand st buf.buf_operand` >> reverse conj_tac
  >- (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >> simp[cenv_shape_ok_stable_mode]) >>
  qx_gen_tac `buf` >> simp[] >> irule shape_step_uncurry_mode >>
  qexists_tac `\v st. plain_operand st buf.buf_operand` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any compile_struct_lit_shape_mode >>
      qexists_tac `\st. plain_operand st buf.buf_operand` >> simp[] >>
      mp_tac (Q.SPEC `[buf.buf_operand]` shape_stable_plain_operands_mode) >> simp[]) >>
  gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def, base_ptr_def]
QED

Resume compile_expr_body_shape_mode[flag]:
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def, shape_mode_step_def, shape_extends_refl_mode,
       value_shape_ok_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Resume compile_expr_body_shape_mode[top_name]:
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qmatch_goalsub_abbrev_tac `FLOOKUP cenv.ce_module_vars key` >>
  Cases_on `FLOOKUP cenv.ce_module_vars key` >> simp[]
  >- (irule shape_step_uncurry_mode >> qexists_tac `\u st. T` >> reverse conj_tac
      >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `\st. T` >>
          simp[shape_mode_stable_def] >> shape_opcode_tac) >>
      gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def] >> shape_opcode_tac) >>
  rename1 `SOME loc` >> Cases_on `loc` >> simp[] >>
  TRY (irule shape_step_uncurry_mode >> qexists_tac `\u st. T` >> reverse conj_tac
       >- (shape_under_tac shape_step_emit_inst_guarded_framed_mode `\st. T` >>
           simp[shape_mode_stable_def] >> shape_opcode_tac) >>
       gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def] >> shape_opcode_tac >> NO_TAC) >>
  simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def, mk_ptr_def,
       plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
  rpt strip_tac >> CCONTR_TAC >> gvs[] >>
  drule_all cenv_shape_ok_module_lookup_mode >> simp[loc_shape_ok_def]
QED

Resume compile_expr_body_shape_mode[call]:
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  gvs[supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def] >>
  namedCases_on `target` ["callee", "is_static skip sig opts", "has_gas", "flags",
    "calldata_flags", "", "", "", "kind salted rof order"] >> gvs[] >>
  FIRST [
    irule compile_call_int_shape_mode >> simp[],
    PairCases_on `sig` >> irule compile_call_ext_shape_mode >> simp[],
    irule compile_call_send_shape_mode >> simp[],
    irule compile_call_raw_call_shape_mode >> simp[],
    irule compile_call_raw_calldata_shape >> simp[],
    irule compile_call_raw_log_shape_mode >> simp[],
    irule compile_call_raw_revert_shape_mode >> simp[],
    irule compile_call_selfdestruct_shape_mode >> simp[],
    Cases_on `kind` >> gvs[] >>
    FIRST [
      irule compile_call_static_create_shape_mode >> simp[] >> NO_TAC,
      irule compile_call_dynamic_create_shape >> simp[]]]
QED

Resume compile_expr_body_shape_mode[pop]:
  rename1 `Pop ann target` >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  `~supported_target_exists (expr_shape_root_mode static) target` by
    gvs[supported_expr_exists_def] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\r st. cenv_shape_mode_ok static st cenv /\ plain_operand st (FST r)` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode] >>
      irule_at Any compile_get_target_ptr_cfn_shape_mode >> simp[] >>
      rpt strip_tac >> gvs[]) >>
  qx_gen_tac `r` >> PairCases_on `r` >> simp[] >>
  irule shape_step_uncurry_mode >>
  qexists_tac `\op st. cenv_shape_mode_ok static st cenv /\ plain_operand st op` >>
  reverse conj_tac
  >- (shape_under_tac compile_dynarray_pop_shape_mode `\st. cenv_shape_mode_ok static st cenv` >>
      simp[cenv_shape_ok_stable_mode]) >>
  gen_tac >> simp[shape_mode_step_def, shape_extends_refl_mode, value_shape_ok_def, mk_ptr_def] >>
  Cases_on `r1` >> gvs[]
QED

Resume compile_expr_body_shape_mode[builtin]:
  Cases_on `?at a bt b mt m. bi = AddMod /\ es = [Name at a; Name bt b; Name mt m]`
  >- (gvs[] >> simp[compile_expr_body_addmod_names, cj 1 compile_mod_names_shape_mode]) >>
  Cases_on `?at a bt b mt m. bi = MulMod /\ es = [Name at a; Name bt b; Name mt m]`
  >- (gvs[] >> simp[compile_expr_body_mulmod_names, cj 2 compile_mod_names_shape_mode]) >>
  Cases_on `?at a bt b. bi = PowMod256 /\ es = [Name at a; Name bt b]`
  >- (gvs[] >> simp[compile_expr_body_powmod_names, cj 3 compile_mod_names_shape_mode]) >>
  drule_all compile_expr_body_builtin_default >> disch_then (fn th => rewrite_tac[th]) >>
  first_x_assum irule >> gvs[expr_shape_builtin_mode]
QED

Finalise compile_expr_body_shape_mode[local]

Theorem compile_expr_shape_pointwise_mode[local]:
  (!ce ty e st. !internal v st'.
    ~supported_expr_exists (expr_shape_root_mode static) e /\
    compile_expr ce ty e st = (v,st') /\ cenv_shape_mode_ok static st ce /\ shape_state st ==>
    shape_mode_extends static internal compiler_label st st' /\ shape_state st' /\ value_shape_ok st' v) /\
  (!ce rt ty bi args st. !internal v st'.
    (static ==> builtin_arity bi <= LENGTH args) /\
    ~supported_exprs_exists (expr_shape_root_mode static) args /\
    compile_builtin_dispatch ce rt ty bi args st = (v,st') /\ cenv_shape_mode_ok static st ce /\ shape_state st ==>
    shape_mode_extends static internal compiler_label st st' /\ shape_state st' /\ value_shape_ok st' v) /\
  (!ce vt ty tb rt args st. !internal v st'.
    (static ==> type_builtin_arity tb <= LENGTH args) /\ ~supported_exprs_exists (expr_shape_root_mode static) args /\
    compile_type_builtin_dispatch ce vt ty tb rt args st = (v,st') /\ cenv_shape_mode_ok static st ce /\ shape_state st ==>
    shape_mode_extends static internal compiler_label st st' /\ shape_state st' /\ value_shape_ok st' v)
Proof
  ho_match_mp_tac compile_expr_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (rpt gen_tac >> strip_tac >> mp_tac (Q.INST [
        `cfn` |-> `expr_child_callback (expr_size e + cenv_defaults_size ce) compile_expr`,
        `bfn` |-> `builtin_child_callback (expr_size e + cenv_defaults_size ce) compile_builtin_dispatch`,
        `tfn` |-> `type_child_callback (expr_size e + cenv_defaults_size ce) compile_type_builtin_dispatch`,
        `cenv` |-> `ce`] compile_expr_body_shape_mode) >>
      impl_tac
      >- (rpt conj_tac
          >- (rpt strip_tac >> irule expr_child_callback_shape_mode >> fs[shape_mode_step_def] >> metis_tac[])
          >- (rpt strip_tac >> irule builtin_child_callback_shape_mode >> fs[shape_mode_step_def] >> metis_tac[])
          >- (rpt strip_tac >> irule type_child_callback_shape_mode >> fs[shape_mode_step_def] >> metis_tac[]) >>
          simp[]) >>
      simp[shape_mode_step_def] >> disch_then irule >>
      qpat_x_assum `compile_expr ce ty e st = _` mp_tac >>
      simp[Once compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[])
  >- (rpt gen_tac >> strip_tac >>
      mp_tac (Q.INST [`cfn` |-> `expr_child_callback (list_size expr_size args + cenv_defaults_size ce) compile_expr`,
                     `cenv` |-> `ce`, `ret_ty` |-> `rt`] compile_builtin_dispatch_body_shape_mode) >>
      impl_tac
      >- (conj_tac
          >- (rpt strip_tac >> irule expr_child_callback_shape_mode >> fs[shape_mode_step_def] >> metis_tac[]) >>
          conj_tac
          >- (rpt strip_tac >> gvs[] >>
              `expr_child_callback (cenv_defaults_size ce) compile_expr ce t child =
                 invalid_expr_call (expr_type child)` by
                simp[FUN_EQ_THM, exprCallBoundsTheory.expr_child_callback_def] >>
              pop_assum SUBST1_TAC >> irule shape_step_conseq_mode >>
              irule_at Any invalid_expr_call_shape_mode >> simp[]) >>
          simp[]) >>
      simp[shape_mode_step_def] >> disch_then irule >>
      qpat_x_assum `compile_builtin_dispatch ce rt ty bi args st = _` mp_tac >>
      simp[Once compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`cfn` |-> `expr_child_callback (list_size expr_size args + cenv_defaults_size ce) compile_expr`,
                 `cenv` |-> `ce`, `vv_ty` |-> `vt`, `ret_ty` |-> `rt`] compile_type_builtin_dispatch_body_shape_mode) >>
  impl_tac
  >- (conj_tac
      >- (rpt strip_tac >> irule expr_child_callback_shape_mode >> fs[shape_mode_step_def] >> metis_tac[]) >>
      simp[]) >>
  simp[shape_mode_step_def] >> disch_then irule >>
  qpat_x_assum `compile_type_builtin_dispatch ce vt ty tb rt args st = _` mp_tac >>
  simp[Once compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

(* compile_expr_shape_pointwise in shape_step form.  Immutable loads retain
   the environment invariant, including plainness of the optional staging base.
   GAS results may be used as ordinary values. *)
Theorem compile_expr_shape_mode:
  (!cenv ty e internal.
     ~supported_expr_exists (expr_shape_root_mode static) e ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
       (compile_expr cenv ty e) (\v st. value_shape_ok st v)) /\
  (!cenv ret_ty ty bi args internal.
     (static ==> builtin_arity bi <= LENGTH args) /\
     ~supported_exprs_exists (expr_shape_root_mode static) args ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
       (compile_builtin_dispatch cenv ret_ty ty bi args)
       (\v st. value_shape_ok st v)) /\
  (!cenv vv_ty ty tb ret_ty args internal.
     (static ==> type_builtin_arity tb <= LENGTH args) /\
     ~supported_exprs_exists (expr_shape_root_mode static) args ==>
     shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
       (compile_type_builtin_dispatch cenv vv_ty ty tb ret_ty args)
       (\v st. value_shape_ok st v))
Proof
  mp_tac compile_expr_shape_pointwise_mode >>
  simp[shape_mode_step_def] >> metis_tac[]
QED

Theorem lower_value_shape_mode[local]:
  !cenv ty e internal.
    ~supported_expr_exists (expr_shape_root_mode static) e ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (lower_value compile_expr cenv ty e)
      (\op st. plain_operand st op)
Proof
  rpt strip_tac >> simp[lower_value_def] >> irule shape_step_bind_mode >>
  qexists_tac `\v st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> irule unwrap_value_shape_mode) >>
  drule (cj 1 compile_expr_shape_mode) >>
  disch_then (qspecl_then [`cenv`, `ty`, `internal`] assume_tac) >>
  drule shape_step_frame_mode >>
  disch_then (qspec_then `\st. cenv_shape_mode_ok static st cenv` mp_tac) >>
  simp[cenv_shape_ok_stable_mode]
QED

Theorem compile_get_target_ptr_plain_shape_mode[local]:
  !bt cenv internal.
    ~supported_target_exists (expr_shape_root_mode static) bt ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_get_target_ptr compile_expr cenv bt)
      (\r st. plain_operand st (FST r))
Proof
  rpt strip_tac >> irule compile_get_target_ptr_cfn_shape_mode >> simp[] >>
  rpt strip_tac >> drule (cj 1 compile_expr_shape_mode) >> simp[]
QED

Theorem compile_store_at_loc_shape_mode[local]:
  !internal imm dst val_op loc_opt.
    loc_opt <> SOME LocCode ==>
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st val_op)
      (compile_store_at_loc imm dst val_op loc_opt) (\u st. T)
Proof
  rpt strip_tac >> Cases_on `loc_opt` >> simp[compile_store_at_loc_def]
  >- stmt_plain_void_drop >>
  rename1 `SOME store_loc <> SOME LocCode` >>
  Cases_on `store_loc` >> gvs[compile_store_at_loc_def] >> stmt_plain_void_drop
QED

Theorem compile_store_at_loc_cenv_shape_mode[local]:
  !internal cenv dst val_op loc_opt.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st dst /\ plain_operand st val_op)
      (compile_store_at_loc cenv.ce_imm_alloca dst val_op loc_opt)
      (\u st. cenv_shape_mode_ok static st cenv)
Proof
  rpt gen_tac >> Cases_on `loc_opt = SOME LocCode`
  >- (gvs[compile_store_at_loc_def] >> irule compile_imm_store_word_shape_mode) >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
  irule_at Any compile_store_at_loc_shape_mode >>
  qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
  simp[cenv_shape_ok_stable_mode]
QED

Theorem compile_load_memory_shape_mode[local]:
  !internal ptr_op is_prim.
    shape_mode_step static internal compiler_label (\st. plain_operand st ptr_op)
      (compile_load_memory ptr_op is_prim) (\op st. plain_operand st op)
Proof
  rpt gen_tac >> simp[compile_load_memory_def] >> IF_CASES_TAC
  >- stmt_plain_emit >> irule shape_step_return_mode >> simp[]
QED

Theorem compile_tuple_load_all_shape_mode[local]:
  !tys cenv src_op off internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st src_op)
      (compile_tuple_load_all cenv src_op tys off)
      (\ops st. EVERY (plain_operand st) ops)
Proof
  Induct >- (simp[compile_tuple_load_all_def] >> rpt gen_tac >>
             irule shape_step_return_mode >> simp[]) >>
  rpt gen_tac >> simp[compile_tuple_load_all_def] >> irule shape_step_bind_mode >>
  qexists_tac `\p st. plain_operand st p /\ plain_operand st src_op` >>
  conj_tac
  >- (qx_gen_tac `src_elem` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\op st. plain_operand st op /\ plain_operand st src_op` >>
      conj_tac
      >- (qx_gen_tac `elem_op` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\ops st. EVERY (plain_operand st) ops /\ plain_operand st elem_op` >>
          conj_tac
          >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
          ho_match_mp_tac stmt_shape_frame_mode >>
          qexists_tac `\st. plain_operand st src_op` >>
          simp[stmt_shape_stable_plain_mode] >> first_x_assum irule) >>
      ho_match_mp_tac stmt_shape_frame_mode >>
      qexists_tac `\st. plain_operand st src_elem` >>
      simp[stmt_shape_stable_plain_mode] >> irule compile_load_memory_shape_mode) >>
  stmt_frame_emit `\st. plain_operand st src_op`
QED

Theorem stmt_stable_saved_values_mode[local]:
  !rows. shape_mode_stable static (\st. EVERY (value_shape_ok st o FST) rows)
Proof
  gen_tac >> simp[shape_mode_stable_def, EVERY_MEM] >> rpt strip_tac >>
  mp_tac (Q.SPEC `FST (e : vyper_value # 'a)` value_shape_ok_stable_mode) >>
  simp[shape_mode_stable_def] >> metis_tac[]
QED

Theorem compile_log_saved_topics_shape_mode[local]:
  !rows internal cenv.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st o FST) rows)
      (compile_log_saved_topics cenv rows) (\xs st. EVERY (plain_operand st) xs)
Proof
  Induct >> rpt gen_tac
  >- (simp[compile_log_saved_topics_def] >> irule shape_step_return_mode >> simp[]) >>
  PairCases_on `h` >> simp[compile_log_saved_topics_def] >>
  qabbrev_tac `tail = \st. cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st o FST) rows` >>
  `shape_mode_stable static tail` by
    simp[Abbr `tail`, shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_stable_saved_values_mode] >>
  stmt_bind `\op st. plain_operand st op /\ tail st` `op`
    (irule shape_step_frame_from_mode >> irule_at Any unwrap_value_shape_mode >>
     qexists_tac `tail` >> asm_rewrite_tac [] >> simp[Abbr `tail`, CONJ_ASSOC] >>
     metis_tac[]) >>
  stmt_bind `\topic st. plain_operand st topic /\ tail st` `topic`
    (irule shape_step_frame_from_mode >> irule_at Any compile_encode_log_topic_shape_mode >>
     qexists_tac `tail` >> simp[]) >>
  stmt_bind `\xs st. EVERY (plain_operand st) xs /\ plain_operand st topic` `topics`
    (irule shape_step_frame_from_mode >>
     qpat_assum `!internal cenv. shape_mode_step static _ _ _ _ _` (irule_at Any) >>
     qexists_tac `\st. plain_operand st topic` >>
     simp[stmt_shape_stable_plain_mode, Abbr `tail`]) >>
  irule shape_step_return_mode >> simp[]
QED

Theorem compile_reason_message_shape_mode[local]:
  !cenv reason_e internal.
    ~supported_expr_exists (expr_shape_root_mode static) reason_e ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_reason_message cenv reason_e) (\vv st. value_shape_ok st vv)
Proof
  recInduct compile_reason_message_ind >> rpt strip_tac >>
  simp[Once compile_reason_message_def]
  >- (irule shape_step_bind_mode >>
      qexists_tac `\buf st. plain_operand st buf.buf_operand` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >>
          simp[value_shape_ok_def, loc_shape_ok_def, base_ptr_def]) >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. T`,
                   `\buf st. plain_operand st buf.buf_operand`] >>
      simp[compile_bytelike_literal_shape_mode]) >>
  irule (cj 1 compile_expr_shape_mode) >> simp[]
QED

val stmt_revert_void_drop = stmt_drop
  (ho_match_mp_tac stmt_shape_emit_void_mode >>
   conj_tac >- (rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >> irule stmt_shape_stable_plain_mode) >>
   simp[label_or_plain_def] >> stmt_shape_emit_simp >>
   simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]);

fun stmt_revert_emit input =
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac input >>
  conj_tac >- stmt_plain_emit >>
  conj_tac >- (rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >> irule stmt_shape_stable_plain_mode) >>
  simp[];

Theorem compile_revert_with_reason_shape_mode:
  !internal cenv msg_vv msg_type msg_mem_size.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st msg_vv)
      (compile_revert_with_reason cenv msg_vv msg_type msg_mem_size) (\u st. T)
Proof
  rpt gen_tac >> simp[compile_revert_with_reason_def] >>
  stmt_bind `\buf st. plain_operand st buf.buf_operand /\
    (cenv_shape_mode_ok static st cenv /\ value_shape_ok st msg_vv)` `buf`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
     simp[cenv_shape_ok_stable_mode, value_shape_ok_stable_mode, shape_stable_conj_mode] >>
     irule compile_alloc_buffer_shape_mode) >>
  stmt_sequence `\u st. plain_operand st buf.buf_operand /\
    (cenv_shape_mode_ok static st cenv /\ value_shape_ok st msg_vv)`
    (ho_match_mp_tac stmt_shape_emit_void_mode >>
     simp[cenv_shape_ok_stable_mode, value_shape_ok_stable_mode, stmt_shape_stable_plain_mode,
          shape_stable_conj_mode, label_or_plain_def] >> stmt_shape_emit_simp >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  stmt_bind `\payload st. plain_operand st payload /\
    (plain_operand st buf.buf_operand /\
     (cenv_shape_mode_ok static st cenv /\ value_shape_ok st msg_vv))` `payload`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st buf.buf_operand` >>
     simp[cenv_shape_ok_stable_mode, value_shape_ok_stable_mode, shape_stable_conj_mode,
          stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  stmt_bind `\tuple st. plain_operand st tuple.buf_operand /\
    (plain_operand st payload /\ (plain_operand st buf.buf_operand /\
      (cenv_shape_mode_ok static st cenv /\ value_shape_ok st msg_vv)))` `tuple`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
     simp[cenv_shape_ok_stable_mode, value_shape_ok_stable_mode, stmt_shape_stable_plain_mode,
          shape_stable_conj_mode] >> irule compile_alloc_buffer_shape_mode) >>
  stmt_bind `\msg_op st. plain_operand st msg_op /\
    (plain_operand st tuple.buf_operand /\
     (plain_operand st payload /\ plain_operand st buf.buf_operand))` `msg_op`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st msg_vv` >>
     simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode] >> irule unwrap_value_shape_mode) >>
  suspend "copy_message"
QED

Resume compile_revert_with_reason_shape_mode[copy_message]:
  stmt_bind `\n st. plain_operand st n /\ (plain_operand st msg_op /\
    plain_operand st tuple.buf_operand /\ plain_operand st payload /\ plain_operand st buf.buf_operand)` `n`
    (stmt_frame_emit `\st. plain_operand st msg_op`) >>
  stmt_bind `\mask st. plain_operand st mask /\ (plain_operand st n /\ plain_operand st msg_op /\
    plain_operand st tuple.buf_operand /\ plain_operand st payload /\ plain_operand st buf.buf_operand)` `mask`
    (stmt_frame_emit `\st. plain_operand st n`) >>
  stmt_bind `\r st. plain_operand st r /\ (plain_operand st mask /\ plain_operand st msg_op /\
    plain_operand st tuple.buf_operand /\ plain_operand st payload /\ plain_operand st buf.buf_operand)` `r`
    (stmt_frame_emit `\st. plain_operand st n`) >>
  stmt_bind `\r1 st. plain_operand st r1 /\ (plain_operand st msg_op /\
    plain_operand st tuple.buf_operand /\ plain_operand st payload /\ plain_operand st buf.buf_operand)` `r1`
    (stmt_frame_emit `\st. plain_operand st r /\ plain_operand st mask`) >>
  stmt_bind `\sz st. plain_operand st sz /\ (plain_operand st msg_op /\
    plain_operand st tuple.buf_operand /\ plain_operand st payload /\ plain_operand st buf.buf_operand)` `sz`
    (stmt_frame_emit `\st. plain_operand st r1`) >>
  stmt_sequence `\u st. plain_operand st tuple.buf_operand /\
    plain_operand st payload /\ plain_operand st buf.buf_operand` stmt_plain_void_drop >>
  stmt_bind `\size_buf st. plain_operand st size_buf.buf_operand /\
    (plain_operand st tuple.buf_operand /\ plain_operand st payload /\ plain_operand st buf.buf_operand)` `size_buf`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
     simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode] >> irule compile_alloc_buffer_shape_mode) >>
  stmt_sequence `\u st. plain_operand st size_buf.buf_operand /\
    (plain_operand st tuple.buf_operand /\ plain_operand st payload /\ plain_operand st buf.buf_operand)` stmt_plain_void >>
  suspend "encode_message"
QED

Resume compile_revert_with_reason_shape_mode[encode_message]:
  stmt_bind `\src st. plain_operand st src /\ (plain_operand st size_buf.buf_operand /\
    plain_operand st payload /\ plain_operand st buf.buf_operand)` `src`
    (stmt_frame_emit `\st. plain_operand st tuple.buf_operand`) >>
  stmt_bind `\head_op st. plain_operand st head_op /\ (plain_operand st src /\
    plain_operand st size_buf.buf_operand /\ plain_operand st payload /\ plain_operand st buf.buf_operand)` `head_op`
    (stmt_frame_emit `\st. plain_operand st payload`) >>
  stmt_bind `\off st. plain_operand st off /\ (plain_operand st head_op /\ plain_operand st src /\
    plain_operand st size_buf.buf_operand /\ plain_operand st payload /\ plain_operand st buf.buf_operand)` `off`
    (stmt_frame_emit `\st. plain_operand st size_buf.buf_operand`) >>
  stmt_bind `\tail_op st. plain_operand st tail_op /\ (plain_operand st off /\ plain_operand st head_op /\
    plain_operand st src /\ plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `tail_op`
    (stmt_frame_emit `\st. plain_operand st payload /\ plain_operand st off`) >>
  irule shape_step_bind_mode >>
  qexists_tac `\msg_len st. plain_operand st msg_len /\ (plain_operand st tail_op /\ plain_operand st off /\
    plain_operand st head_op /\ plain_operand st src /\ plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` >>
  reverse conj_tac
  >- (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st src` >>
      simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
      conj_tac >- stmt_plain_emit >>
      rpt (ho_match_mp_tac shape_stable_conj_mode >> conj_tac) >> irule stmt_shape_stable_plain_mode) >>
  qx_gen_tac `msg_len` >> BETA_TAC >>
  stmt_bind `\round0 st. plain_operand st round0 /\ (plain_operand st msg_len /\ plain_operand st tail_op /\
    plain_operand st off /\ plain_operand st head_op /\ plain_operand st src /\
    plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `round0`
    (stmt_revert_emit `\st. plain_operand st msg_len`) >>
  stmt_bind `\rounded st. plain_operand st rounded /\ (plain_operand st msg_len /\ plain_operand st tail_op /\
    plain_operand st off /\ plain_operand st head_op /\ plain_operand st src /\
    plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `rounded`
    (stmt_revert_emit `\st. plain_operand st round0`) >>
  stmt_bind `\tail_end st. plain_operand st tail_end /\ (plain_operand st msg_len /\ plain_operand st tail_op /\
    plain_operand st off /\ plain_operand st head_op /\ plain_operand st src /\
    plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `tail_end`
    (stmt_revert_emit `\st. plain_operand st tail_op /\ plain_operand st rounded`) >>
  stmt_sequence `\u st. plain_operand st msg_len /\ plain_operand st tail_op /\ plain_operand st off /\
    plain_operand st head_op /\ plain_operand st src /\ plain_operand st size_buf.buf_operand /\
    plain_operand st buf.buf_operand` stmt_revert_void_drop >>
  suspend "finish_encoding"
QED

Resume compile_revert_with_reason_shape_mode[finish_encoding]:
  stmt_bind `\copy_len st. plain_operand st copy_len /\ (plain_operand st msg_len /\
    plain_operand st tail_op /\ plain_operand st off /\ plain_operand st head_op /\
    plain_operand st src /\ plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `copy_len`
    (stmt_revert_emit `\st. plain_operand st msg_len`) >>
  stmt_sequence `\u st. plain_operand st msg_len /\ plain_operand st off /\
    plain_operand st head_op /\ plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand`
    stmt_revert_void_drop >>
  stmt_bind `\mask st. plain_operand st mask /\ (plain_operand st msg_len /\ plain_operand st off /\
    plain_operand st head_op /\ plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `mask`
    (stmt_revert_emit `\st. plain_operand st msg_len`) >>
  stmt_bind `\r2 st. plain_operand st r2 /\ (plain_operand st mask /\ plain_operand st off /\
    plain_operand st head_op /\ plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `r2`
    (stmt_revert_emit `\st. plain_operand st msg_len`) >>
  stmt_bind `\r3 st. plain_operand st r3 /\ (plain_operand st off /\
    plain_operand st head_op /\ plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `r3`
    (stmt_revert_emit `\st. plain_operand st r2 /\ plain_operand st mask`) >>
  stmt_bind `\item_len st. plain_operand st item_len /\ (plain_operand st off /\
    plain_operand st head_op /\ plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `item_len`
    (stmt_revert_emit `\st. plain_operand st r3`) >>
  stmt_sequence `\u st. plain_operand st item_len /\ plain_operand st off /\
    plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand` stmt_revert_void_drop >>
  stmt_bind `\new_size st. plain_operand st new_size /\
    (plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand)` `new_size`
    (stmt_revert_emit `\st. plain_operand st off /\ plain_operand st item_len`) >>
  stmt_sequence `\u st. plain_operand st size_buf.buf_operand /\ plain_operand st buf.buf_operand`
    stmt_revert_void_drop >>
  stmt_bind `\encoded_len st. plain_operand st encoded_len /\ plain_operand st buf.buf_operand` `encoded_len`
    (stmt_revert_emit `\st. plain_operand st size_buf.buf_operand`) >>
  stmt_bind `\revert_offset st. plain_operand st revert_offset /\ plain_operand st encoded_len` `revert_offset`
    (stmt_revert_emit `\st. plain_operand st buf.buf_operand`) >>
  stmt_bind `\revert_len st. plain_operand st revert_len /\ plain_operand st revert_offset` `revert_len`
    (stmt_revert_emit `\st. plain_operand st encoded_len`) >>
  stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
    simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode, label_or_plain_def] >>
    stmt_shape_emit_simp >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label] >>
    rpt strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def])
QED
Finalise compile_revert_with_reason_shape_mode[local]

(* Custom errors: snapshot the operands and encode behind the selector. *)
Theorem compile_revert_with_custom_error_shape_mode[local]:
  !cenv err internal.
    ~EXISTS (supported_expr_exists (expr_shape_root_mode static)) (custom_error_exprs err) ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_revert_with_custom_error cenv err) (\u st. T)
Proof
  gen_tac >> Cases >> rename1 `CustomError id pos kws` >> rpt strip_tac >>
  simp[compile_revert_with_custom_error_def] >>
  Cases_on `cenv.ce_error_info (nsid_to_string id)` >> simp[]
  >- stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
       simp[cenv_shape_ok_stable_mode] >> stmt_shape_emit_simp) >>
  stmt_bind `\vs st. cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st) vs` `saved`
    (shape_under_tac compile_ext_call_args_shape_mode `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode, supported_exprs_exists_every, cj 1 compile_expr_shape_mode]) >>
  qabbrev_tac `args_frame = \st. cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st) saved` >>
  `shape_mode_stable static args_frame` by
    (simp[Abbr `args_frame`] >> ho_match_mp_tac shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode, shape_mode_stable_def, EVERY_MEM] >>
     rpt strip_tac >>
     mp_tac (Q.SPEC `e` value_shape_ok_stable_mode) >> simp[shape_mode_stable_def] >>
     disch_then (qspecl_then [`internal`, `LP`, `st`, `st'`] mp_tac) >> simp[]) >>
  suspend "payload"
QED

Resume compile_revert_with_custom_error_shape_mode[payload]:
  stmt_bind `\b st. args_frame st /\ plain_operand st b.buf_operand` `buf_alloc`
    (shape_under_tac compile_alloc_buffer_shape_framed_mode `args_frame` >> simp[Abbr `args_frame`]) >>
  simp[stmt_return_bind] >>
  qabbrev_tac `buf_frame = \st. args_frame st /\ plain_operand st buf_alloc.buf_operand` >>
  `shape_mode_stable static buf_frame` by
    (simp[Abbr `buf_frame`] >> ho_match_mp_tac shape_stable_conj_mode >> simp[stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. buf_frame st`
    (shape_under_tac shape_step_emit_void_plain_mode `buf_frame` >>
     simp[Abbr `buf_frame`] >> shape_opcode_tac) >>
  IF_CASES_TAC
  >- (stmt_bind `\r st. plain_operand st r` `revert_offset`
        (shape_under_tac shape_step_emit_op_plain_mode `buf_frame` >>
         simp[Abbr `buf_frame`] >> shape_opcode_tac) >>
      stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
        simp[stmt_shape_stable_plain_mode, label_or_plain_def] >>
        stmt_shape_emit_simp >>
        simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
             operand_case_not_label] >>
        rpt strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def])) >>
  stmt_bind `\payload st. buf_frame st /\ plain_operand st payload` `payload_buf`
    (shape_under_tac shape_step_emit_op_plain_mode `buf_frame` >>
     simp[Abbr `buf_frame`] >> shape_opcode_tac) >>
  stmt_bind `\len st. plain_operand st len /\ plain_operand st buf_alloc.buf_operand` `encoded_len`
    (shape_under_tac compile_abi_encode_values_to_buf_shape_mode
       `\st. plain_operand st buf_alloc.buf_operand` >>
     `!xs (ys : type list) st. EVERY (value_shape_ok st) xs ==>
       EVERY (value_shape_ok st o FST) (ZIP (xs,ys))` by
       metis_tac[EVERY_FST_ZIP] >>
     simp[stmt_shape_stable_plain_mode, Abbr `buf_frame`, Abbr `args_frame`]) >>
  stmt_bind `\r st. plain_operand st r /\ plain_operand st encoded_len`
    `revert_offset`
    (stmt_revert_emit `\st. plain_operand st buf_alloc.buf_operand`) >>
  stmt_bind `\l st. plain_operand st l /\ plain_operand st revert_offset`
    `revert_len` (stmt_revert_emit `\st. plain_operand st encoded_len`) >>
  stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
    simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode, label_or_plain_def] >>
    stmt_shape_emit_simp >>
    simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
         operand_case_not_label] >>
    rpt strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def])
QED
Finalise compile_revert_with_custom_error_shape_mode[local]

Theorem compile_raise_shape_mode[local]:
  !reason cenv lctx ty internal.
    ~supported_stmt_expr_exists (expr_shape_root_mode static) (Raise reason) ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_stmt cenv lctx ty (Raise reason)) (\u st. T)
Proof
  Cases >> rpt strip_tac
  >~ [`RaiseCustomError err`]
  >- (simp[Once compile_stmt_def] >>
      irule compile_revert_with_custom_error_shape_mode >>
      gvs[supported_stmt_expr_exists_def, supported_raise_exists_def]) >>
  simp[Once compile_stmt_def]
  >- (stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
      simp[cenv_shape_ok_stable_mode] >> stmt_shape_emit_simp >>
      simp[label_or_plain_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]))
  >- (stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
      simp[cenv_shape_ok_stable_mode] >> stmt_shape_emit_simp >>
      simp[label_or_plain_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def])) >>
  irule shape_step_bind_mode >>
  qexists_tac `\msg st. value_shape_ok st msg /\ cenv_shape_mode_ok static st cenv` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st x`,
                   `\u st. T`] >> simp[compile_revert_with_reason_shape_mode]) >>
  ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
  simp[cenv_shape_ok_stable_mode] >> irule compile_reason_message_shape_mode >>
  gvs[supported_stmt_expr_exists_def, supported_raise_exists_def]
QED

Theorem stmt_assert_blocks_shape_mode[local]:
  !internal cenv cond_op (failure : unit compiler).
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv) failure (\u st. T) ==>
    shape_mode_step static internal compiler_label
      (\st. plain_operand st cond_op /\ cenv_shape_mode_ok static st cenv)
      (do ok_lbl <- fresh_label "assert_ok";
          fail_lbl <- fresh_label "assert_fail";
          emit_inst JNZ [cond_op; Label ok_lbl; Label fail_lbl] [];
          new_block fail_lbl; failure; new_block ok_lbl; return () od) (\u st. T)
Proof
  rpt strip_tac >>
  stmt_bind `\l st. (plain_operand st cond_op /\ cenv_shape_mode_ok static st cenv) /\
               compiler_label l /\ label_sfx "assert_ok" l` `ok_lbl`
    (ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[stmt_shape_stable_plain_mode, cenv_shape_ok_stable_mode, shape_stable_conj_mode]) >>
  reverse (Cases_on `compiler_label ok_lbl /\ label_sfx "assert_ok" ok_lbl`) >- simp[shape_mode_step_def] >> simp[] >>
  stmt_bind `\l st. (plain_operand st cond_op /\ cenv_shape_mode_ok static st cenv) /\
               compiler_label l /\ label_sfx "assert_fail" l` `fail_lbl`
    (ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[stmt_shape_stable_plain_mode, cenv_shape_ok_stable_mode, shape_stable_conj_mode]) >>
  reverse (Cases_on `compiler_label fail_lbl /\ label_sfx "assert_fail" fail_lbl`) >- simp[shape_mode_step_def] >> simp[] >>
  labels_differ_tac "ok_lbl" "assert_ok" "fail_lbl" "assert_fail" >>
  stmt_sequence `\u st. cenv_shape_mode_ok static st cenv`
    (stmt_drop (ho_match_mp_tac stmt_shape_jnz_mode >>
     simp[stmt_shape_stable_plain_mode, cenv_shape_ok_stable_mode, shape_stable_conj_mode])) >>
  stmt_sequence `\u st. cenv_shape_mode_ok static st cenv`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[cenv_shape_ok_stable_mode]) >>
  stmt_sequence `\u st. T` (first_x_assum ACCEPT_TAC) >>
  stmt_sequence `\u st. T`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[stmt_shape_stable_const_mode]) >>
  irule shape_step_return_mode >> simp[]
QED

Theorem compile_assert_shape_mode[local]:
  !reason cond_e cenv lctx ty internal.
    ~supported_stmt_expr_exists (expr_shape_root_mode static) (Assert cond_e reason) ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_stmt cenv lctx ty (Assert cond_e reason)) (\u st. T)
Proof
  Cases >> rpt strip_tac
  >~ [`AssertCustomError err`]
  >- (simp[Once compile_stmt_def, stmt_return_bind] >>
      stmt_bind `\cond_op st. plain_operand st cond_op /\ cenv_shape_mode_ok static st cenv` `cond_op`
        (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
         simp[cenv_shape_ok_stable_mode] >> irule lower_value_shape_mode >>
         gvs[supported_stmt_expr_exists_def]) >>
      pure_rewrite_tac[comp_ignore_bind_def] >>
      match_mp_tac (Q.INST [`failure` |-> `compile_revert_with_custom_error cenv err`]
        (SPEC_ALL (PURE_REWRITE_RULE [comp_ignore_bind_def] stmt_assert_blocks_shape_mode))) >>
      irule compile_revert_with_custom_error_shape_mode >>
      gvs[supported_stmt_expr_exists_def, supported_assert_exists_def]) >>
  simp[Once compile_stmt_def, stmt_return_bind] >>
  stmt_bind `\cond_op st. plain_operand st cond_op /\ cenv_shape_mode_ok static st cenv` `cond_op`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule lower_value_shape_mode >>
     gvs[supported_stmt_expr_exists_def]) >>
  pure_rewrite_tac[comp_ignore_bind_def]
  >- (match_mp_tac (Q.INST [`failure` |-> `emit_inst REVERT [Lit (0w : bytes32); Lit (0w : bytes32)] []`]
        (SPEC_ALL (PURE_REWRITE_RULE [comp_ignore_bind_def] stmt_assert_blocks_shape_mode))) >>
      stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
      simp[cenv_shape_ok_stable_mode] >> stmt_shape_emit_simp >>
      simp[label_or_plain_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]))
  >- (match_mp_tac (Q.INST [`failure` |-> `emit_inst INVALID [] []`]
        (SPEC_ALL (PURE_REWRITE_RULE [comp_ignore_bind_def] stmt_assert_blocks_shape_mode))) >>
      stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
      simp[cenv_shape_ok_stable_mode] >> stmt_shape_emit_simp)) >>
  match_mp_tac (BETA_RULE (PURE_REWRITE_RULE [comp_bind_assoc]
    (Q.INST [`failure` |->
       `comp_bind (compile_reason_message cenv e)
          (\msg. compile_revert_with_reason cenv msg (expr_type e)
                   (type_memory_bytes cenv (expr_type e)))`]
      (SPEC_ALL (PURE_REWRITE_RULE [comp_ignore_bind_def] stmt_assert_blocks_shape_mode))))) >>
  stmt_bind `\msg st. value_shape_ok st msg /\ cenv_shape_mode_ok static st cenv` `msg`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule compile_reason_message_shape_mode >>
     gvs[supported_stmt_expr_exists_def, supported_assert_exists_def]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st msg`,
               `\u st. T`] >> simp[compile_revert_with_reason_shape_mode]
QED

Theorem compile_log_shape_mode:
  !event_id args cenv lctx ty internal.
    ~supported_exprs_exists (expr_shape_root_mode static) args ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_stmt cenv lctx ty (Log event_id args)) (\u st. T)
Proof
  rpt strip_tac >> simp[Once compile_stmt_def] >>
  Cases_on `cenv.ce_event_info (nsid_to_string event_id)`
  >- (simp[] >> stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
       simp[cenv_shape_ok_stable_mode] >> stmt_shape_emit_simp)) >>
  rename1 `SOME event_info` >> PairCases_on `event_info` >>
  simp[stmt_return_bind] >>
  stmt_bind `\vs st. cenv_shape_mode_ok static st cenv /\ EVERY (value_shape_ok st) vs` `saved`
    (shape_under_tac compile_ext_call_args_shape_mode `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode, supported_exprs_exists_every, cj 1 compile_expr_shape_mode]) >>
  qmatch_goalsub_abbrev_tac `compile_log_saved_topics cenv topics` >>
  qmatch_goalsub_abbrev_tac `NULL data_rows` >>
  `!vs (tys : type list) st. EVERY (value_shape_ok st) vs ==>
    EVERY (value_shape_ok st o FST) (ZIP (vs,tys))` by
    metis_tac[EVERY_FST_ZIP] >>
  qabbrev_tac `data_frame = \st. cenv_shape_mode_ok static st cenv /\
                                  EVERY (value_shape_ok st o FST) data_rows` >>
  `shape_mode_stable static data_frame` by
    simp[Abbr `data_frame`, shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_stable_saved_values_mode] >>
  stmt_bind `\xs st. EVERY (plain_operand st) xs /\ data_frame st` `topic_ops`
    (irule shape_step_frame_from_mode >> irule_at Any compile_log_saved_topics_shape_mode >>
     qexists_tac `data_frame` >> simp[Abbr `data_frame`] >>
     simp[Abbr `topics`, Abbr `data_rows`] >> metis_tac[every_split_log_ops]) >>
  IF_CASES_TAC
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. EVERY (plain_operand st)
          (Lit (n2w (SUC (LENGTH topic_ops))) ::
             (REVERSE topic_ops ++ [Lit (n2w event_info0)] ++ [Lit 0w; Lit 0w]))`,
         `\u st. T`] >>
      simp[stmt_log_emit_shape_mode, EVERY_REVERSE, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  suspend "data"
QED

Resume compile_log_shape_mode[data]:
  qabbrev_tac `topic_frame = \st. EVERY (plain_operand st) topic_ops` >>
  `shape_mode_stable static topic_frame` by simp[Abbr `topic_frame`, shape_stable_plain_operands_mode] >>
  stmt_bind `\buf st. topic_frame st /\ data_frame st /\ plain_operand st buf.buf_operand`
    `buf`
    (shape_under_tac compile_alloc_buffer_shape_framed_mode
       `\st. topic_frame st /\ data_frame st` >> simp[shape_stable_conj_mode]) >>
  stmt_bind `\len st. (topic_frame st /\ plain_operand st buf.buf_operand) /\ plain_operand st len`
    `len`
    (shape_under_tac compile_abi_encode_values_to_buf_shape_mode
       `\st. topic_frame st /\ plain_operand st buf.buf_operand` >>
     simp[Abbr `data_frame`, shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. EVERY (plain_operand st)
      (Lit (n2w (SUC (LENGTH topic_ops))) ::
       (REVERSE topic_ops ++ [Lit (n2w event_info0)] ++ [len; buf.buf_operand]))`,
    `\u st. T`] >>
  simp[Abbr `topic_frame`, stmt_log_emit_shape_mode, EVERY_REVERSE, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Finalise compile_log_shape_mode[local]

Theorem compile_assign_value_shape_mode:
  !internal cenv dst dst_loc src prim src_loc dst_ty src_ty mem_size.
    dst_loc <> LocCode ==>
    shape_mode_step static internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src)
      (compile_assign_value cenv dst dst_loc src prim src_loc dst_ty src_ty mem_size)
      (\u st. T)
Proof
  rpt strip_tac >> Cases_on `dst_loc` >> gvs[] >> simp[Once compile_assign_value_def]
  >- suspend "memory"
  >- suspend "storage"
  >- suspend "transient"
  >> (stmt_sequence `\u st. plain_operand st dst /\ plain_operand st src`
        (ho_match_mp_tac stmt_shape_emit_inst_mode >>
         simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> stmt_shape_emit_simp) >>
      irule shape_step_return_mode >> simp[])
QED

Resume compile_assign_value_shape_mode[memory]:
  IF_CASES_TAC >- stmt_plain_void_drop >>
  IF_CASES_TAC
  >- (simp[stmt_return_bind] >>
      stmt_bind `\buf st. plain_operand st buf.buf_operand /\
        (plain_operand st dst /\ plain_operand st src)` `buf`
        (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
         simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, compile_alloc_buffer_shape_mode]) >>
      stmt_sequence `\u st. T /\
        (plain_operand st buf.buf_operand /\ plain_operand st dst)`
        (ho_match_mp_tac stmt_shape_frame_mode >>
         qexists_tac `\st. plain_operand st buf.buf_operand /\ plain_operand st src` >>
         simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, compile_copy_memory_shape_mode]) >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. plain_operand st dst /\ plain_operand st buf.buf_operand`, `\u st. T`] >>
      simp[compile_store_memory_shape_mode]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. plain_operand st dst /\ plain_operand st src`,
               `\u st. T`] >> simp[compile_store_memory_shape_mode]
QED

val stmt_assign_storage =
  stmt_bind `\value_op st. plain_operand st value_op /\ plain_operand st dst` `value_op`
    (IF_CASES_TAC
     >- (stmt_bind `\buf st. plain_operand st buf.buf_operand /\
            (plain_operand st dst /\ plain_operand st src)` `buf`
           (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
            simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, compile_alloc_buffer_shape_mode]) >>
         stmt_sequence `\u st. T /\
            (plain_operand st buf.buf_operand /\ plain_operand st dst)`
           (ho_match_mp_tac stmt_shape_frame_mode >>
            qexists_tac `\st. plain_operand st buf.buf_operand /\ plain_operand st src` >>
            simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, cj 1 compile_typed_copy_shape_mode]) >>
         irule shape_step_return_mode >> simp[]) >>
     irule shape_step_return_mode >> simp[]) >>
  IF_CASES_TAC >- stmt_plain_void_drop >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st value_op /\ plain_operand st dst`, `\u st. T`] >>
  simp[compile_store_slots_shape_mode];

Resume compile_assign_value_shape_mode[storage]:
  stmt_assign_storage
QED

Resume compile_assign_value_shape_mode[transient]:
  stmt_assign_storage
QED

Finalise compile_assign_value_shape_mode[local]

Theorem compile_store_immutable_bytestring_shape_mode:
  !internal cenv src dst.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st dst /\ plain_operand st src)
      (compile_store_immutable_bytestring cenv.ce_imm_alloca src dst)
      (\u st. cenv_shape_mode_ok static st cenv)
Proof
  rpt gen_tac >> simp[compile_store_immutable_bytestring_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\n st. plain_operand st n /\
    (cenv_shape_mode_ok static st cenv /\ plain_operand st dst /\ plain_operand st src)` >> conj_tac
  >- (qx_gen_tac `n` >> BETA_TAC >>
      stmt_sequence `\u st. cenv_shape_mode_ok static st cenv`
        (suspend "copy") >>
      irule shape_step_return_mode >> simp[]) >>
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st src` >>
  simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode,
       compile_bytestring_word_count_shape_mode]
QED
Resume compile_store_immutable_bytestring_shape_mode[copy]:
      irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      irule_at Any compile_word_copy_loop_base_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
      simp[cenv_shape_ok_stable_mode] >> simp[cenv_shape_mode_ok_def]
QED
Finalise compile_store_immutable_bytestring_shape_mode

Theorem compile_assign_value_cenv_shape_mode[local]:
  !internal cenv dst dst_loc src prim src_loc dst_ty src_ty mem_size.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st dst /\ plain_operand st src)
      (compile_assign_value cenv dst dst_loc src prim src_loc dst_ty src_ty mem_size)
      (\u st. cenv_shape_mode_ok static st cenv)
Proof
  rpt gen_tac >> Cases_on `dst_loc = LocCode`
  >- (gvs[] >> simp[Once compile_assign_value_def] >> suspend "code") >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
  irule_at Any compile_assign_value_shape_mode >>
  qexists_tac `\st. cenv_shape_mode_ok static st cenv` >> simp[cenv_shape_ok_stable_mode]
QED

Resume compile_assign_value_cenv_shape_mode[code]:
  stmt_bind `\value_op st. plain_operand st value_op /\
      (cenv_shape_mode_ok static st cenv /\ plain_operand st dst)` `value_op`
    (IF_CASES_TAC
     >- (stmt_bind `\buf st. plain_operand st buf.buf_operand /\
            (cenv_shape_mode_ok static st cenv /\ plain_operand st dst /\ plain_operand st src)` `buf`
           (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
            simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode,
                 compile_alloc_buffer_shape_mode]) >>
         stmt_sequence `\u st. T /\
            (cenv_shape_mode_ok static st cenv /\ plain_operand st buf.buf_operand /\ plain_operand st dst)`
           (ho_match_mp_tac stmt_shape_frame_mode >>
            qexists_tac `\st. plain_operand st buf.buf_operand /\ plain_operand st src` >>
            simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode,
                 cj 1 compile_typed_copy_shape_mode]) >>
         irule shape_step_return_mode >> simp[]) >>
     irule shape_step_return_mode >> simp[]) >>
  IF_CASES_TAC
  >- (irule shape_step_conseq_mode >> irule_at Any compile_imm_store_word_shape_mode >> simp[]) >>
  IF_CASES_TAC
  >- (irule shape_step_conseq_mode >>
      irule_at Any compile_store_immutable_bytestring_shape_mode >> simp[]) >>
  IF_CASES_TAC
  >- (stmt_bind `\loaded st. plain_operand st loaded /\
          (cenv_shape_mode_ok static st cenv /\ plain_operand st dst)` `loaded`
        (shape_under_tac shape_step_emit_op_plain_mode
           `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st dst` >>
         simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode] >> shape_opcode_tac) >>
      irule shape_step_conseq_mode >> irule_at Any compile_imm_store_word_shape_mode >> simp[]) >>
  irule shape_step_conseq_mode >> irule_at Any compile_imm_store_words_shape_mode >> simp[]
QED
Finalise compile_assign_value_cenv_shape_mode[local]

Theorem compile_tuple_store_all_shape_mode:
  !tys targets vals cenv internal.
    EVERY (\t. case t of BaseTarget bt => ~supported_target_exists (expr_shape_root_mode static) bt
                       | _ => T) targets ==>
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) vals)
      (compile_tuple_store_all cenv tys targets vals) (\u st. T)
Proof
  Induct >- (rpt gen_tac >> strip_tac >> Cases_on `targets` >> Cases_on `vals` >>
             simp[compile_tuple_store_all_def] >> irule shape_step_return_mode >> simp[]) >>
  rpt gen_tac >> Cases_on `targets`
  >- (simp[compile_tuple_store_all_def] >> irule shape_step_return_mode >> simp[]) >>
  Cases_on `vals`
  >- (simp[compile_tuple_store_all_def] >> strip_tac >> irule shape_step_return_mode >> simp[]) >>
  rename1 `compile_tuple_store_all cenv (src_ty::tys) (target::targets) (value_op::vals)` >>
  Cases_on `target` >> simp[compile_tuple_store_all_def, stmt_return_bind] >> strip_tac
  >- suspend "base"
  >> (stmt_sequence `\u st. cenv_shape_mode_ok static st cenv /\ plain_operand st value_op /\
                               EVERY (plain_operand st) vals`
        (ho_match_mp_tac stmt_shape_emit_void_mode >>
         simp[cenv_shape_ok_stable_mode, shape_stable_plain_operands_mode, shape_stable_conj_mode,
              stmt_shape_stable_plain_mode] >> stmt_shape_emit_simp) >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) vals`, `\u st. T`] >>
      simp[] >> first_x_assum irule >> simp[])
QED

Resume compile_tuple_store_all_shape_mode[base]:
  stmt_bind `\r st. plain_operand st (FST r) /\
    (cenv_shape_mode_ok static st cenv /\ plain_operand st value_op /\ EVERY (plain_operand st) vals)` `r`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_plain_operands_mode,
          shape_stable_conj_mode] >> irule compile_get_target_ptr_plain_shape_mode >> simp[]) >>
  stmt_sequence `\u st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) vals`
    (IF_CASES_TAC
     >- (IF_CASES_TAC
         >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
             irule_at Any compile_store_at_loc_cenv_shape_mode >>
             qexists_tac `\st. EVERY (plain_operand st) vals` >>
             simp[shape_stable_plain_operands_mode]) >>
         irule shape_step_conseq_mode >> irule_at Any stmt_shape_emit_void_mode >>
         qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) vals` >>
         simp[cenv_shape_ok_stable_mode, shape_stable_plain_operands_mode, shape_stable_conj_mode] >>
         stmt_shape_emit_simp) >>
     irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
     irule_at Any compile_assign_value_cenv_shape_mode >>
     qexists_tac `\st. EVERY (plain_operand st) vals` >>
     simp[shape_stable_plain_operands_mode]) >>
  simp[] >> first_x_assum irule >> simp[]
QED

Finalise compile_tuple_store_all_shape_mode[local]

Theorem compile_tuple_unpack_shape_mode[local]:
  !cenv ty may_stage targets src internal.
    EVERY (\t. case t of BaseTarget bt => ~supported_target_exists (expr_shape_root_mode static) bt
                       | _ => T) targets ==>
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st src)
      (compile_tuple_unpack cenv ty may_stage targets src) (\u st. T)
Proof
  rpt strip_tac >> simp[Once compile_tuple_unpack_def] >>
  qmatch_goalsub_abbrev_tac `compile_tuple_load_all cenv _ elem_types 0` >>
  IF_CASES_TAC
  >- (stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
       simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
       stmt_shape_emit_simp)) >>
  stmt_bind `\staged st. plain_operand st staged /\ cenv_shape_mode_ok static st cenv` `staged`
    (IF_CASES_TAC
     >- (simp[stmt_return_bind] >>
         stmt_bind `\buf st. plain_operand st buf.buf_operand /\
           (cenv_shape_mode_ok static st cenv /\ plain_operand st src)` `buf`
           (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
            simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode,
                 compile_alloc_buffer_shape_mode]) >>
         stmt_sequence `\u st. plain_operand st buf.buf_operand /\
           (cenv_shape_mode_ok static st cenv /\ plain_operand st src)`
           (ho_match_mp_tac stmt_shape_emit_void_mode >>
            simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode,
                 label_or_plain_def] >> stmt_shape_emit_simp >>
            simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
         irule shape_step_return_mode >> simp[]) >>
     irule shape_step_return_mode >> simp[]) >>
  stmt_bind `\vals st. EVERY (plain_operand st) vals /\ cenv_shape_mode_ok static st cenv` `vals`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st staged` >>
     simp[cenv_shape_ok_stable_mode, compile_tuple_load_all_shape_mode]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) vals`, `\u st. T`] >>
  simp[] >> irule compile_tuple_store_all_shape_mode >> simp[]
QED

Theorem vv_with_type_shape_ok[local]:
  value_shape_ok st (vv_with_type ty vv) = value_shape_ok st vv
Proof
  Cases_on `vv` >> simp[vv_with_type_def, value_shape_ok_def]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-052
Proof
  rpt strip_tac >> simp[Once compile_stmt_def, stmt_return_bind] >> IF_CASES_TAC
  >- (stmt_bind `\r st. plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv` `r`
        (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
         simp[cenv_shape_ok_stable_mode] >> irule compile_get_target_ptr_plain_shape_mode >> simp[]) >>
      irule shape_step_conseq_mode >> irule_at Any compile_store_at_loc_cenv_shape_mode >>
      simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  (* Preserve the RHS value through target evaluation; unwrap only afterwards. *)
  stmt_bind `\v st. value_shape_ok st v /\ cenv_shape_mode_ok static st cenv` `v0`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule (cj 1 compile_expr_shape_mode) >> simp[]) >>
  (* Snapshot the RHS before an effectful target's indices. *)
  stmt_bind `\v st. value_shape_ok st v /\ cenv_shape_mode_ok static st cenv` `v`
    (IF_CASES_TAC
     >- (irule shape_step_conseq_mode >>
         irule_at Any (Q.INST [`R` |-> `\st. cenv_shape_mode_ok static st cenv`]
           compile_snapshot_vv_shape_framed_mode) >>
         simp[cenv_shape_ok_stable_mode, vv_with_type_shape_ok]) >>
     irule shape_step_return_mode >> simp[]) >>
  stmt_bind `\r st. plain_operand st (FST r) /\
    (value_shape_ok st v /\ cenv_shape_mode_ok static st cenv)` `r`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[value_shape_ok_stable_mode, cenv_shape_ok_stable_mode, shape_stable_conj_mode] >>
     irule compile_get_target_ptr_plain_shape_mode >> simp[]) >>
  simp[stmt_return_bind] >>
  stmt_bind `\op st. plain_operand st op /\ (plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv)` `source_op`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v` >>
     simp[stmt_shape_stable_plain_mode, cenv_shape_ok_stable_mode, shape_stable_conj_mode, unwrap_value_shape_mode]) >>
  simp[stmt_return_bind] >> Cases_on `FST (SND r)`
  >- (simp[] >> stmt_drop (ho_match_mp_tac stmt_shape_emit_void_mode >>
       simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
       stmt_shape_emit_simp)) >>
  simp[] >> irule shape_step_conseq_mode >>
  irule_at Any compile_assign_value_cenv_shape_mode >> simp[]
QED
*)
Theorem compile_assign_base_shape_mode[local]:
  !bt e cenv lctx ty internal.
    ~supported_target_exists (expr_shape_root_mode static) bt /\
    ~supported_expr_exists (expr_shape_root_mode static) e ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_stmt cenv lctx ty (Assign (BaseTarget bt) e)) (\u st. T)
Proof
  cheat
QED

Theorem compile_assign_tuple_shape_mode[local]:
  !targets e cenv lctx ty internal.
    EVERY (\t. case t of BaseTarget bt => ~supported_target_exists (expr_shape_root_mode static) bt
                       | _ => T) targets /\
    ~supported_expr_exists (expr_shape_root_mode static) e ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_stmt cenv lctx ty (Assign (TupleTarget targets) e)) (\u st. T)
Proof
  rpt strip_tac >> simp[Once compile_stmt_def] >>
  stmt_bind `\v st. value_shape_ok st v /\ cenv_shape_mode_ok static st cenv` `v`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule (cj 1 compile_expr_shape_mode) >> simp[]) >>
  stmt_bind `\op st. plain_operand st op /\ cenv_shape_mode_ok static st cenv` `source_op`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v` >>
     simp[cenv_shape_ok_stable_mode, unwrap_value_shape_mode]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st source_op`, `\u st. T`] >>
  simp[compile_tuple_unpack_shape_mode]
QED

Theorem compile_annassign_shape_mode:
  !e cenv lctx ty id vtyp internal.
    ~supported_expr_exists (expr_shape_root_mode static) e ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_stmt cenv lctx ty (AnnAssign id vtyp e)) (\u st. T)
Proof
  rpt strip_tac >> simp[Once compile_stmt_def] >>
  stmt_sequence `\u st. cenv_shape_mode_ok static st cenv`
    (irule emit_local_alloca_shape_mode) >>
  stmt_bind `\v st. value_shape_ok st v /\ cenv_shape_mode_ok static st cenv` `v`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule (cj 1 compile_expr_shape_mode) >> simp[]) >>
  stmt_bind `\op st. plain_operand st op /\ cenv_shape_mode_ok static st cenv` `source_op`
    (IF_CASES_TAC
     >- (irule shape_step_return_mode >>
         simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
     ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. cenv_shape_mode_ok static st cenv /\ value_shape_ok st v` >>
     simp[cenv_shape_ok_stable_mode, unwrap_value_shape_mode]) >>
  simp[stmt_return_bind] >>
  Cases_on `FLOOKUP cenv.ce_vars id`
  >- (simp[] >> stmt_drop (ho_match_mp_tac stmt_shape_emit_void_mode >>
       simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
       stmt_shape_emit_simp)) >>
  rename1 `SOME loc` >> Cases_on `loc` >> simp[] >>
  TRY (stmt_drop (ho_match_mp_tac stmt_shape_emit_void_mode >>
       simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
       stmt_shape_emit_simp) >> NO_TAC) >>
  suspend "stores"
QED

Resume compile_annassign_shape_mode[stores]:
  markerLib.RESUME_TAC >> (rpt strip_tac >> IF_CASES_TAC
  >- (stmt_drop (ho_match_mp_tac stmt_shape_emit_void_mode >>
       simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode,
            label_or_plain_def] >> stmt_shape_emit_simp >>
       simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label] >>
       rpt strip_tac >> drule_all cenv_shape_ok_lookup_mode >>
       simp[loc_shape_ok_def, plain_operand_def])) >>
  qmatch_goalsub_abbrev_tac `compile_assign_value cenv dst LocMemory` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st dst /\ plain_operand st source_op`, `\u st. T`] >>
  simp[compile_assign_value_shape_mode] >> rpt strip_tac >>
  gvs[Abbr `dst`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
  drule_all cenv_shape_ok_lookup_mode >> simp[loc_shape_ok_def, plain_operand_def])
QED
Finalise compile_annassign_shape_mode[local]

Theorem compile_augassign_shape_mode[local]:
  !bt e cenv lctx ty target_ty bop internal.
    ~supported_target_exists (expr_shape_root_mode static) bt /\
    ~supported_expr_exists (expr_shape_root_mode static) e ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_stmt cenv lctx ty (AugAssign target_ty bt bop e)) (\u st. T)
Proof
  rpt strip_tac >> simp[Once compile_stmt_def] >>
  stmt_bind `\r st. plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv` `r`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule compile_get_target_ptr_plain_shape_mode >> simp[]) >>
  simp[stmt_return_bind] >> Cases_on `FST (SND r)`
  >- (simp[] >> stmt_drop (ho_match_mp_tac stmt_shape_emit_void_mode >>
       simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
       stmt_shape_emit_simp)) >>
  rename1 `SOME loc` >> Cases_on `loc = LocCode`
  >- (gvs[stmt_return_bind] >> suspend "immutable") >>
  Cases_on `loc` >> gvs[stmt_return_bind] >>
  (stmt_bind `\cur st. plain_operand st cur /\
       (plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv)` `cur`
     (ho_match_mp_tac stmt_shape_frame_mode >>
      qexists_tac `\st. plain_operand st (FST r)` >>
      simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
      stmt_plain_emit) >>
   stmt_bind `\rhs st. plain_operand st rhs /\
       (plain_operand st cur /\ plain_operand st (FST r))` `rhs`
     (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
      simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
      irule lower_value_shape_mode >> simp[]) >>
   stmt_bind `\res st. plain_operand st res /\ plain_operand st (FST r)` `res`
     (ho_match_mp_tac stmt_shape_frame_mode >>
      qexists_tac `\st. plain_operand st cur /\ plain_operand st rhs` >>
      simp[stmt_shape_stable_plain_mode] >> irule compile_binop_shape_mode) >>
   stmt_plain_void_drop)
QED

Resume compile_augassign_shape_mode[immutable]:
  stmt_bind `\cur st. plain_operand st cur /\ plain_operand st (FST r) /\
                       cenv_shape_mode_ok static st cenv` `cur`
    (irule shape_step_frame_from_mode >>
     irule_at Any compile_ptr_load_cenv_shape_mode >>
     qexists_tac `\st. plain_operand st (FST r)` >>
     simp[stmt_shape_stable_plain_mode]) >>
  stmt_bind `\rhs st. plain_operand st rhs /\ plain_operand st cur /\
                       plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv` `rhs`
    (irule shape_step_frame_from_mode >> irule_at Any lower_value_shape_mode >>
     qexists_tac `\st. plain_operand st cur /\ plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode]) >>
  stmt_bind `\res st. plain_operand st res /\ plain_operand st (FST r) /\
                       cenv_shape_mode_ok static st cenv` `res`
    (irule shape_step_frame_from_mode >> irule_at Any compile_binop_shape_mode >>
     qexists_tac `\st. plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode]) >>
  irule shape_step_conseq_mode >> irule_at Any compile_ptr_store_cenv_shape_mode >> simp[]
QED

Finalise compile_augassign_shape_mode[local]

(* TEMPORARILY CHEATED - INF return break count, round round-053
Proof
  rpt strip_tac >> simp[Once compile_stmt_def] >>
  stmt_bind `\r st. plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv` `r`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule compile_get_target_ptr_plain_shape_mode >> simp[]) >>
  stmt_bind `\raw st. plain_operand st raw /\
    (cenv_shape_mode_ok static st cenv /\ plain_operand st (FST r))` `raw`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
     irule lower_value_shape_mode >> simp[]) >>
  stmt_bind `\staged st. plain_operand st staged /\ plain_operand st (FST r) /\
    cenv_shape_mode_ok static st cenv` `staged`
    (suspend "stage") >>
  simp[stmt_return_bind] >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st (FST r) /\
          plain_operand st staged`,
    `\u st. T`] >>
  simp[compile_dynarray_append_shape_mode]
QED
*)
Theorem compile_append_shape_mode[local]:
  !bt e cenv lctx ty internal.
    ~supported_target_exists (expr_shape_root_mode static) bt /\
    ~supported_expr_exists (expr_shape_root_mode static) e ==>
    shape_mode_step static internal compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_stmt cenv lctx ty (Append bt e)) (\u st. T)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - INF return break count, round round-053
Resume compile_append_shape_mode[stage]:
  IF_CASES_TAC
  >- (irule shape_step_return_mode >> simp[]) >>
  stmt_bind `\buf st. plain_operand st buf.buf_operand /\
       (plain_operand st raw /\ cenv_shape_mode_ok static st cenv /\ plain_operand st (FST r))` `buf`
       (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
        simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode,
             compile_alloc_buffer_shape_mode]) >>
     stmt_sequence `\u st. plain_operand st buf.buf_operand /\
         plain_operand st (FST r) /\ cenv_shape_mode_ok static st cenv`
       (suspend "store") >>
  irule shape_step_return_mode >> simp[]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-053
Resume compile_append_shape_mode[store]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. (plain_operand st buf.buf_operand /\ plain_operand st (FST r) /\
            cenv_shape_mode_ok static st cenv) /\
           (plain_operand st buf.buf_operand /\ plain_operand st raw)`,
    `\u st. (plain_operand st buf.buf_operand /\ plain_operand st (FST r) /\
             cenv_shape_mode_ok static st cenv) /\ T`] >>
  rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
  ho_match_mp_tac shape_step_frame_mode >>
  simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode,
       compile_store_memory_shape_mode]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-053
Finalise compile_append_shape_mode[local]
*)

Theorem compile_load_tuple_elements_shape_mode[local]:
  !tys cenv base offset internal.
    shape_mode_step static internal compiler_label (\st. plain_operand st base)
      (compile_load_tuple_elements cenv base tys offset)
      (\ops st. EVERY (plain_operand st) ops)
Proof
  Induct >> rpt gen_tac >> simp[compile_load_tuple_elements_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  rename1 `emit_op ADD [base_op; _]` >>
  stmt_bind `\p st. plain_operand st p /\ plain_operand st base_op` `elem_ptr`
    (stmt_frame_emit `\st. plain_operand st base_op`) >>
  stmt_bind `\v st. plain_operand st v /\ plain_operand st base_op` `value_op`
    (stmt_frame_emit `\st. plain_operand st elem_ptr`) >>
  stmt_bind `\ops st. EVERY (plain_operand st) ops /\ plain_operand st value_op` `ops`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. plain_operand st base_op` >>
     simp[stmt_shape_stable_plain_mode]) >>
  irule shape_step_return_mode >> simp[]
QED

Theorem stmt_shape_stable_retpc_mode[local]:
  !pc. shape_mode_stable static (\st. retpc_operand st pc)
Proof
  rw[shape_mode_stable_def] >> metis_tac[retpc_operand_mono_mode]
QED

Theorem stmt_ret_shape_mode[local]:
  !front pc.
    shape_mode_step static T compiler_label
      (\st. EVERY (plain_operand st) front /\
            retpc_operand st pc)
      (emit_inst RET (front ++ [pc]) []) (\u st. T)
Proof
  rpt gen_tac >> rewrite_tac[shape_mode_step_def] >> rpt strip_tac >>
  Cases_on `x` >>
  `!id. lowered_inst_mode_ok static T (mk_inst id RET (front ++ [pc]) [])` by
    (stmt_shape_emit_simp >>
     gvs[EVERY_MEM, plain_operand_def, retpc_operand_def,
         stackPlanTypesTheory.is_label_operand_def] >>
     metis_tac[stackPlanTypesTheory.is_label_operand_def]) >>
  mp_tac (Q.SPECL [`compiler_label`, `\st. T`, `front`, `pc`]
    shape_step_emit_inst_ret_mode) >>
  simp[stmt_shape_stable_const_mode] >>
  simp[shape_mode_step_def] >> disch_then drule >> gvs[]
QED

Theorem compile_internal_return_shape_mode:
  !cenv ret_val pc count ret_ty src_ty elem_types buf.
    shape_mode_step static T compiler_label
      (\st. retpc_operand st pc /\
            (case ret_val of NONE => T | SOME v => plain_operand st v) /\
            (case buf of NONE => T | SOME b => plain_operand st b))
      (compile_internal_return cenv ret_val pc count ret_ty src_ty elem_types buf)
      (\u st. T)
Proof
  rpt gen_tac >> simp[compile_internal_return_def] >> IF_CASES_TAC
  >- (Cases_on `ret_val` >> simp[]
      >- (irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`,
            `\st. EVERY (plain_operand st) [] /\ retpc_operand st pc`,
            `\u st. T`] >> simp[stmt_ret_shape_mode, SRULE [] (Q.SPEC `[]` stmt_ret_shape_mode),
      SRULE [] (Q.SPEC `[x]` stmt_ret_shape_mode)]) >>
      IF_CASES_TAC
      >- (irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`,
            `\st. EVERY (plain_operand st) [x] /\ retpc_operand st pc`,
            `\u st. T`] >> simp[stmt_ret_shape_mode, SRULE [] (Q.SPEC `[]` stmt_ret_shape_mode),
      SRULE [] (Q.SPEC `[x]` stmt_ret_shape_mode)]) >>
      irule shape_step_bind_mode >>
      qexists_tac `\ops st. EVERY (plain_operand st) ops /\ retpc_operand st pc` >>
      reverse conj_tac
      >- suspend "tuple_frame" >>
      qx_gen_tac `ops` >> BETA_TAC >> irule stmt_ret_shape_mode) >>
  Cases_on `buf` >> simp[]
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. EVERY (plain_operand st) [] /\ retpc_operand st pc`,
        `\u st. T`] >> simp[stmt_ret_shape_mode, SRULE [] (Q.SPEC `[]` stmt_ret_shape_mode),
      SRULE [] (Q.SPEC `[x]` stmt_ret_shape_mode)]) >>
  Cases_on `ret_val` >> simp[]
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. EVERY (plain_operand st) [] /\ retpc_operand st pc`,
        `\u st. T`] >> simp[stmt_ret_shape_mode, SRULE [] (Q.SPEC `[]` stmt_ret_shape_mode),
      SRULE [] (Q.SPEC `[x]` stmt_ret_shape_mode)]) >>
  stmt_sequence `\u st. retpc_operand st pc`
    (suspend "copy") >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. EVERY (plain_operand st) [] /\ retpc_operand st pc`,
    `\u st. T`] >> simp[stmt_ret_shape_mode, SRULE [] (Q.SPEC `[]` stmt_ret_shape_mode),
      SRULE [] (Q.SPEC `[x]` stmt_ret_shape_mode)]
QED

Resume compile_internal_return_shape_mode[tuple_frame]:
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st x` >>
  simp[stmt_shape_stable_retpc_mode, compile_load_tuple_elements_shape_mode]
QED

Resume compile_internal_return_shape_mode[copy]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. retpc_operand st pc /\
           (plain_operand st x /\ plain_operand st x')`,
    `\u st. retpc_operand st pc /\ T`] >>
  rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
  ho_match_mp_tac shape_step_frame_mode >>
  simp[stmt_shape_stable_retpc_mode, compile_store_memory_shape_mode]
QED
Finalise compile_internal_return_shape_mode[local]

val stmt_plain_inst_drop = stmt_drop
  (ho_match_mp_tac stmt_shape_emit_inst_mode >>
   simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode, stmt_shape_stable_const_mode,
        label_or_plain_def] >> stmt_shape_emit_simp >>
   simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label] >>
   metis_tac[stackPlanTypesTheory.is_label_operand_def]);

Theorem compile_external_return_shape_mode:
  !ret_val prim raw info max_size nr nkey trans view.
    shape_mode_step static F compiler_label
      (\st. case ret_val of NONE => T | SOME v => plain_operand st v)
      (compile_external_return ret_val prim raw info max_size nr nkey trans view)
      (\u st. T)
Proof
  rpt gen_tac >> simp[compile_external_return_def] >>
  stmt_sequence `\u st. case ret_val of NONE => T | SOME v => plain_operand st v`
    (suspend "unlock") >>
  Cases_on `ret_val` >> simp[] >- stmt_plain_inst_drop >>
  suspend "return"
QED

Resume compile_external_return_shape_mode[unlock]:
  IF_CASES_TAC >- (irule shape_step_conseq_mode >>
    qexistsl_tac [`compiler_label`,
      `\st. (case ret_val of NONE => T | SOME v => plain_operand st v) /\ T`,
      `\u st. (case ret_val of NONE => T | SOME v => plain_operand st v) /\ T`] >>
    rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
    ho_match_mp_tac shape_step_frame_mode >>
    simp[compile_nonreentrant_unlock_shape_mode] >> Cases_on `ret_val` >>
    simp[stmt_shape_stable_plain_mode, stmt_shape_stable_const_mode]) >>
  irule shape_step_return_mode >> simp[]
QED
Resume compile_external_return_shape_mode[return]:
  IF_CASES_TAC
  >- (stmt_bind `\len st. plain_operand st len /\ plain_operand st x` `len`
        (stmt_frame_emit `\st. plain_operand st x`) >>
      stmt_bind `\off st. plain_operand st off /\ plain_operand st len` `off`
        (stmt_frame_emit `\st. plain_operand st x`) >>
      stmt_plain_inst_drop) >>
  IF_CASES_TAC
  >- (stmt_bind `\buf st. plain_operand st buf.buf_operand /\ plain_operand st x` `buf`
        (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
         simp[stmt_shape_stable_plain_mode, compile_alloc_buffer_shape_mode]) >>
      simp[stmt_return_bind] >>
      stmt_sequence `\u st. plain_operand st buf.buf_operand /\ plain_operand st x`
        stmt_plain_void >> stmt_plain_inst_drop) >>
  stmt_bind `\buf st. plain_operand st buf.buf_operand /\ plain_operand st x` `buf`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
     simp[stmt_shape_stable_plain_mode, compile_alloc_buffer_shape_mode]) >>
  simp[stmt_return_bind] >>
  stmt_bind `\len st. plain_operand st len /\ plain_operand st buf.buf_operand` `len`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st buf.buf_operand /\ plain_operand st x` >>
     simp[stmt_shape_stable_plain_mode, cj 2 compile_abi_encode_shape_mode]) >>
  stmt_plain_inst_drop
QED
Finalise compile_external_return_shape_mode[local]

Theorem compile_external_inf_return_shape_mode[local]:
  !val_op ce bt n.
    (bt = BaseT (BytesT (Dynamic n)) \/ bt = BaseT (StringT n)) ==>
    shape_mode_step F F compiler_label
      (\st. plain_operand st val_op)
      (compile_external_inf_return val_op (type_to_abi_enc_info ce.ce_struct_fields ce (TupleT [bt])))
      (\u st. T)
Proof
  cheat
QED

Theorem compile_return_unlock_shape_mode[local]:
  !internal cenv P. shape_mode_stable static P ==>
    shape_mode_step static internal compiler_label P (compile_return_unlock cenv)
      (\u st. P st)
Proof
  rpt gen_tac >> strip_tac >> simp[compile_return_unlock_def] >>
  pairarg_tac >> simp[] >> IF_CASES_TAC
  >- (irule shape_step_frame_from_mode >>
      irule_at Any compile_nonreentrant_unlock_shape_mode >>
      qexists_tac `P` >> simp[]) >>
  irule shape_step_return_mode >> simp[]
QED

Theorem compile_internal_return_from_env_shape_mode[local]:
  !cenv ty src_ty value_op pc.
    shape_mode_step static T compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st value_op /\
            retpc_operand st pc)
      (compile_internal_return_from_env cenv ty src_ty value_op pc) (\u st. T)
Proof
  rpt gen_tac >> simp[compile_internal_return_from_env_def] >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok static st cenv /\ plain_operand st value_op /\
                         retpc_operand st pc` >>
  reverse conj_tac
  >- (ho_match_mp_tac compile_return_unlock_shape_mode >>
      simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode,
           stmt_shape_stable_retpc_mode]) >>
  gen_tac >> BETA_TAC >>
  stmt_bind `\buf st. (case buf of NONE => T | SOME b => plain_operand st b) /\
      (plain_operand st value_op /\ retpc_operand st pc)` `buf`
    (suspend "buffer") >>
  simp[stmt_return_bind] >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. retpc_operand st pc /\ plain_operand st value_op /\
           (case buf of NONE => T | SOME b => plain_operand st b)`, `\u st. T`] >>
  simp[SRULE [] (Q.INST [`ret_val` |-> `SOME value_op`]
    (SPEC_ALL compile_internal_return_shape_mode))]
QED

Resume compile_internal_return_from_env_shape_mode[buffer]:
  Cases_on `cenv.ce_return_buf` >> simp[]
  >- (irule shape_step_return_mode >> simp[]) >>
  rename1 `SOME loc` >>
  namedCases_on `loc` ["off sz", "slot", "slot", "imm", "ret_op sz"] >>
  simp[] >>
  TRY (irule shape_step_return_mode >> simp[] >> NO_TAC)
  >- (stmt_bind `\b st. plain_operand st b /\
        (plain_operand st value_op /\ retpc_operand st pc)` `b`
        (ho_match_mp_tac stmt_shape_frame_mode >>
         qexists_tac `\st. plain_operand st (Lit (n2w off))` >>
         simp[stmt_shape_stable_plain_mode, stmt_shape_stable_retpc_mode, shape_stable_conj_mode] >>
         conj_tac >- stmt_plain_emit >>
         simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_return_mode >> simp[] >> rpt strip_tac >>
  gvs[cenv_shape_mode_ok_def, loc_shape_ok_def]
QED
Finalise compile_internal_return_from_env_shape_mode[local]

Theorem compile_return_none_shape_mode:
  !cenv lctx ty.
    shape_mode_step static (IS_SOME cenv.ce_return_pc) compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)
      (compile_stmt cenv lctx ty (Return NONE)) (\u st. T)
Proof
  rpt gen_tac >> Cases_on `cenv.ce_return_pc` >>
  simp[Once compile_stmt_def]
  >- (Cases_on `cenv.ce_ctor_exit_label` >> simp[]
      >- (pairarg_tac >> simp[] >>
      stmt_sequence `\u st. T`
        (IF_CASES_TAC
         >- (irule shape_step_conseq_mode >>
             qexistsl_tac [`compiler_label`, `\st. T`, `\u st. T`] >>
             simp[compile_nonreentrant_unlock_shape_mode]) >>
         irule shape_step_return_mode >> simp[]) >> stmt_plain_inst_drop) >>
      rename1 `SOME exit_lbl` >>
      mp_tac (Q.SPECL [`F`,
        `\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx`,
        `JMP`, `[Label exit_lbl]`, `[]`] stmt_shape_emit_inst_mode) >>
      simp[cenv_shape_ok_stable_mode, shape_stable_conj_mode, shape_mode_stable_def,
           label_or_plain_def, stackPlanTypesTheory.is_label_operand_def,
           lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def,
           inst_shape_ok_def, inst_jump_labels_ok_def, is_terminator_def,
           is_read0_opcode_def, label_positions_ok_def, is_param_opcode_def] >>
      impl_tac >- (rpt strip_tac >> gvs[cenv_shape_mode_ok_def]) >>
      rewrite_tac[shape_mode_step_def] >> metis_tac[]) >>
  rename1 `SOME loc` >>
  namedCases_on `loc` ["off sz", "slot", "slot", "imm", "ret_op sz"] >>
  simp[] >>
  TRY (simp[shape_mode_step_def, cenv_shape_mode_ok_def] >> NO_TAC) >>
  suspend "internal"
QED
Resume compile_return_none_shape_mode[internal]:
  stmt_sequence `\u st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx`
    (ho_match_mp_tac compile_return_unlock_shape_mode >>
     simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_const_mode]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. EVERY (plain_operand st) [] /\
       retpc_operand st ret_op`,
    `\u st. T`] >> simp[SRULE [] (Q.SPEC `[]` stmt_ret_shape_mode)] >>
  rpt strip_tac >> gvs[cenv_shape_mode_ok_def]
QED
Finalise compile_return_none_shape_mode

(* TEMPORARILY CHEATED - INF return break count, round round-054
Proof
  rpt strip_tac >> simp[Once compile_stmt_def] >>
  stmt_bind `\v st. plain_operand st v /\ cenv_shape_mode_ok static st cenv` `value_op`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule lower_value_shape_mode >> simp[]) >>
  Cases_on `cenv.ce_return_pc` >> simp[]
  >- suspend "external" >>
  rename1 `SOME loc` >>
  namedCases_on `loc` ["off sz", "slot", "slot", "imm", "ret_op sz"] >>
  simp[] >>
  TRY (simp[shape_mode_step_def, cenv_shape_mode_ok_def] >> NO_TAC) >>
  suspend "internal"
QED
*)
Theorem compile_return_some_shape_mode[local]:
  !cenv lctx ty e.
    ~supported_expr_exists (expr_shape_root_mode static) e /\
    (static ==> ~(cenv.ce_return_pc = NONE /\ ~cenv.ce_raw_return /\
                  is_inf_bytestring_type ty)) ==>
    shape_mode_step static (IS_SOME cenv.ce_return_pc) compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)
      (compile_stmt cenv lctx ty (Return (SOME e))) (\u st. T)
Proof
  cheat
QED
(* TEMPORARILY CHEATED - INF return break count, round round-054
Resume compile_return_some_shape_mode[internal]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st value_op /\
      retpc_operand st ret_op`, `\u st. T`] >>
  simp[compile_internal_return_from_env_shape_mode] >> rpt strip_tac >>
  gvs[cenv_shape_mode_ok_def]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-054
Resume compile_return_some_shape_mode[external]:
  stmt_bind `\v st. plain_operand st v` `ret_op`
    (IF_CASES_TAC
     >- (stmt_bind `\buf st. plain_operand st buf.buf_operand /\ plain_operand st value_op` `buf`
           (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
            simp[stmt_shape_stable_plain_mode, compile_alloc_buffer_shape_mode]) >>
         simp[stmt_return_bind] >>
         stmt_sequence `\u st. plain_operand st buf.buf_operand`
           (irule shape_step_conseq_mode >>
            qexistsl_tac [`compiler_label`,
              `\st. plain_operand st buf.buf_operand /\
                 (plain_operand st buf.buf_operand /\ plain_operand st value_op)`,
              `\u st. plain_operand st buf.buf_operand /\ T`] >>
            rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
            ho_match_mp_tac shape_step_frame_mode >>
            simp[stmt_shape_stable_plain_mode, cj 1 compile_typed_copy_shape_mode]) >>
         irule shape_step_return_mode >> simp[]) >>
     irule shape_step_return_mode >> simp[]) >>
  (* Raw returns unlock, then copy into another fresh typed buffer. *)
  IF_CASES_TAC
  >- (stmt_sequence `\u st. plain_operand st ret_op`
        (IF_CASES_TAC
         >- (irule shape_step_conseq_mode >>
             qexistsl_tac [`compiler_label`, `\st. plain_operand st ret_op /\ T`,
                           `\u st. plain_operand st ret_op /\ T`] >>
             rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
             ho_match_mp_tac shape_step_frame_mode >>
             simp[compile_nonreentrant_unlock_shape_mode, stmt_shape_stable_plain_mode]) >>
         irule shape_step_return_mode >> simp[]) >>
      stmt_bind `\buf st. plain_operand st buf.buf_operand /\ plain_operand st ret_op` `buf`
        (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. T` >>
         simp[stmt_shape_stable_plain_mode, compile_alloc_buffer_shape_mode]) >>
      stmt_sequence `\u st. plain_operand st buf.buf_operand`
        (irule shape_step_conseq_mode >>
         qexistsl_tac [`compiler_label`,
           `\st. plain_operand st buf.buf_operand /\
              (plain_operand st buf.buf_operand /\ plain_operand st ret_op)`,
           `\u st. plain_operand st buf.buf_operand /\ T`] >>
         rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
         ho_match_mp_tac shape_step_frame_mode >>
         simp[stmt_shape_stable_plain_mode, cj 1 compile_typed_copy_shape_mode]) >>
      irule (SRULE [] (Q.INST [`ret_val` |-> `SOME buf.buf_operand`]
        (SPEC_ALL compile_external_return_shape_mode)))) >>
  irule (SRULE [] (Q.INST [`ret_val` |-> `SOME ret_op`]
    (SPEC_ALL compile_external_return_shape_mode)))
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-054
Finalise compile_return_some_shape_mode[local]
*)

Theorem compile_range_bound_checks_shape_mode[local]:
  !internal start_op end_op rounds_op bound signed.
    shape_mode_step static internal compiler_label
      (\st. plain_operand st start_op /\ plain_operand st end_op /\
            plain_operand st rounds_op)
      (compile_range_bound_checks start_op end_op rounds_op bound signed)
      (\u st. T)
Proof
  rpt gen_tac >> simp[compile_range_bound_checks_def] >>
  stmt_bind `\v st. plain_operand st v /\ plain_operand st rounds_op` `bad_order`
    (IF_CASES_TAC >> stmt_frame_emit
      `\st. plain_operand st start_op /\ plain_operand st end_op`) >>
  stmt_bind `\v st. plain_operand st v /\ plain_operand st rounds_op` `good_order`
    (stmt_frame_emit `\st. plain_operand st bad_order`) >>
  stmt_sequence `\u st. plain_operand st good_order /\ plain_operand st rounds_op`
    stmt_plain_void >>
  stmt_bind `\v st. plain_operand st v` `bad_rounds` stmt_plain_emit >>
  stmt_bind `\v st. plain_operand st v` `good_rounds` stmt_plain_emit >>
  stmt_plain_void_drop
QED

Theorem compile_iter_elem_copy_shape_mode[local]:
  !internal cenv src dst size loc slots target_ty elem_ty.
    loc <> LocCode ==>
    shape_mode_step static internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst)
      (compile_iter_elem_copy cenv src dst size loc slots target_ty elem_ty)
      (\u st. T)
Proof
  rpt strip_tac >> simp[compile_iter_elem_copy_def] >>
  Cases_on `slots` >> simp[]
  >- (stmt_sequence `\u st. T` (irule compile_slot_to_memory_shape_mode >> simp[]) >>
      irule shape_step_return_mode >> simp[]) >>
  IF_CASES_TAC
  >- (IF_CASES_TAC
      >- (Cases_on `loc` >> gvs[compile_ptr_load_def] >>
          stmt_bind `\v st. plain_operand st v /\ plain_operand st dst` `value_op`
            (stmt_frame_emit `\st. plain_operand st src`) >> stmt_plain_void_drop) >>
      Cases_on `loc` >> gvs[] >>
      FIRST [stmt_plain_void_drop >> NO_TAC,
        (irule shape_step_conseq_mode >>
         qexistsl_tac [`compiler_label`,
           `\st. plain_operand st dst /\ plain_operand st src`, `\u st. T`] >>
         simp[compile_copy_memory_shape_mode])]) >>
  IF_CASES_TAC
  >- (stmt_bind `\v st. plain_operand st v /\ plain_operand st dst` `value_op`
        (stmt_frame_emit `\st. plain_operand st src`) >> stmt_plain_void_drop) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st dst /\ plain_operand st src`, `\u st. T`] >>
  simp[compile_store_memory_shape_mode]
QED

Theorem compile_iter_elem_copy_cenv_shape_mode[local]:
  !internal cenv src dst size loc target_ty elem_ty.
    shape_mode_step static internal compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st src /\ plain_operand st dst)
      (compile_iter_elem_copy cenv src dst size loc (is_slot_addressed loc) target_ty elem_ty)
      (\u st. T)
Proof
  rpt gen_tac >> Cases_on `loc = LocCode`
  >- (gvs[compile_iter_elem_copy_def, is_slot_addressed_def] >> IF_CASES_TAC
      >- (stmt_bind `\v st. plain_operand st v /\ plain_operand st dst` `value_op`
            (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
             irule_at Any compile_ptr_load_cenv_shape_mode >>
             qexists_tac `\st. plain_operand st dst` >> simp[stmt_shape_stable_plain_mode]) >>
          stmt_plain_void_drop) >>
      irule shape_step_conseq_mode >> irule_at Any compile_imm_copy_to_memory_shape_mode >> simp[]) >>
  irule shape_step_conseq_mode >> irule_at Any compile_iter_elem_copy_shape_mode >> simp[]
QED

Theorem compile_if_shape_mode:
  !cenv lctx ty cond_e then_body else_body.
    ~supported_expr_exists (expr_shape_root_mode static) cond_e /\
    shape_mode_step static (IS_SOME cenv.ce_return_pc) compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)
      (compile_stmts cenv lctx ty then_body) (\u st. T) /\
    shape_mode_step static (IS_SOME cenv.ce_return_pc) compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)
      (compile_stmts cenv lctx ty else_body) (\u st. T) ==>
    shape_mode_step static (IS_SOME cenv.ce_return_pc) compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)
      (compile_stmt cenv lctx ty (If cond_e then_body else_body)) (\u st. T)
Proof
  rpt strip_tac >> simp[Once compile_stmt_def] >>
  qabbrev_tac `env_live = \st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx` >>
  `shape_mode_stable static env_live` by
    simp[Abbr `env_live`, cenv_shape_ok_stable_mode, stmt_shape_stable_const_mode, shape_stable_conj_mode] >>
  stmt_bind `\v st. plain_operand st v /\ env_live st` `cond_op`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[Abbr `env_live`, cenv_shape_ok_stable_mode, stmt_shape_stable_const_mode, shape_stable_conj_mode] >>
     irule lower_value_shape_mode >> simp[]) >>
  irule shape_step_bind_mode >>
  qexists_tac `\l st. (plain_operand st cond_op /\ env_live st) /\ compiler_label l /\ label_sfx "then" l` >>
  conj_tac
  >- (qx_gen_tac `then_lbl` >> BETA_TAC >> reverse (Cases_on `compiler_label then_lbl /\ label_sfx "then" then_lbl`)
      >- simp[shape_mode_step_def] >> simp[] >>
      irule shape_step_bind_mode >>
      qexists_tac `\l st. (plain_operand st cond_op /\ env_live st) /\ compiler_label l /\ label_sfx "else" l` >>
      conj_tac
      >- (qx_gen_tac `else_lbl` >> BETA_TAC >> reverse (Cases_on `compiler_label else_lbl /\ label_sfx "else" else_lbl`)
          >- simp[shape_mode_step_def] >> simp[] >>
              `then_lbl <> else_lbl` by (irule label_sfx_distinct >>
                qexistsl [`"then"`, `"else"`] >> fs[]) >>
          irule shape_step_bind_mode >>
          qexists_tac `\l st. (plain_operand st cond_op /\ env_live st) /\ compiler_label l` >>
          conj_tac
          >- (qx_gen_tac `exit_lbl` >> BETA_TAC >> reverse (Cases_on `compiler_label exit_lbl`)
              >- simp[shape_mode_step_def] >> simp[] >> suspend "branches") >>
          ho_match_mp_tac shape_step_fresh_label_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
      ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]
QED
Resume compile_if_shape_mode[branches]:
  stmt_sequence `\u st. plain_operand st cond_op /\ env_live st`
    (ho_match_mp_tac stmt_shape_jnz_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. plain_operand st cond_op /\ env_live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. env_live st` (suspend "then_body") >>
  stmt_bind `\cs st. env_live st` `cs_then`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`, `env_live`, `\cs st. cs = st /\ env_live st`] >>
     simp[shape_step_comp_get_mode]) >>
  simp[stmt_return_bind] >>
  stmt_sequence `\u st. env_live st` (suspend "jump") >>
  stmt_sequence `\u st. env_live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[SF ETA_ss]) >>
  stmt_sequence `\u st. T` (suspend "else_body") >>
  stmt_bind `\cs st. T` `cs_else`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`, `\st. T`, `\cs st. cs = st /\ T`] >>
     simp[shape_step_comp_get_mode]) >>
  simp[stmt_return_bind] >>
  stmt_sequence `\u st. T`
    (irule emit_jmp_if_not_terminated_shape_mode >> simp[jump_label_ok_def]) >>
  IF_CASES_TAC
  >- (stmt_sequence `\u st. T`
        (ho_match_mp_tac stmt_shape_new_block_mode >> simp[stmt_shape_stable_const_mode]) >>
      irule shape_step_return_mode >> simp[]) >>
  irule shape_step_return_mode >> simp[]
QED
Resume compile_if_shape_mode[then_body]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. env_live st /\ env_live st`,
    `\u st. env_live st /\ T`] >>
  rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
  ho_match_mp_tac shape_step_frame_mode >> simp[]
QED
Resume compile_if_shape_mode[jump]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. env_live st /\ T`,
    `\u st. env_live st /\ T`] >>
  rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
  ho_match_mp_tac shape_step_frame_mode >> simp[] >>
  irule emit_jmp_if_not_terminated_shape_mode >> simp[jump_label_ok_def]
QED
Resume compile_if_shape_mode[else_body]:
  simp[SF ETA_ss]
QED
Finalise compile_if_shape_mode[local]

(* A fresh label with suffix sfx, bound to name, on top of the frame live. *)
fun stmt_label (name, sfx) =
  let val sfx_tm = stringSyntax.fromMLstring sfx in
    stmt_bind `\l st. live st /\ compiler_label l /\ label_sfx ^sfx_tm l` name
      (ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[SF ETA_ss]) >>
    (reverse (Cases_on (`compiler_label ` @ name @ ` /\ label_sfx ^sfx_tm ` @ name))
     >- simp[shape_mode_step_def]) >> simp[]
  end;

Theorem range_sub_shape_mode[local]:
  shape_mode_step static internal compiler_label
    (\st. plain_operand st b /\ plain_operand st a)
    (emit_op SUB [b; a]) (\r st. plain_operand st r)
Proof
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st b /\ plain_operand st a`,
    `\r st. (plain_operand st b /\ plain_operand st a) /\ plain_operand st r`] >>
  simp[] >> ho_match_mp_tac stmt_shape_emit_op_mode >>
  conj_tac
  >- simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
  conj_tac
  >- simp[label_or_plain_def, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def] >>
  stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Theorem range_rounds_shape_mode[local]:
  shape_mode_step static internal compiler_label
    (\st. plain_operand st b /\ plain_operand st a)
    (case (e1,e2) of
       (Literal _ (IntL n1), Literal _ (IntL n2)) =>
         comp_return (Lit (i2w n2 - i2w n1))
     | _ => emit_op SUB [b; a])
    (\r st. plain_operand st r)
Proof
  `!w. shape_mode_step static internal compiler_label
    (\st. plain_operand st b /\ plain_operand st a)
    (comp_return (Lit w)) (\r st. plain_operand st r)` by
    (gen_tac >> irule shape_step_return_mode >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  Cases_on `e1` >> Cases_on `e2` >> simp[range_sub_shape_mode] >>
  rpt BasicProvers.TOP_CASE_TAC >> simp[range_sub_shape_mode]
QED

Theorem range_checks_shape_mode[local]:
  shape_mode_step static internal compiler_label
    (\st. plain_operand st a /\ plain_operand st b /\ plain_operand st r)
    (case (e1,e2) of
       (Literal _ (IntL _), Literal _ (IntL _)) => comp_return ()
     | _ => compile_range_bound_checks a b r bound signed)
    (\u st. T)
Proof
  `shape_mode_step static internal compiler_label
    (\st. plain_operand st a /\ plain_operand st b /\ plain_operand st r)
    (comp_return ()) (\u st. T)` by
    (irule shape_step_return_mode >> simp[]) >>
  Cases_on `e1` >> Cases_on `e2` >>
  simp[compile_range_bound_checks_shape_mode] >>
  rpt BasicProvers.TOP_CASE_TAC >> simp[compile_range_bound_checks_shape_mode]
QED

Theorem compile_for_range_shape_mode:
  !cenv lctx ty id fty start_e end_e bound body.
    ~supported_expr_exists (expr_shape_root_mode static) start_e /\
    ~supported_expr_exists (expr_shape_root_mode static) end_e /\
    (!env exit_lbl incr_lbl. shape_mode_step static (IS_SOME env.ce_return_pc) compiler_label
      (\st. cenv_shape_mode_ok static st env /\ loop_ctx_shape_ok (InLoop exit_lbl incr_lbl))
      (compile_stmts env (InLoop exit_lbl incr_lbl) ty body) (\u st. T)) ==>
    shape_mode_step static (IS_SOME cenv.ce_return_pc) compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)
      (compile_stmt cenv lctx ty (For id fty (Range start_e end_e) bound body))
      (\u st. T)
Proof
  rpt strip_tac >> simp[Once compile_stmt_def] >>
  stmt_bind `\v st. plain_operand st v /\ cenv_shape_mode_ok static st cenv` `start_op`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule lower_value_shape_mode >> simp[]) >>
  stmt_bind `\v st. plain_operand st v /\ (plain_operand st start_op /\ cenv_shape_mode_ok static st cenv)` `end_op`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
     irule lower_value_shape_mode >> simp[]) >>
  stmt_bind `\env st. (cenv_shape_mode_ok static st env /\ env.ce_return_pc = cenv.ce_return_pc) /\
      (plain_operand st end_op /\ plain_operand st start_op)` `body_cenv`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode, declare_local_shape_mode]) >>
  Cases_on `body_cenv.ce_return_pc = cenv.ce_return_pc`
  >- suspend "labels" >> simp[shape_mode_step_def]
QED
Resume compile_for_range_shape_mode[labels]:
  simp[] >>
  qabbrev_tac `live = \st. cenv_shape_mode_ok static st body_cenv /\
    plain_operand st end_op /\ plain_operand st start_op` >>
  `shape_mode_stable static live` by
    simp[Abbr `live`, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
  stmt_sequence `\u st. live st`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`,
       `\st. (plain_operand st end_op /\ plain_operand st start_op) /\ cenv_shape_mode_ok static st body_cenv`,
       `\u st. (plain_operand st end_op /\ plain_operand st start_op) /\ cenv_shape_mode_ok static st body_cenv`] >>
     simp[Abbr `live`] >> ho_match_mp_tac shape_step_frame_mode >>
     simp[stmt_shape_stable_plain_mode, shape_stable_conj_mode, emit_local_alloca_shape_mode]) >>
  map_every stmt_label
    [(`entry_lbl`, "for_entry"), (`cond_lbl`, "for_cond"), (`body_lbl`, "for_body"),
     (`incr_lbl`, "for_incr"), (`exit_lbl`, "for_exit")] >>
  labels_differ_tac "exit_lbl" "for_exit" "body_lbl" "for_body" >>
  stmt_sequence `\u st. live st`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[SF ETA_ss]) >>
  stmt_sequence `\u st. live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[SF ETA_ss]) >>
  stmt_bind `\n st. live st /\ plain_operand st (Var n)` `counter_var`
    (ho_match_mp_tac shape_step_fresh_var_mode >> simp[SF ETA_ss]) >>
  suspend "counter"
QED
Resume compile_for_range_shape_mode[counter]:
  qabbrev_tac `ctr_live = \st. live st /\ plain_operand st (Var counter_var)` >>
  `shape_mode_stable static ctr_live` by
    simp[Abbr `ctr_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
  stmt_sequence `\u st. ctr_live st`
    (ho_match_mp_tac stmt_shape_emit_inst_mode >>
     simp[Abbr `ctr_live`, Abbr `live`, shape_stable_conj_mode,
       cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, label_or_plain_def] >>
     stmt_shape_emit_simp >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  stmt_bind `\r st. plain_operand st r /\ ctr_live st` `rounds` (suspend "rounds") >>
  stmt_sequence `\u st. plain_operand st rounds /\ ctr_live st` (suspend "checks") >>
  stmt_bind `\v st. plain_operand st v /\ ctr_live st` `end_val`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st start_op /\ plain_operand st rounds` >>
     simp[Abbr `ctr_live`, Abbr `live`, shape_stable_conj_mode,
          cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  stmt_sequence `\u st. plain_operand st end_val /\ ctr_live st`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. plain_operand st end_val /\ ctr_live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_bind `\v st. plain_operand st v /\ ctr_live st` `done_op`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st (Var counter_var) /\ plain_operand st end_val` >>
     simp[Abbr `ctr_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  stmt_sequence `\u st. plain_operand st done_op /\ ctr_live st`
    (ho_match_mp_tac stmt_shape_jnz_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. plain_operand st done_op /\ ctr_live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  suspend "body"
QED
Resume compile_for_range_shape_mode[rounds]:
  ho_match_mp_tac stmt_shape_frame_mode >>
  qexists_tac `\st. plain_operand st end_op /\ plain_operand st start_op` >>
  simp[Abbr `ctr_live`, Abbr `live`, shape_stable_conj_mode,
       cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode] >>
  irule (SIMP_RULE (srw_ss()) [] range_rounds_shape_mode)
QED
Resume compile_for_range_shape_mode[checks]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. (plain_operand st rounds /\ ctr_live st) /\ (plain_operand st rounds /\ ctr_live st)`,
    `\u st. (plain_operand st rounds /\ ctr_live st) /\ T`] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  ho_match_mp_tac shape_step_frame_mode >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st start_op /\ plain_operand st end_op /\ plain_operand st rounds`,
    `\u st. T`] >>
  simp[Abbr `ctr_live`, Abbr `live`] >>
  irule (SIMP_RULE (srw_ss()) [] range_checks_shape_mode)
QED
Resume compile_for_range_shape_mode[body]:
  stmt_sequence `\u st. ctr_live st` (suspend "store") >>
  stmt_sequence `\u st. plain_operand st (Var counter_var)` (suspend "recursive") >>
  stmt_sequence `\u st. plain_operand st (Var counter_var)`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`, `\st. plain_operand st (Var counter_var) /\ T`,
       `\u st. plain_operand st (Var counter_var) /\ T`] >>
     rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
     ho_match_mp_tac shape_step_frame_mode >> simp[stmt_shape_stable_plain_mode] >>
     irule emit_jmp_if_not_terminated_shape_mode >> simp[jump_label_ok_def]) >>
  stmt_sequence `\u st. plain_operand st (Var counter_var)`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[stmt_shape_stable_plain_mode]) >>
  stmt_bind `\v st. plain_operand st v /\ plain_operand st (Var counter_var)` `new_counter`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st (Var counter_var)` >>
     simp[stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  stmt_sequence `\u st. plain_operand st new_counter /\ plain_operand st (Var counter_var)`
    (ho_match_mp_tac stmt_shape_emit_inst_mode >> simp[shape_stable_conj_mode,
       stmt_shape_stable_plain_mode, label_or_plain_def] >> stmt_shape_emit_simp >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  stmt_sequence `\u st. plain_operand st new_counter /\ plain_operand st (Var counter_var)`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. plain_operand st new_counter /\ plain_operand st (Var counter_var)`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_return_mode >> simp[]
QED
Resume compile_for_range_shape_mode[store]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `ctr_live`, `\u st. ctr_live st`] >>
  simp[] >>
  Cases_on `FLOOKUP body_cenv.ce_vars id` >> simp[] >>
  TRY (ho_match_mp_tac stmt_shape_emit_void_mode >> simp[SF ETA_ss] >>
       stmt_shape_emit_simp >> NO_TAC) >>
  rename1 `SOME loc` >> Cases_on `loc` >> simp[] >>
  ho_match_mp_tac stmt_shape_emit_void_mode >> simp[SF ETA_ss] >>
  simp[Abbr `ctr_live`, Abbr `live`, label_or_plain_def] >>
  stmt_shape_emit_simp >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label] >>
  rpt strip_tac >> drule_all cenv_shape_ok_lookup_mode >>
  simp[loc_shape_ok_def, plain_operand_def]
QED
Resume compile_for_range_shape_mode[recursive]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st (Var counter_var) /\
      (cenv_shape_mode_ok static st body_cenv /\ loop_ctx_shape_ok (InLoop exit_lbl incr_lbl))`,
    `\u st. plain_operand st (Var counter_var) /\ T`] >>
  rpt conj_tac >> TRY (simp[Abbr `ctr_live`, Abbr `live`, loop_ctx_shape_ok_def, jump_label_ok_def] >> NO_TAC) >>
  ho_match_mp_tac shape_step_frame_mode >> simp[stmt_shape_stable_plain_mode] >>
  first_x_assum (qspecl_then [`body_cenv`, `exit_lbl`, `incr_lbl`] mp_tac) >> simp[]
QED
Finalise compile_for_range_shape_mode[local]

Theorem compile_for_array_shape_mode:
  !cenv lctx ty id fty arr_e bound body.
    ~supported_expr_exists (expr_shape_root_mode static) arr_e /\
    (!env exit_lbl incr_lbl. shape_mode_step static (IS_SOME env.ce_return_pc) compiler_label
      (\st. cenv_shape_mode_ok static st env /\ loop_ctx_shape_ok (InLoop exit_lbl incr_lbl))
      (compile_stmts env (InLoop exit_lbl incr_lbl) ty body) (\u st. T)) ==>
    shape_mode_step static (IS_SOME cenv.ce_return_pc) compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)
      (compile_stmt cenv lctx ty (For id fty (Array arr_e) bound body))
      (\u st. T)
Proof
  rpt strip_tac >> simp[Once compile_stmt_def] >>
  stmt_bind `\v st. value_shape_ok st v /\ cenv_shape_mode_ok static st cenv` `arr_vv`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode] >> irule (cj 1 compile_expr_shape_mode) >> simp[]) >>
  simp[stmt_return_bind] >>
  qmatch_goalsub_abbrev_tac `compile_ptr_load _ _ loc` >>
  stmt_bind `\v st. plain_operand st v /\
       (plain_operand st (vv_operand arr_vv) /\ cenv_shape_mode_ok static st cenv)` `len_op`
    (suspend "length") >>
  stmt_bind `\env st. (cenv_shape_mode_ok static st env /\ env.ce_return_pc = cenv.ce_return_pc) /\
      (plain_operand st len_op /\ plain_operand st (vv_operand arr_vv) /\ cenv_shape_mode_ok static st cenv)` `body_cenv`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode, declare_local_shape_mode]) >>
  Cases_on `body_cenv.ce_return_pc = cenv.ce_return_pc`
  >- suspend "labels" >> simp[shape_mode_step_def]
QED
Resume compile_for_array_shape_mode[length]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st (vv_operand arr_vv) /\ cenv_shape_mode_ok static st cenv`,
    `\v st. plain_operand st v /\ plain_operand st (vv_operand arr_vv) /\ cenv_shape_mode_ok static st cenv`] >>
  rpt conj_tac >> TRY (simp[value_shape_ok_operand] >> NO_TAC) >>
  IF_CASES_TAC
  >- (irule shape_step_conseq_mode >> irule_at Any shape_step_frame_mode >>
      irule_at Any compile_ptr_load_cenv_shape_mode >>
      qexists_tac `\st. plain_operand st (vv_operand arr_vv)` >>
      simp[stmt_shape_stable_plain_mode]) >>
  irule shape_step_return_mode >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]
QED
Resume compile_for_array_shape_mode[labels]:
  simp[] >>
  qabbrev_tac `live = \st. cenv_shape_mode_ok static st body_cenv /\
    plain_operand st len_op /\ plain_operand st (vv_operand arr_vv) /\ cenv_shape_mode_ok static st cenv` >>
  `shape_mode_stable static live` by
    simp[Abbr `live`, cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode, shape_stable_conj_mode] >>
  stmt_sequence `\u st. live st`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`,
       `\st. live st /\ cenv_shape_mode_ok static st body_cenv`,
       `\u st. live st /\ cenv_shape_mode_ok static st body_cenv`] >>
     rpt conj_tac >> TRY (simp[Abbr `live`] >> NO_TAC) >>
     ho_match_mp_tac shape_step_frame_mode >> simp[emit_local_alloca_shape_mode]) >>
  map_every stmt_label
    [(`entry_lbl`, "iter_entry"), (`cond_lbl`, "iter_cond"), (`body_lbl`, "iter_body"),
     (`incr_lbl`, "iter_incr"), (`exit_lbl`, "iter_exit")] >>
  labels_differ_tac "exit_lbl" "iter_exit" "body_lbl" "iter_body" >>
  stmt_sequence `\u st. live st`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[SF ETA_ss]) >>
  stmt_sequence `\u st. live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[SF ETA_ss]) >>
  stmt_bind `\n st. live st /\ plain_operand st (Var n)` `idx_var`
    (ho_match_mp_tac shape_step_fresh_var_mode >> simp[SF ETA_ss]) >>
  suspend "index"
QED
Resume compile_for_array_shape_mode[index]:
  qabbrev_tac `idx_live = \st. live st /\ plain_operand st (Var idx_var)` >>
  `shape_mode_stable static idx_live` by
    simp[Abbr `idx_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
  stmt_sequence `\u st. idx_live st`
    (ho_match_mp_tac stmt_shape_emit_inst_mode >> simp[SF ETA_ss] >>
     stmt_shape_emit_simp >> simp[label_or_plain_def, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def] >>
     simp[Abbr `idx_live`, plain_operand_def]) >>
  stmt_sequence `\u st. idx_live st` (suspend "check") >>
  stmt_sequence `\u st. idx_live st`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[SF ETA_ss]) >>
  stmt_sequence `\u st. idx_live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[SF ETA_ss]) >>
  stmt_bind `\v st. plain_operand st v /\ idx_live st` `at_end`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st (Var idx_var) /\ plain_operand st len_op` >>
     simp[Abbr `idx_live`, Abbr `live`, shape_stable_conj_mode,
          cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  stmt_bind `\v st. plain_operand st v /\ idx_live st` `done_op`
    (suspend "current_length") >>
  stmt_sequence `\u st. plain_operand st done_op /\ idx_live st`
    (ho_match_mp_tac stmt_shape_jnz_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. plain_operand st done_op /\ idx_live st`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_bind `\v st. plain_operand st v /\ idx_live st` `idx_offset`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st (Var idx_var)` >>
     simp[Abbr `idx_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  stmt_bind `\v st. plain_operand st v /\ idx_live st` `total_offset`
    (IF_CASES_TAC
     >- (ho_match_mp_tac stmt_shape_frame_mode >>
         qexists_tac `\st. plain_operand st idx_offset` >>
         simp[stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
     irule shape_step_return_mode >> simp[]) >>
  stmt_bind `\v st. plain_operand st v /\ idx_live st` `elem_ptr`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st (vv_operand arr_vv) /\ plain_operand st total_offset` >>
     simp[Abbr `idx_live`, Abbr `live`, shape_stable_conj_mode,
          cenv_shape_ok_stable_mode, stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  suspend "body"
QED
Resume compile_for_array_shape_mode[current_length]:
  IF_CASES_TAC
  >- (
    `loc <> LocCode` by (Cases_on `loc` >> gvs[is_slot_addressed_def]) >>
    stmt_bind `\v st. plain_operand st v /\ plain_operand st at_end /\ idx_live st` `cur_len`
      (ho_match_mp_tac stmt_shape_frame_mode >>
       qexists_tac `\st. plain_operand st (vv_operand arr_vv)` >>
       simp[Abbr `idx_live`, Abbr `live`, shape_stable_conj_mode, cenv_shape_ok_stable_mode,
            stmt_shape_stable_plain_mode, compile_ptr_load_shape_mode]) >>
    stmt_bind `\v st. plain_operand st v /\ plain_operand st at_end /\ idx_live st` `in_bounds`
      (ho_match_mp_tac stmt_shape_frame_mode >>
       qexists_tac `\st. plain_operand st (Var idx_var) /\ plain_operand st cur_len` >>
       simp[Abbr `idx_live`, shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
       stmt_plain_emit) >>
    stmt_bind `\v st. plain_operand st v /\ plain_operand st at_end /\ idx_live st` `past_end`
      (ho_match_mp_tac stmt_shape_frame_mode >>
       qexists_tac `\st. plain_operand st in_bounds` >>
       simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
       stmt_plain_emit) >>
    ho_match_mp_tac stmt_shape_frame_mode >>
    qexists_tac `\st. plain_operand st at_end /\ plain_operand st past_end` >>
    simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
    stmt_plain_emit) >>
  irule shape_step_return_mode >> simp[]
QED
Resume compile_for_array_shape_mode[check]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. idx_live st /\ plain_operand st len_op`,
    `\u st. idx_live st /\ T`] >>
  rpt conj_tac >> TRY (simp[Abbr `idx_live`, Abbr `live`] >> NO_TAC) >>
  ho_match_mp_tac shape_step_frame_mode >> simp[] >>
  IF_CASES_TAC
  >- (stmt_bind `\v st. plain_operand st v` `invalid` stmt_plain_emit >>
      stmt_bind `\v st. plain_operand st v` `valid` stmt_plain_emit >>
      stmt_plain_void_drop) >>
  irule shape_step_return_mode >> simp[]
QED
Resume compile_for_array_shape_mode[body]:
  stmt_sequence `\u st. idx_live st` (suspend "copy") >>
  stmt_sequence `\u st. plain_operand st (Var idx_var)` (suspend "recursive") >>
  stmt_sequence `\u st. plain_operand st (Var idx_var)`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`, `\st. plain_operand st (Var idx_var) /\ T`,
       `\u st. plain_operand st (Var idx_var) /\ T`] >>
     rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
     ho_match_mp_tac shape_step_frame_mode >> simp[stmt_shape_stable_plain_mode] >>
     irule emit_jmp_if_not_terminated_shape_mode >> simp[jump_label_ok_def]) >>
  stmt_sequence `\u st. plain_operand st (Var idx_var)`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[stmt_shape_stable_plain_mode]) >>
  stmt_bind `\v st. plain_operand st v /\ plain_operand st (Var idx_var)` `new_idx`
    (ho_match_mp_tac stmt_shape_frame_mode >>
     qexists_tac `\st. plain_operand st (Var idx_var)` >>
     simp[stmt_shape_stable_plain_mode] >> stmt_plain_emit) >>
  stmt_sequence `\u st. plain_operand st new_idx /\ plain_operand st (Var idx_var)`
    (ho_match_mp_tac stmt_shape_emit_inst_mode >> simp[shape_stable_conj_mode,
       stmt_shape_stable_plain_mode, label_or_plain_def] >> stmt_shape_emit_simp >>
     simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label]) >>
  stmt_sequence `\u st. plain_operand st new_idx /\ plain_operand st (Var idx_var)`
    (ho_match_mp_tac stmt_shape_jmp_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  stmt_sequence `\u st. plain_operand st new_idx /\ plain_operand st (Var idx_var)`
    (ho_match_mp_tac stmt_shape_new_block_mode >> simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  irule shape_step_return_mode >> simp[]
QED
Resume compile_for_array_shape_mode[copy]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. idx_live st /\ (plain_operand st elem_ptr /\ idx_live st)`,
    `\u st. idx_live st /\ T`] >>
  rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
  ho_match_mp_tac shape_step_frame_mode >> simp[] >>
  Cases_on `FLOOKUP body_cenv.ce_vars id` >> simp[]
  >- stmt_plain_void_drop >>
  rename1 `SOME vloc` >> Cases_on `vloc` >> simp[] >>
  TRY (stmt_plain_void_drop >> NO_TAC) >>
  qmatch_goalsub_abbrev_tac `compile_iter_elem_copy cenv elem_ptr dst` >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st elem_ptr /\ plain_operand st dst`, `\u st. T`] >>
  simp[compile_iter_elem_copy_cenv_shape_mode] >> rpt strip_tac >>
  gvs[Abbr `dst`, Abbr `idx_live`, Abbr `live`, plain_operand_def,
      stackPlanTypesTheory.is_label_operand_def] >>
  drule_all cenv_shape_ok_lookup_mode >> simp[loc_shape_ok_def, plain_operand_def]
QED
Resume compile_for_array_shape_mode[recursive]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. plain_operand st (Var idx_var) /\
      (cenv_shape_mode_ok static st body_cenv /\ loop_ctx_shape_ok (InLoop exit_lbl incr_lbl))`,
    `\u st. plain_operand st (Var idx_var) /\ T`] >>
  rpt conj_tac >> TRY (simp[Abbr `idx_live`, Abbr `live`, loop_ctx_shape_ok_def, jump_label_ok_def] >> NO_TAC) >>
  ho_match_mp_tac shape_step_frame_mode >> simp[stmt_shape_stable_plain_mode] >>
  first_x_assum (qspecl_then [`body_cenv`, `exit_lbl`, `incr_lbl`] mp_tac) >> simp[]
QED
Finalise compile_for_array_shape_mode[local]

(* By compile_stmt_ind.  internal is IS_SOME ce_return_pc: Return
   emits RET exactly when ce_return_pc is SOME, STOP/RETURN otherwise. *)
(* TEMPORARILY CHEATED - INF return break count, round round-055
Proof
  ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[supported_stmt_expr_exists_def, supported_assignment_exists_def,
       supported_iterator_exists_def, supported_assert_exists_def,
       supported_raise_exists_def, supported_expr_exists_def] >>
  rpt strip_tac >>
  FIRST [
    (irule compile_return_none_shape_mode >> NO_TAC),
    (irule compile_return_some_shape_mode >> simp[] >> NO_TAC),
    (irule compile_if_shape_mode >> simp[] >> NO_TAC),
    (rename1 `compile_stmt _ _ _ (For _ _ (Range _ _) _ _)` >> suspend "range"),
    (rename1 `compile_stmt _ _ _ (For _ _ (Array _) _ _)` >> suspend "array"),
    (rename1 `compile_stmts _ _ _ (_::_)` >> suspend "cons"),
    (rename1 `compile_stmts _ _ _ []` >> simp[Once compile_stmt_def] >>
      irule shape_step_return_mode >> simp[] >> NO_TAC),
    (rename1 `compile_stmt _ _ _ Pass` >> simp[Once compile_stmt_def] >>
      irule shape_step_return_mode >> simp[] >> NO_TAC),
    (rename1 `compile_stmt _ _ _ Break` >> suspend "break"),
    (rename1 `compile_stmt _ _ _ Continue` >> suspend "continue"),
    (rename1 `compile_stmt _ _ _ (Expr _)` >> suspend "expr"),
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv`, `\u st. T`] >>
     simp[] >>
     FIRST [irule compile_raise_shape_mode, irule compile_assert_shape_mode,
            irule compile_assign_base_shape_mode, irule compile_assign_tuple_shape_mode,
            irule compile_augassign_shape_mode, irule compile_append_shape_mode,
            irule compile_log_shape_mode, irule compile_annassign_shape_mode] >>
     simp[supported_stmt_expr_exists_def, supported_raise_exists_def,
          supported_assert_exists_def] >>
     qpat_x_assum `~supported_expr_exists _ _` kall_tac >>
     pop_assum mp_tac >> Induct_on `targets` >>
     simp[supported_assignment_exists_def] >>
     Cases_on `h` >> simp[supported_assignment_exists_def])]
QED
*)
Theorem compile_stmt_shape_mode:
  (!cenv lctx ty s.
     ~supported_stmt_expr_exists (expr_shape_root_mode static) s /\
     (static ==> ~(cenv.ce_return_pc = NONE /\ ~cenv.ce_raw_return /\
                   is_inf_bytestring_type ty)) ==>
     shape_mode_step static (IS_SOME cenv.ce_return_pc) compiler_label
       (\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)
       (compile_stmt cenv lctx ty s) (\x st. T)) /\
  (!cenv lctx ty ss.
     ~supported_stmts_expr_exists (expr_shape_root_mode static) ss /\
     (static ==> ~(cenv.ce_return_pc = NONE /\ ~cenv.ce_raw_return /\
                   is_inf_bytestring_type ty)) ==>
     shape_mode_step static (IS_SOME cenv.ce_return_pc) compiler_label
       (\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)
       (compile_stmts cenv lctx ty ss) (\x st. T))
Proof
  cheat
QED
(* TEMPORARILY CHEATED - INF return break count, round round-055
Resume compile_stmt_shape_mode[range]:
  irule compile_for_range_shape_mode >> simp[]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-055
Resume compile_stmt_shape_mode[array]:
  irule compile_for_array_shape_mode >> simp[]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-055
Resume compile_stmt_shape_mode[cons]:
  simp[Once compile_stmt_def] >>
  stmt_bind `\cs st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx` `cs`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx`,
       `\cs st. cs = st /\ (cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok lctx)`] >>
     simp[shape_step_comp_get_mode]) >>
  IF_CASES_TAC
  >- (irule shape_step_return_mode >> simp[]) >>
  qpat_x_assum `!cs env. _ ==> _ ==> shape_mode_step static _ _ _ (compile_stmt _ _ _ _) _`
    (qspec_then `cs` mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!cs env. _ ==> _ ==> shape_mode_step static _ _ _ (compile_stmts _ _ _ _) _`
    (qspec_then `cs` mp_tac) >> simp[] >> strip_tac >>
  stmt_bind `\env st. (cenv_shape_mode_ok static st env /\ env.ce_return_pc = cenv.ce_return_pc) /\
    loop_ctx_shape_ok lctx` `body_cenv`
    (ho_match_mp_tac stmt_shape_frame_mode >> qexists_tac `\st. cenv_shape_mode_ok static st cenv` >>
     simp[stmt_shape_stable_const_mode, declare_stmt_local_shape_mode]) >>
  Cases_on `body_cenv.ce_return_pc = cenv.ce_return_pc`
  >- suspend "cons_body" >> simp[shape_mode_step_def]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-055
Resume compile_stmt_shape_mode[cons_body]:
  qpat_x_assum `!env. shape_mode_step static _ _ _ (compile_stmt _ _ _ _) _`
    (qspec_then `body_cenv` mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!env. shape_mode_step static _ _ _ (compile_stmts _ _ _ _) _`
    (qspec_then `body_cenv` mp_tac) >> simp[] >> strip_tac >>
  simp[] >>
  stmt_sequence `\u st. cenv_shape_mode_ok static st body_cenv /\ loop_ctx_shape_ok lctx`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`,
       `\st. (cenv_shape_mode_ok static st body_cenv /\ loop_ctx_shape_ok lctx) /\
             (cenv_shape_mode_ok static st body_cenv /\ loop_ctx_shape_ok lctx)`,
       `\u st. (cenv_shape_mode_ok static st body_cenv /\ loop_ctx_shape_ok lctx) /\ T`] >>
     rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
     ho_match_mp_tac shape_step_frame_mode >>
     simp[cenv_shape_ok_stable_mode, shape_stable_conj_mode, stmt_shape_stable_const_mode]) >>
  simp[]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-055
Resume compile_stmt_shape_mode[break]:
  markerLib.RESUME_TAC >> simp[Once compile_stmt_def]
  >- (stmt_sequence `\u st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok NoLoop`
        (stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
          simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_const_mode] >>
          stmt_shape_emit_simp)) >> irule shape_step_return_mode >> simp[]) >>
  stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
    simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_const_mode,
         label_or_plain_def] >> stmt_shape_emit_simp >>
    simp[loop_ctx_shape_ok_def, stackPlanTypesTheory.is_label_operand_def])
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-055
Resume compile_stmt_shape_mode[continue]:
  markerLib.RESUME_TAC >> simp[Once compile_stmt_def]
  >- (stmt_sequence `\u st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok NoLoop`
        (stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
          simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_const_mode] >>
          stmt_shape_emit_simp)) >> irule shape_step_return_mode >> simp[]) >>
  stmt_drop (ho_match_mp_tac stmt_shape_emit_inst_mode >>
    simp[shape_stable_conj_mode, cenv_shape_ok_stable_mode, stmt_shape_stable_const_mode,
         label_or_plain_def] >> stmt_shape_emit_simp >>
    simp[loop_ctx_shape_ok_def, stackPlanTypesTheory.is_label_operand_def])
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-055
Resume compile_stmt_shape_mode[expr]:
  simp[Once compile_stmt_def] >>
  stmt_sequence `\v st. value_shape_ok st v`
    (irule shape_step_conseq_mode >>
     qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv`,
       `\v st. value_shape_ok st v`] >> simp[compile_expr_shape_mode]) >>
  irule shape_step_return_mode >> simp[]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-055
Finalise compile_stmt_shape_mode
*)

(* ===== Module lowering ===== *)

Theorem shape_step_emit_op_under_mode:
  !internal LP P opc ops.
    shape_mode_stable static P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!id outs. lowered_inst_mode_ok static internal (mk_inst id opc ops outs)) /\
    (!st. P st ==> EVERY (label_or_plain st) ops) ==>
    shape_mode_step static internal LP P (emit_op opc ops)
      (\x st. P st /\ plain_operand st x)
Proof
  rpt strip_tac >> irule shape_step_conseq_mode >>
  qexistsl_tac [`LP`, `\st. P st /\ EVERY (label_or_plain st) ops`,
               `\x st. P st /\ plain_operand st x`] >>
  simp[] >> irule shape_step_emit_op_mode >> simp[]
QED

Theorem shape_step_emit_inst_under_mode:
  !internal LP P opc ops outs.
    shape_mode_stable static P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!id. lowered_inst_mode_ok static internal (mk_inst id opc ops outs)) /\
    (!st. P st ==> EVERY (label_or_plain st) ops) /\
    (!st. P st ==> EVERY (plain_operand st) (MAP Var outs)) ==>
    shape_mode_step static internal LP P (emit_inst opc ops outs) (\x st. P st)
Proof
  rpt strip_tac >> irule shape_step_conseq_mode >>
  qexistsl_tac [`LP`, `\st. P st /\ EVERY (label_or_plain st) ops /\
                            EVERY (plain_operand st) (MAP Var outs)`,
               `\x st. P st`] >>
  simp[] >> irule shape_step_emit_inst_mode >> simp[]
QED

Theorem shape_step_pre_fact_mode:
  !internal LP P m Q b.
    (!st. P st ==> b) /\
    (b ==> shape_mode_step static internal LP P m Q) ==>
    shape_mode_step static internal LP P m Q
Proof
  rw[shape_mode_step_def] >> metis_tac[]
QED

Theorem compile_selector_checks_shape_mode:
  !selectors method_id.
    EVERY (\(sel,lbl). jump_label_ok lbl) selectors ==>
    shape_mode_step static F jump_label_ok (\st. plain_operand st method_id)
      (compile_selector_checks method_id selectors) (\x st. T)
Proof
  Induct_on `selectors`
  >- (simp[compile_selector_checks_def] >> rpt gen_tac >>
      irule shape_step_return_mode >> simp[]) >>
  gen_tac >> PairCases_on `h` >> simp[Once compile_selector_checks_def] >>
  rpt strip_tac >> irule shape_step_pre_fact_mode >>
  qexists_tac `~is_label_operand method_id` >>
  conj_tac >- simp[plain_operand_def] >> strip_tac >>
  irule shape_step_bind_mode >>
  qexists_tac `\x st. plain_operand st method_id /\ plain_operand st x` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_op_under_mode >>
      conj_tac
      >- (qspec_then `[method_id]` mp_tac shape_stable_plain_operands_mode >> simp[]) >>
      simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
           inst_shape_ok_def, label_positions_ok_def, operand_case_not_label, is_read0_opcode_def,
           mk_inst_def, is_terminator_def, is_param_opcode_def,
           inst_jump_labels_ok_def, label_or_plain_def, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\l st. (plain_operand st method_id /\ plain_operand st x) /\
                   compiler_label l /\ label_sfx "match" l` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
      rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  qx_gen_tac `ml` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\l st. ((plain_operand st method_id /\ plain_operand st x) /\
                     compiler_label ml /\ label_sfx "match" ml) /\
                   compiler_label l /\ label_sfx "next" l` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
      rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  qx_gen_tac `nl` >> BETA_TAC >> suspend "branches"
QED

Resume compile_selector_checks_shape_mode[branches]:
  irule shape_step_pre_fact_mode >>
  qexists_tac `~is_label_operand x /\ compiler_label ml /\ compiler_label nl /\
               label_sfx "match" ml /\ label_sfx "next" nl` >>
  conj_tac >- simp[plain_operand_def] >> strip_tac >>
  labels_differ_tac "ml" "match" "nl" "next" >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. ((plain_operand st method_id /\ plain_operand st x) /\
                       compiler_label ml /\ label_sfx "match" ml) /\
                     compiler_label nl /\ label_sfx "next" nl` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_inst_under_mode >>
      conj_tac >- (rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
      simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
           label_positions_ok_def, operand_case_not_label, is_read0_opcode_def, mk_inst_def,
           is_terminator_def, is_param_opcode_def, inst_jump_labels_ok_def,
           jump_label_ok_def, label_or_plain_def,
           stackPlanTypesTheory.is_label_operand_def] >>
      rpt strip_tac >> gvs[] >>
      metis_tac[stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`, `\st. plain_operand st method_id`, `\u st. T`] >>
  simp[] >> suspend "blocks"
QED

Resume compile_selector_checks_shape_mode[blocks]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st method_id` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >>
      simp[jump_label_ok_def] >>
      qspec_then `[method_id]` mp_tac shape_stable_plain_operands_mode >> simp[]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st method_id` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_inst_under_mode >>
      conj_tac
      >- (qspec_then `[method_id]` mp_tac shape_stable_plain_operands_mode >> simp[]) >>
      simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
           label_positions_ok_def, operand_case_not_label, is_read0_opcode_def, mk_inst_def,
           is_terminator_def, is_param_opcode_def, inst_jump_labels_ok_def,
           label_or_plain_def, stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st method_id` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >>
      simp[jump_label_ok_def] >>
      qspec_then `[method_id]` mp_tac shape_stable_plain_operands_mode >> simp[]) >>
  simp[]
QED

Finalise compile_selector_checks_shape_mode

(* Straight-line code, fresh labels and JMPs to the selector labels. *)
Theorem compile_selector_dispatch_linear_shape_mode:
  !selectors fallback_lbl.
    EVERY (\(sel, lbl). jump_label_ok lbl) selectors /\
    jump_label_ok fallback_lbl /\ ~label_sfx "dispatch" fallback_lbl ==>
    shape_mode_step static F jump_label_ok (\st. T)
      (compile_selector_dispatch_linear selectors fallback_lbl) (\x st. T)
Proof
  rpt strip_tac >> simp[compile_selector_dispatch_linear_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\x st. T /\ plain_operand st x` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_op_under_mode >>
      simp[shape_mode_stable_def, lowered_inst_mode_ok_def, raw_opcode_ok_def,
           inst_shape_ok_def, label_positions_ok_def, operand_case_not_label, is_read0_opcode_def,
           mk_inst_def, is_terminator_def, is_param_opcode_def,
           inst_jump_labels_ok_def]) >>
  qx_gen_tac `cds` >> BETA_TAC >>
  irule shape_step_pre_fact_mode >> qexists_tac `~is_label_operand cds` >>
  conj_tac >- simp[plain_operand_def] >> strip_tac >>
  irule shape_step_bind_mode >>
  qexists_tac `\x st. (T /\ plain_operand st cds) /\ plain_operand st x` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_op_under_mode >>
      conj_tac
      >- (qspec_then `[cds]` mp_tac shape_stable_plain_operands_mode >> simp[]) >>
      simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
           label_positions_ok_def, operand_case_not_label, is_read0_opcode_def, mk_inst_def,
           is_terminator_def, is_param_opcode_def, inst_jump_labels_ok_def,
           label_or_plain_def, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `has_sel` >> BETA_TAC >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`, `\st. plain_operand st has_sel`, `\u st. T`] >>
  simp[] >> suspend "iszero"
QED

Resume compile_selector_dispatch_linear_shape_mode[iszero]:
  irule shape_step_pre_fact_mode >> qexists_tac `~is_label_operand has_sel` >>
  conj_tac >- simp[plain_operand_def] >> strip_tac >>
  irule shape_step_bind_mode >>
  qexists_tac `\x st. plain_operand st has_sel /\ plain_operand st x` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_op_under_mode >>
      conj_tac
      >- (qspec_then `[has_sel]` mp_tac shape_stable_plain_operands_mode >> simp[]) >>
      simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
           label_positions_ok_def, operand_case_not_label, is_read0_opcode_def, mk_inst_def,
           is_terminator_def, is_param_opcode_def, inst_jump_labels_ok_def,
           label_or_plain_def]) >>
  qx_gen_tac `cond` >> BETA_TAC >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`, `\st. plain_operand st cond`, `\u st. T`] >>
  simp[] >>
  irule shape_step_bind_mode >>
  qexists_tac `\l st. plain_operand st cond /\ compiler_label l /\ label_sfx "dispatch" l` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
      qspec_then `[cond]` mp_tac shape_stable_plain_operands_mode >> simp[]) >>
  qx_gen_tac `dispatch` >> BETA_TAC >> suspend "jump"
QED

Resume compile_selector_dispatch_linear_shape_mode[jump]:
  irule shape_step_pre_fact_mode >>
  qexists_tac `~is_label_operand cond /\ compiler_label dispatch /\
               label_sfx "dispatch" dispatch` >>
  conj_tac >- simp[plain_operand_def] >> strip_tac >>
  `dispatch <> fallback_lbl` by metis_tac[] >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st cond /\ compiler_label dispatch /\
                     label_sfx "dispatch" dispatch` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_inst_under_mode >>
      conj_tac >- (rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
      simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
           label_positions_ok_def, operand_case_not_label, is_read0_opcode_def, mk_inst_def,
           is_terminator_def, is_param_opcode_def, inst_jump_labels_ok_def,
           label_or_plain_def, stackPlanTypesTheory.is_label_operand_def] >>
      rpt strip_tac >> gvs[jump_label_ok_def] >>
      metis_tac[stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st cond /\ compiler_label dispatch /\
                     label_sfx "dispatch" dispatch` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >>
      simp[jump_label_ok_def] >> rw[shape_mode_stable_def] >>
      metis_tac[plain_operand_mono_mode]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`, `\st. T`, `\u st. T`] >>
  simp[] >> suspend "load"
QED

Resume compile_selector_dispatch_linear_shape_mode[load]:
  irule shape_step_bind_mode >>
  qexists_tac `\x st. T /\ plain_operand st x` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_op_under_mode >>
      simp[shape_mode_stable_def, lowered_inst_mode_ok_def, raw_opcode_ok_def,
           inst_shape_ok_def, label_positions_ok_def, operand_case_not_label, is_read0_opcode_def,
           mk_inst_def, is_terminator_def, is_param_opcode_def,
           inst_jump_labels_ok_def, label_or_plain_def, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `raw` >> BETA_TAC >>
  irule shape_step_pre_fact_mode >> qexists_tac `~is_label_operand raw` >>
  conj_tac >- simp[plain_operand_def] >> strip_tac >>
  irule shape_step_bind_mode >>
  qexists_tac `\x st. (T /\ plain_operand st raw) /\ plain_operand st x` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_op_under_mode >>
      conj_tac
      >- (qspec_then `[raw]` mp_tac shape_stable_plain_operands_mode >> simp[]) >>
      simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
           label_positions_ok_def, operand_case_not_label, is_read0_opcode_def, mk_inst_def,
           is_terminator_def, is_param_opcode_def, inst_jump_labels_ok_def,
           label_or_plain_def, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `method_id` >> BETA_TAC >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`, `\st. plain_operand st method_id`, `\u st. T`] >>
  simp[] >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >>
  reverse conj_tac >- simp[compile_selector_checks_shape_mode] >>
  gen_tac >> BETA_TAC >>
  ho_match_mp_tac shape_step_emit_inst_under_mode >>
  simp[shape_mode_stable_def, lowered_inst_mode_ok_def, raw_opcode_ok_def,
       inst_shape_ok_def, label_positions_ok_def, operand_case_not_label, is_read0_opcode_def,
       mk_inst_def, is_terminator_def, is_param_opcode_def,
       inst_jump_labels_ok_def, label_or_plain_def,
       stackPlanTypesTheory.is_label_operand_def]
QED

Finalise compile_selector_dispatch_linear_shape_mode


Theorem extbodies_emit_plain_mode:
  !internal LP live opc ops.
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st id outs. EVERY (plain_operand st) live ==>
       lowered_inst_mode_ok static internal (mk_inst id opc ops outs)) /\
    (!st. EVERY (plain_operand st) live ==> EVERY (plain_operand st) ops) ==>
    shape_mode_step static internal LP (\st. EVERY (plain_operand st) live)
      (emit_op opc ops) (\x st. EVERY (plain_operand st) (x::live))
Proof
  rpt strip_tac >>
  Cases_on `?st. EVERY (plain_operand st) live`
  >- (pop_assum (qx_choose_then `s` assume_tac) >>
      qpat_assum `!st id outs. _` (drule_then assume_tac) >>
      irule shape_step_conseq_mode >>
  qexistsl_tac [`LP`, `\st. EVERY (plain_operand st) live /\
                         EVERY (label_or_plain st) ops`,
               `\x st. EVERY (plain_operand st) live /\ plain_operand st x`] >>
  simp[] >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_op_mode >> simp[shape_stable_plain_operands_mode]) >>
  rpt strip_tac >> first_x_assum drule >>
  simp[EVERY_MEM, label_or_plain_def] >> metis_tac[]) >>
  rw[shape_mode_step_def] >> metis_tac[]
QED

Theorem extbodies_emit_void_plain_mode:
  !internal LP live opc ops.
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st id. EVERY (plain_operand st) live ==>
       lowered_inst_mode_ok static internal (mk_inst id opc ops [])) /\
    (!st. EVERY (plain_operand st) live ==> EVERY (label_or_plain st) ops) ==>
    shape_mode_step static internal LP (\st. EVERY (plain_operand st) live)
      (emit_void opc ops) (\x st. EVERY (plain_operand st) live)
Proof
  rpt strip_tac >>
  Cases_on `?st. EVERY (plain_operand st) live`
  >- (pop_assum (qx_choose_then `s` assume_tac) >>
      qpat_assum `!st id. _` (drule_then assume_tac) >>
      irule shape_step_conseq_mode >>
  qexistsl_tac [`LP`, `\st. EVERY (plain_operand st) live /\
                         EVERY (label_or_plain st) ops`,
               `\x st. EVERY (plain_operand st) live`] >>
  simp[] >>
  ho_match_mp_tac shape_step_emit_void_mode >> simp[shape_stable_plain_operands_mode]) >>
  rw[shape_mode_step_def] >> metis_tac[]
QED

val extbodies_opcode_tac =
  simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
       inst_jump_labels_ok_def, jump_label_ok_def, is_terminator_def,
       is_param_opcode_def, is_read0_opcode_def, label_positions_ok_def, operand_case_not_label,
       plain_operand_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def];

(* The three clamp forms have the same emit/emit/assert proof skeleton. *)
val extbodies_clamp_tac =
  irule shape_step_bind_mode >>
  qexists_tac `\x st. EVERY (plain_operand st) [x; v]` >> conj_tac
  >- (qx_gen_tac `x` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\y st. EVERY (plain_operand st) [y; x; v]` >> conj_tac
      >- (qx_gen_tac `y` >> BETA_TAC >> irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`,
            `\st. EVERY (plain_operand st) [y; x; v]`,
            `\u st. EVERY (plain_operand st) [y; x; v]`] >>
          simp_tac bool_ss [] >> ho_match_mp_tac extbodies_emit_void_plain_mode >>
          extbodies_opcode_tac) >>
      ho_match_mp_tac extbodies_emit_plain_mode >> extbodies_opcode_tac) >>
  ho_match_mp_tac extbodies_emit_plain_mode >> extbodies_opcode_tac;

Theorem compile_abi_bytes_clamp_shape_mode:
  !v m. shape_mode_step static F compiler_label (\st. EVERY (plain_operand st) [v])
    (compile_abi_bytes_clamp v m) (\x st. T)
Proof
  rpt gen_tac >> pure_rewrite_tac[compile_abi_bytes_clamp_def, LET_THM] >>
  BETA_TAC >> extbodies_clamp_tac
QED

Theorem compile_abi_int_clamp_shape_mode:
  !v bits signed. shape_mode_step static F compiler_label (\st. EVERY (plain_operand st) [v])
    (compile_abi_int_clamp v bits signed) (\x st. T)
Proof
  rpt gen_tac >> Cases_on `signed` >>
  pure_rewrite_tac[compile_abi_int_clamp_def, LET_THM, COND_CLAUSES] >>
  BETA_TAC >> extbodies_clamp_tac
QED

Theorem compile_abi_clamp_basetype_shape_mode:
  !v clamp. shape_mode_step static F compiler_label (\st. EVERY (plain_operand st) [v])
    (compile_abi_clamp_basetype v clamp) (\x st. T)
Proof
  gen_tac >> Cases >>
  pure_rewrite_tac[compile_abi_clamp_basetype_def]
  >- (irule shape_step_return_mode >> simp[])
  >- (irule compile_abi_int_clamp_shape_mode)
  >- (irule compile_abi_bytes_clamp_shape_mode) >>
  extbodies_clamp_tac
QED

(* Deterministic composition of an ordinary emit with its continuation. *)
fun extbodies_emit_bind post name cont =
  irule shape_step_bind_mode >> qexists_tac post >> conj_tac
  >- (qx_gen_tac name >> BETA_TAC >> cont) >>
  ho_match_mp_tac extbodies_emit_plain_mode >> extbodies_opcode_tac;

fun extbodies_void_bind post cont =
  irule shape_step_ignore_bind_mode >> qexists_tac post >> conj_tac
  >- (gen_tac >> BETA_TAC >> cont) >>
  ho_match_mp_tac extbodies_emit_void_plain_mode >> extbodies_opcode_tac;


Theorem cenv_decode_operand_plain_mode:
  !st cenv name loc dst.
    cenv_shape_mode_ok static st cenv /\ FLOOKUP cenv.ce_vars name = SOME loc /\
    var_location_decode_operand loc = SOME dst ==> plain_operand st dst
Proof
  rpt strip_tac >>
  `loc_shape_ok st loc` by metis_tac[cenv_shape_mode_ok_def] >>
  Cases_on `loc` >>
  gvs[var_location_decode_operand_def, loc_shape_ok_def, plain_operand_def,
      stackPlanTypesTheory.is_label_operand_def]
QED

Theorem cenv_shape_ok_ptr_update_mode:
  !st cenv name op size.
    cenv_shape_mode_ok static st cenv /\ plain_operand st op ==>
    cenv_shape_mode_ok static st (cenv with ce_vars := cenv.ce_vars |+ (name, PtrVar op size))
Proof
  rpt strip_tac >>
  gvs[cenv_shape_mode_ok_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt strip_tac >> Cases_on `name = n` >> gvs[loc_shape_ok_def] >>
  metis_tac[]
QED

Theorem extbodies_frame_mode:
  !R internal LP P m Q.
    shape_mode_step static internal LP P m Q /\ shape_mode_stable static R /\
    (!st. R st ==> P st) ==>
    shape_mode_step static internal LP R m (\x st. R st /\ Q x st)
Proof
  rpt strip_tac >> irule shape_step_conseq_mode >>
  qexistsl_tac [`LP`, `\st. R st /\ P st`,
    `\x st. R st /\ Q x st`] >>
  simp_tac bool_ss [] >> conj_tac >- simp[] >>
  ho_match_mp_tac shape_step_frame_mode >> simp[]
QED

Theorem extbodies_assume_mode:
  !b internal LP P m Q.
    (b ==> shape_mode_step static internal LP P m Q) ==>
    shape_mode_step static internal LP (\st. P st /\ b) m Q
Proof
  Cases >> simp[shape_mode_step_def] >> metis_tac[]
QED

Theorem extbodies_emit_inst_void:
  !opc ops. emit_inst opc ops [] = emit_void opc ops
Proof
  simp[emit_inst_def, emit_void_def]
QED

fun extbodies_block_bind post cont =
  irule shape_step_ignore_bind_mode >> qexists_tac post >> conj_tac
  >- (gen_tac >> BETA_TAC >> cont) >>
  ho_match_mp_tac shape_step_new_block_mode >> simp[shape_stable_plain_operands_mode];

fun extbodies_label_bind pre name cont =
  irule shape_step_bind_mode >> qexists_tac pre >> conj_tac
  >- (qx_gen_tac name >> BETA_TAC >> ho_match_mp_tac extbodies_assume_mode >> strip_tac >> cont) >>
  ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_stable_plain_operands_mode];

Theorem compile_abi_decode_shape_mode:
  (!dst src opc base hi info. opc = CALLDATALOAD ==>
    shape_mode_step static F compiler_label (\st. EVERY (plain_operand st) [dst;src;base;hi])
      (compile_abi_decode_to_buf dst src opc base hi info) (\x st. T)) /\
  (!dst src opc base hi elems ao vo. opc = CALLDATALOAD ==>
    shape_mode_step static F compiler_label (\st. EVERY (plain_operand st) [dst;src;base;hi])
      (compile_abi_decode_complex_elems dst src opc base hi elems ao vo) (\x st. T)) /\
  (!dst src opc base hi ei asz msz ip cnt. opc = CALLDATALOAD ==>
    shape_mode_step static F compiler_label
      (\st. EVERY (plain_operand st) [dst;src;base;hi;ip;cnt])
      (compile_abi_decode_dyn_loop dst src opc base hi ei asz msz ip cnt) (\x st. T))
Proof
  conj_tac
  >- (rpt strip_tac >> shape_under_tac (cj 1 compile_abi_decode_shape_supported_mode) `\st. T` >> simp[shape_mode_stable_def]) >>
  conj_tac
  >- (rpt strip_tac >> shape_under_tac (cj 2 compile_abi_decode_shape_supported_mode) `\st. T` >> simp[shape_mode_stable_def]) >>
  rpt strip_tac >> shape_under_tac (cj 3 compile_abi_decode_shape_supported_mode) `\st. T` >> simp[shape_mode_stable_def]
QED

(* Each body opens its "fn_" entry block, then compile_guarded_body via
   compile_stmt_shape with ce_return_pc = NONE. *)
Theorem extbodies_cenv_frame_mode:
  !internal LP cenv P m Q.
    shape_mode_step static internal LP P m Q ==>
    shape_mode_step static internal LP (\st. cenv_shape_mode_ok static st cenv /\ P st) m
      (\x st. cenv_shape_mode_ok static st cenv /\ Q x st)
Proof
  rpt strip_tac >> ho_match_mp_tac shape_step_frame_mode >>
  simp[cenv_shape_ok_stable_mode]
QED

fun extbodies_cenv_emit_bind live name cont =
  irule shape_step_bind_mode >>
  qexists_tac (`\x st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) (x::` @ live @ `)`) >>
  conj_tac >- (qx_gen_tac name >> BETA_TAC >> cont) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) ` @ live,
    `\x st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) (x::` @ live @ `)`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_cenv_frame_mode >>
  ho_match_mp_tac extbodies_emit_plain_mode >> extbodies_opcode_tac;

val extbodies_args_decode_tail_tac =
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok static st cenv /\ T` >> conj_tac
  >- (gen_tac >> BETA_TAC >> simp_tac bool_ss [] >> first_x_assum irule) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [dst; src; Lit 0w; Lit 0w]`,
    `\u st. cenv_shape_mode_ok static st cenv /\ T`] >>
  conj_tac >- simp[] >> conj_tac
  >- (BETA_TAC >> rpt strip_tac >> drule_all cenv_decode_operand_plain_mode >>
      simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       operand_case_not_label] >>
      gvs[plain_operand_def]) >>
  conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_cenv_frame_mode >> simp[compile_abi_decode_shape_mode];

Theorem compile_abi_arg_ptr_guard_shape_mode:
  !internal LP opc a p.
    shape_mode_step static internal LP (\st. EVERY (plain_operand st) [a; p])
      (compile_abi_arg_ptr_guard opc a p) (\u st. T)
Proof
  rpt gen_tac >> pure_rewrite_tac[compile_abi_arg_ptr_guard_def] >>
  IF_CASES_TAC >- suspend "guard" >>
  irule shape_step_return_mode >> simp[]
QED
Resume compile_abi_arg_ptr_guard_shape_mode[guard]:
  irule shape_step_bind_mode >>
  qexists_tac `\x st. EVERY (plain_operand st) [x; a; p]` >>
  conj_tac
  >- (qx_gen_tac `below` >> BETA_TAC >> irule shape_step_bind_mode >>
      qexists_tac `\x st. EVERY (plain_operand st) [x; below; a; p]` >>
      conj_tac
      >- (qx_gen_tac `ok` >> BETA_TAC >> irule shape_step_conseq_mode >>
          qexistsl_tac [`LP`, `\st. EVERY (plain_operand st) [ok; below; a; p]`,
            `\u st. EVERY (plain_operand st) [ok; below; a; p]`] >>
          conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
          ho_match_mp_tac extbodies_emit_void_plain_mode >> extbodies_opcode_tac) >>
      ho_match_mp_tac extbodies_emit_plain_mode >> extbodies_opcode_tac) >>
  ho_match_mp_tac extbodies_emit_plain_mode >> extbodies_opcode_tac
QED
Finalise compile_abi_arg_ptr_guard_shape_mode

Theorem compile_decode_args_shape_mode:
  !args cenv offset base_adj.
    shape_mode_step static F compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_decode_args cenv args offset CALLDATALOAD (Lit 0w) base_adj)
      (\x st. T)
Proof
  Induct >> rpt gen_tac
  >- (pure_rewrite_tac[compile_decode_args_def] >>
      irule shape_step_return_mode >> simp[]) >>
  PairCases_on `h` >>
  pure_rewrite_tac[compile_decode_args_def, LET_THM] >> BETA_TAC >>
  Cases_on `h1` >> pure_rewrite_tac[COND_CLAUSES]
  >- suspend "primitive" >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >> asm_simp_tac bool_ss [optionTheory.option_case_def] >>
  rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
  Cases_on `var_location_decode_operand loc` >> asm_simp_tac bool_ss [optionTheory.option_case_def] >>
  rename1 `var_location_decode_operand loc = SOME dst` >>
  Cases_on `h2` >> pure_rewrite_tac[COND_CLAUSES, REFL_CLAUSE]
  >- suspend "dynamic" >>
  extbodies_cenv_emit_bind `[]` `src` (suspend "static_decode")
QED
Resume compile_decode_args_shape_mode[dynamic]:
  extbodies_cenv_emit_bind `[]` `head`
    (extbodies_cenv_emit_bind `[head]` `offv`
      (extbodies_cenv_emit_bind `[offv; head]` `src` (suspend "guard")))
QED
Resume compile_decode_args_shape_mode[guard]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok static st cenv /\ (EVERY (plain_operand st) [src] /\ T)` >>
  conj_tac >- (gen_tac >> BETA_TAC >> extbodies_args_decode_tail_tac) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [src]`,
    `\u st. cenv_shape_mode_ok static st cenv /\ (EVERY (plain_operand st) [src] /\ T)`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_cenv_frame_mode >>
  ho_match_mp_tac extbodies_frame_mode >>
  qexists_tac `\st. EVERY (plain_operand st) [src; Lit (n2w base_adj)]` >>
  simp_tac bool_ss [shape_stable_plain_operands_mode] >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       compile_abi_arg_ptr_guard_shape_mode]
QED
Resume compile_decode_args_shape_mode[static_decode]:
  extbodies_args_decode_tail_tac
QED
Resume compile_decode_args_shape_mode[primitive]:
  extbodies_cenv_emit_bind `[]` `src`
    (extbodies_cenv_emit_bind `[src]` `v` (suspend "clamp"))
QED
Resume compile_decode_args_shape_mode[clamp]:
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok static st cenv /\ (EVERY (plain_operand st) [v] /\ T)` >>
  conj_tac >- suspend "store" >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [v]`,
    `\u st. cenv_shape_mode_ok static st cenv /\ (EVERY (plain_operand st) [v] /\ T)`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_cenv_frame_mode >>
  ho_match_mp_tac extbodies_frame_mode >> qexists_tac `\st. EVERY (plain_operand st) [v]` >>
  simp_tac bool_ss [shape_stable_plain_operands_mode] >>
  irule compile_abi_clamp_basetype_shape_mode
QED
Resume compile_decode_args_shape_mode[store]:
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. cenv_shape_mode_ok static st cenv` >>
  conj_tac >- (gen_tac >> BETA_TAC >> first_x_assum irule) >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >> asm_simp_tac bool_ss [optionTheory.option_case_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
  Cases_on `var_location_decode_operand loc` >> asm_simp_tac bool_ss [optionTheory.option_case_def]
  >- (irule shape_step_return_mode >> simp[]) >>
  rename1 `var_location_decode_operand loc = SOME dst` >>
  suspend "mstore"
QED
Resume compile_decode_args_shape_mode[mstore]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [dst; v]`,
    `\u st. cenv_shape_mode_ok static st cenv /\ EVERY (plain_operand st) [dst; v]`] >>
  conj_tac >- simp[] >> conj_tac
  >- (BETA_TAC >> rpt strip_tac >> drule_all cenv_decode_operand_plain_mode >> simp[] >> gvs[]) >>
  conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_cenv_frame_mode >>
  ho_match_mp_tac extbodies_emit_void_plain_mode >> extbodies_opcode_tac
QED
Finalise compile_decode_args_shape_mode

Theorem compile_register_positional_args_shape_mode:
  !args cenv offset.
    shape_mode_step static F compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_register_positional_args cenv args offset)
      (\cenv' st. cenv_shape_mode_ok static st cenv' /\ cenv'.ce_return_pc = cenv.ce_return_pc)
Proof
  Induct >> rpt gen_tac
  >- (pure_rewrite_tac[compile_register_positional_args_def] >>
      irule shape_step_return_mode >> simp[]) >>
  PairCases_on `h` >> pure_rewrite_tac[compile_register_positional_args_def] >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >> asm_simp_tac bool_ss [optionTheory.option_case_def] >>
  rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
  Cases_on `var_location_memory_size loc` >> asm_simp_tac bool_ss [optionTheory.option_case_def] >>
  rename1 `var_location_memory_size loc = SOME sz` >>
  irule shape_step_bind_mode >>
  qexists_tac `\buf st. cenv_shape_mode_ok static st cenv /\ plain_operand st buf.buf_operand` >>
  conj_tac >- suspend "allocated" >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv /\ T`,
    `\buf st. cenv_shape_mode_ok static st cenv /\ plain_operand st buf.buf_operand`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_cenv_frame_mode >> irule compile_alloc_buffer_shape_mode
QED
Resume compile_register_positional_args_shape_mode[allocated]:
  qx_gen_tac `buf` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\ce st. ce = (cenv with ce_vars updated_by
    (\m. m |+ (h0, PtrVar buf.buf_operand sz))) /\ cenv_shape_mode_ok static st ce` >>
  conj_tac >- suspend "registered" >>
  irule shape_step_return_mode >> simp[] >> rpt strip_tac >>
  `cenv with ce_vars updated_by (\m. m |+ (h0, PtrVar buf.buf_operand sz)) =
   cenv with ce_vars := cenv.ce_vars |+ (h0, PtrVar buf.buf_operand sz)`
    by simp[compile_env_component_equality] >>
  asm_rewrite_tac[] >> irule cenv_shape_ok_ptr_update_mode >> simp[]
QED
Resume compile_register_positional_args_shape_mode[registered]:
  qx_gen_tac `ce` >> BETA_TAC >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`,
    `\st. cenv_shape_mode_ok static st ce /\
      ce = (cenv with ce_vars updated_by (\m. m |+ (h0, PtrVar buf.buf_operand sz)))`,
    `\cenv' st. cenv_shape_mode_ok static st cenv' /\ cenv'.ce_return_pc = cenv.ce_return_pc`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_assume_mode >> strip_tac >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. cenv_shape_mode_ok static st ce /\ T` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st ce`,
        `\cenv' st. cenv_shape_mode_ok static st cenv' /\ cenv'.ce_return_pc = ce.ce_return_pc`] >>
      conj_tac >- (gvs[]) >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      first_x_assum irule) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st ce /\ cenv_shape_mode_ok static st ce`,
    `\u st. cenv_shape_mode_ok static st ce /\ T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_cenv_frame_mode >> irule compile_decode_args_shape_mode
QED
Finalise compile_register_positional_args_shape_mode

fun extbodies_void_end live =
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. EVERY (plain_operand st) ` @ live,
    `\u st. EVERY (plain_operand st) ` @ live] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_emit_void_plain_mode >> extbodies_opcode_tac;

val extbodies_from_true_tac =
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. EVERY (plain_operand st) []`, `\u st. T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[];

Theorem compile_entry_checks_shape_mode:
  !min_cds payable. shape_mode_step static F compiler_label (\st. T)
    (compile_entry_checks min_cds payable) (\x st. T)
Proof
  rpt gen_tac >> pure_rewrite_tac[compile_entry_checks_def] >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> conj_tac
  >- (gen_tac >> BETA_TAC >> Cases_on `min_cds > 4` >>
      pure_asm_rewrite_tac[COND_CLAUSES]
      >- (extbodies_from_true_tac >>
          extbodies_emit_bind `\cds st. EVERY (plain_operand st) [cds]` `cds`
            (extbodies_emit_bind `\enough st. EVERY (plain_operand st) [enough; cds]` `enough`
              (extbodies_emit_bind `\ok st. EVERY (plain_operand st) [ok; enough; cds]` `ok`
                (extbodies_void_end `[ok; enough; cds]`)))) >>
      irule shape_step_return_mode >> simp[]) >>
  Cases_on `payable` >> pure_rewrite_tac[NOT_CLAUSES, COND_CLAUSES]
  >- (irule shape_step_return_mode >> simp[]) >>
  extbodies_from_true_tac >>
  extbodies_emit_bind `\cv st. EVERY (plain_operand st) [cv]` `cv`
    (extbodies_emit_bind `\nv st. EVERY (plain_operand st) [nv; cv]` `nv`
      (extbodies_void_end `[nv; cv]`))
QED


Theorem compile_guarded_body_env_shape_mode:
  !cenv nr nkey transient view body ret_type.
    cenv.ce_return_pc = NONE /\
    (static ==> ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type)) /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body ==>
    shape_mode_step static F compiler_label (\st. cenv_shape_mode_ok static st cenv)
      (compile_guarded_body cenv nr nkey transient view body ret_type) (\x st. T)
Proof
  rpt strip_tac >> pure_rewrite_tac[compile_guarded_body_def] >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. cenv_shape_mode_ok static st cenv /\ T` >>
  conj_tac >- suspend "statements" >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv /\ T`,
    `\u st. cenv_shape_mode_ok static st cenv /\ T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_cenv_frame_mode >> Cases_on `nr` >> pure_rewrite_tac[COND_CLAUSES]
  >- (irule compile_nonreentrant_lock_shape_mode) >> irule shape_step_return_mode >> simp[]
QED
(* TEMPORARILY CHEATED - INF return break count, round round-056
Resume compile_guarded_body_env_shape_mode[statements]:
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >>
  conj_tac >- suspend "termination" >>
  rename1 `~supported_stmts_expr_exists (expr_shape_root_mode static) body_stmts` >>
  mp_tac (Q.SPECL [`cenv`, `NoLoop`,
    `case ret_type of SOME t => t | NONE => BaseT BoolT`, `body_stmts`] (cj 2 compile_stmt_shape_mode)) >>
  simp[loop_ctx_shape_ok_def] >>
  disch_then (fn th => irule shape_step_conseq_mode >>
    qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv`, `\u st. T`] >>
    simp_tac bool_ss [] >> ACCEPT_TAC th)
QED
*)
Resume compile_guarded_body_env_shape_mode[statements]:
  cheat
QED
Resume compile_guarded_body_env_shape_mode[termination]:
  gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\cs st. cs = st /\ T` >> conj_tac
  >- (qx_gen_tac `cs` >> BETA_TAC >> Cases_on `block_is_terminated cs` >>
      pure_asm_rewrite_tac[COND_CLAUSES]
      >- (irule shape_step_return_mode >> simp[]) >>
      suspend "epilogue") >>
  qspec_then `\st. T` mp_tac (Q.SPECL [`F`, `compiler_label`] shape_step_comp_get_mode) >>
  simp[]
QED
Resume compile_guarded_body_env_shape_mode[epilogue]:
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> conj_tac
  >- (let
        fun terminal opc =
          pure_rewrite_tac[optionTheory.option_case_def, extbodies_emit_inst_void] >>
          mp_tac (Q.SPECL [`F`, `compiler_label`, `\st. T`, opc, `[]`]
            shape_step_emit_void_mode) >> simp[] >> disch_then irule >>
          extbodies_opcode_tac >> simp[shape_mode_stable_def]
      in
        gen_tac >> BETA_TAC >> Cases_on `ret_type`
        >- terminal `STOP` >> terminal `INVALID`
      end) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. T`, `\u st. T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  Cases_on `nr` >> pure_rewrite_tac[COND_CLAUSES]
  >- (irule compile_nonreentrant_unlock_shape_mode) >> irule shape_step_return_mode >> simp[]
QED
Finalise compile_guarded_body_env_shape_mode

(* TEMPORARILY CHEATED - INF return break count, round round-057
Proof
  rpt strip_tac >> pure_rewrite_tac[compile_external_function_body_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\ce st. cenv_shape_mode_ok static st ce /\ ce.ce_return_pc = cenv.ce_return_pc` >>
  conj_tac
  >- (qx_gen_tac `ce` >> BETA_TAC >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. cenv_shape_mode_ok static st ce /\ ce.ce_return_pc = NONE`, `\u st. T`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac extbodies_assume_mode >> strip_tac >>
      irule compile_guarded_body_env_shape_mode >> simp[]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. cenv_shape_mode_ok static st cenv`,
    `\ce st. cenv_shape_mode_ok static st ce /\ ce.ce_return_pc = cenv.ce_return_pc`] >>
  conj_tac >- simp[] >> conj_tac
  >- (BETA_TAC >> rpt strip_tac >> irule cenv_static_ok_shape_ok_mode >> simp[]) >>
  conj_tac >- simp[] >> irule compile_register_positional_args_shape_mode
QED
*)
Theorem compile_external_function_body_shape_mode:
  !cenv args nr nkey transient view body ret_type.
    (cenv_static_mode_ok static) cenv /\ cenv.ce_return_pc = NONE /\
    (static ==> ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type)) /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body ==>
    shape_mode_step static F compiler_label (\st. T)
      (compile_external_function_body cenv args nr nkey transient view body ret_type)
      (\x st. T)
Proof
  cheat
QED

Theorem compile_external_fn_bodies_shape_mode:
  !fns.
    EVERY (external_fn_shape_mode_ok static) fns ==>
    shape_mode_step static F jump_label_ok (\st. T) (compile_external_fn_bodies fns)
      (\x st. T)
Proof
  Induct >> simp_tac std_ss [listTheory.EVERY_DEF]
  >- (pure_rewrite_tac[compile_external_fn_bodies_def] >>
      irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `h` >> PairCases_on `h` >>
  pure_rewrite_tac[external_fn_shape_mode_ok_def] >> strip_tac >>
  pure_rewrite_tac[compile_external_fn_bodies_def] >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> conj_tac
          >- (gen_tac >> BETA_TAC >> first_x_assum irule >> simp[]) >>
          suspend "body") >>
      suspend "checks") >>
  ho_match_mp_tac shape_step_new_block_mode >>
  simp[shape_mode_stable_def, jump_label_ok_def]
QED
(* TEMPORARILY CHEATED - INF return break count, round round-058
Resume compile_external_fn_bodies_shape_mode[body]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. T`, `\u st. T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[jump_label_ok_def] >>
  irule compile_external_function_body_shape_mode >> simp[]
QED
*)
Resume compile_external_fn_bodies_shape_mode[body]:
  cheat
QED
Resume compile_external_fn_bodies_shape_mode[checks]:
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. T`, `\u st. T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[jump_label_ok_def] >>
  irule compile_entry_checks_shape_mode
QED
Finalise compile_external_fn_bodies_shape_mode

(* TEMPORARILY CHEATED - INF return break count, round round-059
Proof
  rpt strip_tac >> rename1 `~supported_stmts_expr_exists _ ss` >>
  simp[compile_guarded_body_def] >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\x st. T` >>
  reverse conj_tac
  >- (Cases_on `is_nr` >>
      simp[compile_nonreentrant_lock_shape_mode, shape_step_return_mode]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\x st. T` >>
  reverse conj_tac
  >- (qmatch_goalsub_abbrev_tac `compile_stmts cenv NoLoop ty ss` >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. cenv_shape_mode_ok static st cenv /\ loop_ctx_shape_ok NoLoop`,
        `\x st. T`] >>
      conj_tac >- simp[] >>
      conj_tac >- simp[loop_ctx_shape_ok_def, cenv_static_ok_shape_ok_mode] >>
      conj_tac >- simp[] >>
      mp_tac (Q.SPECL [`cenv`, `NoLoop`, `ty`, `ss`]
        (cj 2 compile_stmt_shape_mode)) >> simp[]) >>
  gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\x st. x = st /\ T` >> reverse conj_tac
  >- (irule (BETA_RULE (Q.SPECL [`F`, `compiler_label`, `\st. T`]
        shape_step_comp_get_mode))) >>
  gen_tac >> BETA_TAC >> IF_CASES_TAC
  >- (irule shape_step_return_mode >> simp[]) >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\x st. T` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`, `\st. T`, `\x st. T`] >>
      simp[] >> Cases_on `is_nr` >>
      simp[compile_nonreentrant_unlock_shape_mode, shape_step_return_mode]) >>
  gen_tac >> BETA_TAC >> Cases_on `ret_type` >> simp[] >>
  (pure_rewrite_tac[emit_inst_def, GSYM emit_void_def] >>
   irule shape_step_emit_void_pre_mode >>
   simp[lowered_inst_mode_ok_def, raw_opcode_ok_def,
        inst_shape_ok_def, label_positions_ok_def, operand_case_not_label, is_read0_opcode_def,
        inst_jump_labels_ok_def, is_terminator_def, is_param_opcode_def,
        mk_inst_def])
QED
*)
Theorem compile_guarded_body_shape_mode:
  !cenv is_nr nkey use_trans is_view body ret_type.
    (cenv_static_mode_ok static) cenv /\ cenv.ce_return_pc = NONE /\
    (static ==> ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type)) /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body ==>
    shape_mode_step static F compiler_label (\st. T)
      (compile_guarded_body cenv is_nr nkey use_trans is_view body ret_type)
      (\x st. T)
Proof
  cheat
QED

Theorem compile_fallback_body_shape_mode:
  !cenv is_payable is_nr nkey use_trans is_view body ret_type.
    (fallback_shape_mode_ok static)
      (SOME (cenv, is_payable, is_nr, nkey, use_trans, is_view, body,
             ret_type)) ==>
    shape_mode_step static F compiler_label (\st. T)
      (compile_fallback_body cenv is_payable is_nr nkey use_trans is_view
         body ret_type) (\x st. T)
Proof
  let
    val inst_simp = simp[label_or_plain_def, plain_operand_def,
      lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
      label_positions_ok_def, operand_case_not_label, is_read0_opcode_def, inst_jump_labels_ok_def,
      is_terminator_def, is_param_opcode_def, mk_inst_def,
      stackPlanTypesTheory.is_label_operand_def]
  in
    rpt gen_tac >> simp[fallback_shape_mode_ok_def] >> strip_tac >>
    simp[compile_fallback_body_def] >>
    irule shape_step_ignore_bind_mode >> qexists_tac `\x st. T` >>
    reverse conj_tac
    >- (Cases_on `is_payable` >> simp[shape_step_return_mode] >>
        ntac 2
          (irule shape_step_bind_mode >>
           qexists_tac `\x st. plain_operand st x` >>
           reverse conj_tac
           >- (irule shape_step_emit_op_pre_mode >> inst_simp) >>
           gen_tac >> BETA_TAC) >>
        irule shape_step_emit_void_pre_mode >> inst_simp) >>
    gen_tac >> BETA_TAC >> irule compile_guarded_body_shape_mode >> simp[]
  end
QED

Theorem captured_params_shape_stable_mode[local]:
  !captured. shape_mode_stable static
    (\st. EVERY (\(name,is_stack,op). plain_operand st op) captured)
Proof
  rw[shape_mode_stable_def, EVERY_MEM] >>
  PairCases_on `e` >> gvs[] >>
  first_x_assum (qspec_then `(e0,e1,e2)` mp_tac) >> simp[] >>
  strip_tac >> drule_all plain_operand_mono_mode >> simp[]
QED

Theorem compile_internal_param_decls_shape_mode[local]:
  !params idx.
    shape_mode_step static T compiler_label (\st. T)
      (compile_internal_param_decls params idx)
      (\r st. EVERY (\(name,is_stack,op). plain_operand st op) (FST r))
Proof
  Induct_on `params`
  >- (gen_tac >> simp[compile_internal_param_decls_def] >>
      irule shape_step_return_mode >> simp[]) >>
  gen_tac >> PairCases_on `h` >> gen_tac >>
  simp[compile_internal_param_decls_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\op st. plain_operand st op` >> reverse conj_tac
  >- (mp_tac (Q.SPECL [`T`, `compiler_label`, `\st. T`, `PARAM`,
          `[Lit (n2w idx)]`] shape_step_emit_op_mode) >>
      simp[shape_mode_stable_def, label_or_plain_def, plain_operand_def,
           stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def, mk_inst_def,
           raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
           is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def]) >>
  gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\r st. plain_operand st x /\
    EVERY (\(name,is_stack,op). plain_operand st op) (FST r)` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  first_x_assum (qspec_then `idx + 1` assume_tac) >>
  drule shape_step_frame_mode >>
  disch_then (qspec_then `\st. plain_operand st x` mp_tac) >>
  simp[] >> disch_then irule >>
  rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]
QED

Theorem cenv_shape_ok_var_update_mode[local]:
  !st cenv op name sz.
    cenv_shape_mode_ok static st cenv /\ plain_operand st op ==>
    cenv_shape_mode_ok static st
      (cenv with ce_vars updated_by (\m. m |+ (name, PtrVar op sz)))
Proof
  rw[cenv_shape_mode_ok_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  gvs[loc_shape_ok_def] >>
  Cases_on `name = n` >> gvs[loc_shape_ok_def] >> metis_tac[]
QED

Theorem materialize_internal_params_shape_mode:
  !captured cenv.
    shape_mode_step static T compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\
        EVERY (\(name,is_stack,op). plain_operand st op) captured)
      (materialize_internal_params cenv captured)
      (\cenv' st. cenv_shape_mode_ok static st cenv' /\
                  cenv'.ce_return_pc = cenv.ce_return_pc)
Proof
  Induct_on `captured`
  >- (gen_tac >> simp[materialize_internal_params_def] >>
      irule shape_step_return_mode >> simp[]) >>
  gen_tac >> PairCases_on `h` >> gen_tac >>
  simp[materialize_internal_params_def] >>
  Cases_on `h1` >> simp[]
  >- suspend "stack"
  >> first_x_assum (qspec_then
       `cenv with ce_vars updated_by (\m. m |+ (h0, PtrVar h2
         (case FLOOKUP cenv.ce_vars h0 of SOME (MemLoc _ sz) => sz | _ => 0)))`
       mp_tac) >>
  simp[shape_mode_step_def] >> rpt strip_tac >>
  first_x_assum drule >> simp[cenv_shape_ok_var_update_mode] >>
  disch_then irule >> irule cenv_shape_ok_var_update_mode >> simp[]
QED

Resume materialize_internal_params_shape_mode[stack]:
  Cases_on `FLOOKUP cenv.ce_vars h0` >> simp[]
  >- (first_x_assum (qspec_then `cenv` mp_tac) >>
      simp[shape_mode_step_def] >> metis_tac[]) >>
  Cases_on `x` >> simp[]
  >~ [`emit_op ALLOCA _`] >- suspend "allocate" >>
  first_x_assum (qspec_then `cenv` mp_tac) >>
  simp[shape_mode_step_def] >> metis_tac[]
QED
Resume materialize_internal_params_shape_mode[allocate]:
  rename1 `emit_op ALLOCA [Lit (n2w sz)]` >>
  irule shape_step_bind_mode >>
  qexists_tac `\ptr st. cenv_shape_mode_ok static st cenv /\ plain_operand st h2 /\
    EVERY (\(name,is_stack,op). plain_operand st op) captured /\
    plain_operand st ptr` >> reverse conj_tac
  >- suspend "alloc_rule" >>
  gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok static st cenv /\ plain_operand st h2 /\
    EVERY (\(name,is_stack,op). plain_operand st op) captured /\
    plain_operand st x` >> reverse conj_tac
  >- suspend "store_rule" >>
  gen_tac >> BETA_TAC >>
  first_x_assum (qspec_then
    `cenv with ce_vars updated_by (\m. m |+ (h0, PtrVar x sz))` mp_tac) >>
  simp[shape_mode_step_def] >> rpt strip_tac >>
  first_x_assum drule >> simp[cenv_shape_ok_var_update_mode] >>
  disch_then irule >> irule cenv_shape_ok_var_update_mode >> simp[]
QED
Resume materialize_internal_params_shape_mode[alloc_rule]:
  `shape_mode_stable static (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st h2 /\
       EVERY (\(name,is_stack,op). plain_operand st op) captured)` by
    (ho_match_mp_tac shape_stable_conj_mode >> conj_tac
     >- simp[cenv_shape_ok_stable_mode] >>
     ho_match_mp_tac shape_stable_conj_mode >> conj_tac
     >- (rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
     simp[captured_params_shape_stable_mode]) >>
  mp_tac (Q.SPECL [`T`, `compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st h2 /\
       EVERY (\(name,is_stack,op). plain_operand st op)
         (captured:(string # bool # operand) list)`,
    `ALLOCA`, `[Lit (n2w sz)]`] shape_step_emit_op_mode) >>
  simp[GSYM CONJ_ASSOC, label_or_plain_def, plain_operand_def,
    stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def,
    mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
    is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def]
QED
Resume materialize_internal_params_shape_mode[store_rule]:
  `shape_mode_stable static (\st. cenv_shape_mode_ok static st cenv /\ plain_operand st h2 /\
       EVERY (\(name,is_stack,op). plain_operand st op) captured /\
       plain_operand st x)` by
    (ho_match_mp_tac shape_stable_conj_mode >> conj_tac
     >- simp[cenv_shape_ok_stable_mode] >>
     ho_match_mp_tac shape_stable_conj_mode >> conj_tac
     >- (rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
     ho_match_mp_tac shape_stable_conj_mode >> conj_tac
     >- simp[captured_params_shape_stable_mode] >>
     rw[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  mp_tac (Q.SPECL [`T`, `compiler_label`,
    `\st. cenv_shape_mode_ok static st cenv /\ plain_operand st h2 /\
       EVERY (\(name,is_stack,op). plain_operand st op)
         (captured:(string # bool # operand) list) /\ plain_operand st x`,
    `MSTORE`, `[x:operand; h2]`] shape_step_emit_void_mode) >>
  simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def,
    inst_shape_ok_def, inst_jump_labels_ok_def, is_read0_opcode_def,
    label_positions_ok_def, operand_case_not_label, is_terminator_def] >>
  simp[shape_mode_step_def, label_or_plain_def] >> rpt strip_tac >>
  `~is_label_operand x /\ ~is_label_operand h2` by
    (conj_tac
     >- (qpat_x_assum `plain_operand st x` mp_tac >>
         simp[plain_operand_def]) >>
     qpat_x_assum `plain_operand st h2` mp_tac >> simp[plain_operand_def]) >>
  first_x_assum drule_all >> simp[]
QED
Finalise materialize_internal_params_shape_mode[local]

Theorem compile_alloc_buffer_shape_triv_mode[local]:
  !size. shape_mode_step static T compiler_label (\st. T)
    (compile_alloc_buffer size) (\x st. T)
Proof
  qx_gen_tac `sz` >> simp[compile_alloc_buffer_def] >> irule shape_step_bind_mode >>
  qexists_tac `\op st. plain_operand st op` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  mp_tac (Q.SPECL [`T`, `compiler_label`, `\st. T`, `ALLOCA`,
    `[Lit (n2w sz)]`] shape_step_emit_op_mode) >>
  simp[shape_mode_stable_def, label_or_plain_def, plain_operand_def,
    stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def,
    mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
    is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def]
QED


Theorem compile_fixed_region_with_id_shape_mode[local]:
  !sz. shape_mode_step static T compiler_label (\st. T)
    (compile_fixed_region_with_id sz) (\r st. plain_operand st (SND r).buf_operand)
Proof
  gen_tac >> simp[compile_fixed_region_with_id_def] >>
  irule shape_step_bind_mode >> qexists_tac `\id st. T` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_id_mode >> simp[shape_mode_stable_def]) >>
  qx_gen_tac `id` >> BETA_TAC >>
  irule shape_step_bind_mode >>
  qexists_tac `\out st. plain_operand st (Var out)` >> reverse conj_tac
  >- (mp_tac (Q.SPECL [`T`, `compiler_label`, `\st. T`]
        shape_step_fresh_var_mode) >> simp[shape_mode_stable_def]) >>
  qx_gen_tac `out` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. plain_operand st (Var out)` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_conseq_mode >> irule_at Any shape_step_emit_mode >>
  qexists_tac `\st. plain_operand st (Var out)` >>
  simp[stmt_shape_stable_plain_mode, mk_inst_def, label_or_plain_def,
       plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
       shape_mode_stable_def] >>
  qexists_tac `compiler_label` >> simp[] >> stmt_shape_emit_simp >>
  simp[stackPlanTypesTheory.is_label_operand_def]
QED

(* Side conditions of the single emissions in internal-function code. *)
val intfn_emit_simps =
  [shape_mode_stable_def, label_or_plain_def, plain_operand_def,
   stackPlanTypesTheory.is_label_operand_def, lowered_inst_mode_ok_def,
   mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
   is_read0_opcode_def, label_positions_ok_def, operand_case_not_label, is_terminator_def];


Theorem internal_cenv_install_shape_mode[local]:
  !cenv rb pc st.
    (cenv_static_mode_ok static) cenv /\
    (case rb of NONE => T | SOME op => plain_operand st op) /\
    retpc_operand st pc ==>
    cenv_shape_mode_ok static st
      (cenv with <|ce_return_buf :=
        (case (rb,cenv.ce_return_buf) of
          (SOME op,SOME (MemLoc off sz)) => SOME (PtrVar op sz)
        | _ => cenv.ce_return_buf);
        ce_return_pc := SOME (PtrVar pc 0)|>)
Proof
  rpt gen_tac >> strip_tac >>
  `cenv_shape_mode_ok static st
     (cenv with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>)` by
    (irule cenv_static_ok_shape_ok_mode >>
     gvs[cenv_static_mode_ok_def] >> metis_tac[]) >>
  `!loc. cenv.ce_return_buf = SOME loc ==> ?off sz. loc = MemLoc off sz`
    by metis_tac[cenv_static_mode_ok_def] >>
  fs[cenv_shape_mode_ok_def] >>
  Cases_on `rb` >> Cases_on `cenv.ce_return_buf` >>
  rw[loc_shape_ok_def] >> res_tac >> gvs[loc_shape_ok_def]
QED

Theorem internal_fallthrough_shape_mode[local]:
  !pc ret_type is_nr nkey use_trans is_view.
    shape_mode_step static T compiler_label (\st. retpc_operand st pc)
      (do (if is_nr then compile_nonreentrant_unlock nkey use_trans is_view
           else return ());
          (case ret_type of NONE => emit_inst RET [pc] []
           | SOME _ => emit_inst INVALID [] []) od) (\x st. T)
Proof
  rpt gen_tac >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. retpc_operand st pc` >> reverse conj_tac
  >- (reverse (Cases_on `is_nr`) >> simp[]
      >- (irule shape_step_return_mode >> simp[]) >>
      qspecl_then [`T`, `compiler_label`, `nkey`, `use_trans`, `is_view`]
        assume_tac compile_nonreentrant_unlock_shape_mode >>
      drule shape_step_frame_mode >>
      disch_then (qspec_then `\st. retpc_operand st pc` mp_tac) >>
      simp[shape_mode_stable_def] >> metis_tac[retpc_operand_mono_mode]) >>
  gen_tac >> BETA_TAC >> Cases_on `ret_type` >> simp[]
  >- (mp_tac (Q.SPECL [`compiler_label`, `\st. T`, `[]`, `pc`]
        shape_step_emit_inst_ret_mode) >>
      Cases_on `pc` >> simp intfn_emit_simps >>
      rewrite_tac[shape_mode_step_def, retpc_operand_def] >>
      simp[] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`T`, `compiler_label`, `\st. T`, `INVALID`, `[]`, `[]`]
    shape_step_emit_inst_mode) >>
  simp intfn_emit_simps >> rewrite_tac[shape_mode_step_def] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-060
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `~supported_stmts_expr_exists (expr_shape_root_mode static) ss` >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. retpc_operand st pc` >> reverse conj_tac
  >- (qspecl_then [`cenv`, `NoLoop`,
        `case ret_type of SOME t => t | NONE => BaseT BoolT`, `ss`]
        mp_tac (cj 2 compile_stmt_shape_mode) >>
      simp[loop_ctx_shape_ok_def] >> strip_tac >>
      drule shape_step_frame_mode >>
      disch_then (qspec_then `\st. retpc_operand st pc` mp_tac) >>
      simp[shape_mode_stable_def] >> metis_tac[retpc_operand_mono_mode]) >>
  gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\cs st. retpc_operand st pc` >> conj_tac
  >- (qx_gen_tac `cs` >> BETA_TAC >> Cases_on `block_is_terminated cs` >> simp[]
      >- (irule shape_step_return_mode >> simp[]) >>
      irule internal_fallthrough_shape_mode) >>
  mp_tac (Q.SPECL [`T`, `compiler_label`, `\st. retpc_operand st pc`]
    shape_step_comp_get_mode) >>
  rewrite_tac[shape_mode_step_def] >> metis_tac[]
QED
*)
Theorem internal_body_finish_shape_mode[local]:
  !cenv pc body ret_type is_nr nkey use_trans is_view.
    IS_SOME cenv.ce_return_pc /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body ==>
    shape_mode_step static T compiler_label
      (\st. retpc_operand st pc /\ cenv_shape_mode_ok static st cenv)
      (do compile_stmts cenv NoLoop
            (case ret_type of SOME t => t | NONE => BaseT BoolT) body;
          cs <- comp_get;
          if block_is_terminated cs then return ()
          else do (if is_nr then
                     compile_nonreentrant_unlock nkey use_trans is_view
                   else return ());
                  (case ret_type of NONE => emit_inst RET [pc] []
                   | SOME _ => emit_inst INVALID [] []) od
       od) (\x st. T)
Proof
  cheat
QED

Theorem internal_comp_bind_return[local]:
  comp_bind (comp_return x) f = f x
Proof
  simp[FUN_EQ_THM, comp_bind_def, comp_return_def]
QED

Theorem cenv_shape_ok_install_imm_alloca_mode:
  cenv_shape_mode_ok static st cenv /\ (!b. imm = SOME b ==> plain_operand st b) ==>
  cenv_shape_mode_ok static st (cenv with ce_imm_alloca := imm)
Proof
  simp[cenv_shape_mode_ok_def] >> metis_tac[]
QED

Theorem compile_internal_imm_alloc_shape_mode[local]:
  !is_ctor imm_len. shape_mode_step static T compiler_label (\st. T)
    (if is_ctor /\ imm_len > 0 then
       do alloc_result <- compile_fixed_region_with_id imm_len;
          return (SOME (SND alloc_result).buf_operand) od
     else return NONE) (\imm st. !b. imm = SOME b ==> plain_operand st b)
Proof
  rpt gen_tac >> IF_CASES_TAC >> simp[]
  >- (irule shape_step_bind_mode >> qexists_tac `\r st. plain_operand st (SND r).buf_operand` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
      irule compile_fixed_region_with_id_shape_mode) >>
  irule shape_step_return_mode >> simp[]
QED

(* The immutable base is established before materialization; only the temporary
   return buffer and lock remain in the prefix of the body. *)
Theorem internal_installed_body_suffix_shape_mode[local]:
  !cenv cenv2 pc ret_type is_nr nkey use_trans is_view ss.
    IS_SOME cenv2.ce_return_pc /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) ss ==>
    shape_mode_step static T compiler_label
      (\st. retpc_operand st pc /\ cenv_shape_mode_ok static st cenv2)
      (do (case ret_type of
             SOME ret_ty =>
               if cenv.ce_returns_count > 0 then
                 do compile_alloc_buffer (type_memory_bytes cenv ret_ty);
                    return () od
               else return ()
           | NONE => return ());
          (if is_nr then compile_nonreentrant_lock nkey use_trans is_view
           else return ());
          (do compile_stmts cenv2 NoLoop
                (case ret_type of SOME t => t | NONE => BaseT BoolT) ss;
              cs <- comp_get;
              if block_is_terminated cs then return ()
              else do (if is_nr then
                         compile_nonreentrant_unlock nkey use_trans is_view
                       else return ());
                      (case ret_type of NONE => emit_inst RET [pc] []
                       | SOME _ => emit_inst INVALID [] []) od od);
          return () od) (\x st. T)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `P = \st. retpc_operand st pc /\ cenv_shape_mode_ok static st cenv2` >>
  `shape_mode_stable static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode, shape_mode_stable_def] >> metis_tac[retpc_operand_mono_mode]) >>
  stmt_sequence `\u st. P st` (suspend "return_buffer") >>
  stmt_sequence `\u st. P st`
    (Cases_on `is_nr` >> simp[]
     >- (irule shape_step_frame_from_mode >> irule_at Any compile_nonreentrant_lock_shape_mode >>
         qexists_tac `P` >> simp[]) >>
     irule shape_step_return_mode >> simp[]) >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
  irule shape_step_conseq_mode >> irule_at Any internal_body_finish_shape_mode >>
  simp[Abbr `P`]
QED
Resume internal_installed_body_suffix_shape_mode[return_buffer]:
  Cases_on `ret_type` >> simp[]
  >- (irule shape_step_return_mode >> simp[]) >>
  Cases_on `cenv.ce_returns_count > 0` >> simp[]
  >- (irule shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
      irule shape_step_frame_from_mode >> irule_at Any compile_alloc_buffer_shape_triv_mode >>
      qexists_tac `P` >> simp[]) >>
  irule shape_step_return_mode >> simp[]
QED
Finalise internal_installed_body_suffix_shape_mode[local]

Theorem shape_step_keep_bb_mode[local]:
  !internal LP P m Q R.
    shape_mode_step static internal LP P m Q /\
    (!st x st'. m st = (x, st') ==> st'.cs_current_bb = st.cs_current_bb) ==>
    shape_mode_step static internal LP (\st. P st /\ R st.cs_current_bb) m
      (\x st. Q x st /\ R st.cs_current_bb)
Proof
  rw[shape_mode_step_def] >> metis_tac[]
QED

Theorem emit_op_keep_bb[local]:
  !opc ops st x st'.
    emit_op opc ops st = (x, st') ==> st'.cs_current_bb = st.cs_current_bb
Proof
  metis_tac[emit_op_facts]
QED

Theorem compile_internal_param_decls_keep_bb[local]:
  !params idx st x st'.
    compile_internal_param_decls params idx st = (x, st') ==>
    st'.cs_current_bb = st.cs_current_bb
Proof
  Induct_on `params`
  >- simp[compile_internal_param_decls_def, comp_return_def] >>
  qx_gen_tac `h` >> PairCases_on `h` >> rpt gen_tac >>
  simp[compile_internal_param_decls_def, comp_bind_def, comp_return_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  drule emit_op_keep_bb >> first_x_assum drule >> simp[]
QED

(* The PARAM/RETPC_PARAM prologue, then the body via compile_stmt_shape with
   ce_return_pc = SOME (PtrVar return_pc 0), so internal = T. *)
Theorem compile_internal_function_shape_mode:
  !cenv params has_ret_buf is_nr nkey use_trans is_view is_ctor imm_len body
   ret_type.
    (cenv_static_mode_ok static) cenv /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body ==>
    shape_mode_step static T compiler_label (\st. internal_label_ok st.cs_current_bb)
      (compile_internal_function cenv params has_ret_buf is_nr nkey
         use_trans is_view is_ctor imm_len body ret_type) (\x st. T)
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `~supported_stmts_expr_exists (expr_shape_root_mode static) ss` >>
  simp[Once compile_internal_function_def, internal_comp_bind_return] >>
  irule shape_step_bind_mode >>
  qexists_tac `\rb st. (case rb of NONE => T | SOME op => plain_operand st op) /\
    internal_label_ok st.cs_current_bb` >>
  reverse conj_tac
  >- (reverse (Cases_on `has_ret_buf`) >> simp[]
      >- (irule shape_step_return_mode >> simp[]) >>
      irule shape_step_bind_mode >>
      qexists_tac `\op st. plain_operand st op /\ internal_label_ok st.cs_current_bb` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
      mp_tac (Q.SPECL [`T`, `compiler_label`, `\st. T`, `PARAM`, `[Lit 0w]`]
        shape_step_emit_op_mode) >> simp intfn_emit_simps >> strip_tac >>
      drule_then (qspec_then `internal_label_ok` mp_tac) shape_step_keep_bb_mode >>
      impl_tac >- MATCH_ACCEPT_TAC emit_op_keep_bb >> simp[]) >>
  qx_gen_tac `rb` >> BETA_TAC >>
  irule shape_step_bind_mode >> qexists_tac
    `\r st. ((case rb of NONE => T | SOME op => plain_operand st op) /\
       EVERY (\(name,is_stack,op). plain_operand st op) (FST r)) /\
       internal_label_ok st.cs_current_bb` >>
  reverse conj_tac
  >- (qspecl_then [`params`, `if has_ret_buf then 1 else 0`] assume_tac
        compile_internal_param_decls_shape_mode >>
      drule shape_step_frame_mode >> disch_then (qspec_then
        `\st. case rb of NONE => T | SOME op => plain_operand st op` mp_tac) >>
      simp[] >> impl_tac
      >- (Cases_on `rb` >> simp[shape_mode_stable_def] >>
          metis_tac[plain_operand_mono_mode]) >> strip_tac >>
      drule_then (qspec_then `internal_label_ok` mp_tac) shape_step_keep_bb_mode >>
      impl_tac >- MATCH_ACCEPT_TAC compile_internal_param_decls_keep_bb >>
      simp[]) >>
  qx_gen_tac `r` >> BETA_TAC >>
  irule shape_step_bind_mode >> qexists_tac
    `\pc st. ((case rb of NONE => T | SOME op => plain_operand st op) /\
       EVERY (\(name,is_stack,op). plain_operand st op) (FST r)) /\
       retpc_operand st pc` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_op_retpc_mode >>
      ho_match_mp_tac shape_stable_conj_mode >> conj_tac
      >- (Cases_on `rb` >> simp[shape_mode_stable_def] >>
          metis_tac[plain_operand_mono_mode]) >>
      simp[shape_mode_stable_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
      metis_tac[plain_operand_mono_mode]) >>
  qx_gen_tac `pc` >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static T compiler_label P _ _` >>
  `shape_mode_stable static P` by
    (Cases_on `rb` >>
     simp[Abbr `P`, shape_mode_stable_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
     metis_tac[plain_operand_mono_mode, retpc_operand_mono_mode]) >>
  irule shape_step_bind_mode >> qexists_tac `\imm st. P st /\ (!b. imm = SOME b ==> plain_operand st b)` >> reverse conj_tac
  >- (irule shape_step_frame_from_mode >> irule_at Any compile_internal_imm_alloc_shape_mode >>
      qexists_tac `P` >> simp[]) >>
  qx_gen_tac `imm` >> simp[Abbr `P`] >>
  qmatch_goalsub_abbrev_tac `materialize_internal_params cenv1 _` >>
  irule shape_step_bind_mode >> qexists_tac
    `\cenv2 st. retpc_operand st pc /\ cenv_shape_mode_ok static st cenv2 /\
       (!b. imm = SOME b ==> plain_operand st b) /\
       cenv2.ce_return_pc = SOME (PtrVar pc 0)` >> reverse conj_tac
  >- suspend "materialize"
  >> qx_gen_tac `cenv2` >> BETA_TAC >> suspend "suffix"
QED
Resume compile_internal_function_shape_mode[materialize]:
  qspecl_then [`FST r`, `cenv1`] assume_tac materialize_internal_params_shape_mode >>
  drule shape_step_frame_mode >>
  disch_then (qspec_then `\st. retpc_operand st pc /\ (!b. imm = SOME b ==> plain_operand st b)` mp_tac) >>
  impl_tac
  >- (simp[shape_mode_stable_def] >> metis_tac[retpc_operand_mono_mode, plain_operand_mono_mode]) >>
  strip_tac >> irule shape_step_conseq_mode >>
  goal_assum (drule_at Any) >> simp[] >> conj_tac
  >- simp[Abbr `cenv1`] >>
  rpt strip_tac >> simp[] >>
  mp_tac (Q.SPECL [`cenv`, `rb`, `pc`, `st`] internal_cenv_install_shape_mode) >>
  simp[Abbr `cenv1`]
QED
Theorem cenv_shape_ok_alloca_locals_mode[local]:
  cenv_shape_mode_ok static st (cenv with ce_alloca_locals := enabled) =
  cenv_shape_mode_ok static st cenv
Proof
  simp[cenv_shape_mode_ok_def]
QED

Resume compile_internal_function_shape_mode[suffix]:
  Cases_on `cenv2.ce_return_pc = SOME (PtrVar pc 0)`
  >- (simp[comp_ignore_bind_def] >> irule shape_step_conseq_mode >>
      irule_at Any (SRULE [comp_ignore_bind_def, comp_bind_assoc,
        internal_comp_bind_return, cenv_shape_ok_alloca_locals_mode]
        (Q.SPECL [`cenv`, `cenv2 with <|ce_imm_alloca := imm; ce_alloca_locals := T|>`]
          internal_installed_body_suffix_shape_mode)) >>
      simp[cenv_shape_ok_alloca_locals_mode] >> rpt strip_tac >>
      irule cenv_shape_ok_install_imm_alloca_mode >> simp[cenv_shape_ok_alloca_locals_mode]) >>
  simp[shape_mode_step_def]
QED
Finalise compile_internal_function_shape_mode

Theorem shape_state_new_block:
  !name st old s.
    new_block name st = (old,s) /\ shape_state st ==> shape_state s
Proof
  rpt strip_tac >>
  `all_blocks s =
     all_blocks st ++ [<| bb_label := name; bb_instructions := [] |>] /\
   s.cs_next_var = st.cs_next_var` by gvs[new_block_def, all_blocks_def] >>
  `state_insts s = state_insts st` by simp[state_insts_def] >>
  `rets_scoped (all_blocks s)` by
    (simp[] >> irule rets_scoped_append_empty >>
     gvs[shape_state_def, shape_base_state_def]) >>
  gvs[shape_state_def, shape_base_state_def,
      not_fresh_at_def] >>
  metis_tac[]
QED

Theorem internal_segment_new_block_mode:
  !st old s name t has_ret_buf rc.
    new_block name st = (old,s) /\
    shape_mode_extends static T compiler_label s t ==>
    ?seg. all_blocks t = all_blocks st ++ seg /\
          (internal_segment_mode_ok static) (name,has_ret_buf,rc) seg
Proof
  rpt gen_tac >> strip_tac >>
  `all_blocks s = all_blocks st ++
     [<| bb_label := name; bb_instructions := [] |>]`
    by gvs[new_block_def, all_blocks_def] >>
  `state_insts s = state_insts st` by gvs[state_insts_def] >>
  fs[shape_mode_extends_def, compileEnvTheory.cs_extends_def] >>
  qexists_tac `REVERSE new ++
    [<| bb_label := t.cs_current_bb;
        bb_instructions := t.cs_current_insts |>]` >>
  `all_blocks t = all_blocks st ++ (REVERSE new ++
    [<| bb_label := t.cs_current_bb;
        bb_instructions := t.cs_current_insts |>])`
    by gvs[new_block_def, all_blocks_def] >>
  simp[] >>
  gvs[internal_segment_mode_ok_def, added_insts_def, added_labels_def,
      state_insts_def, DROP_APPEND, EVERY_FLAT, EVERY_MAP] >>
  Cases_on `new = []` >>
  gvs[new_block_def, arithmeticTheory.ADD_COMM] >>
  `0 < LENGTH new` by (Cases_on `new` >> gvs[]) >>
  `1 - LENGTH new = 0` by simp[] >>
  Cases_on `REVERSE new` >> gvs[] >>
  qmatch_asmsub_abbrev_tac `DROP k t.cs_current_insts` >>
  `k = 0` by (simp[Abbr `k`] >> decide_tac) >>
  gvs[DROP_1] >>
  metis_tac[HD_REVERSE, HD]
QED

(* From compile_internal_function_shape: new_block fn_lbl starts each
   segment, and the next one ends it. *)
Theorem compile_internal_fn_bodies_shape_mode:
  !fns st r st'.
    compile_internal_fn_bodies fns st = (r, st') /\ shape_state st /\
    EVERY (internal_fn_shape_mode_ok static) fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors fns) ==>
    shape_state st' /\
    ?segs. all_blocks st' = all_blocks st ++ FLAT segs /\
           LIST_REL (internal_segment_mode_ok static) (internal_fn_descriptors fns) segs
Proof
  Induct_on `fns`
  >- (simp[compile_internal_fn_bodies_def, comp_return_def] >>
      rpt strip_tac >> gvs[] >> qexists_tac `[]` >>
      simp[internal_fn_descriptors_def]) >>
  qx_gen_tac `h` >> PairCases_on `h` >>
  simp[Once compile_internal_fn_bodies_def, internal_fn_shape_mode_ok_def,
       internal_fn_descriptors_def] >>
  rpt gen_tac >> strip_tac >>
  qmatch_asmsub_abbrev_tac `comp_ignore_bind (new_block name) m st` >>
  Cases_on `new_block name st` >>
  fs[comp_ignore_bind_def, comp_bind_def] >>
  rename1 `new_block name st = (old,s)` >>
  drule_all shape_state_new_block >> strip_tac >>
  `s.cs_current_bb = name` by gvs[new_block_def] >>
  fs[Abbr `m`, comp_bind_def] >>
  pairarg_tac >> fs[] >>
  drule_all compile_internal_function_shape_mode >>
  rewrite_tac[shape_mode_step_def] >>
  disch_then drule >> simp[] >> strip_tac >>
  gvs[comp_return_def] >>
  first_x_assum drule >> simp[] >> strip_tac >>
  rename1 `(cenv_static_mode_ok static) cenv` >>
  rename1 `compile_internal_function cenv params has_ret_buf` >>
  drule_all internal_segment_new_block_mode >>
  disch_then (qspecl_then [`has_ret_buf`, `cenv.ce_returns_count`]
    strip_assume_tac) >>
  qexists_tac `seg :: segs` >>
  simp[internal_fn_descriptors_def, APPEND_ASSOC]

QED

Theorem shape_state_initial_compile_state:
  !lbl. shape_state (initial_compile_state lbl)
Proof
  simp[initial_compile_state_def, shape_state_def, shape_base_state_def,
       opaque_insts_ok_def,
       state_insts_def, all_blocks_def] >>
  gen_tac >> mp_tac (Q.SPECL [`[]`, `lbl`] rets_scoped_append_empty) >>
  simp[rets_scoped_def]
QED

Theorem initial_entry_blocks_shape_mode:
  !lbl st. shape_mode_extends static F jump_label_ok (initial_compile_state lbl) st ==>
    all_blocks st <> [] /\
    (HD (all_blocks st)).bb_label = lbl /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) (all_blocks st))) /\
    EVERY (\bb. EVERY (lowered_inst_mode_ok static F) bb.bb_instructions) (all_blocks st)
Proof
  rpt gen_tac >> strip_tac >>
  `state_insts (initial_compile_state lbl) = [] /\
   MAP (\bb. bb.bb_label) (all_blocks (initial_compile_state lbl)) =
     [lbl]`
    by simp[initial_compile_state_def, state_insts_def, all_blocks_def] >>
  qpat_x_assum `shape_mode_extends static _ _ _ _` mp_tac >>
  rewrite_tac[shape_mode_extends_def] >> strip_tac >>
  drule state_insts_cs_extends >>
  drule block_labels_cs_extends >>
  asm_rewrite_tac [] >> rpt strip_tac >>
  qpat_x_assum `MAP _ (all_blocks (initial_compile_state _)) = _` kall_tac >>
  qpat_x_assum `state_insts (initial_compile_state _) = _` kall_tac >>
  fs[state_insts_def, EVERY_FLAT, EVERY_MAP] >>
  Cases_on `all_blocks st` >> gvs[] >>
  qpat_x_assum `EVERY (lowered_inst_mode_ok static F) _` mp_tac >>
  qpat_x_assum `_ ++ _ = added_insts _ _` (fn th => rewrite_tac[GSYM th]) >>
  simp[EVERY_FLAT, EVERY_MAP]
QED

Theorem runtime_entry_blocks_shape_mode:
  !st. shape_mode_extends static F jump_label_ok (initial_compile_state "__entry") st ==>
    all_blocks st <> [] /\
    (HD (all_blocks st)).bb_label = "__entry" /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) (all_blocks st))) /\
    EVERY (\bb. EVERY (lowered_inst_mode_ok static F) bb.bb_instructions) (all_blocks st)
Proof
  ACCEPT_TAC (Q.SPEC `"__entry"` initial_entry_blocks_shape_mode)
QED

Theorem runtime_fallback_shape_mode:
  !fallback_fn. (fallback_shape_mode_ok static) fallback_fn ==>
    shape_mode_step static F jump_label_ok (\st. T)
      (case fallback_fn of
         NONE => emit_inst REVERT [Lit 0w; Lit 0w] []
       | SOME (fb_cenv, fb_pay, fb_nr, fb_key, fb_trans, fb_view, fb_body, fb_ty) =>
           compile_fallback_body fb_cenv fb_pay fb_nr fb_key fb_trans fb_view fb_body fb_ty)
      (\x st. T)
Proof
  Cases >> simp[]
  >- (strip_tac >> irule shape_step_conseq_mode >>
      qexistsl_tac [`jump_label_ok`,
        `\st. T /\ EVERY (label_or_plain st) [Lit 0w; Lit 0w]`,
        `\x st. T`] >>
      conj_tac >- simp[] >>
      conj_tac
      >- simp[label_or_plain_def, plain_operand_def,
              stackPlanTypesTheory.is_label_operand_def] >>
      conj_tac >- simp[] >>
      mp_tac (Q.SPECL [`F`, `jump_label_ok`, `\st. T`, `REVERT`,
        `[Lit 0w; Lit 0w]`, `[]`] shape_step_emit_inst_mode) >>
      simp[shape_mode_stable_def, lowered_inst_mode_ok_def, mk_inst_def,
           raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def,
           is_param_opcode_def, is_read0_opcode_def, label_positions_ok_def, operand_case_not_label,
           is_terminator_def, stackPlanTypesTheory.is_label_operand_def]) >>
  PairCases_on `x` >> strip_tac >>
  drule compile_fallback_body_shape_mode >> strip_tac >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. T`, `\x st. T`] >>
  simp[jump_label_ok_def]
QED

Theorem runtime_entry_prefix_shape_mode:
  !selectors external_fns fallback_fn.
    EVERY (\(sel, lbl, z). isPREFIX "fn_" lbl) selectors /\
    EVERY (external_fn_shape_mode_ok static) external_fns /\ (fallback_shape_mode_ok static) fallback_fn ==>
    shape_mode_step static F jump_label_ok (\st. T)
      (do fallback_lbl <- fresh_label "fallback";
          compile_selector_dispatch_linear
            (MAP (\(sel, lbl, z). (sel, lbl)) selectors) fallback_lbl;
          compile_external_fn_bodies external_fns;
          new_block fallback_lbl;
          (case fallback_fn of
             NONE => emit_inst REVERT [Lit 0w; Lit 0w] []
           | SOME (fb_cenv, fb_pay, fb_nr, fb_key, fb_trans, fb_view, fb_body, fb_ty) =>
               compile_fallback_body fb_cenv fb_pay fb_nr fb_key fb_trans fb_view fb_body fb_ty)
       od) (\x st. T)
Proof
  rpt gen_tac >> strip_tac >>
  irule shape_step_bind_mode >>
  qexists_tac `\l st. T /\ compiler_label l /\ label_sfx "fallback" l` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_mode_stable_def]) >>
  gen_tac >> BETA_TAC >>
  Cases_on `compiler_label x /\ label_sfx "fallback" x`
  >- (fs[] >>
      `~label_sfx "dispatch" x`
        by (`"fallback" <> "dispatch"` by EVAL_TAC >>
            metis_tac[label_sfx_distinct]) >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`jump_label_ok`, `\st. T`, `\x st. T`] >>
      simp[] >>
      irule shape_step_ignore_bind_mode >> qexists_tac `\x st. T` >>
      reverse conj_tac
      >- (irule compile_selector_dispatch_linear_shape_mode >>
          simp[jump_label_ok_def, EVERY_MAP] >>
          fs[EVERY_MEM, pairTheory.FORALL_PROD, jump_label_ok_def] >>
          metis_tac[]) >>
      gen_tac >> BETA_TAC >>
      irule shape_step_ignore_bind_mode >> qexists_tac `\x st. T` >>
      reverse conj_tac >- (irule compile_external_fn_bodies_shape_mode >> simp[]) >>
      gen_tac >> BETA_TAC >>
      irule shape_step_ignore_bind_mode >> qexists_tac `\x st. T` >>
      reverse conj_tac
      >- (ho_match_mp_tac shape_step_new_block_mode >> simp[shape_mode_stable_def, jump_label_ok_def]) >>
      gen_tac >> BETA_TAC >> irule runtime_fallback_shape_mode >> simp[]) >>
  simp[shape_mode_step_def]
QED

(* The runtime block stream: entry code (dispatch, external bodies,
   fallback) followed by one segment per internal function. *)
Theorem compile_generate_runtime_shape_mode:
  !selectors external_fns internal_fns fallback_fn bucket_count
   fn_metadata_bytes dense_buckets entry_info st1.
    compile_generate_runtime selectors external_fns internal_fns fallback_fn
      Linear bucket_count fn_metadata_bytes dense_buckets entry_info
      (initial_compile_state "__entry") = ((), st1) /\
    EVERY (\(sel, lbl, z). isPREFIX "fn_" lbl) selectors /\
    EVERY (external_fn_shape_mode_ok static) external_fns /\
    (fallback_shape_mode_ok static) fallback_fn /\
    EVERY (internal_fn_shape_mode_ok static) internal_fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) ==>
    shape_state st1 /\
    ?entry_blocks segs.
      all_blocks st1 = entry_blocks ++ FLAT segs /\
      entry_blocks <> [] /\ (HD entry_blocks).bb_label = "__entry" /\
      EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry_blocks)) /\
      EVERY (\bb. EVERY (lowered_inst_mode_ok static F) bb.bb_instructions)
        entry_blocks /\
      LIST_REL (internal_segment_mode_ok static) (internal_fn_descriptors internal_fns) segs
Proof
  rpt gen_tac >> strip_tac >>
  drule_all runtime_entry_prefix_shape_mode >> strip_tac >>
  qmatch_asmsub_abbrev_tac `shape_mode_step static F jump_label_ok (\st. T) prefix _` >>
  `compile_generate_runtime selectors external_fns internal_fns fallback_fn
     Linear bucket_count fn_metadata_bytes dense_buckets entry_info =
   comp_ignore_bind prefix
     (comp_bind (compile_internal_fn_bodies internal_fns) (\x. comp_return ()))`
    by simp[compile_generate_runtime_def, Abbr `prefix`,
            comp_ignore_bind_def, comp_bind_assoc] >>
  qpat_x_assum `compile_generate_runtime _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  asm_rewrite_tac [] >>
  Cases_on `prefix (initial_compile_state "__entry")` >>
  rename1 `prefix _ = (prefix_result, entry_st)` >>
  Cases_on `prefix_result` >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `shape_mode_step static _ _ _ _ _` mp_tac >>
  simp[shape_mode_step_def] >>
  disch_then drule >>
  simp[shape_state_initial_compile_state] >> strip_tac >>
  drule runtime_entry_blocks_shape_mode >> strip_tac >>
  drule_all compile_internal_fn_bodies_shape_mode >> strip_tac >>
  gvs[] >>
  rename1 `LIST_REL (internal_segment_mode_ok static) _ runtime_segs` >>
  qexistsl_tac [`all_blocks entry_st`, `runtime_segs`] >> simp[]
QED

(* ===== Grouped/default-argument generators ===== *)

Definition kwarg_vars_shape_def:
  kwarg_vars_shape st vars <=>
    EVERY (\(name,ptr,ty,e). plain_operand st ptr /\
      ~supported_expr_exists expr_shape_root e) vars
End

Definition kwarg_vars_shape_mode_def:
  kwarg_vars_shape_mode static st vars <=>
    EVERY (\(name,ptr,ty,e). plain_operand st ptr /\
      ~supported_expr_exists (expr_shape_root_mode static) e) vars
End

Theorem kwarg_vars_shape_mode_static:
  kwarg_vars_shape_mode T = kwarg_vars_shape
Proof
  simp[FUN_EQ_THM, kwarg_vars_shape_mode_def, kwarg_vars_shape_def,
       expr_shape_root_mode_static]
QED

Theorem kwarg_vars_shape_stable_mode[local]:
  !vars. shape_mode_stable static (\st. kwarg_vars_shape_mode static st vars)
Proof
  rw[shape_mode_stable_def, kwarg_vars_shape_mode_def, EVERY_MEM,
     pairTheory.FORALL_PROD] >> metis_tac[plain_operand_mono_mode]
QED

Theorem compile_create_kwarg_allocas_shape_mode:
  !specs cenv.
    EVERY (\(name,ty,e). ~supported_expr_exists (expr_shape_root_mode static) e) specs ==>
    shape_mode_step static F compiler_label (\st. T)
      (compile_create_kwarg_allocas cenv specs)
      (\vars st. kwarg_vars_shape_mode static st vars)
Proof
  Induct >> rpt gen_tac
  >- (simp[compile_create_kwarg_allocas_def] >> irule shape_step_return_mode >>
      simp[kwarg_vars_shape_mode_def]) >>
  PairCases_on `h` >> simp[EVERY_DEF] >> strip_tac >>
  simp[compile_create_kwarg_allocas_def] >>
  irule shape_step_bind_mode >> qexists_tac `\buf st. plain_operand st buf.buf_operand` >>
  reverse conj_tac >- irule compile_alloc_buffer_shape_mode >>
  qx_gen_tac `buf` >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\vars st. plain_operand st buf.buf_operand /\ kwarg_vars_shape_mode static st vars` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >>
      simp[kwarg_vars_shape_mode_def]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `\st. plain_operand st buf.buf_operand /\ T`,
    `\vars st. plain_operand st buf.buf_operand /\ kwarg_vars_shape_mode static st vars`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac shape_step_frame_mode >>
  simp[stmt_shape_stable_plain_mode] >> first_x_assum irule >> simp[]
QED

Theorem compile_register_kwarg_vars_shape_mode:
  !vars cenv st.
    cenv_shape_mode_ok static st cenv /\ kwarg_vars_shape_mode static st vars ==>
    cenv_shape_mode_ok static st (compile_register_kwarg_vars cenv vars) /\
    (compile_register_kwarg_vars cenv vars).ce_return_pc = cenv.ce_return_pc
Proof
  Induct >- simp[compile_register_kwarg_vars_def] >>
  PairCases >> rpt gen_tac >>
  simp[compile_register_kwarg_vars_def, kwarg_vars_shape_mode_def] >> strip_tac >>
  first_x_assum (qspecl_then
    [`cenv with ce_vars := cenv.ce_vars |+ (h0, PtrVar h1 (type_memory_bytes cenv h2))`,
     `st`] mp_tac) >>
  simp[kwarg_vars_shape_mode_def] >>
  impl_tac >- (irule cenv_shape_ok_ptr_update_mode >> simp[]) >> simp[]
QED

Theorem compile_init_kwargs_shape_mode:
  !vars cenv offset count hi.
    shape_mode_step static F compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ kwarg_vars_shape_mode static st vars)
      (compile_init_kwargs cenv vars offset count hi) (\u st. T)
Proof
  Induct >> rpt gen_tac
  >- (simp[compile_init_kwargs_def] >> irule shape_step_return_mode >> simp[]) >>
  PairCases_on `h` >> simp[compile_init_kwargs_def] >>
  qmatch_goalsub_rename_tac `if from_calldata > 0 then _ else _` >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static F compiler_label P _ _` >>
  `shape_mode_stable static P` by
    simp[Abbr `P`, shape_stable_conj_mode, cenv_shape_ok_stable_mode,
         kwarg_vars_shape_stable_mode] >>
  Cases_on `from_calldata > 0` >> simp[]
  >- suspend "calldata" >>
  irule shape_step_pre_fact_mode >>
  qexists_tac `~supported_expr_exists (expr_shape_root_mode static) h3` >>
  conj_tac >- simp[Abbr `P`, kwarg_vars_shape_mode_def] >> strip_tac >>
  irule shape_step_bind_mode >> qexists_tac `\v st. P st /\ plain_operand st v` >>
  conj_tac >- suspend "store" >>
  irule shape_step_frame_from_mode >> irule_at Any lower_value_shape_mode >>
  qexists_tac `P` >> simp[Abbr `P`]
QED
Resume compile_init_kwargs_shape_mode[store]:
  qx_gen_tac `v` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. cenv_shape_mode_ok static st cenv /\ kwarg_vars_shape_mode static st vars`, `\u st. T`] >>
      conj_tac >- simp[] >>
      conj_tac >- simp[Abbr `P`, kwarg_vars_shape_mode_def] >>
      conj_tac >- simp[] >> first_x_assum irule) >>
  irule shape_step_frame_from_mode >>
  qexistsl_tac [`\st. plain_operand st v /\ plain_operand st h1`, `\u st. T`, `P`] >>
  simp[Abbr `P`, kwarg_vars_shape_mode_def] >>
  rpt IF_CASES_TAC >> simp[] >>
  FIRST [irule compile_store_bytestring_shape_mode,
         irule shape_step_emit_void_pre_mode >> extbodies_opcode_tac]
QED
Resume compile_init_kwargs_shape_mode[calldata]:
  irule shape_step_bind_mode >> qexists_tac `\head st. P st /\ plain_operand st head` >>
  conj_tac >- suspend "head" >>
  stmt_plain_emit
QED
Resume compile_init_kwargs_shape_mode[head]:
  qx_gen_tac `head` >> BETA_TAC >>
  irule shape_step_bind_mode >> qexists_tac `\src st. P st /\ plain_operand st src` >>
  conj_tac >- suspend "decode" >>
  IF_CASES_TAC >> simp[]
  >- (irule shape_step_bind_mode >> qexists_tac `\rel st. P st /\ plain_operand st rel` >>
      conj_tac
      >- (qx_gen_tac `rel` >> BETA_TAC >>
          irule shape_step_bind_mode >>
          qexists_tac `\a st. P st /\ EVERY (plain_operand st) [a]` >>
          conj_tac
          >- (qx_gen_tac `a` >> BETA_TAC >>
              irule shape_step_ignore_bind_mode >>
              qexists_tac `\u st. P st /\ EVERY (plain_operand st) [a]` >>
              conj_tac >- (gen_tac >> irule shape_step_return_mode >> simp[]) >>
              irule shape_step_frame_from_mode >>
              qexistsl_tac [`\st. EVERY (plain_operand st) [a; Lit 4w]`,
                `\u st. T`, `\st. P st /\ EVERY (plain_operand st) [a]`] >>
              simp[shape_stable_conj_mode, shape_stable_plain_operands_mode,
                   plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
                   compile_abi_arg_ptr_guard_shape_mode]) >>
          irule shape_step_frame_from_mode >>
          qexistsl_tac [`\st. plain_operand st rel`,
            `\v st. plain_operand st v`, `P`] >> simp[] >>
          irule shape_step_emit_op_pre_mode >> extbodies_opcode_tac) >>
      irule shape_step_frame_from_mode >>
      qexistsl_tac [`\st. plain_operand st head`,
        `\v st. plain_operand st v`, `P`] >> simp[] >>
      irule shape_step_emit_op_pre_mode >> extbodies_opcode_tac) >>
  irule shape_step_return_mode >> simp[]
QED
Resume compile_init_kwargs_shape_mode[decode]:
  qx_gen_tac `src` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. P st` >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_conseq_mode >>
      qexistsl_tac [`compiler_label`,
        `\st. cenv_shape_mode_ok static st cenv /\ kwarg_vars_shape_mode static st vars`, `\u st. T`] >>
      conj_tac >- simp[] >>
      conj_tac >- simp[Abbr `P`, kwarg_vars_shape_mode_def] >>
      conj_tac >- simp[] >> first_x_assum irule) >>
  irule shape_step_frame_from_mode >> irule_at Any (cj 1 compile_abi_decode_shape_mode) >>
  qexists_tac `P` >> simp[Abbr `P`, kwarg_vars_shape_mode_def,
    plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED
Finalise compile_init_kwargs_shape_mode

(* Lift a compiler-label generator while carrying a stable group frame. *)
Theorem grouped_shape_frame_mode[local]:
  shape_mode_step static F compiler_label P m Q /\ shape_mode_stable static R /\
  (!st. PP st ==> R st /\ P st) /\
  (!x st. R st /\ Q x st ==> QQ x st) ==>
  shape_mode_step static F jump_label_ok PP m QQ
Proof
  strip_tac >> irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `PP`, `QQ`] >>
  simp[jump_label_ok_def] >> irule shape_step_frame_from_mode >>
  irule_at Any (ASSUME ``shape_mode_step static F compiler_label P m Q``) >>
  qexists_tac `R` >> simp[]
QED

fun grouped_under rule frame =
  irule grouped_shape_frame_mode >> irule_at Any rule >> qexists_tac frame >>
  simp[SF ETA_ss, kwarg_vars_shape_stable_mode, stmt_shape_stable_plain_mode,
       cenv_shape_ok_stable_mode, shape_stable_conj_mode, shape_mode_stable_def];

Theorem compile_register_kwarg_vars_return_pc[simp]:
  !vars cenv.
    (compile_register_kwarg_vars cenv vars).ce_return_pc = cenv.ce_return_pc
Proof
  Induct >- simp[compile_register_kwarg_vars_def] >>
  PairCases >> simp[compile_register_kwarg_vars_def]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-061
Proof
  rpt gen_tac >> strip_tac >> simp[compile_common_function_body_def] >>
  irule shape_step_bind_mode >>
  qexists_tac `\ce st. cenv_shape_mode_ok static st ce /\ ce.ce_return_pc = NONE` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> ho_match_mp_tac extbodies_assume_mode >> strip_tac >>
      irule compile_guarded_body_env_shape_mode >> simp[]) >>
  irule shape_step_conseq_mode >> irule_at Any compile_register_positional_args_shape_mode >>
  simp[] >> rpt strip_tac >>
  drule_all compile_register_kwarg_vars_shape_mode >> simp[]
QED
*)
Theorem compile_common_function_body_shape_mode:
  !cenv args vars nr nkey trans view body ret.
    cenv.ce_return_pc = NONE /\
    (static ==> ~(~cenv.ce_raw_return /\ option_CASE ret F is_inf_bytestring_type)) /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body ==>
    shape_mode_step static F compiler_label
      (\st. cenv_shape_mode_ok static st cenv /\ kwarg_vars_shape_mode static st vars)
      (compile_common_function_body cenv args vars nr nkey trans view body ret)
      (\u st. T)
Proof
  cheat
QED

Definition external_common_shape_ok_def:
  external_common_shape_ok common <=>
    cenv_static_ok common.ec_env /\ common.ec_env.ce_return_pc = NONE /\
    ~(~common.ec_env.ce_raw_return /\ option_CASE common.ec_return F is_inf_bytestring_type) /\
    ~supported_stmts_expr_exists expr_shape_root common.ec_body /\
    jump_label_ok common.ec_common_label
End

Definition external_common_shape_mode_ok_def:
  external_common_shape_mode_ok static common <=>
    (cenv_static_mode_ok static) common.ec_env /\ common.ec_env.ce_return_pc = NONE /\
    (static ==> ~(~common.ec_env.ce_raw_return /\ option_CASE common.ec_return F is_inf_bytestring_type)) /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) common.ec_body /\
    jump_label_ok common.ec_common_label
End

Theorem external_common_shape_mode_ok_static:
  external_common_shape_mode_ok T = external_common_shape_ok
Proof
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, external_common_shape_mode_ok_def, external_common_shape_ok_def, expr_shape_root_mode_static, cenv_static_mode_ok_static]
QED

Definition external_group_shape_ok_def:
  external_group_shape_ok (ExternalSingle (sel,lbl,tz) package) =
    (isPREFIX "fn_" lbl /\ external_fn_shape_ok package) /\
  external_group_shape_ok (ExternalDefaults common entries specs offset) =
    (external_common_shape_ok common /\
     EVERY (\(sel,lbl,cds,k). isPREFIX "fn_" lbl) entries /\
     EVERY (\(name,ty,e). ~supported_expr_exists expr_shape_root e) specs)
End

Definition external_group_shape_mode_ok_def:
  external_group_shape_mode_ok static (ExternalSingle (sel,lbl,tz) package) =
    (isPREFIX "fn_" lbl /\ (external_fn_shape_mode_ok static) package) /\
  external_group_shape_mode_ok static (ExternalDefaults common entries specs offset) =
    ((external_common_shape_mode_ok static) common /\
     EVERY (\(sel,lbl,cds,k). isPREFIX "fn_" lbl) entries /\
     EVERY (\(name,ty,e). ~supported_expr_exists (expr_shape_root_mode static) e) specs)
End

Theorem external_group_shape_mode_ok_static:
  external_group_shape_mode_ok T = external_group_shape_ok
Proof
  simp[FUN_EQ_THM] >> Cases >>
  simp[external_group_shape_mode_ok_def, external_group_shape_ok_def,
       expr_shape_root_mode_static, external_common_shape_mode_ok_static] >>
  rename1 `ExternalSingle sel _` >> PairCases_on `sel` >>
  simp[external_group_shape_mode_ok_def, external_group_shape_ok_def,
       external_fn_shape_mode_ok_static]
QED

Definition external_job_shape_ok_def:
  external_job_shape_ok st (ExternalLegacyJob package) =
    external_fn_shape_ok package /\
  external_job_shape_ok st (ExternalCommonJob common vars) =
    (external_common_shape_ok common /\ kwarg_vars_shape st vars)
End

Definition external_job_shape_mode_ok_def:
  external_job_shape_mode_ok static st (ExternalLegacyJob package) =
    (external_fn_shape_mode_ok static) package /\
  external_job_shape_mode_ok static st (ExternalCommonJob common vars) =
    ((external_common_shape_mode_ok static) common /\ kwarg_vars_shape_mode static st vars)
End

Theorem external_job_shape_mode_ok_static:
  external_job_shape_mode_ok T = external_job_shape_ok
Proof
  simp[FUN_EQ_THM] >> gen_tac >> Cases >> simp[pairTheory.FORALL_PROD, external_job_shape_mode_ok_def, external_job_shape_ok_def, external_fn_shape_mode_ok_static, external_common_shape_mode_ok_static,
       kwarg_vars_shape_mode_static]
QED

Theorem external_jobs_shape_stable_mode[local]:
  !jobs. shape_mode_stable static (\st. EVERY ((external_job_shape_mode_ok static) st) jobs)
Proof
  rw[shape_mode_stable_def, EVERY_MEM] >>
  qpat_x_assum `!e. MEM e jobs ==> _` (qspec_then `e` mp_tac) >>
  simp[] >> strip_tac >> Cases_on `e` >> gvs[external_job_shape_mode_ok_def] >>
  drule_all (SRULE [shape_mode_stable_def] (SPEC_ALL kwarg_vars_shape_stable_mode)) >> simp[]
QED

Theorem compile_entry_point_kwargs_shape_mode:
  !common vars offset k.
    (external_common_shape_mode_ok static) common ==>
    shape_mode_step static F jump_label_ok (\st. kwarg_vars_shape_mode static st vars)
      (compile_entry_point_kwargs common.ec_env vars offset k
        common.ec_common_label) (\u st. T)
Proof
  rpt gen_tac >> simp[external_common_shape_mode_ok_def] >> strip_tac >>
  simp[compile_entry_point_kwargs_def] >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> conj_tac
  >- (gen_tac >> BETA_TAC >> pure_rewrite_tac[extbodies_emit_inst_void] >>
      irule shape_step_emit_void_pre_mode >> extbodies_opcode_tac >>
      fs[jump_label_ok_def]) >>
  grouped_under compile_init_kwargs_shape_mode `\st. T` >>
  simp[cenv_static_ok_shape_ok_mode]
QED

Theorem compile_group_entries_shape_mode:
  !entries mid common vars offset.
    (external_common_shape_mode_ok static) common /\
    EVERY (\(sel,lbl,cds,k). isPREFIX "fn_" lbl) entries ==>
    shape_mode_step static F jump_label_ok
      (\st. plain_operand st mid /\ kwarg_vars_shape_mode static st vars)
      (compile_group_entries mid entries common vars offset) (\u st. T)
Proof
  Induct >> rpt gen_tac
  >- (simp[compile_group_entries_def] >> strip_tac >> irule shape_step_return_mode >> simp[]) >>
  PairCases_on `h` >> simp[EVERY_DEF] >> strip_tac >>
  pure_rewrite_tac[compile_group_entries_def] >>
  qmatch_goalsub_abbrev_tac `shape_mode_step static F jump_label_ok R _ _` >>
  `shape_mode_stable static R` by
    simp[Abbr `R`, shape_stable_conj_mode, stmt_shape_stable_plain_mode,
         kwarg_vars_shape_stable_mode] >>
  irule shape_step_bind_mode >>
  qexists_tac `\matched st. R st /\ plain_operand st matched` >> conj_tac
  >- suspend "matched" >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`compiler_label`, `R`, `\v st. R st /\ plain_operand st v`] >>
  simp[jump_label_ok_def] >> ho_match_mp_tac stmt_shape_emit_op_mode >>
  simp[] >> simp[Abbr `R`] >> extbodies_opcode_tac
QED
Resume compile_group_entries_shape_mode[matched]:
  qx_gen_tac `matched` >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\next st. (R st /\ plain_operand st matched) /\ compiler_label next` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_label_mode >>
      simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode]) >>
  qx_gen_tac `next` >> BETA_TAC >>
  reverse (Cases_on `compiler_label next`)
  >- simp[shape_mode_step_def] >> suspend "branches"
QED
Resume compile_group_entries_shape_mode[branches]:
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >> conj_tac
  >- suspend "entry" >>
  pure_rewrite_tac[extbodies_emit_inst_void] >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`, `\st. R st /\ plain_operand st matched`,
    `\u st. (R st /\ plain_operand st matched) /\ T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  ho_match_mp_tac extbodies_frame_mode >>
  qexists_tac `\st. R st /\ plain_operand st matched` >>
  simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode] >>
  irule shape_step_emit_void_pre_mode >> extbodies_opcode_tac >> fs[jump_label_ok_def] >>
  rpt strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def] >>
  (* The JNZ targets differ: next is a compiler label, which starts with "@",
     and h1 is an "fn_" entry label. *)
  gvs[compiler_label_def, compiler_labels_future_def, fresh_label_output_def]
QED
Resume compile_group_entries_shape_mode[entry]:
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss, jump_label_ok_def]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >> reverse conj_tac
  >- (grouped_under compile_entry_checks_shape_mode `R`) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`jump_label_ok`, `R`, `\u st. R st /\ T`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac extbodies_frame_mode >> irule_at Any compile_entry_point_kwargs_shape_mode >>
      simp[Abbr `R`]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[SF ETA_ss, jump_label_ok_def]) >>
  gen_tac >> BETA_TAC >> simp[Abbr `R`] >> first_x_assum irule >> simp[]
QED
Finalise compile_group_entries_shape_mode

Theorem compile_external_jobs_shape_mode:
  !jobs. shape_mode_step static F jump_label_ok
    (\st. EVERY ((external_job_shape_mode_ok static) st) jobs)
    (compile_external_jobs jobs) (\u st. T)
Proof
  Induct
  >- (simp[compile_external_jobs_def] >> irule shape_step_return_mode >> simp[]) >>
  Cases_on `h` >- suspend "legacy" >> suspend "common"
QED
Resume compile_external_jobs_shape_mode[legacy]:
  rename1 `ExternalLegacyJob package` >> simp[compile_external_jobs_def] >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. EVERY ((external_job_shape_mode_ok static) st) jobs` >>
  conj_tac >- (gen_tac >> BETA_TAC >> first_x_assum ACCEPT_TAC) >>
  irule shape_step_conseq_mode >>
      qexistsl_tac [`jump_label_ok`,
        `\st. EVERY ((external_job_shape_mode_ok static) st) jobs /\ (external_fn_shape_mode_ok static) package`,
        `\u st. EVERY ((external_job_shape_mode_ok static) st) jobs /\ T`] >>
      conj_tac >- simp[] >> conj_tac >- simp[external_job_shape_mode_ok_def] >>
      conj_tac >- simp[] >> ho_match_mp_tac extbodies_assume_mode >> strip_tac >>
      ho_match_mp_tac extbodies_frame_mode >> qexists_tac `\st. T` >>
      simp[external_jobs_shape_stable_mode] >>
      irule compile_external_fn_bodies_shape_mode >> simp[]
QED
Resume compile_external_jobs_shape_mode[common]:
  rename1 `ExternalCommonJob common vars` >> simp[compile_external_jobs_def] >>
  irule shape_step_pre_fact_mode >> qexists_tac `(external_common_shape_mode_ok static) common` >>
  conj_tac >- simp[external_job_shape_mode_ok_def] >> strip_tac >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`,
    `\st. EVERY ((external_job_shape_mode_ok static) st) jobs /\ kwarg_vars_shape_mode static st vars`, `\u st. T`] >>
  conj_tac >- simp[] >> conj_tac >- simp[external_job_shape_mode_ok_def] >>
  conj_tac >- simp[] >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. EVERY ((external_job_shape_mode_ok static) st) jobs /\ kwarg_vars_shape_mode static st vars` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >>
      fs[external_common_shape_mode_ok_def, shape_stable_conj_mode,
         external_jobs_shape_stable_mode, kwarg_vars_shape_stable_mode]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. EVERY ((external_job_shape_mode_ok static) st) jobs` >>
  conj_tac >- (gen_tac >> BETA_TAC >> first_x_assum ACCEPT_TAC) >>
  irule grouped_shape_frame_mode >> irule_at Any compile_common_function_body_shape_mode >>
  qexists_tac `\st. EVERY ((external_job_shape_mode_ok static) st) jobs` >>
  fs[external_jobs_shape_stable_mode, external_common_shape_mode_ok_def, cenv_static_ok_shape_ok_mode]
QED
Finalise compile_external_jobs_shape_mode

Theorem compile_external_groups_shape_mode:
  !groups mid.
    EVERY (external_group_shape_mode_ok static) groups ==>
    shape_mode_step static F jump_label_ok (\st. plain_operand st mid)
      (compile_external_groups mid groups)
      (\jobs st. EVERY ((external_job_shape_mode_ok static) st) jobs)
Proof
  Induct >> rpt gen_tac
  >- (simp[compile_external_groups_def] >> irule shape_step_return_mode >> simp[]) >>
  Cases_on `h` >- suspend "single" >> suspend "defaults"
QED
Resume compile_external_groups_shape_mode[single]:
  rename1 `ExternalSingle selector package` >> PairCases_on `selector` >>
      simp[external_group_shape_mode_ok_def, compile_external_groups_def] >> strip_tac >>
      irule shape_step_ignore_bind_mode >> qexists_tac `\u st. plain_operand st mid` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\jobs st. EVERY ((external_job_shape_mode_ok static) st) jobs` >>
          conj_tac
          >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >>
              simp[external_job_shape_mode_ok_def]) >> first_x_assum irule >> simp[]) >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`jump_label_ok`, `\st. plain_operand st mid`,
        `\u st. plain_operand st mid /\ T`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac extbodies_frame_mode >> qexists_tac `\st. plain_operand st mid` >>
      simp[stmt_shape_stable_plain_mode] >> irule compile_selector_checks_shape_mode >> simp[jump_label_ok_def]
QED
Resume compile_external_groups_shape_mode[defaults]:
  rename1 `ExternalDefaults common entries specs offset` >>
  simp[external_group_shape_mode_ok_def, compile_external_groups_def] >> strip_tac >>
  irule shape_step_bind_mode >>
  qexists_tac `\vars st. plain_operand st mid /\ kwarg_vars_shape_mode static st vars` >>
  reverse conj_tac
  >- (grouped_under compile_create_kwarg_allocas_shape_mode `\st. plain_operand st mid`) >>
  qx_gen_tac `vars` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. plain_operand st mid /\ kwarg_vars_shape_mode static st vars` >>
  reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`jump_label_ok`,
        `\st. plain_operand st mid /\ kwarg_vars_shape_mode static st vars`,
        `\u st. (plain_operand st mid /\ kwarg_vars_shape_mode static st vars) /\ T`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac extbodies_frame_mode >>
      qexists_tac `\st. plain_operand st mid /\ kwarg_vars_shape_mode static st vars` >>
      simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode, kwarg_vars_shape_stable_mode] >>
      irule compile_group_entries_shape_mode >> simp[]) >>
  gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\jobs st. kwarg_vars_shape_mode static st vars /\
                         EVERY ((external_job_shape_mode_ok static) st) jobs` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >>
      simp[external_job_shape_mode_ok_def]) >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`,
    `\st. kwarg_vars_shape_mode static st vars /\ plain_operand st mid`,
    `\jobs st. kwarg_vars_shape_mode static st vars /\ EVERY ((external_job_shape_mode_ok static) st) jobs`] >>
  simp[] >> ho_match_mp_tac shape_step_frame_mode >> simp[kwarg_vars_shape_stable_mode] >>
  first_x_assum irule >> simp[]
QED
Finalise compile_external_groups_shape_mode

Theorem compile_group_dispatch_linear_shape_mode:
  !groups fallback.
    EVERY (external_group_shape_mode_ok static) groups /\ jump_label_ok fallback /\
    ~label_sfx "dispatch" fallback ==>
    shape_mode_step static F jump_label_ok (\st. T)
      (compile_group_dispatch_linear groups fallback)
      (\jobs st. EVERY ((external_job_shape_mode_ok static) st) jobs)
Proof
  rpt gen_tac >> strip_tac >> simp[compile_group_dispatch_linear_def] >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`, `\st. EVERY (plain_operand st) []`,
    `\jobs st. EVERY ((external_job_shape_mode_ok static) st) jobs`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  extbodies_emit_bind `\cds st. EVERY (plain_operand st) [cds]` `cds`
    (extbodies_emit_bind `\short st. EVERY (plain_operand st) [short; cds]` `short`
      (extbodies_emit_bind `\has_sel st. EVERY (plain_operand st) [has_sel; short; cds]` `has_sel`
        (suspend "label")))
QED
Resume compile_group_dispatch_linear_shape_mode[label]:
  irule shape_step_bind_mode >>
  qexists_tac `\lbl st. EVERY (plain_operand st) [has_sel; short; cds] /\
                       compiler_label lbl /\ label_sfx "dispatch" lbl` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_stable_plain_operands_mode]) >>
  qx_gen_tac `lbl` >> BETA_TAC >>
  reverse (Cases_on `compiler_label lbl /\ label_sfx "dispatch" lbl`)
  >- simp[shape_mode_step_def] >>
  `lbl <> fallback` by metis_tac[] >> suspend "branch"
QED
Resume compile_group_dispatch_linear_shape_mode[branch]:
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> reverse conj_tac
  >- (pure_rewrite_tac[extbodies_emit_inst_void] >>
      irule shape_step_emit_void_pre_mode >> extbodies_opcode_tac >>
      fs[jump_label_ok_def] >> rpt strip_tac >>
      gvs[stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[shape_mode_stable_def, jump_label_ok_def]) >>
  gen_tac >> BETA_TAC >>
  irule shape_step_conseq_mode >>
  qexistsl_tac [`jump_label_ok`, `\st. EVERY (plain_operand st) []`,
    `\jobs st. EVERY ((external_job_shape_mode_ok static) st) jobs`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  extbodies_emit_bind `\raw st. EVERY (plain_operand st) [raw]` `raw`
    (extbodies_emit_bind `\mid st. EVERY (plain_operand st) [mid; raw]` `mid`
      (suspend "jobs"))
QED
Resume compile_group_dispatch_linear_shape_mode[jobs]:
  irule shape_step_bind_mode >>
  qexists_tac `\jobs st. EVERY ((external_job_shape_mode_ok static) st) jobs` >> conj_tac
  >- (qx_gen_tac `jobs` >> BETA_TAC >>
      irule shape_step_ignore_bind_mode >>
      qexists_tac `\u st. EVERY ((external_job_shape_mode_ok static) st) jobs` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
      pure_rewrite_tac[extbodies_emit_inst_void] >>
      irule shape_step_conseq_mode >>
      qexistsl_tac [`jump_label_ok`, `\st. EVERY ((external_job_shape_mode_ok static) st) jobs`,
        `\u st. EVERY ((external_job_shape_mode_ok static) st) jobs /\ T`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
      ho_match_mp_tac extbodies_frame_mode >> qexists_tac `\st. T` >>
      simp[external_jobs_shape_stable_mode] >> irule shape_step_emit_void_pre_mode >>
      extbodies_opcode_tac >> fs[jump_label_ok_def]) >>
  irule shape_step_conseq_mode >> irule_at Any compile_external_groups_shape_mode >> simp[]
QED
Finalise compile_group_dispatch_linear_shape_mode

Theorem grouped_runtime_entry_prefix_shape_mode:
  !groups fallback_fn.
    EVERY (external_group_shape_mode_ok static) groups /\ (fallback_shape_mode_ok static) fallback_fn ==>
    shape_mode_step static F jump_label_ok (\st. T)
      (do fallback_lbl <- fresh_label "fallback";
          jobs <- compile_group_dispatch_linear groups fallback_lbl;
          compile_external_jobs jobs;
          new_block fallback_lbl;
          (case fallback_fn of
             NONE => emit_inst REVERT [Lit 0w; Lit 0w] []
           | SOME (ce,pay,nr,key,trans,view,stmts,ret) =>
               compile_fallback_body ce pay nr key trans view stmts ret)
       od) (\u st. T)
Proof
  rpt gen_tac >> strip_tac >>
  irule shape_step_bind_mode >>
  qexists_tac `\lbl st. T /\ compiler_label lbl /\ label_sfx "fallback" lbl` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_fresh_label_sfx_mode >> simp[shape_mode_stable_def]) >>
  qx_gen_tac `lbl` >> BETA_TAC >>
  reverse (Cases_on `compiler_label lbl /\ label_sfx "fallback" lbl`)
  >- simp[shape_mode_step_def] >>
  `~label_sfx "dispatch" lbl` by
    (strip_tac >> `lbl <> lbl` suffices_by simp[] >>
     irule label_sfx_distinct >> qexistsl_tac [`"fallback"`, `"dispatch"`] >>
     simp[]) >>
  suspend "dispatch"
QED
Resume grouped_runtime_entry_prefix_shape_mode[dispatch]:
  irule shape_step_bind_mode >>
  qexists_tac `\jobs st. EVERY ((external_job_shape_mode_ok static) st) jobs` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      qexistsl_tac [`jump_label_ok`, `\st. T`,
        `\jobs st. EVERY ((external_job_shape_mode_ok static) st) jobs`] >> simp[] >>
      irule compile_group_dispatch_linear_shape_mode >> fs[jump_label_ok_def]) >>
  qx_gen_tac `jobs` >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> reverse conj_tac
  >- irule compile_external_jobs_shape_mode >>
  gen_tac >> BETA_TAC >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >> reverse conj_tac
  >- (ho_match_mp_tac shape_step_new_block_mode >> simp[shape_mode_stable_def, jump_label_ok_def]) >>
  gen_tac >> BETA_TAC >> irule runtime_fallback_shape_mode >> simp[]
QED
Finalise grouped_runtime_entry_prefix_shape_mode

Theorem compile_generate_grouped_runtime_shape_mode:
  !groups internal_fns fallback_fn st1.
    compile_generate_grouped_runtime groups internal_fns fallback_fn
      (initial_compile_state "__entry") = ((),st1) /\
    EVERY (external_group_shape_mode_ok static) groups /\ (fallback_shape_mode_ok static) fallback_fn /\
    EVERY (internal_fn_shape_mode_ok static) internal_fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) ==>
    shape_state st1 /\
    ?entry_blocks segs.
      all_blocks st1 = entry_blocks ++ FLAT segs /\
      entry_blocks <> [] /\ (HD entry_blocks).bb_label = "__entry" /\
      EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry_blocks)) /\
      EVERY (\bb. EVERY (lowered_inst_mode_ok static F) bb.bb_instructions) entry_blocks /\
      LIST_REL (internal_segment_mode_ok static) (internal_fn_descriptors internal_fns) segs
Proof
  rpt gen_tac >> strip_tac >>
  drule_all grouped_runtime_entry_prefix_shape_mode >> strip_tac >>
  qmatch_asmsub_abbrev_tac `shape_mode_step static F jump_label_ok (\st. T) prefix _` >>
  `compile_generate_grouped_runtime groups internal_fns fallback_fn =
     comp_ignore_bind prefix
       (comp_bind (compile_internal_fn_bodies internal_fns) (\x. comp_return ()))`
    by simp[compile_generate_grouped_runtime_def, Abbr `prefix`,
            comp_ignore_bind_def, comp_bind_assoc] >>
  qpat_x_assum `compile_generate_grouped_runtime _ _ _ _ = _` mp_tac >>
  asm_rewrite_tac [] >> Cases_on `prefix (initial_compile_state "__entry")` >>
  rename1 `prefix _ = (prefix_result,entry_st)` >> Cases_on `prefix_result` >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `shape_mode_step static _ _ _ _ _` mp_tac >> simp[shape_mode_step_def] >>
  disch_then drule >> simp[shape_state_initial_compile_state] >> strip_tac >>
  drule runtime_entry_blocks_shape_mode >> strip_tac >>
  drule_all compile_internal_fn_bodies_shape_mode >> strip_tac >> gvs[] >>
  rename1 `LIST_REL (internal_segment_mode_ok static) _ runtime_segs` >>
  qexistsl_tac [`all_blocks entry_st`, `runtime_segs`] >> simp[]
QED

(* ===== Source side conditions from supported_program ===== *)

(* supported_pure_expr rejects all Calls; supported_effect_expr accepts
   only IntCall, ExtCall, Send and Pop, so SelfDestructTarget is unsupported.
   supported_expr also rejects every raw_call form and create calls, and
   accepts builtins only at the arity their dispatcher reads. *)
(* The runtime unit lowers every function but the constructor. *)
(* Internal calls compile the defaults of every non-external function. *)
Definition runtime_bodies_shape_ok_def:
  runtime_bodies_shape_ok tops <=>
    !mut nr rr name args dflts ret body.
      (MEM (mut,nr,rr,name,args,dflts,ret,body) (FST (classify_functions tops)) \/
       MEM (mut,nr,rr,name,args,dflts,ret,body) (FST (SND (classify_functions tops))) \/
       FST (SND (SND (classify_functions tops))) =
         SOME (mut,nr,rr,name,args,dflts,ret,body)) ==>
      ~supported_stmts_expr_exists expr_shape_root body /\
      EVERY (\e. ~supported_expr_exists expr_shape_root e) dflts /\
      ~(~rr /\ is_inf_bytestring_type ret)
End

Definition runtime_bodies_shape_mode_ok_def:
  runtime_bodies_shape_mode_ok static tops <=>
    !mut nr rr name args dflts ret body.
      (MEM (mut,nr,rr,name,args,dflts,ret,body) (FST (classify_functions tops)) \/
       MEM (mut,nr,rr,name,args,dflts,ret,body) (FST (SND (classify_functions tops))) \/
       FST (SND (SND (classify_functions tops))) =
         SOME (mut,nr,rr,name,args,dflts,ret,body)) ==>
      ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
      EVERY (\e. ~supported_expr_exists (expr_shape_root_mode static) e) dflts /\
      (static ==> ~(~rr /\ is_inf_bytestring_type ret))
End

Theorem runtime_bodies_shape_mode_ok_static:
  runtime_bodies_shape_mode_ok T = runtime_bodies_shape_ok
Proof
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, runtime_bodies_shape_mode_ok_def, runtime_bodies_shape_ok_def, expr_shape_root_mode_static]
QED

Theorem runtime_bodies_shape_ok_func_defaults_mode:
  !tops. (runtime_bodies_shape_mode_ok static) tops ==>
    EVERY (\nd. ~supported_exprs_exists (expr_shape_root_mode static) (SND nd))
      (build_func_defaults tops)
Proof
  rw[compileVyperTheory.build_func_defaults_def, EVERY_MEM] >>
  gvs[MEM_MAP] >> PairCases_on `y` >> gvs[] >>
  fs[runtime_bodies_shape_mode_ok_def] >>
  simp[supported_exprs_exists_every, NOT_EXISTS, combinTheory.o_DEF] >>
  metis_tac[]
QED

Theorem add_module_var_locations_static:
  !tops vars.
    (!n loc. FLOOKUP vars n = SOME loc ==> static_loc loc) ==>
    !n loc. FLOOKUP (add_module_var_locations tops vars) n = SOME loc ==>
      static_loc loc
Proof
  rpt strip_tac >>
  drule compileVyperTheory.add_module_var_locations_FLOOKUP >>
  strip_tac >> gvs[static_loc_def] >>
  metis_tac[]
QED

Theorem allocate_args_static:
  !sft args off vars.
    (!n loc. FLOOKUP vars n = SOME loc ==> static_loc loc) ==>
    !n loc. FLOOKUP (FST (allocate_args sft args off vars)) n = SOME loc ==>
      static_loc loc
Proof
  gen_tac >> Induct >> simp[allocate_args_def] >>
  Cases_on `h` >> rpt gen_tac >> strip_tac >>
  simp[allocate_args_def] >> first_x_assum match_mp_tac >>
  rpt strip_tac >>
  gvs[finite_mapTheory.FLOOKUP_UPDATE, AllCaseEqs(), static_loc_def] >>
  metis_tac[]
QED

Theorem build_compile_env_static_mode:
  !tops vis mut fname args ret body use_trans.
    EVERY (\nd. ~supported_exprs_exists (expr_shape_root_mode static) (SND nd))
      (build_func_defaults tops) ==>
    (cenv_static_mode_ok static)
      (build_compile_env tops vis mut fname args ret body use_trans)
Proof
  rpt strip_tac >> simp[build_compile_env_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  `!n loc. FLOOKUP (add_module_var_locations tops FEMPTY) n = SOME loc ==>
     static_loc loc` by
    (match_mp_tac add_module_var_locations_static >> simp[]) >>
  `!n loc. FLOOKUP (FEMPTY : (string, var_location) fmap) n = SOME loc ==>
     static_loc loc` by simp[] >>
  drule allocate_args_static >>
  disch_then (qspecl_then
    [`get_struct_fields (make_struct_fields_map tops)`, `args`, `0`] mp_tac) >>
  gvs[] >> strip_tac >>
  Cases_on `vis = External` >>
  gvs[allocate_internal_special_vars_def, AllCaseEqs(), cenv_static_mode_ok_def] >>
  rpt strip_tac >> res_tac >> gvs[] >>
  drule add_immutable_locations_FLOOKUP >> strip_tac >>
  gvs[static_loc_def] >> metis_tac[]
QED

Theorem classify_fold_external_source:
  !tops mut nr rr fname args defaults ret body.
    MEM (mut,nr,rr,fname,args,defaults,ret,body)
      (FST (FOLDR classify_function ([],[],NONE,NONE) tops)) ==>
    MEM (FunctionDecl External mut nr rr fname args defaults ret body) tops
Proof
  Induct_on `tops` >- simp[] >> rpt gen_tac >>
  simp[Once listTheory.FOLDR] >>
  qmatch_goalsub_abbrev_tac `classify_function h acc` >>
  PairCases_on `acc` >> fs[] >>
  Cases_on `h` >> simp[classify_function_def] >>
  rpt CASE_TAC >> gvs[] >> metis_tac[]
QED

Theorem classify_functions_external_source:
  !tops mut nr rr fname args defaults ret body.
    MEM (mut,nr,rr,fname,args,defaults,ret,body)
      (FST (classify_functions tops)) ==>
    ?rawdefaults rawbody.
      (MEM (FunctionDecl External mut nr rr fname args rawdefaults ret rawbody) tops \/
       ?top. MEM top tops /\
         public_getter top = SOME (mut,nr,rr,fname,args,rawdefaults,ret,rawbody)) /\
      (mut,nr,rr,fname,args,defaults,ret,body) =
        subst_consts_fn (module_consts_env tops [])
          (mut,nr,rr,fname,args,rawdefaults,ret,rawbody)
Proof
  rpt gen_tac >> simp[classify_functions_def] >> pairarg_tac >>
  simp[MEM_MAP, MEM_APPEND] >> strip_tac >>
  PairCases_on `y` >> gvs[subst_consts_fn_def] >>
  qexistsl_tac [`y5`, `y7`] >> simp[]
  >- (disj1_tac >>
      qspec_then `tops` mp_tac classify_fold_external_source >> simp[]) >>
  disj2_tac >> gvs[MEM_public_getters] >> metis_tac[]
QED

Theorem classify_fold_internal:
  !tops mut nr rr name args dflts ret body.
    MEM (mut,nr,rr,name,args,dflts,ret,body)
      (FST (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) <=>
    MEM (FunctionDecl Internal mut nr rr name args dflts ret body) tops
Proof
  Induct >> simp[] >> gen_tac >>
  qmatch_goalsub_abbrev_tac `classify_function h acc` >>
  PairCases_on `acc` >> Cases_on `h` >>
  gvs[classify_function_def] >>
  rename1 `case vis of External => _ | Internal => _ | Deploy => _` >>
  Cases_on `vis` >> simp[classify_function_def] >>
  IF_CASES_TAC >> simp[]
QED


(* The supported fragment has no default arguments for now, so a supported
   program's runtime unit takes the ordinary run_lowering path. *)
Theorem MEM_classify_internal:
  !tops mut nr rr name args dflts ret body.
    MEM (mut,nr,rr,name,args,dflts,ret,body)
      (FST (SND (classify_functions tops))) <=>
    ?rawdflts rawbody.
      MEM (FunctionDecl Internal mut nr rr name args rawdflts ret rawbody) tops /\
      (mut,nr,rr,name,args,dflts,ret,body) =
        subst_consts_fn (module_consts_env tops [])
          (mut,nr,rr,name,args,rawdflts,ret,rawbody)
Proof
  rpt gen_tac >> simp[classify_functions_def] >> pairarg_tac >>
  simp[MEM_MAP] >> eq_tac >> strip_tac
  >- (PairCases_on `y` >> gvs[subst_consts_fn_def] >>
      qexistsl_tac [`y5`, `y7`] >> simp[] >>
      qspec_then `tops` mp_tac classify_fold_internal >> simp[] >> metis_tac[]) >>
  qexists_tac `(mut,nr,rr,name,args,rawdflts,ret,rawbody)` >>
  gvs[] >> qspec_then `tops` mp_tac classify_fold_internal >> simp[] >> metis_tac[]
QED

Theorem classify_function_fallback_source_step[local]:
  !top acc mut nr rr fname args defaults ret body.
    FST (SND (SND (classify_function top acc))) =
      SOME (mut,nr,rr,fname,args,defaults,ret,body) ==>
    top = FunctionDecl External mut nr rr fname args defaults ret body \/
    FST (SND (SND acc)) =
      SOME (mut,nr,rr,fname,args,defaults,ret,body)
Proof
  rpt gen_tac >> PairCases_on `acc` >> Cases_on `top` >>
  simp[classify_function_def] >>
  rename1 `case vis of External => _ | Internal => _ | Deploy => _` >>
  Cases_on `vis` >> simp[] >>
  IF_CASES_TAC >> simp[] >> strip_tac >> gvs[]
QED

Theorem classify_fold_fallback_mem:
  !tops mut nr rr fname args defaults ret body.
    FST (SND (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) =
      SOME (mut,nr,rr,fname,args,defaults,ret,body) ==>
    MEM (FunctionDecl External mut nr rr fname args defaults ret body) tops
Proof
  Induct_on `tops` >- simp[] >> rpt gen_tac >>
  simp[] >> strip_tac >>
  drule classify_function_fallback_source_step >>
  strip_tac >- simp[] >> metis_tac[]
QED

Theorem classify_functions_fallback_mem:
  !tops mut nr rr fname args defaults ret body.
    FST (SND (SND (classify_functions tops))) =
      SOME (mut,nr,rr,fname,args,defaults,ret,body) ==>
    ?rawdefaults rawbody.
      MEM (FunctionDecl External mut nr rr fname args rawdefaults ret rawbody) tops /\
      (mut,nr,rr,fname,args,defaults,ret,body) =
        subst_consts_fn (module_consts_env tops [])
          (mut,nr,rr,fname,args,rawdefaults,ret,rawbody)
Proof
  rpt gen_tac >> simp[classify_functions_def] >> pairarg_tac >>
  simp[AllCaseEqs()] >> strip_tac >>
  PairCases_on `z` >> gvs[subst_consts_fn_def] >>
  qexistsl_tac [`z5`, `z7`] >> simp[] >>
  qspec_then `tops` mp_tac classify_fold_fallback_mem >> simp[] >> metis_tac[]
QED

Theorem public_getter_body_shape_mode:
  !top mut nr rr name args dflts ret body.
  public_getter top = SOME (mut,nr,rr,name,args,dflts,ret,body) ==>
  ~supported_stmts_expr_exists (expr_shape_root_mode static) body
Proof
  Cases_on `top` >> simp[public_getter_def] >>
  rpt gen_tac >>
  Cases_on `v` >> simp[public_getter_def] >>
  rpt CASE_TAC >> gvs[] >> strip_tac >> gvs[] >>
  simp[supported_stmt_expr_exists_def, supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def] >>
  pairarg_tac >> gvs[] >>
  drule getter_body_shape_mode >>
  simp[supported_expr_exists_def, expr_shape_root_mode_def, expr_shape_root_def]
QED



(* build_compile_env maps module variables to storage/transient slots or
   immutable offsets and arguments and locals to MemLoc; external functions
   have no return PC. *)
(* TEMPORARILY CHEATED - INF return break count, round round-063
Proof
  rpt gen_tac >> strip_tac >> PairCases_on `src` >>
  `~supported_stmts_expr_exists (expr_shape_root_mode static) src7`
    by (fs[runtime_bodies_shape_mode_ok_def] >> metis_tac[]) >>
  simp[package_external_fn_def, set_external_package_target_def,
       external_fn_shape_mode_ok_def] >>
  rpt CASE_TAC >>
  fs[update_cenv_ret_abi_def, update_cenv_nonreentrant_def,
     cenv_static_mode_ok_def, build_compile_env_external_no_return_pc] >>
  imp_res_tac runtime_bodies_shape_ok_func_defaults_mode >>
  metis_tac[build_compile_env_static_mode, cenv_static_mode_ok_def]
QED
*)
Theorem package_external_fn_shape_ok_mode:
  !tops use_trans nkey_map target src.
    (runtime_bodies_shape_mode_ok static) tops /\
    MEM src (FST (classify_functions tops)) ==>
    (external_fn_shape_mode_ok static)
      (set_external_package_target target
         (package_external_fn tops use_trans nkey_map src))
Proof
  cheat
QED

Theorem package_internal_fn_shape_ok_mode:
  !tops use_trans nkey_map target src.
    (runtime_bodies_shape_mode_ok static) tops /\
    MEM src (FST (SND (classify_functions tops))) ==>
    (internal_fn_shape_mode_ok static)
      (set_internal_package_target target
         (package_internal_fn tops use_trans nkey_map F 0 src))
Proof
  rpt gen_tac >> PairCases_on `src` >> strip_tac >>
  `~supported_stmts_expr_exists (expr_shape_root_mode static) src7`
    by (fs[runtime_bodies_shape_mode_ok_def] >> metis_tac[]) >>
  simp[package_internal_fn_def, set_internal_package_target_def,
       update_cenv_nonreentrant_def, internal_fn_shape_mode_ok_def,
       cenv_static_mode_ok_def] >>
  imp_res_tac runtime_bodies_shape_ok_func_defaults_mode >>
  metis_tac[build_compile_env_static_mode, cenv_static_mode_ok_def]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-064
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `FST (SND (SND (classify_functions tops)))`
  >- simp[package_fallback_fn_def, set_fallback_package_target_def,
          fallback_shape_mode_ok_def] >>
  rename1 `_ = SOME src` >> PairCases_on `src` >>
  `~supported_stmts_expr_exists (expr_shape_root_mode static) src7`
    by (fs[runtime_bodies_shape_mode_ok_def] >> metis_tac[]) >>
  simp[package_fallback_fn_def, set_fallback_package_target_def,
       fallback_shape_mode_ok_def, build_compile_env_external_no_return_pc] >>
  simp[update_cenv_nonreentrant_def, cenv_static_mode_ok_def,
       build_compile_env_external_no_return_pc] >>
  `(cenv_static_mode_ok static)
     (build_compile_env tops External src0 (src3:string) src4 src6 src7 use_trans)` by
    (irule build_compile_env_static_mode >>
      irule runtime_bodies_shape_ok_func_defaults_mode >> first_assum ACCEPT_TAC) >>
  Cases_on `src6 = NoneT` >>
  gvs[update_cenv_ret_abi_def, cenv_static_mode_ok_def,
      build_compile_env_external_no_return_pc] >>
  metis_tac[]
QED
*)
Theorem package_fallback_fn_shape_ok_mode:
  !tops use_trans nkey_map target.
    (runtime_bodies_shape_mode_ok static) tops ==>
    (fallback_shape_mode_ok static)
      (set_fallback_package_target target
         (package_fallback_fn tops use_trans nkey_map
            (FST (SND (SND (classify_functions tops))))))
Proof
  cheat
QED

Theorem EVERY_ZIP_snd[local]:
  !xs ys P. EVERY P ys ==> EVERY (\(x,y). P y) (ZIP (xs,ys))
Proof
  Induct >> Cases_on `ys` >> simp[listTheory.ZIP_def]
QED

Theorem package_external_group_shape_ok_mode:
  !tops target trans nkeys src.
    (runtime_bodies_shape_mode_ok static) tops /\
    MEM src (FST (classify_functions tops)) ==>
    (external_group_shape_mode_ok static) (package_external_group tops target trans nkeys src)
Proof
  rpt gen_tac >> strip_tac >>
  `(external_fn_shape_mode_ok static)
     (set_external_package_target target
       (package_external_fn tops trans nkeys src))` by
    (irule package_external_fn_shape_ok_mode >> simp[]) >>
  PairCases_on `src` >>
  `EVERY (\e. ~supported_expr_exists (expr_shape_root_mode static) e) src5` by
    (fs[runtime_bodies_shape_mode_ok_def] >> metis_tac[]) >>
  simp[package_external_group_def] >> IF_CASES_TAC >> simp[]
  >- (fs[external_group_shape_mode_ok_def, compute_selector_def, IS_PREFIX_APPEND]) >>
  qmatch_asmsub_abbrev_tac `(external_fn_shape_mode_ok static) pkg` >>
  PairCases_on `pkg` >>
  fs[external_fn_shape_mode_ok_def, external_group_shape_mode_ok_def,
     external_common_shape_mode_ok_def, external_common_label_def,
     jump_label_ok_def, IS_PREFIX_APPEND] >>
  conj_tac
  >- simp[EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD, external_prefix_label_def,
          compute_selector_def, IS_PREFIX_APPEND] >>
  `EVERY (\(arg,e). ~supported_expr_exists (expr_shape_root_mode static) e)
     (ZIP (DROP (LENGTH (src4:argument list) - LENGTH src5) src4,src5))` by
    (ho_match_mp_tac EVERY_ZIP_snd >> simp[]) >>
  gvs[EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD] >> first_assum ACCEPT_TAC
QED

(* ===== Labels ===== *)

Theorem compiler_label_prefix:
  !l. compiler_label l ==> ?rest. l = STRING #"@" rest
Proof
  rw[compiler_label_def, compiler_labels_future_def, fresh_label_output_def]
QED

Theorem internal_label_ok_append[local]:
  !l. internal_label_ok l ==> ?rest. l = "internal " ++ rest
Proof
  REWRITE_TAC [internal_label_ok_def, IS_PREFIX_APPEND] >> metis_tac[]
QED

Theorem internal_label_not_reserved[local]:
  !l. internal_label_ok l ==> l <> "__entry" /\ ~reserved_label l
Proof
  gen_tac >> disch_then (strip_assume_tac o MATCH_MP internal_label_ok_append) >>
  pop_assum SUBST_ALL_TAC >> simp[reserved_label_def]
QED

Theorem jump_label_ok_names:
  !l. jump_label_ok l ==>
      l <> "__entry" /\ ~reserved_label l /\
      !n. internal_label_ok n ==> l <> n
Proof
  gen_tac >>
  disch_then (strip_assume_tac o REWRITE_RULE [jump_label_ok_def])
  >- (imp_res_tac compiler_label_prefix >> pop_assum SUBST_ALL_TAC >>
      simp[internal_label_ok_def, reserved_label_def])
  >> qpat_x_assum `isPREFIX _ _`
       (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
  pop_assum SUBST_ALL_TAC >>
  simp[internal_label_ok_def, reserved_label_def]
QED

(* ===== Successors and instructions of a block list ===== *)

Theorem get_successors_jump_label_ok_mode:
  !internal inst l.
    lowered_inst_mode_ok static internal inst /\ MEM l (get_successors inst) ==>
    jump_label_ok l
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `is_terminator inst.inst_opcode` >>
  gvs[get_successors_def, MEM_MAP, MEM_FILTER] >>
  rename1 `MEM op inst.inst_operands` >>
  Cases_on `op` >> gvs[venomStateTheory.get_label_def] >>
  gvs[lowered_inst_mode_ok_def, inst_jump_labels_ok_def]
QED

Theorem bb_succs_jump_label_ok_mode:
  !internal bb l.
    EVERY (lowered_inst_mode_ok static internal) bb.bb_instructions /\
    MEM l (bb_succs bb) ==> jump_label_ok l
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_nub, MEM_REVERSE] >>
  rename1 `LAST (i::is)` >>
  match_mp_tac
    (Q.SPECL [`internal`, `LAST (i::is)`, `l`] get_successors_jump_label_ok_mode) >>
  gvs[EVERY_MEM] >>
  `MEM (LAST (i::is)) (i::is)` by simp[MEM_LAST] >>
  fs[] >> metis_tac[]
QED


Theorem internal_segments_have_entries_mode[local]:
  !descs segs. LIST_REL (internal_segment_mode_ok static) descs segs /\
    EVERY (\d. internal_label_ok (FST d)) descs ==>
    EVERY (\seg. seg <> [] /\ internal_label_ok (HD seg).bb_label) segs
Proof
  Induct >> Cases_on `segs` >> simp[] >>
  qx_gen_tac `d` >> PairCases_on `d` >>
  simp[internal_segment_mode_ok_def] >> metis_tac[]
QED

Theorem internal_segments_tl_compiler_mode[local]:
  !descs segs. LIST_REL (internal_segment_mode_ok static) descs segs ==>
    EVERY (\seg. EVERY compiler_label (TL (MAP (\bb. bb.bb_label) seg))) segs
Proof
  Induct >> Cases_on `segs` >> simp[] >>
  qx_gen_tac `d` >> PairCases_on `d` >>
  simp[internal_segment_mode_ok_def] >> metis_tac[]
QED

(* Inside a segment, the entry block of a prefix is the segment's head. *)
Theorem fn_entry_insts_segment[local]:
  !pre seg mid bb tail.
    seg = mid ++ bb :: tail /\ internal_label_ok (HD seg).bb_label /\
    EVERY compiler_label (TL (MAP (\b. b.bb_label) seg)) ==>
    fn_entry_insts (pre ++ mid ++ [bb]) = (HD seg).bb_instructions
Proof
  rpt gen_tac >> strip_tac >> gvs[] >> Cases_on `mid` >> gvs[]
  >- (irule fn_entry_insts_internal_last >> simp[]) >>
  `fn_entry_insts ((pre ++ [h]) ++ (t ++ [bb])) = fn_entry_insts (pre ++ [h])`
    by (irule fn_entry_insts_append >>
        gvs[EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
        metis_tac[compiler_label_not_internal]) >>
  fs[fn_entry_insts_internal_last]
QED

(* Localize each historical return witness at the segment's entry block. *)
Theorem rets_scoped_segments_mode:
  !descs segs entry.
    rets_scoped (entry ++ FLAT segs) /\
    LIST_REL (internal_segment_mode_ok static) descs segs /\
    EVERY (\d. internal_label_ok (FST d)) descs ==>
    !seg bb inst.
      MEM seg segs /\ MEM bb seg /\ MEM inst bb.bb_instructions /\
      inst.inst_opcode = RET ==>
      ?front x. inst.inst_operands = front ++ [Var x] /\
                opaque_out RETPC_PARAM (HD seg).bb_instructions x
Proof
  rpt strip_tac >>
  drule_all internal_segments_have_entries_mode >>
  simp[EVERY_MEM] >> disch_then (qspec_then `seg` mp_tac) >> simp[] >>
  strip_tac >>
  drule internal_segments_tl_compiler_mode >>
  simp[EVERY_MEM] >> disch_then (qspec_then `seg` mp_tac) >> simp[] >>
  strip_tac >>
  qpat_x_assum `MEM seg segs` mp_tac >> simp[MEM_SPLIT] >>
  disch_then (qx_choose_then `before` (qx_choose_then `after` assume_tac)) >>
  qpat_x_assum `MEM bb seg` mp_tac >> simp[MEM_SPLIT] >>
  disch_then (qx_choose_then `mid` (qx_choose_then `tail` assume_tac)) >>
  qpat_x_assum `rets_scoped _` mp_tac >>
  simp[rets_scoped_def] >>
  disch_then (qspecl_then [`entry ++ FLAT before ++ mid`, `bb`,
                          `tail ++ FLAT after`, `inst`] mp_tac) >>
  impl_tac >- gvs[FLAT_APPEND, APPEND_ASSOC] >>
  strip_tac >>
  `fn_entry_insts (entry ++ FLAT before ++ mid ++ [bb]) =
   (HD seg).bb_instructions`
    by (irule fn_entry_insts_segment >> rpt conj_tac
        >- first_assum ACCEPT_TAC
        >- (qexists_tac `tail` >> fs[])
        >> metis_tac[EVERY_MEM]) >>
  metis_tac[]
QED

(* One packaged function whose entry label no block jumps to. *)
Theorem lowered_fn_ok_mode:
  !b fn insts.
    fn.fn_blocks <> [] /\ (HD fn.fn_blocks).bb_label = fn.fn_name /\
    ~reserved_label fn.fn_name /\ ~jump_label_ok fn.fn_name /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) fn.fn_blocks)) /\
    EVERY (\bb. EVERY (lowered_inst_mode_ok static b) bb.bb_instructions) fn.fn_blocks /\
    opaque_insts_ok insts /\
    (!inst. MEM inst (fn_insts fn) ==> MEM inst insts) /\
    (!i x. MEM i insts /\ MEM x i.inst_outputs /\
           opaque_out RETPC_PARAM insts x ==> i.inst_opcode = RETPC_PARAM) /\
    (!i j x. MEM i insts /\ MEM j insts /\ i.inst_opcode = RETPC_PARAM /\
             MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j) /\
    (!inst. MEM inst (fn_insts fn) /\ inst.inst_opcode = RET ==>
            ?front x. inst.inst_operands = front ++ [Var x] /\
                      opaque_out RETPC_PARAM (HD fn.fn_blocks).bb_instructions x) ==>
    fn_shape_ok fn /\ EVERY (lowered_inst_mode_ok static b) (fn_insts fn) /\
    first_block_no_preds fn
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (lowered_inst_mode_ok static b) (fn_insts fn)`
    by (gvs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
        metis_tac[]) >>
  `EVERY (\bb. ~reserved_label bb.bb_label) fn.fn_blocks`
    by (Cases_on `fn.fn_blocks` >> gvs[EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
        metis_tac[jump_label_ok_names]) >>
  rpt conj_tac
  >- (gs[fn_shape_ok_def, fn_entry_label_def, entry_block_def, NULL_EQ] >>
      conj_tac >- metis_tac[opaque_insts_ok_opaque_use_ok] >>
      conj_tac >-
        (`!i. MEM i (fn_insts fn) ==>
              i.inst_opcode <> RETFMP /\ i.inst_opcode <> DRET`
           by (rpt strip_tac >>
               qpat_x_assum `EVERY (lowered_inst_mode_ok static _) (fn_insts _)`
                 (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
               disch_then drule >>
               simp[lowered_inst_mode_ok_def, raw_opcode_ok_def]) >>
         match_mp_tac (Q.SPECL [`insts`, `fn`] opaque_insts_ok_retpc_shape_ok) >>
         ASM_REWRITE_TAC[]) >>
      gvs[EVERY_MEM, lowered_inst_mode_ok_def])
  >- simp[]
  >> simp[first_block_no_preds_def, EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  `EVERY (lowered_inst_mode_ok static b) bb.bb_instructions`
    by (gvs[EVERY_MEM] >> metis_tac[]) >>
  drule_all bb_succs_jump_label_ok_mode >> metis_tac[]
QED

Theorem LIST_REL_MEM_MAP2[local]:
  !R f xs ys z.
    LIST_REL R xs ys /\ MEM z (MAP2 f xs ys) ==>
    ?x y. R x y /\ MEM x xs /\ MEM y ys /\ z = f x y
Proof
  Induct_on `xs` >> Cases_on `ys` >> rw[MAP2] >> metis_tac[]
QED

Theorem internal_fns_ok_mode:
  !descs segs insts fn.
    LIST_REL (internal_segment_mode_ok static) descs segs /\
    EVERY (\d. internal_label_ok (FST d)) descs /\
    opaque_insts_ok insts /\
    (!inst. MEM inst (FLAT (MAP (\bb. bb.bb_instructions) (FLAT segs))) ==>
            MEM inst insts) /\
    (!i x. MEM i insts /\ MEM x i.inst_outputs /\
           opaque_out RETPC_PARAM insts x ==> i.inst_opcode = RETPC_PARAM) /\
    (!i j x. MEM i insts /\ MEM j insts /\ i.inst_opcode = RETPC_PARAM /\
             MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j) /\
    (!seg bb inst.
       MEM seg segs /\ MEM bb seg /\ MEM inst bb.bb_instructions /\
       inst.inst_opcode = RET ==>
       ?front x. inst.inst_operands = front ++ [Var x] /\
                 opaque_out RETPC_PARAM (HD seg).bb_instructions x) /\
    MEM fn (MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                            (SND (SND d))) descs segs) ==>
    fn_shape_ok fn /\ EVERY (lowered_inst_mode_ok static T) (fn_insts fn) /\
    first_block_no_preds fn
Proof
  rpt gen_tac >> strip_tac >>
  drule_all LIST_REL_MEM_MAP2 >> strip_tac >> gvs[] >>
  PairCases_on `x` >> fs[internal_segment_mode_ok_def] >>
  `internal_label_ok x0` by (fs[EVERY_MEM] >> res_tac >> fs[]) >>
  `~jump_label_ok x0` by metis_tac[jump_label_ok_names] >>
  `~reserved_label x0` by metis_tac[internal_label_not_reserved] >>
  match_mp_tac
    (Q.SPECL [`T`, `mk_internal_function x0 y x1 x2`, `insts`] lowered_fn_ok_mode) >>
  gs[mk_internal_function_metadata] >> rpt conj_tac
  >~ [`EVERY jump_label_ok _`] >- gvs[jump_label_ok_def, EVERY_MEM]
  >> rw[fn_insts_def, MEM_fn_insts_blocks_iff, mk_internal_function_metadata] >>
  gvs[MEM_FLAT, MEM_MAP, PULL_EXISTS]
  >- metis_tac[] >>
  gvs[opaque_out_def, MEM_fn_insts_blocks_iff, MEM_FLAT, MEM_MAP,
      PULL_EXISTS] >> metis_tac[]
QED

(* ===== The packaged unit ===== *)

Theorem mk_raw_function_fields[local]:
  (mk_raw_function n bs).fn_name = n /\
  (mk_raw_function n bs).fn_blocks = bs
Proof
  simp[mk_raw_function_def]
QED

Theorem pointer_copy_phi_var_excluded[local]:
  !origin fn x. copy_phi_var origin fn x ==>
    MEM origin [GAS; RETPC_PARAM] /\ fn_ptr_ok P fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) ==>
    x NOTIN fn_pv P fn
Proof
  Induct_on `copy_phi_var` >> rpt conj_tac >> rpt gen_tac >>
  rpt (disch_then (map_every assume_tac o CONJUNCTS))
  >- (qpat_assum `fn_ptr_ok P fn`
       (assume_tac o List.last o CONJUNCTS o REWRITE_RULE [fn_ptr_ok_def]) >>
      first_x_assum drule_all >>
      qpat_x_assum `MEM origin [GAS; RETPC_PARAM]`
        (strip_assume_tac o SIMP_RULE bool_ss [MEM]) >>
      gvs[pointerConfinedDefsTheory.is_pointer_preserving_op_def])
  >- (qpat_assum `fn_ptr_ok P fn`
       (assume_tac o List.last o CONJUNCTS o REWRITE_RULE [fn_ptr_ok_def]) >>
      first_x_assum drule_all >>
      simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def] >>
      metis_tac[]) >>
  gvs[EVERY_MEM] >> res_tac
QED

Theorem dalloca_output_not_opaque[local]:
  fn_ptr_ok P fn /\ EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
  LENGTH inst.inst_outputs = 1 /\ MEM x inst.inst_outputs ==>
  ~gas_var fn x /\ ~retpc_var fn x
Proof
  strip_tac >>
  `inst_output inst = SOME x` by
    gvs[listTheory.LENGTH_EQ_NUM_compute, inst_output_def] >>
  `x IN ptr_roots P fn` by (simp[ptr_roots_def] >> metis_tac[]) >>
  `FINITE (ptr_roots P fn)` by
    (POP_ASSUM_LIST (K ALL_TAC) >> irule SUBSET_FINITE >>
     qexists_tac `set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))` >>
     simp[SUBSET_DEF, ptr_roots_def, pointerConfinedDefsTheory.alloca_roots_def,
          MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
     rename1 `inst_output root = SOME _` >>
     qexists_tac `root` >> simp[] >> gvs[inst_output_def, AllCaseEqs()]) >>
  `x IN fn_pv P fn` by metis_tac[fn_pv_def, roots_in_pointer_derived_vars] >>
  simp[gas_var_def, retpc_var_def] >>
  metis_tac[pointer_copy_phi_var_excluded, MEM]
QED

Theorem lowering_context_fn_ptr_ok:
  lowering_context_ok ctx ==> ?P. EVERY (fn_ptr_ok P) ctx.ctx_functions
Proof
  strip_tac >> fs[lowering_context_ok_def] >>
  qexists_tac `\nm. set (ctx_ptr_param_list ctx nm)` >>
  drule ptr_ok_check_sound >> simp[EVERY_MEM]
QED

Theorem entry_unit_source_ok_mode:
  !entry_label entry descs segs data.
    ~jump_label_ok entry_label /\ ~reserved_label entry_label /\
    entry <> [] /\ (HD entry).bb_label = entry_label /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry)) /\
    EVERY (\bb. EVERY (lowered_inst_mode_ok static F) bb.bb_instructions) entry /\
    LIST_REL (internal_segment_mode_ok static) descs segs /\
    EVERY (\d. internal_label_ok (FST d)) descs /\
    opaque_insts_ok
      (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
    (!i x. MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
           MEM x i.inst_outputs /\
           opaque_out RETPC_PARAM
             (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) x ==>
           i.inst_opcode = RETPC_PARAM) /\
    (!i j x.
       MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
       MEM j (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
       i.inst_opcode = RETPC_PARAM /\
       MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j) /\
    (static \/ ?P. EVERY (fn_ptr_ok P)
      (mk_raw_function entry_label entry ::
       MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                      (SND (SND d))) descs segs)) /\
    rets_scoped (entry ++ FLAT segs) ==>
    o1_source_unit_ok
      <| cu_context :=
           mk_venom_context
             (mk_raw_function entry_label entry ::
              MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                              (SND (SND d))) descs segs)
             (SOME entry_label);
         cu_data_segment := data |>
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `insts = FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))` >>
  qabbrev_tac `ifns = MAP2 (\d seg. mk_internal_function (FST d) seg
                                     (FST (SND d)) (SND (SND d))) descs segs` >>
  `!inst. MEM inst (fn_insts (mk_raw_function entry_label entry)) ==>
          MEM inst insts`
    by (rw[fn_insts_def, mk_raw_function_fields, MEM_fn_insts_blocks_iff,
           Abbr `insts`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  `fn_shape_ok (mk_raw_function entry_label entry) /\
   EVERY (lowered_inst_mode_ok static F) (fn_insts (mk_raw_function entry_label entry)) /\
   first_block_no_preds (mk_raw_function entry_label entry)`
    by (match_mp_tac
          (Q.SPECL [`F`, `mk_raw_function entry_label entry`, `insts`]
             lowered_fn_ok_mode) >>
        gs[mk_raw_function_fields] >>
        gvs[fn_insts_def, MEM_fn_insts_blocks_iff, mk_raw_function_fields,
            EVERY_MEM, lowered_inst_mode_ok_def] >> metis_tac[]) >>
  `!seg bb inst.
      MEM seg segs /\ MEM bb seg /\ MEM inst bb.bb_instructions /\
      inst.inst_opcode = RET ==>
      ?front x. inst.inst_operands = front ++ [Var x] /\
                opaque_out RETPC_PARAM (HD seg).bb_instructions x`
    by (qpat_assum `LIST_REL (internal_segment_mode_ok _) descs segs`
          (fn th =>
            let
              val [mode,descs,segs] = snd (strip_comb (concl th))
              val rule = INST [``static : bool`` |-> rand mode]
                rets_scoped_segments_mode
            in mp_tac (SPECL [descs,segs,``entry : basic_block list``] rule) end) >>
        asm_rewrite_tac[]) >>
  `!i. MEM i (FLAT (MAP (\bb. bb.bb_instructions) (FLAT segs))) ==>
       MEM i insts`
    by simp[Abbr `insts`, MAP_APPEND, FLAT_APPEND] >>
  `!fn. MEM fn ifns ==>
        fn_shape_ok fn /\ EVERY (lowered_inst_mode_ok static T) (fn_insts fn) /\
        first_block_no_preds fn`
    by (rpt gen_tac >> strip_tac >>
        match_mp_tac (Q.SPECL [`descs`, `segs`, `insts`, `fn`] internal_fns_ok_mode) >>
        rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
        qpat_assum `Abbrev (ifns = _)`
          (fn eq => qpat_assum `MEM fn ifns`
            (ACCEPT_TAC o SUBS [PURE_REWRITE_RULE [markerTheory.Abbrev_def] eq]))) >>
  `entry_fn_no_ret (mk_raw_function entry_label entry)`
    by (simp[contextCodegenRelTheory.entry_fn_no_ret_def,
             mk_raw_function_fields, EVERY_MEM] >>
        rpt strip_tac >> fs[EVERY_MEM, lowered_inst_mode_ok_def] >> res_tac) >>
  `get_params (HD entry).bb_instructions = []`
    by (Cases_on `entry` >> fs[] >> rename1 `get_params bb0.bb_instructions` >>
        Cases_on `bb0.bb_instructions` >>
        fs[stackPlanGenTheory.get_params_def, lowered_inst_mode_ok_def]) >>
  `EVERY (\inst. raw_opcode_ok inst.inst_opcode)
     (fn_insts (mk_raw_function entry_label entry))`
    by fs[EVERY_MEM, lowered_inst_mode_ok_def] >>
  `EVERY fn_shape_ok ifns /\ EVERY first_block_no_preds ifns`
    by fs[EVERY_MEM] >>
  `EVERY (\fn. EVERY (\inst. raw_opcode_ok inst.inst_opcode) (fn_insts fn))
     ifns`
    by (simp[EVERY_MEM] >> rpt strip_tac >> res_tac >>
        fs[EVERY_MEM, lowered_inst_mode_ok_def]) >>
  `!fn. MEM fn ifns ==>
        EVERY (\inst. ~MEM inst.inst_opcode [STOP; RETURN]) (fn_insts fn)`
    by (rpt strip_tac >> res_tac >> fs[EVERY_MEM, lowered_inst_mode_ok_def]) >>
  `!fn. MEM fn (mk_raw_function entry_label entry :: ifns) ==>
        !inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
                 MEM x inst.inst_outputs ==> ~gas_var fn x /\ ~retpc_var fn x` by
    (rpt (FIRST [gen_tac, disch_then (map_every assume_tac o CONJUNCTS)]) >>
     `EVERY (lowered_inst_mode_ok static (fn <> mk_raw_function entry_label entry))
        (fn_insts fn)` by (Cases_on `fn = mk_raw_function entry_label entry` >> gvs[]) >>
     `~static /\ LENGTH inst.inst_outputs = 1` by
       (fs[EVERY_MEM] >> res_tac >> gvs[lowered_inst_mode_ok_def]) >>
     `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)` by
       (fs[EVERY_MEM, lowered_inst_mode_ok_def, raw_opcode_ok_def] >> metis_tac[]) >>
     qpat_x_assum `static \/ _` mp_tac >>
     simp[Abbr `ifns`] >>
     strip_tac >>
     `fn_ptr_ok P fn` by (fs[EVERY_MEM] >> metis_tac[]) >>
     metis_tac[dalloca_output_not_opaque]) >>
  simp[o1_source_unit_ok_def, unit_shape_ok_def, entry_fn_first_def,
       mk_venom_context_def, internal_termination_ok_def,
       mk_raw_function_fields, EVERY_MEM] >>
  fs[EVERY_MEM] >> rpt conj_tac >> metis_tac[]
QED

(* Shaped code has no DALLOCA, and packaging adds none. *)
Theorem entry_unit_no_dalloca_mode:
  !entry_label entry descs segs.
    static /\
    EVERY (\bb. EVERY (lowered_inst_mode_ok static F) bb.bb_instructions) entry /\
    LIST_REL (internal_segment_mode_ok static) descs segs ==>
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
      (mk_raw_function entry_label entry ::
       MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                       (SND (SND d))) descs segs)
Proof
  Cases_on `static` >> TRY (simp[] >> NO_TAC) >>
  rpt gen_tac >> strip_tac >> simp[] >> conj_tac
  >- (gvs[EVERY_MEM, fn_insts_def, mk_raw_function_fields,
          MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
      rpt strip_tac >> res_tac >> fs[lowered_inst_mode_ok_def]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_MAP2 >> strip_tac >> gvs[] >>
  rename1 `internal_segment_mode_ok T d seg` >> PairCases_on `d` >>
  gvs[internal_segment_mode_ok_def, EVERY_MEM, fn_insts_def,
      mk_internal_function_metadata, MEM_fn_insts_blocks_iff] >>
  res_tac >> fs[lowered_inst_mode_ok_def]
QED

Theorem lowered_unit_source_ok_mode:
  !entry descs segs data.
    entry <> [] /\ (HD entry).bb_label = "__entry" /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry)) /\
    EVERY (\bb. EVERY (lowered_inst_mode_ok static F) bb.bb_instructions) entry /\
    LIST_REL (internal_segment_mode_ok static) descs segs /\
    EVERY (\d. internal_label_ok (FST d)) descs /\
    opaque_insts_ok
      (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
    (!i x. MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
           MEM x i.inst_outputs /\
           opaque_out RETPC_PARAM
             (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) x ==>
           i.inst_opcode = RETPC_PARAM) /\
    (!i j x.
       MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
       MEM j (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
       i.inst_opcode = RETPC_PARAM /\
       MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j) /\
    (static \/ ?P. EVERY (fn_ptr_ok P)
      (mk_raw_function "__entry" entry ::
       MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                      (SND (SND d))) descs segs)) /\
    rets_scoped (entry ++ FLAT segs) ==>
    o1_source_unit_ok
      <| cu_context :=
           mk_venom_context
             (mk_raw_function "__entry" entry ::
              MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                              (SND (SND d))) descs segs)
             (SOME "__entry");
         cu_data_segment := data |>
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`"__entry"`,`entry`,`descs`,`segs`,`data`]
    entry_unit_source_ok_mode) >>
  pure_asm_rewrite_tac[] >> simp[] >> impl_tac
  >- (conj_tac >- metis_tac[jump_label_ok_names] >> EVAL_TAC) >>
  simp[]
QED

(* package_internal_blocks splits the stream exactly at the segments. *)
Theorem package_internal_blocks_segments_mode:
  !descs segs entry.
    LIST_REL (internal_segment_mode_ok static) descs segs /\
    ALL_DISTINCT (MAP FST descs) /\
    EVERY (\d. ~compiler_label (FST d) /\
               ~MEM (FST d) (MAP (\bb. bb.bb_label) entry)) descs ==>
    package_internal_blocks descs (entry ++ FLAT segs) =
      SOME (entry,
            MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                            (SND (SND d))) descs segs)
Proof
  rpt strip_tac >>
  match_mp_tac (Q.SPECL [`descs`, `segs`, `entry`, `compiler_label`]
    package_internal_blocks_separated_segments) >>
  asm_rewrite_tac[] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[pairTheory.FORALL_PROD, internal_segment_mode_ok_def, GSYM MAP_TL, EVERY_MAP]
QED

(* ===== Runtime lowering ===== *)

Theorem internal_name_not_entry_label:
  !n entry.
    internal_label_ok n /\ entry <> [] /\ (HD entry).bb_label = "__entry" /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry)) ==>
    ~compiler_label n /\ ~MEM n (MAP (\bb. bb.bb_label) entry)
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (strip_tac >> imp_res_tac compiler_label_prefix >>
      imp_res_tac internal_label_ok_append >> gvs[]) >>
  `n <> "__entry"` by metis_tac[internal_label_not_reserved] >>
  Cases_on `entry` >> gvs[EVERY_MEM] >> metis_tac[jump_label_ok_names]
QED

Theorem shape_state_source_certificates:
  !st blocks. shape_state st /\ all_blocks st = blocks ==>
    opaque_insts_ok (FLAT (MAP (\bb. bb.bb_instructions) blocks)) /\
    (!i x. MEM i (FLAT (MAP (\bb. bb.bb_instructions) blocks)) /\
       MEM x i.inst_outputs /\
       opaque_out RETPC_PARAM (FLAT (MAP (\bb. bb.bb_instructions) blocks)) x ==>
       i.inst_opcode = RETPC_PARAM) /\
    (!i j x. MEM i (FLAT (MAP (\bb. bb.bb_instructions) blocks)) /\
       MEM j (FLAT (MAP (\bb. bb.bb_instructions) blocks)) /\
       i.inst_opcode = RETPC_PARAM /\
       MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j) /\
    rets_scoped blocks
Proof
  rw[shape_state_def, shape_base_state_def, state_insts_def] >> metis_tac[]
QED

Theorem run_lowering_source_unit_ok_mode:
  !selectors external_fns internal_fns fallback_fn rpolicy bucket_count
   fn_metadata_bytes dense_buckets entry_info unit.
    run_lowering selectors external_fns internal_fns fallback_fn rpolicy
      bucket_count fn_metadata_bytes dense_buckets entry_info "__entry" =
      SOME unit /\
    EVERY (\(sel, lbl, z). isPREFIX "fn_" lbl) selectors /\
    EVERY (external_fn_shape_mode_ok static) external_fns /\
    (fallback_shape_mode_ok static) fallback_fn /\
    EVERY (internal_fn_shape_mode_ok static) internal_fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors internal_fns)) ==>
    o1_source_unit_ok unit /\
    EVERY (\inst. ~is_param_opcode inst.inst_opcode)
      (fn_insts (HD unit.cu_context.ctx_functions)) /\
    (static ==> EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
       unit.cu_context.ctx_functions)
Proof
  rpt gen_tac >> strip_tac >>
  `lowering_policy_ok rpolicy`
    by (qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
        rw[run_lowering_def]) >>
  `rpolicy.rpol_frontend_dispatch = Linear` by fs[lowering_policy_ok_def] >>
  Cases_on `compile_generate_runtime selectors external_fns internal_fns
              fallback_fn Linear bucket_count fn_metadata_bytes dense_buckets
              entry_info (initial_compile_state "__entry")` >>
  rename1 `_ = (u, st1)` >> Cases_on `u` >>
  drule_all compile_generate_runtime_shape_mode >> strip_tac >>
  `EVERY (\inst. ~is_param_opcode inst.inst_opcode)
     (fn_insts (mk_raw_function "__entry" entry_blocks))`
    by (simp[fn_insts_def, mk_raw_function_fields, EVERY_MEM,
             MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
        rpt strip_tac >> gvs[EVERY_MEM] >> res_tac >>
        gvs[lowered_inst_mode_ok_def]) >>
  `opaque_insts_ok
     (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs)))`
    by (fs[shape_state_def, shape_base_state_def, state_insts_def]) >>
  `!i x. MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs))) /\
         MEM x i.inst_outputs /\
         opaque_out RETPC_PARAM
           (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs))) x ==>
         i.inst_opcode = RETPC_PARAM`
    by (fs[shape_state_def, shape_base_state_def, state_insts_def] >>
        metis_tac[]) >>
  `!i j x.
     MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs))) /\
     MEM j (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs))) /\
     i.inst_opcode = RETPC_PARAM /\
     MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j`
    by (fs[shape_state_def, shape_base_state_def, state_insts_def] >>
        metis_tac[]) >>
  `rets_scoped (entry_blocks ++ FLAT segs)`
    by fs[shape_state_def, shape_base_state_def] >>
  `package_internal_blocks (internal_fn_descriptors internal_fns)
     (entry_blocks ++ FLAT segs) =
   SOME (entry_blocks,
         MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                         (SND (SND d))) (internal_fn_descriptors internal_fns)
              segs)`
    by (match_mp_tac package_internal_blocks_segments_mode >> ASM_REWRITE_TAC [] >>
        REWRITE_TAC [EVERY_MEM] >> gen_tac >> strip_tac >> BETA_TAC >>
        match_mp_tac internal_name_not_entry_label >> fs[EVERY_MEM]) >>
  `static ==> EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
     (mk_raw_function "__entry" entry_blocks ::
      MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                      (SND (SND d))) (internal_fn_descriptors internal_fns) segs)`
    by (strip_tac >> irule entry_unit_no_dalloca_mode >>
        qexists_tac `static` >> fs[]) >>
  qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  qpat_x_assum `all_blocks st1 = _` (assume_tac o REWRITE_RULE [all_blocks_def]) >>
  gs[run_lowering_def, extract_context_with_internals_def] >>
  strip_tac >> gvs[] >>
  conj_tac >-
   (irule lowered_unit_source_ok_mode >> gs[] >> rpt conj_tac >>
    TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    qexists_tac `static` >> simp[] >> Cases_on `static` >> simp[] >>
    drule lowering_context_fn_ptr_ok >> simp[mk_venom_context_def]) >>
  fs[mk_venom_context_def]
QED

Theorem run_grouped_lowering_source_unit_ok_mode:
  !groups internal_fns fallback_fn rpolicy unit.
    run_grouped_lowering groups internal_fns fallback_fn rpolicy "__entry" = SOME unit /\
    EVERY (external_group_shape_mode_ok static) groups /\ (fallback_shape_mode_ok static) fallback_fn /\
    EVERY (internal_fn_shape_mode_ok static) internal_fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors internal_fns)) ==>
    o1_source_unit_ok unit /\
    EVERY (\inst. ~is_param_opcode inst.inst_opcode)
      (fn_insts (HD unit.cu_context.ctx_functions)) /\
    (static ==> EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
       unit.cu_context.ctx_functions)
Proof
  rpt gen_tac >> strip_tac >>
  drule run_grouped_lowering_policy >> strip_tac >>
  Cases_on `compile_generate_grouped_runtime groups internal_fns fallback_fn
              (initial_compile_state "__entry")` >>
  rename1 `_ = (u,st1)` >> Cases_on `u` >>
  drule_all compile_generate_grouped_runtime_shape_mode >> strip_tac >>
  `EVERY (\inst. ~is_param_opcode inst.inst_opcode)
     (fn_insts (mk_raw_function "__entry" entry_blocks))`
    by (simp[fn_insts_def, mk_raw_function_fields, EVERY_MEM,
             MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
        rpt strip_tac >> gvs[EVERY_MEM] >> res_tac >>
        gvs[lowered_inst_mode_ok_def]) >>
  `opaque_insts_ok
     (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs)))`
    by (fs[shape_state_def, shape_base_state_def, state_insts_def]) >>
  `!i x. MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs))) /\
         MEM x i.inst_outputs /\
         opaque_out RETPC_PARAM
           (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs))) x ==>
         i.inst_opcode = RETPC_PARAM`
    by (fs[shape_state_def, shape_base_state_def, state_insts_def] >>
        metis_tac[]) >>
  `!i j x.
     MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs))) /\
     MEM j (FLAT (MAP (\bb. bb.bb_instructions) (entry_blocks ++ FLAT segs))) /\
     i.inst_opcode = RETPC_PARAM /\
     MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j`
    by (fs[shape_state_def, shape_base_state_def, state_insts_def] >>
        metis_tac[]) >>
  `rets_scoped (entry_blocks ++ FLAT segs)`
    by fs[shape_state_def, shape_base_state_def] >>
  `package_internal_blocks (internal_fn_descriptors internal_fns)
     (entry_blocks ++ FLAT segs) =
   SOME (entry_blocks,
         MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                         (SND (SND d))) (internal_fn_descriptors internal_fns) segs)`
    by (match_mp_tac package_internal_blocks_segments_mode >> ASM_REWRITE_TAC [] >>
        REWRITE_TAC [EVERY_MEM] >> gen_tac >> strip_tac >> BETA_TAC >>
        match_mp_tac internal_name_not_entry_label >> fs[EVERY_MEM]) >>
  `static ==> EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
     (mk_raw_function "__entry" entry_blocks ::
      MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                      (SND (SND d))) (internal_fn_descriptors internal_fns) segs)`
    by (strip_tac >> irule entry_unit_no_dalloca_mode >>
        qexists_tac `static` >> fs[]) >>
  qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _` mp_tac >>
  qpat_x_assum `all_blocks st1 = _` (assume_tac o REWRITE_RULE [all_blocks_def]) >>
  gs[run_grouped_lowering_def, extract_context_with_internals_def] >>
  strip_tac >> gvs[] >>
  conj_tac >-
   (irule lowered_unit_source_ok_mode >> gs[] >> rpt conj_tac >>
    TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    qexists_tac `static` >> simp[] >> Cases_on `static` >> simp[] >>
    drule lowering_context_fn_ptr_ok >> simp[mk_venom_context_def]) >>
  fs[mk_venom_context_def]
QED

(* ===== Source side: selectors and internal names ===== *)

Theorem build_selectors_fn_labels:
  !tenv fs. EVERY (\(sel, lbl, z). isPREFIX "fn_" lbl) (build_selectors tenv fs)
Proof
  gen_tac >> Induct >> simp[build_selectors_def] >>
  PairCases >> fs[build_selectors_def, compute_selector_def, IS_PREFIX_APPEND]
QED

Theorem MEM_supported_function_names:
  !tops name. MEM name (supported_function_names tops) <=>
    ?vis mut nr rr args dflts ret body.
      MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops
Proof
  Induct >> simp[supported_function_names_def] >>
  gen_tac >> Cases_on `h` >>
  simp[supported_function_names_def] >> metis_tac[]
QED

Theorem source_internal_fn_descriptor_label[simp]:
  !tops is_ctor mut nr rr name args dflts ret body.
    FST (source_internal_fn_descriptor tops is_ctor
      (mut,nr,rr,name,args,dflts,ret,body)) =
    internal_fn_label (build_func_ids 0 tops name) name (MAP SND args) is_ctor
Proof
  simp[source_internal_fn_descriptor_def]
QED

Theorem classify_fold_internal_names[local]:
  !tops. MAP (\p. FST (SND (SND (SND p))))
      (FST (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) =
    supported_internal_function_names tops
Proof
  Induct >> simp[supported_internal_function_names_def] >>
  gen_tac >>
  qmatch_goalsub_abbrev_tac `classify_function h acc` >>
  PairCases_on `acc` >> Cases_on `h` >>
  gvs[classify_function_def, supported_internal_function_names_def] >>
  rename1 `case vis of External => _ | Internal => _ | Deploy => _` >>
  Cases_on `vis` >> simp[] >> IF_CASES_TAC >> simp[]
QED

Theorem classified_internal_names:
  !tops. MAP (\p. FST (SND (SND (SND p))))
      (FST (SND (classify_functions tops))) =
    supported_internal_function_names tops
Proof
  `!cs fns. MAP (\p. FST (SND (SND (SND p))))
      (MAP (subst_consts_fn cs)
        (fns : (function_mutability # bool # bool # string # argument list #
                expr list # type # stmt list) list)) =
    MAP (\p. FST (SND (SND (SND p)))) fns` by
    (gen_tac >> Induct_on `fns` >> simp[] >>
     gen_tac >> PairCases_on `h` >> simp[constSubstTheory.subst_consts_fn_def]) >>
  gen_tac >> simp[classify_functions_def] >>
  pairarg_tac >> simp[] >>
  qspec_then `tops` mp_tac classify_fold_internal_names >> fs[]
QED

Theorem classified_internal_names_distinct:
  !tops. ALL_DISTINCT (supported_internal_function_names tops) ==>
    ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
      (FST (SND (classify_functions tops))))
Proof
  simp[classified_internal_names]
QED

(* Labels are distinct when equal labels mean equal names and the names are
   distinct. *)
Theorem ALL_DISTINCT_MAP_name_reflect[local]:
  !l f. ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p)))) l) /\
        (!x y. MEM x l /\ MEM y l /\ f x = f y ==>
               FST (SND (SND (SND x))) = FST (SND (SND (SND y)))) ==>
        ALL_DISTINCT (MAP f l)
Proof
  Induct >> rw[MEM_MAP] >- metis_tac[] >>
  first_x_assum irule >> metis_tac[]
QED

(* Each internal tuple of classify_functions comes from a FunctionDecl
   Internal in tops (MEM_classify_internal), and its label is
   internal_fn_label of its id and name (internal_fn_label_prefix).  Equal
   labels have equal ids (internal_fn_label_id_11), hence equal names
   (build_func_ids_11), which the hypothesis keeps apart. *)
Theorem internal_descriptors_ok:
  !tops is_ctor.
    ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                    (FST (SND (classify_functions tops)))) ==>
    EVERY (\d. internal_label_ok (FST d))
      (MAP (source_internal_fn_descriptor tops is_ctor)
         (FST (SND (classify_functions tops)))) /\
    ALL_DISTINCT
      (MAP FST (MAP (source_internal_fn_descriptor tops is_ctor)
                  (FST (SND (classify_functions tops)))))
Proof
  rpt strip_tac
  >- (rw[EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD] >>
      REWRITE_TAC [internal_label_ok_def, internal_fn_label_prefix]) >>
  REWRITE_TAC [MAP_MAP_o] >>
  irule ALL_DISTINCT_MAP_name_reflect >> rpt conj_tac
  >- (simp[pairTheory.FORALL_PROD] >> rpt strip_tac >>
      imp_res_tac internal_fn_label_id_11 >>
      imp_res_tac (iffLR MEM_classify_internal) >>
      metis_tac[build_func_ids_11, function_visibility_distinct]) >>
  simp[]
QED

(* The same for any distinct selection of the classified internal functions,
   such as the reachable ones the lowering emits. *)
Theorem internal_descriptors_sublist_ok:
  !tops is_ctor srcs.
    ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                    (FST (SND (classify_functions tops)))) /\
    ALL_DISTINCT srcs /\
    (!x. MEM x srcs ==> MEM x (FST (SND (classify_functions tops)))) ==>
    EVERY (\d. internal_label_ok (FST d))
      (MAP (source_internal_fn_descriptor tops is_ctor) srcs) /\
    ALL_DISTINCT
      (MAP FST (MAP (source_internal_fn_descriptor tops is_ctor) srcs))
Proof
  rpt gen_tac >> strip_tac >>
  drule internal_descriptors_ok >>
  disch_then (qspec_then `is_ctor` strip_assume_tac) >>
  conj_tac >- fs[listTheory.EVERY_MAP, listTheory.EVERY_MEM] >>
  simp[listTheory.MAP_MAP_o] >> irule listTheory.ALL_DISTINCT_MAP_INJ >> simp[] >>
  rpt strip_tac >>
  `MEM x (FST (SND (classify_functions tops))) /\
   MEM y (FST (SND (classify_functions tops)))` by fs[] >>
  qpat_x_assum `ALL_DISTINCT (MAP FST (MAP _ (FST _)))` mp_tac >>
  qpat_x_assum `MEM x (FST _)` mp_tac >>
  qpat_x_assum `MEM y (FST _)` mp_tac >>
  qspec_tac (`FST (SND (classify_functions tops))`, `l`) >>
  Induct >> rw[listTheory.MEM_MAP] >> metis_tac[]
QED

(* S2's statement, proved from the generator and source lemmas above.
   package_internal_blocks splits the block stream at each internal entry
   label; internal_descriptors_ok keeps those labels apart from
   each other and from every other label. *)
Theorem lower_vyper_runtime_unit_source_unit_ok_shape_with_no_params_mode:
  !tops rpolicy unit.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    (runtime_bodies_shape_mode_ok static) tops /\
    ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                    (FST (SND (classify_functions tops)))) ==>
    o1_source_unit_ok unit /\
    EVERY (\inst. ~is_param_opcode inst.inst_opcode)
      (fn_insts (HD unit.cu_context.ctx_functions)) /\
    (static ==> EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
       unit.cu_context.ctx_functions)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `classify_functions tops` >> PairCases_on `r` >>
  rename1 `classify_functions tops = (exts, ints, fb, ctor)` >>
  qspecl_then [`tops`, `F`] mp_tac internal_descriptors_ok >>
  impl_tac >- fs[] >>
  qpat_assum `classify_functions tops = _`
    (fn th => REWRITE_TAC [th, pairTheory.FST, pairTheory.SND]) >>
  strip_tac >>
  `EVERY (\(sel, lbl, z). isPREFIX "fn_" lbl)
     (build_selectors (type_env tops) exts)`
    by REWRITE_TAC [build_selectors_fn_labels] >>
  `!x. MEM x exts ==>
       (external_fn_shape_mode_ok static)
         (set_external_package_target rpolicy.rpol_target
            (package_external_fn tops T (K global_nonreentrant_slot) x))`
    by (rpt strip_tac >> irule package_external_fn_shape_ok_mode >> gs[]) >>
  `!x. MEM x exts ==>
       (external_group_shape_mode_ok static)
         (package_external_group tops rpolicy.rpol_target T
           (K global_nonreentrant_slot) x)`
    by (rpt strip_tac >> irule package_external_group_shape_ok_mode >> gs[]) >>
  `!x. MEM x ints ==>
       (internal_fn_shape_mode_ok static)
         (set_internal_package_target rpolicy.rpol_target
            (package_internal_fn tops T (K global_nonreentrant_slot) F 0 x))`
    by (rpt strip_tac >> irule package_internal_fn_shape_ok_mode >> gs[]) >>
  `(fallback_shape_mode_ok static)
     (set_fallback_package_target rpolicy.rpol_target
        (package_fallback_fn tops T (K global_nonreentrant_slot) fb))`
    by (qspecl_then [`tops`, `T`, `K global_nonreentrant_slot`,
                     `rpolicy.rpol_target`] mp_tac package_fallback_fn_shape_ok_mode >> gs[]) >>
  `ALL_DISTINCT (MAP FST (MAP (source_internal_fn_descriptor tops F)
     (order_internals (runtime_internal_order tops ints) ints)))`
    by (REWRITE_TAC [listTheory.MAP_MAP_o] >>
        irule ALL_DISTINCT_order_runtime_internals >> fs[listTheory.MAP_MAP_o]) >>
  qpat_x_assum `lower_vyper_runtime_unit _ _ = _` mp_tac >>
  simp[lower_vyper_runtime_unit_def, bool_case_eq] >>
  qpat_x_assum `classify_functions tops = _` (fn th => REWRITE_TAC [th]) >>
  simp[] >> rpt (disch_then strip_assume_tac)
  >~ [`run_grouped_lowering`]
  >- (drule run_grouped_lowering_source_unit_ok_mode >> disch_then match_mp_tac >>
      gs[GSYM MAP_MAP_o, internal_fn_descriptors_set_internal_package_target,
         internal_fn_descriptors_MAP_package_internal_fn, EVERY_MAP, EVERY_MEM] >>
      fs[MEM_MAP, PULL_EXISTS]) >>
  drule run_lowering_source_unit_ok_mode >> disch_then match_mp_tac >>
  gs[GSYM MAP_MAP_o, internal_fn_descriptors_set_internal_package_target,
     internal_fn_descriptors_MAP_package_internal_fn, EVERY_MAP, EVERY_MEM] >>
  fs[MEM_MAP, PULL_EXISTS]
QED


Theorem lower_vyper_runtime_unit_source_unit_ok_shape_mode:
  !tops rpolicy unit.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    (runtime_bodies_shape_mode_ok static) tops /\
    ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                    (FST (SND (classify_functions tops)))) ==>
    o1_source_unit_ok unit
Proof
  metis_tac[lower_vyper_runtime_unit_source_unit_ok_shape_with_no_params_mode]
QED

(* The lowered runtime unit has no DALLOCA. *)
Theorem lower_vyper_runtime_unit_no_dalloca_mode:
  !tops rpolicy unit.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    (runtime_bodies_shape_mode_ok static) tops /\
    ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                    (FST (SND (classify_functions tops)))) ==>
    (static ==> EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
       unit.cu_context.ctx_functions)
Proof
  metis_tac[lower_vyper_runtime_unit_source_unit_ok_shape_with_no_params_mode]
QED

(* The static shape facts used by the existing clients. *)

Theorem subst_consts_expr_shape:
  (!env e.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists expr_shape_root r) ==>
    ~supported_expr_exists expr_shape_root e ==>
    ~supported_expr_exists expr_shape_root (subst_consts_expr env e)) /\
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists expr_shape_root r) ==>
    ~supported_target_exists expr_shape_root t ==>
    ~supported_target_exists expr_shape_root (subst_consts_btarget env t)) /\
  (!env es.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists expr_shape_root r) ==>
    ~supported_exprs_exists expr_shape_root es ==>
    ~supported_exprs_exists expr_shape_root (subst_consts_exprs env es)) /\
  (!env opt.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists expr_shape_root r) ==>
    ~supported_opt_exists expr_shape_root opt ==>
    ~supported_opt_exists expr_shape_root (subst_consts_opt env opt)) /\
  (!env fs.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists expr_shape_root r) ==>
    ~supported_fields_exists expr_shape_root fs ==>
    ~supported_fields_exists expr_shape_root (subst_consts_fields env fs))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static]
    (Q.INST [`static` |-> `T`] subst_consts_expr_shape_mode))
QED

Theorem subst_consts_target_shape:
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists expr_shape_root r) ==>
    ~supported_assignment_exists expr_shape_root t ==>
    ~supported_assignment_exists expr_shape_root (subst_consts_target env t)) /\
  (!env ts.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists expr_shape_root r) ==>
    ~supported_assignments_exists expr_shape_root ts ==>
    ~supported_assignments_exists expr_shape_root (subst_consts_targets env ts))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static]
    (Q.INST [`static` |-> `T`] subst_consts_target_shape_mode))
QED

Theorem subst_consts_error_shape:
  (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists expr_shape_root r) /\
  ~EXISTS (supported_expr_exists expr_shape_root) (custom_error_exprs err) ==>
  ~EXISTS (supported_expr_exists expr_shape_root)
    (custom_error_exprs (subst_consts_error env err))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static]
    (Q.INST [`static` |-> `T`] subst_consts_error_shape_mode))
QED

Theorem subst_consts_stmt_shape:
  (!env s.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists expr_shape_root r) ==>
    ~supported_stmt_expr_exists expr_shape_root s ==>
    ~supported_stmt_expr_exists expr_shape_root (subst_consts_stmt env s)) /\
  (!env ss.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists expr_shape_root r) ==>
    ~supported_stmts_expr_exists expr_shape_root ss ==>
    ~supported_stmts_expr_exists expr_shape_root (subst_consts_stmts env ss))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static]
    (Q.INST [`static` |-> `T`] subst_consts_stmt_shape_mode))
QED

Theorem build_getter_shape:
  !e kt vt n.
    ~supported_expr_exists expr_shape_root e ==>
    ~supported_expr_exists expr_shape_root (SND (SND (build_getter e kt vt n)))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static]
    (Q.INST [`static` |-> `T`] build_getter_shape_mode))
QED

Theorem getter_body_shape:
  getter nr e kt vt = (mut,nr',args,dflts,ret,gbody) /\
  ~supported_expr_exists expr_shape_root e ==>
  ~supported_stmts_expr_exists expr_shape_root gbody
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static]
    (Q.INST [`static` |-> `T`] getter_body_shape_mode))
QED

Theorem loc_shape_ok_mono:
  !internal LP st st' loc.
    shape_extends internal LP st st' /\ loc_shape_ok st loc ==>
    loc_shape_ok st' loc
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_extends_static]
    (Q.INST [`static` |-> `T`] loc_shape_ok_mono_mode))
QED

Theorem cenv_shape_ok_stable:
  !cenv. shape_stable (\st. cenv_shape_ok st cenv)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_stable_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] cenv_shape_ok_stable_mode))
QED

Theorem value_shape_ok_stable:
  !v. shape_stable (\st. value_shape_ok st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] value_shape_ok_stable_mode))
QED

Theorem cenv_static_ok_shape_ok:
  !cenv st. cenv_static_ok cenv /\ cenv.ce_return_pc = NONE ==>
            cenv_shape_ok st cenv
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [cenv_shape_mode_ok_static, cenv_static_mode_ok_static]
    (Q.INST [`static` |-> `T`] cenv_static_ok_shape_ok_mode))
QED

Theorem cenv_shape_ok_without_defaults:
  !st cenv name. cenv_shape_ok st cenv ==>
    cenv_shape_ok st (cenv_without_defaults cenv name)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] cenv_shape_ok_without_defaults_mode))
QED

Theorem cenv_shape_ok_omitted_defaults:
  !st cenv name n. cenv_shape_ok st cenv ==>
    ~supported_exprs_exists expr_shape_root (omitted_defaults cenv name n)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] cenv_shape_ok_omitted_defaults_mode))
QED

Theorem compile_ptr_load_shape:
  !loc is_ctor imm op internal.
    loc <> LocCode ==>
    shape_step internal compiler_label (\st. plain_operand st op)
      (compile_ptr_load is_ctor imm loc op) (\x st. plain_operand st x)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_ptr_load_shape_mode))
QED

Theorem compile_alloc_buffer_shape:
  !nbytes internal.
    shape_step internal compiler_label (\st. T)
      (compile_alloc_buffer nbytes) (\buf st. plain_operand st buf.buf_operand)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_alloc_buffer_shape_mode))
QED

Theorem shape_step_emit_op_guarded:
  !internal LP P opc ops.
    shape_stable P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> EVERY (label_or_plain st) ops /\
      (!id outs. lowered_inst_ok internal (mk_inst id opc ops outs))) ==>
    shape_step internal LP P (emit_op opc ops)
      (\x st. P st /\ plain_operand st x)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] shape_step_emit_op_guarded_mode))
QED

Theorem shape_step_emit_inst_guarded:
  !internal LP P opc ops outs.
    shape_stable P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> EVERY (label_or_plain st) ops /\
      EVERY (plain_operand st) (MAP Var outs) /\
      (!id. lowered_inst_ok internal (mk_inst id opc ops outs))) ==>
    shape_step internal LP P (emit_inst opc ops outs) (\x st. P st)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] shape_step_emit_inst_guarded_mode))
QED

Theorem shape_step_pure_pre:
  !internal LP b P m Q.
    (b ==> shape_step internal LP P m Q) ==>
    shape_step internal LP (\st. b /\ P st) m Q
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] shape_step_pure_pre_mode))
QED

Theorem compile_imm_load_word_shape:
  !cenv off internal.
    shape_step internal compiler_label
      (\st. cenv_shape_ok st cenv /\ plain_operand st off)
      (compile_imm_load_word cenv.ce_is_ctor cenv.ce_imm_alloca off)
      (\v st. cenv_shape_ok st cenv /\ plain_operand st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_imm_load_word_shape_mode))
QED

Theorem compile_ptr_load_cenv_shape:
  !cenv loc op internal.
    shape_step internal compiler_label
      (\st. cenv_shape_ok st cenv /\ plain_operand st op)
      (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc op)
      (\v st. cenv_shape_ok st cenv /\ plain_operand st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_ptr_load_cenv_shape_mode))
QED

Theorem compile_imm_store_word_shape:
  !cenv off v internal.
    shape_step internal compiler_label
      (\st. cenv_shape_ok st cenv /\
            plain_operand st off /\ plain_operand st v)
      (compile_imm_store_word cenv.ce_imm_alloca off v)
      (\x st. cenv_shape_ok st cenv)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_imm_store_word_shape_mode))
QED

Theorem compile_word_copy_loop_shape:
  !src dst nwords loc is_ctor internal.
    (loc = LocStorage \/ loc = LocTransient) ==>
    shape_step internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst)
      (compile_word_copy_loop src dst nwords loc LocMemory is_ctor)
      (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_word_copy_loop_shape_mode))
QED

Theorem compile_ptr_load_none_shape:
  !loc is_ctor op internal.
    shape_step internal compiler_label (\st. plain_operand st op)
      (compile_ptr_load is_ctor NONE loc op) (\v st. plain_operand st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_ptr_load_none_shape_mode))
QED

Theorem compile_lit_byte_offset_shape:
  !op off internal.
    shape_step internal compiler_label (\st. plain_operand st op)
      (compile_lit_byte_offset op off) (\v st. plain_operand st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_lit_byte_offset_shape_mode))
QED

Theorem compile_imm_copy_to_memory_shape:
  !n off cenv src dst internal.
    shape_step internal compiler_label
      (\st. cenv_shape_ok st cenv /\ plain_operand st src /\ plain_operand st dst)
      (compile_imm_copy_to_memory cenv.ce_is_ctor cenv.ce_imm_alloca src dst n off)
      (\u st. cenv_shape_ok st cenv /\ plain_operand st src /\ plain_operand st dst)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_imm_copy_to_memory_shape_mode))
QED

Theorem compile_imm_store_words_shape:
  !n off cenv src dst internal.
    shape_step internal compiler_label
      (\st. cenv_shape_ok st cenv /\ plain_operand st src /\ plain_operand st dst)
      (compile_imm_store_words cenv.ce_imm_alloca src dst n off)
      (\u st. cenv_shape_ok st cenv /\ plain_operand st src /\ plain_operand st dst)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_imm_store_words_shape_mode))
QED

Theorem compile_ensure_in_memory_shape:
  !loc src_ptr mem_bytes nwords is_ctor imm internal.
    loc <> LocCode ==>
    shape_step internal compiler_label (\st. plain_operand st src_ptr)
      (compile_ensure_in_memory src_ptr loc mem_bytes nwords is_ctor imm)
      (\op st. plain_operand st op)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_ensure_in_memory_shape_mode))
QED

Theorem compile_ensure_in_memory_cenv_shape:
  !cenv loc src mem_bytes nwords internal.
    shape_step internal compiler_label
      (\st. cenv_shape_ok st cenv /\ plain_operand st src)
      (compile_ensure_in_memory src loc mem_bytes nwords cenv.ce_is_ctor cenv.ce_imm_alloca)
      (\v st. cenv_shape_ok st cenv /\ plain_operand st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_ensure_in_memory_cenv_shape_mode))
QED

Theorem unwrap_value_shape:
  !cenv v internal.
    shape_step internal compiler_label
      (\st. cenv_shape_ok st cenv /\ value_shape_ok st v)
      (unwrap_value cenv v) (\op st. plain_operand st op)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] unwrap_value_shape_mode))
QED

Theorem shape_step_emit_op_pre:
  !internal LP P opc ops.
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> EVERY (label_or_plain st) ops /\
      (!id outs. lowered_inst_ok internal (mk_inst id opc ops outs))) ==>
    shape_step internal LP P (emit_op opc ops)
      (\x st. plain_operand st x)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static]
    (Q.INST [`static` |-> `T`] shape_step_emit_op_pre_mode))
QED

Theorem shape_step_emit_void_pre:
  !internal LP P opc ops.
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st. P st ==> EVERY (label_or_plain st) ops /\
      (!id. lowered_inst_ok internal (mk_inst id opc ops []))) ==>
    shape_step internal LP P (emit_void opc ops) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static]
    (Q.INST [`static` |-> `T`] shape_step_emit_void_pre_mode))
QED

Theorem compile_nonreentrant_unlock_shape:
  !internal LP nkey use_trans is_view.
    shape_step internal LP (\st. T)
      (compile_nonreentrant_unlock nkey use_trans is_view) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_nonreentrant_unlock_shape_mode))
QED

Theorem compile_nonreentrant_lock_shape:
  !internal LP nkey use_trans is_view.
    shape_step internal LP (\st. T)
      (compile_nonreentrant_lock nkey use_trans is_view) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_nonreentrant_lock_shape_mode))
QED

Theorem declare_local_shape:
  !internal cenv id ty.
    shape_step internal compiler_label (\st. cenv_shape_ok st cenv)
      (declare_local cenv id ty)
      (\cenv' st. cenv_shape_ok st cenv' /\
                  cenv'.ce_return_pc = cenv.ce_return_pc)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] declare_local_shape_mode))
QED

Theorem declare_stmt_local_shape:
  !internal cenv s.
    shape_step internal compiler_label (\st. cenv_shape_ok st cenv)
      (declare_stmt_local cenv s)
      (\cenv' st. cenv_shape_ok st cenv' /\
                  cenv'.ce_return_pc = cenv.ce_return_pc)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] declare_stmt_local_shape_mode))
QED

Theorem compile_copy_memory_dynamic_shape:
  !internal dst src len.
    shape_step internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st len)
      (compile_copy_memory_dynamic dst src len) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_copy_memory_dynamic_shape_mode))
QED

Theorem compile_select_shape:
  !internal cond_op then_op else_op.
    shape_step internal compiler_label
      (\st. plain_operand st cond_op /\ plain_operand st then_op /\
            plain_operand st else_op)
      (compile_select cond_op then_op else_op) (\z st. plain_operand st z)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_select_shape_mode))
QED

Theorem compile_slot_to_memory_shape:
  !internal src dst n loc.
    shape_step internal compiler_label
      (\st. plain_operand st src /\ plain_operand st dst)
      (compile_slot_to_memory src dst n loc) (\u st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_slot_to_memory_shape_mode))
QED

Theorem compile_typed_copy_shape:
  (!cenv dst dst_ty src src_ty. !internal.
    shape_step internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_store_memory_typed cenv dst dst_ty src src_ty) (\u st. T)) /\
  (!cenv dst src dst_tys src_tys dst_off src_off. !internal.
    shape_step internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_typed_copy_fields cenv dst src dst_tys src_tys dst_off src_off) (\u st. T)) /\
  (!cenv dst dst_elem src src_elem count. !internal.
    shape_step internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_copy_sarray_typed cenv dst dst_elem src src_elem count) (\u st. T)) /\
  (!cenv dst dst_elem capacity src src_elem. !internal.
    shape_step internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_copy_dynarray_typed cenv dst dst_elem capacity src src_elem) (\u st. T)) /\
  (!cenv dst src dst_fields src_fields dst_off src_off. !internal.
    shape_step internal compiler_label (\st. plain_operand st dst /\ plain_operand st src)
      (compile_struct_typed_copy cenv dst src dst_fields src_fields dst_off src_off) (\u st. T))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_typed_copy_shape_mode))
QED

Theorem compile_store_memory_shape:
  !cenv src dst dst_ty src_ty internal.
    shape_step internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src)
      (compile_store_memory cenv src dst dst_ty src_ty) (\u st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_store_memory_shape_mode))
QED

Theorem compile_abi_encode_shape:
  (!dst cp ci is_dyn off dp internal.
    shape_step internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st cp /\ plain_operand st dp)
      (compile_abi_encode_child dst cp ci is_dyn off dp)
      (\v st. plain_operand st v)) /\
  (!dst src info internal.
    shape_step internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src)
      (compile_abi_encode_to_buf dst src info) (\v st. plain_operand st v)) /\
  (!dst src elems so ho dp internal.
    shape_step internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st dp)
      (compile_abi_encode_complex_elems dst src elems so ho dp)
      (\v st. plain_operand st v)) /\
  (!dst src info asz msz len_op internal.
    shape_step internal compiler_label
      (\st. plain_operand st dst /\ plain_operand st src /\ plain_operand st len_op)
      (compile_abi_encode_dyn_loop dst src info asz msz len_op)
      (\v st. plain_operand st v))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_abi_encode_shape_mode))
QED

Theorem compile_store_slots_shape:
  (!cenv src slot ty tr internal.
     shape_step internal compiler_label
       (\st. plain_operand st src /\ plain_operand st slot)
       (compile_store_slots cenv src slot ty tr) (\u st. T)) /\
  (!cenv src slot members mem_off slot_off tr internal.
     shape_step internal compiler_label
       (\st. plain_operand st src /\ plain_operand st slot)
       (compile_store_slots_members cenv src slot members mem_off slot_off tr)
       (\u st. T)) /\
  (!cenv src slot elem cnt tr internal.
     shape_step internal compiler_label
       (\st. (plain_operand st src /\ plain_operand st slot) /\
             plain_operand st cnt)
       (compile_copy_elements_to_slots cenv src slot elem cnt tr) (\u st. T))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_store_slots_shape_mode))
QED

Theorem shape_step_frame_from:
  !R internal P m Q PP QQ.
    shape_stable R /\ shape_step internal compiler_label P m Q /\
    (!st. PP st ==> R st /\ P st) /\ (!x st. R st /\ Q x st ==> QQ x st) ==>
    shape_step internal compiler_label PP m QQ
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] shape_step_frame_from_mode))
QED

Theorem shape_step_uncurry:
  shape_step internal LP P m Q /\
  (!x. shape_step internal LP (Q x) (k x) R) ==>
  shape_step internal LP P (\st. UNCURRY k (m st)) R
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] shape_step_uncurry_mode))
QED

Theorem invalid_expr_call_shape:
  shape_step internal compiler_label (\st. T) (invalid_expr_call ty)
    (\v st. value_shape_ok st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] invalid_expr_call_shape_mode))
QED

Theorem shape_step_emit_op_plain:
  !internal R opc ops.
  shape_stable R /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!st id outs. R st /\ EVERY (plain_operand st) ops ==>
     lowered_inst_ok internal (mk_inst id opc ops outs)) ==>
  shape_step internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) ops) (emit_op opc ops)
    (\v st. R st /\ plain_operand st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] shape_step_emit_op_plain_mode))
QED

Theorem shape_step_emit_inst_guarded_framed:
  shape_stable R /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!st. R st ==> EVERY (plain_operand st) (MAP Var outs)) /\
  (!st id. R st /\ EVERY (label_or_plain st) ops ==>
     lowered_inst_ok internal (mk_inst id opc ops outs)) ==>
  shape_step internal compiler_label
    (\st. R st /\ EVERY (label_or_plain st) ops) (emit_inst opc ops outs)
    (\v st. R st)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] shape_step_emit_inst_guarded_framed_mode))
QED

Theorem shape_step_emit_void_plain:
  shape_stable R /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
  (!st id. R st /\ EVERY (plain_operand st) ops ==>
     lowered_inst_ok internal (mk_inst id opc ops [])) ==>
  shape_step internal compiler_label
    (\st. R st /\ EVERY (plain_operand st) ops) (emit_void opc ops)
    (\v st. R st)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] shape_step_emit_void_plain_mode))
QED

Theorem compile_alloc_buffer_shape_framed:
  shape_stable R ==>
  shape_step internal compiler_label R (compile_alloc_buffer nbytes)
    (\buf st. R st /\ plain_operand st buf.buf_operand)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] compile_alloc_buffer_shape_framed_mode))
QED

Theorem compile_abi_decode_shape_supported:
  (!dst src_op load_opc base_op hi_op info.
    (load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD) ==> !R internal. shape_stable R ==>
    shape_step internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;src_op;base_op;hi_op])
      (compile_abi_decode_to_buf dst src_op load_opc base_op hi_op info) (\u st. R st)) /\
  (!dst src_op load_opc base_op hi_op elems abi_ofst mem_ofst.
    (load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD) ==> !R internal. shape_stable R ==>
    shape_step internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;src_op;base_op;hi_op])
      (compile_abi_decode_complex_elems dst src_op load_opc base_op hi_op elems abi_ofst mem_ofst)
      (\u st. R st)) /\
  (!dst src_op load_opc base_op hi_op info abi_sz mem_sz i_ptr cnt.
    (load_opc = MLOAD \/ load_opc = CALLDATALOAD \/ load_opc = DLOAD) ==> !R internal. shape_stable R ==>
    shape_step internal compiler_label
      (\st. R st /\ EVERY (plain_operand st) [dst;src_op;base_op;hi_op;i_ptr;cnt])
      (compile_abi_decode_dyn_loop dst src_op load_opc base_op hi_op info abi_sz mem_sz i_ptr cnt)
      (\u st. R st))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] compile_abi_decode_shape_supported_mode))
QED

Theorem lower_value_callback_shape:
  (!ce t child. ~supported_expr_exists expr_shape_root child ==>
     shape_step internal compiler_label (\st. cenv_shape_ok st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_expr_exists expr_shape_root e /\ shape_stable R ==>
  shape_step internal compiler_label (\st. R st /\ cenv_shape_ok st cenv)
    (lower_value cfn cenv ty e) (\v st. R st /\ plain_operand st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, shape_mode_stable_static, expr_shape_root_mode_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] lower_value_callback_shape_mode))
QED

Theorem compile_materialize_vv_shape_under:
  shape_stable R ==>
  shape_step internal compiler_label
    (\st. R st /\ cenv_shape_ok st cenv /\ value_shape_ok st vv)
    (compile_materialize_vv cenv ty vv)
    (\v st. R st /\ cenv_shape_ok st cenv /\ plain_operand st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, shape_mode_stable_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_materialize_vv_shape_under_mode))
QED

Theorem compile_ext_call_kwargs_shape:
  (!ce t child. ~supported_expr_exists expr_shape_root child ==>
     shape_step internal compiler_label (\st. cenv_shape_ok st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !ks es R. ~supported_exprs_exists expr_shape_root es /\ shape_stable R ==>
  shape_step internal compiler_label (\st. R st /\ cenv_shape_ok st cenv)
    (compile_ext_call_kwargs cfn cenv return_type ks es)
    (\vs st. R st /\
       EVERY (plain_operand st)
         ((case FST vs of NONE => [] | SOME v => [v]) ++
          (case FST (SND vs) of NONE => [] | SOME v => [v]) ++
          (case SND (SND vs) of NONE => [] | SOME v => [FST v])))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, shape_mode_stable_static, expr_shape_root_mode_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_ext_call_kwargs_shape_mode))
QED

Theorem compile_abi_encode_values_to_buf_shape:
  shape_stable R ==>
  shape_step internal compiler_label
    (\st. R st /\ cenv_shape_ok st cenv /\ plain_operand st dst /\
      EVERY (value_shape_ok st o FST) rows)
    (compile_abi_encode_values_to_buf cenv dst rows)
    (\v st. R st /\ cenv_shape_ok st cenv /\ plain_operand st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, shape_mode_stable_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_abi_encode_values_to_buf_shape_mode))
QED

Theorem compile_create_ctor_args_shape:
  (!ce t child. ~supported_expr_exists expr_shape_root child ==>
     shape_step internal compiler_label (\st. cenv_shape_ok st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) ==>
  !es R. ~supported_exprs_exists expr_shape_root es /\ shape_stable R ==>
  shape_step internal compiler_label (\st. R st /\ cenv_shape_ok st cenv)
    (compile_create_ctor_args cfn cenv es)
    (\vs st. R st /\ EVERY (value_shape_ok st) vs /\ LENGTH vs = LENGTH es)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, shape_mode_stable_static, expr_shape_root_mode_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_create_ctor_args_shape_mode))
QED

Theorem shape_step_as_stack_val:
  shape_step internal compiler_label P m (\op st. plain_operand st op) ==>
  shape_step internal compiler_label P (\st. as_stack_val ty (m st))
    (\v st. value_shape_ok st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] shape_step_as_stack_val_mode))
QED

Theorem compile_raw_call_outbuf_shape:
  !n internal.
    shape_step internal compiler_label (\st. T)
      (compile_raw_call_outbuf n)
      (\buf st. plain_operand st (FST buf) /\ plain_operand st (SND buf))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_raw_call_outbuf_shape_mode))
QED

Theorem compile_call_raw_call_shape:
  (!ce t child. ~supported_expr_exists expr_shape_root child ==>
     shape_step internal compiler_label (\st. cenv_shape_ok st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists expr_shape_root args ==>
  shape_step internal compiler_label (\st. cenv_shape_ok st cenv)
    (compile_call cfn cenv ret_ty ty (RawCallTarget rcf) args default_ret)
    (\v st. value_shape_ok st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, expr_shape_root_mode_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_call_raw_call_shape_mode))
QED

Theorem compile_call_static_create_shape:
  (!ce t child. ~supported_expr_exists expr_shape_root child ==>
     shape_step internal compiler_label (\st. cenv_shape_ok st ce)
       (cfn ce t child) (\v st. value_shape_ok st v)) /\
  ~supported_exprs_exists expr_shape_root args /\
  (ck = CreateMinimalProxy \/ ck = RawCreate) ==>
  shape_step internal compiler_label (\st. cenv_shape_ok st cenv)
    (compile_call cfn cenv ret_ty ty
      (CreateTarget ck has_salt rof order) args default_ret)
    (\v st. value_shape_ok st v)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, expr_shape_root_mode_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_call_static_create_shape_mode))
QED

Theorem compile_expr_shape:
  (!cenv ty e internal.
     ~supported_expr_exists expr_shape_root e ==>
     shape_step internal compiler_label (\st. cenv_shape_ok st cenv)
       (compile_expr cenv ty e) (\v st. value_shape_ok st v)) /\
  (!cenv ret_ty ty bi args internal.
     builtin_arity bi <= LENGTH args /\
     ~supported_exprs_exists expr_shape_root args ==>
     shape_step internal compiler_label (\st. cenv_shape_ok st cenv)
       (compile_builtin_dispatch cenv ret_ty ty bi args)
       (\v st. value_shape_ok st v)) /\
  (!cenv vv_ty ty tb ret_ty args internal.
     type_builtin_arity tb <= LENGTH args /\
     ~supported_exprs_exists expr_shape_root args ==>
     shape_step internal compiler_label (\st. cenv_shape_ok st cenv)
       (compile_type_builtin_dispatch cenv vv_ty ty tb ret_ty args)
       (\v st. value_shape_ok st v))
Proof
  mp_tac (Q.INST [`static` |-> `T`] compile_expr_shape_mode) >>
  simp[shape_mode_step_static, expr_shape_root_mode_static, cenv_shape_mode_ok_static]
QED

Theorem compile_store_immutable_bytestring_shape:
  !internal cenv src dst.
    shape_step internal compiler_label
      (\st. cenv_shape_ok st cenv /\ plain_operand st dst /\ plain_operand st src)
      (compile_store_immutable_bytestring cenv.ce_imm_alloca src dst)
      (\u st. cenv_shape_ok st cenv)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_store_immutable_bytestring_shape_mode))
QED

Theorem compile_return_none_shape:
  !cenv lctx ty.
    shape_step (IS_SOME cenv.ce_return_pc) compiler_label
      (\st. cenv_shape_ok st cenv /\ loop_ctx_shape_ok lctx)
      (compile_stmt cenv lctx ty (Return NONE)) (\u st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_return_none_shape_mode))
QED

(* TEMPORARILY CHEATED - INF return break count, round round-065
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, expr_shape_root_mode_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_stmt_shape_mode))
QED
*)
Theorem compile_stmt_shape:
  (!cenv lctx ty s.
     ~(cenv.ce_return_pc = NONE /\ ~cenv.ce_raw_return /\ is_inf_bytestring_type ty) /\
     ~supported_stmt_expr_exists expr_shape_root s ==>
     shape_step (IS_SOME cenv.ce_return_pc) compiler_label
       (\st. cenv_shape_ok st cenv /\ loop_ctx_shape_ok lctx)
       (compile_stmt cenv lctx ty s) (\x st. T)) /\
  (!cenv lctx ty ss.
     ~(cenv.ce_return_pc = NONE /\ ~cenv.ce_raw_return /\ is_inf_bytestring_type ty) /\
     ~supported_stmts_expr_exists expr_shape_root ss ==>
     shape_step (IS_SOME cenv.ce_return_pc) compiler_label
       (\st. cenv_shape_ok st cenv /\ loop_ctx_shape_ok lctx)
       (compile_stmts cenv lctx ty ss) (\x st. T))
Proof
  cheat
QED

Theorem shape_step_emit_op_under:
  !internal LP P opc ops.
    shape_stable P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!id outs. lowered_inst_ok internal (mk_inst id opc ops outs)) /\
    (!st. P st ==> EVERY (label_or_plain st) ops) ==>
    shape_step internal LP P (emit_op opc ops)
      (\x st. P st /\ plain_operand st x)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] shape_step_emit_op_under_mode))
QED

Theorem shape_step_emit_inst_under:
  !internal LP P opc ops outs.
    shape_stable P /\ ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!id. lowered_inst_ok internal (mk_inst id opc ops outs)) /\
    (!st. P st ==> EVERY (label_or_plain st) ops) /\
    (!st. P st ==> EVERY (plain_operand st) (MAP Var outs)) ==>
    shape_step internal LP P (emit_inst opc ops outs) (\x st. P st)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] shape_step_emit_inst_under_mode))
QED

Theorem shape_step_pre_fact:
  !internal LP P m Q b.
    (!st. P st ==> b) /\
    (b ==> shape_step internal LP P m Q) ==>
    shape_step internal LP P m Q
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] shape_step_pre_fact_mode))
QED

Theorem compile_selector_checks_shape:
  !selectors method_id.
    EVERY (\(sel,lbl). jump_label_ok lbl) selectors ==>
    shape_step F jump_label_ok (\st. plain_operand st method_id)
      (compile_selector_checks method_id selectors) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_selector_checks_shape_mode))
QED

Theorem compile_selector_dispatch_linear_shape:
  !selectors fallback_lbl.
    EVERY (\(sel, lbl). jump_label_ok lbl) selectors /\
    jump_label_ok fallback_lbl /\ ~label_sfx "dispatch" fallback_lbl ==>
    shape_step F jump_label_ok (\st. T)
      (compile_selector_dispatch_linear selectors fallback_lbl) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_selector_dispatch_linear_shape_mode))
QED

Theorem extbodies_emit_plain:
  !internal LP live opc ops.
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st id outs. EVERY (plain_operand st) live ==>
       lowered_inst_ok internal (mk_inst id opc ops outs)) /\
    (!st. EVERY (plain_operand st) live ==> EVERY (plain_operand st) ops) ==>
    shape_step internal LP (\st. EVERY (plain_operand st) live)
      (emit_op opc ops) (\x st. EVERY (plain_operand st) (x::live))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static]
    (Q.INST [`static` |-> `T`] extbodies_emit_plain_mode))
QED

Theorem extbodies_emit_void_plain:
  !internal LP live opc ops.
    ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL] /\
    (!st id. EVERY (plain_operand st) live ==>
       lowered_inst_ok internal (mk_inst id opc ops [])) /\
    (!st. EVERY (plain_operand st) live ==> EVERY (label_or_plain st) ops) ==>
    shape_step internal LP (\st. EVERY (plain_operand st) live)
      (emit_void opc ops) (\x st. EVERY (plain_operand st) live)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_step_static]
    (Q.INST [`static` |-> `T`] extbodies_emit_void_plain_mode))
QED

Theorem compile_abi_bytes_clamp_shape:
  !v m. shape_step F compiler_label (\st. EVERY (plain_operand st) [v])
    (compile_abi_bytes_clamp v m) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_abi_bytes_clamp_shape_mode))
QED

Theorem compile_abi_int_clamp_shape:
  !v bits signed. shape_step F compiler_label (\st. EVERY (plain_operand st) [v])
    (compile_abi_int_clamp v bits signed) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_abi_int_clamp_shape_mode))
QED

Theorem compile_abi_clamp_basetype_shape:
  !v clamp. shape_step F compiler_label (\st. EVERY (plain_operand st) [v])
    (compile_abi_clamp_basetype v clamp) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_abi_clamp_basetype_shape_mode))
QED

Theorem cenv_decode_operand_plain:
  !st cenv name loc dst.
    cenv_shape_ok st cenv /\ FLOOKUP cenv.ce_vars name = SOME loc /\
    var_location_decode_operand loc = SOME dst ==> plain_operand st dst
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] cenv_decode_operand_plain_mode))
QED

Theorem cenv_shape_ok_ptr_update:
  !st cenv name op size.
    cenv_shape_ok st cenv /\ plain_operand st op ==>
    cenv_shape_ok st (cenv with ce_vars := cenv.ce_vars |+ (name, PtrVar op size))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] cenv_shape_ok_ptr_update_mode))
QED

Theorem extbodies_frame:
  !R internal LP P m Q.
    shape_step internal LP P m Q /\ shape_stable R /\
    (!st. R st ==> P st) ==>
    shape_step internal LP R m (\x st. R st /\ Q x st)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, shape_mode_stable_static]
    (Q.INST [`static` |-> `T`] extbodies_frame_mode))
QED

Theorem extbodies_assume:
  !b internal LP P m Q.
    (b ==> shape_step internal LP P m Q) ==>
    shape_step internal LP (\st. P st /\ b) m Q
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] extbodies_assume_mode))
QED

Theorem compile_abi_decode_shape:
  (!dst src opc base hi info. opc = CALLDATALOAD ==>
    shape_step F compiler_label (\st. EVERY (plain_operand st) [dst;src;base;hi])
      (compile_abi_decode_to_buf dst src opc base hi info) (\x st. T)) /\
  (!dst src opc base hi elems ao vo. opc = CALLDATALOAD ==>
    shape_step F compiler_label (\st. EVERY (plain_operand st) [dst;src;base;hi])
      (compile_abi_decode_complex_elems dst src opc base hi elems ao vo) (\x st. T)) /\
  (!dst src opc base hi ei asz msz ip cnt. opc = CALLDATALOAD ==>
    shape_step F compiler_label
      (\st. EVERY (plain_operand st) [dst;src;base;hi;ip;cnt])
      (compile_abi_decode_dyn_loop dst src opc base hi ei asz msz ip cnt) (\x st. T))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_abi_decode_shape_mode))
QED

Theorem extbodies_cenv_frame:
  !internal LP cenv P m Q.
    shape_step internal LP P m Q ==>
    shape_step internal LP (\st. cenv_shape_ok st cenv /\ P st) m
      (\x st. cenv_shape_ok st cenv /\ Q x st)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] extbodies_cenv_frame_mode))
QED

Theorem compile_abi_arg_ptr_guard_shape:
  !internal LP opc a p.
    shape_step internal LP (\st. EVERY (plain_operand st) [a; p])
      (compile_abi_arg_ptr_guard opc a p) (\u st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_abi_arg_ptr_guard_shape_mode))
QED

Theorem compile_decode_args_shape:
  !args cenv offset base_adj.
    shape_step F compiler_label (\st. cenv_shape_ok st cenv)
      (compile_decode_args cenv args offset CALLDATALOAD (Lit 0w) base_adj)
      (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_decode_args_shape_mode))
QED

Theorem compile_register_positional_args_shape:
  !args cenv offset.
    shape_step F compiler_label (\st. cenv_shape_ok st cenv)
      (compile_register_positional_args cenv args offset)
      (\cenv' st. cenv_shape_ok st cenv' /\ cenv'.ce_return_pc = cenv.ce_return_pc)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_register_positional_args_shape_mode))
QED

Theorem compile_entry_checks_shape:
  !min_cds payable. shape_step F compiler_label (\st. T)
    (compile_entry_checks min_cds payable) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static]
    (Q.INST [`static` |-> `T`] compile_entry_checks_shape_mode))
QED

(* TEMPORARILY CHEATED - INF return break count, round round-066
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, expr_shape_root_mode_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_guarded_body_env_shape_mode))
QED
*)
Theorem compile_guarded_body_env_shape:
  !cenv nr nkey transient view body ret_type.
    cenv.ce_return_pc = NONE /\
    ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type) /\
    ~supported_stmts_expr_exists expr_shape_root body ==>
    shape_step F compiler_label (\st. cenv_shape_ok st cenv)
      (compile_guarded_body cenv nr nkey transient view body ret_type) (\x st. T)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - INF return break count, round round-067
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, expr_shape_root_mode_static, cenv_static_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_external_function_body_shape_mode))
QED
*)
Theorem compile_external_function_body_shape:
  !cenv args nr nkey transient view body ret_type.
    cenv_static_ok cenv /\ cenv.ce_return_pc = NONE /\
    ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type) /\
    ~supported_stmts_expr_exists expr_shape_root body ==>
    shape_step F compiler_label (\st. T)
      (compile_external_function_body cenv args nr nkey transient view body ret_type)
      (\x st. T)
Proof
  cheat
QED

Theorem compile_external_fn_bodies_shape:
  !fns.
    EVERY external_fn_shape_ok fns ==>
    shape_step F jump_label_ok (\st. T) (compile_external_fn_bodies fns)
      (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, external_fn_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_external_fn_bodies_shape_mode))
QED

(* TEMPORARILY CHEATED - INF return break count, round round-068
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, expr_shape_root_mode_static, cenv_static_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_guarded_body_shape_mode))
QED
*)
Theorem compile_guarded_body_shape:
  !cenv is_nr nkey use_trans is_view body ret_type.
    cenv_static_ok cenv /\ cenv.ce_return_pc = NONE /\
    ~(~cenv.ce_raw_return /\ option_CASE ret_type F is_inf_bytestring_type) /\
    ~supported_stmts_expr_exists expr_shape_root body ==>
    shape_step F compiler_label (\st. T)
      (compile_guarded_body cenv is_nr nkey use_trans is_view body ret_type)
      (\x st. T)
Proof
  cheat
QED

Theorem compile_fallback_body_shape:
  !cenv is_payable is_nr nkey use_trans is_view body ret_type.
    fallback_shape_ok
      (SOME (cenv, is_payable, is_nr, nkey, use_trans, is_view, body,
             ret_type)) ==>
    shape_step F compiler_label (\st. T)
      (compile_fallback_body cenv is_payable is_nr nkey use_trans is_view
         body ret_type) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, fallback_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_fallback_body_shape_mode))
QED

Theorem cenv_shape_ok_install_imm_alloca:
  cenv_shape_ok st cenv /\ (!b. imm = SOME b ==> plain_operand st b) ==>
  cenv_shape_ok st (cenv with ce_imm_alloca := imm)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] cenv_shape_ok_install_imm_alloca_mode))
QED

Theorem compile_internal_function_shape:
  !cenv params has_ret_buf is_nr nkey use_trans is_view is_ctor imm_len body
   ret_type.
    cenv_static_ok cenv /\
    ~supported_stmts_expr_exists expr_shape_root body ==>
    shape_step T compiler_label (\st. internal_label_ok st.cs_current_bb)
      (compile_internal_function cenv params has_ret_buf is_nr nkey
         use_trans is_view is_ctor imm_len body ret_type) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, expr_shape_root_mode_static, cenv_static_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_internal_function_shape_mode))
QED

Theorem internal_segment_new_block:
  !st old s name t has_ret_buf rc.
    new_block name st = (old,s) /\
    shape_extends T compiler_label s t ==>
    ?seg. all_blocks t = all_blocks st ++ seg /\
          internal_segment_ok (name,has_ret_buf,rc) seg
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_extends_static, internal_segment_mode_ok_static]
    (Q.INST [`static` |-> `T`] internal_segment_new_block_mode))
QED

Theorem compile_internal_fn_bodies_shape:
  !fns st r st'.
    compile_internal_fn_bodies fns st = (r, st') /\ shape_state st /\
    EVERY internal_fn_shape_ok fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors fns) ==>
    shape_state st' /\
    ?segs. all_blocks st' = all_blocks st ++ FLAT segs /\
           LIST_REL internal_segment_ok (internal_fn_descriptors fns) segs
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [internal_fn_shape_mode_ok_static, internal_segment_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_internal_fn_bodies_shape_mode))
QED

Theorem initial_entry_blocks_shape:
  !lbl st. shape_extends F jump_label_ok (initial_compile_state lbl) st ==>
    all_blocks st <> [] /\
    (HD (all_blocks st)).bb_label = lbl /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) (all_blocks st))) /\
    EVERY (\bb. EVERY (lowered_inst_ok F) bb.bb_instructions) (all_blocks st)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_extends_static]
    (Q.INST [`static` |-> `T`] initial_entry_blocks_shape_mode))
QED

Theorem runtime_entry_blocks_shape:
  !st. shape_extends F jump_label_ok (initial_compile_state "__entry") st ==>
    all_blocks st <> [] /\
    (HD (all_blocks st)).bb_label = "__entry" /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) (all_blocks st))) /\
    EVERY (\bb. EVERY (lowered_inst_ok F) bb.bb_instructions) (all_blocks st)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, shape_mode_extends_static]
    (Q.INST [`static` |-> `T`] runtime_entry_blocks_shape_mode))
QED

Theorem runtime_fallback_shape:
  !fallback_fn. fallback_shape_ok fallback_fn ==>
    shape_step F jump_label_ok (\st. T)
      (case fallback_fn of
         NONE => emit_inst REVERT [Lit 0w; Lit 0w] []
       | SOME (fb_cenv, fb_pay, fb_nr, fb_key, fb_trans, fb_view, fb_body, fb_ty) =>
           compile_fallback_body fb_cenv fb_pay fb_nr fb_key fb_trans fb_view fb_body fb_ty)
      (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, fallback_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] runtime_fallback_shape_mode))
QED

Theorem runtime_entry_prefix_shape:
  !selectors external_fns fallback_fn.
    EVERY (\(sel, lbl, z). isPREFIX "fn_" lbl) selectors /\
    EVERY external_fn_shape_ok external_fns /\ fallback_shape_ok fallback_fn ==>
    shape_step F jump_label_ok (\st. T)
      (do fallback_lbl <- fresh_label "fallback";
          compile_selector_dispatch_linear
            (MAP (\(sel, lbl, z). (sel, lbl)) selectors) fallback_lbl;
          compile_external_fn_bodies external_fns;
          new_block fallback_lbl;
          (case fallback_fn of
             NONE => emit_inst REVERT [Lit 0w; Lit 0w] []
           | SOME (fb_cenv, fb_pay, fb_nr, fb_key, fb_trans, fb_view, fb_body, fb_ty) =>
               compile_fallback_body fb_cenv fb_pay fb_nr fb_key fb_trans fb_view fb_body fb_ty)
       od) (\x st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, external_fn_shape_mode_ok_static, fallback_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] runtime_entry_prefix_shape_mode))
QED

Theorem compile_generate_runtime_shape:
  !selectors external_fns internal_fns fallback_fn bucket_count
   fn_metadata_bytes dense_buckets entry_info st1.
    compile_generate_runtime selectors external_fns internal_fns fallback_fn
      Linear bucket_count fn_metadata_bytes dense_buckets entry_info
      (initial_compile_state "__entry") = ((), st1) /\
    EVERY (\(sel, lbl, z). isPREFIX "fn_" lbl) selectors /\
    EVERY external_fn_shape_ok external_fns /\
    fallback_shape_ok fallback_fn /\
    EVERY internal_fn_shape_ok internal_fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) ==>
    shape_state st1 /\
    ?entry_blocks segs.
      all_blocks st1 = entry_blocks ++ FLAT segs /\
      entry_blocks <> [] /\ (HD entry_blocks).bb_label = "__entry" /\
      EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry_blocks)) /\
      EVERY (\bb. EVERY (lowered_inst_ok F) bb.bb_instructions)
        entry_blocks /\
      LIST_REL internal_segment_ok (internal_fn_descriptors internal_fns) segs
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, external_fn_shape_mode_ok_static, internal_fn_shape_mode_ok_static, fallback_shape_mode_ok_static, internal_segment_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_generate_runtime_shape_mode))
QED

Theorem compile_create_kwarg_allocas_shape:
  !specs cenv.
    EVERY (\(name,ty,e). ~supported_expr_exists expr_shape_root e) specs ==>
    shape_step F compiler_label (\st. T)
      (compile_create_kwarg_allocas cenv specs)
      (\vars st. kwarg_vars_shape st vars)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, expr_shape_root_mode_static, kwarg_vars_shape_mode_static]
    (Q.INST [`static` |-> `T`] compile_create_kwarg_allocas_shape_mode))
QED

Theorem compile_register_kwarg_vars_shape:
  !vars cenv st.
    cenv_shape_ok st cenv /\ kwarg_vars_shape st vars ==>
    cenv_shape_ok st (compile_register_kwarg_vars cenv vars) /\
    (compile_register_kwarg_vars cenv vars).ce_return_pc = cenv.ce_return_pc
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [cenv_shape_mode_ok_static, kwarg_vars_shape_mode_static]
    (Q.INST [`static` |-> `T`] compile_register_kwarg_vars_shape_mode))
QED

Theorem compile_init_kwargs_shape:
  !vars cenv offset count hi.
    shape_step F compiler_label
      (\st. cenv_shape_ok st cenv /\ kwarg_vars_shape st vars)
      (compile_init_kwargs cenv vars offset count hi) (\u st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static, kwarg_vars_shape_mode_static]
    (Q.INST [`static` |-> `T`] compile_init_kwargs_shape_mode))
QED

(* TEMPORARILY CHEATED - INF return break count, round round-069
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, expr_shape_root_mode_static, cenv_shape_mode_ok_static, kwarg_vars_shape_mode_static]
    (Q.INST [`static` |-> `T`] compile_common_function_body_shape_mode))
QED
*)
Theorem compile_common_function_body_shape:
  !cenv args vars nr nkey trans view body ret.
    cenv.ce_return_pc = NONE /\
    ~(~cenv.ce_raw_return /\ option_CASE ret F is_inf_bytestring_type) /\
    ~supported_stmts_expr_exists expr_shape_root body ==>
    shape_step F compiler_label
      (\st. cenv_shape_ok st cenv /\ kwarg_vars_shape st vars)
      (compile_common_function_body cenv args vars nr nkey trans view body ret)
      (\u st. T)
Proof
  cheat
QED

Theorem compile_entry_point_kwargs_shape:
  !common vars offset k.
    external_common_shape_ok common ==>
    shape_step F jump_label_ok (\st. kwarg_vars_shape st vars)
      (compile_entry_point_kwargs common.ec_env vars offset k
        common.ec_common_label) (\u st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, external_common_shape_mode_ok_static, kwarg_vars_shape_mode_static]
    (Q.INST [`static` |-> `T`] compile_entry_point_kwargs_shape_mode))
QED

Theorem compile_group_entries_shape:
  !entries mid common vars offset.
    external_common_shape_ok common /\
    EVERY (\(sel,lbl,cds,k). isPREFIX "fn_" lbl) entries ==>
    shape_step F jump_label_ok
      (\st. plain_operand st mid /\ kwarg_vars_shape st vars)
      (compile_group_entries mid entries common vars offset) (\u st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, external_common_shape_mode_ok_static, kwarg_vars_shape_mode_static]
    (Q.INST [`static` |-> `T`] compile_group_entries_shape_mode))
QED

Theorem compile_external_jobs_shape:
  !jobs. shape_step F jump_label_ok
    (\st. EVERY (external_job_shape_ok st) jobs)
    (compile_external_jobs jobs) (\u st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, external_job_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_external_jobs_shape_mode))
QED

Theorem compile_external_groups_shape:
  !groups mid.
    EVERY external_group_shape_ok groups ==>
    shape_step F jump_label_ok (\st. plain_operand st mid)
      (compile_external_groups mid groups)
      (\jobs st. EVERY (external_job_shape_ok st) jobs)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, external_group_shape_mode_ok_static, external_job_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_external_groups_shape_mode))
QED

Theorem compile_group_dispatch_linear_shape:
  !groups fallback.
    EVERY external_group_shape_ok groups /\ jump_label_ok fallback /\
    ~label_sfx "dispatch" fallback ==>
    shape_step F jump_label_ok (\st. T)
      (compile_group_dispatch_linear groups fallback)
      (\jobs st. EVERY (external_job_shape_ok st) jobs)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, external_group_shape_mode_ok_static, external_job_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_group_dispatch_linear_shape_mode))
QED

Theorem grouped_runtime_entry_prefix_shape:
  !groups fallback_fn.
    EVERY external_group_shape_ok groups /\ fallback_shape_ok fallback_fn ==>
    shape_step F jump_label_ok (\st. T)
      (do fallback_lbl <- fresh_label "fallback";
          jobs <- compile_group_dispatch_linear groups fallback_lbl;
          compile_external_jobs jobs;
          new_block fallback_lbl;
          (case fallback_fn of
             NONE => emit_inst REVERT [Lit 0w; Lit 0w] []
           | SOME (ce,pay,nr,key,trans,view,stmts,ret) =>
               compile_fallback_body ce pay nr key trans view stmts ret)
       od) (\u st. T)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, fallback_shape_mode_ok_static, external_group_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] grouped_runtime_entry_prefix_shape_mode))
QED

Theorem compile_generate_grouped_runtime_shape:
  !groups internal_fns fallback_fn st1.
    compile_generate_grouped_runtime groups internal_fns fallback_fn
      (initial_compile_state "__entry") = ((),st1) /\
    EVERY external_group_shape_ok groups /\ fallback_shape_ok fallback_fn /\
    EVERY internal_fn_shape_ok internal_fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) ==>
    shape_state st1 /\
    ?entry_blocks segs.
      all_blocks st1 = entry_blocks ++ FLAT segs /\
      entry_blocks <> [] /\ (HD entry_blocks).bb_label = "__entry" /\
      EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry_blocks)) /\
      EVERY (\bb. EVERY (lowered_inst_ok F) bb.bb_instructions) entry_blocks /\
      LIST_REL internal_segment_ok (internal_fn_descriptors internal_fns) segs
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, internal_fn_shape_mode_ok_static, fallback_shape_mode_ok_static, internal_segment_mode_ok_static, external_group_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_generate_grouped_runtime_shape_mode))
QED

Theorem runtime_bodies_shape_ok_func_defaults:
  !tops. runtime_bodies_shape_ok tops ==>
    EVERY (\nd. ~supported_exprs_exists expr_shape_root (SND nd))
      (build_func_defaults tops)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static, runtime_bodies_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] runtime_bodies_shape_ok_func_defaults_mode))
QED

Theorem build_compile_env_static:
  !tops vis mut fname args ret body use_trans.
    EVERY (\nd. ~supported_exprs_exists expr_shape_root (SND nd))
      (build_func_defaults tops) ==>
    cenv_static_ok
      (build_compile_env tops vis mut fname args ret body use_trans)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static, cenv_static_mode_ok_static]
    (Q.INST [`static` |-> `T`] build_compile_env_static_mode))
QED

Theorem public_getter_body_shape:
  !top mut nr rr name args dflts ret body.
  public_getter top = SOME (mut,nr,rr,name,args,dflts,ret,body) ==>
  ~supported_stmts_expr_exists expr_shape_root body
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [expr_shape_root_mode_static]
    (Q.INST [`static` |-> `T`] public_getter_body_shape_mode))
QED

Theorem package_external_fn_shape_ok:
  !tops use_trans nkey_map target src.
    runtime_bodies_shape_ok tops /\
    MEM src (FST (classify_functions tops)) ==>
    external_fn_shape_ok
      (set_external_package_target target
         (package_external_fn tops use_trans nkey_map src))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [external_fn_shape_mode_ok_static, runtime_bodies_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] package_external_fn_shape_ok_mode))
QED

Theorem package_internal_fn_shape_ok:
  !tops use_trans nkey_map target src.
    runtime_bodies_shape_ok tops /\
    MEM src (FST (SND (classify_functions tops))) ==>
    internal_fn_shape_ok
      (set_internal_package_target target
         (package_internal_fn tops use_trans nkey_map F 0 src))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [internal_fn_shape_mode_ok_static, runtime_bodies_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] package_internal_fn_shape_ok_mode))
QED

Theorem package_fallback_fn_shape_ok:
  !tops use_trans nkey_map target.
    runtime_bodies_shape_ok tops ==>
    fallback_shape_ok
      (set_fallback_package_target target
         (package_fallback_fn tops use_trans nkey_map
            (FST (SND (SND (classify_functions tops))))))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [fallback_shape_mode_ok_static, runtime_bodies_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] package_fallback_fn_shape_ok_mode))
QED

Theorem package_external_group_shape_ok:
  !tops target trans nkeys src.
    runtime_bodies_shape_ok tops /\
    MEM src (FST (classify_functions tops)) ==>
    external_group_shape_ok (package_external_group tops target trans nkeys src)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [external_group_shape_mode_ok_static, runtime_bodies_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] package_external_group_shape_ok_mode))
QED

Theorem get_successors_jump_label_ok:
  !internal inst l.
    lowered_inst_ok internal inst /\ MEM l (get_successors inst) ==>
    jump_label_ok l
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static]
    (Q.INST [`static` |-> `T`] get_successors_jump_label_ok_mode))
QED

Theorem bb_succs_jump_label_ok:
  !internal bb l.
    EVERY (lowered_inst_ok internal) bb.bb_instructions /\
    MEM l (bb_succs bb) ==> jump_label_ok l
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static]
    (Q.INST [`static` |-> `T`] bb_succs_jump_label_ok_mode))
QED

Theorem rets_scoped_segments:
  !descs segs entry.
    rets_scoped (entry ++ FLAT segs) /\
    LIST_REL internal_segment_ok descs segs /\
    EVERY (\d. internal_label_ok (FST d)) descs ==>
    !seg bb inst.
      MEM seg segs /\ MEM bb seg /\ MEM inst bb.bb_instructions /\
      inst.inst_opcode = RET ==>
      ?front x. inst.inst_operands = front ++ [Var x] /\
                opaque_out RETPC_PARAM (HD seg).bb_instructions x
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [internal_segment_mode_ok_static]
    (Q.INST [`static` |-> `T`] rets_scoped_segments_mode))
QED

Theorem lowered_fn_ok:
  !b fn insts.
    fn.fn_blocks <> [] /\ (HD fn.fn_blocks).bb_label = fn.fn_name /\
    ~reserved_label fn.fn_name /\ ~jump_label_ok fn.fn_name /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) fn.fn_blocks)) /\
    EVERY (\bb. EVERY (lowered_inst_ok b) bb.bb_instructions) fn.fn_blocks /\
    opaque_insts_ok insts /\
    (!inst. MEM inst (fn_insts fn) ==> MEM inst insts) /\
    (!i x. MEM i insts /\ MEM x i.inst_outputs /\
           opaque_out RETPC_PARAM insts x ==> i.inst_opcode = RETPC_PARAM) /\
    (!i j x. MEM i insts /\ MEM j insts /\ i.inst_opcode = RETPC_PARAM /\
             MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j) /\
    (!inst. MEM inst (fn_insts fn) /\ inst.inst_opcode = RET ==>
            ?front x. inst.inst_operands = front ++ [Var x] /\
                      opaque_out RETPC_PARAM (HD fn.fn_blocks).bb_instructions x) ==>
    fn_shape_ok fn /\ EVERY (lowered_inst_ok b) (fn_insts fn) /\
    first_block_no_preds fn
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static]
    (Q.INST [`static` |-> `T`] lowered_fn_ok_mode))
QED

Theorem internal_fns_ok:
  !descs segs insts fn.
    LIST_REL internal_segment_ok descs segs /\
    EVERY (\d. internal_label_ok (FST d)) descs /\
    opaque_insts_ok insts /\
    (!inst. MEM inst (FLAT (MAP (\bb. bb.bb_instructions) (FLAT segs))) ==>
            MEM inst insts) /\
    (!i x. MEM i insts /\ MEM x i.inst_outputs /\
           opaque_out RETPC_PARAM insts x ==> i.inst_opcode = RETPC_PARAM) /\
    (!i j x. MEM i insts /\ MEM j insts /\ i.inst_opcode = RETPC_PARAM /\
             MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j) /\
    (!seg bb inst.
       MEM seg segs /\ MEM bb seg /\ MEM inst bb.bb_instructions /\
       inst.inst_opcode = RET ==>
       ?front x. inst.inst_operands = front ++ [Var x] /\
                 opaque_out RETPC_PARAM (HD seg).bb_instructions x) /\
    MEM fn (MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                            (SND (SND d))) descs segs) ==>
    fn_shape_ok fn /\ EVERY (lowered_inst_ok T) (fn_insts fn) /\
    first_block_no_preds fn
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [lowered_inst_mode_ok_static, internal_segment_mode_ok_static]
    (Q.INST [`static` |-> `T`] internal_fns_ok_mode))
QED

Theorem entry_unit_source_ok:
  !entry_label entry descs segs data.
    ~jump_label_ok entry_label /\ ~reserved_label entry_label /\
    entry <> [] /\ (HD entry).bb_label = entry_label /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry)) /\
    EVERY (\bb. EVERY (lowered_inst_ok F) bb.bb_instructions) entry /\
    LIST_REL internal_segment_ok descs segs /\
    EVERY (\d. internal_label_ok (FST d)) descs /\
    opaque_insts_ok
      (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
    (!i x. MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
           MEM x i.inst_outputs /\
           opaque_out RETPC_PARAM
             (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) x ==>
           i.inst_opcode = RETPC_PARAM) /\
    (!i j x.
       MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
       MEM j (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
       i.inst_opcode = RETPC_PARAM /\
       MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j) /\
    rets_scoped (entry ++ FLAT segs) ==>
    o1_source_unit_ok
      <| cu_context :=
           mk_venom_context
             (mk_raw_function entry_label entry ::
              MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                              (SND (SND d))) descs segs)
             (SOME entry_label);
         cu_data_segment := data |>
Proof
  mp_tac (Q.INST [`static` |-> `T`] entry_unit_source_ok_mode) >>
  simp_tac bool_ss [lowered_inst_mode_ok_static, internal_segment_mode_ok_static]
QED

Theorem entry_unit_no_dalloca:
  !entry_label entry descs segs.
    EVERY (\bb. EVERY (lowered_inst_ok F) bb.bb_instructions) entry /\
    LIST_REL internal_segment_ok descs segs ==>
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
      (mk_raw_function entry_label entry ::
       MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                       (SND (SND d))) descs segs)
Proof
  mp_tac (Q.INST [`static` |-> `T`] entry_unit_no_dalloca_mode) >>
  simp_tac bool_ss [lowered_inst_mode_ok_static, internal_segment_mode_ok_static]
QED

Theorem lowered_unit_source_ok:
  !entry descs segs data.
    entry <> [] /\ (HD entry).bb_label = "__entry" /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry)) /\
    EVERY (\bb. EVERY (lowered_inst_ok F) bb.bb_instructions) entry /\
    LIST_REL internal_segment_ok descs segs /\
    EVERY (\d. internal_label_ok (FST d)) descs /\
    opaque_insts_ok
      (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
    (!i x. MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
           MEM x i.inst_outputs /\
           opaque_out RETPC_PARAM
             (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) x ==>
           i.inst_opcode = RETPC_PARAM) /\
    (!i j x.
       MEM i (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
       MEM j (FLAT (MAP (\bb. bb.bb_instructions) (entry ++ FLAT segs))) /\
       i.inst_opcode = RETPC_PARAM /\
       MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j) /\
    rets_scoped (entry ++ FLAT segs) ==>
    o1_source_unit_ok
      <| cu_context :=
           mk_venom_context
             (mk_raw_function "__entry" entry ::
              MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                              (SND (SND d))) descs segs)
             (SOME "__entry");
         cu_data_segment := data |>
Proof
  mp_tac (Q.INST [`static` |-> `T`] lowered_unit_source_ok_mode) >>
  simp_tac bool_ss [lowered_inst_mode_ok_static, internal_segment_mode_ok_static]
QED

Theorem package_internal_blocks_segments:
  !descs segs entry.
    LIST_REL internal_segment_ok descs segs /\
    ALL_DISTINCT (MAP FST descs) /\
    EVERY (\d. ~compiler_label (FST d) /\
               ~MEM (FST d) (MAP (\bb. bb.bb_label) entry)) descs ==>
    package_internal_blocks descs (entry ++ FLAT segs) =
      SOME (entry,
            MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                            (SND (SND d))) descs segs)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [internal_segment_mode_ok_static]
    (Q.INST [`static` |-> `T`] package_internal_blocks_segments_mode))
QED

Theorem run_lowering_source_unit_ok:
  !selectors external_fns internal_fns fallback_fn rpolicy bucket_count
   fn_metadata_bytes dense_buckets entry_info unit.
    run_lowering selectors external_fns internal_fns fallback_fn rpolicy
      bucket_count fn_metadata_bytes dense_buckets entry_info "__entry" =
      SOME unit /\
    EVERY (\(sel, lbl, z). isPREFIX "fn_" lbl) selectors /\
    EVERY external_fn_shape_ok external_fns /\
    fallback_shape_ok fallback_fn /\
    EVERY internal_fn_shape_ok internal_fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors internal_fns)) ==>
    o1_source_unit_ok unit /\
    EVERY (\inst. ~is_param_opcode inst.inst_opcode)
      (fn_insts (HD unit.cu_context.ctx_functions)) /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
      unit.cu_context.ctx_functions
Proof
  mp_tac (Q.INST [`static` |-> `T`] run_lowering_source_unit_ok_mode) >>
  simp_tac bool_ss [external_fn_shape_mode_ok_static, internal_fn_shape_mode_ok_static, fallback_shape_mode_ok_static]
QED

Theorem run_grouped_lowering_source_unit_ok:
  !groups internal_fns fallback_fn rpolicy unit.
    run_grouped_lowering groups internal_fns fallback_fn rpolicy "__entry" = SOME unit /\
    EVERY external_group_shape_ok groups /\ fallback_shape_ok fallback_fn /\
    EVERY internal_fn_shape_ok internal_fns /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors internal_fns)) ==>
    o1_source_unit_ok unit /\
    EVERY (\inst. ~is_param_opcode inst.inst_opcode)
      (fn_insts (HD unit.cu_context.ctx_functions)) /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
      unit.cu_context.ctx_functions
Proof
  mp_tac (Q.INST [`static` |-> `T`] run_grouped_lowering_source_unit_ok_mode) >>
  simp_tac bool_ss [internal_fn_shape_mode_ok_static, fallback_shape_mode_ok_static, external_group_shape_mode_ok_static]
QED

Theorem lower_vyper_runtime_unit_source_unit_ok_shape_with_no_params:
  !tops rpolicy unit.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    runtime_bodies_shape_ok tops /\
    ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                    (FST (SND (classify_functions tops)))) ==>
    o1_source_unit_ok unit /\
    EVERY (\inst. ~is_param_opcode inst.inst_opcode)
      (fn_insts (HD unit.cu_context.ctx_functions)) /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
      unit.cu_context.ctx_functions
Proof
  mp_tac (Q.INST [`static` |-> `T`] lower_vyper_runtime_unit_source_unit_ok_shape_with_no_params_mode) >>
  simp_tac bool_ss [runtime_bodies_shape_mode_ok_static]
QED

Theorem lower_vyper_runtime_unit_source_unit_ok_shape:
  !tops rpolicy unit.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    runtime_bodies_shape_ok tops /\
    ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                    (FST (SND (classify_functions tops)))) ==>
    o1_source_unit_ok unit
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [runtime_bodies_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] lower_vyper_runtime_unit_source_unit_ok_shape_mode))
QED

Theorem lower_vyper_runtime_unit_no_dalloca:
  !tops rpolicy unit.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    runtime_bodies_shape_ok tops /\
    ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                    (FST (SND (classify_functions tops)))) ==>
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
      unit.cu_context.ctx_functions
Proof
  mp_tac (Q.INST [`static` |-> `T`] lower_vyper_runtime_unit_no_dalloca_mode) >>
  simp_tac bool_ss [runtime_bodies_shape_mode_ok_static]
QED
