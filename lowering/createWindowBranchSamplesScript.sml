Theory createWindowBranchSamples
Ancestors
  compileVyper alist integer_word venomInst list
Libs finite_mapLib computeLib intReduce

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset intReduce.add_int_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [fmap_to_alist_FEMPTY, i2w_pos])

val addr_ty = ``BaseT AddressT``
val uint_ty = ``BaseT (UintT 256)``
val bool_ty = ``BaseT BoolT``
val args = ``[("t",^addr_ty); ("i",^uint_ty); ("j",^uint_ty); ("flag",^bool_ty)]``

fun create reverts = ``
  Call ^addr_ty (CreateTarget CreateMinimalProxy F ^reverts [])
    [Name ^addr_ty "t"; Literal ^uint_ty (IntL 0)] NONE``

fun store slot rhs = ``Assign (BaseTarget (TopLevelNameTarget (NONE,^slot))) ^rhs``
val store_i = store ``"value"`` ``Name ^uint_ty "i"``
val store_j = store ``"value"`` ``Name ^uint_ty "j"``
val local_stmts = ``
  [AnnAssign "r" ^addr_ty ^(create ``T``);
   ^(store ``"last"`` ``Name ^addr_ty "r"``)]``
val storage_stmts = ``[^(store ``"last"`` (create ``T``)); ^store_i]``
val if_stmts = ``
  [^(store ``"last"`` (create ``F``));
   If (Name ^bool_ty "flag") [^store_i] [^store_j]]``

fun compile stmts =
  let
    val witness = ``[VariableDecl Private Storage "last" ^addr_ty (SOME 0);
      VariableDecl Private Storage "value" ^uint_ty (SOME 1);
      FunctionDecl External Nonpayable F F "f" ^args [] NoneT ^stmts]``
    val package = ``package_external_fn ^witness T (K global_nonreentrant_slot)
      (Nonpayable, F, F, "f", ^args, ([]:expr list), NoneT, ^stmts)``
    val state = ``SND (compile_external_fn_bodies [^package] (initial_compile_state "__entry"))``
  in ``REVERSE ((^state).cs_blocks) ++
    [<|bb_label := (^state).cs_current_bb; bb_instructions := (^state).cs_current_insts|>]``
  end

Definition create_local_blocks_def:
  create_local_blocks = ^(compile local_stmts)
End

Definition create_storage_blocks_def:
  create_storage_blocks = ^(compile storage_stmts)
End

Definition create_if_blocks_def:
  create_if_blocks = ^(compile if_stmts)
End

Definition create_local_entry_def:
  create_local_entry = EL 1 create_local_blocks
End

Definition create_storage_entry_def:
  create_storage_entry = EL 1 create_storage_blocks
End

Definition create_if_entry_def:
  create_if_entry = EL 1 create_if_blocks
End

Theorem create_branch_entry_lookup:
  lookup_block "fn_f" create_local_blocks = SOME create_local_entry /\
  lookup_block "fn_f" create_storage_blocks = SOME create_storage_entry /\
  lookup_block "fn_f" create_if_blocks = SOME create_if_entry
Proof
  rewrite_tac [create_local_entry_def, create_local_blocks_def,
               create_storage_entry_def, create_storage_blocks_def,
               create_if_entry_def, create_if_blocks_def] >> EVAL_TAC
QED

fun probe blocks_def entry_def labels indices =
  let
    val blocks = lhs (concl blocks_def)
    val entry = lhs (concl entry_def)
    val compute = REWRITE_CONV [blocks_def, entry_def] THENC EVAL
    fun lookup name =
      let val label = stringSyntax.fromMLstring name in
        compute ``lookup_block ^label ^blocks``
      end
    fun inst idx =
      let val index = numSyntax.term_of_int idx in
        compute ``get_instruction ^entry ^index``
      end
  in LIST_CONJ (map lookup labels @ map inst indices)
  end

val create_local_code = save_thm ("create_local_code",
  probe create_local_blocks_def create_local_entry_def
    ["@create_fail_0", "@create_ok_1"] [38, 39])
val create_storage_code = save_thm ("create_storage_code",
  probe create_storage_blocks_def create_storage_entry_def
    ["@create_fail_0", "@create_ok_1"] [37, 38])
val create_if_code = save_thm ("create_if_code",
  probe create_if_blocks_def create_if_entry_def
    ["@then_0", "@else_1", "@if_exit_2"] [37, 38, 39, 40])
