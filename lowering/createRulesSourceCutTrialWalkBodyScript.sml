(* Raw lowering of the second walk witness: the array index is read from
   storage after the create. *)
Theory createRulesSourceCutTrialWalkBody
Ancestors
  createRulesSourceCutTrialStorage compileVyper venomInst alist integer_word
Libs finite_mapLib computeLib intReduce

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset intReduce.add_int_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [fmap_to_alist_FEMPTY, i2w_pos])

val _ = print_thm rt_storage_expr_raw_body

val uint_ty = ``BaseT (UintT 256)``
val array_ty = ``ArrayT ^uint_ty (Dynamic 4)``
val args = ``[("t",BaseT AddressT); ("a",^array_ty)]``
val stmts = ``[Assert (Builtin (BaseT BoolT) (Bop NotEq)
  [TypeBuiltin ^uint_ty Convert ^uint_ty
     [Call (BaseT AddressT) (CreateTarget CreateMinimalProxy F F [])
       [Name (BaseT AddressT) "t"; Literal ^uint_ty (IntL 0)] NONE];
   Builtin ^uint_ty (Bop XOr)
     [TopLevelName ^uint_ty (NONE,"b");
      Subscript ^uint_ty (Name ^array_ty "a") (TopLevelName ^uint_ty (NONE,"c"))]])
  AssertBare]``
val witness = ``[VariableDecl Private Storage "c" ^uint_ty (SOME 0);
  VariableDecl Private Storage "b" ^uint_ty (SOME 1);
  FunctionDecl External Nonpayable F F "f" ^args [] NoneT ^stmts]``

val package = ``package_external_fn ^witness T (K global_nonreentrant_slot)
  (Nonpayable, F, F, "f", ^args, [], NoneT, ^stmts)``
val state = ``SND (compile_external_fn_bodies [^package] (initial_compile_state "__entry"))``
val blocks = ``REVERSE ((^state).cs_blocks) ++
  [<|bb_label := (^state).cs_current_bb; bb_instructions := (^state).cs_current_insts|>]``

val raw_body = EVAL ``MAP (\bb. (bb.bb_label, MAP
  (\i. (i.inst_opcode, i.inst_operands, i.inst_outputs)) bb.bb_instructions)) ^blocks``
val _ = save_thm ("rt_storage_index_raw_body", raw_body)
val _ = print_thm raw_body
