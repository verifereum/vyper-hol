Theory createRulesSourceCutTrialDynamic
Ancestors
  compileVyper vyperCompiler moduleLowering compileEnv vyperAST
  venomInst venomCompilerTypes list alist integer_word finite_map
Libs finite_mapLib computeLib intReduce

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset intReduce.add_int_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [fmap_to_alist_FEMPTY, i2w_pos])

val array_ty = ``ArrayT (BaseT AddressT) (Dynamic 4)``
val args = ``[("t",BaseT AddressT); ("i",BaseT (UintT 256)); ("a",^array_ty)]``
val stmts = ``[Assert (Builtin (BaseT BoolT) (Bop NotEq)
       [Call (BaseT AddressT) (CreateTarget CreateMinimalProxy F F [])
          [Name (BaseT AddressT) "t"; Literal (BaseT (UintT 256)) (IntL 0)] NONE;
        Subscript (BaseT AddressT) (Name ^array_ty "a") (Name (BaseT (UintT 256)) "i")])
       AssertBare]``
val witness = ``[FunctionDecl External Nonpayable F F "g" ^args [] NoneT ^stmts]``

val package = ``package_external_fn ^witness T (K global_nonreentrant_slot)
  (Nonpayable, F, F, "g", ^args, [], NoneT, ^stmts)``
val state = ``SND (compile_external_fn_bodies [^package] (initial_compile_state "__entry"))``
val blocks = ``REVERSE ((^state).cs_blocks) ++
  [<|bb_label := (^state).cs_current_bb; bb_instructions := (^state).cs_current_insts|>]``

Theorem rt_dyn_cmp_external_body_has_create:
  EXISTS (\bb. EXISTS (\i. i.inst_opcode = CREATE) bb.bb_instructions) ^blocks
Proof
  EVAL_TAC
QED

val instructions = EVAL ``MAP (\bb. (bb.bb_label, MAP
  (\i. (i.inst_opcode, i.inst_operands, i.inst_outputs)) bb.bb_instructions)) ^blocks``
val _ = save_thm ("rt_dyn_cmp_raw_body", instructions)
val _ = print_thm instructions
