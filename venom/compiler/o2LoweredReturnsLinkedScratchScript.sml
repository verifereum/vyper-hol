Theory o2LoweredReturnsLinkedScratch
Ancestors
  loweringShapeDefs loweringShapeProps loweringHalt fragExec venomInst list

Definition lowered_returns_linked_def:
  lowered_returns_linked insts <=>
    !inst v rest.
      MEM inst insts /\ inst.inst_opcode = RETURN /\
      inst.inst_operands = Var v :: rest ==>
      ?d. MEM d insts /\ d.inst_outputs = [v] /\
          ((d.inst_opcode = ALLOCA /\
            ?w size. d.inst_operands = [Lit w] /\ rest = [size]) \/
           (d.inst_opcode = ADD /\
            ?b e. d.inst_operands = [Var b; Lit 32w] /\
              MEM e insts /\ e.inst_opcode = ALLOCA /\
              e.inst_outputs = [b]))
End

Theorem lowered_returns_linked_append:
  !xs ys. lowered_returns_linked xs /\ lowered_returns_linked ys ==>
          lowered_returns_linked (xs ++ ys)
Proof
  simp[lowered_returns_linked_def, MEM_APPEND] >>
  rpt strip_tac
  >- (qpat_x_assum `!inst v rest. MEM inst xs /\ _ ==> _`
        (qspecl_then [`inst`, `v`, `rest`] mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `d` >> simp[] >> metis_tac[])
  >- (qpat_x_assum `!inst v rest. MEM inst ys /\ _ ==> _`
        (qspecl_then [`inst`, `v`, `rest`] mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `d` >> simp[] >> metis_tac[])
QED

Theorem lowered_returns_linked_no_return:
  !xs. EVERY (\i. i.inst_opcode <> RETURN) xs ==> lowered_returns_linked xs
Proof
  simp[lowered_returns_linked_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem o2_lowered_returns_linked:
  (!static cenv lctx ty ss st x st'.
    ~supported_stmts_expr_exists (expr_shape_root_mode static) ss /\
    (static ==> ~EXISTS stmt_has_extend ss) /\
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv /\
    loop_ctx_shape_ok lctx /\
    compile_stmts cenv lctx ty ss st = (x,st') ==>
    lowered_returns_linked (added_insts st st')) /\
  (!rt cap imm st x st'.
    compile_constructor_epilogue rt cap imm st = (x,st') ==>
    lowered_returns_linked (added_insts st st'))
Proof
  cheat
QED
