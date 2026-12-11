(* A protected read can advance the planner with an arbitrary result word. *)
Theory decodeReadAlias
Ancestors
  fnAliasStep frameViewFacts frameRel codegenRel unitShapeDefs stackPlanGen stackPlanTypes
  venomState venomInst dfgDefs dfgAnalysisProps fnFrameStepsRevertForward finite_map list

Triviality operand_val_update_other:
  op <> Var out ==>
  operand_val (frame_view fn ra (update_var out w s)) lo op =
  operand_val (frame_view fn ra s) lo op
Proof
  Cases_on `op` >> simp[operand_val_def, frame_view_vars_lookup,
                        update_var_def, FLOOKUP_UPDATE]
QED

Theorem decode_read_preserves_aliases:
  ssa_form fn /\ MEM inst (fn_insts fn) /\ inst.inst_outputs = [out] /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> JMP /\
  inst.inst_opcode <> PHI /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
        MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled) /\
  (!op. MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled ==>
        op <> Var out /\ normalize_operand (dfg_build_function fn) [] op <> Var out) /\
  (!op. MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled ==>
        operand_val (frame_view fn ra s) lo op =
        operand_val (frame_view fn ra s) lo (normalize_operand (dfg_build_function fn) [] op)) /\
  generate_inst_plan live (dfg_build_function fn) cfg fn inst nl ih nit bbl ps =
    SOME (ops, final) ==>
  !op. MEM op final.ps_stack \/ op IN FDOM final.ps_spilled ==>
       operand_val (frame_view fn ra (update_var out w s)) lo op =
       operand_val (frame_view fn ra (update_var out w s)) lo
         (normalize_operand (dfg_build_function fn) [] op)
Proof
  strip_tac >>
  qspecl_then [`live`, `dfg_build_function fn`, `cfg`, `fn`, `inst`, `nl`,
    `ih`, `nit`, `bbl`, `ps`, `ops`, `final`] mp_tac generate_inst_plan_inventory >>
  simp[] >> disch_tac >> gen_tac >> disch_tac >>
  Cases_on `MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled`
  >- (qpat_assum `!op. _ ==> _ /\ _` (qspec_then `op` mp_tac) >>
      qpat_assum `!op. _ ==> operand_val _ _ _ = _` (qspec_then `op` mp_tac) >>
      simp[] >> strip_tac >> simp[operand_val_update_other]) >>
  Cases_on `~is_var_operand op`
  >- (Cases_on `op` >> gvs[is_var_operand_def, normalize_operand_def]) >>
  `op = Var out` by metis_tac[] >>
  qpat_x_assum `op = Var out` SUBST_ALL_TAC >>
  `dfg_get_def (dfg_build_function fn) out = SOME inst` by
    metis_tac[dfg_build_function_ssa_def, MEM] >>
  `normalize_operand (dfg_build_function fn) [] (Var out) = Var out` by
    (once_rewrite_tac[normalize_operand_def] >> fs[dfg_get_def_def]) >>
  simp[]
QED
