(* A protected read can advance the planner with an arbitrary result word. *)
Theory decodeReadAlias
Ancestors
  fnAliasStep instSimHelpers frameViewFacts frameRel codegenRel unitShapeDefs stackPlanGen stackPlanTypes
  venomState venomInst dfgDefs dfgAnalysisProps fnFrameStepsRevertForward finite_map list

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
  irule alias_preserve_nonassign >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`inst`, `ps`, `s`] >>
  simp[] >> rpt conj_tac
  >- metis_tac[]
  >- (qx_gen_tac `candidate` >> strip_tac >> Cases_on `candidate` >>
      gvs[frame_view_update_var, operand_val_update_var]) >>
  metis_tac[]
QED
