(* Mode execution adapters with explicit instruction-bridge interfaces. *)
Theory asmSymModeInterfaceOwn
Ancestors asmSymForwardOwn codegenSymRel codegenSymO2Mode asmSymBridge asmSymOwnCode
  asmSymTable asmOwnSpliceStepO2 asmSymSem asmSem stackOpAsmSim o2UnitShapeDefs
  list finite_map

(* Reuse the bridge's closed-lambda result interface as parser syntax. *)
val result_rel = mk_var ("R", type_of ``asm_sym_rel p env``);
val result_body = subst [``asm_sym_rel p env`` |-> result_rel]
  (lhs (concl asm_sym_step_rel_core_canonical));
val result_vars = result_rel :: List.map (fn name =>
  List.find (fn v => fst (dest_var v) = name) (free_vars result_body)
  |> valOf) ["sr", "cr"];
val _ = Parse.temp_overload_on
  ("bridge_result", list_mk_abs (result_vars, result_body));

Triviality bridge_result_own_at:
  asm_sym_rel_own_at sh lo p env own cs ss /\
  bridge_result (asm_sym_rel_own lo p env own) sr cr ==>
  bridge_result (asm_sym_rel_own_at sh lo p env own) sr cr
Proof
  Cases_on `sr` >> simp[] >> metis_tac[asm_sym_rel_own_at_preserved]
QED

Triviality sym_table_word_step:
  asm_sym_rel_own_at ShapeO2 lo p env own cs ss /\
  ss.sym_stack = Val w :: stk /\
  (!i. sym_table_dest p env w = SOME i ==> FLOOKUP o2pc (w2n w) = SOME i) ==>
  bridge_result (asm_sym_rel_own_at ShapeO2 lo p env own)
    (sym_step_own_tbl p env own (AsmOp "JUMP") ss)
    (asm_step lo o2pc (AsmOp "JUMP") cs)
Proof
  strip_tac >>
  `asm_sym_rel_own lo p env own cs ss` by fs[asm_sym_rel_own_at_def] >>
  `?cstk. cs.as_stack = w :: cstk /\
     LIST_REL (\sv word. sval_conc lo sv = SOME word) stk cstk`
    by gvs[asm_sym_rel_own_def, LIST_REL_CONS1, sval_conc_def] >>
  Cases_on `sym_table_dest p env w` >>
  simp[sym_step_own_tbl_def, sym_jump_tbl_def, asm_step_jump, asm_jump_def] >>
  rename1 `sym_table_dest p env w = SOME pc` >>
  `FLOOKUP o2pc (w2n w) = SOME pc` by metis_tac[] >>
  simp[] >>
  drule asm_sym_rel_own_at_preserved >> disch_then irule >>
  rewrite_tac[GSYM asm_sym_rel_core_own] >>
  irule asm_sym_rel_core_stack_pc >>
  gvs[asm_sym_rel_core_own, asm_sym_rel_own_def, sval_conc_def] >>
  metis_tac[]
QED

Theorem asm_sym_inst_step_mode_from_interfaces:
  (!l. MEM (AsmPushLabel l) p \/ (?d. MEM (AsmPushOfst l d) p) ==>
    ?off. FLOOKUP lo l = SOME off) /\
  (!dest i w. sym_jump_dest p dest = SOME i /\
    sval_conc lo dest = SOME w ==>
    FLOOKUP o2pc (w2n w) = SOME i) /\
  (!cs ss name. asm_sym_rel_own lo p env own cs ss /\
    (name = "CODESIZE" \/ name = "CODECOPY") ==>
    bridge_result (asm_sym_rel_own lo p env own)
      (sym_step_op_own p env own name ss) (asm_step_op o2pc name cs)) /\
  (sh = ShapeO2 /\ allow_own ==>
     !w i. sym_table_dest p env w = SOME i ==> FLOOKUP o2pc (w2n w) = SOME i) /\
  asm_sym_rel_own_at sh lo p env own cs ss /\ MEM ai p ==>
  bridge_result (asm_sym_rel_own_at sh lo p env own)
    (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own ai ss
     else if allow_own then sym_step_own p env own ai ss
     else sym_step p env ai ss)
    (asm_step lo o2pc ai cs)
Proof
  strip_tac >>
  `asm_sym_rel_own lo p env own cs ss` by
    (Cases_on `sh` >> fs[asm_sym_rel_own_at_def]) >>
  `bridge_result (asm_sym_rel_own lo p env own)
     (sym_step_own p env own ai ss) (asm_step lo o2pc ai cs)` by
    (irule asm_sym_inst_step_own_conditional_at >> metis_tac[]) >>
  `bridge_result (asm_sym_rel_own_at sh lo p env own)
     (sym_step_own p env own ai ss) (asm_step lo o2pc ai cs)` by
    metis_tac[bridge_result_own_at] >>
  Cases_on `sh = ShapeO2 /\ allow_own`
  >- (fs[] >>
      Cases_on `ai = AsmOp "JUMP" /\ ?w stk. ss.sym_stack = Val w :: stk`
      >- (gvs[] >> irule sym_table_word_step >> metis_tac[]) >>
      metis_tac[sym_step_own_tbl_agrees]) >>
  Cases_on `allow_own` >> fs[] >>
  Cases_on `sym_step p env ai ss` >> simp[] >>
  `sym_step_own p env own ai ss = sym_step p env ai ss` by
    (irule sym_step_own_nonbad >> simp[]) >> gvs[]
QED

Theorem asm_sym_step_mode_replay_from_interfaces:
  (!l. MEM (AsmPushLabel l) p \/ (?d. MEM (AsmPushOfst l d) p) ==>
    ?off. FLOOKUP lo l = SOME off) /\
  (!dest i w. sym_jump_dest p dest = SOME i /\
    sval_conc lo dest = SOME w ==>
    FLOOKUP o2pc (w2n w) = SOME i) /\
  (!cs ss name. asm_sym_rel_own lo p env own cs ss /\
    (name = "CODESIZE" \/ name = "CODECOPY") ==>
    bridge_result (asm_sym_rel_own lo p env own)
      (sym_step_op_own p env own name ss) (asm_step_op o2pc name cs)) /\
  (sh = ShapeO2 /\ allow_own ==>
     !w i. sym_table_dest p env w = SOME i ==> FLOOKUP o2pc (w2n w) = SOME i) /\
  asm_sym_rel_own_at sh lo p env own cs ss /\
  asm_block_at p cs.as_pc [ai] /\
  asm_step lo o2pc ai cs = AsmOK cs' /\
  (!msg. (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own ai ss
          else if allow_own then sym_step_own p env own ai ss
          else sym_step p env ai ss) <> SymBad msg) ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\
    asm_sym_rel_own_at sh lo p env own cs' ss'
Proof
  strip_tac >>
  `MEM ai p` by (fs[asm_block_at_def] >> gvs[EL_MEM]) >>
  `ss.sym_base.as_pc = cs.as_pc` by
    (Cases_on `sh` >> fs[asm_sym_rel_own_at_def] >> metis_tac[asm_sym_rel_own_pc]) >>
  `bridge_result (asm_sym_rel_own_at sh lo p env own)
     (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own ai ss
      else if allow_own then sym_step_own p env own ai ss
      else sym_step p env ai ss) (asm_step lo o2pc ai cs)` by
    (irule asm_sym_inst_step_mode_from_interfaces >> metis_tac[]) >>
  `asm_block_at p ss.sym_base.as_pc [ai]` by asm_rewrite_tac[] >>
  qpat_assum `asm_block_at p ss.sym_base.as_pc [ai]`
    (fn th => rewrite_tac [MATCH_MP sym_steps_mode_at_single th]) >>
  Cases_on `if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own ai ss
            else if allow_own then sym_step_own p env own ai ss
            else sym_step p env ai ss` >> gvs[]
QED

Theorem asm_sym_steps_mode_from_interfaces:
  (!l. MEM (AsmPushLabel l) p \/ (?d. MEM (AsmPushOfst l d) p) ==>
    ?off. FLOOKUP lo l = SOME off) /\
  (!dest i w. sym_jump_dest p dest = SOME i /\
    sval_conc lo dest = SOME w ==>
    FLOOKUP o2pc (w2n w) = SOME i) /\
  (!cs ss name. asm_sym_rel_own lo p env own cs ss /\
    (name = "CODESIZE" \/ name = "CODECOPY") ==>
    bridge_result (asm_sym_rel_own lo p env own)
      (sym_step_op_own p env own name ss) (asm_step_op o2pc name cs)) /\
  (sh = ShapeO2 /\ allow_own ==>
     !w i. sym_table_dest p env w = SOME i ==> FLOOKUP o2pc (w2n w) = SOME i) ==>
  !n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'
Proof
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `asm_sym_rel_own_at sh lo p env own`,
    `srun` |-> `sym_steps_mode_at sh allow_own p env own`,
    `sstep` |-> `\inst ss.
      if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own inst ss
      else if allow_own then sym_step_own p env own inst ss
      else sym_step p env inst ss`] asm_sym_steps_lockstep_from_run) >>
  impl_tac
  >- (simp[sym_steps_mode_at_SUC] >>
      conj_tac
      >- (Cases_on `sh` >> fs[asm_sym_rel_own_at_def] >> metis_tac[asm_sym_rel_own_pc]) >>
      rpt strip_tac >>
      `bridge_result (asm_sym_rel_own_at sh lo p env own)
        (if sh = ShapeO2 /\ allow_own then
           sym_step_own_tbl p env own (EL cs.as_pc p) ss
         else if allow_own then sym_step_own p env own (EL cs.as_pc p) ss
         else sym_step p env (EL cs.as_pc p) ss)
        (asm_step lo o2pc (EL cs.as_pc p) cs)` by
        (irule asm_sym_inst_step_mode_from_interfaces >> simp[EL_MEM] >>
         metis_tac[]) >>
      gvs[]) >>
  simp[]
QED
