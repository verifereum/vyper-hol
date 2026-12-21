(* Aggregated arithmetic effects, consumed by ordinary successor coverage. *)
Theory lowerDloadSafetyArithmeticCoverage
Ancestors
  lowerDloadArithmeticPointEffect
  lowerDloadSafetyScalarEffects lowerDloadSafetyAffineEffects lowerDloadSafetyShiftEffects
  lowerDloadSafetyOrdinaryCoverage lowerDloadOracleCallAssembly
  lowerDloadSafetyAssemblyPremises lowerDloadSafetyAmbient
  lowerDloadSafetyRelation lowerDloadSafetyKernel ptrDiscipline
  venomExecSemantics finite_map pred_set list

Theorem ld_sync_arithmetic_effect:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\ ptr_discipline F lo C vs0 /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  MEM inst.inst_opcode
    [MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD; SLT; SGT;
     ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET;
     ADD; SUB; SHL; SHR; SAR] /\
  step_inst fuel C' inst t = OK ts ==>
  ?ss H'. step_inst fuel C inst s = OK ss /\
    ld_vars P A (f with <|lf_src := ss; lf_tgt := ts; lf_H := H';
      lf_tv := (step_taint inst s ss tn).t_var|>) /\
    ld_memory lo A (step_taint inst s ss tn) ss ts /\
    ld_nonghost (step_taint inst s ss tn) ss ts /\
    step_prov (MAP (OPTION_MAP (ld_erase A)) f.lf_Q) (ld_erase A o_f f.lf_H)
      inst ss = ld_erase A o_f H' /\
    (!a. a IN FRANGE H' ==> a IN FDOM A) /\
    ss.vs_allocas = s.vs_allocas /\ ts.vs_allocas = t.vs_allocas /\
    ss.vs_alloca_next = s.vs_alloca_next /\ ts.vs_alloca_next = t.vs_alloca_next /\
    ss.vs_current_bb = s.vs_current_bb /\ ts.vs_current_bb = t.vs_current_bb /\
    ss.vs_prev_bb = s.vs_prev_bb /\ ts.vs_prev_bb = t.vs_prev_bb
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ld_sync_taint_ok >> strip_tac >>
  drule_all ld_sync_arithmetic_effect_at >> simp[]
QED
