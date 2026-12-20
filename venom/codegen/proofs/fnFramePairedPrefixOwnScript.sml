(* Paired finite prefixes over arbitrary label maps and symbolic modes. *)
Theory fnFramePairedPrefixOwn
Ancestors
  frameJointTrace blockSimHelpers codegenSymRel asmSplice asmSpliceOwn
  asmSem asmSymSem codegenSymO2Mode list arithmetic

Theorem joint_trace_paired_prefix_own_bounded_at:
  !j.
  joint_trace vs0 ctx q0 evs qs qlast /\ j <= LENGTH evs /\
  R q0 a0 ss0 /\
  (!i a ss. i < j /\ R (EL i (q0::qs)) a ss ==>
    ?n a1 ss1.
      asm_steps lo o2pc prog n a = AsmOK a1 /\
      sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
      R (EL (SUC i) (q0::qs)) a1 ss1 /\ (bounded ==> n <= c)) ==>
  ?n a ss.
    asm_steps lo o2pc prog n a0 = AsmOK a /\
    sym_steps_mode_at sh allow_own prog env own n ss0 = SymOK ss /\
    R (EL j (q0::qs)) a ss /\ (bounded ==> n <= SUC j * c)
Proof
  Induct_on `j`
  >- (rpt strip_tac >> qexistsl [`0`, `a0`, `ss0`] >>
      simp[asm_steps_def]) >>
  rpt strip_tac >>
  `?n a ss.
      asm_steps lo o2pc prog n a0 = AsmOK a /\
      sym_steps_mode_at sh allow_own prog env own n ss0 = SymOK ss /\
      R (EL j (q0::qs)) a ss /\ (bounded ==> n <= SUC j * c)` by
    (first_x_assum irule >> simp[]) >>
  rename1 `asm_steps lo o2pc prog prefix_n a0 = AsmOK a` >>
  qpat_x_assum `!i a ss. _` (qspecl_then [`j`, `a`, `ss`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `asm_steps lo o2pc prog step_n a = AsmOK a1` >>
  qexistsl [`prefix_n + step_n`, `a1`, `ss1`] >>
  simp[] >>
  conj_tac
  >- (irule asm_steps_compose_ok >> qexists `a` >> simp[]) >>
  conj_tac
  >- (irule sym_steps_mode_at_compose >> qexists `ss` >> simp[]) >>
  strip_tac >>
  `prefix_n <= c * SUC j /\ step_n <= c` by fs[] >>
  qpat_assum `prefix_n <= c * SUC j` (fn prefix =>
    qpat_assum `step_n <= c` (fn step =>
      mp_tac (MATCH_MP LESS_EQ_LESS_EQ_MONO (CONJ prefix step)))) >>
  pure_rewrite_tac [Q.SPECL [`c`, `SUC j`] MULT_SUC,
                    Q.SPECL [`c`, `c * SUC j`] ADD_COMM] >>
  simp[]
QED

Theorem joint_trace_paired_prefix_own_bounded:
  !j.
  joint_trace vs0 ctx q0 evs qs qlast /\ j <= LENGTH evs /\
  R q0 a0 ss0 /\
  (!i a ss. i < j /\ R (EL i (q0::qs)) a ss ==>
    ?n a1 ss1.
      asm_steps lo (build_offset_to_pc prog) prog n a = AsmOK a1 /\
      sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
      R (EL (SUC i) (q0::qs)) a1 ss1 /\ (bounded ==> n <= c)) ==>
  ?n a ss.
    asm_steps lo (build_offset_to_pc prog) prog n a0 = AsmOK a /\
    sym_steps_mode allow_own prog env own n ss0 = SymOK ss /\
    R (EL j (q0::qs)) a ss /\ (bounded ==> n <= SUC j * c)
Proof
  ACCEPT_TAC (SIMP_RULE bool_ss [sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
      joint_trace_paired_prefix_own_bounded_at))
QED

Theorem joint_trace_paired_prefix_own:
  !j.
  joint_trace vs0 ctx q0 evs qs qlast /\ j <= LENGTH evs /\
  R q0 a0 ss0 /\
  (!i a ss. i < j /\ R (EL i (q0::qs)) a ss ==>
    ?n a1 ss1.
      asm_steps lo (build_offset_to_pc prog) prog n a = AsmOK a1 /\
      sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
      R (EL (SUC i) (q0::qs)) a1 ss1) ==>
  ?n a ss.
    asm_steps lo (build_offset_to_pc prog) prog n a0 = AsmOK a /\
    sym_steps_mode allow_own prog env own n ss0 = SymOK ss /\
    R (EL j (q0::qs)) a ss
Proof
  ACCEPT_TAC (SIMP_RULE bool_ss []
    (Q.INST [`bounded` |-> `F`, `c` |-> `0`]
      joint_trace_paired_prefix_own_bounded))
QED
