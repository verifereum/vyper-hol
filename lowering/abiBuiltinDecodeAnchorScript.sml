Theory abiBuiltinDecodeAnchor
Ancestors
  abiBuiltinDecodeSetup abiBuiltinDecodeHeader abiBuiltinLengthGuard
  abiBuiltinBoundTests decodeAbortDefs exprLoweringProps compileEnv emitHelper
  venomInst list arithmetic relation builtinAbi context abiBuiltinAllocation

(* Split an instruction index confined to a fixed-size emitted segment. *)
fun split_setup_index lo hi =
  let
    val j = ``LENGTH (st:compile_state).cs_current_insts``
    val offsets = List.tabulate (hi-lo, fn n => lo+n)
    val positions = map (fn n => ``i = ^j + ^(numSyntax.term_of_int n)``) offsets
  in
    SUBGOAL_THEN (boolSyntax.list_mk_disj positions) STRIP_ASSUME_TAC
      >- decide_tac
  end;

fun setup_no_writes lo hi =
  strip_tac >>
  qpat_x_assum `writes_between _ _ _ _`
    (qx_choose_then `i` strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
  split_setup_index lo hi >>
  gvs[EL_APPEND_EQN, mk_inst_def, ASCIInumbersTheory.toString_inj];

fun setup_hi_no_writes n =
  strip_tac >>
  qpat_x_assum `writes_between _ _ _ _`
    (qx_choose_then `i` strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
  Cases_on `LENGTH st.cs_current_insts + ^(numSyntax.term_of_int n) <= i`
  >- (qpat_x_assum `~writes_between _ _ _ _` mp_tac >>
      simp_tac std_ss [writes_between_def] >> qexists_tac `i` >> simp[]) >>
  split_setup_index 3 n >>
  gvs[EL_APPEND_EQN, mk_inst_def, ASCIInumbersTheory.toString_inj];

fun setup_guard_steps n =
  if n = 6 then irule relationTheory.RTC_SINGLE
  else
    irule (cj 2 relationTheory.RTC_RULES) >>
    qexists_tac `LENGTH st.cs_current_insts+7` >>
    irule_at Any (cj 2 relationTheory.RTC_RULES) >>
    qexists_tac `LENGTH st.cs_current_insts+4` >>
    irule_at Any relationTheory.RTC_SINGLE;

fun end_anchor n =
  irule (cj 2 anchored_before_rules) >>
  qexists_tac `LENGTH st.cs_current_insts+2` >>
  fs[EL_APPEND_EQN, mk_inst_def, MIN_DEF, LENGTH_APPEND,
     pure_decode_opcode_def, operand_only_opcode_def] >>
  conj_tac
  >- (rpt strip_tac >> gvs[] >> irule (cj 1 anchored_before_rules)
      >- (qexistsl_tac
           [`LENGTH st.cs_current_insts+^(numSyntax.term_of_int n)`,
            `LENGTH st.cs_current_insts+^(numSyntax.term_of_int n)`] >>
          simp[relationTheory.RTC_REFL, EL_APPEND_EQN, MIN_DEF, MAX_DEF] >>
          setup_no_writes 2 n)
      >- (qexistsl_tac [`LENGTH st.cs_current_insts+^(numSyntax.term_of_int (n-2))`,
                        `LENGTH st.cs_current_insts+3`] >>
          simp[EL_APPEND_EQN, mk_inst_def, MIN_DEF, MAX_DEF] >>
          conj_tac >- setup_no_writes 2 3 >>
          setup_guard_steps n >>
          simp[pure_dda_step_def, writes_between_def, EL_APPEND_EQN, mk_inst_def,
               pure_decode_opcode_def, operand_only_opcode_def] >>
          if n = 6 then gen_tac >> decide_tac
          else
            conj_tac >- (gen_tac >> decide_tac) >>
            conj_tac
            >- (qx_gen_tac `i` >>
                Cases_on `i <= LENGTH st.cs_current_insts + 4` >> simp[] >>
                Cases_on `i < LENGTH st.cs_current_insts + 7` >> simp[] >>
                split_setup_index 5 7 >>
                gvs[ASCIInumbersTheory.toString_inj]) >>
            gen_tac >> decide_tac))
  >- setup_hi_no_writes n;

Theorem abi_builtin_decode_setup_anchors_end:
  abi_builtin_decode_setup data min_size max_size outsz st =
    ((out,Var src,Var hi),ready) /\
  insts = ready.cs_current_insts ++ rest /\
  MEM (Var src) (EL (LENGTH ready.cs_current_insts) insts).inst_operands /\
  LENGTH ready.cs_current_insts <= p /\
  ~writes_between insts hi (LENGTH ready.cs_current_insts) p ==>
  anchored_before insts (LENGTH ready.cs_current_insts) p hi
Proof
  Cases_on `min_size = max_size` >>
  simp[abi_builtin_decode_setup_def, abi_builtin_decode_header_def,
    abi_builtin_length_guard_def, abi_builtin_interval_guard_def,
    abi_builtin_eq_guard_def, abi_builtin_bound_test_def, compile_alloc_buffer_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_op_def, emit_void_def,
    fresh_var_def, fresh_id_def, emit_def, LET_THM] >>
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND]
  >- end_anchor 6
  >- (irule (cj 2 anchored_before_rules) >>
      qexists_tac `LENGTH st.cs_current_insts+2` >>
      fs[EL_APPEND_EQN, mk_inst_def, MIN_DEF, LENGTH_APPEND,
         pure_decode_opcode_def, operand_only_opcode_def] >>
      conj_tac
      >- (rpt strip_tac >> gvs[] >> irule (cj 1 anchored_before_rules)
          >- (qexistsl_tac [`LENGTH st.cs_current_insts+10`,
                             `LENGTH st.cs_current_insts+10`] >>
              simp[relationTheory.RTC_REFL, EL_APPEND_EQN, MIN_DEF, MAX_DEF] >>
              setup_no_writes 2 10)
          >- (qexistsl_tac [`LENGTH st.cs_current_insts+8`,
                             `LENGTH st.cs_current_insts+3`] >>
              simp[EL_APPEND_EQN, mk_inst_def, MIN_DEF, MAX_DEF] >>
              conj_tac >- setup_no_writes 2 3 >>
              setup_guard_steps 10 >>
              simp_tac bool_ss [pure_dda_step_def, writes_between_def] >>
              simp[EL_APPEND_EQN, mk_inst_def, pure_decode_opcode_def, operand_only_opcode_def] >>
              conj_tac >- (gen_tac >> decide_tac) >>
              conj_tac
              >- (qx_gen_tac `i` >>
                  Cases_on `i <= LENGTH st.cs_current_insts + 4` >> simp[] >>
                  Cases_on `i < LENGTH st.cs_current_insts + 7` >> simp[] >>
                  split_setup_index 5 7 >>
                  gvs[ASCIInumbersTheory.toString_inj]) >>
              gen_tac >> decide_tac)) >>
      setup_hi_no_writes 10)
QED
