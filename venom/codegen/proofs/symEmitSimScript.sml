(* Symbolic emitted-opcode boundaries. *)
Theory symEmitSim
Ancestors asmSymOwnCode[qualified,ignore_grammar]
  symInstKinds symPostfixSim symShuffleSim codegenSymRel asmSymSem asmSem
  strongPrefixSim asmSplice contextCodegenRel codegenRel finite_map list
  fnBlockBodyHelpers asmSymOwnCode asmSpliceOwn
  symEmitNamedDispatch symEmitCodesizeOwn symEmitDataReplay symEmitFixedBlockSuffix
  symEmitCodecopyDecode o2UnitShapeDefs djmpStepFacts codegenSymO2Rel codegenSymO2Mode asmSymTableProps

(* Reuse the bridge's closed structural relation as syntax, not a new definition. *)
val emit_bridge_core_tm = let
  val (params, body) = strip_forall (concl asmSymBridgeTheory.asm_sym_rel_core_pc)
  val core = fst (dest_imp body)
  fun named n = case List.filter (fn v => fst (dest_var v) = n) (free_vars core) of
      [v] => v | _ => raise Fail ("missing unique bridge parameter " ^ n)
  val args = case params of
      [lo, code_ok] => [lo, code_ok, named "cs", named "ss"]
    | _ => raise Fail "unexpected bridge core quantifiers"
  val tm = list_mk_abs (args, core)
  val _ = if null (free_vars tm) andalso
      aconv (rhs (concl (DEPTH_CONV BETA_CONV (list_mk_comb (tm, args))))) core
    then () else raise Fail "invalid bridge core abstraction"
in tm end;
val _ = Parse.temp_overload_on ("bridge_core", emit_bridge_core_tm);

Theorem sval_val_map:
  !ws. OPT_MMAP sval_val (MAP Val ws) = SOME ws
Proof
  Induct >> simp[sval_val_def]
QED

Theorem mem_labels_clear_disjoint:
  (!b. b IN FDOM labs ==> ~P b) ==>
  mem_labels_clear labs P = labs
Proof
  simp[mem_labels_clear_def, fmap_eq_flookup, FLOOKUP_DRESTRICT] >>
  metis_tac[FLOOKUP_DEF]
QED

Theorem sym_step_concrete_words:
  ss.sym_stack = MAP Val args ++ tail /\
  LENGTH args = asm_op_arity name /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
       ~asm_op_mem_reads name args b /\ ~asm_op_mem_writes name args b) /\
  asm_step_op FEMPTY name (ss.sym_base with as_stack := args) = AsmOK cs ==>
  sym_step_concrete name ss = SymOK
    (ss with <| sym_base := cs with as_stack := [];
                sym_stack := MAP Val cs.as_stack ++ tail |>)
Proof
  strip_tac >>
  `mem_labels_clear ss.sym_mem_labels (asm_op_mem_writes name args) =
   ss.sym_mem_labels` by
    (irule mem_labels_clear_disjoint >> simp[]) >>
  `~mem_labels_hit ss.sym_mem_labels (asm_op_mem_reads name args)` by
    (simp[mem_labels_hit_def] >> metis_tac[]) >>
  qpat_x_assum `LENGTH args = _` (assume_tac o SYM) >>
  simp[sym_step_concrete_def, TAKE_APPEND1, DROP_APPEND,
       TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG,
       sval_val_map, sym_lift_def, sym_state_component_equality]
QED

Theorem sym_step_op_plain_mode:
  !allow_own own.
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "ADD"; "MSTORE";
             "MLOAD"; "CODECOPY"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE ==>
  (if allow_own then sym_step_op_own p env own name ss
   else sym_step_op p env name ss) = sym_step_concrete name ss
Proof
  rpt gen_tac >> Cases_on `allow_own` >>
  simp[asmSymOwnCodeTheory.sym_step_op_own_def, sym_step_op_def]
QED

Theorem sym_step_op_plain:
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "ADD"; "MSTORE";
             "MLOAD"; "CODECOPY"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE ==>
  sym_step_op p env name ss = sym_step_concrete name ss
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_step_op_plain_mode) >> simp[]
QED

Theorem sym_step_add_data_left_mode:
  !allow_own own.
  ss.sym_stack = Lab l d :: Val w :: tail /\
  sym_data_label p env l ==>
  (if allow_own then sym_step_own p env own (AsmOp "ADD") ss
   else sym_step p env (AsmOp "ADD") ss) = SymOK
    (ss with <| sym_base := asm_next ss.sym_base;
                sym_stack := Lab l (d + w2n w) :: tail |>)
Proof
  rpt gen_tac >> Cases_on `allow_own` >>
  simp[asmSymOwnCodeTheory.sym_step_own_def,
       asmSymOwnCodeTheory.sym_step_op_own_def,
       sym_step_def, sym_step_op_def, sym_add_def,
       sym_push_lab_def, sym_set_stack_def]
QED

Theorem sym_step_add_data_left:
  ss.sym_stack = Lab l d :: Val w :: tail /\
  sym_data_label p env l ==>
  sym_step p env (AsmOp "ADD") ss = SymOK
    (ss with <| sym_base := asm_next ss.sym_base;
                sym_stack := Lab l (d + w2n w) :: tail |>)
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_step_add_data_left_mode) >> simp[]
QED

Theorem sym_step_add_data_right_mode:
  !allow_own own.
  ss.sym_stack = Val w :: Lab l d :: tail /\
  sym_data_label p env l ==>
  (if allow_own then sym_step_own p env own (AsmOp "ADD") ss
   else sym_step p env (AsmOp "ADD") ss) = SymOK
    (ss with <| sym_base := asm_next ss.sym_base;
                sym_stack := Lab l (d + w2n w) :: tail |>)
Proof
  rpt gen_tac >> Cases_on `allow_own` >>
  simp[asmSymOwnCodeTheory.sym_step_own_def,
       asmSymOwnCodeTheory.sym_step_op_own_def,
       sym_step_def, sym_step_op_def, sym_add_def,
       sym_push_lab_def, sym_set_stack_def]
QED

Theorem sym_step_add_data_right:
  ss.sym_stack = Val w :: Lab l d :: tail /\
  sym_data_label p env l ==>
  sym_step p env (AsmOp "ADD") ss = SymOK
    (ss with <| sym_base := asm_next ss.sym_base;
                sym_stack := Lab l (d + w2n w) :: tail |>)
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_step_add_data_right_mode) >> simp[]
QED
Theorem sym_step_add_words_mode:
  !allow_own own.
  ss.sym_stack = Val a :: Val b :: tail ==>
  (if allow_own then sym_step_op_own p env own "ADD" ss
   else sym_step_op p env "ADD" ss) = sym_step_concrete "ADD" ss
Proof
  rpt gen_tac >> Cases_on `allow_own` >>
  simp[asmSymOwnCodeTheory.sym_step_op_own_def, sym_step_op_def, sym_add_def]
QED

Theorem sym_step_add_words:
  ss.sym_stack = Val a :: Val b :: tail ==>
  sym_step_op p env "ADD" ss = sym_step_concrete "ADD" ss
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_step_add_words_mode) >> simp[]
QED

Theorem sym_step_mstore_words_mode:
  !allow_own own.
  ss.sym_stack = Val a :: Val b :: tail ==>
  (if allow_own then sym_step_op_own p env own "MSTORE" ss
   else sym_step_op p env "MSTORE" ss) = sym_step_concrete "MSTORE" ss
Proof
  rpt gen_tac >> Cases_on `allow_own` >>
  simp[asmSymOwnCodeTheory.sym_step_op_own_def, sym_step_op_def, sym_mstore_def]
QED

Theorem sym_step_mstore_words:
  ss.sym_stack = Val a :: Val b :: tail ==>
  sym_step_op p env "MSTORE" ss = sym_step_concrete "MSTORE" ss
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_step_mstore_words_mode) >> simp[]
QED

Theorem sym_step_mload_word_mode:
  !allow_own own.
  ss.sym_stack = Val off :: tail /\
  w2n off NOTIN FDOM ss.sym_mem_labels ==>
  (if allow_own then sym_step_op_own p env own "MLOAD" ss
   else sym_step_op p env "MLOAD" ss) = sym_step_concrete "MLOAD" ss
Proof
  rpt gen_tac >> Cases_on `allow_own` >>
  simp[asmSymOwnCodeTheory.sym_step_op_own_def, sym_step_op_def,
       sym_mload_def, mem_label_at_def, FLOOKUP_DEF]
QED

Theorem sym_step_mload_word:
  ss.sym_stack = Val off :: tail /\
  w2n off NOTIN FDOM ss.sym_mem_labels ==>
  sym_step_op p env "MLOAD" ss = sym_step_concrete "MLOAD" ss
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_step_mload_word_mode) >> simp[]
QED

Theorem sym_step_codecopy_data_mode:
  !allow_own own.
  ss.sym_stack = Val dst :: Lab l d :: Val sz :: tail /\
  sym_data_label p env l /\ sym_delta_ok d /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
       ~in_mem_range (w2n dst) (w2n sz) b) /\
  asm_copy_to_mem (DROP d (env ' l))
    (ss.sym_base with as_stack := [dst; 0w; sz]) = AsmOK cs ==>
  (if allow_own then sym_step_own p env own (AsmOp "CODECOPY") ss
   else sym_step p env (AsmOp "CODECOPY") ss) = SymOK
    (ss with <| sym_base := cs with as_stack := [];
                sym_stack := MAP Val cs.as_stack ++ tail |>)
Proof
  rpt gen_tac >> strip_tac >>
  `mem_labels_clear ss.sym_mem_labels (in_mem_range (w2n dst) (w2n sz)) =
   ss.sym_mem_labels` by (irule mem_labels_clear_disjoint >> simp[]) >>
  Cases_on `allow_own` >>
  simp[asmSymOwnCodeTheory.sym_step_own_def,
       asmSymOwnCodeTheory.sym_step_op_own_def,
       asmSymOwnCodeTheory.sym_codecopy_own_def,
       sym_step_def, sym_step_op_def, sym_codecopy_def, sym_lift_def,
       sym_state_component_equality]
QED

Theorem sym_step_codecopy_data:
  ss.sym_stack = Val dst :: Lab l d :: Val sz :: tail /\
  sym_data_label p env l /\ sym_delta_ok d /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
       ~in_mem_range (w2n dst) (w2n sz) b) /\
  asm_copy_to_mem (DROP d (env ' l))
    (ss.sym_base with as_stack := [dst; 0w; sz]) = AsmOK cs ==>
  sym_step p env (AsmOp "CODECOPY") ss = SymOK
    (ss with <| sym_base := cs with as_stack := [];
                sym_stack := MAP Val cs.as_stack ++ tail |>)
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_step_codecopy_data_mode) >> simp[]
QED

Theorem sym_steps_single_emit:
  asm_block_at p ss.sym_base.as_pc [inst] /\
  sym_step p env inst ss = SymOK ss' ==>
  sym_steps p env 1 ss = SymOK ss'
Proof
  simp[asm_block_at_def, asmSpliceTheory.sym_steps_def] >> rpt strip_tac >>
  simp[asmSpliceTheory.sym_steps_compute]
QED

Theorem sym_assert_success_run_mode:
  !allow_own own.
  ss.sym_stack = Val w :: tail /\ w <> 0w /\
  asm_block_at p ss.sym_base.as_pc
    [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"] ==>
  sym_steps_mode allow_own p env own 3 ss = SymOK
    (ss with <| sym_base := (ss.sym_base with <| as_stack := [];
                              as_pc := ss.sym_base.as_pc + 3 |>);
                sym_stack := tail |>)
Proof
  rpt gen_tac >> strip_tac >> irule sym_steps_mode_ok >>
  qpat_x_assum `asm_block_at _ _ _` mp_tac >>
  simp[asm_block_at_def] >> strip_tac >>
  qpat_x_assum `!j. _` (fn th =>
    map_every (fn n => qspec_then n mp_tac th) [`0`, `1`, `2`]) >>
  simp[] >> rpt strip_tac >>
  drule asmSpliceTheory.sym_step_iszero_val >> strip_tac >>
  simp[asmSpliceTheory.sym_steps_compute,
       asmSpliceTheory.sym_step_iszero_val,
       asmSpliceTheory.sym_step_push_label,
       asm_next_def] >>
  simp[sym_step_def, sym_step_op_def, sym_jumpi_def, sym_set_stack_def,
       asm_next_def, sym_state_component_equality, asm_state_component_equality]
QED

Theorem sym_assert_success_run:
  ss.sym_stack = Val w :: tail /\ w <> 0w /\
  asm_block_at p ss.sym_base.as_pc
    [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"] ==>
  sym_steps p env 3 ss = SymOK
    (ss with <| sym_base := (ss.sym_base with <| as_stack := [];
                              as_pc := ss.sym_base.as_pc + 3 |>);
                sym_stack := tail |>)
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_assert_success_run_mode) >>
  simp[sym_steps_mode_def]
QED

Theorem sym_assert_unreachable_success_run_mode:
  !allow_own own.
  ss.sym_stack = Val w :: tail /\ w <> 0w /\
  asm_block_at p ss.sym_base.as_pc
    [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] /\
  INDEX_OF (AsmLabel lbl) p = SOME (ss.sym_base.as_pc + 3) ==>
  sym_steps_mode allow_own p env own 3 ss = SymOK
    (ss with <| sym_base := (ss.sym_base with <| as_stack := [];
                              as_pc := ss.sym_base.as_pc + 4 |>);
                sym_stack := tail |>)
Proof
  rpt gen_tac >> strip_tac >> irule sym_steps_mode_ok >>
  qpat_x_assum `asm_block_at _ _ _` mp_tac >>
  simp[asm_block_at_def] >> strip_tac >>
  qpat_x_assum `!j. _` (fn th =>
    map_every (fn n => qspec_then n mp_tac th) [`0`, `1`, `3`]) >>
  simp[] >> rpt strip_tac >>
  simp[asmSpliceTheory.sym_steps_compute,
       asmSpliceTheory.sym_step_push_label, asm_next_def] >>
  simp[sym_step_def, sym_step_op_def, sym_jumpi_def, sym_jump_dest_def,
       sym_set_stack_def, sym_lift_def, asm_step_def, asm_next_def,
       sym_state_component_equality, asm_state_component_equality]
QED

Theorem sym_assert_unreachable_success_run:
  ss.sym_stack = Val w :: tail /\ w <> 0w /\
  asm_block_at p ss.sym_base.as_pc
    [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] /\
  INDEX_OF (AsmLabel lbl) p = SOME (ss.sym_base.as_pc + 3) ==>
  sym_steps p env 3 ss = SymOK
    (ss with <| sym_base := (ss.sym_base with <| as_stack := [];
                              as_pc := ss.sym_base.as_pc + 4 |>);
                sym_stack := tail |>)
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_assert_unreachable_success_run_mode) >>
  simp[sym_steps_mode_def]
QED

Theorem sym_emit_kinds_replace:
  sym_kinds_ok cplan fn ret srest ps ss /\
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  qs.ps_spilled = ps.ps_spilled /\
  ss'.sym_stack = top ++ srest /\
  LIST_REL (op_kind_ok fn ret) (REVERSE qs.ps_stack) top ==>
  sym_kinds_ok cplan fn ret srest qs ss'
Proof
  simp[sym_kinds_ok_def] >> metis_tac[]
QED

Theorem sym_initial_fmp_run_mode:
  !allow_own own.
  asm_block_at p ss.sym_base.as_pc [AsmPush (encode_num_bytes initial_fmp)] ==>
  sym_steps_mode allow_own p env own 1 ss = SymOK
    (ss with <| sym_base := asm_next (ss.sym_base with as_stack := []);
                sym_stack := Val (n2w initial_fmp) :: ss.sym_stack |>)
Proof
  rpt gen_tac >> strip_tac >> irule sym_steps_mode_ok >>
  `word_of_bytes F (0w:bytes32) (REVERSE (encode_num_bytes initial_fmp)) = n2w initial_fmp` by
    (rewrite_tac[GSYM byteTheory.word_of_bytes_le_def] >>
     mp_tac (INST [``bs:word8 list`` |-> ``REVERSE (encode_num_bytes initial_fmp)``]
       (INST_TYPE [alpha |-> ``:256``]
         cv_stdTheory.word_of_bytes_le_eq_num_of_bytes)) >>
     simp[fcpLib.INDEX_CONV ``dimindex(:256)``,
          asmToBytecodeProofsTheory.num_of_bytes_encode_roundtrip,
          dividesTheory.divides_def] >>
     qexists_tac `32` >> simp[]) >>
  irule sym_steps_single_emit >>
  qexists `AsmPush (encode_num_bytes initial_fmp)` >>
  simp[sym_step_push_bytes]
QED

Theorem sym_initial_fmp_run:
  asm_block_at p ss.sym_base.as_pc [AsmPush (encode_num_bytes initial_fmp)] ==>
  sym_steps p env 1 ss = SymOK
    (ss with <| sym_base := asm_next (ss.sym_base with as_stack := []);
                sym_stack := Val (n2w initial_fmp) :: ss.sym_stack |>)
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_initial_fmp_run_mode) >>
  simp[sym_steps_mode_def]
QED

Theorem sym_add_word_step_mode:
  !allow_own own.
  ss.sym_stack = Val a :: Val b :: tail ==>
  (if allow_own then sym_step_own p env own (AsmOp "ADD") ss
   else sym_step p env (AsmOp "ADD") ss) = SymOK
    (ss with <| sym_base := asm_next (ss.sym_base with as_stack := []);
                sym_stack := Val (a + b) :: tail |>)
Proof
  rpt gen_tac >> strip_tac >>
  simp[asmSymOwnCodeTheory.sym_step_own_def,
       asmSymOwnCodeTheory.sym_step_op_own_def, sym_step_def] >>
  simp[sym_step_op_def, sym_add_def] >>
  `asm_op_arity "ADD" = 2` by EVAL_TAC >>
  simp[sym_step_concrete_def, sval_val_def] >>
  simp[asm_op_mem_reads_def, asm_op_mem_writes_def, log_table_def] >>
  simp[mem_labels_hit_def, mem_labels_clear_def,
       GSYM pred_setTheory.UNIV_DEF, finite_mapTheory.DRESTRICT_UNIV] >>
  simp[asm_step_op_def, asm_step_arith_def, asm_binop_def, sym_lift_def,
       asm_next_def] >>
  simp[sym_state_component_equality, asm_state_component_equality]
QED

Theorem sym_add_word_step:
  ss.sym_stack = Val a :: Val b :: tail ==>
  sym_step p env (AsmOp "ADD") ss = SymOK
    (ss with <| sym_base := asm_next (ss.sym_base with as_stack := []);
                sym_stack := Val (a + b) :: tail |>)
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_add_word_step_mode) >> simp[]
QED

Theorem sym_bump_success_run_mode:
  !allow_own own.
  ss.sym_stack = Val delta :: Val fmp :: tail /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] ==>
  sym_steps_mode allow_own p env own 2 ss = SymOK
    (ss with <| sym_base := ss.sym_base with <| as_stack := [];
                              as_pc := ss.sym_base.as_pc + 2 |>;
                sym_stack := Val (fmp + delta) :: Val fmp :: tail |>)
Proof
  rpt gen_tac >> strip_tac >> irule sym_steps_mode_ok >>
  qpat_x_assum `asm_block_at _ _ _` mp_tac >>
  simp[asm_block_at_def] >> strip_tac >>
  qpat_x_assum `!j. _` (fn th =>
    map_every (fn n => qspec_then n mp_tac th) [`0`, `1`]) >>
  simp[] >> rpt strip_tac >>
  simp[asmSpliceTheory.sym_steps_compute, Once sym_step_def,
       Once sym_step_op_def, dup_table_def, sym_dup_def, sym_set_stack_def,
       asm_next_def] >>
  qmatch_goalsub_abbrev_tac `sym_step p env (AsmOp "ADD") mid` >>
  `mid.sym_stack = Val fmp :: Val delta :: Val fmp :: tail`
    by simp[Abbr `mid`] >>
  drule sym_add_word_step >>
  simp[Abbr `mid`, asm_next_def,
       sym_state_component_equality, asm_state_component_equality]
QED

Theorem sym_bump_success_run:
  ss.sym_stack = Val delta :: Val fmp :: tail /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] ==>
  sym_steps p env 2 ss = SymOK
    (ss with <| sym_base := ss.sym_base with <| as_stack := [];
                              as_pc := ss.sym_base.as_pc + 2 |>;
                sym_stack := Val (fmp + delta) :: Val fmp :: tail |>)
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_bump_success_run_mode) >>
  simp[sym_steps_mode_def]
QED

Theorem sym_mstore_word_step_mode:
  !allow_own own.
  ss.sym_stack = Val off :: Val value :: tail /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
       ~in_mem_range (w2n off) 32 b) ==>
  (if allow_own then sym_step_own p env own (AsmOp "MSTORE") ss
   else sym_step p env (AsmOp "MSTORE") ss) = SymOK
    (ss with <| sym_base := ss.sym_base with <| as_stack := [];
                  as_memory := mem_write32 (w2n off) value ss.sym_base.as_memory;
                  as_pc := ss.sym_base.as_pc + 1 |>;
                sym_stack := tail |> )
Proof
  rpt gen_tac >> strip_tac >>
  `mem_labels_clear ss.sym_mem_labels (in_mem_range (w2n off) 32) =
   ss.sym_mem_labels` by (irule mem_labels_clear_disjoint >> simp[]) >>
  simp[asmSymOwnCodeTheory.sym_step_own_def,
       asmSymOwnCodeTheory.sym_step_op_own_def, sym_step_def] >>
  simp[sym_step_op_def, sym_mstore_def] >>
  `asm_op_arity "MSTORE" = 2` by EVAL_TAC >>
  simp[sym_step_concrete_def, sval_val_def] >>
  simp[asm_op_mem_reads_def, asm_op_mem_writes_def, log_table_def,
       mem_labels_hit_def] >>
  simp[asm_step_op_def, asm_step_arith_def, asm_step_compare_def,
       asm_step_bitwise_def, asm_step_memory_def, asm_mstore_def,
       sym_lift_def, spillSimTheory.mem_write32_def, asm_next_def] >>
  simp[sym_state_component_equality, asm_state_component_equality]
QED

Theorem sym_mstore_word_step:
  ss.sym_stack = Val off :: Val value :: tail /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
       ~in_mem_range (w2n off) 32 b) ==>
  sym_step p env (AsmOp "MSTORE") ss = SymOK
    (ss with <| sym_base := ss.sym_base with <| as_stack := [];
                  as_memory := mem_write32 (w2n off) value ss.sym_base.as_memory;
                  as_pc := ss.sym_base.as_pc + 1 |>;
                sym_stack := tail |> )
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_mstore_word_step_mode) >> simp[]
QED

Theorem sym_istore_success_run_mode:
  !allow_own own.
  ss.sym_stack = Val value :: Val off :: tail /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
       ~in_mem_range (w2n off) 32 b) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] ==>
  sym_steps_mode allow_own p env own 2 ss = SymOK
    (ss with <| sym_base := ss.sym_base with <| as_stack := [];
                  as_memory := mem_write32 (w2n off) value ss.sym_base.as_memory;
                  as_pc := ss.sym_base.as_pc + 2 |>;
                sym_stack := tail |> )
Proof
  rpt gen_tac >> strip_tac >> irule sym_steps_mode_ok >>
  qpat_x_assum `asm_block_at _ _ _` mp_tac >>
  simp[asm_block_at_def] >> strip_tac >>
  qpat_x_assum `!j. _` (fn th =>
    map_every (fn n => qspec_then n mp_tac th) [`0`, `1`]) >>
  simp[] >> rpt strip_tac >>
  simp[asmSpliceTheory.sym_steps_compute, Once sym_step_def,
       Once sym_step_op_def, dup_table_def, swap_table_def, sym_swap_def,
       sym_set_stack_def, asm_next_def, LUPDATE_compute] >>
  qmatch_goalsub_abbrev_tac `sym_step p env (AsmOp "MSTORE") mid` >>
  `mid.sym_stack = Val off :: Val value :: tail` by simp[Abbr `mid`] >>
  drule sym_mstore_word_step >>
  simp[Abbr `mid`, asm_next_def,
       sym_state_component_equality, asm_state_component_equality]
QED

Theorem sym_istore_success_run:
  ss.sym_stack = Val value :: Val off :: tail /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
       ~in_mem_range (w2n off) 32 b) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] ==>
  sym_steps p env 2 ss = SymOK
    (ss with <| sym_base := ss.sym_base with <| as_stack := [];
                  as_memory := mem_write32 (w2n off) value ss.sym_base.as_memory;
                  as_pc := ss.sym_base.as_pc + 2 |>;
                sym_stack := tail |> )
Proof
  mp_tac (Q.SPECL [`F`, `[]`] sym_istore_success_run_mode) >>
  simp[sym_steps_mode_def]
QED

Theorem label_flow_inst_not_codesize:
  label_flow_ok ctx /\ MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) ==>
  inst.inst_opcode <> CODESIZE
Proof
  metis_tac[label_flow_ok_def]
QED

Theorem ordinary_source_input_numeric_kind_mode:
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  MEM op inst.inst_operands /\ ~is_label_operand op /\
  ~MEM inst.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET; CODECOPY] ==>
  (op_kind_ok fn ret op sv <=> ?w. sv = Val w)
Proof
  simp[MEM] >> strip_tac >> irule op_kind_ok_numeric >> simp[] >>
  `label_flow_own_ok ctx` by
    (Cases_on `allow_own` >> gvs[] >>
     metis_tac[codegenSymOwnRelTheory.label_flow_ok_imp_label_flow_own_ok]) >>
  metis_tac[frameViewFactsTheory.ordinary_operand_not_retpc,
            SIMP_RULE (srw_ss()) []
              (Q.INST [`sh` |-> `ShapeO1`] ordinary_input_not_code_end_own)]
QED

Theorem ordinary_source_input_numeric_kind:
  opaque_use_ok fn /\ label_flow_ok ctx /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  MEM op inst.inst_operands /\ ~is_label_operand op /\
  ~MEM inst.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET; CODECOPY] ==>
  (op_kind_ok fn ret op sv <=> ?w. sv = Val w)
Proof
  mp_tac (Q.INST [`allow_own` |-> `F`] ordinary_source_input_numeric_kind_mode) >>
  simp[]
QED

Triviality ordinary_source_input_numeric_kind_mode_at:
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else label_flow_ok ctx) /\
  (allow_own \/ sh = ShapeO1) /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  (inst.inst_opcode = ADD ==>
    LENGTH inst.inst_operands = 2 /\ ~ptr_output_inst_at sh fn inst) /\
  MEM op inst.inst_operands /\ ~is_label_operand op /\
  ~MEM inst.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET; CODECOPY] ==>
  (op_kind_ok_at sh fn ret op sv <=> ?w. sv = Val w)
Proof
  Cases_on `sh`
  >- (simp[] >> strip_tac >>
      mp_tac (Q.INST [`allow_own` |-> `allow_own`, `ctx` |-> `ctx`,
        `fn` |-> `fn`, `inst` |-> `inst`, `op` |-> `op`,
        `ret` |-> `ret`, `sv` |-> `sv`] ordinary_source_input_numeric_kind_mode) >>
      simp[]) >>
  simp[MEM] >> strip_tac >> gvs[] >> irule op_kind_ok_numeric_at >> simp[] >>
  gen_tac >> strip_tac >> gvs[] >> conj_tac
  >- metis_tac[frameViewFactsTheory.ordinary_operand_not_retpc] >>
  mp_tac (Q.INST [`sh` |-> `ShapeO2`, `ctx` |-> `ctx`, `fn` |-> `fn`,
    `inst` |-> `inst`, `x` |-> `x`] ordinary_input_not_code_end_own) >>
  simp[] >> strip_tac >> gvs[] >>
  metis_tac[ptr_output_inst_at_add_base]
QED

Theorem sval_conc_numeric_list:
  !svs ws. LIST_REL (\sv w. sval_conc lo sv = SOME w) svs ws /\
    EVERY (\sv. ?w. sv = Val w) svs ==> svs = MAP Val ws
Proof
  Induct >> Cases_on `ws` >> simp[] >>
  rpt strip_tac >> gvs[asmSymBridgeTheory.sval_conc_def]
QED

Theorem numeric_operand_kinds_list:
  !ops svs. LIST_REL (kind : operand -> sval -> bool) ops svs /\
    EVERY (\op. !sv. kind op sv ==> ?w. sv = Val w) ops ==>
    EVERY (\sv. ?w. sv = Val w) svs
Proof
  Induct >> Cases_on `svs` >> simp[] >> metis_tac[]
QED

Theorem asm_sym_numeric_take_core:
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE k ss.sym_stack) ==>
  TAKE k ss.sym_stack = MAP Val (TAKE k cs.as_stack)
Proof
  strip_tac >> irule sval_conc_numeric_list >> simp[] >>
  qexists `slo` >> metis_tac[rich_listTheory.EVERY2_TAKE]
QED

Theorem asm_sym_numeric_take:
  asm_sym_rel p env cs ss /\
  EVERY (\sv. ?w. sv = Val w) (TAKE k ss.sym_stack) ==>
  TAKE k ss.sym_stack = MAP Val (TAKE k cs.as_stack)
Proof
  metis_tac[asm_sym_numeric_take_core, asmSymBridgeTheory.asm_sym_rel_def]
QED

Theorem asm_sym_step_success_from_safe:
  asm_static_wf p /\ asm_sym_rel p env cs ss /\ cs.as_pc < LENGTH p /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (EL cs.as_pc p) cs = AsmOK cs' /\
  (!msg. sym_step p env (EL cs.as_pc p) ss <> SymBad msg) ==>
  ?ss'. sym_step p env (EL cs.as_pc p) ss = SymOK ss' /\
    asm_sym_rel p env cs' ss'
Proof
  strip_tac >> drule_all asmSymBridgeTheory.asm_sym_step >>
  Cases_on `sym_step p env (EL cs.as_pc p) ss` >>
  gvs[asmSymBridgeTheory.asm_sym_step_rel_def]
QED

Theorem sym_step_concrete_numeric_safe_core:
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  ~mem_labels_hit ss.sym_mem_labels
    (asm_op_mem_reads name (TAKE (asm_op_arity name) cs.as_stack)) /\
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack ==>
  !msg. sym_step_concrete name ss <> SymBad msg
Proof
  strip_tac >> drule_all asm_sym_numeric_take_core >> strip_tac >>
  simp[sym_step_concrete_def, sval_val_map] >>
  Cases_on `asm_step_op FEMPTY name
    (ss.sym_base with as_stack := TAKE (asm_op_arity name) cs.as_stack)` >>
  simp[sym_lift_def]
QED

Theorem sym_step_concrete_numeric_safe:
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  ~mem_labels_hit ss.sym_mem_labels
    (asm_op_mem_reads name (TAKE (asm_op_arity name) cs.as_stack)) /\
  asm_sym_rel p env cs ss ==>
  !msg. sym_step_concrete name ss <> SymBad msg
Proof
  metis_tac[sym_step_concrete_numeric_safe_core,
            asmSymBridgeTheory.asm_sym_rel_def]
QED

Theorem sym_step_concrete_numeric_shape_core:
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_writes name (TAKE (asm_op_arity name) cs.as_stack) b) /\
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  sym_step_concrete name ss = SymOK ss' ==>
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  ?ws. ss'.sym_stack = MAP Val ws ++ DROP (asm_op_arity name) ss.sym_stack
Proof
  strip_tac >> drule_all asm_sym_numeric_take_core >> strip_tac >>
  `mem_labels_clear ss.sym_mem_labels
      (asm_op_mem_writes name (TAKE (asm_op_arity name) cs.as_stack)) =
    ss.sym_mem_labels` by (irule mem_labels_clear_disjoint >> simp[]) >>
  qpat_x_assum `sym_step_concrete _ _ = _` mp_tac >>
  simp[sym_step_concrete_def, sval_val_map] >>
  Cases_on `mem_labels_hit ss.sym_mem_labels
    (asm_op_mem_reads name (TAKE (asm_op_arity name) cs.as_stack))` >> simp[] >>
  Cases_on `asm_step_op FEMPTY name
    (ss.sym_base with as_stack := TAKE (asm_op_arity name) cs.as_stack)` >>
  simp[sym_lift_def] >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem sym_step_concrete_numeric_shape:
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_writes name (TAKE (asm_op_arity name) cs.as_stack) b) /\
  asm_sym_rel p env cs ss /\ sym_step_concrete name ss = SymOK ss' ==>
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  ?ws. ss'.sym_stack = MAP Val ws ++ DROP (asm_op_arity name) ss.sym_stack
Proof
  metis_tac[sym_step_concrete_numeric_shape_core,
            asmSymBridgeTheory.asm_sym_rel_def]
QED

Theorem sym_single_step_replay_safe_mode_conditional:
  (!cs ss. R cs ss ==> ss.sym_base.as_pc = cs.as_pc) /\
  (!cs ss cs'. R cs ss /\ cs.as_pc < LENGTH p /\
    asm_step lo (build_offset_to_pc p) (EL cs.as_pc p) cs = AsmOK cs' /\
    (!msg. (if allow_own then sym_step_own p env own (EL cs.as_pc p) ss
            else sym_step p env (EL cs.as_pc p) ss) <> SymBad msg) ==>
    ?ss'. (if allow_own then sym_step_own p env own (EL cs.as_pc p) ss
           else sym_step p env (EL cs.as_pc p) ss) = SymOK ss' /\ R cs' ss') /\
  R cs ss /\ asm_block_at p cs.as_pc [inst] /\
  asm_step lo (build_offset_to_pc p) inst cs = AsmOK cs' /\
  (!msg. (if allow_own then sym_step_own p env own inst ss
          else sym_step p env inst ss) <> SymBad msg) ==>
  ?ss'. sym_steps_mode allow_own p env own 1 ss = SymOK ss' /\ R cs' ss'
Proof
  strip_tac >>
  `cs.as_pc < LENGTH p /\ EL cs.as_pc p = inst` by
    (fs[asm_block_at_def] >>
     first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `ss.sym_base.as_pc = cs.as_pc` by metis_tac[] >>
  `?ss'. (if allow_own then sym_step_own p env own inst ss
           else sym_step p env inst ss) = SymOK ss' /\ R cs' ss'` by
    metis_tac[] >>
  qexists `ss'` >> simp[] >>
  `asm_block_at p ss.sym_base.as_pc [inst]` by metis_tac[] >>
  drule sym_steps_mode_single >> simp[]
QED

Theorem sym_single_step_replay_safe:
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  asm_block_at p cs.as_pc [inst] /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p) inst cs = AsmOK cs' /\
  (!msg. sym_step p env inst ss <> SymBad msg) ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss'
Proof
  strip_tac >>
  irule (Q.INST [`allow_own` |-> `F`, `R` |-> `asm_sym_rel p env`,
    `lo` |-> `SND (compute_label_offsets p)`]
    sym_single_step_replay_safe_mode_conditional |>
    SIMP_RULE std_ss [sym_steps_mode_def]) >>
  conj_tac >- metis_tac[asm_sym_step_success_from_safe] >>
  conj_tac
  >- (rpt strip_tac >> fs[asmSymBridgeTheory.asm_sym_rel_def]) >>
  qexistsl [`cs`, `inst`] >> simp[]
QED

(* Ordinary operand lists may be evaluated in the source state even when
   preparation uses a frame view with compiler-owned memory. *)
Theorem ordinary_selected_operands_frame_view:
  opaque_use_ok fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI /\
  inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP /\
  inst.inst_opcode <> DRET /\
  (!op. MEM op operands ==> MEM op inst.inst_operands) ==>
  eval_operands operands (frame_view fn ra vs with vs_memory := m) =
    eval_operands operands vs
Proof
  strip_tac >> irule frameViewFactsTheory.eval_operands_frame_view >>
  metis_tac[frameViewFactsTheory.ordinary_operand_not_retpc]
QED

Theorem prepared_selected_evaluation:
  plan_stack_rel lo vs (residual ++ selected) astk /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==> eval_operand op vs = operand_val vs lo op) ==>
  eval_operands (REVERSE selected) vs =
    SOME (TAKE (LENGTH selected) astk)
Proof
  strip_tac >>
  `!ops ws. LIST_REL (\op w. eval_operand op vs = SOME w) ops ws ==>
     eval_operands ops vs = SOME ws` by
    (Induct >> Cases_on `ws` >> simp[venomStateTheory.eval_operands_def] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  pop_assum irule >>
  gvs[plan_stack_rel_def, LIST_REL_EL_EQN, EVERY_MEM] >>
  rpt strip_tac >> simp[EL_TAKE] >>
  first_x_assum (qspec_then `n` mp_tac) >>
  simp[REVERSE_APPEND, EL_APPEND_EQN] >>
  metis_tac[MEM_EL, MEM_REVERSE, LENGTH_REVERSE]
QED

Theorem ordinary_prepared_source_evaluation:
  opaque_use_ok fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI /\
  inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP /\
  inst.inst_opcode <> DRET /\
  (!op. MEM op selected ==> MEM op inst.inst_operands) /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) st /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) ==>
  eval_operands (REVERSE selected) vs =
    SOME (TAKE (LENGTH selected) st.as_stack)
Proof
  strip_tac >>
  `eval_operands (REVERSE selected)
     (frame_view fn ra vs with vs_memory := m) =
     SOME (TAKE (LENGTH selected) st.as_stack)` by
    (irule prepared_selected_evaluation >> simp[] >>
     qexistsl [`lo`, `residual`] >> fs[venom_asm_rel_def]) >>
  `eval_operands (REVERSE selected)
     (frame_view fn ra vs with vs_memory := m) =
     eval_operands (REVERSE selected) vs` by
    (irule ordinary_selected_operands_frame_view >> simp[] >>
     qexists `inst` >> simp[]) >> gvs[]
QED

Theorem ordinary_prepared_source_arguments:
  opaque_use_ok fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI /\
  inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP /\
  inst.inst_opcode <> DRET /\
  (!op. MEM op selected ==> MEM op inst.inst_operands) /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) st /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  eval_operands (REVERSE selected) vs = SOME args ==>
  st.as_stack = args ++ DROP (LENGTH selected) st.as_stack
Proof
  strip_tac >>
  `eval_operands (REVERSE selected)
     (frame_view fn ra vs with vs_memory := m) = SOME args` by
    (sg `eval_operands (REVERSE selected)
       (frame_view fn ra vs with vs_memory := m) =
       eval_operands (REVERSE selected) vs`
     >- (irule ordinary_selected_operands_frame_view >> simp[] >>
         qexists `inst` >> simp[]) >> simp[]) >>
  drule_at (Pat `eval_operands _ _ = SOME _`)
    emitSimTheory.arranged_eval_operands_stack >>
  simp[] >> disch_then irule >>
  qexistsl_tac [`lo`, `ps`, `residual`] >> simp[]
QED

Theorem commutative_emission_memory_empty:
  is_commutative opc /\ venom_to_evm_name opc = SOME name ==>
  ~asm_op_mem_reads name args b /\ ~asm_op_mem_writes name args b
Proof
  Cases_on `opc` >>
  simp[venomEffectsTheory.is_commutative_def, asmIRTheory.venom_to_evm_name_def,
       asm_op_mem_reads_def, asm_op_mem_writes_def, log_table_def]
QED

Theorem call_source_read_write_coverage:
  inst.inst_opcode = CALL /\
  inst.inst_operands = [gas; addr; value; off; len; ret_off; ret_len] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_reads "CALL" args b ==>
  source_memory_read_byte inst vs b \/
  (?range. MEM range (source_memory_write_ranges inst vs) /\
           byte_in_memory_range range b)
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asm_op_mem_reads_def, source_memory_read_byte_def,
      source_memory_read_ranges_def, source_memory_write_ranges_def,
      memory_range_of_operands_def, byte_in_memory_range_def,
      in_mem_range_def, log_table_def]
QED

Theorem readonly_call_source_read_write_coverage:
  MEM inst.inst_opcode [STATICCALL; DELEGATECALL] /\
  venom_to_evm_name inst.inst_opcode = SOME name /\
  inst.inst_operands = [gas; addr; off; len; ret_off; ret_len] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_reads name args b ==>
  source_memory_read_byte inst vs b \/
  (?range. MEM range (source_memory_write_ranges inst vs) /\
           byte_in_memory_range range b)
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asmIRTheory.venom_to_evm_name_def, asm_op_mem_reads_def,
      source_memory_read_byte_def, source_memory_read_ranges_def,
      source_memory_write_ranges_def, memory_range_of_operands_def,
      byte_in_memory_range_def, in_mem_range_def, log_table_def]
QED

Theorem call_emission_memory_writes_empty:
  MEM name ["CALL"; "STATICCALL"; "DELEGATECALL"] ==>
  ~asm_op_mem_writes name args b
Proof
  strip_tac >> gvs[asm_op_mem_writes_def]
QED

Theorem mload_source_read_coverage:
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [off] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_reads "MLOAD" args b ==>
  source_memory_read_byte inst vs b
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asm_op_mem_reads_def, source_memory_read_byte_def,
      source_memory_read_ranges_def, byte_in_memory_range_def, in_mem_range_def]
QED

Theorem sha3_source_read_coverage:
  inst.inst_opcode = SHA3 /\ inst.inst_operands = [off; len] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_reads "SHA3" args b ==>
  source_memory_read_byte inst vs b
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asm_op_mem_reads_def, source_memory_read_byte_def,
      source_memory_read_ranges_def, memory_range_of_operands_def,
      byte_in_memory_range_def, in_mem_range_def]
QED

Theorem copy_create_source_read_coverage:
  MEM inst.inst_opcode [MCOPY; CREATE] /\
  venom_to_evm_name inst.inst_opcode = SOME name /\
  inst.inst_operands = [x; off; len] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_reads name args b ==>
  source_memory_read_byte inst vs b
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asmIRTheory.venom_to_evm_name_def, asm_op_mem_reads_def,
      source_memory_read_byte_def, source_memory_read_ranges_def,
      memory_range_of_operands_def, byte_in_memory_range_def,
      in_mem_range_def, log_table_def]
QED

Theorem create2_source_read_coverage:
  inst.inst_opcode = CREATE2 /\
  inst.inst_operands = [value; off; len; salt] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_reads "CREATE2" args b ==>
  source_memory_read_byte inst vs b
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asm_op_mem_reads_def, source_memory_read_byte_def,
      source_memory_read_ranges_def, memory_range_of_operands_def,
      byte_in_memory_range_def, in_mem_range_def, log_table_def]
QED

Theorem copy_source_write_coverage:
  MEM inst.inst_opcode [MCOPY; CALLDATACOPY; RETURNDATACOPY; CODECOPY] /\
  venom_to_evm_name inst.inst_opcode = SOME name /\
  inst.inst_operands = [dst; src; len] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_writes name args b ==>
  ?range. MEM range (source_memory_write_ranges inst vs) /\
          byte_in_memory_range range b
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asmIRTheory.venom_to_evm_name_def, asm_op_mem_writes_def,
      source_memory_write_ranges_def, sized_source_write_range_def,
      byte_in_memory_range_def, in_mem_range_def]
QED

Theorem extcodecopy_source_write_coverage:
  inst.inst_opcode = EXTCODECOPY /\
  inst.inst_operands = [addr; dst; src; len] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_writes "EXTCODECOPY" args b ==>
  ?range. MEM range (source_memory_write_ranges inst vs) /\
          byte_in_memory_range range b
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asm_op_mem_writes_def, source_memory_write_ranges_def,
      sized_source_write_range_def, byte_in_memory_range_def, in_mem_range_def]
QED

Theorem mstore_source_write_coverage:
  MEM inst.inst_opcode [MSTORE; MSTORE8] /\
  venom_to_evm_name inst.inst_opcode = SOME name /\
  inst.inst_operands = [dst; value] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_writes name args b ==>
  ?range. MEM range (source_memory_write_ranges inst vs) /\
          byte_in_memory_range range b
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asmIRTheory.venom_to_evm_name_def, asm_op_mem_writes_def,
      source_memory_write_ranges_def, fixed_source_write_range_def,
      byte_in_memory_range_def, in_mem_range_def]
QED

Theorem log_source_read_coverage:
  inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: rest /\
  LENGTH rest = w2n tc + 2 /\ REVERSE rest = off :: len :: topics /\
  MEM name ["LOG0"; "LOG1"; "LOG2"; "LOG3"; "LOG4"] /\
  eval_operands (REVERSE rest) vs = SOME args /\
  asm_op_mem_reads name args b ==>
  source_memory_read_byte inst vs b
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asm_op_mem_reads_def, source_memory_read_byte_def,
      source_memory_read_ranges_def, memory_range_of_operands_def,
      byte_in_memory_range_def, in_mem_range_def, log_table_def]
QED

Theorem nonmemory_emission_reads_empty:
  ~MEM name ["MLOAD"; "SHA3"; "RETURN"; "REVERT";
    "LOG0"; "LOG1"; "LOG2"; "LOG3"; "LOG4";
    "MCOPY"; "CREATE"; "CREATE2"; "CALL"; "STATICCALL"; "DELEGATECALL"] ==>
  ~asm_op_mem_reads name args b
Proof
  simp[asm_op_mem_reads_def, log_table_def] >> metis_tac[]
QED

Theorem nonmemory_emission_writes_empty:
  ~MEM name ["MSTORE"; "MSTORE8"; "MCOPY"; "CALLDATACOPY";
             "RETURNDATACOPY"; "CODECOPY"; "EXTCODECOPY"] ==>
  ~asm_op_mem_writes name args b
Proof
  simp[asm_op_mem_writes_def] >> metis_tac[]
QED

Theorem source_read_byte_no_labels:
  source_memory_reads_disjoint cplan inst vs /\
  (!b. b IN FDOM labs ==> context_spill_byte cplan b) /\
  source_memory_read_byte inst vs b ==>
  b NOTIN FDOM labs
Proof
  simp[source_memory_read_byte_def] >> rpt strip_tac >>
  rename1 `MEM rng (source_memory_read_ranges inst vs)` >>
  PairCases_on `rng` >>
  gvs[source_memory_reads_disjoint_def, byte_in_memory_range_def,
      GSYM in_mem_range_def] >>
  drule_all (SRULE [arithmeticTheory.ADD_COMM] spill_disjoint_ranges_no_labels) >> simp[]
QED

Theorem source_write_byte_no_labels:
  context_source_memory_writes_disjoint cplan inst vs /\
  (!b. b IN FDOM labs ==> context_spill_byte cplan b) /\
  MEM rng (source_memory_write_ranges inst vs) /\
  byte_in_memory_range rng b ==>
  b NOTIN FDOM labs
Proof
  PairCases_on `rng` >> rpt strip_tac >>
  gvs[context_source_memory_writes_disjoint_def, byte_in_memory_range_def,
      GSYM in_mem_range_def] >>
  drule_all (SRULE [arithmeticTheory.ADD_COMM] spill_disjoint_ranges_no_labels) >> simp[]
QED

Theorem source_footprint_symbolic_memory_safe:
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs /\
  (!b. b IN FDOM labs ==> context_spill_byte cplan b) /\
  (!b. asm_op_mem_reads name args b ==>
    source_memory_read_byte inst vs b \/
    (?rng. MEM rng (source_memory_write_ranges inst vs) /\
           byte_in_memory_range rng b)) /\
  (!b. asm_op_mem_writes name args b ==>
    ?rng. MEM rng (source_memory_write_ranges inst vs) /\
          byte_in_memory_range rng b) ==>
  !b. b IN FDOM labs ==>
    ~asm_op_mem_reads name args b /\ ~asm_op_mem_writes name args b
Proof
  metis_tac[source_read_byte_no_labels, source_write_byte_no_labels]
QED

Triviality sym_numeric_emit_replay_core_at:
  (!cs ss. R cs ss ==>
    ss.sym_base.as_pc = cs.as_pc /\
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack) /\
  (!cs ss inst cs'. R cs ss /\ asm_block_at p cs.as_pc [inst] /\
    asm_step slo o2pc inst cs = AsmOK cs' /\
    (!msg. (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own inst ss
            else if allow_own then sym_step_own p env own inst ss
            else sym_step p env inst ss) <> SymBad msg) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss') /\
  R cs ss /\ asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step slo o2pc (AsmOp name) cs = AsmOK cs' /\
  (sh = ShapeO2 /\ allow_own ==> name <> "JUMP") /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads name (TAKE (asm_op_arity name) cs.as_stack) b /\
    ~asm_op_mem_writes name (TAKE (asm_op_arity name) cs.as_stack) b) /\
  (if allow_own then sym_step_op_own p env own name ss
   else sym_step_op p env name ss) = sym_step_concrete name ss ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\
    R cs' ss' /\ ss'.sym_mem_labels = ss.sym_mem_labels /\
    ?ws. ss'.sym_stack = MAP Val ws ++ DROP (asm_op_arity name) ss.sym_stack
Proof
  strip_tac >>
  `LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack` by
    metis_tac[] >>
  `!msg. sym_step_concrete name ss <> SymBad msg` by
    (irule sym_step_concrete_numeric_safe_core >>
     simp[mem_labels_hit_def] >> metis_tac[]) >>
  `?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss'` by
    (first_x_assum irule >> qexistsl [`cs`, `AsmOp name`] >>
     simp[] >> Cases_on `allow_own` >>
     gvs[asmSymTableTheory.sym_step_own_tbl_def, asmSymOwnCodeTheory.sym_step_own_def,
         sym_step_def]) >>
  `asm_block_at p ss.sym_base.as_pc [AsmOp name]` by metis_tac[] >>
  `sym_step_concrete name ss = SymOK ss'` by
    (drule (Q.INST [`sh` |-> `sh`, `allow_own` |-> `allow_own`, `env` |-> `env`,
       `own` |-> `own`] sym_steps_mode_at_single) >>
     disch_then (fn th => qpat_x_assum `sym_steps_mode_at _ _ _ _ _ _ _ = SymOK _` mp_tac >>
       rewrite_tac[th]) >>
     Cases_on `allow_own` >>
     gvs[asmSymTableTheory.sym_step_own_tbl_def, asmSymOwnCodeTheory.sym_step_own_def,
         sym_step_def]) >>
  qexists `ss'` >> simp[] >>
  metis_tac[sym_step_concrete_numeric_shape_core]
QED

Theorem sym_numeric_emit_replay:
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (AsmOp name) cs = AsmOK cs' /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads name (TAKE (asm_op_arity name) cs.as_stack) b /\
    ~asm_op_mem_writes name (TAKE (asm_op_arity name) cs.as_stack) b) /\
  sym_step_op p env name ss = sym_step_concrete name ss ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\
    asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    ?ws. ss'.sym_stack = MAP Val ws ++ DROP (asm_op_arity name) ss.sym_stack
Proof
  strip_tac >>
  irule (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`,
    `allow_own` |-> `F`] sym_numeric_emit_replay_core_at |>
    SIMP_RULE std_ss [sym_steps_mode_at_o1, sym_steps_mode_def, GSYM CONJ_ASSOC]) >>
  simp[] >> qexistsl [`cs`, `SND (compute_label_offsets p)`] >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule sym_single_step_replay_safe >> metis_tac[]) >>
  rpt strip_tac >> fs[asmSymBridgeTheory.asm_sym_rel_def]
QED

Theorem sym_emit_kinds_numeric_result_at:
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  k <= LENGTH ps.ps_stack /\
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  ss'.sym_stack = MAP Val ws ++ DROP k ss.sym_stack /\
  qs.ps_spilled = ps.ps_spilled /\
  REVERSE qs.ps_stack = outputs ++ DROP k (REVERSE ps.ps_stack) /\
  LIST_REL (op_kind_ok_at sh fn ret) outputs (MAP Val ws) ==>
  sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  simp[sym_kinds_ok_at_def] >> rpt strip_tac
  >- (qexists `MAP Val ws ++ DROP k top` >>
      `LENGTH top = LENGTH ps.ps_stack` by
        metis_tac[LIST_REL_LENGTH, LENGTH_REVERSE] >>
      simp[DROP_APPEND1] >> irule LIST_REL_APPEND_suff >> simp[] >>
      irule rich_listTheory.LIST_REL_DROP >> simp[])
QED

Theorem numeric_prefix_two:
  2 <= LENGTH svs /\ EVERY (\sv. ?w. sv = Val w) (TAKE 2 svs) ==>
  ?a b tail. svs = Val a :: Val b :: tail
Proof
  Cases_on `svs` >> simp[] >> rename1 `TAKE 1 tail` >>
  Cases_on `tail` >> simp[] >> metis_tac[]
QED

Theorem sym_step_add_numeric_dispatch:
  2 <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE 2 ss.sym_stack) ==>
  sym_step_op p env "ADD" ss = sym_step_concrete "ADD" ss
Proof
  strip_tac >> drule_all numeric_prefix_two >>
  metis_tac[sym_step_add_words]
QED

Theorem sym_step_mstore_numeric_dispatch:
  2 <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE 2 ss.sym_stack) ==>
  sym_step_op p env "MSTORE" ss = sym_step_concrete "MSTORE" ss
Proof
  strip_tac >> drule_all numeric_prefix_two >>
  metis_tac[sym_step_mstore_words]
QED

Theorem sym_step_mload_numeric_dispatch_core:
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  1 <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE 1 ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads "MLOAD" (TAKE 1 cs.as_stack) b) ==>
  sym_step_op p env "MLOAD" ss = sym_step_concrete "MLOAD" ss
Proof
  strip_tac >>
  `TAKE 1 ss.sym_stack = MAP Val (TAKE 1 cs.as_stack)` by
    metis_tac[asm_sym_numeric_take_core] >>
  Cases_on `ss.sym_stack` >> gvs[] >>
  Cases_on `cs.as_stack` >> gvs[] >>
  rename1 `ss.sym_stack = Val off :: tail` >>
  `w2n off NOTIN FDOM ss.sym_mem_labels` by
    (qpat_x_assum `!b. _` (qspec_then `w2n off` mp_tac) >>
     simp[asm_op_mem_reads_def, in_mem_range_def]) >>
  irule sym_step_mload_word >> metis_tac[]
QED

Theorem sym_step_mload_numeric_dispatch:
  asm_sym_rel p env cs ss /\
  1 <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE 1 ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads "MLOAD" (TAKE 1 cs.as_stack) b) ==>
  sym_step_op p env "MLOAD" ss = sym_step_concrete "MLOAD" ss
Proof
  metis_tac[sym_step_mload_numeric_dispatch_core,
            asmSymBridgeTheory.asm_sym_rel_def]
QED

Theorem sym_step_numeric_dispatch_core:
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODECOPY"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads name (TAKE (asm_op_arity name) cs.as_stack) b) ==>
  (if allow_own then sym_step_op_own p env own name ss
   else sym_step_op p env name ss) = sym_step_concrete name ss
Proof
  strip_tac >>
  `sym_step_op p env name ss = sym_step_concrete name ss` suffices_by
    (Cases_on `allow_own` >> gvs[asmSymOwnCodeTheory.sym_step_op_own_def, MEM]) >>
  Cases_on `name = "ADD"`
  >- (gvs[] >> irule sym_step_add_numeric_dispatch >>
      fs[asm_op_arity_def, asm_op_arity_table_def]) >>
  Cases_on `name = "MSTORE"`
  >- (gvs[] >> irule sym_step_mstore_numeric_dispatch >>
      fs[asm_op_arity_def, asm_op_arity_table_def]) >>
  Cases_on `name = "MLOAD"`
  >- (gvs[] >> irule sym_step_mload_numeric_dispatch_core >>
      fs[asm_op_arity_def, asm_op_arity_table_def] >> metis_tac[]) >>
  irule sym_step_op_plain >> fs[]
QED

Theorem sym_step_numeric_dispatch:
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODECOPY"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_sym_rel p env cs ss /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads name (TAKE (asm_op_arity name) cs.as_stack) b) ==>
  sym_step_op p env name ss = sym_step_concrete name ss
Proof
  strip_tac >>
  irule (Q.INST [`allow_own` |-> `F`] sym_step_numeric_dispatch_core |> SIMP_RULE std_ss []) >>
  simp[] >> qexistsl [`cs`, `SND (compute_label_offsets p)`] >>
  fs[asmSymBridgeTheory.asm_sym_rel_def]
QED

Triviality sym_prepared_numeric_emit_core_at:
  (!cs ss. R cs ss ==>
    ss.sym_base.as_pc = cs.as_pc /\
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack) /\
  (!cs ss inst cs'. R cs ss /\ asm_block_at p cs.as_pc [inst] /\
    asm_step slo o2pc inst cs = AsmOK cs' /\
    (!msg. (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own inst ss
            else if allow_own then sym_step_own p env own inst ss
            else sym_step p env inst ss) <> SymBad msg) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss') /\
  R cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step slo o2pc (AsmOp name) cs = AsmOK cs' /\
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODECOPY"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_op_arity name <= LENGTH ps.ps_stack /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads name (TAKE (asm_op_arity name) cs.as_stack) b /\
    ~asm_op_mem_writes name (TAKE (asm_op_arity name) cs.as_stack) b) /\
  qs.ps_spilled = ps.ps_spilled /\
  REVERSE qs.ps_stack = outputs ++ DROP (asm_op_arity name) (REVERSE ps.ps_stack) /\
  (!op w. MEM op outputs ==> op_kind_ok_at sh fn ret op (Val w)) /\
  LENGTH cs'.as_stack + asm_op_arity name = LENGTH cs.as_stack + LENGTH outputs ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack` by
    metis_tac[] >>
  `(if allow_own then sym_step_op_own p env own name ss
    else sym_step_op p env name ss) = sym_step_concrete name ss` by
    (irule sym_step_numeric_dispatch_core >> metis_tac[]) >>
  `sh = ShapeO2 /\ allow_own ==> name <> "JUMP"` by fs[MEM] >>
  drule_all sym_numeric_emit_replay_core_at >> strip_tac >>
  `LENGTH ss.sym_stack = LENGTH cs.as_stack /\
   LENGTH ss'.sym_stack = LENGTH cs'.as_stack` by
    metis_tac[LIST_REL_LENGTH] >>
  `LENGTH ws = LENGTH outputs` by
    (qpat_x_assum `ss'.sym_stack = _` (mp_tac o AP_TERM ``LENGTH:sval list -> num``) >>
     simp[] >> decide_tac) >>
  `LIST_REL (op_kind_ok_at sh fn ret) outputs (MAP Val ws)` by
    (rw[LIST_REL_EL_EQN] >> simp[EL_MAP] >>
     first_x_assum irule >> metis_tac[MEM_EL]) >>
  qexists `ss'` >> simp[] >>
  drule_all sym_emit_kinds_numeric_result_at >> simp[]
QED

Theorem sym_prepared_numeric_emit_core =
  PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1, op_kind_ok_at_o1,
    TypeBase.distinct_of ``:shape_level``, AND_CLAUSES, COND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`]
      sym_prepared_numeric_emit_core_at)

Theorem sym_prepared_numeric_emit:
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (AsmOp name) cs = AsmOK cs' /\
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODECOPY"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_op_arity name <= LENGTH ps.ps_stack /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (asm_op_arity name) ss.sym_stack) /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads name (TAKE (asm_op_arity name) cs.as_stack) b /\
    ~asm_op_mem_writes name (TAKE (asm_op_arity name) cs.as_stack) b) /\
  qs.ps_spilled = ps.ps_spilled /\
  REVERSE qs.ps_stack = outputs ++ DROP (asm_op_arity name) (REVERSE ps.ps_stack) /\
  (!op w. MEM op outputs ==> op_kind_ok fn ret op (Val w)) /\
  LENGTH cs'.as_stack + asm_op_arity name = LENGTH cs.as_stack + LENGTH outputs ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  strip_tac >>
  irule (Q.INST [`allow_own` |-> `F`] sym_prepared_numeric_emit_core |>
    SIMP_RULE std_ss [sym_steps_mode_def]) >>
  simp[] >> qexistsl [`cs`, `name`, `outputs`, `ps`, `SND (compute_label_offsets p)`] >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> irule sym_single_step_replay_safe >> metis_tac[]) >>
  rpt strip_tac >> fs[asmSymBridgeTheory.asm_sym_rel_def]
QED

Triviality sym_prepared_selected_numeric_at:
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. !sv. op_kind_ok_at sh fn ret op sv ==> ?w. sv = Val w) selected ==>
  LENGTH selected <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (LENGTH selected) ss.sym_stack)
Proof
  simp[sym_kinds_ok_at_def] >> rpt strip_tac >>
  `LENGTH top = LENGTH residual + LENGTH selected` by
    metis_tac[LIST_REL_LENGTH, LENGTH_REVERSE, LENGTH_APPEND]
  >- simp[] >>
  `LIST_REL (op_kind_ok_at sh fn ret) (REVERSE selected)
    (TAKE (LENGTH selected) top)` by
    (drule rich_listTheory.EVERY2_TAKE >>
     disch_then (qspec_then `LENGTH selected` mp_tac) >>
     simp[REVERSE_APPEND, TAKE_APPEND1, TAKE_LENGTH_TOO_LONG]) >>
  simp[TAKE_APPEND1] >> irule numeric_operand_kinds_list >>
  qexistsl [`op_kind_ok_at sh fn ret`, `REVERSE selected`] >> simp[]
QED

Theorem ordinary_prepared_selected_numeric_mode:
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  (!op. MEM op selected ==> MEM op inst.inst_operands /\ ~is_label_operand op) /\
  ~MEM inst.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET; CODECOPY] /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected ==>
  LENGTH selected <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (LENGTH selected) ss.sym_stack)
Proof
  strip_tac >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`sh` |-> `ShapeO1`]
    sym_prepared_selected_numeric_at)) >>
  qexistsl [`cplan`, `fn`, `ps`, `residual`, `ret`, `srest`] >> simp[] >>
  rw[EVERY_MEM] >> metis_tac[ordinary_source_input_numeric_kind_mode]
QED

Theorem ordinary_prepared_selected_numeric_mode_at:
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else label_flow_ok ctx) /\
  (allow_own \/ sh = ShapeO1) /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  (inst.inst_opcode = ADD ==>
    LENGTH inst.inst_operands = 2 /\ ~ptr_output_inst_at sh fn inst) /\
  (!op. MEM op selected ==> MEM op inst.inst_operands /\ ~is_label_operand op) /\
  ~MEM inst.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET; CODECOPY] /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected ==>
  LENGTH selected <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (LENGTH selected) ss.sym_stack)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule sym_prepared_selected_numeric_at >>
  qexistsl [`cplan`, `fn`, `ps`, `residual`, `ret`, `sh`, `srest`] >> simp[] >>
  simp[EVERY_MEM] >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  qpat_x_assum `!op. MEM op selected ==> _` (qspec_then `op` mp_tac) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`sh` |-> `sh`, `allow_own` |-> `allow_own`, `ctx` |-> `ctx`,
    `fn` |-> `fn`, `inst` |-> `inst`, `op` |-> `op`,
    `ret` |-> `ret`, `sv` |-> `sv`] ordinary_source_input_numeric_kind_mode_at) >>
  simp[]
QED

Theorem ordinary_prepared_selected_numeric:
  opaque_use_ok fn /\ label_flow_ok ctx /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  (!op. MEM op selected ==> MEM op inst.inst_operands /\ ~is_label_operand op) /\
  ~MEM inst.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET; CODECOPY] /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected ==>
  LENGTH selected <= LENGTH ss.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE (LENGTH selected) ss.sym_stack)
Proof
  mp_tac (Q.INST [`allow_own` |-> `F`] ordinary_prepared_selected_numeric_mode) >>
  simp[]
QED

Theorem sym_numeric_emit_output_plan:
  k <= LENGTH ps.ps_stack /\
  qs = ps with ps_stack := FOLDL (\stk out. stack_push (Var out) stk)
    (stack_pop k ps.ps_stack) outs ==>
  qs.ps_spilled = ps.ps_spilled /\
  REVERSE qs.ps_stack = REVERSE (MAP Var outs) ++ DROP k (REVERSE ps.ps_stack)
Proof
  `!stk. FOLDL (\stk out. stack_push (Var out) stk) stk outs =
    stk ++ MAP Var outs` by
    (Induct_on `outs` >> simp[stackModelTheory.stack_push_def,
       SNOC_APPEND, APPEND_ASSOC]) >>
  simp[stackModelTheory.stack_pop_def, REVERSE_APPEND,
       rich_listTheory.DROP_REVERSE, rich_listTheory.BUTLASTN_TAKE_UNCOND]
QED

Theorem sym_emit_concrete_output_count:
  venom_asm_rel lo ps vs cs /\ venom_asm_rel lo qs vs' cs' /\
  k <= LENGTH ps.ps_stack /\
  REVERSE qs.ps_stack = outputs ++ DROP k (REVERSE ps.ps_stack) ==>
  LENGTH cs'.as_stack + k = LENGTH cs.as_stack + LENGTH outputs
Proof
  strip_tac >>
  `LENGTH ps.ps_stack = LENGTH cs.as_stack /\
   LENGTH qs.ps_stack = LENGTH cs'.as_stack` by
    fs[venom_asm_rel_def, plan_stack_rel_def] >>
  qpat_x_assum `REVERSE _ = _` (mp_tac o AP_TERM ``LENGTH:operand list -> num``) >>
  simp[] >> decide_tac
QED

Theorem named_numeric_dispatch_names:
  venom_to_evm_name opc = SOME name /\ opc <> CODECOPY /\ opc <> CODESIZE ==>
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODECOPY"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE
Proof
  Cases_on `opc` >>
  simp[asmIRTheory.venom_to_evm_name_def] >> strip_tac >> gvs[] >> EVAL_TAC
QED

Theorem named_numeric_emission_arity:
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  step_inst fuel ctx inst vs = OK vs' /\
  ~is_pre_codegen_opcode inst.inst_opcode /\ inst.inst_opcode <> GAS /\
  inst.inst_opcode <> CODESIZE /\ inst.inst_opcode <> CODECOPY /\
  (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) ==>
  asm_op_arity name = LENGTH (compute_operands inst)
Proof
  strip_tac >> drule_all regularPlanSimTheory.regular_named_ok_families >>
  Cases_on `inst.inst_opcode` >>
  simp[asmIRTheory.venom_to_evm_name_def, opcodeClassTheory.ef_pure1_def,
       opcodeClassTheory.ef_arith1_def, opcodeClassTheory.ef_arith2_def,
       opcodeClassTheory.ef_cmp_def, opcodeClassTheory.ef_bits_def,
       opcodeClassTheory.ef_pure3_def, opcodeClassTheory.ef_read0_def,
       opcodeClassTheory.ef_read1_def] >>
  gvs[asmIRTheory.venom_to_evm_name_def, opcodeClassTheory.ef_read0_def] >>
  fs[venomWfTheory.inst_wf_def] >>
  simp[stackPlanGenTheory.compute_operands_def] >>
  simp[venomInstTheory.python_stack_operands_def] >>
  simp[venomInstTheory.ir_specific_operand_order_def] >>
  EVAL_TAC
QED

Theorem named_suffix_dispatch_names:
  venom_to_evm_name opc = SOME name /\ opc <> CODESIZE ==>
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE
Proof
  Cases_on `opc = CODECOPY`
  >- (gvs[asmIRTheory.venom_to_evm_name_def] >> EVAL_TAC) >>
  metis_tac[named_numeric_dispatch_names, MEM]
QED

Theorem named_suffix_emission_arity:
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  step_inst fuel ctx inst vs = OK vs' /\
  ~is_pre_codegen_opcode inst.inst_opcode /\ inst.inst_opcode <> GAS /\
  inst.inst_opcode <> CODESIZE /\
  (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) ==>
  asm_op_arity name = LENGTH (compute_operands inst)
Proof
  Cases_on `inst.inst_opcode = CODECOPY`
  >- (gvs[asmIRTheory.venom_to_evm_name_def, venomWfTheory.inst_wf_def,
        stackPlanGenTheory.compute_operands_def,
        venomInstTheory.python_stack_operands_def,
        venomInstTheory.ir_specific_operand_order_def] >> EVAL_TAC) >>
  metis_tac[named_numeric_emission_arity]
QED

Theorem regular_numeric_selection_shape:
  (selected = operands \/
   (is_commutative opc /\ 2 <= LENGTH operands /\
    selected = TAKE (LENGTH operands - 2) operands ++
      [EL (LENGTH operands - 1) operands; EL (LENGTH operands - 2) operands])) ==>
  LENGTH selected = LENGTH operands /\
  (!op. MEM op selected <=> MEM op operands)
Proof
  disch_then (mp_tac o MATCH_MP generatedPrefixSimTheory.regular_plan_selected_perm) >>
  metis_tac[sortingTheory.PERM_LENGTH, sortingTheory.PERM_MEM_EQ]
QED

Theorem named_opcode_operand_cases:
  venom_to_evm_name opc = SOME name ==>
  ~MEM opc [JMP; DJMP; JNZ; PHI; INVOKE; LOG]
Proof
  Cases_on `opc` >> simp[asmIRTheory.venom_to_evm_name_def]
QED

Theorem named_numeric_source_no_labels:
  fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\
  venom_to_evm_name inst.inst_opcode = SOME name /\
  inst.inst_opcode <> CODECOPY /\
  ~ptr_output_inst_at sh fn inst ==>
  EVERY (\op. ~is_label_operand op) inst.inst_operands
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = ADD`
  >- (drule_all djmpStepFactsTheory.fn_shape_ok_at_add_label_positions >>
      strip_tac
      >- (irule numeric_add_label_free >> simp[] >>
          gen_tac >> strip_tac >>
          `~is_label_operand op` by metis_tac[code_end_add_nonlabel_operand] >>
          Cases_on `sh` >> gvs[ptr_output_inst_at_def] >> metis_tac[]) >>
      gvs[ptr_output_inst_at_def] >> metis_tac[]) >>
  drule named_opcode_operand_cases >> strip_tac >>
  `inst.inst_opcode <> OFFSET` by
    (strip_tac >> fs[asmIRTheory.venom_to_evm_name_def]) >>
  `label_positions_ok inst` by
    (irule djmpStepFactsTheory.fn_shape_ok_at_label_positions >>
     conj_tac >- fs[] >> qexistsl [`fn`, `sh`] >> simp[]) >>
  irule fnBlockBodyHelpersTheory.label_positions_ok_other >> fs[]
QED

Theorem named_compute_operands_membership:
  venom_to_evm_name inst.inst_opcode = SOME name ==>
  !op. MEM op (compute_operands inst) <=> MEM op inst.inst_operands
Proof
  strip_tac >>
  `inst.inst_opcode <> INITIAL_FMP` by
    (strip_tac >> fs[asmIRTheory.venom_to_evm_name_def]) >>
  drule named_opcode_operand_cases >> simp[] >> strip_tac >>
  simp[stackPlanGenTheory.compute_operands_def,
       venomInstTheory.python_stack_operands_def] >>
  rw[]
QED

Theorem named_numeric_selected_operands_at:
  fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\
  venom_to_evm_name inst.inst_opcode = SOME name /\
  inst.inst_opcode <> CODECOPY /\
  ~ptr_output_inst_at sh fn inst /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) ==>
  LENGTH selected = LENGTH (compute_operands inst) /\
  (!op. MEM op selected ==> MEM op inst.inst_operands /\ ~is_label_operand op)
Proof
  strip_tac >>
  `LENGTH selected = LENGTH (compute_operands inst) /\
   (!op. MEM op selected <=> MEM op (compute_operands inst))` by
    metis_tac[regular_numeric_selection_shape] >>
  drule_all named_numeric_source_no_labels >>
  drule named_compute_operands_membership >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem memory_family_selected_order:
  MEM inst.inst_opcode [MLOAD; SHA3; MSTORE; MSTORE8; MCOPY;
    CALLDATACOPY; RETURNDATACOPY; CODECOPY; EXTCODECOPY;
    CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  inst_wf inst /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) ==>
  REVERSE selected = inst.inst_operands
Proof
  strip_tac >>
  gvs[venomEffectsTheory.is_commutative_def, stackPlanGenTheory.compute_operands_def,
      venomInstTheory.python_stack_operands_def,
      venomInstTheory.ir_specific_operand_order_def, venomWfTheory.inst_wf_def,
      LENGTH_EQ_1]
QED

Theorem iload_source_read_coverage:
  inst.inst_opcode = ILOAD /\ inst.inst_operands = [off] /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_reads "MLOAD" args b ==>
  source_memory_read_byte inst vs b
Proof
  rpt strip_tac >>
  gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
  gvs[asm_op_mem_reads_def, source_memory_read_byte_def,
      source_memory_read_ranges_def, byte_in_memory_range_def, in_mem_range_def]
QED

Theorem named_source_footprint_families:
  venom_to_evm_name inst.inst_opcode = SOME name /\
  step_inst fuel ctx inst vs = OK vs' ==>
  MEM inst.inst_opcode [ILOAD; MLOAD; SHA3; MSTORE; MSTORE8; MCOPY;
    CALLDATACOPY; RETURNDATACOPY; CODECOPY; EXTCODECOPY;
    CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] \/
  (~MEM name ["MLOAD"; "SHA3"; "RETURN"; "REVERT";
    "LOG0"; "LOG1"; "LOG2"; "LOG3"; "LOG4";
    "MCOPY"; "CREATE"; "CREATE2"; "CALL"; "STATICCALL"; "DELEGATECALL"] /\
   ~MEM name ["MSTORE"; "MSTORE8"; "MCOPY"; "CALLDATACOPY";
             "RETURNDATACOPY"; "CODECOPY"; "EXTCODECOPY"])
Proof
  strip_tac >> drule_all regularPlanSimTheory.regular_named_ok_nonterminator >>
  Cases_on `inst.inst_opcode` >>
  qpat_x_assum `venom_to_evm_name _ = _` mp_tac >>
  pure_rewrite_tac[asmIRTheory.venom_to_evm_name_def, optionTheory.SOME_11,
                  optionTheory.NOT_NONE_SOME] >>
  strip_tac >>
  qpat_x_assum `_ = (name:string)` (SUBST1_TAC o SYM) >>
  pure_rewrite_tac[venomInstTheory.is_terminator_def] >>
  EVAL_TAC
QED

Theorem memory_family_source_read_coverage:
  MEM inst.inst_opcode [ILOAD; MLOAD; SHA3; MSTORE; MSTORE8; MCOPY;
    CALLDATACOPY; RETURNDATACOPY; CODECOPY; EXTCODECOPY;
    CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_reads name args b ==>
  source_memory_read_byte inst vs b \/
  (?rng. MEM rng (source_memory_write_ranges inst vs) /\ byte_in_memory_range rng b)
Proof
  strip_tac >>
  gvs[MEM] >>
  gvs[asmIRTheory.venom_to_evm_name_def, nonmemory_emission_reads_empty] >>
  gvs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute] >>
  simp[call_source_read_write_coverage, readonly_call_source_read_write_coverage,
    mload_source_read_coverage, iload_source_read_coverage, sha3_source_read_coverage,
    copy_create_source_read_coverage, create2_source_read_coverage, MEM,
    asmIRTheory.venom_to_evm_name_def]
QED

Theorem memory_family_source_write_coverage:
  MEM inst.inst_opcode [ILOAD; MLOAD; SHA3; MSTORE; MSTORE8; MCOPY;
    CALLDATACOPY; RETURNDATACOPY; CODECOPY; EXTCODECOPY;
    CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_writes name args b ==>
  ?rng. MEM rng (source_memory_write_ranges inst vs) /\ byte_in_memory_range rng b
Proof
  strip_tac >> gvs[asmIRTheory.venom_to_evm_name_def,
    nonmemory_emission_writes_empty, venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute] >>
  simp[copy_source_write_coverage, extcodecopy_source_write_coverage,
    mstore_source_write_coverage, MEM, asmIRTheory.venom_to_evm_name_def]
QED

Theorem named_source_order_read_coverage:
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  ~is_pre_codegen_opcode inst.inst_opcode /\
  step_inst fuel ctx inst vs = OK vs' /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_reads name args b ==>
  source_memory_read_byte inst vs b \/
  (?rng. MEM rng (source_memory_write_ranges inst vs) /\ byte_in_memory_range rng b)
Proof
  strip_tac >> drule_all named_source_footprint_families >> strip_tac
  >- (irule memory_family_source_read_coverage >> metis_tac[]) >>
  metis_tac[nonmemory_emission_reads_empty]
QED

Theorem named_source_order_write_coverage:
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  step_inst fuel ctx inst vs = OK vs' /\
  eval_operands inst.inst_operands vs = SOME args /\
  asm_op_mem_writes name args b ==>
  ?rng. MEM rng (source_memory_write_ranges inst vs) /\ byte_in_memory_range rng b
Proof
  strip_tac >> drule_all named_source_footprint_families >> strip_tac
  >- (irule memory_family_source_write_coverage >> metis_tac[]) >>
  metis_tac[nonmemory_emission_writes_empty]
QED

Theorem memory_family_selected_source_order:
  MEM inst.inst_opcode [ILOAD; MLOAD; SHA3; MSTORE; MSTORE8; MCOPY;
    CALLDATACOPY; RETURNDATACOPY; CODECOPY; EXTCODECOPY;
    CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  inst_wf inst /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) ==>
  REVERSE selected = inst.inst_operands
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `inst.inst_opcode = ILOAD`
  >- gvs[venomEffectsTheory.is_commutative_def, stackPlanGenTheory.compute_operands_def,
      venomInstTheory.python_stack_operands_def, venomInstTheory.ir_specific_operand_order_def,
      venomWfTheory.inst_wf_def, LENGTH_EQ_1] >>
  irule memory_family_selected_order >> gvs[MEM]
QED

Theorem named_selected_read_coverage:
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  step_inst fuel ctx inst vs = OK vs' /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) /\
  eval_operands (REVERSE selected) vs = SOME args /\
  asm_op_mem_reads name args b ==>
  source_memory_read_byte inst vs b \/
  (?rng. MEM rng (source_memory_write_ranges inst vs) /\ byte_in_memory_range rng b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all named_source_footprint_families >> strip_tac
  >- (drule_all memory_family_selected_source_order >> strip_tac >>
      irule memory_family_source_read_coverage >> metis_tac[]) >>
  metis_tac[nonmemory_emission_reads_empty]
QED

Theorem named_selected_write_coverage:
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  step_inst fuel ctx inst vs = OK vs' /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) /\
  eval_operands (REVERSE selected) vs = SOME args /\
  asm_op_mem_writes name args b ==>
  ?rng. MEM rng (source_memory_write_ranges inst vs) /\ byte_in_memory_range rng b
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all named_source_footprint_families >> strip_tac
  >- (drule_all memory_family_selected_source_order >> strip_tac >>
      irule memory_family_source_write_coverage >> metis_tac[]) >>
  metis_tac[nonmemory_emission_writes_empty]
QED

Theorem sym_named_numeric_source_emit_core_at:
  (!cs ss. R cs ss ==>
    ss.sym_base.as_pc = cs.as_pc /\
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack) /\
  (!cs ss inst cs'. R cs ss /\ asm_block_at p cs.as_pc [inst] /\
    asm_step slo o2pc inst cs = AsmOK cs' /\
    (!msg. (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own inst ss
            else if allow_own then sym_step_own p env own inst ss
            else sym_step p env inst ss) <> SymBad msg) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss') /\
  R cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step slo o2pc (AsmOp name) cs = AsmOK cs' /\
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  step_inst fuel ctx inst vs = OK vs' /\
  ~is_pre_codegen_opcode inst.inst_opcode /\ inst.inst_opcode <> GAS /\
  inst.inst_opcode <> CODECOPY /\ inst.inst_opcode <> CODESIZE /\
  (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
  ~ptr_output_inst_at sh fn inst /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else label_flow_ok ctx) /\
  (allow_own \/ sh = ShapeO1) /\
  MEM fn ctx.ctx_functions /\
  fn_shape_ok_at sh fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  venom_asm_rel vlo qs vsout cs' /\
  qs = ps with ps_stack := FOLDL (\stk out. stack_push (Var out) stk)
    (stack_pop (LENGTH selected) ps.ps_stack) inst.inst_outputs /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~MEM inst.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET; CODECOPY; RETPC_PARAM]` by
    (qpat_x_assum `venom_to_evm_name _ = _` mp_tac >>
     Cases_on `inst.inst_opcode` >>
     simp[asmIRTheory.venom_to_evm_name_def] >> fs[]) >>
  drule_all named_numeric_selected_operands_at >> strip_tac >>
  drule_all named_numeric_emission_arity >> strip_tac >>
  `eval_operands (REVERSE selected) vs =
     SOME (TAKE (LENGTH selected) cs.as_stack)` by
    (irule ordinary_prepared_source_evaluation >> simp[] >>
     qexistsl [`fn`, `inst`, `vlo`, `m`, `ps`, `ra`, `residual`] >> fs[MEM]) >>
  `LENGTH selected <= LENGTH ss.sym_stack /\
   EVERY (\sv. ?w. sv = Val w) (TAKE (LENGTH selected) ss.sym_stack)` by
    (irule ordinary_prepared_selected_numeric_mode_at >>
     qexistsl [`allow_own`, `cplan`, `ctx`, `fn`, `inst`, `ps`, `residual`, `ret`, `sh`, `srest`] >>
     fs[MEM] >> strip_tac >> fs[venomWfTheory.inst_wf_def]) >>
  `!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads name (TAKE (LENGTH selected) cs.as_stack) b /\
    ~asm_op_mem_writes name (TAKE (LENGTH selected) cs.as_stack) b` by
    (ho_match_mp_tac source_footprint_symbolic_memory_safe >> simp[] >>
     conj_tac >- fs[sym_kinds_ok_at_def] >>
     conj_tac >- (gen_tac >> strip_tac >> irule named_selected_read_coverage >>
       metis_tac[]) >>
     gen_tac >> strip_tac >> irule named_selected_write_coverage >> metis_tac[]) >>
  `qs.ps_spilled = ps.ps_spilled /\
   REVERSE qs.ps_stack = REVERSE (MAP Var inst.inst_outputs) ++
     DROP (asm_op_arity name) (REVERSE ps.ps_stack)` by
    (irule sym_numeric_emit_output_plan >> simp[]) >>
  `LENGTH (compute_operands inst) <= LENGTH ps.ps_stack` by simp[] >>
  `LENGTH cs'.as_stack + asm_op_arity name =
   LENGTH cs.as_stack + LENGTH (REVERSE (MAP Var inst.inst_outputs))` by
    (irule sym_emit_concrete_output_count >> simp[] >> metis_tac[]) >>
  drule_all named_numeric_dispatch_names >> strip_tac >>
  irule sym_prepared_numeric_emit_core_at >> simp[] >>
  qexistsl [`cs`, `name`, `o2pc`, `REVERSE (MAP Var inst.inst_outputs)`, `ps`, `slo`] >>
  simp[] >> conj_tac
  >- (simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
      rename1 `MEM out inst.inst_outputs` >>
      mp_tac (Q.INST [`sh` |-> `sh`, `fn` |-> `fn`, `inst` |-> `inst`,
        `x` |-> `out`, `ret` |-> `ret`, `w` |-> `w`] symInstKindsTheory.ordinary_output_kind_at) >>
      fs[MEM]) >>
  gvs[MEM] >> first_assum ACCEPT_TAC
QED

Theorem sym_named_numeric_source_emit_core =
  PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1, ptr_output_inst_at_o1,
    fn_shape_ok_at_o1, label_flow_own_ok_at_o1, TypeBase.distinct_of ``:shape_level``,
    AND_CLAUSES, OR_CLAUSES, COND_CLAUSES, REFL_CLAUSE]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`]
      sym_named_numeric_source_emit_core_at)

Theorem sym_named_numeric_source_emit:
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (AsmOp name) cs = AsmOK cs' /\
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  step_inst fuel ctx inst vs = OK vs' /\
  ~is_pre_codegen_opcode inst.inst_opcode /\ inst.inst_opcode <> GAS /\
  inst.inst_opcode <> CODECOPY /\
  (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
  ~(?op. inst.inst_opcode = ADD /\ inst.inst_operands = [Label "code_end"; op]) /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ MEM fn ctx.ctx_functions /\
  fn_shape_ok fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  venom_asm_rel lo qs vsout cs' /\
  qs = ps with ps_stack := FOLDL (\stk out. stack_push (Var out) stk)
    (stack_pop (LENGTH selected) ps.ps_stack) inst.inst_outputs /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> CODESIZE` by metis_tac[label_flow_inst_not_codesize] >>
  `!cs ss. asm_sym_rel p env cs ss ==>
    ss.sym_base.as_pc = cs.as_pc /\
    LIST_REL (\sv w. sval_conc (SND (compute_label_offsets p)) sv = SOME w)
      ss.sym_stack cs.as_stack` by
    (rpt strip_tac >> fs[asmSymBridgeTheory.asm_sym_rel_def]) >>
  `!cs ss inst cs'. asm_sym_rel p env cs ss /\ asm_block_at p cs.as_pc [inst] /\
    asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p) inst cs = AsmOK cs' /\
    (!msg. sym_step p env inst ss <> SymBad msg) ==>
    ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss'` by
    (rpt strip_tac >> irule sym_single_step_replay_safe >> metis_tac[]) >>
  drule_all (Q.INST [`allow_own` |-> `F`, `R` |-> `asm_sym_rel p env`,
    `slo` |-> `SND (compute_label_offsets p)`]
    sym_named_numeric_source_emit_core |>
    PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES]) >>
  simp[]
QED

Theorem sym_emit_run_endpoint_mode_conditional:
  (!n cs ss ss'. R cs ss /\ sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (build_offset_to_pc p) p n cs = AsmOK cs' /\ R cs' ss') /\
  R cs ss /\ sym_steps_mode allow_own p env own n ss = SymOK ss' /\
  asm_steps lo (build_offset_to_pc p) p n cs = AsmOK cs' ==>
  R cs' ss'
Proof
  metis_tac[asmSemTheory.asm_result_11]
QED

Theorem sym_emit_run_endpoint:
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_steps p env n ss = SymOK ss' /\
  asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
    p n cs = AsmOK cs' ==>
  asm_sym_rel p env cs' ss'
Proof
  strip_tac >>
  irule (Q.INST [`allow_own` |-> `F`, `own` |-> `[]`]
    sym_emit_run_endpoint_mode_conditional) >>
  simp[sym_steps_mode_def] >> metis_tac[asm_sym_steps_lockstep]
QED

Theorem sym_initial_fmp_source_emit_core:
  (!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' /\
    asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' ==>
    R cs' ss') /\
  R cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  inst.inst_opcode = INITIAL_FMP /\ inst.inst_outputs = [x] /\
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  qs = ps with ps_stack := stack_push (Var x) ps.ps_stack /\
  asm_block_at p ss.sym_base.as_pc [AsmPush (encode_num_bytes initial_fmp)] /\
  asm_steps slo (build_offset_to_pc p) p 1 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  strip_tac >>
  drule (Q.SPECL [`allow_own`, `own`] sym_initial_fmp_run_mode) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `sym_steps_mode allow_own p env own 1 ss = SymOK final` >>
  qexists `final` >> simp[] >>
  conj_tac >- metis_tac[] >>
  simp[Abbr `final`] >>
  `op_kind_ok fn ret (Var x) (Val (n2w initial_fmp))` by
    (irule ordinary_output_kind >> simp[] >> qexists `inst` >> simp[]) >>
  fs[sym_kinds_ok_def, stackModelTheory.stack_push_def, SNOC_APPEND,
     REVERSE_APPEND] >> metis_tac[]
QED

Theorem sym_initial_fmp_source_emit:
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  inst.inst_opcode = INITIAL_FMP /\ inst.inst_outputs = [x] /\
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  qs = ps with ps_stack := stack_push (Var x) ps.ps_stack /\
  asm_block_at p ss.sym_base.as_pc [AsmPush (encode_num_bytes initial_fmp)] /\
  asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
    p 1 cs = AsmOK cs' ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  strip_tac >> gvs[] >>
  irule (SRULE [sym_steps_mode_def]
    (Q.INST [`allow_own` |-> `F`, `own` |-> `[]`,
             `R` |-> `asm_sym_rel p env`]
      sym_initial_fmp_source_emit_core)) >>
  simp[] >> metis_tac[sym_emit_run_endpoint]
QED

Theorem sym_assert_prepared_nonzero_core_at:
  (inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
  step_inst fuel ctx inst vs = OK vs' /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) ==>
  ?w tail. ss.sym_stack = Val w :: tail /\ w <> 0w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all genBlockSimTheory.step_inst_assert_ok >> strip_tac >>
  `eval_operands (REVERSE inst.inst_operands) vs =
     SOME (TAKE (LENGTH inst.inst_operands) cs.as_stack)` by
    (irule ordinary_prepared_source_evaluation >> simp[] >>
     qexistsl [`fn`, `inst`, `vlo`, `m`, `ps`, `ra`, `residual`] >> fs[]) >>
  `EVERY (\op. ~is_label_operand op) inst.inst_operands` by
    (`label_positions_ok inst` by
       (irule djmpStepFactsTheory.fn_shape_ok_at_label_positions >> simp[] >>
        conj_tac >- (qpat_x_assum `inst.inst_opcode = ASSERT \/ _` strip_assume_tac >> simp[]) >>
        qexistsl [`fn`, `sh`] >> simp[]) >>
     irule label_positions_ok_other >> fs[]) >>
  `LENGTH inst.inst_operands <= LENGTH ss.sym_stack /\
   EVERY (\sv. ?w. sv = Val w) (TAKE (LENGTH inst.inst_operands) ss.sym_stack)` by
    (irule ordinary_prepared_selected_numeric_mode_at >>
     qexistsl [`allow_own`, `cplan`, `ctx`, `fn`, `inst`, `ps`, `residual`, `ret`, `sh`, `srest`] >>
     qpat_x_assum `inst.inst_opcode = ASSERT \/ _` strip_assume_tac >>
     Cases_on `allow_own` >> fs[EVERY_MEM]) >>
  drule_all asm_sym_numeric_take_core >>
  fs[venomStateTheory.eval_operands_def] >>
  Cases_on `ss.sym_stack` >> gvs[venomStateTheory.eval_operands_def] >>
  strip_tac >> gvs[]
QED

Theorem sym_assert_prepared_nonzero_core =
  PURE_REWRITE_RULE [sym_kinds_ok_at_o1, fn_shape_ok_at_o1,
    label_flow_own_ok_at_o1, REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`] sym_assert_prepared_nonzero_core_at)

Theorem sym_assert_prepared_nonzero:
  (inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
  step_inst fuel ctx inst vs = OK vs' /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_sym_rel p env cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) ==>
  ?w tail. ss.sym_stack = Val w :: tail /\ w <> 0w
Proof
  strip_tac >>
  `LIST_REL (\sv w. sval_conc (SND (compute_label_offsets p)) sv = SOME w)
    ss.sym_stack cs.as_stack` by fs[asmSymBridgeTheory.asm_sym_rel_def] >>
  (metis_tac[Q.INST [`allow_own` |-> `F`] sym_assert_prepared_nonzero_core |>
    SIMP_RULE std_ss []])
QED

Theorem sym_emit_kinds_pop_at:
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  ss'.sym_stack = DROP k ss.sym_stack /\ k <= LENGTH ps.ps_stack /\
  qs = ps with ps_stack := stack_pop k ps.ps_stack ==>
  sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  strip_tac >> irule sym_emit_kinds_numeric_result_at >>
  qexistsl [`k`, `[]`, `ps`, `ss`, `[]`] >>
  simp[rich_listTheory.BUTLASTN_TAKE_UNCOND, rich_listTheory.DROP_REVERSE,
       stackModelTheory.stack_pop_def]
QED

Theorem sym_emit_kinds_pop:
  sym_kinds_ok cplan fn ret srest ps ss /\
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  ss'.sym_stack = DROP k ss.sym_stack /\ k <= LENGTH ps.ps_stack /\
  qs = ps with ps_stack := stack_pop k ps.ps_stack ==>
  sym_kinds_ok cplan fn ret srest qs ss'
Proof
  mp_tac (Q.INST [`sh` |-> `ShapeO1`] sym_emit_kinds_pop_at) >> simp[]
QED

Theorem sym_assert_source_emit_endpoint_core:
  (!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' /\
    asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' ==> R cs' ss') /\
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  (inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
  step_inst fuel ctx inst vs = OK vs' /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  qs = ps with ps_stack := stack_pop 1 ps.ps_stack /\
  (inst.inst_opcode = ASSERT ==>
    asm_block_at p ss.sym_base.as_pc
      [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"]) /\
  (inst.inst_opcode = ASSERT_UNREACHABLE ==>
    asm_block_at p ss.sym_base.as_pc
      [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] /\
    INDEX_OF (AsmLabel lbl) p = SOME (ss.sym_base.as_pc + 3)) /\
  asm_steps slo (build_offset_to_pc p) p 3 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 3 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack` by
    metis_tac[] >>
  `?w tail. ss.sym_stack = Val w :: tail /\ w <> 0w` by
    (drule_all sym_assert_prepared_nonzero_core >> simp[]) >>
  `1 <= LENGTH ps.ps_stack` by
    (drule_all genBlockSimTheory.step_inst_assert_ok >> strip_tac >> simp[]) >>
  `?final. sym_steps_mode allow_own p env own 3 ss = SymOK final /\
      final.sym_mem_labels = ss.sym_mem_labels /\
      final.sym_stack = DROP 1 ss.sym_stack` by
    (Cases_on `inst.inst_opcode = ASSERT` >> fs[]
     >- (drule_all (Q.SPECL [`allow_own`, `own`] sym_assert_success_run_mode) >> simp[]) >>
     qpat_x_assum `inst.inst_opcode = ASSERT_UNREACHABLE ==> _`
       (mp_tac) >> simp[] >> strip_tac >>
     drule_all (Q.SPECL [`allow_own`, `own`] sym_assert_unreachable_success_run_mode) >> simp[]) >>
  qexists `final` >> simp[] >> conj_tac
  >- metis_tac[] >>
  irule sym_emit_kinds_pop >> metis_tac[]
QED

Theorem sym_assert_source_emit_core:
  (!cs ss. R cs ss ==>
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack) /\
  (!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' /\
    asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' ==> R cs' ss') /\
  (inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
  step_inst fuel ctx inst vs = OK vs' /\ opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  qs = ps with ps_stack := stack_pop 1 ps.ps_stack /\
  (inst.inst_opcode = ASSERT ==>
    asm_block_at p ss.sym_base.as_pc
      [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"]) /\
  (inst.inst_opcode = ASSERT_UNREACHABLE ==>
    asm_block_at p ss.sym_base.as_pc
      [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] /\
    INDEX_OF (AsmLabel lbl) p = SOME (ss.sym_base.as_pc + 3)) /\
  asm_steps slo (build_offset_to_pc p) p 3 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 3 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack` by metis_tac[] >>
  drule_all sym_assert_source_emit_endpoint_core >> simp[]
QED

Theorem sym_assert_source_emit:
  (inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
  step_inst fuel ctx inst vs = OK vs' /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  qs = ps with ps_stack := stack_pop 1 ps.ps_stack /\
  (inst.inst_opcode = ASSERT ==>
    asm_block_at p ss.sym_base.as_pc
      [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"]) /\
  (inst.inst_opcode = ASSERT_UNREACHABLE ==>
    asm_block_at p ss.sym_base.as_pc
      [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] /\
    INDEX_OF (AsmLabel lbl) p = SOME (ss.sym_base.as_pc + 3)) /\
  asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
    p 3 cs = AsmOK cs' ==>
  ?ss'. sym_steps p env 3 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`allow_own` |-> `F`, `own` |-> `[]`,
                  `R` |-> `asm_sym_rel p env`,
                  `slo` |-> `SND (compute_label_offsets p)`, `vlo` |-> `lo`]
    sym_assert_source_emit_core) >>
  simp[sym_steps_mode_def] >> disch_then irule >>
  simp[] >> conj_tac
  >- simp[asmSymBridgeTheory.asm_sym_rel_def] >>
  metis_tac[sym_emit_run_endpoint]
QED

Theorem sym_bump_prepared_numeric_at:
  inst.inst_opcode = BUMP /\ inst.inst_operands = [base_op; size_op] /\
  ssa_form fn /\ opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\
  fn_shape_ok_at sh fn /\ MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ inst.inst_operands ==>
  ?delta fmp tail. ss.sym_stack = Val delta :: Val fmp :: tail
Proof
  strip_tac >>
  `EVERY (\op. ~is_label_operand op) inst.inst_operands` by
    (`label_positions_ok inst` by
       (irule djmpStepFactsTheory.fn_shape_ok_at_label_positions >> simp[] >>
        qexistsl [`fn`, `sh`] >> simp[]) >>
     irule label_positions_ok_other >> simp[]) >>
  `2 <= LENGTH ss.sym_stack /\
   EVERY (\sv. ?w. sv = Val w) (TAKE 2 ss.sym_stack)` by
    (`LENGTH inst.inst_operands <= LENGTH ss.sym_stack /\
      EVERY (\sv. ?w. sv = Val w)
        (TAKE (LENGTH inst.inst_operands) ss.sym_stack)` by
       (irule ordinary_prepared_selected_numeric_mode_at >>
        qexistsl [`allow_own`, `cplan`, `ctx`, `fn`, `inst`, `ps`, `residual`, `ret`, `sh`, `srest`] >>
        Cases_on `allow_own` >> fs[EVERY_MEM]) >> gvs[]) >>
  drule_all numeric_prefix_two >> simp[]
QED

Theorem sym_bump_source_emit_core_at:
  (!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' /\
    asm_steps slo o2pc p n cs = AsmOK cs' ==> R cs' ss') /\
  inst.inst_opcode = BUMP /\ inst.inst_operands = [base_op; size_op] /\
  inst.inst_outputs = [ptr; next] /\ ssa_form fn /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  qs = ps with ps_stack := stack_push (Var next)
    (stack_push (Var ptr) (stack_pop 2 ps.ps_stack)) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] /\
  asm_steps slo o2pc p 2 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 2 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  strip_tac >>
  drule_all sym_bump_prepared_numeric_at >> strip_tac >>
  rename1 `ss.sym_stack = Val delta :: Val fmp :: tail` >>
  drule_all sym_bump_success_run >> disch_then (qspec_then `env` assume_tac) >>
  drule_then (qspecl_then [`sh`, `own`, `allow_own`] assume_tac)
    sym_steps_at_from_canonical >>
  qmatch_asmsub_abbrev_tac `sym_steps_mode_at sh allow_own p env own 2 ss = SymOK final` >>
  qexists `final` >> simp[] >> conj_tac
  >- metis_tac[] >>
  conj_tac >- simp[Abbr `final`] >>
  irule sym_emit_kinds_numeric_result_at >>
  qexistsl [`2`, `[Var next; Var ptr]`, `ps`, `ss`, `[fmp + delta; fmp]`] >>
  simp[Abbr `final`] >> conj_tac
  >- (simp[stackModelTheory.stack_push_def, SNOC_APPEND, REVERSE_APPEND,
           stackModelTheory.stack_pop_def, rich_listTheory.DROP_REVERSE,
           rich_listTheory.BUTLASTN_TAKE_UNCOND, TAKE_APPEND1]) >>
  conj_tac >> irule symInstKindsTheory.ordinary_output_kind_at >> simp[] >>
  qexists `inst` >> Cases_on `sh` >> simp[ptr_output_inst_at_def]
QED

Theorem sym_bump_source_emit_core =
  PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1,
    fn_shape_ok_at_o1, label_flow_own_ok_at_o1, REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`] sym_bump_source_emit_core_at)

Theorem sym_bump_source_emit_mode_conditional_at:
  (!n cs ss ss'. R cs ss /\ sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps slo o2pc p n cs = AsmOK cs' /\ R cs' ss') /\
  inst.inst_opcode = BUMP /\ inst.inst_operands = [base_op; size_op] /\
  inst.inst_outputs = [ptr; next] /\ ssa_form fn /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  qs = ps with ps_stack := stack_push (Var next)
    (stack_push (Var ptr) (stack_pop 2 ps.ps_stack)) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] /\
  asm_steps slo o2pc p 2 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 2 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' /\
    asm_steps slo o2pc p n cs = AsmOK cs' ==> R cs' ss'` by
    (rpt strip_tac >> first_x_assum drule >>
     disch_then drule >> strip_tac >> gvs[]) >>
  drule_all sym_bump_source_emit_core_at >> simp[]
QED

Theorem sym_bump_source_emit_mode_conditional =
  PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1,
    fn_shape_ok_at_o1, label_flow_own_ok_at_o1, REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`] sym_bump_source_emit_mode_conditional_at)

Theorem sym_bump_source_emit:
  inst.inst_opcode = BUMP /\ inst.inst_operands = [base_op; size_op] /\
  inst.inst_outputs = [ptr; next] /\ ssa_form fn /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  qs = ps with ps_stack := stack_push (Var next)
    (stack_push (Var ptr) (stack_pop 2 ps.ps_stack)) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] /\
  asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
    p 2 cs = AsmOK cs' ==>
  ?ss'. sym_steps p env 2 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `F`, `own` |-> `[]`,
                  `R` |-> `asm_sym_rel p env`,
                  `slo` |-> `SND (compute_label_offsets p)`]
    sym_bump_source_emit_core) >>
  simp[sym_steps_mode_def] >> disch_then irule >>
  simp[] >> metis_tac[sym_emit_run_endpoint]
QED

Theorem istore_source_range:
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  eval_operand dst vs = SOME off /\ eval_operand value vs = SOME w ==>
  MEM (w2n off,32) (source_memory_write_ranges inst vs)
Proof
  simp[source_memory_write_ranges_def, fixed_source_write_range_def]
QED

Theorem sym_istore_prepared_safe_core_at:
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  context_source_memory_writes_disjoint cplan inst vs ==>
  ?w off tail. ss.sym_stack = Val w :: Val off :: tail /\
    (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n off) 32 b)
Proof
  strip_tac >>
  `eval_operands (REVERSE inst.inst_operands) vs =
     SOME (TAKE (LENGTH inst.inst_operands) cs.as_stack)` by
    (irule ordinary_prepared_source_evaluation >> simp[] >>
     qexistsl [`fn`, `inst`, `vlo`, `m`, `ps`, `ra`, `residual`] >> simp[]) >>
  `EVERY (\op. ~is_label_operand op) inst.inst_operands` by
    (`label_positions_ok inst` by
       (irule djmpStepFactsTheory.fn_shape_ok_at_label_positions >> simp[] >>
        qexistsl [`fn`, `sh`] >> simp[]) >>
     irule label_positions_ok_other >> simp[]) >>
  `LENGTH inst.inst_operands <= LENGTH ss.sym_stack /\
   EVERY (\sv. ?w. sv = Val w) (TAKE (LENGTH inst.inst_operands) ss.sym_stack)` by
    (irule ordinary_prepared_selected_numeric_mode_at >>
     qexistsl [`allow_own`, `cplan`, `ctx`, `fn`, `inst`, `ps`, `residual`, `ret`, `sh`, `srest`] >>
     Cases_on `allow_own` >> fs[EVERY_MEM]) >>
  `TAKE 2 ss.sym_stack = MAP Val (TAKE 2 cs.as_stack)` by
    (irule asm_sym_numeric_take_core >> gvs[] >> metis_tac[]) >>
  `2 <= LENGTH ss.sym_stack /\
   EVERY (\sv. ?w. sv = Val w) (TAKE 2 ss.sym_stack)` by gvs[] >>
  drule_all numeric_prefix_two >> strip_tac >>
  rename1 `ss.sym_stack = Val w :: Val off :: tail` >>
  qexistsl [`w`, `off`, `tail`] >> simp[] >>
  `eval_operand value vs = SOME w /\ eval_operand dst vs = SOME off` by
    (gvs[venomStateTheory.eval_operands_def, AllCaseEqs()] >>
     gvs[listTheory.MAP_EQ_CONS, listTheory.MAP_EQ_NIL]) >>
  rpt strip_tac >>
  `b NOTIN FDOM ss.sym_mem_labels` by
    (irule source_write_byte_no_labels >>
     qexistsl [`cplan`, `inst`, `(w2n off,32)`, `vs`] >>
     simp[byte_in_memory_range_def, in_mem_range_def] >>
     conj_tac >- fs[sym_kinds_ok_at_def] >>
     conj_tac >- (irule istore_source_range >> metis_tac[]) >>
     fs[in_mem_range_def]) >> fs[]
QED

Theorem sym_istore_prepared_safe_core =
  PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1,
    fn_shape_ok_at_o1, label_flow_own_ok_at_o1, REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`] sym_istore_prepared_safe_core_at)

Theorem sym_istore_prepared_safe:
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_sym_rel p env cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  context_source_memory_writes_disjoint cplan inst vs ==>
  ?w off tail. ss.sym_stack = Val w :: Val off :: tail /\
    (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n off) 32 b)
Proof
  strip_tac >>
  `LIST_REL (\sv w. sval_conc (SND (compute_label_offsets p)) sv = SOME w)
    ss.sym_stack cs.as_stack` by fs[asmSymBridgeTheory.asm_sym_rel_def] >>
  drule_all (Q.INST [`allow_own` |-> `F`] sym_istore_prepared_safe_core |>
    SIMP_RULE std_ss []) >> simp[]
QED

Theorem sym_istore_source_emit_endpoint_core[local]:
  (!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' /\
    asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' ==> R cs' ss') /\
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  qs = ps with ps_stack := stack_pop 2 ps.ps_stack /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] /\
  asm_steps slo (build_offset_to_pc p) p 2 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 2 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?w off tail. ss.sym_stack = Val w :: Val off :: tail /\
     (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n off) 32 b)` by
    (drule_all sym_istore_prepared_safe_core >> simp[]) >>
  drule_all (Q.SPECL [`allow_own`, `own`] sym_istore_success_run_mode) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `sym_steps_mode allow_own p env own 2 ss = SymOK final` >>
  qexists `final` >> simp[] >> conj_tac
  >- metis_tac[] >>
  conj_tac >- simp[Abbr `final`] >>
  irule sym_emit_kinds_pop >>
  qexistsl [`2`, `ps`, `ss`] >> simp[Abbr `final`]
QED

Theorem sym_istore_source_emit_mode_conditional:
  (!n cs ss ss'. R cs ss /\ sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' /\ R cs' ss') /\
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  qs = ps with ps_stack := stack_pop 2 ps.ps_stack /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] /\
  asm_steps slo (build_offset_to_pc p) p 2 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 2 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' /\
    asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' ==> R cs' ss'` by
    (rpt strip_tac >> first_x_assum drule >>
     disch_then drule >> strip_tac >> gvs[]) >>
  drule_all sym_istore_source_emit_endpoint_core >> simp[]
QED

Theorem sym_istore_source_emit_core:
  (!cs ss. R cs ss ==>
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack) /\
  (!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' /\
    asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' ==> R cs' ss') /\
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  qs = ps with ps_stack := stack_pop 2 ps.ps_stack /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] /\
  asm_steps slo (build_offset_to_pc p) p 2 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 2 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack` by
    metis_tac[] >>
  drule_all sym_istore_source_emit_endpoint_core >> simp[]
QED

Theorem sym_istore_source_emit:
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  qs = ps with ps_stack := stack_pop 2 ps.ps_stack /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] /\
  asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
    p 2 cs = AsmOK cs' ==>
  ?ss'. sym_steps p env 2 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `F`, `own` |-> `[]`,
                  `R` |-> `asm_sym_rel p env`,
                  `slo` |-> `SND (compute_label_offsets p)`, `vlo` |-> `lo`]
    sym_istore_source_emit_core) >>
  simp[sym_steps_mode_def] >> disch_then irule >>
  simp[] >> conj_tac
  >- simp[asmSymBridgeTheory.asm_sym_rel_def] >>
  metis_tac[sym_emit_run_endpoint]
QED

Theorem sym_log_source_emit_core_at:
  (!cs ss. R cs ss ==>
    ss.sym_base.as_pc = cs.as_pc /\
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack) /\
  (!cs ss inst cs'. R cs ss /\ asm_block_at p cs.as_pc [inst] /\
    asm_step slo o2pc inst cs = AsmOK cs' /\
    (!msg. (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own inst ss
            else if allow_own then sym_step_own p env own inst ss
            else sym_step p env inst ss) <> SymBad msg) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss') /\
  inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: selected /\
  LENGTH selected = w2n tc + 2 /\ REVERSE selected = off :: len :: topics /\
  ALOOKUP log_table name = SOME (w2n tc) /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\
  fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  venom_asm_rel vlo qs vsout cs' /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs /\
  qs = ps with ps_stack := stack_pop (LENGTH selected) ps.ps_stack /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step slo o2pc (AsmOp name) cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM name ["LOG0"; "LOG1"; "LOG2"; "LOG3"; "LOG4"] /\
   asm_op_arity name = LENGTH selected /\
   ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
   ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODECOPY"; "CODESIZE"]` by
    (qpat_x_assum `ALOOKUP log_table name = _` mp_tac >>
     simp[log_table_def, AllCaseEqs()] >> rpt strip_tac >>
     simp[asm_op_arity_def, asm_op_arity_table_def] >>
     simp[dup_table_def] >> simp[swap_table_def] >> gvs[]) >>
  `EVERY (\op. ~is_label_operand op) inst.inst_operands` by
    (`label_positions_ok inst` by
       (irule djmpStepFactsTheory.fn_shape_ok_at_label_positions >> simp[] >>
        qexistsl [`fn`, `sh`] >> simp[]) >>
     irule label_positions_ok_other >> simp[]) >>
  `eval_operands (REVERSE selected) vs =
     SOME (TAKE (LENGTH selected) cs.as_stack)` by
    (irule ordinary_prepared_source_evaluation >> simp[] >>
     qexistsl [`fn`, `inst`, `vlo`, `m`, `ps`, `ra`, `residual`] >> fs[MEM]) >>
  `LENGTH selected <= LENGTH ss.sym_stack /\
   EVERY (\sv. ?w. sv = Val w) (TAKE (LENGTH selected) ss.sym_stack)` by
    (irule ordinary_prepared_selected_numeric_mode_at >>
     qexistsl [`allow_own`, `cplan`, `ctx`, `fn`, `inst`, `ps`, `residual`, `ret`, `sh`, `srest`] >>
     Cases_on `allow_own` >> fs[EVERY_MEM, MEM]) >>
  `!b. b IN FDOM ss.sym_mem_labels ==>
    ~asm_op_mem_reads name (TAKE (LENGTH selected) cs.as_stack) b /\
    ~asm_op_mem_writes name (TAKE (LENGTH selected) cs.as_stack) b` by
    (ho_match_mp_tac source_footprint_symbolic_memory_safe >> simp[] >>
     conj_tac >- fs[sym_kinds_ok_at_def] >>
     conj_tac >- (rpt strip_tac >> disj1_tac >>
       irule log_source_read_coverage >> metis_tac[]) >>
     fs[MEM] >> simp[asm_op_mem_writes_def]) >>
  `LENGTH selected <= LENGTH ps.ps_stack` by simp[] >>
  `qs.ps_spilled = ps.ps_spilled /\
   REVERSE qs.ps_stack = [] ++ DROP (LENGTH selected) (REVERSE ps.ps_stack)` by
    simp[stackModelTheory.stack_pop_def, rich_listTheory.DROP_REVERSE,
         rich_listTheory.BUTLASTN_TAKE_UNCOND] >>
  `LENGTH cs'.as_stack + LENGTH selected = LENGTH cs.as_stack + LENGTH ([]:operand list)` by
    (irule sym_emit_concrete_output_count >>
     qexistsl [`vlo`, `ps`, `qs`, `frame_view fn ra vs with vs_memory := m`, `vsout`] >>
     gvs[]) >>
  irule sym_prepared_numeric_emit_core_at >> simp[] >>
  qexistsl [`cs`, `name`, `o2pc`, `[]`, `ps`, `slo`] >> simp[] >> gvs[MEM] >> metis_tac[]
QED

Theorem sym_log_source_emit_core =
  PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1,
    fn_shape_ok_at_o1, label_flow_own_ok_at_o1, TypeBase.distinct_of ``:shape_level``,
    AND_CLAUSES, COND_CLAUSES, REFL_CLAUSE]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`]
      sym_log_source_emit_core_at)


Theorem sym_log_source_emit:
  inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: selected /\
  LENGTH selected = w2n tc + 2 /\ REVERSE selected = off :: len :: topics /\
  ALOOKUP log_table name = SOME (w2n tc) /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  venom_asm_rel lo qs vsout cs' /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs /\
  qs = ps with ps_stack := stack_pop (LENGTH selected) ps.ps_stack /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (AsmOp name) cs = AsmOK cs' ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!cs ss. asm_sym_rel p env cs ss ==>
    ss.sym_base.as_pc = cs.as_pc /\
    LIST_REL (\sv w. sval_conc (SND (compute_label_offsets p)) sv = SOME w)
      ss.sym_stack cs.as_stack` by
    (rpt strip_tac >> fs[asmSymBridgeTheory.asm_sym_rel_def]) >>
  `!cs ss inst cs'. asm_sym_rel p env cs ss /\ asm_block_at p cs.as_pc [inst] /\
    asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p) inst cs = AsmOK cs' /\
    (!msg. sym_step p env inst ss <> SymBad msg) ==>
    ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss'` by
    (rpt strip_tac >> irule sym_single_step_replay_safe >> metis_tac[]) >>
  drule_all (Q.INST [`allow_own` |-> `F`, `R` |-> `asm_sym_rel p env`,
    `slo` |-> `SND (compute_label_offsets p)`]
    sym_log_source_emit_core |>
    PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES]) >> simp[]
QED

Theorem sym_codecopy_data_safe:
  ss.sym_stack = Val dst :: Lab l d :: Val sz :: tail /\
  sym_data_label p env l /\ sym_delta_ok d ==>
  !msg. sym_step p env (AsmOp "CODECOPY") ss <> SymBad msg
Proof
  strip_tac >> simp[sym_step_def, sym_step_op_def, sym_codecopy_def] >>
  Cases_on `asm_copy_to_mem (DROP d (env ' l))
    (ss.sym_base with as_stack := [dst; 0w; sz])` >> simp[sym_lift_def]
QED

Theorem sym_codecopy_data_result:
  ss.sym_stack = Val dst :: Lab l d :: Val sz :: tail /\
  sym_data_label p env l /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~in_mem_range (w2n dst) (w2n sz) b) /\
  sym_step p env (AsmOp "CODECOPY") ss = SymOK ss' ==>
  ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail
Proof
  strip_tac >>
  `mem_labels_clear ss.sym_mem_labels (in_mem_range (w2n dst) (w2n sz)) =
    ss.sym_mem_labels` by (irule mem_labels_clear_disjoint >> simp[]) >>
  Cases_on `sym_delta_ok d` >>
  gvs[sym_step_def, sym_step_op_def, sym_codecopy_def, asm_copy_to_mem_def,
      sym_lift_def, asm_next_def]
QED

Theorem sym_prepared_selected_kinds:
  sym_kinds_ok cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected ==>
  LENGTH selected <= LENGTH ss.sym_stack /\
  LIST_REL (op_kind_ok fn ret) (REVERSE selected)
    (TAKE (LENGTH selected) ss.sym_stack)
Proof
  simp[sym_kinds_ok_def] >> rpt strip_tac >>
  `LENGTH top = LENGTH residual + LENGTH selected` by
    metis_tac[LIST_REL_LENGTH, LENGTH_REVERSE, LENGTH_APPEND]
  >- simp[] >>
  drule rich_listTheory.EVERY2_TAKE >>
  disch_then (qspec_then `LENGTH selected` mp_tac) >>
  simp[REVERSE_APPEND, TAKE_APPEND1, TAKE_LENGTH_TOO_LONG]
QED

Theorem codecopy_source_flow_mode:
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; src; sz] ==>
  (case sh of
     ShapeO1 => src = Label "runtime_begin" \/ (?x. src = Var x /\ code_end_var fn x) \/
       (allow_own /\ ~is_label_operand src /\
        !x. src = Var x ==> ~code_end_var fn x /\ ~retpc_var fn x)
   | ShapeO2 => (?l. src = Label l) \/ (?x l z. src = Var x /\ data_ptr_var fn l z x) \/
       (allow_own /\ ~is_label_operand src /\
        !x. src = Var x ==> ~data_ptr_at sh fn x /\ ~retpc_var fn x)) /\
  (!x. dst = Var x \/ sz = Var x ==> ~data_ptr_at sh fn x)
Proof
  Cases_on `sh` >> Cases_on `allow_own`
  >- (simp[codegenSymOwnRelTheory.label_flow_own_ok_def] >>
      rpt strip_tac >> first_x_assum drule_all >> simp[MEM] >> metis_tac[])
  >- (simp[label_flow_ok_def] >>
      rpt strip_tac >> first_x_assum drule_all >> simp[MEM] >> metis_tac[])
  >- (simp[label_flow_own_ok_at_def, data_ptr_at_def] >>
      rpt strip_tac >>
      qpat_x_assum `!fn inst. _ ==> _` (qspecl_then [`fn`, `inst`] mp_tac) >>
      simp[MEM] >> metis_tac[])
  >> simp[]
QED

Theorem codecopy_source_flow:
  label_flow_ok ctx /\ MEM fn ctx.ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = CODECOPY /\
  inst.inst_operands = [dst; src; sz] ==>
  (src = Label "runtime_begin" \/ ?x. src = Var x /\ code_end_var fn x) /\
  (!x. dst = Var x \/ sz = Var x ==> ~code_end_var fn x)
Proof
  mp_tac (Q.INST [`sh` |-> `ShapeO1`, `allow_own` |-> `F`] codecopy_source_flow_mode) >>
  simp[] >> metis_tac[]
QED

Theorem codecopy_source_numeric_kind_mode:
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; src; sz] /\
  (case sh of ShapeO1 => label_positions_ok inst | ShapeO2 => o2_label_positions_ok inst) /\
  (op = dst \/ op = sz) ==>
  (op_kind_ok_at sh fn ret op sv <=> ?w. sv = Val w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_label_operand op` by
    (qpat_x_assum `case sh of ShapeO1 => label_positions_ok inst | ShapeO2 => o2_label_positions_ok inst` mp_tac >>
     qpat_assum `inst.inst_opcode = CODECOPY` (fn opcode_th =>
       qpat_assum `inst.inst_operands = _` (fn ops_th =>
         qpat_assum `op = dst \/ op = sz` mp_tac >>
         Cases_on `sh` >> Cases_on `src` >>
         simp[opcode_th, ops_th, Once o2_label_positions_ok_def] >>
         simp[opcode_th, ops_th, Once unitShapeDefsTheory.label_positions_ok_def,
              stackPlanTypesTheory.is_label_operand_def])) >>
     metis_tac[]) >>
  drule_all codecopy_source_flow_mode >> strip_tac >>
  `!x. op = Var x ==> ~retpc_var fn x /\ ~data_ptr_at sh fn x` by
    (gen_tac >> disch_tac >> conj_tac
     >- (irule frameViewFactsTheory.ordinary_operand_not_retpc >> simp[] >>
         qexists `inst` >> fs[MEM] >> metis_tac[]) >>
     metis_tac[]) >>
  Cases_on `sh` >> Cases_on `op` >>
  gvs[op_kind_ok_at_def, op_kind_ok_def, stackPlanGenTheory.dead_stack_marker_def,
      stackPlanTypesTheory.is_label_operand_def]
QED

Theorem codecopy_source_numeric_kind:
  opaque_use_ok fn /\ label_flow_ok ctx /\ MEM fn ctx.ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = CODECOPY /\
  inst.inst_operands = [dst; src; sz] /\ label_positions_ok inst /\
  (op = dst \/ op = sz) ==>
  (op_kind_ok fn ret op sv <=> ?w. sv = Val w)
Proof
  mp_tac (Q.INST [`sh` |-> `ShapeO1`, `allow_own` |-> `F`] codecopy_source_numeric_kind_mode) >>
  simp[]
QED

Theorem codecopy_source_kind_mode:
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; src; sz] /\
  retpc_shape_ok fn /\ (sh = ShapeO2 ==> src <> dead_stack_marker) /\
  op_kind_ok_at sh fn ret src sv ==>
  case sh of
    ShapeO1 => (?d. sv = Lab "code_end" d) \/ sv = Lab "runtime_begin" 0 \/
      (allow_own /\ ?w. sv = Val w)
  | ShapeO2 => (?l d. sv = Lab l d) \/ (allow_own /\ ?w. sv = Val w)
Proof
  strip_tac >> drule_all codecopy_source_flow_mode >> strip_tac >>
  Cases_on `sh`
  >- (gvs[op_kind_ok_def, stackPlanGenTheory.dead_stack_marker_def,
          code_end_var_not_retpc_var, stackPlanTypesTheory.is_label_operand_def] >>
      Cases_on `src` >> gvs[stackPlanTypesTheory.is_label_operand_def] >>
      metis_tac[]) >>
  Cases_on `src` >>
  gvs[op_kind_ok_at_def, stackPlanTypesTheory.is_label_operand_def,
      stackPlanGenTheory.dead_stack_marker_def, data_ptr_at_def] >>
  metis_tac[data_ptr_var_not_retpc_var]
QED

Theorem codecopy_source_label_kind:
  label_flow_ok ctx /\ MEM fn ctx.ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = CODECOPY /\
  inst.inst_operands = [dst; src; sz] /\ retpc_shape_ok fn /\
  op_kind_ok fn ret src sv ==>
  (?d. sv = Lab "code_end" d) \/ sv = Lab "runtime_begin" 0
Proof
  mp_tac (Q.INST [`sh` |-> `ShapeO1`, `allow_own` |-> `F`] codecopy_source_kind_mode) >>
  simp[]
QED

Theorem sym_codecopy_prepared_layout_mode:
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; src; sz] /\
  (case sh of ShapeO1 => label_positions_ok inst | ShapeO2 => o2_label_positions_ok inst) /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ [sz; src; dst] ==>
  ?dw sw nw tail. ss.sym_stack = Val dw :: sw :: Val nw :: tail /\
    op_kind_ok_at sh fn ret src sw
Proof
  strip_tac >>
  `!sv. (op_kind_ok_at sh fn ret dst sv <=> ?w. sv = Val w) /\
        (op_kind_ok_at sh fn ret sz sv <=> ?w. sv = Val w)` by
    (gen_tac >> conj_tac >> irule codecopy_source_numeric_kind_mode >> metis_tac[]) >>
  gvs[sym_kinds_ok_at_def, REVERSE_APPEND, LIST_REL_SPLIT1, LIST_REL_CONS1]
QED

Theorem sym_codecopy_prepared_layout:
  opaque_use_ok fn /\ label_flow_ok ctx /\ MEM fn ctx.ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = CODECOPY /\
  inst.inst_operands = [dst; src; sz] /\ label_positions_ok inst /\
  retpc_shape_ok fn /\ sym_kinds_ok cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ [sz; src; dst] ==>
  ?dw sw nw tail. ss.sym_stack = Val dw :: sw :: Val nw :: tail /\
    ((?d. sw = Lab "code_end" d) \/ sw = Lab "runtime_begin" 0)
Proof
  strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`sh` |-> `ShapeO1`, `allow_own` |-> `F`] sym_codecopy_prepared_layout_mode)) >>
  strip_tac >> drule_all codecopy_source_label_kind >> metis_tac[]
QED

Theorem asm_sym_codecopy_values:
  asm_sym_rel p env cs ss /\
  ss.sym_stack = Val dw :: sw :: Val nw :: tail /\
  eval_operands [dst; src; sz] vs = SOME (TAKE 3 cs.as_stack) ==>
  eval_operand dst vs = SOME dw /\ eval_operand sz vs = SOME nw /\
  IS_SOME (eval_operand src vs)
Proof
  strip_tac >>
  `LIST_REL (\sv w. sval_conc (SND (compute_label_offsets p)) sv = SOME w)
     ss.sym_stack cs.as_stack` by fs[asmSymBridgeTheory.asm_sym_rel_def] >>
  drule_all asm_sym_codecopy_decode >> simp[]
QED

Theorem codecopy_source_range:
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; src; sz] /\
  eval_operand dst vs = SOME dw /\ eval_operand sz vs = SOME nw /\
  IS_SOME (eval_operand src vs) ==>
  MEM (w2n dw,w2n nw) (source_memory_write_ranges inst vs)
Proof
  Cases_on `eval_operand src vs` >>
  simp[source_memory_write_ranges_def, sized_source_write_range_def]
QED

Triviality sym_codecopy_label_delta:
  sval_conc slo (Lab l d) = SOME w /\ d < dimword (:256) /\
  (!off. FLOOKUP slo l = SOME off ==>
     w2n (w - n2w off) < dimword (:256) DIV 2) ==>
  sym_delta_ok d
Proof
  strip_tac >>
  Cases_on `FLOOKUP slo l` >> gvs[asmSymBridgeTheory.sval_conc_def] >>
  qpat_x_assum `w2n _ < _` mp_tac >>
  simp[sym_delta_ok_def, GSYM wordsTheory.word_add_n2w,
       wordsTheory.WORD_ADD_SUB, arithmeticTheory.LESS_MOD, wordsTheory.dimword_def]
QED

Theorem sym_codecopy_prepared_safe_core:
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; src; sz] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\
  fn_shape_ok_at sh fn /\ MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ [sz; src; dst] /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  (case sh of
     ShapeO1 => sym_data_label p env "code_end" /\
       (MEM (Label "runtime_begin") inst.inst_operands ==>
        sym_data_label p env "runtime_begin")
   | ShapeO2 => !l.
       MEM (Label l) inst.inst_operands \/
       (?x z. MEM (Var x) inst.inst_operands /\ data_ptr_var fn l z x) ==>
       sym_data_label p env l) /\
  (case sh of
     ShapeO1 => !x w off. src = Var x /\ code_end_var fn x /\
       eval_operand src vs = SOME w /\ FLOOKUP slo "code_end" = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2
   | ShapeO2 => !x l z w off. src = Var x /\ data_ptr_var fn l z x /\
       eval_operand src vs = SOME w /\ FLOOKUP slo l = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2) ==>
  ?dw sw nw tail. ss.sym_stack = Val dw :: sw :: Val nw :: tail /\
    ((?l d. sw = Lab l d /\ sym_data_label p env l /\ sym_delta_ok d) \/
     (allow_own /\ ?w. sw = Val w)) /\
    (!b. b IN FDOM ss.sym_mem_labels ==>
      ~in_mem_range (w2n dw) (w2n nw) b)
Proof
  strip_tac >>
  `retpc_shape_ok fn /\ inst_shape_ok_at sh inst` by
    fs[o2UnitShapePropsTheory.fn_shape_ok_at_components, EVERY_MEM] >>
  `case sh of ShapeO1 => label_positions_ok inst | ShapeO2 => o2_label_positions_ok inst` by
    (Cases_on `sh` >> fs[inst_shape_ok_at_def, unitShapeDefsTheory.inst_shape_ok_def]) >>
  drule_all sym_codecopy_prepared_layout_mode >> strip_tac >>
  rename1 `ss.sym_stack = Val dw :: sw :: Val nw :: tail` >>
  `eval_operands [dst; src; sz] vs = SOME (TAKE 3 cs.as_stack)` by
    (mp_tac (Q.INST [`selected` |-> `[sz; src; dst]`, `st` |-> `cs`,
                      `lo` |-> `vlo`] ordinary_prepared_source_evaluation) >>
     simp[] >> disch_then irule >> gvs[MEM] >> metis_tac[]) >>
  `eval_operand dst vs = SOME dw /\ eval_operand sz vs = SOME nw /\
   sval_conc slo sw = eval_operand src vs /\ IS_SOME (eval_operand src vs)` by
    (drule_all asm_sym_codecopy_decode >> simp[]) >>
  `!b. b IN FDOM ss.sym_mem_labels ==>
    ~in_mem_range (w2n dw) (w2n nw) b` by
    (rpt strip_tac >>
     `MEM (w2n dw,w2n nw) (source_memory_write_ranges inst vs)` by
       (irule codecopy_source_range >> metis_tac[]) >>
     metis_tac[source_write_ranges_no_labels_at]) >>
  qexistsl [`dw`, `sw`, `nw`, `tail`] >> simp[] >>
  `src <> dead_stack_marker` by
    (qpat_assum `EVERY (\op. op <> dead_stack_marker) inst.inst_operands` mp_tac >>
     qpat_assum `inst.inst_operands = [dst; src; sz]` SUBST1_TAC >>
     REWRITE_TAC[EVERY_DEF] >> simp[]) >>
  `sh = ShapeO2 ==> src <> dead_stack_marker` by simp[] >>
  drule_all codecopy_source_kind_mode >> strip_tac >>
  Cases_on `sw`
  >- (Cases_on `sh` >> gvs[]) >>
  `sym_delta_ok 0` by simp[sym_delta_ok_def, wordsTheory.dimword_def] >>
  drule_all codecopy_source_flow_mode >> strip_tac >>
  Cases_on `sh` >> Cases_on `src` >>
  gvs[op_kind_ok_at_def, op_kind_ok_def, stackPlanTypesTheory.is_label_operand_def] >>
  gvs[data_ptr_at_def, code_end_var_not_retpc_var, data_ptr_var_not_retpc_var]
  >- metis_tac[sym_codecopy_label_delta] >>
  qpat_x_assum `if retpc_var _ _ then _ else _` mp_tac >>
  IF_CASES_TAC >> gvs[] >> metis_tac[sym_codecopy_label_delta, data_ptr_var_not_retpc_var]
QED

Theorem sym_codecopy_prepared_safe:
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; src; sz] /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_sym_rel p env cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ [sz; src; dst] /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  sym_data_label p env "code_end" /\
  (MEM (Label "runtime_begin") inst.inst_operands ==>
    sym_data_label p env "runtime_begin") /\
  (!x w off. src = Var x /\ code_end_var fn x /\
    eval_operand src vs = SOME w /\
    FLOOKUP (SND (compute_label_offsets p)) "code_end" = SOME off ==>
    w2n (w - n2w off) < dimword (:256) DIV 2) ==>
  ?dw l d nw tail. ss.sym_stack = Val dw :: Lab l d :: Val nw :: tail /\
    sym_data_label p env l /\ sym_delta_ok d /\
    (!b. b IN FDOM ss.sym_mem_labels ==>
      ~in_mem_range (w2n dw) (w2n nw) b)
Proof
  strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `F`,
                  `slo` |-> `SND (compute_label_offsets p)`,
                  `vlo` |-> `lo`, `sh` |-> `ShapeO1`] sym_codecopy_prepared_safe_core) >>
  simp[] >> impl_tac
  >- (gvs[asmSymBridgeTheory.asm_sym_rel_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem sym_codecopy_data_replay:
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (AsmOp "CODECOPY") cs = AsmOK cs' /\
  ss.sym_stack = Val dst :: Lab l d :: Val sz :: tail /\
  sym_data_label p env l /\ sym_delta_ok d /\
  (!b. b IN FDOM ss.sym_mem_labels ==>
    ~in_mem_range (w2n dst) (w2n sz) b) ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail
Proof
  strip_tac >>
  `ss.sym_base.as_pc = cs.as_pc` by
    (drule asmSymBridgeTheory.asm_sym_rel_pc >> simp[]) >>
  mp_tac (Q.SPECL [`F`, `[]`] sym_codecopy_data_replay_selected |>
    Q.INST [`lo` |-> `SND (compute_label_offsets p)`, `R` |-> `asm_sym_rel p env`,
            `sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`] |>
    PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_steps_mode_def, COND_CLAUSES]) >>
  simp[sym_step_codecopy_data] >>
  impl_tac >- (rpt strip_tac >> drule_all sym_emit_run_endpoint >> simp[]) >>
  simp[]
QED

Theorem sym_codecopy_source_emit_core:
  (!cs ss. R cs ss ==>
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack) /\
  (!cs ss cs' dw l d nw tail. R cs ss /\
    asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
    asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' /\
    ss.sym_stack = Val dw :: Lab l d :: Val nw :: tail /\
    sym_data_label p env l /\ sym_delta_ok d /\
    (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n dw) (w2n nw) b) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail) /\
  (!cs ss cs' dw sw nw tail. allow_own /\ R cs ss /\
    asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
    asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' /\
    ss.sym_stack = Val dw :: Val sw :: Val nw :: tail /\
    (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n dw) (w2n nw) b) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail) /\
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; src; sz] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ [sz; src; dst] /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  (case sh of
     ShapeO1 => sym_data_label p env "code_end" /\
       (MEM (Label "runtime_begin") inst.inst_operands ==>
        sym_data_label p env "runtime_begin")
   | ShapeO2 => !l.
       MEM (Label l) inst.inst_operands \/
       (?x z. MEM (Var x) inst.inst_operands /\ data_ptr_var fn l z x) ==>
       sym_data_label p env l) /\
  (case sh of
     ShapeO1 => !x w off. src = Var x /\ code_end_var fn x /\
       eval_operand src vs = SOME w /\ FLOOKUP slo "code_end" = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2
   | ShapeO2 => !x l z w off. src = Var x /\ data_ptr_var fn l z x /\
       eval_operand src vs = SOME w /\ FLOOKUP slo l = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2) /\
  qs = ps with ps_stack := stack_pop 3 ps.ps_stack /\
  asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
  asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack` by
    metis_tac[] >>
  drule_all sym_codecopy_prepared_safe_core >>
  disch_then (qx_choose_then `dw` (qx_choose_then `sw`
    (qx_choose_then `nw` (qx_choose_then `tail` strip_assume_tac)))) >>
  `?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail` by
    metis_tac[] >>
  qexists `ss'` >> simp[] >> irule sym_emit_kinds_pop_at >>
  qexistsl [`3`, `ps`, `ss`] >> simp[]
QED

Theorem sym_codecopy_source_emit:
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; src; sz] /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ [sz; src; dst] /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  sym_data_label p env "code_end" /\
  (MEM (Label "runtime_begin") inst.inst_operands ==>
    sym_data_label p env "runtime_begin") /\
  (!x w off. src = Var x /\ code_end_var fn x /\
    eval_operand src vs = SOME w /\
    FLOOKUP (SND (compute_label_offsets p)) "code_end" = SOME off ==>
    w2n (w - n2w off) < dimword (:256) DIV 2) /\
  qs = ps with ps_stack := stack_pop 3 ps.ps_stack /\
  asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (AsmOp "CODECOPY") cs = AsmOK cs' ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `F`, `own` |-> `[]`, `sh` |-> `ShapeO1`,
                  `o2pc` |-> `build_offset_to_pc p`,
                  `R` |-> `asm_sym_rel p env`,
                  `slo` |-> `SND (compute_label_offsets p)`, `vlo` |-> `lo`]
    sym_codecopy_source_emit_core) >>
  simp[sym_steps_mode_def] >> disch_then irule >> simp[] >> conj_tac
  >- (rpt strip_tac >> irule sym_codecopy_data_replay >> metis_tac[]) >>
  simp[asmSymBridgeTheory.asm_sym_rel_def]
QED

Theorem sym_code_end_add_prepared_layout_mode:
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = ADD /\ fn_shape_ok_at sh fn /\
  (inst.inst_operands = [Label "code_end"; op] \/
   (sh = ShapeO2 /\ inst.inst_operands = [op; Label "code_end"])) /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected /\
  (selected = [op; Label "code_end"] \/ selected = [Label "code_end"; op]) ==>
  ?w tail.
    (selected = [op; Label "code_end"] /\
     ss.sym_stack = Lab "code_end" 0 :: Val w :: tail) \/
    (selected = [Label "code_end"; op] /\
     ss.sym_stack = Val w :: Lab "code_end" 0 :: tail)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_label_operand op` by metis_tac[code_end_add_nonlabel_operand] >>
  `MEM op inst.inst_operands` by (fs[MEM] >> metis_tac[]) >>
  `!sv. op_kind_ok_at sh fn ret op sv <=> ?w. sv = Val w` by
    (gen_tac >> Cases_on `sh`
     >- (fs[] >> irule ordinary_source_input_numeric_kind_mode >> simp[] >>
          (reverse conj_tac >- metis_tac[] >> qexists `inst` >> gvs[MEM])) >>
     fs[] >>
       (irule op_kind_ok_numeric_at >> simp[] >> gen_tac >> disch_tac >> conj_tac
        >- (irule frameViewFactsTheory.ordinary_operand_not_retpc >> simp[] >>
            qexists `inst` >> simp[] >> metis_tac[]) >>
        gvs[data_ptr_at_def] >> rpt strip_tac >>
        `MEM (Var x) inst.inst_operands` by simp[MEM] >>
        drule_all data_ptr_add_input_shape >>
        simp[stackPlanTypesTheory.is_label_operand_def] >>
        metis_tac[])) >>
  Cases_on `sh` >>
  gvs[sym_kinds_ok_at_def, sym_kinds_ok_def, REVERSE_APPEND, LIST_REL_SPLIT1,
      LIST_REL_CONS1, op_kind_ok_at_def, op_kind_ok_def, stackPlanGenTheory.dead_stack_marker_def] >>
  metis_tac[]
QED

Theorem asm_sym_code_end_add_value_core:
  LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack /\
  ((ss.sym_stack = Lab "code_end" 0 :: Val w :: tail /\
    eval_operands [Label "code_end"; op] vs = SOME (TAKE 2 cs.as_stack)) \/
   (ss.sym_stack = Val w :: Lab "code_end" 0 :: tail /\
    eval_operands [op; Label "code_end"] vs = SOME (TAKE 2 cs.as_stack))) ==>
  eval_operand op vs = SOME w
Proof
  strip_tac >>
  gvs[LIST_REL_CONS1, asmSymBridgeTheory.sval_conc_def,
      venomStateTheory.eval_operands_def, AllCaseEqs()]
QED

Theorem asm_sym_code_end_add_value:
  asm_sym_rel p env cs ss /\
  ((ss.sym_stack = Lab "code_end" 0 :: Val w :: tail /\
    eval_operands [Label "code_end"; op] vs = SOME (TAKE 2 cs.as_stack)) \/
   (ss.sym_stack = Val w :: Lab "code_end" 0 :: tail /\
    eval_operands [op; Label "code_end"] vs = SOME (TAKE 2 cs.as_stack))) ==>
  eval_operand op vs = SOME w
Proof
  strip_tac >>
  qpat_x_assum `asm_sym_rel p env cs ss`
    (strip_assume_tac o PURE_REWRITE_RULE [asmSymBridgeTheory.asm_sym_rel_def]) >>
  metis_tac[asm_sym_code_end_add_value_core]
QED

Theorem sym_code_end_add_prepared_safe_mode:
  inst.inst_opcode = ADD /\ (inst.inst_operands = [Label "code_end"; op] \/
   (sh = ShapeO2 /\ inst.inst_operands = [op; Label "code_end"])) /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected /\
  (selected = [op; Label "code_end"] \/ selected = [Label "code_end"; op]) ==>
  ?w tail.
    (ss.sym_stack = Lab "code_end" 0 :: Val w :: tail \/
     ss.sym_stack = Val w :: Lab "code_end" 0 :: tail)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all sym_code_end_add_prepared_layout_mode >> metis_tac[]
QED

Triviality sym_ptr_add_prepared_layout:
  opaque_use_ok fn /\ retpc_shape_ok fn /\ label_flow_own_ok_at ShapeO2 ctx /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD /\
  (inst.inst_operands = [Var y; op] \/ inst.inst_operands = [op; Var y]) /\
  (?l. data_ptr_var fn l T y) /\ sym_kinds_ok_at ShapeO2 cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected /\
  (selected = [op; Var y] \/ selected = [Var y; op]) ==>
  ?l w tail. data_ptr_var fn l T y /\
    (ss.sym_stack = Lab l 0 :: Val w :: tail \/ ss.sym_stack = Val w :: Lab l 0 :: tail)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM op inst.inst_operands /\ MEM (Var y) inst.inst_operands` by
    (fs[MEM] >> metis_tac[]) >>
  `~is_label_operand op /\ !x. op = Var x ==> ~data_ptr_at ShapeO2 fn x` by
    (qpat_assum `?l. data_ptr_var fn l T y` strip_assume_tac >>
     drule_all data_ptr_add_input_shape >>
     gvs[data_ptr_at_def] >> metis_tac[]) >>
  `!sv. op_kind_ok_at ShapeO2 fn ret op sv <=> ?w. sv = Val w` by
    (gen_tac >> irule op_kind_ok_numeric_at >> simp[] >>
     gen_tac >> disch_tac >>
     irule frameViewFactsTheory.ordinary_operand_not_retpc >> simp[] >>
     qexists `inst` >> simp[] >> metis_tac[]) >>
  `~retpc_var fn y` by metis_tac[data_ptr_var_not_retpc_var] >>
  `data_ptr_at ShapeO2 fn y` by (simp[data_ptr_at_def] >> metis_tac[]) >>
  `!sv. op_kind_ok_at ShapeO2 fn ret (Var y) sv ==>
        ?l. sv = Lab l 0 /\ data_ptr_var fn l T y` by
    (gen_tac >> disch_tac >> drule_all data_ptr_add_input_kind >> simp[]) >>
  gvs[sym_kinds_ok_at_def, REVERSE_APPEND, LIST_REL_SPLIT1, LIST_REL_CONS1] >>
  metis_tac[]
QED

Theorem sym_code_end_add_prepared_safe:
  inst.inst_opcode = ADD /\ inst.inst_operands = [Label "code_end"; op] /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_sym_rel p env cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ selected /\
  (selected = [op; Label "code_end"] \/ selected = [Label "code_end"; op]) /\
  EVERY (\at. at <> dead_stack_marker) selected /\
  (!at. MEM at selected ==>
    eval_operand at (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo at) ==>
  ?w tail.
    (ss.sym_stack = Lab "code_end" 0 :: Val w :: tail \/
     ss.sym_stack = Val w :: Lab "code_end" 0 :: tail)
Proof
  mp_tac (Q.INST [`sh` |-> `ShapeO1`, `allow_own` |-> `F`]
    sym_code_end_add_prepared_safe_mode) >> simp[] >> metis_tac[]
QED

Triviality sym_data_add_run_mode:
  !allow_own own.
  (ss.sym_stack = Lab l 0 :: Val w :: tail \/
   ss.sym_stack = Val w :: Lab l 0 :: tail) /\
  sym_data_label p env l /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "ADD"] ==>
  sym_steps_mode_at sh allow_own p env own 1 ss = SymOK
    (ss with <|sym_base := asm_next ss.sym_base;
               sym_stack := Lab l (w2n w) :: tail|>)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `asm_block_at p ss.sym_base.as_pc [AsmOp "ADD"]`
    (SUBST1_TAC o MATCH_MP sym_steps_mode_at_single) >>
  Cases_on `allow_own` >> simp[asmSymTableTheory.sym_step_own_tbl_def] >>
  metis_tac[sym_step_add_data_left_mode, sym_step_add_data_right_mode,
            arithmeticTheory.ADD]
QED

Theorem sym_code_end_add_run:
  (ss.sym_stack = Lab "code_end" 0 :: Val w :: tail \/
   ss.sym_stack = Val w :: Lab "code_end" 0 :: tail) /\
  sym_data_label p env "code_end" /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "ADD"] ==>
  sym_steps p env 1 ss = SymOK
    (ss with <|sym_base := asm_next ss.sym_base;
               sym_stack := Lab "code_end" (w2n w) :: tail|>)
Proof
  mp_tac (Q.SPECL [`F`, `[]`] (Q.INST [`sh` |-> `ShapeO1`, `l` |-> `"code_end"`] sym_data_add_run_mode)) >>
  simp[sym_steps_mode_def]
QED

Triviality sym_data_add_result_kinds:
  op_kind_ok_at sh fn ret (Var x) (Lab l d) /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected /\ LENGTH selected = 2 /\
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  ss'.sym_stack = Lab l d :: DROP 2 ss.sym_stack /\
  qs = ps with ps_stack := stack_push (Var x) (stack_pop 2 ps.ps_stack) ==>
  sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  strip_tac >>
  gvs[sym_kinds_ok_at_def] >> qexists `Lab l d :: DROP 2 top` >>
  `LENGTH top = LENGTH ps.ps_stack` by metis_tac[LIST_REL_LENGTH, LENGTH_REVERSE] >>
  simp[stackModelTheory.stack_push_def, stackModelTheory.stack_pop_def,
       SNOC_APPEND, REVERSE_APPEND, rich_listTheory.DROP_REVERSE,
       rich_listTheory.BUTLASTN_TAKE_UNCOND, DROP_APPEND1] >>
  drule rich_listTheory.LIST_REL_DROP >>
  disch_then (qspec_then `2` mp_tac) >>
  `DROP 2 (REVERSE selected) = []` by simp[DROP_EQ_NIL] >>
  simp[REVERSE_APPEND, DROP_APPEND, TAKE_APPEND1]
QED

Theorem sym_code_end_add_result_kinds:
  d < dimword (:256) /\ retpc_shape_ok fn /\ fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = ADD /\
  (inst.inst_operands = [Label "code_end"; op] \/
   (sh = ShapeO2 /\ inst.inst_operands = [op; Label "code_end"])) /\
  inst.inst_outputs = [x] /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected /\ LENGTH selected = 2 /\
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  ss'.sym_stack = Lab "code_end" d :: DROP 2 ss.sym_stack /\
  qs = ps with ps_stack := stack_push (Var x) (stack_pop 2 ps.ps_stack) ==>
  sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  strip_tac >>
  `op_kind_ok_at sh fn ret (Var x) (Lab "code_end" d)` by
    (`MEM x inst.inst_outputs` by simp[] >>
     irule code_end_add_output_kind >> simp[] >> qexistsl [`inst`, `op`] >> simp[]) >>
  irule sym_data_add_result_kinds >>
  qexistsl [`d`, `"code_end"`, `ps`, `residual`, `selected`, `ss`, `x`] >> simp[]
QED

Theorem sym_code_end_add_source_emit_core:
  (!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' /\
    asm_steps slo o2pc p n cs = AsmOK cs' ==>
    R cs' ss') /\
  inst.inst_opcode = ADD /\
  (inst.inst_operands = [Label "code_end"; op] \/
   (sh = ShapeO2 /\ inst.inst_operands = [op; Label "code_end"])) /\
  inst.inst_outputs = [x] /\ opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ selected /\
  (selected = [op; Label "code_end"] \/ selected = [Label "code_end"; op]) /\
  EVERY (\at. at <> dead_stack_marker) selected /\
  (!at. MEM at selected ==>
    eval_operand at (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo at) /\
  sym_data_label p env "code_end" /\
  qs = ps with ps_stack := stack_push (Var x) (stack_pop 2 ps.ps_stack) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "ADD"] /\
  asm_steps slo o2pc p 1 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all sym_code_end_add_prepared_safe_mode >>
  disch_then (qx_choose_then `w` (qx_choose_then `tail`
    (map_every assume_tac o CONJUNCTS))) >>
  drule_all (Q.SPECL [`allow_own`, `own`]
    (Q.INST [`l` |-> `"code_end"`] sym_data_add_run_mode)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `sym_steps_mode_at sh allow_own p env own 1 ss = SymOK final` >>
  qexists `final` >> simp[] >> conj_tac >- metis_tac[] >>
  conj_tac >- simp[Abbr `final`] >>
  irule sym_code_end_add_result_kinds >>
  conj_tac >- fs[o2UnitShapePropsTheory.fn_shape_ok_at_components] >>
  conj_tac >- simp[] >>
  qexistsl [`w2n w`, `inst`, `op`, `ps`, `residual`, `selected`, `ss`, `x`] >>
  simp[Abbr `final`, wordsTheory.w2n_lt] >>
  gvs[LENGTH]
QED

Theorem sym_ptr_add_source_emit_core_o2:
  (!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode_at ShapeO2 T p env own n ss = SymOK ss' /\
    asm_steps slo o2pc p n cs = AsmOK cs' ==> R cs' ss') /\
  inst.inst_opcode = ADD /\
  (inst.inst_operands = [Var y; op] \/ inst.inst_operands = [op; Var y]) /\
  inst.inst_outputs = [x] /\ fn_shape_ok_at ShapeO2 fn /\
  label_flow_own_ok_at ShapeO2 ctx /\ MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  (?l. data_ptr_var fn l T y) /\
  R cs ss /\ sym_kinds_ok_at ShapeO2 cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ selected /\
  (selected = [op; Var y] \/ selected = [Var y; op]) /\
  (!l. data_ptr_var fn l T y ==> sym_data_label p env l) /\
  qs = ps with ps_stack := stack_push (Var x) (stack_pop 2 ps.ps_stack) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "ADD"] /\
  asm_steps slo o2pc p 1 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode_at ShapeO2 T p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at ShapeO2 cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `opaque_use_ok fn /\ retpc_shape_ok fn` by fs[o2UnitShapePropsTheory.fn_shape_ok_at_components] >>
  drule_all sym_ptr_add_prepared_layout >>
  disch_then (qx_choose_then `l` (qx_choose_then `w` (qx_choose_then `tail`
    (map_every assume_tac o CONJUNCTS)))) >>
  `sym_data_label p env l` by simp[] >>
  drule_all (Q.SPECL [`T`, `own`] (Q.INST [`sh` |-> `ShapeO2`] sym_data_add_run_mode)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `sym_steps_mode_at ShapeO2 T p env own 1 ss = SymOK final` >>
  qexists `final` >> simp[] >> conj_tac >- metis_tac[] >>
  conj_tac >- simp[Abbr `final`] >>
  `data_ptr_var fn l F x` by
    (irule (cj 3 codegenO2VarsTheory.data_ptr_var_rules) >>
     qexistsl [`inst`, `op`, `y`] >> simp[] >> metis_tac[]) >>
  `op_kind_ok_at ShapeO2 fn ret (Var x) (Lab l (w2n w))` by
    (irule data_ptr_var_output_kind >> simp[wordsTheory.w2n_lt] >>
     qexists `F` >> simp[]) >>
  irule sym_data_add_result_kinds >>
  qexistsl [`w2n w`, `l`, `ps`, `residual`, `selected`, `ss`, `x`] >>
  simp[Abbr `final`] >> gvs[LENGTH]
QED

Theorem sym_code_end_add_source_emit_mode_conditional:
  (!n cs ss ss'. R cs ss /\ sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' /\ R cs' ss') /\
  inst.inst_opcode = ADD /\ inst.inst_operands = [Label "code_end"; op] /\
  inst.inst_outputs = [x] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ selected /\
  (selected = [op; Label "code_end"] \/ selected = [Label "code_end"; op]) /\
  EVERY (\at. at <> dead_stack_marker) selected /\
  (!at. MEM at selected ==>
    eval_operand at (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo at) /\
  sym_data_label p env "code_end" /\
  qs = ps with ps_stack := stack_push (Var x) (stack_pop 2 ps.ps_stack) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "ADD"] /\
  asm_steps slo (build_offset_to_pc p) p 1 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!n cs ss cs' ss'. R cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' /\
    asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' ==>
    R cs' ss'` by
    (rpt strip_tac >> irule sym_emit_run_endpoint_mode_conditional >>
     simp[] >> metis_tac[]) >>
  drule_all (PURE_REWRITE_RULE
    [sym_steps_mode_at_o1, sym_kinds_ok_at_o1, fn_shape_ok_at_o1, label_flow_own_ok_at_o1,
     TypeBase.distinct_of ``:shape_level``, AND_CLAUSES, OR_CLAUSES, REFL_CLAUSE]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`]
      sym_code_end_add_source_emit_core)) >> simp[]
QED

Theorem sym_code_end_add_source_emit:
  inst.inst_opcode = ADD /\ inst.inst_operands = [Label "code_end"; op] /\
  inst.inst_outputs = [x] /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ selected /\
  (selected = [op; Label "code_end"] \/ selected = [Label "code_end"; op]) /\
  EVERY (\at. at <> dead_stack_marker) selected /\
  (!at. MEM at selected ==>
    eval_operand at (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo at) /\
  sym_data_label p env "code_end" /\
  qs = ps with ps_stack := stack_push (Var x) (stack_pop 2 ps.ps_stack) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "ADD"] /\
  asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
    p 1 cs = AsmOK cs' ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `F`, `own` |-> `[]`, `sh` |-> `ShapeO1`,
                  `o2pc` |-> `build_offset_to_pc p`,
                  `R` |-> `asm_sym_rel p env`, `vlo` |-> `lo`,
                  `slo` |-> `SND (compute_label_offsets p)`]
    sym_code_end_add_source_emit_core) >>
  simp[sym_steps_mode_def] >> disch_then irule >>
  simp[] >> metis_tac[sym_emit_run_endpoint]
QED

(* Compatibility export for the CODESIZE source boundary. *)
(* Exhaustive source split for ordinary prepared emission. *)
Theorem sym_prepared_emission_families:
  ~is_pre_codegen_opcode inst.inst_opcode /\
  ~is_terminator inst.inst_opcode /\
  ~is_param_opcode inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel ctx inst vs = OK vs' ==>
  IS_SOME (venom_to_evm_name inst.inst_opcode) \/
  MEM inst.inst_opcode
    [ASSIGN; PHI; OFFSET; NOP; INITIAL_FMP; BUMP; ISTORE;
     ASSERT; ASSERT_UNREACHABLE; LOG]
Proof
  Cases_on `inst.inst_opcode` >>
  simp[asmIRTheory.venom_to_evm_name_def, MEM,
       stackPlanGenTheory.is_pre_codegen_opcode_def,
       stackPlanGenTheory.is_unlowered_fmp_opcode_def,
       stackPlanGenTheory.is_unlowered_internal_call_opcode_def,
       venomInstTheory.is_terminator_def, venomInstTheory.is_param_opcode_def,
       venomInstTheory.is_raw_fmp_opcode_def]
QED

Theorem sym_shaped_prepared_emission_families:
  ~is_pre_codegen_opcode inst.inst_opcode /\
  ~is_terminator inst.inst_opcode /\
  ~is_param_opcode inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\
  step_inst fuel ctx inst vs = OK vs' ==>
  IS_SOME (venom_to_evm_name inst.inst_opcode) \/
  MEM inst.inst_opcode
    [ASSIGN; PHI; NOP; INITIAL_FMP; BUMP; ISTORE;
     ASSERT; ASSERT_UNREACHABLE; LOG] \/
  (sh = ShapeO2 /\ inst.inst_opcode = OFFSET)
Proof
  strip_tac >>
  `inst.inst_opcode = OFFSET ==> sh = ShapeO2` by
    (Cases_on `sh` >> simp[] >>
     fs[unitShapeDefsTheory.fn_shape_ok_def, EVERY_MEM,
        unitShapeDefsTheory.inst_shape_ok_def] >> metis_tac[]) >>
  drule_all sym_prepared_emission_families >> simp[MEM] >> metis_tac[]
QED

Theorem sym_named_source_emit:
  asm_static_wf p /\ asm_sym_rel p env cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (AsmOp name) cs = AsmOK cs' /\
  asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
    p 1 cs = AsmOK cs' /\
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  step_inst fuel ctx inst vs = OK vs' /\
  ~is_pre_codegen_opcode inst.inst_opcode /\ inst.inst_opcode <> GAS /\
  (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
  opaque_use_ok fn /\ label_flow_ok ctx /\ MEM fn ctx.ctx_functions /\
  fn_shape_ok fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  venom_asm_rel lo qs vsout cs' /\
  qs = ps with ps_stack := FOLDL (\stk out. stack_push (Var out) stk)
    (stack_pop (LENGTH selected) ps.ps_stack) inst.inst_outputs /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs /\
  sym_data_label p env "code_end" /\
  (MEM (Label "runtime_begin") inst.inst_operands ==>
    sym_data_label p env "runtime_begin") /\
  (!dst x sz w off. inst.inst_opcode = CODECOPY /\
    inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
    eval_operand (Var x) vs = SOME w /\
    FLOOKUP (SND (compute_label_offsets p)) "code_end" = SOME off ==>
    w2n (w - n2w off) < dimword (:256) DIV 2) ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ss.sym_base.as_pc = cs.as_pc` by fs[asmSymBridgeTheory.asm_sym_rel_def] >>
  `inst.inst_opcode <> CODESIZE` by metis_tac[label_flow_inst_not_codesize] >>
  drule_at (Pat `asm_step _ _ (AsmOp _) _ = _`)
    (Q.INST [`allow_own` |-> `F`, `own` |-> `[]`, `R` |-> `asm_sym_rel p env`]
      sym_named_source_emit_dispatch |>
      PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES]) >>
  disch_then (drule_at (Pat `!op. MEM op selected ==> eval_operand op st = operand_val st vlo op`)) >>
  disch_then (drule_at (Pat `qs = ps with ps_stack := FOLDL _ _ _`)) >>
  disch_then (drule_at (Pat `ps.ps_stack = residual ++ selected`)) >>
  disch_then irule >> rpt conj_tac >> IF (first_assum ACCEPT_TAC) all_tac all_tac
  >- simp[]
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      drule_all sym_code_end_add_source_emit >> simp[])
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      drule_all sym_codecopy_source_emit >> simp[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all sym_named_numeric_source_emit >> simp[]
QED

Theorem asm_sym_rel_localize_stack_core:
  bridge_core lo code_ok cs ss /\ ss.sym_stack = top ++ stail /\
  cs.as_stack = ws ++ wtail /\ LENGTH top = LENGTH ws ==>
  bridge_core lo code_ok (cs with as_stack := ws) (ss with sym_stack := top) /\
  LIST_REL (\sv w. sval_conc lo sv = SOME w) stail wtail
Proof
  simp[] >> rpt strip_tac >> gvs[LIST_REL_APPEND_EQ] >> metis_tac[]
QED

Theorem asm_sym_rel_restore_stack_core:
  bridge_core lo code_ok cs ss /\
  LIST_REL (\sv w. sval_conc lo sv = SOME w) stail wtail ==>
  bridge_core lo code_ok (cs with as_stack := cs.as_stack ++ wtail)
    (ss with sym_stack := ss.sym_stack ++ stail)
Proof
  simp[LIST_REL_APPEND_EQ] >> metis_tac[LIST_REL_APPEND_suff]
QED

Theorem asm_sym_rel_localize_stack:
  asm_sym_rel p env cs ss /\ ss.sym_stack = top ++ stail /\
  cs.as_stack = ws ++ wtail /\ LENGTH top = LENGTH ws ==>
  asm_sym_rel p env (cs with as_stack := ws) (ss with sym_stack := top) /\
  LIST_REL (\sv w. sval_conc (SND (compute_label_offsets p)) sv = SOME w)
    stail wtail
Proof
  rewrite_tac[GSYM asmSymBridgeTheory.asm_sym_rel_core_canonical] >>
  MATCH_ACCEPT_TAC asm_sym_rel_localize_stack_core
QED

Theorem asm_sym_rel_restore_stack:
  asm_sym_rel p env cs ss /\
  LIST_REL (\sv w. sval_conc (SND (compute_label_offsets p)) sv = SOME w)
    stail wtail ==>
  asm_sym_rel p env (cs with as_stack := cs.as_stack ++ wtail)
    (ss with sym_stack := ss.sym_stack ++ stail)
Proof
  rewrite_tac[GSYM asmSymBridgeTheory.asm_sym_rel_core_canonical] >>
  MATCH_ACCEPT_TAC asm_sym_rel_restore_stack_core
QED

Theorem sym_kinds_ok_localize_stack_at:
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  ss.sym_stack = top ++ srest ==>
  sym_kinds_ok_at sh cplan fn ret [] ps (ss with sym_stack := top)
Proof
  simp[sym_kinds_ok_at_def] >> metis_tac[APPEND_11]
QED

Theorem sym_kinds_ok_restore_stack_at:
  sym_kinds_ok_at sh cplan fn ret [] ps ss ==>
  sym_kinds_ok_at sh cplan fn ret srest ps
    (ss with sym_stack := ss.sym_stack ++ srest)
Proof
  simp[sym_kinds_ok_at_def]
QED

Theorem sym_kinds_ok_restore_stack =
  PURE_REWRITE_RULE [sym_kinds_ok_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`] sym_kinds_ok_restore_stack_at)

Theorem sym_lift_ok_stack_suffix:
  sym_lift k labs ss r = SymOK ss' /\ k <= LENGTH ss.sym_stack ==>
  sym_lift k labs (ss with sym_stack := ss.sym_stack ++ tail) r =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  Cases_on `r` >> simp[sym_lift_def] >>
  rpt strip_tac >> gvs[DROP_APPEND, APPEND_ASSOC] >>
  `k - LENGTH ss.sym_stack = 0` by decide_tac >> simp[]
QED

Theorem sym_step_concrete_ok_stack_suffix:
  sym_step_concrete name ss = SymOK ss' ==>
  sym_step_concrete name (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  simp[sym_step_concrete_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  simp[TAKE_APPEND1] >>
  irule sym_lift_ok_stack_suffix >> simp[]
QED

Theorem sym_add_ok_stack_suffix:
  2 <= LENGTH ss.sym_stack /\ sym_add p env ss = SymOK ss' ==>
  sym_add p env (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  Cases_on `ss.sym_stack` >- simp[] >> rename1 `a :: stk` >>
  Cases_on `stk` >- simp[] >> rename1 `a :: b :: stk'` >>
  Cases_on `a` >> Cases_on `b` >>
  simp[sym_add_def, sym_push_lab_def, sym_set_stack_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  drule sym_step_concrete_ok_stack_suffix >> simp[]
QED

Theorem sym_codecopy_ok_stack_suffix_mode:
  3 <= LENGTH ss.sym_stack /\
  (if allow_own then sym_codecopy_own p env own ss
   else sym_codecopy p env ss) = SymOK ss' ==>
  (if allow_own then
     sym_codecopy_own p env own (ss with sym_stack := ss.sym_stack ++ tail)
   else sym_codecopy p env (ss with sym_stack := ss.sym_stack ++ tail)) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  Cases_on `ss.sym_stack` >- simp[] >> rename1 `a :: stk` >>
  Cases_on `stk` >- simp[] >> rename1 `a :: b :: stk'` >>
  Cases_on `stk'` >- simp[] >> rename1 `a :: b :: c :: stk''` >>
  Cases_on `a` >> Cases_on `b` >> Cases_on `c` >> Cases_on `allow_own` >>
  simp[sym_codecopy_def, sym_codecopy_own_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  drule sym_lift_ok_stack_suffix >> simp[]
QED

Theorem sym_codecopy_ok_stack_suffix:
  3 <= LENGTH ss.sym_stack /\ sym_codecopy p env ss = SymOK ss' ==>
  sym_codecopy p env (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  mp_tac (Q.INST [`allow_own` |-> `F`] sym_codecopy_ok_stack_suffix_mode) >> simp[]
QED

Theorem sym_mstore_ok_stack_suffix:
  2 <= LENGTH ss.sym_stack /\ sym_mstore ss = SymOK ss' ==>
  sym_mstore (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  Cases_on `ss.sym_stack` >- simp[] >> rename1 `a :: stk` >>
  Cases_on `stk` >- simp[] >> rename1 `a :: b :: stk'` >>
  Cases_on `a` >> Cases_on `b` >>
  simp[sym_mstore_def, sym_lift_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  drule sym_step_concrete_ok_stack_suffix >> simp[]
QED

Theorem sym_mload_ok_stack_suffix:
  1 <= LENGTH ss.sym_stack /\ sym_mload ss = SymOK ss' ==>
  sym_mload (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  Cases_on `ss.sym_stack` >- simp[] >> rename1 `a :: stk` >>
  Cases_on `a` >> simp[sym_mload_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  drule sym_step_concrete_ok_stack_suffix >> simp[]
QED

Theorem sym_named_op_ok_stack_suffix_mode:
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  (if allow_own then sym_step_op_own p env own name ss
   else sym_step_op p env name ss) = SymOK ss' ==>
  (if allow_own then
     sym_step_op_own p env own name (ss with sym_stack := ss.sym_stack ++ tail)
   else sym_step_op p env name (ss with sym_stack := ss.sym_stack ++ tail)) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  strip_tac >>
  Cases_on `name = "ADD"`
  >- (gvs[sym_step_op_own_def, sym_step_op_def,
          asm_op_arity_def, asm_op_arity_table_def] >>
      irule sym_add_ok_stack_suffix >> simp[]) >>
  Cases_on `name = "MSTORE"`
  >- (gvs[sym_step_op_own_def, sym_step_op_def,
          asm_op_arity_def, asm_op_arity_table_def] >>
      irule sym_mstore_ok_stack_suffix >> simp[]) >>
  Cases_on `name = "MLOAD"`
  >- (gvs[sym_step_op_own_def, sym_step_op_def,
          asm_op_arity_def, asm_op_arity_table_def] >>
      irule sym_mload_ok_stack_suffix >> simp[]) >>
  Cases_on `name = "CODECOPY"`
  >- (gvs[sym_step_op_own_def, sym_step_op_def,
          asm_op_arity_def, asm_op_arity_table_def] >>
      irule sym_codecopy_ok_stack_suffix_mode >> simp[]) >>
  gvs[sym_step_op_own_def, sym_step_op_def, MEM] >>
  irule sym_step_concrete_ok_stack_suffix >> simp[]
QED

Theorem sym_named_op_ok_stack_suffix:
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  sym_step_op p env name ss = SymOK ss' ==>
  sym_step_op p env name (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  mp_tac (Q.INST [`allow_own` |-> `F`] sym_named_op_ok_stack_suffix_mode) >> simp[]
QED

Theorem sym_named_steps_ok_stack_suffix_mode:
  asm_block_at p ss.sym_base.as_pc [AsmOp name] /\
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  sym_steps_mode allow_own p env own 1 ss = SymOK ss' ==>
  sym_steps_mode allow_own p env own 1
    (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  simp[asm_block_at_def] >> rpt strip_tac >>
  Cases_on `allow_own` >>
  gvs[sym_steps_mode_def, asmSpliceTheory.sym_steps_compute,
      SRULE [] (Q.INST [`n` |-> `0`]
                  (SPEC_ALL (CONJUNCT2 sym_steps_own_def))), sym_steps_own_def,
      sym_step_def, sym_step_own_def, AllCaseEqs()] >>
  simp[SRULE [] (Q.INST [`allow_own` |-> `F`]
                  sym_named_op_ok_stack_suffix_mode),
       SRULE [] (Q.INST [`allow_own` |-> `T`]
                  sym_named_op_ok_stack_suffix_mode)]
QED

Theorem sym_steps_mode_at_single_non_jump:
  asm_block_at p ss.sym_base.as_pc [AsmOp name] /\ name <> "JUMP" ==>
  sym_steps_mode_at sh allow_own p env own 1 ss =
    sym_steps_mode allow_own p env own 1 ss
Proof
  strip_tac >> drule sym_steps_mode_at_single >> drule sym_steps_mode_single >>
  Cases_on `sh` >> simp[asmSymTableTheory.sym_step_own_tbl_def]
QED

Theorem sym_named_steps_ok_stack_suffix_mode_at:
  asm_block_at p ss.sym_base.as_pc [AsmOp name] /\
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' ==>
  sym_steps_mode_at sh allow_own p env own 1 (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!s. asm_block_at p s.sym_base.as_pc [AsmOp name] ==>
    sym_steps_mode_at sh allow_own p env own 1 s =
      sym_steps_mode allow_own p env own 1 s` by
    (rpt strip_tac >> irule sym_steps_mode_at_single_non_jump >> qexists_tac `name` >> fs[MEM]) >>
  `sym_steps_mode allow_own p env own 1 ss = SymOK ss'` by metis_tac[] >>
  first_x_assum (qspec_then `ss with sym_stack := ss.sym_stack ++ tail` mp_tac) >>
  simp[] >> disch_then kall_tac >>
  drule_all sym_named_steps_ok_stack_suffix_mode >> simp[]
QED

Theorem sym_named_steps_ok_stack_suffix:
  asm_block_at p ss.sym_base.as_pc [AsmOp name] /\
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  sym_steps p env 1 ss = SymOK ss' ==>
  sym_steps p env 1 (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  mp_tac (Q.INST [`allow_own` |-> `F`] sym_named_steps_ok_stack_suffix_mode) >>
  simp[sym_steps_mode_def]
QED

Theorem sym_emit_restore_stack:
  sym_steps p env n (ss with sym_stack := ss.sym_stack ++ stail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ stail) /\
  LIST_REL (\sv w. sval_conc (SND (compute_label_offsets p)) sv = SOME w)
    stail wtail /\
  asm_sym_rel p env cs' ss' /\
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  sym_kinds_ok cplan fn ret [] qs ss' ==>
  ?full. sym_steps p env n (ss with sym_stack := ss.sym_stack ++ stail) =
      SymOK full /\
    asm_sym_rel p env (cs' with as_stack := cs'.as_stack ++ wtail) full /\
    full.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret stail qs full
Proof
  strip_tac >> qexists_tac `ss' with sym_stack := ss'.sym_stack ++ stail` >>
  simp[asm_sym_rel_restore_stack, sym_kinds_ok_restore_stack]
QED

Theorem sym_named_emit_restore_stack:
  asm_block_at p ss.sym_base.as_pc [AsmOp name] /\
  ~MEM name ["POP"; "JUMP"; "JUMPI"; "CODESIZE"] /\
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_op_arity name <= LENGTH ss.sym_stack /\
  LIST_REL (\sv w. sval_conc (SND (compute_label_offsets p)) sv = SOME w)
    stail wtail /\
  sym_steps p env 1 ss = SymOK ss' /\ asm_sym_rel p env cs' ss' /\
  ss'.sym_mem_labels = ss.sym_mem_labels /\
  sym_kinds_ok cplan fn ret [] qs ss' ==>
  ?full. sym_steps p env 1 (ss with sym_stack := ss.sym_stack ++ stail) =
      SymOK full /\
    asm_sym_rel p env (cs' with as_stack := cs'.as_stack ++ wtail) full /\
    full.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret stail qs full
Proof
  strip_tac >> irule sym_emit_restore_stack >> simp[] >>
  qexists_tac `ss'` >> simp[] >>
  irule sym_named_steps_ok_stack_suffix >> simp[] >> qexists_tac `name` >> gvs[MEM]
QED

Theorem sym_assert_steps_ok_stack_suffix:
  ss.sym_stack = Val w :: stk /\ w <> 0w /\
  asm_block_at p ss.sym_base.as_pc
    [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"] /\
  sym_steps p env 3 ss = SymOK ss' ==>
  sym_steps p env 3 (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  strip_tac >>
  irule (Q.SPECL [`F`, `[]`] sym_fixed_block_stack_suffix |>
    Q.INST [`input` |-> `[Val w]`, `output` |-> `[]`, `stk` |-> `stk`,
            `next_base` |-> `ss.sym_base with <| as_stack := [];
                                                as_pc := ss.sym_base.as_pc + 3 |>`] |>
    PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES]) >>
  simp[] >> gen_tac >>
  qspecl_then [`ss with sym_stack := Val w :: rest`, `rest`] mp_tac
    (Q.GENL [`ss`, `tail`] sym_assert_success_run) >> simp[]
QED

Theorem sym_assert_unreachable_steps_ok_stack_suffix:
  ss.sym_stack = Val w :: stk /\ w <> 0w /\
  asm_block_at p ss.sym_base.as_pc
    [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] /\
  INDEX_OF (AsmLabel lbl) p = SOME (ss.sym_base.as_pc + 3) /\
  sym_steps p env 3 ss = SymOK ss' ==>
  sym_steps p env 3 (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  strip_tac >>
  irule (Q.SPECL [`F`, `[]`] sym_fixed_block_stack_suffix |>
    Q.INST [`input` |-> `[Val w]`, `output` |-> `[]`, `stk` |-> `stk`,
            `next_base` |-> `ss.sym_base with <| as_stack := [];
                                                as_pc := ss.sym_base.as_pc + 4 |>`] |>
    PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES]) >>
  simp[] >> gen_tac >>
  qspecl_then [`ss with sym_stack := Val w :: rest`, `rest`] mp_tac
    (Q.GENL [`ss`, `tail`] sym_assert_unreachable_success_run) >> simp[]
QED

Theorem sym_bump_steps_ok_stack_suffix:
  ss.sym_stack = Val delta :: Val fmp :: stk /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] /\
  sym_steps p env 2 ss = SymOK ss' ==>
  sym_steps p env 2 (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  strip_tac >>
  irule (Q.SPECL [`F`, `[]`] sym_fixed_block_stack_suffix |>
    Q.INST [`input` |-> `[Val delta; Val fmp]`,
            `output` |-> `[Val (fmp + delta); Val fmp]`, `stk` |-> `stk`,
            `next_base` |-> `ss.sym_base with <| as_stack := [];
                                                as_pc := ss.sym_base.as_pc + 2 |>`] |>
    PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES]) >>
  simp[] >> gen_tac >>
  qspecl_then [`ss with sym_stack := Val delta :: Val fmp :: rest`, `rest`] mp_tac
    (Q.GENL [`ss`, `tail`] sym_bump_success_run) >> simp[]
QED

Theorem sym_istore_steps_ok_stack_suffix:
  ss.sym_stack = Val value :: Val off :: stk /\
  (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n off) 32 b) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] /\
  sym_steps p env 2 ss = SymOK ss' ==>
  sym_steps p env 2 (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  strip_tac >>
  irule (Q.SPECL [`F`, `[]`] sym_fixed_block_stack_suffix |>
    Q.INST [`input` |-> `[Val value; Val off]`, `output` |-> `[]`, `stk` |-> `stk`,
            `next_base` |-> `ss.sym_base with <| as_stack := [];
              as_memory := mem_write32 (w2n (off:bytes32)) value ss.sym_base.as_memory;
              as_pc := ss.sym_base.as_pc + 2 |>`] |>
    PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES]) >>
  simp[] >> gen_tac >>
  qspecl_then [`ss with sym_stack := Val value :: Val off :: rest`, `rest`] mp_tac
    (Q.GENL [`ss`, `tail`] sym_istore_success_run) >> simp[]
QED

Theorem sym_initial_fmp_steps_ok_stack_suffix:
  asm_block_at p ss.sym_base.as_pc [AsmPush (encode_num_bytes initial_fmp)] /\
  sym_steps p env 1 ss = SymOK ss' ==>
  sym_steps p env 1 (ss with sym_stack := ss.sym_stack ++ tail) =
    SymOK (ss' with sym_stack := ss'.sym_stack ++ tail)
Proof
  strip_tac >>
  irule (Q.SPECL [`F`, `[]`] sym_fixed_block_stack_suffix |>
    Q.INST [`input` |-> `[]`, `output` |-> `[Val (n2w initial_fmp)]`,
            `stk` |-> `ss.sym_stack`,
            `next_base` |-> `asm_next (ss.sym_base with as_stack := [])`] |>
    PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES]) >>
  simp[] >> qexists `initial_fmp` >> gen_tac >>
  qspec_then `ss with sym_stack := rest` mp_tac
    (Q.GEN `ss` sym_initial_fmp_run) >> simp[]
QED
