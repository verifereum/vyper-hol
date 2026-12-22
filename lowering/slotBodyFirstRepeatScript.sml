Theory slotBodyFirstRepeat
Ancestors
  bodyFullStoreSlotsStaticCode bodyFullStoreSlotsStaticLayout simplifyCfgStruct
  exprSimAbiEncodeObliviousCode exprSimAbiEncodeObliviousContext exprSimAbiGasBridge
  context compileEnv emitHelper fragExec list rich_list sorting venomInst venomState
  fragFuelLoopAbiDecDyn fragFuelContextBase pred_set
  loweringShapeDefs runtimePeakMemoryCode loweringCallBudgetHistory emitHelperProps

Definition frag_format_def[local]:
  frag_format P (m:'a compiler) <=> !sa x sb. m sa = (x,sb) ==>
    entry_shape sa sb /\ EVERY P (frag_code sa sb)
End

Triviality frag_format_bind:
  frag_format P m /\ (!x. frag_format P (k x)) ==>
  frag_format P (comp_bind m k)
Proof
  simp_tac std_ss [frag_format_def, comp_bind_def] >>
  strip_tac >> rpt gen_tac >>
  Cases_on `m sa` >> gvs[] >> strip_tac >>
  first_x_assum drule >> strip_tac >> first_x_assum drule >> strip_tac >>
  simp[] >> conj_tac >- metis_tac[entry_shape_trans] >>
  drule_all frag_code_compose_perm >> strip_tac >>
  drule PERM_EVERY >> disch_then (irule o iffRL) >> simp[EVERY_APPEND]
QED

Triviality frag_format_ignore_bind:
  frag_format P m /\ frag_format P n ==> frag_format P (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, frag_format_bind]
QED

Definition bare_invalid_def[local]:
  bare_invalid m <=> frag_format
    (\i. i.inst_opcode = INVALID ==> i.inst_operands = []) m
End

Triviality bare_invalid_bind:
  bare_invalid m /\ (!x. bare_invalid (k x)) ==>
  bare_invalid (comp_bind m k)
Proof
  simp[bare_invalid_def, frag_format_bind]
QED

Triviality bare_invalid_ignore_bind:
  bare_invalid m /\ bare_invalid n ==> bare_invalid (comp_ignore_bind m n)
Proof
  simp[bare_invalid_def, frag_format_ignore_bind]
QED

Triviality bare_invalid_free:
  code_action (\opc. opc <> INVALID) m ==> bare_invalid m
Proof
  simp[bare_invalid_def, frag_format_def, code_action_def, code_step_def, EVERY_MEM] >> metis_tac[]
QED

Triviality bare_invalid_emit_invalid:
  bare_invalid (emit_void INVALID [])
Proof
  simp[bare_invalid_def, frag_format_def, emit_void_def, comp_bind_def, emit_def, fresh_id_def] >>
  simp[entry_shape_def, frag_code_same_blocks, DROP_APPEND, mk_inst_def]
QED

Triviality bare_invalid_primitives:
  (!x:'a. bare_invalid (comp_return x)) /\
  (!lbl. bare_invalid (new_block lbl)) /\
  (!suffix. bare_invalid (fresh_label suffix)) /\
  bare_invalid fresh_var /\
  (!opc ops. opc <> INVALID ==> bare_invalid (emit_op opc ops)) /\
  (!opc ops. opc <> INVALID ==> bare_invalid (emit_void opc ops)) /\
  (!opc ops outs. opc <> INVALID ==> bare_invalid (emit_inst opc ops outs))
Proof
  rpt conj_tac >> rpt strip_tac >> irule bare_invalid_free >>
  simp[code_action_return, code_action_new_block, code_action_fresh_label,
       code_action_fresh_var, code_action_emit_op, code_action_emit_void,
       code_action_emit_inst]
QED

val bare_invalid_sequence = rpt (FIRST [
  irule bare_invalid_bind, irule bare_invalid_ignore_bind, conj_tac, gen_tac] >>
  simp[bare_invalid_primitives, bare_invalid_emit_invalid]);

Triviality store_slots_copy_code:
  (!src dst cnt tr. code_action (\opc. opc <> INVALID)
    (compile_word_copy_loop_op src dst cnt LocMemory
      (if tr then LocTransient else LocStorage) F)) /\
  (!src. code_action (\opc. opc <> INVALID) (compile_bytestring_word_count src)) /\
  (!src off. code_action (\opc. opc <> INVALID) (compile_lit_byte_offset src off))
Proof
  rpt conj_tac
  >- (rpt gen_tac >> Cases_on `tr` >>
      simp[compile_word_copy_loop_op_def, compile_word_copy_loop_base_def,
           word_scale_def, compile_ptr_load_def, compile_ptr_store_def] >>
      rpt (FIRST [irule code_action_bind, irule code_action_ignore_bind] >>
        simp[code_action_emit_inst, code_action_emit_op, code_action_emit_void,
             code_action_return, code_action_fresh_var, code_action_fresh_label,
             code_action_new_block, code_action_ignore_bind, code_action_bind] >>
        rpt gen_tac))
  >- simp[compile_bytestring_word_count_def, code_action_bind, code_action_emit_op] >>
  rpt gen_tac >> simp[compile_lit_byte_offset_def] >> IF_CASES_TAC >>
  simp[code_action_return, code_action_emit_op] >>
  Cases_on `src` >> simp[code_action_return, code_action_emit_op]
QED

Theorem store_slots_bare_invalid[local]:
  (!cenv src slot ty tr.
    bare_invalid (compile_store_slots cenv src slot ty tr)) /\
  (!cenv src slot members mem_off slot_off tr.
    bare_invalid
      (compile_store_slots_members cenv src slot members mem_off slot_off tr)) /\
  (!cenv src slot elem cnt tr.
    bare_invalid
      (compile_copy_elements_to_slots cenv src slot elem cnt tr))
Proof
  simp_tac bool_ss [] >>
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once compile_store_slots_def, bare_invalid_primitives]
  >- (rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
      bare_invalid_sequence >>
      (irule bare_invalid_free >> simp[store_slots_copy_code])) >>
  rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [Once compile_store_slots_def, begin_slot_loop_def,
     end_slot_loop_def, LET_THM, comp_ignore_bind_def, comp_bind_assoc,
     fragFuelTheory.comp_bind_return, pairTheory.UNCURRY] >>
  bare_invalid_sequence >> simp[]
QED

Resume store_slots_bare_invalid[dispatch]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
  Cases_on `~is_abi_dynamic cenv.ce_struct_fields ty`
  >- (simp[] >> IF_CASES_TAC
      >- (Cases_on `tr` >> simp[] >> bare_invalid_sequence) >>
      Cases_on `tr` >>
      simp[compile_memory_to_storage_def, compile_memory_to_transient_def,
           compile_word_copy_loop_def] >>
      bare_invalid_sequence >>
      (irule bare_invalid_free >> metis_tac[store_slots_copy_code, COND_CLAUSES])) >>
  simp[] >> Cases_on `is_bytestring_type ty`
  >- (simp[] >> bare_invalid_sequence >>
      (irule bare_invalid_free >> simp[store_slots_copy_code])) >>
  simp[] >> IF_CASES_TAC >- simp[bare_invalid_emit_invalid] >>
  Cases_on `ty` >> gvs[bare_invalid_emit_invalid]
  >- (rename1 `ArrayT elem bd` >> Cases_on `bd` >>
      gvs[bare_invalid_emit_invalid] >> Cases_on `tr` >>
      simp[] >> bare_invalid_sequence)
QED

Finalise store_slots_bare_invalid[local]

Triviality emitted_edge_in_frag_code:
  entry_shape sa sb /\
  EVERY (\i. ~is_terminator i.inst_opcode) sa.cs_current_insts /\
  MEM bb (emitted_blocks sa sb) /\ MEM lbl (bb_succs bb) ==>
  ?i. MEM i (frag_code sa sb) /\ is_terminator i.inst_opcode /\
      MEM (Label lbl) i.inst_operands
Proof
  strip_tac >>
  `bb.bb_instructions <> []` by (strip_tac >> gvs[bb_succs_def]) >>
  `MEM lbl (get_successors (LAST bb.bb_instructions))` by
    (Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_REVERSE, MEM_nub]) >>
  qexists_tac `LAST bb.bb_instructions` >>
  gvs[get_successors_mem_label] >>
  qpat_x_assum `entry_shape _ _` mp_tac >> simp[entry_shape_def] >>
  strip_tac >- gvs[emitted_blocks_def] >>
  drule frag_code_closed >> strip_tac >>
  `emitted_blocks sa sb = front ++
    [<| bb_label := sa.cs_current_bb;
        bb_instructions := sa.cs_current_insts ++ tail |>]` by
    (irule emitted_blocks_append >> simp[]) >>
  gvs[MEM_MAP, MEM_FLAT]
  >- (disj1_tac >> disj2_tac >> qexists_tac `bb.bb_instructions` >>
      simp[LAST_MEM] >> metis_tac[]) >>
  `tail <> []` by
    (strip_tac >> gvs[EVERY_MEM] >>
     qpat_x_assum `!i. MEM i sa.cs_current_insts ==> _`
       (qspec_then `LAST sa.cs_current_insts` mp_tac) >>
     simp[LAST_MEM]) >>
  disj1_tac >> disj1_tac >> Cases_on `tail` >> gvs[LAST_APPEND_CONS] >>
  metis_tac[LAST_MEM, MEM, NOT_CONS_NIL]
QED

Theorem store_slots_emitted_successor:
  compile_store_slots cenv src dst ty tr sa = ((),sb) /\
  EVERY (\i. ~is_terminator i.inst_opcode) sa.cs_current_insts /\
  MEM bb (emitted_blocks sa sb) /\ MEM lbl (bb_succs bb) ==>
  lbl = sb.cs_current_bb \/
  MEM lbl (MAP (\b. b.bb_label) (FRONT (emitted_blocks sa sb)))
Proof
  strip_tac >>
  `entry_shape sa sb /\
   EVERY (\i. i.inst_opcode = INVALID ==> i.inst_operands = [])
     (frag_code sa sb)` by
    (mp_tac (cj 1 store_slots_bare_invalid) >> simp[bare_invalid_def, frag_format_def] >>
     disch_then drule >> simp[]) >>
  drule_all emitted_edge_in_frag_code >> strip_tac >>
  qabbrev_tac `allowed = \opc. MEM opc
    [ASSIGN;ADD;MUL;EQ;LT;ISZERO;SHR;MLOAD;JMP;JNZ;SSTORE;TSTORE;INVALID]` >>
  `code_action allowed (compile_store_slots cenv src dst ty tr)` by
    (mp_tac store_slots_code_family >> disch_then (qspec_then `allowed` mp_tac) >>
     simp[Abbr `allowed`]) >>
  `allowed i.inst_opcode` by
    (qpat_x_assum `code_action _ _` mp_tac >>
     simp[code_action_def, code_step_def, EVERY_MEM] >>
     disch_then drule >> simp[]) >>
  `i.inst_opcode <> INVALID` by
    (strip_tac >>
     qpat_x_assum `EVERY _ (frag_code sa sb)`
       (mp_tac o Q.SPEC `i` o SIMP_RULE std_ss [EVERY_MEM]) >> simp[] >>
     strip_tac >> gvs[]) >>
  `i.inst_opcode = JMP \/ i.inst_opcode = JNZ` by
    gvs[Abbr `allowed`, is_terminator_def] >>
  metis_tac[store_slots_fragment_label_operand_target]
QED

Definition slot_clear_code_def[local]:
  slot_clear_code (m:'a compiler) <=>
    bare_invalid m /\
    code_action (\opc. MEM opc
      [ADD; MUL; ASSIGN; LT; ISZERO; JMP; JNZ; SSTORE; TSTORE; INVALID]) m
End

Triviality slot_clear_code_sequence:
  (slot_clear_code m /\ (!x. slot_clear_code (k x)) ==>
    slot_clear_code (comp_bind m k)) /\
  (slot_clear_code m /\ slot_clear_code n ==>
    slot_clear_code (comp_ignore_bind m n))
Proof
  simp[slot_clear_code_def, bare_invalid_bind, bare_invalid_ignore_bind,
       code_action_bind, code_action_ignore_bind]
QED

Triviality slot_clear_code_primitives:
  (!x:'a. slot_clear_code (comp_return x)) /\
  (!lbl. slot_clear_code (new_block lbl)) /\
  (!suffix. slot_clear_code (fresh_label suffix)) /\
  slot_clear_code fresh_var /\
  (!op ops. MEM op [ADD; MUL; LT; ISZERO] ==> slot_clear_code (emit_op op ops)) /\
  (!op ops. MEM op [SSTORE; TSTORE] ==> slot_clear_code (emit_void op ops)) /\
  (!op ops outs. MEM op [JMP; JNZ; ASSIGN] ==> slot_clear_code (emit_inst op ops outs)) /\
  slot_clear_code (emit_void INVALID [])
Proof
  simp_tac bool_ss [slot_clear_code_def] >>
  rpt conj_tac >> rpt strip_tac >>
  gvs[bare_invalid_primitives, bare_invalid_emit_invalid,
       code_action_return, code_action_new_block, code_action_fresh_var,
       code_action_fresh_label, code_action_emit_op, code_action_emit_void,
       code_action_emit_inst]
QED

val slot_clear_code_steps = rpt (FIRST [
  irule (cj 1 slot_clear_code_sequence),
  irule (cj 2 slot_clear_code_sequence), conj_tac, gen_tac] >>
  simp[slot_clear_code_primitives]);

Triviality clear_words_code:
  !n op slot off. (op = SSTORE \/ op = TSTORE) ==>
    slot_clear_code (clear_slot_words op slot off n)
Proof
  Induct >> simp[clear_slot_words_def, slot_clear_code_primitives] >>
  rpt strip_tac >> slot_clear_code_steps
QED

Theorem slot_clear_code_family[local]:
  (!cenv slot ty op. (op = SSTORE \/ op = TSTORE) ==>
    slot_clear_code (compile_store_empty_slots cenv slot ty op)) /\
  (!cenv slot tys off op. (op = SSTORE \/ op = TSTORE) ==>
    slot_clear_code (compile_clear_slot_members cenv slot tys off op))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once compile_store_empty_slots_def, slot_clear_code_primitives] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp[Once compile_store_empty_slots_def] >> slot_clear_code_steps >> gvs[]
QED

Resume slot_clear_code_family[dispatch]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp[Once compile_store_empty_slots_def, LET_THM] >>
  rpt (IF_CASES_TAC >> fs[slot_clear_code_primitives, clear_words_code]) >>
  TRY (Cases_on `ty` >> gvs[slot_clear_code_primitives] >>
    TRY (rename1 `ArrayT el bd` >> Cases_on `bd` >> gvs[slot_clear_code_primitives])) >>
  simp[begin_slot_loop_def, end_slot_loop_def, LET_THM, comp_ignore_bind_def,
       comp_bind_assoc, fragFuelTheory.comp_bind_return, pairTheory.UNCURRY] >>
  slot_clear_code_steps >> gvs[slot_clear_code_primitives, clear_words_code]
QED

Finalise slot_clear_code_family[local]

val slot_jump = ``\T i.
  (i.inst_opcode = JMP ==> ?l. i.inst_operands = [Label l] /\ l IN T) /\
  (i.inst_opcode = JNZ ==> ?v l r.
    i.inst_operands = [v; Label l; Label r] /\ l IN T /\ r IN T)``;
val slot_available = ``\sa sb. {l |
  (?bb. MEM bb (emitted_blocks sa sb) /\ l = bb.bb_label) \/ l = sb.cs_current_bb}``;
val slot_closed = ``\T m. !sa x sb. m sa = (x,sb) ==>
  entry_shape sa sb /\
  EVERY ((^slot_jump) (T UNION (^slot_available) sa sb)) (frag_code sa sb)``;
val slot_skeleton = ``\hdr body exit (p:unit compiler) (h:unit compiler) (q:unit compiler).
  do p; new_block hdr; h; new_block body; q; new_block exit; return () od``;
val slot_closed_unit = inst [alpha |-> ``:unit``] slot_closed;

fun slot_target_steps extra = rpt (FIRST (extra @ [
  CHANGED_TAC BETA_TAC,
  first_assum (MATCH_ACCEPT_TAC o BETA_RULE),
  MATCH_ACCEPT_TAC (BETA_RULE abi_dyn_closed_return),
  MATCH_ACCEPT_TAC (BETA_RULE abi_dyn_closed_label),
  (MATCH_MP_TAC (BETA_RULE abi_dyn_branchless_closed) >>
    simp[code_action_fresh_var] >> NO_TAC),
  (MATCH_MP_TAC (BETA_RULE abi_dyn_closed_emit_op) >> simp[] >> NO_TAC),
  (MATCH_MP_TAC (BETA_RULE abi_dyn_closed_emit_inst) >> simp[mk_inst_def] >> NO_TAC),
  (MATCH_MP_TAC (BETA_RULE abi_dyn_closed_emit_void) >> simp[mk_inst_def] >> NO_TAC),
  ho_match_mp_tac (BETA_RULE abi_dyn_closed_bind),
  ho_match_mp_tac (BETA_RULE abi_dyn_closed_ignore_bind),
  conj_tac, gen_tac]));

Triviality clear_words_targets:
  !n op slot off T. (op = SSTORE \/ op = TSTORE) ==>
    (^slot_closed_unit) T (clear_slot_words op slot off n)
Proof
  Induct >> simp_tac std_ss [clear_slot_words_def] >>
  rpt gen_tac >> strip_tac >> slot_target_steps [
    (first_assum (MATCH_MP_TAC o BETA_RULE) >> simp[] >> NO_TAC)]
QED

Triviality clear_loop_skeleton:
  (do loop <- begin_slot_loop prefix cnt;
      middle (FST loop);
      end_slot_loop loop od) =
  (do hdr <- fresh_label (prefix ++ "_cond");
      body <- fresh_label (prefix ++ "_body");
      exit <- fresh_label (prefix ++ "_exit");
      ctr <- fresh_var;
      (^slot_skeleton) hdr body exit
        (do emit_inst ASSIGN [Lit 0w] [ctr]; emit_inst JMP [Label hdr] [] od)
        (do lt <- emit_op LT [Var ctr; cnt]; done_op <- emit_op ISZERO [lt];
            emit_inst JNZ [done_op; Label exit; Label body] [] od)
        (do middle ctr;
            nc <- emit_op ADD [Var ctr; Lit 1w];
            emit_inst ASSIGN [nc] [ctr]; emit_inst JMP [Label hdr] [] od)
   od)
Proof
  simp_tac std_ss [begin_slot_loop_def, end_slot_loop_def, LET_THM,
       comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return,
       pairTheory.UNCURRY]
QED

Triviality clear_loop_closed:
  (!targets ctr. (^slot_closed_unit) targets (middle ctr)) ==>
  (^slot_closed_unit) targets
    (do loop <- begin_slot_loop prefix cnt; middle (FST loop); end_slot_loop loop od)
Proof
  strip_tac >> pure_rewrite_tac [clear_loop_skeleton] >> BETA_TAC >>
  ntac 3 (ho_match_mp_tac (BETA_RULE abi_dyn_closed_bind) >>
    conj_tac >- MATCH_ACCEPT_TAC (BETA_RULE abi_dyn_closed_label) >> gen_tac) >>
  ho_match_mp_tac (BETA_RULE abi_dyn_closed_bind) >>
  conj_tac >- (MATCH_MP_TAC (BETA_RULE abi_dyn_branchless_closed) >>
    simp[code_action_fresh_var]) >> gen_tac >>
  MATCH_MP_TAC (BETA_RULE abi_dyn_skeleton_closed) >> slot_target_steps []
QED

Triviality clear_words_loop_closed:
  !targets cnt slot op. (op = SSTORE \/ op = TSTORE) ==>
  (^slot_closed_unit) targets
    (do loop <- begin_slot_loop "clear_words" cnt;
        dst <- emit_op ADD [slot; Var (FST loop)];
        emit_void op [dst; Lit 0w];
        end_slot_loop loop od)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`middle` |-> `\ctr.
    do dst <- emit_op ADD [slot; Var ctr]; emit_void op [dst; Lit 0w] od`,
    `prefix` |-> `"clear_words"`] clear_loop_closed)) >>
  simp_tac std_ss [comp_ignore_bind_def, comp_bind_assoc] >>
  (impl_tac >- slot_target_steps []) >> simp_tac std_ss []
QED

Triviality clear_elements_loop_closed:
  !targets cnt cenv slot elem op.
  (!dest T. (^slot_closed_unit) T (compile_store_empty_slots cenv dest elem op)) ==>
  (^slot_closed_unit) targets
    (do loop <- begin_slot_loop "clear_elements" cnt;
        off <- emit_op MUL [Var (FST loop); Lit (n2w (type_memory_bytes cenv elem DIV 32))];
        dst <- emit_op ADD [slot; off];
        compile_store_empty_slots cenv dst elem op;
        end_slot_loop loop od)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`middle` |-> `\ctr.
    do off <- emit_op MUL [Var ctr; Lit (n2w (type_memory_bytes cenv elem DIV 32))];
       dst <- emit_op ADD [slot; off]; compile_store_empty_slots cenv dst elem op od`,
    `prefix` |-> `"clear_elements"`] clear_loop_closed)) >>
  simp_tac std_ss [comp_ignore_bind_def, comp_bind_assoc] >>
  (impl_tac >- slot_target_steps []) >> simp_tac std_ss []
QED

Theorem slot_clear_closed_family[local]:
  (!cenv slot ty op. (op = SSTORE \/ op = TSTORE) ==>
    !T. (^slot_closed_unit) T (compile_store_empty_slots cenv slot ty op)) /\
  (!cenv slot tys off op. (op = SSTORE \/ op = TSTORE) ==>
    !T. (^slot_closed_unit) T (compile_clear_slot_members cenv slot tys off op))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- (simp_tac std_ss [Once compile_store_empty_slots_def] >>
      rpt gen_tac >> strip_tac >> gen_tac >> slot_target_steps []) >>
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  simp_tac std_ss [Once compile_store_empty_slots_def] >>
  slot_target_steps [
    (first_assum (MATCH_MP_TAC o BETA_RULE) >> simp[] >> NO_TAC)]
QED

Resume slot_clear_closed_family[dispatch]:
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  simp_tac std_ss [Once compile_store_empty_slots_def] >>
  simp_tac std_ss [LET_THM] >>
  rpt (IF_CASES_TAC >> ASM_SIMP_TAC std_ss []) >>
  TRY (Cases_on `ty` >> FULL_SIMP_TAC std_ss [vyperASTTheory.type_case_def] >>
    TRY (rename1 `ArrayT el bd` >> Cases_on `bd` >>
       FULL_SIMP_TAC std_ss [vyperASTTheory.bound_case_def])) >>
  slot_target_steps [
    (first_assum (MATCH_MP_TAC o BETA_RULE) >> simp[] >> NO_TAC),
    (MATCH_MP_TAC (BETA_RULE clear_words_targets) >> simp[] >> NO_TAC),
    (MATCH_MP_TAC (BETA_RULE clear_words_loop_closed) >> simp[] >> NO_TAC),
    MATCH_MP_TAC (BETA_RULE clear_elements_loop_closed)]
QED

Finalise slot_clear_closed_family[local]

val slot_condition_ok = ``\i. i.inst_opcode = JNZ ==>
  ?v l r. i.inst_operands = [v; Label l; Label r] /\ !lab. v <> Label lab``;

Triviality slot_condition_branchless:
  code_action (\opc. opc <> JNZ) m ==> frag_format (^slot_condition_ok) m
Proof
  simp[code_action_def, code_step_def, frag_format_def, EVERY_MEM] >> metis_tac[]
QED

Triviality slot_condition_bind_emit:
  opc <> JNZ /\
  (!v. (!lab. v <> Label lab) ==> frag_format (^slot_condition_ok) (k v)) ==>
  frag_format (^slot_condition_ok) (comp_bind (emit_op opc ops) k)
Proof
  strip_tac >>
  `frag_format (^slot_condition_ok) (emit_op opc ops)` by
    (irule slot_condition_branchless >> simp[code_action_emit_op]) >>
  simp_tac std_ss [frag_format_def, comp_bind_def] >>
  rpt gen_tac >> Cases_on `emit_op opc ops sa` >>
  gvs[] >> strip_tac >>
  rename1 `emit_op opc ops sa = (cond,mid)` >>
  `entry_shape sa mid /\ EVERY (^slot_condition_ok) (frag_code sa mid)` by
    fs[frag_format_def] >>
  `!lab. cond <> Label lab` by metis_tac[emit_op_not_label] >>
  `entry_shape mid sb /\ EVERY (^slot_condition_ok) (frag_code mid sb)` by
    (qpat_x_assum `!v. _ ==> frag_format _ _` (mp_tac o Q.SPEC `cond`) >>
     simp[frag_format_def] >> disch_then drule >> simp[]) >>
  conj_tac >- metis_tac[entry_shape_trans] >>
  drule_all frag_code_compose_perm >> strip_tac >>
  drule PERM_EVERY >> disch_then (irule o iffRL) >> simp[EVERY_APPEND]
QED

Triviality slot_condition_emit_jnz:
  (!lab. v <> Label lab) ==>
  frag_format (^slot_condition_ok) (emit_inst JNZ [v; Label l; Label r] [])
Proof
  simp[frag_format_def, emit_inst_def, comp_bind_def, fresh_id_def, emit_def,
       entry_shape_def, frag_code_same_blocks, DROP_APPEND, mk_inst_def]
QED

val slot_condition_primitives = [code_action_return, code_action_fresh_var,
  code_action_fresh_label, code_action_new_block, code_action_emit_op,
  code_action_emit_void, code_action_emit_inst];
fun slot_condition_steps extra = rpt (FIRST (extra @ [
  CHANGED_TAC BETA_TAC,
  (irule slot_condition_emit_jnz >> simp[] >> NO_TAC),
  irule slot_condition_bind_emit >> simp[] >> rpt gen_tac >> strip_tac,
  (irule slot_condition_branchless >> simp slot_condition_primitives >> NO_TAC),
  irule frag_format_bind, irule frag_format_ignore_bind, conj_tac, gen_tac]));

Triviality slot_loop_condition:
  (!prefix cnt. frag_format (^slot_condition_ok) (begin_slot_loop prefix cnt)) /\
  (!loop. frag_format (^slot_condition_ok) (end_slot_loop loop))
Proof
  conj_tac
  >- (simp_tac std_ss [begin_slot_loop_def] >> slot_condition_steps []) >>
  qx_gen_tac `loop_args` >> PairCases_on `loop_args` >> simp_tac std_ss [end_slot_loop_def] >>
  slot_condition_steps []
QED

Triviality clear_words_condition:
  !n op slot off. (op = SSTORE \/ op = TSTORE) ==>
  frag_format (^slot_condition_ok) (clear_slot_words op slot off n)
Proof
  Induct >> simp_tac std_ss [clear_slot_words_def] >>
  rpt gen_tac >> strip_tac >>
  slot_condition_steps [(first_assum MATCH_MP_TAC >> simp[] >> NO_TAC)] >> gvs[]
QED

Theorem slot_clear_condition_family[local]:
  (!cenv slot ty op. (op = SSTORE \/ op = TSTORE) ==>
    frag_format (^slot_condition_ok) (compile_store_empty_slots cenv slot ty op)) /\
  (!cenv slot tys off op. (op = SSTORE \/ op = TSTORE) ==>
    frag_format (^slot_condition_ok) (compile_clear_slot_members cenv slot tys off op))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- (simp_tac std_ss [Once compile_store_empty_slots_def] >>
      rpt gen_tac >> strip_tac >> slot_condition_steps []) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp_tac std_ss [Once compile_store_empty_slots_def] >>
  slot_condition_steps [(first_assum MATCH_MP_TAC >> simp[] >> NO_TAC)] >> gvs[]
QED

Resume slot_clear_condition_family[dispatch]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp_tac std_ss [Once compile_store_empty_slots_def, LET_THM] >>
  rpt (IF_CASES_TAC >> ASM_SIMP_TAC std_ss []) >>
  TRY (Cases_on `ty` >> FULL_SIMP_TAC std_ss [vyperASTTheory.type_case_def] >>
    TRY (rename1 `ArrayT el bd` >> Cases_on `bd` >>
       FULL_SIMP_TAC std_ss [vyperASTTheory.bound_case_def])) >>
  slot_condition_steps [
    MATCH_ACCEPT_TAC (cj 1 slot_loop_condition),
    MATCH_ACCEPT_TAC (cj 2 slot_loop_condition),
    (first_assum MATCH_MP_TAC >> simp[] >> NO_TAC),
    (MATCH_MP_TAC clear_words_condition >> simp[] >> NO_TAC)] >>
  fs[]
QED

Finalise slot_clear_condition_family[local]

Theorem clear_slots_control_region:
  compile_store_empty_slots cenv dst ty op sa = ((),sb) /\
  (op = SSTORE \/ op = TSTORE) ==>
  cs_extends sa sb /\
  !bb lbl.
    EVERY (\i. ~is_terminator i.inst_opcode) sa.cs_current_insts /\
    MEM bb (emitted_blocks sa sb) /\ MEM lbl (bb_succs bb) ==>
    lbl = sb.cs_current_bb \/
    MEM lbl (MAP (\b. b.bb_label) (emitted_blocks sa sb))
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `slot_clear_code (compile_store_empty_slots cenv dst ty op)` by
    metis_tac[slot_clear_code_family] >>
  `code_step (\opc. MEM opc
    [ADD; MUL; ASSIGN; LT; ISZERO; JMP; JNZ; SSTORE; TSTORE; INVALID]) sa sb` by
    fs[slot_clear_code_def, code_action_def] >>
  `entry_shape sa sb /\
   EVERY (\i. i.inst_opcode = INVALID ==> i.inst_operands = []) (frag_code sa sb)` by
    fs[slot_clear_code_def, bare_invalid_def, frag_format_def] >>
  conj_tac >- simp[entry_shape_extends] >>
  rpt gen_tac >> strip_tac >>
  drule_all emitted_edge_in_frag_code >> strip_tac >>
  `MEM i.inst_opcode
    [ADD; MUL; ASSIGN; LT; ISZERO; JMP; JNZ; SSTORE; TSTORE; INVALID]` by
    (fs[code_step_def, EVERY_MEM] >> res_tac >> fs[]) >>
  `i.inst_opcode <> INVALID` by
    (strip_tac >>
     qpat_x_assum `EVERY _ (frag_code sa sb)`
       (mp_tac o Q.SPEC `i` o SIMP_RULE std_ss [EVERY_MEM]) >>
     simp[] >> strip_tac >> fs[]) >>
  `i.inst_opcode = JMP \/ i.inst_opcode = JNZ` by
    gvs[is_terminator_def] >>
  `EVERY ((^slot_jump) ((^slot_available) sa sb)) (frag_code sa sb)` by
    (mp_tac (Q.SPECL [`cenv`,`dst`,`ty`,`op`] (cj 1 slot_clear_closed_family)) >>
     impl_tac >- simp[] >>
     disch_then (mp_tac o Q.SPEC `{}:string set`) >>
     simp_tac std_ss [EMPTY_UNION] >> disch_then drule >> simp[]) >>
  qpat_x_assum `EVERY ((^slot_jump) _) (frag_code sa sb)`
    (mp_tac o Q.SPEC `i` o SIMP_RULE std_ss [EVERY_MEM]) >>
  simp[] >> strip_tac >>
  Cases_on `i.inst_opcode = JMP`
  >- (fs[MEM_MAP] >> metis_tac[]) >>
  `frag_format (^slot_condition_ok) (compile_store_empty_slots cenv dst ty op)` by
    metis_tac[slot_clear_condition_family] >>
  fs[frag_format_def, EVERY_MEM, MEM_MAP] >>
  res_tac >> fs[] >> metis_tac[]
QED

Triviality added_insts_mem_frag_code:
  cs_extends a b /\ MEM i (added_insts a b) ==> MEM i (frag_code a b)
Proof
  strip_tac >> fs[cs_extends_def] >>
  `emitted_blocks a b = new` by metis_tac[emitted_blocks_append] >>
  Cases_on `new = []`
  >- gvs[added_insts_def, state_insts_def, frag_code_def, exprLoweringPropsTheory.emitted_insts_def,
         all_blocks_def, MAP_APPEND, FLAT_APPEND, DROP_APPEND, DROP_LENGTH_TOO_LONG] >>
  `REVERSE new = LAST new :: REVERSE (FRONT new)` by
    (drule APPEND_FRONT_LAST >> disch_then (mp_tac o AP_TERM ``REVERSE : basic_block list -> basic_block list``) >>
     PURE_REWRITE_TAC [REVERSE_APPEND, REVERSE_DEF, APPEND] >> metis_tac[]) >>
  `?ext. (LAST new).bb_instructions = a.cs_current_insts ++ ext` by
    fs[IS_PREFIX_APPEND] >>
  gvs[added_insts_def, state_insts_def, frag_code_def, all_blocks_def,
      REVERSE_APPEND, MAP_APPEND, FLAT_APPEND, DROP_APPEND, DROP_LENGTH_TOO_LONG, MEM_APPEND,
      MEM_FLAT, MEM_MAP, MEM_REVERSE, NULL_EQ] >>
  qpat_x_assum `MEM i (DROP _ _)` (mp_tac o MATCH_MP MEM_DROP_IMP) >>
  simp[MEM_FLAT, MEM_MAP, MEM_REVERSE]
QED

Triviality slot_clear_format_full_targets:
  frag_format (^slot_condition_ok) m /\ slot_clear_code m /\ m a = (x,b) /\
  MEM i (added_insts a b) ==> get_successors i = extend_window_targets i
Proof
  strip_tac >> fs[frag_format_def] >>
  `MEM i (frag_code a b)` by metis_tac[entry_shape_extends, added_insts_mem_frag_code] >>
  Cases_on `i.inst_opcode = JNZ` >-
    (fs[EVERY_MEM] >> res_tac >>
     simp[extend_window_targets_def, get_successors_def, is_terminator_def] >>
     rename1 `i.inst_operands = [v;Label l;Label r]` >>
     Cases_on `v` >> gvs[get_label_def]) >>
  `MEM i.inst_opcode [ADD;MUL;ASSIGN;LT;ISZERO;JMP;JNZ;SSTORE;TSTORE;INVALID]` by
    (fs[slot_clear_code_def, code_action_def, code_step_def, EVERY_MEM] >> metis_tac[]) >>
  `i.inst_opcode = INVALID ==> i.inst_operands = []` by
    (fs[slot_clear_code_def, bare_invalid_def, frag_format_def, EVERY_MEM] >> metis_tac[]) >>
  gvs[extend_window_targets_def, get_successors_def, is_terminator_def]
QED

Theorem slot_clear_full_target_coverage:
  (opc = SSTORE \/ opc = TSTORE) ==>
  ((!i. MEM i (added_insts a (SND (compile_store_empty_slots ce dst ty opc a))) ==>
      get_successors i = extend_window_targets i) /\
   (!i. MEM i (added_insts a (SND (compile_clear_slot_members ce dst tys off opc a))) ==>
      get_successors i = extend_window_targets i))
Proof
  strip_tac >>
  `frag_format (^slot_condition_ok) (compile_store_empty_slots ce dst ty opc) /\
   frag_format (^slot_condition_ok) (compile_clear_slot_members ce dst tys off opc) /\
   slot_clear_code (compile_store_empty_slots ce dst ty opc) /\
   slot_clear_code (compile_clear_slot_members ce dst tys off opc)` by
    metis_tac[slot_clear_condition_family, slot_clear_code_family] >>
  Cases_on `compile_store_empty_slots ce dst ty opc a` >>
  Cases_on `compile_clear_slot_members ce dst tys off opc a` >>
  gvs[] >> metis_tac[slot_clear_format_full_targets]
QED
