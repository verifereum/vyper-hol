Theory o2RestoreTypedChildScopeScratch
Ancestors
  o2LoweringNamesUsersScratch loweringShapeDefs bodyFullExtendCodeCuts
  typedCopyDomain pointerConfinedDefs pointerClosure functionInlinerRestoreContract
  functionInlinerRestoreDiscipline functionInlinerDecodeHeadroom decodeAbortDefs
  loweringCallBudgetHistory loweringStateRelDefs compilerInstructionSuffix
  runtimePeakMemoryCode slotLoopFirstRepeat stmtLowering compileEnv context fragExec venomInst
  loweringShapeRules emitHelper emitHelperProps exprLoweringProps
  pred_set list

val flat_bytestring_copy_len = SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def,
  comp_bind_assoc, fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def;

val decode_copy_scope = ``
  \first last R A.
    cs_extends first last /\ first.cs_next_var <= last.cs_next_var /\ R SUBSET A /\
    (!v. v IN A ==> not_fresh_at last v) /\
    (!v. v IN A DIFF R ==> ~not_fresh_at first v /\
      ?i. MEM i (added_insts first last) /\ MEM v i.inst_outputs) /\
    (!i x. MEM i (added_insts first last) /\ MEM (Var x) i.inst_operands ==>
      not_fresh_at last x) /\
    (!i x y. MEM i (added_insts first last) /\
      is_pointer_preserving_op i.inst_opcode /\ MEM (Var x) i.inst_operands /\
      x IN A /\ MEM y i.inst_outputs ==> y IN A) /\
    (!i x. MEM i (added_insts first last) /\
      MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; GT; ISZERO] /\
      MEM (Var x) i.inst_operands ==> x NOTIN A)
``;

Triviality decode_copy_scope_unchanged:
  cs_extends first last /\ first.cs_next_var <= last.cs_next_var /\
  added_insts first last = [] /\ (!v. v IN R ==> not_fresh_at first v) ==>
  ^decode_copy_scope first last R R
Proof
  simp[SUBSET_REFL] >> metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]
QED

Triviality decode_copy_scope_trans:
  ^decode_copy_scope first mid R A /\ ^decode_copy_scope mid last A B ==>
  ^decode_copy_scope first last R B
Proof
  simp_tac bool_ss [] >> strip_tac >>
  drule_all_then SUBST1_TAC compilerInstructionSuffixTheory.added_insts_append >>
  `!v. v IN B /\ not_fresh_at mid v ==> v IN A` by
    (rpt strip_tac >> CCONTR_TAC >> gvs[IN_DIFF]) >>
  simp_tac bool_ss [MEM_APPEND] >>
  rpt conj_tac
  >- metis_tac[cs_extends_trans]
  >- metis_tac[arithmeticTheory.LESS_EQ_TRANS]
  >- metis_tac[SUBSET_TRANS]
  >- (gen_tac >> disch_tac >> Cases_on `v IN A`
      >- (gvs[IN_DIFF] >> metis_tac[]) >>
      `~not_fresh_at mid v /\ ?i. MEM i (added_insts mid last) /\ MEM v i.inst_outputs`
        by (qpat_assum `!v. v IN B DIFF A ==> _` irule >> fs[IN_DIFF]) >>
      metis_tac[loweringShapeDefsTheory.not_fresh_at_mono])
  >- (rpt strip_tac >> metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]) >>
  rpt strip_tac >> metis_tac[SUBSET_DEF]
QED

val decode_copy_action = ``
  \pre (f:compile_state -> 'a # compile_state) post.
    !st R u st'. (!v. v IN R ==> not_fresh_at st v) /\ pre st R /\
      f st = (u,st') ==>
    ?A. ^decode_copy_scope st st' R A /\ post u st' A
``;

val decode_copy_result_action = inst [alpha |-> beta] decode_copy_action;
val decode_copy_operand_action = inst [alpha |-> ``:operand``] decode_copy_action;
val decode_copy_string_action = inst [alpha |-> ``:string``] decode_copy_action;
val decode_copy_unit_action = inst [alpha |-> ``:unit``] decode_copy_action;

Triviality decode_copy_bind:
  ^decode_copy_action pre f mid /\
  (!x. ^decode_copy_result_action (mid x) (g x) post) ==>
  ^decode_copy_result_action pre (comp_bind f g) post
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >>
  simp_tac bool_ss [comp_bind_def, LET_THM, pairTheory.UNCURRY] >>
  Cases_on `f st` >> simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >> strip_tac >>
  rename1 `f st = (x,b)` >>
  qpat_x_assum `!st R u st'. _ ==> _` (qspecl_then [`st`,`R`,`x`,`b`] mp_tac) >>
  asm_simp_tac bool_ss [] >> disch_then (qx_choose_then `A` strip_assume_tac) >>
  qpat_x_assum `!x st R v st'. _ ==> _` (qspecl_then [`x`,`b`,`A`,`u`,`st'`] mp_tac) >>
  asm_simp_tac bool_ss [] >> disch_then (qx_choose_then `B` strip_assume_tac) >>
  qexists_tac `B` >> asm_simp_tac bool_ss [] >>
  mp_tac (BETA_RULE (Q.INST [`first` |-> `st`, `mid` |-> `b`, `last` |-> `st'`]
    decode_copy_scope_trans)) >>
  asm_rewrite_tac[]
QED

val decode_reads = ``\ops R. ?v. MEM (Var v) ops /\ v IN R``;
val decode_sensitive = ``\opc. MEM opc [MLOAD; ILOAD; SHA3; ASSERT; GT; ISZERO]``;
val decode_allocated = ``\st ops. !v. MEM (Var v) ops ==> not_fresh_at st v``;

Triviality decode_copy_emit_op:
  ^decode_copy_operand_action
    (\st R. ^decode_allocated st ops /\
      ((^decode_sensitive opc \/ clean /\ is_pointer_preserving_op opc) ==> ~^decode_reads ops R))
    (emit_op opc ops)
    (\out st A. ^decode_allocated st [out] /\
      (clean ==> ~^decode_reads [out] A))
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  drule_then strip_assume_tac loweringShapeRulesTheory.emit_op_facts >>
  drule_then strip_assume_tac added_insts_emit_op >>
  `cs_extends st st'` by fs[ci_mono_def] >>
  gvs[] >> rename1 `~not_fresh_at st out` >>
  Cases_on `is_pointer_preserving_op opc /\ ^decode_reads ops R`
  >- (qexists_tac `out INSERT R` >>
      `~MEM (Var out) ops` by metis_tac[] >>
      fs[mk_inst_def, SUBSET_DEF, IN_DIFF] >>
      metis_tac[loweringShapeDefsTheory.not_fresh_at_mono, arithmeticTheory.LESS_EQ_ADD]) >>
  qexists_tac `R` >>
  fs[mk_inst_def, SUBSET_DEF, IN_DIFF] >>
  metis_tac[loweringShapeDefsTheory.not_fresh_at_mono, arithmeticTheory.LESS_EQ_ADD]
QED

Triviality decode_copy_emit_inst:
  ^decode_copy_unit_action
    (\st R. ^decode_allocated st ops /\
      ((is_pointer_preserving_op opc /\ outs <> [] \/ ^decode_sensitive opc) ==>
        ~^decode_reads ops R))
    (emit_inst opc ops outs) (\u st A. T)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  drule_then strip_assume_tac added_insts_emit_inst >>
  `st'.cs_next_var = st.cs_next_var` by
    (gvs[loweringShapeRulesTheory.emit_inst_eq]) >>
  qexists_tac `R` >> fs[ci_mono_def, mk_inst_def, SUBSET_DEF, IN_DIFF] >>
  Cases_on `outs` >> fs[not_fresh_at_def] >>
  rpt strip_tac >> metis_tac[]
QED

Triviality decode_copy_keeps_allocated:
  ^decode_copy_scope a b R A /\ ^decode_allocated a ops ==>
  ^decode_allocated b ops /\ (~^decode_reads ops R ==> ~^decode_reads ops A)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  metis_tac[IN_DIFF, loweringShapeDefsTheory.not_fresh_at_mono]
QED

val decode_safe = ``\st R ops. ^decode_allocated st ops /\ ~^decode_reads ops R``;

Triviality decode_copy_conseq:
  ^decode_copy_action pre f post /\ (!st R. pre' st R ==> pre st R) /\
  (!u st R. post u st R ==> post' u st R) ==>
  ^decode_copy_action pre' f post'
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  `pre st R` by (first_assum irule >> asm_rewrite_tac[]) >>
  qpat_x_assum `!st R u st'. _` (qspecl_then [`st`,`R`,`u`,`st'`] mp_tac) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qx_choose_then `A` strip_assume_tac) >>
  `post' u st' A` by (qpat_assum `!u st R. post u st R ==> _` irule >> asm_rewrite_tac[]) >>
  qexists_tac `A` >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality decode_copy_frame:
  ^decode_copy_action pre f post ==>
  ^decode_copy_action
    (\st R. pre st R /\ ^decode_allocated st ops /\ ^decode_safe st R safe)
    f (\u st A. post u st A /\ ^decode_allocated st ops /\ ^decode_safe st A safe)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  qpat_x_assum `!st R u st'. _` (qspecl_then [`st`,`R`,`u`,`st'`] mp_tac) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qx_choose_then `A` strip_assume_tac) >>
  map_every (fn operands =>
    mp_tac (BETA_RULE (Q.INST [`a` |-> `st`, `b` |-> `st'`, `ops` |-> operands]
      decode_copy_keeps_allocated)) >>
    (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
    strip_tac) [`safe`,`ops`] >>
  qexists_tac `A` >> rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC,
    qpat_assum `~(?v. MEM (Var v) safe /\ v IN R) ==> _` mp_tac >>
    asm_simp_tac bool_ss [NOT_EXISTS_THM, DE_MORGAN_THM]]
QED

Triviality decode_copy_return:
  ^decode_copy_action (\st R. T) (return v) (\out st R. out = v)
Proof
  simp_tac bool_ss [comp_return_def, pairTheory.PAIR_EQ] >> rpt strip_tac >> gvs[] >>
  qexists_tac `R` >> simp[added_insts_def, cs_extends_refl]
QED

Triviality decode_copy_labels:
  (!tag. ^decode_copy_string_action
        (\st R. T) (fresh_label tag) (\u st R. T)) /\
  (!lbl. ^decode_copy_string_action (\st R. T) (new_block lbl) (\u st R. T))
Proof
  simp_tac bool_ss [] >> rpt strip_tac >> qexists_tac `R` >>
  mp_tac (BETA_RULE (Q.INST [`first` |-> `st`, `last` |-> `st'`]
    decode_copy_scope_unchanged))
  >- (drule added_insts_fresh_label >> fs[ci_mono_def] >> gvs[fresh_label_def]) >>
  drule added_insts_new_block >> fs[ci_mono_def] >> gvs[new_block_def]
QED

Triviality decode_copy_fresh_var:
  ^decode_copy_string_action
    (\st R. T) fresh_var (\v st R. ^decode_safe st R [Var v])
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  mp_tac (Q.SPEC `st` ci_mono_fresh_var) >> asm_simp_tac bool_ss [pairTheory.SND, ci_mono_def] >>
  strip_tac >>
  `added_insts st st' = []` by
    (gvs[fresh_var_def, added_insts_def, state_insts_def, all_blocks_def] >>
     rewrite_tac[GSYM LENGTH_APPEND, DROP_LENGTH_NIL]) >>
  qexists_tac `R` >> conj_tac
  >- (mp_tac (BETA_RULE (Q.INST [`first` |-> `st`, `last` |-> `st'`]
        decode_copy_scope_unchanged)) >> gvs[]) >>
  gvs[fresh_var_def, not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
  strip_tac >> first_x_assum drule >>
  disch_then (qspec_then `st.cs_next_var` mp_tac) >> simp[]
QED

Triviality decode_copy_next:
  ^decode_copy_action req f out /\
  (!st R. ^decode_allocated st ops /\ ^decode_safe st R safe ==> req st R) /\
  (!x. ^decode_copy_result_action
    (\st R. out x st R /\ ^decode_allocated st ops /\ ^decode_safe st R safe) (g x) post) ==>
  ^decode_copy_result_action
    (\st R. ^decode_allocated st ops /\ ^decode_safe st R safe) (comp_bind f g) post
Proof
  rule_assum_tac BETA_RULE >> strip_tac >> irule decode_copy_bind >>
  qexists_tac `\x st R. out x st R /\ ^decode_allocated st ops /\ ^decode_safe st R safe` >>
  conj_tac >- (rule_assum_tac (SIMP_RULE bool_ss []) >> simp_tac bool_ss [] >> first_assum ACCEPT_TAC) >>
  irule decode_copy_conseq >>
  qexistsl_tac [`\x st R. out x st R /\ ^decode_allocated st ops /\ ^decode_safe st R safe`,
               `\st R. req st R /\ ^decode_allocated st ops /\ ^decode_safe st R safe`] >>
  conj_tac >- simp_tac bool_ss [] >>
  conj_tac >- (simp_tac bool_ss [] >> metis_tac[]) >>
  irule decode_copy_frame >> first_assum ACCEPT_TAC
QED

val decode_step_ss = srw_ss () ++ rewrites
  [is_pointer_preserving_op_def, NOT_EXISTS_THM, DE_MORGAN_THM];

fun decode_emit opc args clean = Q.INST [`opc` |-> opc, `ops` |-> args,
  `clean` |-> (if clean then `T` else `F`)] decode_copy_emit_op;

fun decode_step th =
  CONV_TAC (RATOR_CONV (RAND_CONV (DEPTH_CONV BETA_CONV))) >>
  irule (MATCH_MP (ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO] decode_copy_next) th) >>
  conj_tac >- (simp_tac decode_step_ss [] >> metis_tac[]);

fun decode_keep allocated excluded =
  let
    val ops = Parse.Term (allocated @ [QUOTE ":operand list"])
    val safe = Parse.Term (excluded @ [QUOTE ":operand list"])
  in
    irule decode_copy_conseq >>
    qexistsl_tac [`\u st R. T`, `\st R. ^decode_allocated st ^ops /\ ^decode_safe st R ^safe`] >>
    conj_tac >- simp_tac bool_ss [] >>
    conj_tac >- (simp_tac decode_step_ss [] >> metis_tac[])
  end;

Triviality decode_emit_void:
  emit_void opc ops = emit_inst opc ops []
Proof
  simp[FUN_EQ_THM, emitHelperTheory.emit_void_def, emitHelperTheory.emit_inst_def]
QED

Triviality decode_copy_dyn_prefix:
  (!length. ^decode_copy_unit_action (\st R.
    ^decode_allocated st [dst] /\ ^decode_safe st R [src;length])
    (k length) (\u st R. T)) ==>
  ^decode_copy_unit_action (\st R. ^decode_allocated st [dst] /\ ^decode_safe st R [src])
    (do length <- emit_op MLOAD [src];
        too_long <- emit_op GT [length; Lit (n2w capacity)];
        ok <- emit_op ISZERO [too_long];
        emit_void ASSERT [ok];
        emit_void MSTORE [dst;length];
        k length
     od) (\u st R. T)
Proof
  strip_tac >> PURE_REWRITE_TAC [decode_emit_void, comp_ignore_bind_def] >>
  decode_step (decode_emit `MLOAD` `[src]` true) >>
  qx_gen_tac `length` >> decode_keep `[dst]` `[src;length]` >>
  decode_step (decode_emit `GT` `[length;Lit (n2w capacity)]` true) >>
  qx_gen_tac `too_long` >> decode_keep `[dst]` `[src;length;too_long]` >>
  decode_step (decode_emit `ISZERO` `[too_long]` true) >>
  qx_gen_tac `ok` >> decode_keep `[dst]` `[src;length;ok]` >>
  decode_step (Q.INST [`opc` |-> `ASSERT`, `ops` |-> `[ok]`, `outs` |-> `[]`]
    decode_copy_emit_inst) >>
  gen_tac >> decode_keep `[dst]` `[src;length]` >>
  decode_step (Q.INST [`opc` |-> `MSTORE`, `ops` |-> `[dst;length]`, `outs` |-> `[]`]
    decode_copy_emit_inst) >>
  gen_tac >> CONV_TAC (RATOR_CONV (RAND_CONV (DEPTH_CONV BETA_CONV))) >>
  decode_keep `[dst]` `[src;length]` >>
  first_assum (fn th => ACCEPT_TAC (Q.SPEC `length` th))
QED

fun decode_inst opc args outs =
  decode_step (Q.INST [`opc` |-> opc, `ops` |-> args, `outs` |-> outs]
    decode_copy_emit_inst);

fun decode_label th tag = decode_step (Q.SPEC tag (CONJUNCT1 th));
fun decode_block th lbl = decode_step (Q.SPEC lbl (CONJUNCT2 th));

Triviality decode_copy_array_loop:
  (!dp sp. ^decode_copy_unit_action
    (\st R. ^decode_allocated st [dp] /\ ^decode_safe st R [sp])
    (child dp sp) (\u st R. T)) ==>
  ^decode_copy_unit_action (\st R. ^decode_allocated st [dst] /\ ^decode_safe st R [src;length])
    (do cond_lbl <- fresh_label cond_tag;
        body_lbl <- fresh_label body_tag;
        exit_lbl <- fresh_label exit_tag;
        counter <- fresh_var;
        emit_inst ASSIGN [Lit 0w] [counter];
        emit_inst JMP [Label cond_lbl] [];
        new_block cond_lbl;
        lt_op <- emit_op LT [Var counter;length];
        done_op <- emit_op ISZERO [lt_op];
        emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
        new_block body_lbl;
        src_off <- emit_op MUL [Var counter; Lit (n2w src_sz)];
        dst_off <- emit_op MUL [Var counter; Lit (n2w dst_sz)];
        sp <- emit_op ADD [src;src_off];
        dp <- emit_op ADD [dst;dst_off];
        child dp sp;
        new_ctr <- emit_op ADD [Var counter; Lit 1w];
        emit_inst ASSIGN [new_ctr] [counter];
        emit_inst JMP [Label cond_lbl] [];
        new_block exit_lbl;
        return ()
     od) (\u st R. T)
Proof
  strip_tac >> PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  decode_label decode_copy_labels `cond_tag` >>
  qx_gen_tac `cond_lbl` >> decode_keep `[dst]` `[src;length]` >>
  decode_label decode_copy_labels `body_tag` >>
  qx_gen_tac `body_lbl` >> decode_keep `[dst]` `[src;length]` >>
  decode_label decode_copy_labels `exit_tag` >>
  qx_gen_tac `exit_lbl` >> decode_keep `[dst]` `[src;length]` >>
  decode_step decode_copy_fresh_var >>
  qx_gen_tac `counter` >> decode_keep `[dst]` `[src;length;Var counter]` >>
  decode_inst `ASSIGN` `[Lit 0w]` `[counter]` >>
  gen_tac >> decode_keep `[dst]` `[src;length;Var counter]` >>
  decode_inst `JMP` `[Label cond_lbl]` `[]` >>
  gen_tac >> decode_keep `[dst]` `[src;length;Var counter]` >>
  decode_block decode_copy_labels `cond_lbl` >>
  gen_tac >> decode_keep `[dst]` `[src;length;Var counter]` >>
  decode_step (decode_emit `LT` `[Var counter;length]` true) >>
  qx_gen_tac `lt_op` >> decode_keep `[dst]` `[src;Var counter;lt_op]` >>
  decode_step (decode_emit `ISZERO` `[lt_op]` true) >>
  qx_gen_tac `done_op` >> decode_keep `[dst;done_op]` `[src;Var counter]` >>
  decode_inst `JNZ` `[done_op;Label exit_lbl;Label body_lbl]` `[]` >>
  gen_tac >> decode_keep `[dst]` `[src;Var counter]` >>
  decode_block decode_copy_labels `body_lbl` >>
  gen_tac >> decode_keep `[dst]` `[src;Var counter]` >>
  decode_step (decode_emit `MUL` `[Var counter;Lit (n2w src_sz)]` true) >>
  qx_gen_tac `src_off` >> decode_keep `[dst]` `[src;Var counter;src_off]` >>
  decode_step (decode_emit `MUL` `[Var counter;Lit (n2w dst_sz)]` true) >>
  qx_gen_tac `dst_off` >> decode_keep `[dst;dst_off]` `[src;Var counter;src_off]` >>
  decode_step (decode_emit `ADD` `[src;src_off]` true) >>
  qx_gen_tac `sp` >> decode_keep `[dst;dst_off]` `[sp;Var counter]` >>
  decode_step (decode_emit `ADD` `[dst;dst_off]` false) >>
  qx_gen_tac `dp` >> decode_keep `[dp]` `[sp;Var counter]` >>
  first_assum (decode_step o Q.SPECL [`dp`,`sp`]) >>
  gen_tac >> decode_keep `[]` `[Var counter]` >>
  decode_step (decode_emit `ADD` `[Var counter; Lit 1w]` true) >>
  qx_gen_tac `new_ctr` >> decode_keep `[]` `[new_ctr]` >>
  decode_inst `ASSIGN` `[new_ctr]` `[counter]` >>
  gen_tac >> decode_keep `[]` `[]` >>
  decode_inst `JMP` `[Label cond_lbl]` `[]` >>
  gen_tac >> decode_keep `[]` `[]` >>
  decode_block decode_copy_labels `exit_lbl` >>
  gen_tac >> CONV_TAC (RATOR_CONV (RAND_CONV (DEPTH_CONV BETA_CONV))) >>
  irule decode_copy_conseq >>
  qexistsl_tac [`\(u:unit) st R. u = ()`, `\st R. T`] >>
  simp_tac bool_ss [decode_copy_return]
QED

Triviality decode_copy_memory:
  ^decode_copy_unit_action
    (\st R. ^decode_allocated st [dst;src]) (compile_copy_memory dst src n)
    (\u st R. T)
Proof
  Cases_on `n` >> PURE_REWRITE_TAC [compile_copy_memory_def, decode_emit_void] >>
  irule decode_copy_conseq
  >- (qexistsl_tac [`\(u:unit) st R. u = ()`, `\st R. T`] >>
      simp_tac bool_ss [decode_copy_return]) >>
  qexistsl_tac [`\(u:unit) st R. T`,
    `\st R. ^decode_allocated st [dst;src;Lit (n2w (SUC n'))] /\
       ((is_pointer_preserving_op MCOPY /\ ([]:string list) <> [] \/ ^decode_sensitive MCOPY) ==>
         ~^decode_reads [dst;src;Lit (n2w (SUC n'))] R)`] >>
  conj_tac >- simp_tac bool_ss [] >>
  conj_tac >- simp_tac decode_step_ss [] >>
  irule decode_copy_emit_inst
QED

val decode_store_action = ``
  \dst src m. ^decode_copy_unit_action
    (\st R. ^decode_allocated st [dst] /\ ^decode_safe st R [src]) m (\u st R. T)
``;

val decode_store_conv = RATOR_CONV (RATOR_CONV BETA_CONV) THENC RATOR_CONV BETA_CONV THENC BETA_CONV;
val decode_store_unfold = CONV_TAC decode_store_conv;

Triviality decode_store_raw:
  ^decode_store_action dst src (compile_copy_memory dst src n)
Proof
  decode_store_unfold >> irule decode_copy_conseq >>
  qexistsl_tac [`\(u:unit) st R. T`, `\st R. ^decode_allocated st [dst;src]`] >>
  conj_tac >- simp_tac bool_ss [] >>
  conj_tac >- (simp_tac (srw_ss ()) [] >> metis_tac[]) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> ACCEPT_TAC (BETA_RULE decode_copy_memory)
QED

fun decode_copy_finish opc args =
  CONV_TAC (RATOR_CONV (RAND_CONV (DEPTH_CONV BETA_CONV))) >>
  irule decode_copy_conseq >>
  qexistsl_tac [`\(u:unit) st R. T`, `\st R. ^decode_allocated st ^args /\
    ((is_pointer_preserving_op ^opc /\ ([]:string list) <> [] \/ ^decode_sensitive ^opc) ==>
      ~^decode_reads ^args R)`] >>
  conj_tac >- simp_tac bool_ss [] >>
  conj_tac >- (simp_tac decode_step_ss [] >> metis_tac[]) >>
  irule decode_copy_emit_inst;

Triviality decode_copy_word_arm:
  ^decode_store_action dst src
    (do value <- emit_op MLOAD [src]; emit_void MSTORE [dst;value] od)
Proof
  decode_store_unfold >> PURE_REWRITE_TAC [decode_emit_void] >>
  decode_step (decode_emit `MLOAD` `[src]` true) >>
  qx_gen_tac `copied` >> decode_copy_finish ``MSTORE`` ``[dst;copied]:operand list``
QED

Triviality decode_copy_bytestring_arm:
  ^decode_store_action dst src (compile_store_bytestring src dst)
Proof
  decode_store_unfold >>
  PURE_REWRITE_TAC [compile_store_bytestring_def, flat_bytestring_copy_len, decode_emit_void] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REDEPTH_CONV (BETA_CONV ORELSEC REWR_CONV comp_bind_assoc)))) >>
  decode_step (decode_emit `MLOAD` `[src]` true) >>
  qx_gen_tac `len` >> decode_keep `[dst]` `[src;len]` >>
  decode_step (decode_emit `NOT` `[Lit 31w]` true) >>
  qx_gen_tac `mask` >> decode_keep `[dst]` `[src;len;mask]` >>
  decode_step (decode_emit `ADD` `[len;Lit 31w]` true) >>
  qx_gen_tac `padded` >> decode_keep `[dst]` `[src;padded;mask]` >>
  decode_step (decode_emit `AND` `[padded;mask]` true) >>
  qx_gen_tac `rounded` >> decode_keep `[dst]` `[src;rounded]` >>
  decode_step (decode_emit `ADD` `[rounded;Lit 32w]` true) >>
  qx_gen_tac `copy_sz` >> decode_copy_finish ``MCOPY`` ``[dst;src;copy_sz]:operand list``
QED

Triviality decode_copy_field_offset:
  ^decode_copy_operand_action
    (\st R. ^decode_allocated st [offset_base] /\ (clean ==> ~^decode_reads [offset_base] R))
    (compile_with_byte_offset offset_base off)
    (\out st R. ^decode_allocated st [out] /\ (clean ==> ~^decode_reads [out] R))
Proof
  Cases_on `off` >> PURE_REWRITE_TAC [compile_with_byte_offset_clauses]
  >- (simp_tac bool_ss [comp_return_def, pairTheory.PAIR_EQ] >> rpt strip_tac >> gvs[] >>
      qexists_tac `R` >> simp[added_insts_def, cs_extends_refl]) >>
  irule decode_copy_conseq >>
  qexistsl_tac
    [`\out st R. ^decode_allocated st [out] /\ (clean ==> ~^decode_reads [out] R)`,
     `\st R. ^decode_allocated st [offset_base;Lit (n2w (SUC n))] /\
      ((^decode_sensitive ADD \/ clean /\ is_pointer_preserving_op ADD) ==>
       ~^decode_reads [offset_base;Lit (n2w (SUC n))] R)`] >>
  conj_tac >- simp_tac bool_ss [] >>
  conj_tac >- simp_tac decode_step_ss [] >>
  irule decode_copy_emit_op
QED

fun decode_field_offset operand off clean =
  decode_step (Q.INST [`offset_base` |-> operand, `off` |-> off,
    `clean` |-> (if clean then `T` else `F`)] decode_copy_field_offset);

fun decode_field_cons g =
  (decode_store_unfold >> PURE_REWRITE_TAC [comp_ignore_bind_def] >>
   decode_field_offset `dst` `d` false >>
   qx_gen_tac `dp` >> decode_keep `[dst;dp]` `[src]` >>
   decode_field_offset `src` `s` true >>
   qx_gen_tac `sp` >> decode_keep `[dst;dp]` `[src;sp]` >>
   first_assum (decode_step o CONV_RULE decode_store_conv o Q.SPECL [`dp`,`sp`]) >>
   gen_tac >> CONV_TAC (RATOR_CONV (RAND_CONV (DEPTH_CONV BETA_CONV))) >>
   decode_keep `[dst]` `[src]` >>
   first_assum (ACCEPT_TAC o CONV_RULE decode_store_conv)) g;

Triviality decode_copy_fields_cons:
  (!dp sp. ^decode_store_action dp sp
    (compile_store_memory_typed ce dp dt sp st)) /\
  ^decode_store_action dst src
    (compile_typed_copy_fields ce dst src dts sts
      (d + type_memory_bytes ce dt) (s + type_memory_bytes ce st)) ==>
  ^decode_store_action dst src
    (compile_typed_copy_fields ce dst src (dt::dts) (st::sts) d s)
Proof
  strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
  PURE_REWRITE_TAC [LET_THM] >> decode_field_cons
QED

Triviality decode_copy_fixed_array_arm:
  ((!dp sp. ^decode_store_action dp sp
    (compile_store_memory_typed ce dp dt sp st)) ==>
    ^decode_store_action dst src (compile_copy_sarray_typed ce dst dt src st n))
  /\
  ((type_memory_bytes ce dt = type_memory_bytes ce st /\
    ~is_abi_dynamic ce.ce_struct_fields dt) ==>
    ^decode_store_action dst src (compile_copy_sarray_typed ce dst dt src st n))
Proof
  conj_tac >> strip_tac >> decode_store_unfold >>
  PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> PURE_REWRITE_TAC [LET_THM] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (DEPTH_CONV BETA_CONV))) >>
  ASM_REWRITE_TAC [comp_ignore_bind_def] >> REPEAT IF_CASES_TAC >>
  FIRST [MATCH_ACCEPT_TAC (CONV_RULE decode_store_conv decode_store_raw),
    decode_keep `[dst]` `[src;Lit (n2w n)]` >>
    ho_match_mp_tac (REWRITE_RULE [comp_ignore_bind_def] decode_copy_array_loop) >>
    qx_genl_tac [`dp`,`sp`] >>
    first_assum (ACCEPT_TAC o CONV_RULE decode_store_conv o Q.SPECL [`dp`,`sp`])]
QED

fun decode_dynamic_array g =
  (decode_store_unfold >>
   PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
   PURE_REWRITE_TAC [LET_THM] >>
   CONV_TAC (RATOR_CONV (RAND_CONV (DEPTH_CONV BETA_CONV))) >>
   ho_match_mp_tac decode_copy_dyn_prefix >>
   qx_gen_tac `length` >> decode_keep `[dst]` `[src;length]` >>
   decode_step (decode_emit `ADD` `[src;Lit 32w]` true) >>
   qx_gen_tac `src_data` >> decode_keep `[dst]` `[src_data;length]` >>
   decode_step (decode_emit `ADD` `[dst;Lit 32w]` false) >>
   qx_gen_tac `dst_data` >>
   CONV_TAC (RATOR_CONV (RAND_CONV (DEPTH_CONV BETA_CONV))) >>
   ASM_REWRITE_TAC [] >>
   decode_keep `[dst_data]` `[src_data;length]`) g;

val decode_dynamic_raw =
  PURE_REWRITE_TAC [compile_copy_memory_dynamic_def, decode_emit_void] >>
  qmatch_goalsub_rename_tac `emit_op MUL [length;Lit (n2w (type_memory_bytes ce elem_ty))]` >>
  decode_step (decode_emit `MUL` `[length;Lit (n2w (type_memory_bytes ce elem_ty))]` true) >>
  qx_gen_tac `data_sz` >> decode_keep `[dst_data]` `[src_data;data_sz]` >>
  CONV_TAC (RATOR_CONV (RAND_CONV (DEPTH_CONV BETA_CONV))) >>
  irule decode_copy_conseq >>
  qexistsl_tac [`\(u:unit) st R. T`, `\st R.
    ^decode_allocated st [dst_data;src_data;data_sz] /\
    ((is_pointer_preserving_op MCOPY /\ ([]:string list) <> [] \/ ^decode_sensitive MCOPY) ==>
      ~^decode_reads [dst_data;src_data;data_sz] R)`] >>
  conj_tac >- simp_tac bool_ss [] >>
  conj_tac >- (simp_tac decode_step_ss [] >> metis_tac[]) >>
  irule decode_copy_emit_inst;

Triviality decode_copy_dynamic_array_arm:
  ((!dp sp. ^decode_store_action dp sp
    (compile_store_memory_typed ce dp dt sp st)) ==>
    ^decode_store_action dst src (compile_copy_dynarray_typed ce dst dt cap src st))
  /\
  (dt = st ==>
    ^decode_store_action dst src (compile_copy_dynarray_typed ce dst dt cap src st))
Proof
  conj_tac
  >- (strip_tac >> Cases_on `dt = st`
      >- (qpat_x_assum `dt = st` SUBST_ALL_TAC >> decode_dynamic_array >> decode_dynamic_raw) >>
      decode_dynamic_array >> PURE_REWRITE_TAC [comp_ignore_bind_def] >>
      ho_match_mp_tac (REWRITE_RULE [comp_ignore_bind_def] decode_copy_array_loop) >>
      qx_genl_tac [`dp`,`sp`] >> first_assum (ACCEPT_TAC o CONV_RULE decode_store_conv o Q.SPECL [`dp`,`sp`])) >>
  disch_then SUBST_ALL_TAC >> decode_dynamic_array >> decode_dynamic_raw
QED

Triviality decode_copy_struct_cons:
  (case ALOOKUP sfs name of SOME pair => pair | NONE => (dt,sz)) = (st,ssz) /\
  (!dp sp. ^decode_store_action dp sp
    (compile_store_memory_typed ce dp dt sp st)) /\
  ^decode_store_action dst src (compile_struct_typed_copy ce dst src dfs sfs (d + sz) (s + ssz)) ==>
  ^decode_store_action dst src
    (compile_struct_typed_copy ce dst src ((name,dt,sz)::dfs) sfs d s)
Proof
  strip_tac >>
  `(case ALOOKUP sfs name of SOME (ft,n) => (ft,n) | NONE => (dt,sz)) = (st,ssz)` by
    (Cases_on `ALOOKUP sfs name` >> fs[] >> Cases_on `x` >> fs[]) >>
  PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
  asm_rewrite_tac [LET_THM, pairTheory.UNCURRY] >> decode_field_cons
QED

val decode_copy_nil =
  rpt gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [compile_store_memory_typed_def] >>
  decode_store_unfold >> irule decode_copy_conseq >>
  qexistsl_tac [`\(u:unit) st R. u = ()`, `\st R. T`] >>
  simp_tac bool_ss [decode_copy_return];

val decode_copy_array_ih =
  qpat_assum `!ds ss dp sp. _`
    (qspecl_then [`type_memory_bytes ce dt`,`type_memory_bytes ce st`] mp_tac) >>
  rpt gen_tac >> impl_tac >- asm_rewrite_tac[] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then ACCEPT_TAC;

Triviality decode_typed_copy_scope:
  (!ce dst dty src sty. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^decode_store_action dst src (compile_store_memory_typed ce dst dty src sty)) /\
  (!ce dst src dtys stys d s. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^decode_store_action dst src (compile_typed_copy_fields ce dst src dtys stys d s)) /\
  (!ce dst dt src st n. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^decode_store_action dst src (compile_copy_sarray_typed ce dst dt src st n)) /\
  (!ce dst dt cap src st. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^decode_store_action dst src (compile_copy_dynarray_typed ce dst dt cap src st)) /\
  (!ce dst src dfs sfs d s. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^decode_store_action dst src (compile_struct_typed_copy ce dst src dfs sfs d s))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
       asm_simp_tac bool_ss [Once compile_store_memory_typed_def] >>
       IF_CASES_TAC >- ACCEPT_TAC (SIMP_RULE bool_ss [] decode_copy_word_arm) >>
       IF_CASES_TAC >- ACCEPT_TAC (SIMP_RULE bool_ss [] decode_copy_bytestring_arm) >>
       Cases_on `dty` >> Cases_on `sty` >>
       simp_tac (srw_ss ()) [] >>
       fs[] >>
       FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss ()) [] decode_store_raw),
         first_assum ACCEPT_TAC,
         qmatch_goalsub_rename_tac `bound_CASE src_len _ _` >>
         Cases_on `src_len` >> fs[] >>
         qmatch_goalsub_rename_tac `bound_CASE dst_len _ _` >>
         Cases_on `dst_len` >> fs[] >>
         FIRST [first_assum ACCEPT_TAC, MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss ()) [] decode_store_raw)]]) >>
  conj_tac >- decode_copy_nil >>
  conj_tac >- decode_copy_nil >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
       irule decode_copy_fields_cons >>
       conj_tac
       >- (qpat_assum `!ds ss dp sp. _`
             (qspecl_then [`type_memory_bytes ce dty`,`type_memory_bytes ce sty`] mp_tac) >>
           asm_simp_tac bool_ss []) >>
       qpat_assum `!ds ss. _`
         (qspecl_then [`type_memory_bytes ce dty`,`type_memory_bytes ce sty`] mp_tac) >>
       asm_simp_tac bool_ss []) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
       rename1 `compile_copy_sarray_typed ce dst dt src st n` >>
       Cases_on `type_memory_bytes ce dt = type_memory_bytes ce st /\
         ~is_abi_dynamic ce.ce_struct_fields dt`
       >- (irule (CONJUNCT2 decode_copy_fixed_array_arm) >> asm_rewrite_tac[]) >>
       irule (CONJUNCT1 decode_copy_fixed_array_arm) >>
       decode_copy_array_ih) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
       rename1 `compile_copy_dynarray_typed ce dst dt cap src st` >>
       Cases_on `dt = st`
       >- (irule (CONJUNCT2 decode_copy_dynamic_array_arm) >> asm_rewrite_tac[]) >>
       irule (CONJUNCT1 decode_copy_dynamic_array_arm) >>
       decode_copy_array_ih) >>
  conj_tac >- decode_copy_nil >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  Cases_on `case ALOOKUP sfs name of NONE => (dty,dst_sz) | SOME p => p` >>
  rename1 `(case ALOOKUP sfs name of NONE => (dty,dst_sz) | SOME p => p) = (src_ty,src_sz)` >>
  irule decode_copy_struct_cons >>
  qexistsl_tac [`src_sz`,`src_ty`] >>
  Cases_on `ALOOKUP sfs name` >> fs[] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Candidate statement, by read. Here R is the set of incoming derived names.
   The conclusion is a closed superset for the child plane of the proof. *)
Theorem typed_child_decode_scope:
  acyclic_struct_metadata ce.ce_struct_fields /\
  compile_state_ok sc /\
  plain_operand (K T) sc dst /\ plain_operand (K T) sc src /\
  (!v. v IN R ==> not_fresh_at sc v) /\
  (!v. src = Var v ==> v NOTIN R) /\
  compile_store_memory_typed ce dst dty src sty sc = ((),sc') ==>
  ?A. R SUBSET A /\
    (!v. v IN A DIFF R ==>
      ?i. MEM i (added_insts sc sc') /\ MEM v i.inst_outputs) /\
    (!i x y. MEM i (added_insts sc sc') /\
      is_pointer_preserving_op i.inst_opcode /\ MEM (Var x) i.inst_operands /\
      x IN A /\ MEM y i.inst_outputs ==> y IN A) /\
    (!i x. MEM i (added_insts sc sc') /\
      MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT] /\
      MEM (Var x) i.inst_operands ==> x NOTIN A)

Proof
  strip_tac >>
  qspecl_then [`ce`,`dst`,`dty`,`src`,`sty`] mp_tac
    (CONJUNCT1 decode_typed_copy_scope) >>
  simp[plain_operand_def] >>
  disch_then (qspecl_then [`sc`,`R`,`sc'`] mp_tac) >>
  impl_tac >- (fs[plain_operand_def] >> metis_tac[]) >>
  disch_then (qx_choose_then `A` strip_assume_tac) >>
  qexists_tac `A` >> asm_rewrite_tac[] >> metis_tac[]
QED

Theorem extend_capacity_assert_quartet:
  emit_op MLOAD [staged] s0 = (len,s1) /\
  emit_op ADD [old_len;len] s1 = (sum_len,s2) /\
  emit_op LT [sum_len;Lit (n2w (SUC cap))] s2 = (fits,s3) /\
  emit_void ASSERT [fits] s3 = ((),s4) /\ fn_has_code s0 s4 fn ==>
  ?bb len_name total_name fits_name.
    lookup_block s0.cs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb (LENGTH s0.cs_current_insts) =
      SOME (mk_inst s0.cs_next_id MLOAD [staged] [len_name]) /\
    get_instruction bb (LENGTH s0.cs_current_insts + 1) =
      SOME (mk_inst s1.cs_next_id ADD [old_len;Var len_name] [total_name]) /\
    get_instruction bb (LENGTH s0.cs_current_insts + 2) =
      SOME (mk_inst s2.cs_next_id LT [Var total_name;Lit (n2w (SUC cap))] [fits_name]) /\
    get_instruction bb (LENGTH s0.cs_current_insts + 3) =
      SOME (mk_inst s3.cs_next_id ASSERT [Var fits_name] [])
Proof
  strip_tac >>
  qpat_assum `emit_op MLOAD _ _ = _`
    (strip_assume_tac o MATCH_MP (SPEC_ALL emitted_insts_emit_op_local)) >>
  qpat_assum `emit_op ADD _ _ = _` (strip_assume_tac o MATCH_MP (SPEC_ALL emitted_insts_emit_op_local)) >>
  qpat_assum `emit_op LT _ _ = _` (strip_assume_tac o MATCH_MP (SPEC_ALL emitted_insts_emit_op_local)) >>
  drule_then strip_assume_tac emitted_insts_emit_void >>
  `s4.cs_current_bb = s0.cs_current_bb` by
    metis_tac[emit_op_extends, emit_void_extends, same_blocks_def] >>
  qabbrev_tac `n0 = STRING #"%" (toString s0.cs_next_var)` >>
  qabbrev_tac `n1 = STRING #"%" (toString s1.cs_next_var)` >>
  qabbrev_tac `n2 = STRING #"%" (toString s2.cs_next_var)` >>
  qabbrev_tac `rows = [mk_inst s0.cs_next_id MLOAD [staged] [n0];
    mk_inst s1.cs_next_id ADD [old_len;Var n0] [n1];
    mk_inst s2.cs_next_id LT [Var n1;Lit (n2w (SUC cap))] [n2];
    mk_inst s3.cs_next_id ASSERT [Var n2] []]` >>
  `s4.cs_current_insts = s0.cs_current_insts ++ rows` by
    simp[Abbr `rows`, Abbr `n0`, Abbr `n1`, Abbr `n2`] >>
  drule_all_then strip_assume_tac fn_has_code_same_block >>
  qexistsl_tac [`bb`, `n0`, `n1`, `n2`] >>
  qpat_x_assum `!i. i < LENGTH rows ==> _`
    (fn th => map_every (fn i => mp_tac (Q.SPEC i th)) [`0`, `1`, `2`, `3`]) >>
  simp[Abbr `rows`]
QED

val assert_window_slices = ``
  \opening a mids closing r.
    if opening = closing then [(opening,SUC a,r)]
    else (opening,SUC a,LENGTH opening.bb_instructions)::
      MAP (\bb. (bb,0,LENGTH bb.bb_instructions)) mids ++ [(closing,0,r)]
``;

val assert_capacity_shape = ``
  \at b j v. ?len opnd sum_name fits_name w.
    j = b + 3 /\
    (at b).inst_operands = [Var v] /\ (at b).inst_outputs = [len] /\
    (at (b + 1)).inst_opcode = ADD /\
    (at (b + 1)).inst_operands = [opnd;Var len] /\
    (at (b + 1)).inst_outputs = [sum_name] /\
    (at (b + 2)).inst_opcode = LT /\
    (at (b + 2)).inst_operands = [Var sum_name;Lit w] /\
    (at (b + 2)).inst_outputs = [fits_name] /\
    (at j).inst_operands = [Var fits_name] /\ (at j).inst_outputs = []
``;

val assert_load_cuts = ``
  \fn opening a mids closing r v.
    !bb lo hi. MEM (bb,lo,hi) (^assert_window_slices opening a mids closing r) ==>
    let at = \j. EL j bb.bb_instructions in
    let reads = \j. ^decode_reads (at j).inst_operands (pointer_derived_vars fn {v}) in
    !j. lo <= j /\ j < hi /\ (at j).inst_opcode = ASSERT ==>
      ?b. lo <= b /\ b < j /\ (at b).inst_opcode = MLOAD /\
          (!p. b < p /\ p <= j ==> ~reads p) /\
          (reads b ==> ^assert_capacity_shape at b j v)
``;

Theorem extend_decode_window_from_assert_load_cuts:
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  ^assert_load_cuts fn opening a mids closing r root ==>
  extend_decode_window_ok fn opening a mids closing r
Proof
  simp_tac bool_ss [extend_decode_window_ok_def, LET_THM, EVERY_MEM,
    pairTheory.FORALL_PROD, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND,
    listTheory.CONS_11] >>
  strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `MEM (bb,lo,hi) _` >>
  qpat_assum `!bb lo hi. _ ==> _` (qspecl_then [`bb`,`lo`,`hi`] mp_tac) >>
  simp_tac bool_ss [LET_THM] >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_tac >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >> qexists_tac `b` >>
      simp[pure_decode_opcode_def, operand_only_opcode_def] >>
      metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum `!j. _ ==> ?b. _` (qspec_then `j` mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  strip_tac >>
  `b = k` by
    (Cases_on `k < b`
     >- (qpat_x_assum `!p. k < p /\ p < j ==> _` (qspec_then `b` mp_tac) >>
         simp[pure_decode_opcode_def, operand_only_opcode_def]) >>
     Cases_on `b < k`
     >- (qpat_assum `!p. b < p /\ p <= j ==> _` (qspec_then `k` mp_tac) >>
         (impl_tac >- decide_tac) >> metis_tac[]) >>
     decide_tac) >>
  gvs[] >> first_x_assum irule >> metis_tac[]
QED

val typed_assert_location = ``
  \fn i. ?bb k.
    lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
    get_instruction bb (k + 3) = SOME i /\
    (EL k bb.bb_instructions).inst_opcode = MLOAD /\
    (EL (k + 1) bb.bb_instructions).inst_opcode = GT /\
    (EL (k + 2) bb.bb_instructions).inst_opcode = ISZERO
``;

val typed_assert_action = ``
  \act. !s. cs_extends s (SND (act s)) /\
    !fn. fn_has_code s (SND (act s)) fn ==>
      EVERY (\i. i.inst_opcode = ASSERT ==> ^typed_assert_location fn i)
        (added_insts s (SND (act s)))
``;

val typed_assert_result_action = inst [alpha |-> beta] typed_assert_action;
val typed_assert_operand_action = inst [alpha |-> ``:operand``] typed_assert_action;
val typed_assert_unit_action = inst [alpha |-> ``:unit``] typed_assert_action;

Triviality typed_assert_no_assert:
  (!s. ci_mono s (SND (act s)) /\
    EVERY (\i. i.inst_opcode <> ASSERT) (added_insts s (SND (act s)))) ==>
  ^typed_assert_action act
Proof
  simp[ci_mono_def, EVERY_MEM] >> metis_tac[]
QED

Triviality typed_assert_bind:
  ^typed_assert_action m /\ (!v. ^typed_assert_result_action (k v)) ==>
  ^typed_assert_result_action (comp_bind m k)
Proof
  simp_tac bool_ss [] >> strip_tac >> gen_tac >>
  Cases_on `m s` >> rename1 `m s = (v,t)` >>
  qpat_x_assum `!st. cs_extends st _ /\ _` (qspec_then `s` mp_tac) >>
  qpat_x_assum `!v st. cs_extends st _ /\ _` (qspecl_then [`v`,`t`] mp_tac) >>
  asm_simp_tac bool_ss [comp_bind_def, LET_THM, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND] >>
  rpt strip_tac
  >- (irule cs_extends_trans >> qexists_tac `t` >> asm_rewrite_tac[]) >>
  qspecl_then [`s`,`t`,`SND (k v t)`,`fn`] mp_tac fn_has_code_split >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  simp[EVERY_APPEND]
QED

Triviality typed_assert_ignore_bind:
  ^typed_assert_unit_action m /\ ^typed_assert_action k ==>
  ^typed_assert_action (comp_ignore_bind m k)
Proof
  `comp_ignore_bind m k = comp_bind m (\u. k)` by
    simp[FUN_EQ_THM, comp_ignore_bind_def, comp_bind_def] >>
  strip_tac >> pop_assum mp_tac >>
  qpat_x_assum `comp_ignore_bind _ _ = _` SUBST1_TAC >>
  simp_tac bool_ss [] >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] typed_assert_bind) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> simp[]
QED

Triviality typed_assert_dyn_prefix:
  ^typed_assert_operand_action
    (do length <- emit_op MLOAD [src];
        too_long <- emit_op GT [length;Lit (n2w cap)];
        fits <- emit_op ISZERO [too_long];
        emit_void ASSERT [fits];
        comp_return length
     od)
Proof
  simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, comp_return_def, LET_THM] >>
  gen_tac >> rpt (pairarg_tac >> simp[]) >>
  rename1 `emit_op MLOAD [src] s0 = (len,s1)` >>
  rename1 `emit_op GT _ s1 = (gt,s2)` >>
  rename1 `emit_op ISZERO _ s2 = (fits,s3)` >>
  rename1 `emit_void ASSERT _ s3 = (u,s4)` >> Cases_on `u` >>

  map_every (fn q => qpat_assum q
    (strip_assume_tac o MATCH_MP (SPEC_ALL added_insts_emit_op)))
    [`emit_op MLOAD _ _ = _`, `emit_op GT _ _ = _`, `emit_op ISZERO _ _ = _`] >>
  drule_then strip_assume_tac added_insts_emit_void >>
  map_every (fn q => qpat_assum q
    (strip_assume_tac o MATCH_MP (SPEC_ALL emit_op_extends)))
    [`emit_op MLOAD _ _ = _`, `emit_op GT _ _ = _`, `emit_op ISZERO _ _ = _`] >>
  drule_then strip_assume_tac (SPEC_ALL emit_void_extends) >>
  map_every (fn q => qpat_assum q
    (strip_assume_tac o MATCH_MP (SPEC_ALL emitted_insts_emit_op_local)))
    [`emit_op MLOAD _ _ = _`, `emit_op GT _ _ = _`, `emit_op ISZERO _ _ = _`] >>
  drule_then strip_assume_tac emitted_insts_emit_void >>
  fs[ci_mono_def, same_blocks_def] >>
  `cs_extends s0 s2 /\ cs_extends s0 s3 /\ cs_extends s0 s4` by metis_tac[cs_extends_trans] >>
  asm_rewrite_tac[] >> gen_tac >> strip_tac >>
  `s4.cs_current_bb = s0.cs_current_bb` by metis_tac[] >>
  qabbrev_tac `insts = added_insts s0 s1 ++ added_insts s1 s2 ++
    added_insts s2 s3 ++ added_insts s3 s4` >>
  `s4.cs_current_insts = s0.cs_current_insts ++ insts /\
    added_insts s0 s4 = insts` by
    (conj_tac >- (fs[Abbr `insts`, APPEND_ASSOC]) >>
     map_every (fn (x,y) =>
       mp_tac (Q.INST [`a` |-> `s0`, `b` |-> x, `c` |-> y] added_insts_append) >>
       asm_rewrite_tac[] >> strip_tac) [(`s1`,`s2`),(`s2`,`s3`),(`s3`,`s4`)] >>
     rw[Abbr `insts`, APPEND_ASSOC]) >>
  drule_all_then strip_assume_tac fn_has_code_same_block >>
  simp_tac bool_ss [] >> gvs[Abbr `insts`, mk_inst_def] >>
  qexistsl_tac [`bb`,`LENGTH s0.cs_current_insts`] >>
  drule simplifyCfgDefsTheory.lookup_block_member_label >> strip_tac >>
  qpat_x_assum `!i. i < 4 ==> _`
    (fn th => map_every (fn i => mp_tac (Q.SPEC i th)) [`0`,`1`,`2`,`3`]) >>
  simp[get_instruction_def, AllCaseEqs()]
QED

Triviality typed_assert_dyn_then:
  (!length. ^typed_assert_unit_action (k length)) ==>
  ^typed_assert_unit_action
    (do length <- emit_op MLOAD [src];
        too_long <- emit_op GT [length;Lit (n2w cap)];
        fits <- emit_op ISZERO [too_long];
        emit_void ASSERT [fits];
        k length
     od)
Proof
  `(do length <- emit_op MLOAD [src];
       too_long <- emit_op GT [length;Lit (n2w cap)];
       fits <- emit_op ISZERO [too_long];
       emit_void ASSERT [fits];
       k length od) =
    comp_bind
      (do length <- emit_op MLOAD [src];
          too_long <- emit_op GT [length;Lit (n2w cap)];
          fits <- emit_op ISZERO [too_long];
          emit_void ASSERT [fits];
          comp_return length od) k` by
    simp[comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  pop_assum SUBST1_TAC >> simp_tac bool_ss [] >> strip_tac >>
  ho_match_mp_tac (SIMP_RULE bool_ss [] typed_assert_bind) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_rewrite_tac[] >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] typed_assert_dyn_prefix)
QED

Triviality typed_assert_emitted:
  (opc <> ASSERT ==> ^typed_assert_operand_action (emit_op opc ops)) /\
  (opc <> ASSERT ==> ^typed_assert_unit_action (emit_void opc ops)) /\
  (opc <> ASSERT ==> ^typed_assert_unit_action (emit_inst opc ops outs))
Proof
  simp_tac bool_ss [] >> rpt conj_tac >> strip_tac >>
  ho_match_mp_tac (SIMP_RULE bool_ss [] typed_assert_no_assert) >> gen_tac
  >- (Cases_on `emit_op opc ops s` >> drule_then strip_assume_tac added_insts_emit_op >> simp[mk_inst_def])
  >- (Cases_on `emit_void opc ops s` >> drule_then strip_assume_tac added_insts_emit_void >> simp[mk_inst_def]) >>
  Cases_on `emit_inst opc ops outs s` >> drule_then strip_assume_tac added_insts_emit_inst >> simp[mk_inst_def]
QED

Triviality typed_assert_fresh_var:
  ^(inst [alpha |-> ``:string``] typed_assert_action) fresh_var
Proof
  simp_tac bool_ss [] >>
  ho_match_mp_tac (SIMP_RULE bool_ss [] typed_assert_no_assert) >>
  simp[ci_mono_fresh_var] >>
  simp[fresh_var_def, added_insts_def, state_insts_def, all_blocks_def] >>
  rewrite_tac[GSYM LENGTH_APPEND, DROP_LENGTH_NIL] >> simp[]
QED

val typed_assert_nonemitting =
  [added_insts_return_every, added_insts_fresh_label_every, added_insts_new_block_every];

fun typed_assert_step g =
  (FIRST [ho_match_mp_tac (SIMP_RULE bool_ss [] typed_assert_dyn_then),
    FIRST (map (fn th => ho_match_mp_tac (SIMP_RULE bool_ss [] th) >> simp[] >> NO_TAC)
      (CONJUNCTS typed_assert_emitted)),
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] typed_assert_fresh_var),
    ho_match_mp_tac (SIMP_RULE bool_ss [] typed_assert_bind),
    ho_match_mp_tac (SIMP_RULE bool_ss [] typed_assert_ignore_bind),
    first_assum (MATCH_ACCEPT_TAC o SIMP_RULE bool_ss []),
    ho_match_mp_tac (SIMP_RULE bool_ss [] typed_assert_no_assert) >>
      simp typed_assert_nonemitting >> NO_TAC]) g;

Triviality typed_assert_primitives:
  (!dst src n. ^typed_assert_unit_action (compile_copy_memory dst src n)) /\
  (!dst src bytes. ^typed_assert_unit_action (compile_copy_memory_dynamic dst src bytes)) /\
  (!base off. ^typed_assert_operand_action (compile_with_byte_offset base off)) /\
  (!src dst. ^typed_assert_unit_action (compile_store_bytestring src dst))
Proof
  simp_tac bool_ss [] >> rpt conj_tac
  >- (ntac 3 gen_tac >> Cases_on `n` >> simp_tac bool_ss [compile_copy_memory_def] >> typed_assert_step)
  >- (ntac 3 gen_tac >> simp_tac bool_ss [compile_copy_memory_dynamic_def] >> typed_assert_step)
  >- (ntac 2 gen_tac >> simp_tac bool_ss [compile_with_byte_offset_def] >> IF_CASES_TAC >> typed_assert_step) >>
  ntac 2 gen_tac >> REWRITE_TAC [compile_store_bytestring_def, flat_bytestring_copy_len] >>
  rpt (FIRST [typed_assert_step, conj_tac, gen_tac]) >> simp[]
QED

fun typed_assert_arms g =
  (rpt (FIRST [CHANGED_TAC (simp_tac bool_ss []),
      MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (CONJUNCT1 typed_assert_primitives)),
      typed_assert_step, CHANGED_TAC (simp_tac bool_ss [comp_ignore_bind_def]),
      conj_tac, gen_tac, (IF_CASES_TAC >> fs[])]) >>
   simp[]) g;


val assert_free_action = ``
  \act. !s. ci_mono s (SND (act s)) /\
    EVERY (\i. i.inst_opcode <> ASSERT) (added_insts s (SND (act s)))
``;

val assert_free_unit = inst [alpha |-> ``:unit``] assert_free_action;
val assert_free_operand = inst [alpha |-> ``:operand``] assert_free_action;

Triviality assert_free_atoms:
  (opc <> ASSERT ==> ^assert_free_operand (emit_op opc ops)) /\
  (opc <> ASSERT ==> ^assert_free_unit (emit_void opc ops)) /\
  (opc <> ASSERT ==> ^assert_free_unit (emit_inst opc ops outs)) /\
  ^(inst [alpha |-> ``:string``] assert_free_action) fresh_var
Proof
  simp_tac bool_ss [] >> rpt conj_tac
  >- (strip_tac >> gen_tac >> Cases_on `emit_op opc ops s` >> drule_then strip_assume_tac added_insts_emit_op >> simp[mk_inst_def])
  >- (strip_tac >> gen_tac >> Cases_on `emit_void opc ops s` >> drule_then strip_assume_tac added_insts_emit_void >> simp[mk_inst_def])
  >- (strip_tac >> gen_tac >> Cases_on `emit_inst opc ops outs s` >> drule_then strip_assume_tac added_insts_emit_inst >> simp[mk_inst_def]) >>
  gen_tac >> simp[ci_mono_fresh_var] >>
  simp[fresh_var_def, added_insts_def, state_insts_def, all_blocks_def] >>
  rewrite_tac[GSYM LENGTH_APPEND, DROP_LENGTH_NIL] >> simp[]
QED

fun assert_free_steps extras =
  rpt (FIRST [CHANGED_TAC (simp_tac bool_ss []),
    first_assum (MATCH_ACCEPT_TAC o BETA_RULE),
    FIRST (map (fn th => MATCH_ACCEPT_TAC (BETA_RULE th)) extras),
    ho_match_mp_tac added_insts_bind_every >> conj_tac,
    ho_match_mp_tac added_insts_ignore_every >> conj_tac,
    CHANGED_TAC (simp_tac bool_ss [comp_ignore_bind_def]),
    FIRST (map (fn th =>
      ho_match_mp_tac (BETA_RULE th) >> simp[] >> NO_TAC)
      (List.take (CONJUNCTS assert_free_atoms,3))),
    MATCH_ACCEPT_TAC (BETA_RULE (cj 4 assert_free_atoms)),
    (gen_tac >> simp[added_insts_fresh_label_every, added_insts_new_block_every,
      added_insts_return_every] >> NO_TAC),
    gen_tac]);

Triviality assert_free_ptr_actions:
  (!ctor imm loc op. ^assert_free_operand (compile_ptr_load ctor imm loc op)) /\
  (!ctor imm loc op v. ^assert_free_unit (compile_ptr_store ctor imm loc op v))
Proof
  conj_tac >> Cases_on `loc` >> rpt gen_tac >> Cases_on `ctor` >> Cases_on `imm` >>
  REWRITE_TAC [compile_ptr_load_def, compile_ptr_store_def, compile_imm_load_word_def,
    compile_imm_store_word_def] >>
  simp_tac bool_ss [optionTheory.option_case_def] >>
  assert_free_steps []
QED

Triviality assert_free_copy_actions:
  (!src dst n ll sl ctor imm.
    ^(inst [alpha |-> ``:string``] assert_free_action) (compile_word_copy_loop_base src dst n ll sl ctor imm)) /\
  (!src. ^assert_free_operand (compile_bytestring_word_count src)) /\
  (!src off. ^assert_free_operand (compile_lit_byte_offset src off)) /\
  (!src dst bytes. ^assert_free_unit (compile_copy_memory_dynamic dst src bytes))
Proof
  rpt conj_tac >> rpt gen_tac
  >- (REWRITE_TAC [compile_word_copy_loop_base_def, LET_THM] >>
      Cases_on `word_scale ll = 1` >> Cases_on `word_scale sl = 1` >>
      asm_simp_tac bool_ss [] >> assert_free_steps (CONJUNCTS assert_free_ptr_actions))
  >- (REWRITE_TAC [compile_bytestring_word_count_def, flat_bytestring_copy_len] >>
      assert_free_steps [])
  >- (Cases_on `off = 0` >> Cases_on `src` >> asm_simp_tac (srw_ss ()) [compile_lit_byte_offset_def] >>
      assert_free_steps []) >>
  REWRITE_TAC [compile_copy_memory_dynamic_def] >> assert_free_steps []
QED

Triviality assert_free_slot_loops:
  (!tag count. ^(inst [alpha |-> ``:string # string # string``] assert_free_action)
    (begin_slot_loop tag count)) /\
  (!loop. ^assert_free_unit (end_slot_loop loop))
Proof
  conj_tac
  >- (rpt gen_tac >> REWRITE_TAC [begin_slot_loop_def, LET_THM] >> assert_free_steps []) >>
  qx_gen_tac `slot_loop` >> PairCases_on `slot_loop` >>
  REWRITE_TAC [end_slot_loop_def, LET_THM] >> assert_free_steps []
QED

Theorem extend_copy_to_slots_assert_free:
  (!ce src dst ty transient. ^assert_free_unit
    (compile_store_slots ce src dst ty transient)) /\
  (!ce src dst members sm dm transient. ^assert_free_unit
    (compile_store_slots_members ce src dst members sm dm transient)) /\
  (!ce src dst ty count transient. ^assert_free_unit
    (compile_copy_elements_to_slots ce src dst ty count transient))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
      Cases_on `transient` >> (simp_tac bool_ss [LET_THM] >>
      IF_CASES_TAC
      >- (IF_CASES_TAC >>
          REWRITE_TAC [compile_memory_to_transient_def, compile_memory_to_storage_def,
            compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
          assert_free_steps (CONJUNCTS assert_free_copy_actions)) >>
      IF_CASES_TAC
      >- (REWRITE_TAC [compile_word_copy_loop_op_def] >>
          assert_free_steps (CONJUNCTS assert_free_copy_actions)) >>
      Cases_on `acyclic_struct_metadata ce.ce_struct_fields`
      >- (Cases_on `ty` >> fs[] >>
          FIRST [assert_free_steps [] >> NO_TAC,
            qmatch_goalsub_rename_tac `bound_CASE bound _ _` >>
            Cases_on `bound` >> fs[] >> assert_free_steps []]) >>
      asm_simp_tac bool_ss [] >> assert_free_steps []))
  >- (rpt gen_tac >> PURE_REWRITE_TAC [compile_store_slots_def] >> assert_free_steps [])
  >- (rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
      REWRITE_TAC [LET_THM] >> assert_free_steps (CONJUNCTS assert_free_copy_actions)) >>
  rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
  simp_tac bool_ss [LET_THM] >> ho_match_mp_tac added_insts_bind_every >>
  conj_tac >- assert_free_steps (CONJUNCTS assert_free_slot_loops) >>
  qx_gen_tac `slot_loop` >>
  qpat_x_assum `!sz words ctr lp sp dp. _`
    (qspecl_then [`type_memory_bytes ce ty`,`type_memory_bytes ce ty DIV 32`,
      `Var (FST slot_loop)`,`slot_loop`] mp_tac) >>
  simp_tac bool_ss [] >> disch_tac >> assert_free_steps (CONJUNCTS assert_free_slot_loops)
QED

Triviality assert_free_extend_transfer:
  ^assert_free_unit
    (case loc of
       LocStorage => compile_copy_elements_to_slots ce src dst elem len F
     | LocTransient => compile_copy_elements_to_slots ce src dst elem len T
     | LocMemory => do bytes <- emit_op MUL [len;Lit (n2w (elem_size_in_location ce loc elem))];
                       compile_copy_memory_dynamic dst src bytes od
     | LocCode => do words <- emit_op MUL [len;Lit (n2w (elem_size_in_location ce loc elem DIV 32))];
                     compile_word_copy_loop_base src dst words
                       LocMemory LocCode ce.ce_is_ctor ce.ce_imm_alloca;
                     comp_return () od
     | LocCalldata => emit_void INVALID [])
Proof
  Cases_on `loc` >> simp_tac (srw_ss ()) [] >>
  assert_free_steps (cj 3 extend_copy_to_slots_assert_free :: CONJUNCTS assert_free_copy_actions)
QED

Triviality upper_assert_filter_append:
  ci_mono a b /\ ci_mono b c ==>
  ci_mono a c /\ FILTER P (added_insts a c) =
    FILTER P (added_insts a b) ++ FILTER P (added_insts b c)
Proof
  simp[ci_mono_def] >> strip_tac >> drule_all_then SUBST1_TAC added_insts_append >>
  simp[FILTER_APPEND_DISTRIB] >> metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem extend_post_stage_assert_unique:
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  fn_has_code st st' fn ==>
  ?src sa staged sf before_assert cond.
    unwrap_value ce vv st = (src,sa) /\
    stage_extend_source ce src sty elem sa = (staged,sf) /\
    FILTER (\i. i.inst_opcode = ASSERT) (added_insts sf st') =
      [mk_inst before_assert.cs_next_id ASSERT [cond] []] /\
    ?after_assert. emit_void ASSERT [cond] before_assert = ((),after_assert) /\
      fn_has_code before_assert after_assert fn
Proof
  strip_tac >> drule_all_then strip_assume_tac extend_array_code_cuts >>
  map_every (fn q => qpat_assum q (strip_assume_tac o MATCH_MP (SPEC_ALL added_insts_emit_op)))
    [`emit_op MLOAD _ after_dst_len = _`,`emit_op ADD _ after_src_len = _`,
     `emit_op LT _ after_add = _`,`emit_op ADD _ after_assert = _`,
     `emit_op ADD _ after_src_data = _`,`emit_op MUL _ after_dst_data = _`,
     `emit_op ADD _ after_mul = _`] >>
  map_every (fn q => qpat_assum q (strip_assume_tac o MATCH_MP (SPEC_ALL added_insts_emit_void)))
    [`emit_void ASSERT _ _ = _`,`emit_void SETFMP _ _ = _`] >>
  qpat_assum `compile_ptr_load _ _ _ _ _ = _`
    (fn th => assume_tac (SIMP_RULE bool_ss [th, pairTheory.SND]
      (Q.SPECL [`ce.ce_is_ctor`,`ce.ce_imm_alloca`,`loc`,`dst`,`after_stage`]
        (BETA_RULE (cj 1 assert_free_ptr_actions))))) >>
  qpat_assum `compile_ptr_store _ _ _ _ _ _ = _`
    (fn th => assume_tac (SIMP_RULE bool_ss [th, pairTheory.SND]
      (Q.SPECL [`ce.ce_is_ctor`,`ce.ce_imm_alloca`,`loc`,`dst`,`sum_op`,`after_copy`]
        (BETA_RULE (cj 2 assert_free_ptr_actions))))) >>
  mp_tac (BETA_RULE (Q.INST [`ce` |-> `ce`,`src` |-> `src_data`,`dst` |-> `dst_start`,
    `len` |-> `src_len`,`loc` |-> `loc`,`elem` |-> `elem`] assert_free_extend_transfer)) >>
  disch_then (qspec_then `after_dst_start` mp_tac) >>
  asm_simp_tac bool_ss [pairTheory.SND] >> strip_tac >>
  rpt (qpat_x_assum `ci_mono _ _ /\ EVERY _ _` strip_assume_tac) >>
  map_every (fn (a,b) =>
    `FILTER (\i. i.inst_opcode = ASSERT) (added_insts ^a ^b) = []` by
      fs[FILTER_EQ_NIL, EVERY_MEM])
    [(``after_stage:compile_state``,``after_dst_len:compile_state``),
     (``after_dst_start:compile_state``,``after_copy:compile_state``),
     (``after_copy:compile_state``,``after_store:compile_state``)] >>
  qexistsl_tac [`src`,`after_unwrap`,`staged`,`after_stage`,`after_lt`,`fits`] >>
  asm_rewrite_tac[] >>
  conj_tac >-
    (let val cuts = [`after_dst_len`,`after_src_len`,`after_add`,`after_lt`,`after_assert`,
        `after_src_data`,`after_dst_data`,`after_mul`,`after_dst_start`,`after_copy`,
        `after_store`,`st'`]
     in map_every (fn (b,c) =>
       mp_tac (Q.INST [`a` |-> `after_stage`,`b` |-> b,`c` |-> c,
         `P` |-> `\i. i.inst_opcode = ASSERT`] upper_assert_filter_append) >>
       asm_simp_tac bool_ss [] >> strip_tac) (ListPair.zip (cuts,tl cuts))
     end >>
     fs[FILTER_EQ_NIL, mk_inst_def, EVERY_MEM]) >>
  qexists_tac `after_assert` >> asm_rewrite_tac[]
QED

val typed_stage_site = ``
  \ce src sty elem sa scratch sf fn opening a mids closing r src_base off src_elem dst_elem sc sc'.
    sty <> elem /\
    stage_extend_source ce src sty elem sa = (scratch,sf) /\
    fn_has_code sa sf fn /\
    extend_restore_ok fn.fn_blocks opening a mids closing r /\
    MEM (EL a opening.bb_instructions) (added_insts sa sf) /\
    ?len payload bytes count dst_base dst_off
      after_load after_mul before_alloc after_alloc after_read after_store
      after_src_base before_loop loop loop_body after_off after_dst_off after_src_elem.
      emit_op MLOAD [src] sa = (len,after_load) /\
      emit_op MUL [len; Lit (n2w (type_memory_bytes ce elem))] after_load =
        (payload,after_mul) /\
      emit_op ADD [Lit 32w; payload] after_mul = (bytes,before_alloc) /\
      compile_alloc_dynamic bytes before_alloc = (scratch,after_alloc) /\
      emit_op MLOAD [src] after_alloc = (count,after_read) /\
      emit_void MSTORE [scratch;count] after_read = ((),after_store) /\
      emit_op ADD [src;Lit 32w] after_store = (src_base,after_src_base) /\
      emit_op ADD [scratch;Lit 32w] after_src_base = (dst_base,before_loop) /\
      begin_slot_loop "typed_elem_copy" count before_loop = (loop,loop_body) /\
      emit_op MUL [Var (FST loop); Lit (n2w (type_memory_bytes ce sty))]
        loop_body = (off,after_off) /\
      emit_op MUL [Var (FST loop); Lit (n2w (type_memory_bytes ce elem))]
        after_off = (dst_off,after_dst_off) /\
      emit_op ADD [src_base;off] after_dst_off = (src_elem,after_src_elem) /\
      emit_op ADD [dst_base;dst_off] after_src_elem = (dst_elem,sc) /\
      compile_store_memory_typed ce dst_elem elem src_elem sty sc = ((),sc') /\
      end_slot_loop loop sc' = ((),sf)
``;

val typed_child_in_extend = ``
  \ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc'.
    compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
    compile_state_ok st /\ shape_state st /\
    cenv_shape_mode_ok (K T) F st ce /\
    value_shape_ok (not_fresh_at st) st vv /\ plain_operand (not_fresh_at st) st dst /\
    acyclic_struct_metadata ce.ce_struct_fields /\ wf_function fn /\
    (EL a opening.bb_instructions).inst_outputs = [root] /\
    MEM (EL r closing.bb_instructions) (added_insts st st') /\
    fn_has_code st st' fn /\
    restore_extend_instruction_scope fn st st' /\
    ?src sa sf.
      unwrap_value ce vv st = (src,sa) /\
      ^typed_stage_site ce src sty elem sa (Var root) sf fn opening a mids closing r
        src_base off src_elem dst_elem sc sc'
``;

val child_outputs = ``
  \sc sc'. {v | ?i. MEM i (added_insts sc sc') /\ MEM v i.inst_outputs}
``;

val typed_outputs_between = ``
  \a b.
    cs_extends a b /\ a.cs_next_var <= b.cs_next_var /\
    !n. a.cs_next_var <= n /\ n < b.cs_next_var ==>
      STRING #"%" (toString n) IN ^child_outputs a b
``;

val typed_writer_action = ``
  \(m:'a compiler). !a x b. m a = (x,b) ==> ^typed_outputs_between a b
``;

Triviality typed_outputs_between_append:
  ^typed_outputs_between a b /\ ^typed_outputs_between b c ==> ^typed_outputs_between a c
Proof
  simp_tac bool_ss [] >> strip_tac >>
  drule_all_then SUBST1_TAC added_insts_append >>
  simp_tac (srw_ss ()) [MEM_APPEND] >>
  rpt conj_tac
  >- metis_tac[cs_extends_trans]
  >- metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
  rpt strip_tac >> Cases_on `n < b.cs_next_var`
  >- (qpat_assum `!k. a.cs_next_var <= k /\ _ ==> _`
        (qspec_then `n` (mp_tac o SIMP_RULE (srw_ss ()) [])) >>
      impl_tac >- asm_rewrite_tac[] >> disch_then (qx_choose_then `writer` strip_assume_tac) >>
      qexists_tac `writer` >> simp[]) >>
  `b.cs_next_var <= n` by decide_tac >>
  qpat_assum `!k. b.cs_next_var <= k /\ _ ==> _`
    (qspec_then `n` (mp_tac o SIMP_RULE (srw_ss ()) [])) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `writer` strip_assume_tac) >> qexists_tac `writer` >> simp[]
QED

Triviality typed_writer_bind:
  ^typed_writer_action m /\ (!x. ^(inst [alpha |-> beta] typed_writer_action) (k x)) ==>
  ^(inst [alpha |-> beta] typed_writer_action) (comp_bind m k)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >>
  Cases_on `m a` >> rename1 `m a = (v,mid)` >>
  asm_simp_tac bool_ss [comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> strip_tac >>
  mp_tac (Q.SPECL [`a`,`mid`,`b`] (Q.GENL [`a`,`b`,`c`] (BETA_RULE typed_outputs_between_append))) >>
  impl_tac >- (conj_tac
    >- (qpat_assum `!s p t. m s = _ ==> _` (qspecl_then [`a`,`v`,`mid`] mp_tac) >> asm_simp_tac bool_ss []) >>
    qpat_assum `!y s p t. k y s = _ ==> _` (qspecl_then [`v`,`mid`,`x`,`b`] mp_tac) >> asm_simp_tac bool_ss []) >>
  simp_tac bool_ss []
QED

Triviality typed_writer_no_mint:
  (!a. ci_mono a (SND (m a)) /\ (SND (m a)).cs_next_var = a.cs_next_var) ==>
  ^typed_writer_action m
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  first_x_assum (qspec_then `a` mp_tac) >> fs[ci_mono_def]
QED

Triviality typed_writer_primitives:
  ^typed_writer_action (comp_return x) /\
  ^(inst [alpha |-> ``:string``] typed_writer_action) (fresh_label tag) /\
  ^(inst [alpha |-> ``:string``] typed_writer_action) (new_block label) /\
  ^(inst [alpha |-> ``:unit``] typed_writer_action) (emit_inst opc ops outs)
Proof
  rpt conj_tac >> irule typed_writer_no_mint >>
  simp[ci_mono_comp_return, ci_mono_fresh_label, ci_mono_new_block,
    ci_mono_emit_inst, comp_return_def, fresh_label_def, new_block_def, emit_inst_eq]
QED

Triviality typed_writer_emit_op:
  ^(inst [alpha |-> ``:operand``] typed_writer_action) (emit_op opc ops)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  drule added_insts_emit_op >> drule emit_op_facts >> simp[] >>
  strip_tac >> strip_tac >> gvs[ci_mono_def, mk_inst_def] >>
  rpt strip_tac >> `n = a.cs_next_var` by decide_tac >> gvs[emit_op_eq]
QED

Triviality typed_writer_counter:
  (!v. ^typed_writer_action (k v)) ==>
  ^typed_writer_action (do v <- fresh_var; emit_inst ASSIGN [Lit 0w] [v]; k v od)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >>
  Cases_on `fresh_var a` >> rename1 `fresh_var a = (v,mid)` >>
  Cases_on `emit_inst ASSIGN [Lit 0w] [v] mid` >> rename1 `emit_inst ASSIGN _ _ _ = (u,ini)` >>
  asm_simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, LET_THM,
    pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> strip_tac >>
  mp_tac (Q.SPECL [`a`,`ini`,`b`] (Q.GENL [`a`,`b`,`c`] (BETA_RULE typed_outputs_between_append))) >>
  disch_then MATCH_MP_TAC >> reverse conj_tac
  >- (first_x_assum (qspecl_then [`v`,`ini`,`x`,`b`] mp_tac) >> asm_simp_tac bool_ss []) >>
  drule added_insts_emit_inst >>
  mp_tac (Q.SPEC `a` ci_mono_fresh_var) >> simp[] >> rpt strip_tac >>
  `cs_extends a mid /\ cs_extends mid ini` by fs[ci_mono_def] >>
  `added_insts a mid = []` by
    gvs[fresh_var_def, added_insts_def, state_insts_def, all_blocks_def, DROP_LENGTH_NIL] >>
  drule_all_then SUBST1_TAC added_insts_append >>
  `ini.cs_next_var = mid.cs_next_var` by gvs[emit_inst_eq] >>
  `v = STRING #"%" (toString a.cs_next_var) /\ mid.cs_next_var = a.cs_next_var + 1`
    by gvs[fresh_var_def] >>
  simp[mk_inst_def] >> metis_tac[cs_extends_trans]
QED

val typed_writer_rules = CONJUNCTS typed_writer_primitives @ [typed_writer_emit_op];
val typed_writer_counter_bind = PURE_REWRITE_RULE [comp_ignore_bind_def] typed_writer_counter;

fun typed_writer_tac extra =
  let
    val rules = typed_writer_rules @ extra
  in
    rpt (FIRST (map MATCH_ACCEPT_TAC (rules @ map BETA_RULE rules) @
        [first_assum MATCH_ACCEPT_TAC, first_assum (MATCH_ACCEPT_TAC o BETA_RULE),
         ho_match_mp_tac typed_writer_counter, ho_match_mp_tac typed_writer_counter_bind,
         ho_match_mp_tac typed_writer_bind >> conj_tac,
         ho_match_mp_tac (BETA_RULE typed_writer_counter),
         ho_match_mp_tac (BETA_RULE typed_writer_counter_bind),
         ho_match_mp_tac (BETA_RULE typed_writer_bind) >> conj_tac,
         CONV_TAC (RAND_CONV (REWR_CONV comp_ignore_bind_def)),
         CHANGED_TAC (PURE_ONCE_REWRITE_TAC [comp_ignore_bind_def]),
         CHANGED_TAC (CONV_TAC (RAND_CONV (DEPTH_CONV BETA_CONV))),
         IF_CASES_TAC, gen_tac]) >>
      PURE_REWRITE_TAC [LET_THM] >> CONV_TAC (DEPTH_CONV (RATOR_CONV (RAND_CONV BETA_CONV))))
  end;

Triviality typed_writer_copy_memory:
  ^(inst [alpha |-> ``:unit``] typed_writer_action) (compile_copy_memory dst src n) /\
  ^(inst [alpha |-> ``:unit``] typed_writer_action) (compile_copy_memory_dynamic dst src count_op)
Proof
  Cases_on `n` >> PURE_REWRITE_TAC
    [compile_copy_memory_def, compile_copy_memory_dynamic_def, decode_emit_void] >>
  conj_tac >> typed_writer_tac []
QED

Triviality typed_writer_offset:
  ^(inst [alpha |-> ``:operand``] typed_writer_action) (compile_with_byte_offset ptr_op off)
Proof
  Cases_on `off` >> PURE_REWRITE_TAC [compile_with_byte_offset_clauses] >>
  typed_writer_tac []
QED

val typed_unit_writer = inst [alpha |-> ``:unit``] typed_writer_action;
fun typed_writer_ih pat sizes =
  qpat_assum pat (qspecl_then sizes mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[]) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_tac;

fun typed_writer_struct_ih ty size =
  typed_writer_ih `!t n dp sp. _` [ty,size] >>
  typed_writer_ih `!t n. _` [ty,size] >>
  asm_simp_tac bool_ss [optionTheory.option_case_def, LET_THM,
    pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, pairTheory.pair_case_thm] >>
  typed_writer_tac [typed_writer_offset];

Theorem typed_store_assert_load_positions:
  (!ce dst dty src sty. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_assert_unit_action (compile_store_memory_typed ce dst dty src sty)) /\
  (!ce dst src dts sts doff soff. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_assert_unit_action (compile_typed_copy_fields ce dst src dts sts doff soff)) /\
  (!ce dst dt src st n. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_assert_unit_action (compile_copy_sarray_typed ce dst dt src st n)) /\
  (!ce dst dt cap src st. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_assert_unit_action (compile_copy_dynarray_typed ce dst dt cap src st)) /\
  (!ce dst src dfs sfs doff soff. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_assert_unit_action (compile_struct_typed_copy ce dst src dfs sfs doff soff))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
      PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
      IF_CASES_TAC >- typed_assert_arms >>
      IF_CASES_TAC >- (simp_tac bool_ss [] >>
        MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (cj 4 typed_assert_primitives))) >>
      Cases_on `dty` >> Cases_on `sty` >> simp_tac (srw_ss ()) [] >> fs[] >>
      FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss ()) [] (cj 1 typed_assert_primitives)),
        first_assum ACCEPT_TAC,
        qmatch_goalsub_rename_tac `bound_CASE src_len _ _` >>
        Cases_on `src_len` >> fs[] >>
        qmatch_goalsub_rename_tac `bound_CASE dst_len _ _` >>
        Cases_on `dst_len` >> fs[] >>
        FIRST [first_assum ACCEPT_TAC,
          MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss ()) [] (cj 1 typed_assert_primitives))]]) >>
  conj_tac >- (rpt gen_tac >> disch_tac >> PURE_REWRITE_TAC [compile_store_memory_typed_def] >> typed_assert_arms) >>
  conj_tac >- (rpt gen_tac >> disch_tac >> PURE_REWRITE_TAC [compile_store_memory_typed_def] >> typed_assert_arms) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
      typed_writer_ih `!ds ss dp sp. _` [`type_memory_bytes ce dty`,`type_memory_bytes ce sty`] >>
      typed_writer_ih `!ds ss. _` [`type_memory_bytes ce dty`,`type_memory_bytes ce sty`] >>
      PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
      asm_simp_tac bool_ss [LET_THM] >>
      assume_tac (SIMP_RULE bool_ss [] (cj 3 typed_assert_primitives)) >> typed_assert_arms) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
      rename1 `compile_copy_sarray_typed ce dst dt src st n` >>
      Cases_on `type_memory_bytes ce dt = type_memory_bytes ce st /\
        ~is_abi_dynamic ce.ce_struct_fields dt`
      >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
          asm_simp_tac bool_ss [LET_THM] >> typed_assert_arms) >>
      typed_writer_ih `!ds ss dp sp. _` [`type_memory_bytes ce dt`,`type_memory_bytes ce st`] >>
      PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
      asm_simp_tac bool_ss [LET_THM] >> typed_assert_arms) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
      rename1 `compile_copy_dynarray_typed ce dst dt cap src st` >>
      Cases_on `dt = st`
      >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
          asm_simp_tac bool_ss [LET_THM] >>
          assume_tac (SIMP_RULE bool_ss [] (cj 2 typed_assert_primitives)) >> typed_assert_arms) >>
      typed_writer_ih `!ds ss dp sp. _` [`type_memory_bytes ce dt`,`type_memory_bytes ce st`] >>
      PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
      asm_simp_tac bool_ss [LET_THM] >> typed_assert_arms) >>
  conj_tac >- (rpt gen_tac >> disch_tac >> PURE_REWRITE_TAC [compile_store_memory_typed_def] >> typed_assert_arms) >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
  assume_tac (cj 3 typed_assert_primitives) >>
  Cases_on `ALOOKUP sfs name`
  >- (typed_writer_ih `!t n dp sp. _` [`dty`,`dst_sz`] >>
      typed_writer_ih `!t n. _` [`dty`,`dst_sz`] >>
      asm_simp_tac bool_ss [optionTheory.option_case_def, LET_THM,
    pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, pairTheory.pair_case_thm] >> typed_assert_arms) >>
  rename1 `ALOOKUP sfs name = SOME pair` >> PairCases_on `pair` >>
  rename1 `ALOOKUP sfs name = SOME (src_ty,src_sz)` >>
  typed_writer_ih `!t n dp sp. _` [`src_ty`,`src_sz`] >>
  typed_writer_ih `!t n. _` [`src_ty`,`src_sz`] >>
  asm_simp_tac bool_ss [optionTheory.option_case_def, LET_THM,
    pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, pairTheory.pair_case_thm] >> typed_assert_arms
QED

Triviality typed_copy_writes_minted:
  (!ce dst dty src sty. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_unit_writer (compile_store_memory_typed ce dst dty src sty)) /\
  (!ce dst src dtys stys d s. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_unit_writer (compile_typed_copy_fields ce dst src dtys stys d s)) /\
  (!ce dst dt src st n. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_unit_writer (compile_copy_sarray_typed ce dst dt src st n)) /\
  (!ce dst dt cap src st. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_unit_writer (compile_copy_dynarray_typed ce dst dt cap src st)) /\
  (!ce dst src dfs sfs d s. acyclic_struct_metadata ce.ce_struct_fields ==>
    ^typed_unit_writer (compile_struct_typed_copy ce dst src dfs sfs d s))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
      PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
      IF_CASES_TAC >- (PURE_REWRITE_TAC [decode_emit_void] >> typed_writer_tac []) >>
      IF_CASES_TAC
      >- (PURE_REWRITE_TAC [compile_store_bytestring_def, flat_bytestring_copy_len,
            decode_emit_void] >> typed_writer_tac []) >>
      Cases_on `dty` >> Cases_on `sty` >> simp_tac (srw_ss ()) [] >> fs[] >>
      FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss ()) [] (CONJUNCT1 typed_writer_copy_memory)),
        first_assum ACCEPT_TAC,
        qmatch_goalsub_rename_tac `bound_CASE src_len _ _` >>
        Cases_on `src_len` >> fs[] >>
        qmatch_goalsub_rename_tac `bound_CASE dst_len _ _` >>
        Cases_on `dst_len` >> fs[] >>
        FIRST [first_assum ACCEPT_TAC,
          MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss ()) [] (CONJUNCT1 typed_writer_copy_memory))]]) >>
  conj_tac >- (rpt strip_tac >> PURE_REWRITE_TAC [compile_store_memory_typed_def] >> typed_writer_tac []) >>
  conj_tac >- (rpt strip_tac >> PURE_REWRITE_TAC [compile_store_memory_typed_def] >> typed_writer_tac []) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
      typed_writer_ih `!ds ss dp sp. _` [`type_memory_bytes ce dty`,`type_memory_bytes ce sty`] >>
      typed_writer_ih `!ds ss. _` [`type_memory_bytes ce dty`,`type_memory_bytes ce sty`] >>
      PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
      PURE_REWRITE_TAC [LET_THM] >> typed_writer_tac [typed_writer_offset]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
      rename1 `compile_copy_sarray_typed ce dst dt src st n` >>
      Cases_on `type_memory_bytes ce dt = type_memory_bytes ce st /\
        ~is_abi_dynamic ce.ce_struct_fields dt`
      >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
          asm_simp_tac bool_ss [LET_THM] >>
          typed_writer_tac (CONJUNCTS typed_writer_copy_memory)) >>
      typed_writer_ih `!ds ss dp sp. _` [`type_memory_bytes ce dt`,`type_memory_bytes ce st`] >>
      PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
      asm_simp_tac bool_ss [LET_THM] >> typed_writer_tac []) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >>
      rename1 `compile_copy_dynarray_typed ce dst dt cap src st` >>
      Cases_on `dt = st`
      >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
          asm_simp_tac bool_ss [LET_THM, decode_emit_void] >>
          typed_writer_tac (CONJUNCTS typed_writer_copy_memory)) >>
      typed_writer_ih `!ds ss dp sp. _` [`type_memory_bytes ce dt`,`type_memory_bytes ce st`] >>
      PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
      asm_simp_tac bool_ss [LET_THM, decode_emit_void] >> typed_writer_tac []) >>
  conj_tac >- (rpt strip_tac >> PURE_REWRITE_TAC [compile_store_memory_typed_def] >> typed_writer_tac []) >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
  Cases_on `ALOOKUP sfs name`
  >- typed_writer_struct_ih `dty` `dst_sz` >>
  rename1 `ALOOKUP sfs name = SOME pair` >>
  PairCases_on `pair` >> rename1 `ALOOKUP sfs name = SOME (src_ty,src_sz)` >>
  typed_writer_struct_ih `src_ty` `src_sz`
QED

Triviality typed_child_operand_origin_from_allocated:
  acyclic_struct_metadata ce.ce_struct_fields /\ compile_state_ok sc /\
  (!x. dst = Var x ==> not_fresh_at sc x) /\
  (!x. src = Var x ==> not_fresh_at sc x) /\
  compile_store_memory_typed ce dst dty src sty sc = ((),sc') ==>
  !i x. MEM i (added_insts sc sc') /\ MEM (Var x) i.inst_operands ==>
    not_fresh_at sc x \/ x IN ^child_outputs sc sc'
Proof
  strip_tac >>
  qspecl_then [`ce`,`dst`,`dty`,`src`,`sty`] mp_tac
    (CONJUNCT1 decode_typed_copy_scope) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`sc`,`{}:string set`,`()`,`sc'`] mp_tac o BETA_RULE) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `A` strip_assume_tac) >>
  qspecl_then [`ce`,`dst`,`dty`,`src`,`sty`] mp_tac (CONJUNCT1 typed_copy_writes_minted) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`sc`,`()`,`sc'`] mp_tac o BETA_RULE) >>
  asm_simp_tac bool_ss [] >> strip_tac >> rpt strip_tac >>
  Cases_on `not_fresh_at sc x` >> simp[] >>
  qpat_x_assum `~not_fresh_at sc x`
    (mp_tac o SIMP_RULE (srw_ss ()) [not_fresh_at_def, NOT_FORALL_THM]) >>
  disch_then (qx_choose_then `idx` strip_assume_tac) >>
  `not_fresh_at sc' x` by metis_tac[] >>
  `idx < sc'.cs_next_var` by
    (CCONTR_TAC >> fs[arithmeticTheory.NOT_LESS, not_fresh_at_def] >> metis_tac[]) >>
  qpat_assum `!n. sc.cs_next_var <= n /\ _ ==> _` (qspec_then `idx` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (assume_tac o SIMP_RULE (srw_ss ()) []) >> fs[]
QED

Theorem typed_child_operand_origin:
  acyclic_struct_metadata ce.ce_struct_fields /\ compile_state_ok sc /\
  plain_operand (K T) sc dst /\ plain_operand (K T) sc src /\
  compile_store_memory_typed ce dst dty src sty sc = ((),sc') ==>
  !i x. MEM i (added_insts sc sc') /\ MEM (Var x) i.inst_operands ==>
    not_fresh_at sc x \/ x IN ^child_outputs sc sc'
Proof
  strip_tac >>
  mp_tac typed_child_operand_origin_from_allocated >>
  fs[plain_operand_def]
QED

val stage_range = ``
  \a b. cs_extends a b /\ a.cs_next_var <= b.cs_next_var /\
    !i v. MEM i (added_insts a b) /\ MEM v i.inst_outputs ==>
      ~not_fresh_at a v /\ not_fresh_at b v
``;

Triviality stage_range_append:
  ^stage_range a b /\ ^stage_range b c ==> ^stage_range a c
Proof
  simp_tac bool_ss [] >> strip_tac >> drule_all added_insts_append >> simp[MEM_APPEND] >>
  metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS, not_fresh_at_mono]
QED

Triviality stage_range_op:
  emit_op opc ops a = (out,b) ==>
  ^stage_range a b /\ ?n. out = Var n /\
    added_insts a b = [mk_inst a.cs_next_id opc ops [n]] /\
    ~not_fresh_at a n /\ not_fresh_at b n
Proof
  strip_tac >> drule added_insts_emit_op >> drule emit_op_facts >>
  simp[] >> rpt strip_tac >> gvs[mk_inst_def, ci_mono_def]
QED

Triviality stage_range_void:
  emit_void opc ops a = (out,b) ==> ^stage_range a b
Proof
  strip_tac >> drule added_insts_emit_void >> simp[] >>
  rpt strip_tac >> gvs[emit_void_eq, mk_inst_def, ci_mono_def]
QED

Triviality stage_range_loop_entry:
  begin_slot_loop tag count_op a = (slot_loop,b) ==> ^stage_range a b
Proof
  simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
    emit_inst_def, emit_op_def, emit_def, new_block_def, fresh_label_def,
    fresh_var_def, fresh_id_def] >> strip_tac >> gvs[] >>
  conj_tac
  >- (simp[cs_extends_def] >> qexists_tac `[HD b.cs_blocks; HD (TL b.cs_blocks)]` >>
      simp[rich_listTheory.IS_PREFIX_APPEND]) >>
  simp[added_insts_def, state_insts_def, all_blocks_def] >>
  simp[rich_listTheory.DROP_APPEND, DROP_LENGTH_TOO_LONG,
    DECIDE ``!x y n:num. x + y - (x + (y + n)) = 0``] >>
  gvs[mk_inst_def, not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
  rpt strip_tac >> gvs[ASCIInumbersTheory.toString_inj] >> decide_tac
QED


Theorem typed_stage_latch_writers:
  end_slot_loop slot_loop sc' = ((),sf) ==>
  sf.cs_next_var = SUC sc'.cs_next_var /\
  !i x. MEM i (added_insts sc' sf) /\
    (MEM x i.inst_outputs \/ MEM (Var x) i.inst_operands) ==>
    x = FST slot_loop \/ x = STRING #"%" (toString sc'.cs_next_var)
Proof
  PairCases_on `slot_loop` >>
  simp[end_slot_loop_def, emit_op_def, emit_inst_def, fresh_var_def, fresh_id_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_def, new_block_def] >>
  strip_tac >> gvs[added_insts_def, state_insts_def, all_blocks_def,
    rich_listTheory.DROP_APPEND, DROP_LENGTH_TOO_LONG,
    DECIDE ``!m n k:num. m + n - (m + (n + k)) = 0``, mk_inst_def,
    arithmeticTheory.ADD1] >>
  rpt strip_tac >> gvs[]
QED

fun stage_range_join a b c =
  mp_tac (Q.SPECL [a,b,c] (Q.GENL [`a`,`b`,`c`] (SIMP_RULE bool_ss [] stage_range_append))) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac;

fun stage_suffix_split a b c =
  mp_tac (Q.SPECL [a,b,c] (Q.GENL [`a`,`b`,`c`] added_insts_append)) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac;

val stage_prefix_ranges_tac =
  fs[compile_alloc_dynamic_def] >>
  imp_res_tac stage_range_op >> imp_res_tac stage_range_void >>
  drule_then assume_tac stage_range_loop_entry >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  EVERY (map (fn (b,c) => stage_range_join `sa` b c)
    [(`after_load`,`after_mul`),(`after_mul`,`before_alloc`),(`before_alloc`,`after_alloc`),
     (`after_alloc`,`after_read`),(`after_read`,`after_store`)]) >>
  stage_range_join `after_src_base` `before_loop` `loop_body` >>
  EVERY (map (fn (a,b) => stage_range_join a b `sc`)
    [(`after_dst_off`,`after_src_elem`),(`after_off`,`after_dst_off`),(`loop_body`,`after_off`),
     (`after_src_base`,`loop_body`),(`after_store`,`after_src_base`)]) >>
  stage_range_join `sa` `after_store` `sc`;

Theorem typed_stage_source_prefix_writers:
  ^typed_stage_site ce src sty elem sa scratch sf fn opening a mids closing r
    src_base off src_elem dst_elem sc sc' /\ compile_state_ok sa ==>
  ?base_name off_name elem_name ctr i_base i_off i_elem pre mid1 mid2 post.
    src_base = Var base_name /\ off = Var off_name /\ src_elem = Var elem_name /\
    i_base.inst_opcode = ADD /\ i_base.inst_operands = [src;Lit 32w] /\
    i_base.inst_outputs = [base_name] /\
    i_off.inst_opcode = MUL /\
    i_off.inst_operands = [Var ctr;Lit (n2w (type_memory_bytes ce sty))] /\
    i_off.inst_outputs = [off_name] /\
    i_elem.inst_opcode = ADD /\ i_elem.inst_operands = [src_base;off] /\
    i_elem.inst_outputs = [elem_name] /\
    added_insts sa sc = pre ++ [i_base] ++ mid1 ++ [i_off] ++ mid2 ++ [i_elem] ++ post /\
    not_fresh_at sc base_name /\ not_fresh_at sc off_name /\ not_fresh_at sc elem_name /\
    (!i. MEM i (added_insts sa sc) ==>
      (MEM base_name i.inst_outputs ==> i = i_base) /\
      (MEM off_name i.inst_outputs ==> i = i_off) /\
      (MEM elem_name i.inst_outputs ==> i = i_elem))
Proof
  simp_tac bool_ss [] >> strip_tac >>
  stage_prefix_ranges_tac >>
  rpt (qpat_x_assum `cs_extends _ _ /\ _` strip_assume_tac) >>
  qmatch_asmsub_rename_tac `src_base = Var base_name` >>
  qmatch_asmsub_rename_tac `off = Var off_name` >>
  qmatch_asmsub_rename_tac `src_elem = Var elem_name` >>
  rename1 `begin_slot_loop "typed_elem_copy" _ before_loop = (slot_loop,loop_body)` >>
  qabbrev_tac `ib = mk_inst after_store.cs_next_id ADD [src;Lit 32w] [base_name]` >>
  qabbrev_tac `io = mk_inst loop_body.cs_next_id MUL
    [Var (FST slot_loop);Lit (n2w (type_memory_bytes ce sty))] [off_name]` >>
  qabbrev_tac `ie = mk_inst after_dst_off.cs_next_id ADD [src_base;off] [elem_name]` >>
  qexistsl_tac [`base_name`,`off_name`,`elem_name`,`FST slot_loop`,`ib`,`io`,`ie`,
    `added_insts sa after_store`,`added_insts after_src_base loop_body`,
    `added_insts after_off after_dst_off`,`added_insts after_src_elem sc`] >>
  EVERY (map (fn (a,b) => stage_suffix_split a b `sc`)
    [(`sa`,`after_store`),(`after_store`,`after_src_base`),(`after_src_base`,`loop_body`),
     (`loop_body`,`after_off`),(`after_off`,`after_dst_off`),(`after_dst_off`,`after_src_elem`)]) >>
  simp[Abbr `ib`, Abbr `io`, Abbr `ie`, mk_inst_def] >>
  metis_tac[added_insts_append, not_fresh_at_mono, MEM_APPEND, MEM, mk_inst_def]
QED

Theorem typed_stage_state_cuts:
  ^typed_stage_site ce src sty elem sa scratch sf fn opening a mids closing r
    src_base off src_elem dst_elem sc sc' /\ compile_state_ok sa ==>
  compile_state_ok sc /\ compile_state_ok sf /\ peak_copy_step sc sc' /\
  ^stage_range sa sc /\ ci_mono sc' sf
Proof
  simp_tac bool_ss [] >> strip_tac >> stage_prefix_ranges_tac >>
  rename1 `begin_slot_loop "typed_elem_copy" count_op before_loop = (slot_loop,loop_body)` >>
  PairCases_on `slot_loop` >> fs[compile_alloc_dynamic_def] >>
  EVERY (map (fn pt => pt by
    metis_tac[emitHelperPropsTheory.compile_state_ok_emit_op,
      emitHelperPropsTheory.compile_state_ok_emit_void])
    [`compile_state_ok after_load`,`compile_state_ok after_mul`,`compile_state_ok before_alloc`,`compile_state_ok after_alloc`,`compile_state_ok after_read`,
     `compile_state_ok after_store`,`compile_state_ok after_src_base`,`compile_state_ok before_loop`]) >>
  `compile_state_ok loop_body` by metis_tac[slot_loop_body_state_ok] >>
  EVERY (map (fn pt => pt by
    metis_tac[emitHelperPropsTheory.compile_state_ok_emit_op])
    [`compile_state_ok after_off`,`compile_state_ok after_dst_off`,`compile_state_ok after_src_elem`,`compile_state_ok sc`]) >>
  `peak_copy_step before_loop sf` by
    (mp_tac (Q.INST [`st` |-> `before_loop`,`st'` |-> `sf`,
       `slot_loop` |-> `(slot_loop0,slot_loop1,slot_loop2)`, `len` |-> `count_op`,
       `body_st` |-> `loop_body`, `after_src_off` |-> `after_off`, `src_off` |-> `off`,
       `src_data` |-> `src_base`, `dst_data` |-> `dst_base`,
       `before_copy` |-> `sc`, `after_copy` |-> `sc'`] peak_extend_widened_loop_step) >> simp[]) >>
  `ci_mono sc' sf` by metis_tac[stmtLoweringMonoTheory.ci_mono_slot_loops, pairTheory.SND] >>
  `compile_state_ok sf` by fs[peak_copy_step_def, peak_emit_step_def] >>
  `peak_copy_step sc sc'` by metis_tac[peak_typed_copy_step] >>
  asm_simp_tac bool_ss [] >> first_assum ACCEPT_TAC
QED

Theorem typed_child_source_add_and_offset_excluded:
  ^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc' /\
  inl_restore_confined fn opening a mids closing r ==>
  !v. (src_elem = Var v \/ off = Var v) ==>
    not_fresh_at sc v /\ v NOTIN pointer_derived_vars fn {root}
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `peak_copy_step st sa` by metis_tac[peak_unwrap_copy_step] >>
  `compile_state_ok sa` by fs[peak_copy_step_def, peak_emit_step_def] >>
  rename1 `begin_slot_loop "typed_elem_copy" count_op before_loop = (slot_loop,loop_body)` >>
  `^typed_stage_site ce src sty elem sa (Var root) sf fn opening a mids closing r
     src_base off src_elem dst_elem sc sc'` by
    (simp_tac bool_ss [] >> asm_rewrite_tac[] >>
     qexistsl_tac [`len`,`payload`,`bytes`,`count_op`,`dst_base`,`dst_off`,
       `after_load`,`after_mul`,`before_alloc`,`after_alloc`,`after_read`,`after_store`,
       `after_src_base`,`before_loop`,`slot_loop`,`loop_body`,`after_off`,`after_dst_off`,
       `after_src_elem`] >> asm_rewrite_tac[]) >>
  drule_all_then strip_assume_tac typed_stage_source_prefix_writers >>
  drule_all_then strip_assume_tac typed_stage_state_cuts >>
  qpat_assum `^stage_range sa sc` (strip_assume_tac o BETA_RULE) >>
  drule_all_then strip_assume_tac peak_extend_stage_boundary_steps >>
  rename1 `emit_void SETFMP [Var root] before_restore = ((),st')` >>
  `shape_state sa /\ plain_operand (K T) sa src` by
    (qspecl_then [`ce`,`vv`,`F`] mp_tac
       (Q.INST [`static` |-> `F`,`VP` |-> `K T`] loweringShapePropsTheory.unwrap_value_shape_mode) >>
     simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`st`,`src`,`sa`] mp_tac) >>
     `value_shape_ok (K T) st vv` by
       (qpat_x_assum `value_shape_ok (not_fresh_at st) st vv` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `vv` >>
        simp[loweringShapePropsTheory.value_shape_ok_def, plain_operand_def, EVERY_MEM] >> metis_tac[]) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted]) >>
  `ci_mono before_restore st' /\ added_insts before_restore st' =
      [mk_inst before_restore.cs_next_id SETFMP [Var root] []]` by
    (drule compilerInstructionSuffixTheory.added_insts_emit_void >> asm_simp_tac bool_ss []) >>
  `cs_extends st sa /\ cs_extends sa sc /\ cs_extends sc sc' /\ cs_extends sc' sf /\
    cs_extends sf before_restore /\ cs_extends before_restore st' /\
    st.cs_next_var <= sa.cs_next_var /\ sa.cs_next_var <= sc.cs_next_var /\
    sc.cs_next_var <= sc'.cs_next_var /\ sc'.cs_next_var <= sf.cs_next_var /\
    sf.cs_next_var <= before_restore.cs_next_var /\ before_restore.cs_next_var <= st'.cs_next_var` by
    (RULE_ASSUM_TAC (SIMP_RULE bool_ss [peak_copy_step_def, peak_emit_step_def, ci_mono_def]) >>
     rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >> asm_rewrite_tac[]) >>
  `added_insts st st' = added_insts st sa ++ added_insts sa sc ++
    added_insts sc sc' ++ added_insts sc' sf ++ added_insts sf before_restore ++
    [mk_inst before_restore.cs_next_id SETFMP [Var root] []]` by
    (EVERY (map (fn (p,q) =>
       mp_tac (Q.SPECL [p,q,`st'`] cs_extends_trans) >>
       impl_tac >- asm_rewrite_tac[] >> disch_tac)
       [(`sf`,`before_restore`),(`sc'`,`sf`),(`sc`,`sc'`),(`sa`,`sc`)]) >>
     EVERY (map (fn (p,q) => stage_suffix_split p q `st'`)
       [(`st`,`sa`),(`sa`,`sc`),(`sc`,`sc'`),(`sc'`,`sf`),(`sf`,`before_restore`)]) >> asm_simp_tac bool_ss [GSYM APPEND_ASSOC]) >>
  `FST slot_loop = STRING #"%" (toString before_loop.cs_next_var) /\
    before_loop.cs_next_var < loop_body.cs_next_var` by
    (qpat_assum `begin_slot_loop _ _ before_loop = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_inst_def, emit_op_def, emit_def, new_block_def, fresh_label_def,
       fresh_var_def, fresh_id_def] >> strip_tac >> gvs[]) >>
  `~not_fresh_at sa root /\ not_fresh_at st' root /\
    root <> base_name /\ root <> off_name /\ root <> elem_name /\
    ~not_fresh_at sa (FST slot_loop) /\ not_fresh_at st' (FST slot_loop) /\
    FST slot_loop <> base_name /\ FST slot_loop <> off_name /\ FST slot_loop <> elem_name` by
    (POP_ASSUM_LIST (map_every assume_tac o List.filter (fn th =>
       let val tm = concl th in can numSyntax.dest_leq tm orelse can numSyntax.dest_less tm orelse
         (is_eq tm andalso List.exists (same_const (fst (strip_comb (lhs tm))))
           [Term `emit_op`, Term `compile_alloc_dynamic`, Term `emit_void`]) orelse
         List.exists (fn q => can (match_term (Term q)) tm) [`src_base = Var base_name`, `off = Var off_name`,
           `src_elem = Var elem_name`, `FST slot_loop = STRING #"%" (toString before_loop.cs_next_var)`] end)) >>
     `after_store.cs_next_var = after_read.cs_next_var` by
       (qpat_assum `emit_void MSTORE _ after_read = _`
          (mp_tac o SIMP_RULE (srw_ss()) [emit_void_eq]) >> disch_then (SUBST1_TAC o SYM) >> simp[]) >>
     drule_then strip_assume_tac compile_alloc_dynamic_result >>
     imp_res_tac placeMemoryCodeLayoutTheory.emit_op_next_var >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss [venomStateTheory.operand_11, stringTheory.STRCAT]) >>
     POP_ASSUM_LIST (map_every assume_tac o List.filter (fn th =>
       let val tm = concl th in can numSyntax.dest_leq tm orelse can numSyntax.dest_less tm orelse
         (is_eq tm andalso (type_of (lhs tm) = numSyntax.num orelse type_of (lhs tm) = stringSyntax.string_ty)) orelse
         List.exists (fn q => can (match_term (Term q)) tm)
           [`x = Var name`] end)) >>
     gvs[not_fresh_at_def, ASCIInumbersTheory.toString_inj] >> decide_tac) >>
  drule_then strip_assume_tac typed_stage_latch_writers >>
  qabbrev_tac `keep = {v | ~not_fresh_at sa v /\ not_fresh_at st' v} DIFF
    {base_name;off_name;elem_name}` >>
  `pointer_derived_vars fn {root} SUBSET keep` suffices_by
    (qpat_assum `Abbrev (keep = _)` (fn ab =>
       simp_tac (srw_ss()) [SUBSET_DEF, REWRITE_RULE [markerTheory.Abbrev_def] ab]) >>
     map_every (fn q => qpat_assum q mp_tac)
       [`off = _`,`src_elem = _`,`not_fresh_at sc off_name`,`not_fresh_at sc elem_name`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
  irule ptr_derived_least >>
  simp_tac (srw_ss()) [Abbr `keep`, IN_DIFF] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `~not_fresh_at st v` by
        (strip_tac >> mp_tac (Q.SPECL [`st`,`sa`,`v`] not_fresh_at_mono) >> asm_rewrite_tac[]) >>
      `MEM inst (added_insts st st')` by
        (CCONTR_TAC >> qpat_assum `!i. MEM i (fn_insts fn) /\ ~MEM i _ ==> _`
           (qspec_then `inst` mp_tac) >>
         impl_tac >- asm_rewrite_tac[] >>
         disch_then (qspec_then `v` mp_tac o CONJUNCT1 o REWRITE_RULE [shape_inst_names_def]) >> asm_simp_tac bool_ss []) >>
      `~MEM inst (added_insts st sa)` by
        (strip_tac >>
         `MEM inst (state_insts sa)` by
           (qpat_assum `MEM inst (added_insts st sa)` mp_tac >>
            rewrite_tac[added_insts_def] >> MATCH_ACCEPT_TAC (SPEC_ALL rich_listTheory.MEM_DROP_IMP)) >>
         qpat_assum `shape_state sa` (mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
           REWRITE_RULE [shape_state_def, shape_base_state_def]) >>
         disch_then (qspecl_then [`inst`,`v`] mp_tac) >> asm_simp_tac bool_ss []) >>
      `MEM inst (added_insts sa sc) ==> out <> base_name /\ out <> off_name /\ out <> elem_name` by
        (strip_tac >> rpt conj_tac >> strip_tac >>
         qpat_assum `!i. MEM i (added_insts sa sc) ==> _` (fn th =>
           qpat_assum `MEM inst (added_insts sa sc)` (mp_tac o MATCH_MP (Q.SPEC `inst` th))) >>
         map_every (fn q => qpat_assum q mp_tac)
           [`out = _`, `MEM out inst.inst_outputs`, `is_pointer_preserving_op inst.inst_opcode`,
            `MEM (Var v) inst.inst_operands`, `~not_fresh_at sa v`, `v <> base_name`, `v <> off_name`,
            `i_base.inst_operands = _`, `i_off.inst_opcode = _`, `i_elem.inst_operands = _`,
            `src_base = _`, `off = _`, `plain_operand (K T) sa src`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
         gvs[is_pointer_preserving_op_def, MEM, plain_operand_def]) >>
      `(!x. not_fresh_at sc x ==> not_fresh_at sc' x /\ not_fresh_at sf x /\
        not_fresh_at before_restore x /\ not_fresh_at st' x)` by
        (map_every (fn q => qpat_assum q mp_tac)
           [`sc.cs_next_var <= sc'.cs_next_var`, `sc'.cs_next_var <= sf.cs_next_var`,
            `sf.cs_next_var <= before_restore.cs_next_var`, `before_restore.cs_next_var <= st'.cs_next_var`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[not_fresh_at_mono, arithmeticTheory.LESS_EQ_TRANS]) >>
      `MEM inst (added_insts sa sc) ==> ~not_fresh_at sa out /\ not_fresh_at st' out` by
        (strip_tac >> qpat_assum `!i v. MEM i (added_insts sa sc) /\ _ ==> _`
           (qspecl_then [`inst`,`out`] mp_tac) >> asm_simp_tac bool_ss [] >>
         strip_tac >> asm_simp_tac bool_ss []) >>
      `(!x y. peak_copy_step x y /\
          (!z. not_fresh_at sc z ==> not_fresh_at x z) /\
          y.cs_next_var <= st'.cs_next_var /\ MEM inst (added_insts x y) ==>
        (~not_fresh_at sa out /\ not_fresh_at st' out) /\
        out <> base_name /\ out <> off_name /\ out <> elem_name)` by
        (`!z. not_fresh_at sa z ==> not_fresh_at sc z` by
            (gen_tac >> mp_tac (Q.SPECL [`sa`,`sc`,`z`] not_fresh_at_mono) >> asm_rewrite_tac[]) >>
         map_every (fn q => qpat_assum q mp_tac)
           [`MEM out inst.inst_outputs`, `not_fresh_at sc base_name`, `not_fresh_at sc off_name`,
            `not_fresh_at sc elem_name`, `!z. not_fresh_at sa z ==> not_fresh_at sc z`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[peak_copy_output_interval, not_fresh_at_mono]) >>
      `sc'.cs_next_var <= st'.cs_next_var` by decide_tac >>
      qpat_assum `added_insts st st' = _` (fn eq =>
        qpat_x_assum `MEM inst (added_insts st st')` (mp_tac o REWRITE_RULE [eq, MEM_APPEND, MEM])) >>
      qpat_assum `~MEM inst (added_insts st sa)` (fn th => simp_tac bool_ss [th]) >> strip_tac >>
      FIRST [
        (qpat_assum `MEM inst (added_insts sa sc)` (fn mem =>
           map_every (fn q => qpat_assum q (mp_tac o (fn th => MATCH_MP th mem)))
             [`MEM inst (added_insts sa sc) ==> ~not_fresh_at sa out /\ _`,
              `MEM inst (added_insts sa sc) ==> out <> _ /\ _`]) >> asm_simp_tac bool_ss []),
        (qpat_assum `MEM inst (added_insts sc sc')` (K ALL_TAC) >>
         qpat_assum `!x y. peak_copy_step x y /\ _ ==> _` (qspecl_then [`sc`,`sc'`] mp_tac) >>
         asm_simp_tac bool_ss []),
        (qpat_assum `MEM inst (added_insts sf before_restore)` (K ALL_TAC) >>
         qpat_assum `!x y. peak_copy_step x y /\ _ ==> _` (qspecl_then [`sf`,`before_restore`] mp_tac) >>
         asm_simp_tac bool_ss []),
        (qpat_assum `MEM inst (added_insts sc' sf)` (K ALL_TAC) >>
         qpat_assum `!i x. MEM i (added_insts sc' sf) /\ _ ==> _`
           (qspecl_then [`inst`,`out`] mp_tac) >>
         impl_tac >- asm_rewrite_tac[] >> disch_then (DISJ_CASES_THEN SUBST1_TAC) >> asm_rewrite_tac[] >>
         map_every (fn q => qpat_assum q mp_tac)
           [`not_fresh_at sc base_name`,`not_fresh_at sc off_name`,`not_fresh_at sc elem_name`,
            `sf.cs_next_var = _`,`sa.cs_next_var <= sc.cs_next_var`,`sc.cs_next_var <= sc'.cs_next_var`,
            `sf.cs_next_var <= before_restore.cs_next_var`,`before_restore.cs_next_var <= st'.cs_next_var`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
         rpt strip_tac >> FIRST [decide_tac,
           first_assum (fn th => qspec_then `sc'.cs_next_var` mp_tac th >> simp[] >> decide_tac)]),
        (qpat_assum `inst = mk_inst _ SETFMP _ _` (fn th =>
           qpat_assum `MEM out inst.inst_outputs` (mp_tac o REWRITE_RULE [th])) >>
         simp_tac (srw_ss()) [mk_inst_def])])
  >- asm_rewrite_tac[]
QED

Theorem typed_child_surrounding_writer_closure:
  R SUBSET pointer_derived_vars fn {root} /\ R SUBSET A /\
  A DIFF R SUBSET ^child_outputs sc sc' /\
  (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts sc sc') ==>
    (!x. MEM (Var x) i.inst_operands ==> x NOTIN ^child_outputs sc sc') /\
    (!y. MEM y i.inst_outputs ==> y NOTIN ^child_outputs sc sc')) ==>
  !i x y. MEM i (fn_insts fn) /\ ~MEM i (added_insts sc sc') /\
    is_pointer_preserving_op i.inst_opcode /\ MEM (Var x) i.inst_operands /\
    x IN A UNION (pointer_derived_vars fn {root} DIFF ^child_outputs sc sc') /\
    MEM y i.inst_outputs ==>
    y IN A UNION (pointer_derived_vars fn {root} DIFF ^child_outputs sc sc')
Proof
  rpt strip_tac >>
  `x NOTIN ^child_outputs sc sc' /\ y NOTIN ^child_outputs sc sc'` by
    metis_tac[] >>
  `x IN pointer_derived_vars fn {root}` by
    (gvs[IN_UNION, IN_DIFF, SUBSET_DEF] >> metis_tac[]) >>
  `y IN pointer_derived_vars fn {root}` by
    metis_tac[pointer_derived_vars_closed, FINITE_INSERT, FINITE_EMPTY] >>
  simp[]
QED

Theorem typed_stage_fence_inside:
  ^typed_stage_site ce src sty elem sa scratch sf fn opening a mids closing r
    src_base off src_elem dst_elem sc sc' /\ compile_state_ok sa /\
  acyclic_struct_metadata ce.ce_struct_fields ==>
  !i x. MEM i (added_insts sc sc') /\ MEM (Var x) i.inst_operands ==>
    not_fresh_at sc x \/ x IN ^child_outputs sc sc'
Proof
  disch_then (CONJUNCTS_THEN2 (fn th => assume_tac th >> strip_assume_tac (BETA_RULE th))
    strip_assume_tac) >>
  drule_all_then strip_assume_tac typed_stage_state_cuts >>
  drule_all_then strip_assume_tac typed_stage_source_prefix_writers >>
  qpat_assum `emit_op ADD _ _ = (dst_elem,sc)`
    (strip_assume_tac o MATCH_MP stage_range_op) >>
  mp_tac (Q.INST [`dst` |-> `dst_elem`, `dty` |-> `elem`, `src` |-> `src_elem`]
    typed_child_operand_origin_from_allocated) >>
  qpat_x_assum `dst_elem = Var _` SUBST_ALL_TAC >>
  qpat_x_assum `src_elem = Var _` SUBST_ALL_TAC >>
  impl_tac >-
    (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
      gen_tac >> DISCH_THEN (SUBST1_TAC o SYM o REWRITE_RULE [venomStateTheory.operand_11]) >>
      first_assum ACCEPT_TAC]) >>
  disch_then ACCEPT_TAC
QED

Triviality stage_counter_trans:
  !a b c : compile_state. a.cs_next_var <= b.cs_next_var /\
    b.cs_next_var <= c.cs_next_var ==> a.cs_next_var <= c.cs_next_var
Proof
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Triviality stage_latch_names:
  end_slot_loop slot_loop sc' = ((),sf) /\ not_fresh_at sc (FST slot_loop) ==>
  EVERY (shape_inst_names (\v. not_fresh_at sc v \/ ~not_fresh_at sc' v))
    (added_insts sc' sf)
Proof
  strip_tac >> drule_then strip_assume_tac typed_stage_latch_writers >>
  `~not_fresh_at sc' (STRING #"%" (toString sc'.cs_next_var))` by
    simp[not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
  simp[EVERY_MEM, shape_inst_names_def] >> metis_tac[]
QED

Triviality stage_scoped_inputs:
  shape_mode_extends (K T) F internal LP st sf /\
  loweringShapeProps$cenv_shape_mode_ok (K T) F st ce /\
  plain_operand (K T) st dst /\ (!v. not_fresh_at st v ==> P v) ==>
  loweringShapeProps$cenv_shape_mode_ok P F sf ce /\ plain_operand P sf dst
Proof
  strip_tac >>
  `!op. plain_operand (K T) st op ==> plain_operand P sf op` by
    (rpt strip_tac >> drule_all_then assume_tac plain_operand_mono_mode >>
     fs[plain_operand_def]) >>
  `!op. retpc_operand (K T) st op ==> retpc_operand P sf op` by
    (rpt strip_tac >> drule_all_then assume_tac retpc_operand_mono_mode >>
     gvs[retpc_operand_def]) >>
  `!loc. loc_shape_ok (K T) st loc ==> loc_shape_ok P sf loc` by
    (Cases >> simp[loweringShapePropsTheory.loc_shape_ok_def]) >>
  fs[loweringShapePropsTheory.cenv_shape_mode_ok_def] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Triviality stage_slot_prefix_reads:
  begin_slot_loop tag count_op a = (slot_loop,b) /\ (!v. count_op = Var v ==> not_fresh_at a v) ==>
  not_fresh_at b (FST slot_loop) /\
  !i v. MEM i (added_insts a b) /\ MEM (Var v) i.inst_operands ==> not_fresh_at b v
Proof
  simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
    emit_inst_def, emit_op_def, emit_def, new_block_def, fresh_label_def,
    fresh_var_def, fresh_id_def] >> strip_tac >> gvs[] >>
  simp[added_insts_def, state_insts_def, all_blocks_def,
    rich_listTheory.DROP_APPEND, DROP_LENGTH_TOO_LONG,
    DECIDE ``!x y n:num. x + y - (x + (y + n)) = 0``] >>
  gvs[mk_inst_def, not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
  rpt strip_tac >> gvs[ASCIInumbersTheory.toString_inj] >> decide_tac
QED

Triviality typed_stage_prefix_reads:
  ^typed_stage_site ce src sty elem sa scratch sf fn opening a mids closing r
    src_base off src_elem dst_elem sc sc' /\ (!v. src = Var v ==> not_fresh_at sa v) ==>
  (!v. scratch = Var v ==> not_fresh_at sc v) /\
  !i v. MEM i (added_insts sa sc) /\ MEM (Var v) i.inst_operands ==> not_fresh_at sc v
Proof
  simp_tac bool_ss [] >> strip_tac >> stage_prefix_ranges_tac >>
  drule_all_then strip_assume_tac added_insts_emit_void >>
  rpt (qpat_x_assum `^stage_range _ _` (strip_assume_tac o BETA_RULE)) >>
  rpt (qpat_x_assum `cs_extends _ _ /\ _` strip_assume_tac) >>
  rename1 `begin_slot_loop "typed_elem_copy" cnt before_loop = (slot_loop,loop_body)` >>
  `!v. cnt = Var v ==> not_fresh_at before_loop v` by
    (rpt strip_tac >> gvs[] >> metis_tac[not_fresh_at_mono, arithmeticTheory.LESS_EQ_TRANS]) >>
  drule_all_then strip_assume_tac stage_slot_prefix_reads >>
  EVERY (map (fn (a,b) => mp_tac (Q.SPECL [a,b,`sc`] cs_extends_trans) >>
    impl_tac >- asm_rewrite_tac[] >> disch_tac >>
    mp_tac (Q.SPECL [a,b,`sc`] stage_counter_trans) >>
    impl_tac >- asm_rewrite_tac[] >> disch_tac >>
    stage_suffix_split a b `sc`)
    (rev [(`sa`,`after_load`),(`after_load`,`after_mul`),(`after_mul`,`before_alloc`),
     (`before_alloc`,`after_alloc`),(`after_alloc`,`after_read`),(`after_read`,`after_store`),
     (`after_store`,`after_src_base`),(`after_src_base`,`before_loop`),(`before_loop`,`loop_body`),
     (`loop_body`,`after_off`),(`after_off`,`after_dst_off`),(`after_dst_off`,`after_src_elem`)])) >>
  EVERY (map (fn (opn,t) => qpat_assum (opn @ [QUOTE " = Var _"]) (fn eq =>
    SUBGOAL_THEN (mk_comb (Term `not_fresh_at sc`, rand (rhs (concl eq)))) assume_tac >-
    (irule not_fresh_at_mono >> qexists_tac t >> asm_rewrite_tac[])))
    [(`len`,`after_load`),(`payload`,`after_mul`),(`bytes`,`before_alloc`),
     (`scratch`,`after_alloc`),(`cnt`,`after_read`),(`src_base`,`after_src_base`),
     (`dst_base`,`before_loop`),(`off`,`after_off`),(`dst_off`,`after_dst_off`),
     (`src_elem`,`after_src_elem`)]) >>
  `not_fresh_at sc (FST slot_loop) /\ (!v. src = Var v ==> not_fresh_at sc v) /\
    (!i v. MEM i (added_insts before_loop loop_body) /\ MEM (Var v) i.inst_operands ==>
      not_fresh_at sc v)` by
    metis_tac[not_fresh_at_mono] >>
  conj_tac >- (qpat_assum `scratch = Var _` (fn eq =>
    mp_tac eq >> qpat_assum [QUOTE "not_fresh_at sc ", ANTIQUOTE (rand (rhs (concl eq)))] mp_tac) >>
    POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  simp[mk_inst_def, MEM_APPEND] >> rpt strip_tac >>
  qpat_x_assum `MEM (Var _) _.inst_operands` mp_tac >>
  asm_simp_tac (srw_ss ()) [] >>
  rpt strip_tac >>
  FIRST [qpat_x_assum `v = _` (fn th => SUBST1_TAC th) >> first_assum ACCEPT_TAC,
    qpat_assum `!v. src = Var v ==> not_fresh_at sc v` (qspec_then `v` mp_tac) >>
    asm_rewrite_tac[EQ_SYM_EQ] >> NO_TAC,
    qpat_assum `!i v. MEM i (added_insts before_loop loop_body) /\ _ ==> _`
      (fn th => qpat_assum `MEM i (added_insts before_loop loop_body)` (fn pos =>
        qpat_assum `MEM (Var v) i.inst_operands` (fn use =>
          ACCEPT_TAC (MATCH_MP (Q.SPECL [`i`,`v`] th) (CONJ pos use)))))]
QED

Theorem typed_child_full_window_fence:
  ^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc' /\
  inl_restore_confined fn opening a mids closing r ==>
  (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts sc sc') ==>
    (!x. MEM (Var x) i.inst_operands ==> x NOTIN ^child_outputs sc sc') /\
    (!y. MEM y i.inst_outputs ==> y NOTIN ^child_outputs sc sc')) /\
  (!i x. MEM i (added_insts sc sc') /\ MEM (Var x) i.inst_operands ==>
    not_fresh_at sc x \/ x IN ^child_outputs sc sc')
Proof
  disch_then (CONJUNCTS_THEN2 (strip_assume_tac o BETA_RULE) assume_tac) >>
  `compile_state_ok sa /\ peak_copy_step st sa` by
    (drule_all_then assume_tac peak_unwrap_copy_step >> fs[peak_copy_step_def, peak_emit_step_def]) >>
  `^typed_stage_site ce src sty elem sa (Var root) sf fn opening a mids closing r
    src_base off src_elem dst_elem sc sc'` by
    (BETA_TAC >> asm_rewrite_tac[] >>
     qexistsl_tac [`len`,`payload`,`bytes`,`count'`,`dst_base`,`dst_off`,`after_load`,`after_mul`,
       `before_alloc`,`after_alloc`,`after_read`,`after_store`,`after_src_base`,`before_loop`,
       `loop'`,`loop_body`,`after_off`,`after_dst_off`,`after_src_elem`] >> asm_rewrite_tac[]) >>
  drule_all_then strip_assume_tac typed_stage_state_cuts >>
  reverse conj_tac
  >- (mp_tac (Q.INST [`scratch` |-> `Var root`] typed_stage_fence_inside) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  `cs_extends st sa /\ st.cs_next_var <= sa.cs_next_var` by fs[peak_copy_step_def, peak_emit_step_def] >>
  `cs_extends sa sc /\ sa.cs_next_var <= sc.cs_next_var` by
    (qpat_assum `^stage_range sa sc` (strip_assume_tac o BETA_RULE) >> asm_rewrite_tac[]) >>
  `cs_extends st sc /\ st.cs_next_var <= sc.cs_next_var` by
    metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS] >>
  `!v. v IN ^child_outputs sc sc' ==> ~not_fresh_at sc v /\ not_fresh_at sc' v` by
    (simp_tac (srw_ss ()) [] >> metis_tac[peak_copy_output_interval]) >>
  `shape_state sa /\ plain_operand (K T) sa src /\
    shape_mode_extends (K T) F F compiler_label st sa` by
    (qspecl_then [`ce`,`vv`,`F`] mp_tac
        (Q.INST [`static` |-> `F`,`VP` |-> `K T`] loweringShapePropsTheory.unwrap_value_shape_mode) >>
     simp_tac bool_ss [shape_mode_step_def] >> disch_then (qspecl_then [`st`,`src`,`sa`] mp_tac) >>
     `value_shape_ok (K T) st vv` by
       (qpat_assum `value_shape_ok (not_fresh_at st) st vv` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `vv` >>
        simp[loweringShapePropsTheory.value_shape_ok_def, plain_operand_def, EVERY_MEM] >> metis_tac[]) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted]) >>
  `!v. src = Var v ==> not_fresh_at sa v` by (Cases_on `src` >> fs[plain_operand_def]) >>
  drule_all_then strip_assume_tac typed_stage_prefix_reads >>
  `!i x. MEM i (added_insts st sc) /\ MEM (Var x) i.inst_operands ==> not_fresh_at sc x` by
    (drule_all_then SUBST1_TAC added_insts_append >> simp[MEM_APPEND] >>
     map_every (fn q => qpat_assum q mp_tac)
       [`shape_state sa`,`sa.cs_next_var <= sc.cs_next_var`,`!i v. MEM i (added_insts sa sc) /\ _ ==> _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[shape_state_def, shape_base_state_def, added_insts_def] >>
     metis_tac[rich_listTheory.MEM_DROP_IMP, not_fresh_at_mono]) >>
  qabbrev_tac `P = \v. not_fresh_at sc v \/ ~not_fresh_at sc' v` >>
  `shape_state sf /\ plain_operand (K T) sf (Var root) /\
    shape_mode_extends (K T) F F compiler_label sa sf` by
    (mp_tac (Q.SPECL [`sa`,`Var root`,`sf`] (SIMP_RULE bool_ss [shape_mode_step_def]
       (Q.INST [`cenv` |-> `ce`,`src_ty` |-> `sty`,`elem_ty` |-> `elem`,
         `VP` |-> `K T`,`internal` |-> `F`] loweringShapePropsTheory.stage_extend_source_ready_shape))) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted] >> strip_tac >> asm_rewrite_tac[]) >>
  `shape_mode_extends (K T) F F compiler_label st sf` by metis_tac[shape_extends_trans_mode] >>
  `plain_operand (K T) st dst /\ (!v. not_fresh_at st v ==> P v)` by
    (map_every (fn q => qpat_assum q mp_tac) [`plain_operand _ st dst`,`st.cs_next_var <= sc.cs_next_var`] >>
     simp_tac (srw_ss()) [Abbr `P`, plain_operand_def] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[not_fresh_at_mono]) >>
  drule_all_then strip_assume_tac stage_scoped_inputs >>
  `cs_extends sc' sf /\ sc'.cs_next_var <= sf.cs_next_var` by fs[ci_mono_def] >>
  `plain_operand P sf (Var root) /\ shape_fresh_names P sf` by
    (simp[Abbr `P`, plain_operand_def, shape_fresh_names_def] >>
     fs[plain_operand_def] >> metis_tac[not_fresh_at_mono, venomStateTheory.operand_11]) >>
  drule_all_then strip_assume_tac peak_extend_finisher_names >>
  `not_fresh_at sc (FST loop')` by
    (map_every (fn q => qpat_assum q (mp_tac o CONJUNCT2 o MATCH_MP
       placeMemoryCodeLayoutTheory.emit_op_next_var))
       [`emit_op MUL _ loop_body = _`,`emit_op MUL _ after_off = _`,
        `emit_op ADD _ after_dst_off = _`,`emit_op ADD _ after_src_elem = _`] >>
     qpat_assum `begin_slot_loop _ _ before_loop = _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_inst_def, emit_op_def, emit_def, new_block_def, fresh_label_def, fresh_var_def, fresh_id_def] >>
     strip_tac >> gvs[not_fresh_at_def, ASCIInumbersTheory.toString_inj] >> decide_tac) >>
  drule_all_then assume_tac stage_latch_names >>
  `^stage_range st sc` by
    (irule stage_range_append >> qexists_tac `sa` >> simp_tac bool_ss [] >>
     asm_rewrite_tac[] >> metis_tac[peak_copy_output_interval]) >>
  `EVERY (shape_inst_names P) (added_insts st sc)` by
    (qpat_assum `^stage_range st sc` (mp_tac o BETA_RULE) >>
     qpat_assum `!i x. MEM i (added_insts st sc) /\ _ ==> _` mp_tac >>
     simp_tac (srw_ss()) [Abbr `P`, EVERY_MEM, shape_inst_names_def] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `cs_extends sc sc' /\ sc.cs_next_var <= sc'.cs_next_var` by fs[peak_copy_step_def, peak_emit_step_def] >>
  `cs_extends sc' st' /\ cs_extends sc st' /\ sc'.cs_next_var <= st'.cs_next_var` by
    metis_tac[cs_extends_trans, stage_counter_trans] >>
  EVERY (map (fn (a,b) => stage_suffix_split a b `st'`) [(`st`,`sc`),(`sc`,`sc'`),(`sc'`,`sf`)]) >>
  rpt gen_tac >> strip_tac >> Cases_on `MEM i (added_insts st st')`
  >- (qpat_assum `added_insts st st' = _`
        (fn eq => qpat_x_assum `MEM i (added_insts st st')` (mp_tac o REWRITE_RULE [eq,MEM_APPEND])) >>
      fs[EVERY_MEM, shape_inst_names_def, Abbr `P`] >> metis_tac[]) >>
  qpat_assum `!i. MEM i (fn_insts fn) /\ ~MEM i _ ==> _`
    (qspec_then `i` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
  simp_tac bool_ss [shape_inst_names_def, EVERY_MEM] >>
  map_every (fn tm => qpat_assum tm mp_tac)
    [`!v. v IN ^child_outputs sc sc' ==> _`,
     `st.cs_next_var <= sc.cs_next_var`, `sc'.cs_next_var <= st'.cs_next_var`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[not_fresh_at_mono]
QED

Triviality stage_child_labels_disjoint:
  cs_extends sa sc /\ fn_has_code sa sc fn /\ cs_extends sc sc' /\ compile_state_ok sc' /\
  wf_function fn /\ MEM opening fn.fn_blocks /\ a < LENGTH opening.bb_instructions /\
  MEM (EL a opening.bb_instructions) (added_insts sa sc) /\
  ~MEM (EL a opening.bb_instructions) sc.cs_current_insts ==>
  !bb. MEM bb (emitted_blocks sc sc') \/ bb.bb_label = sc'.cs_current_bb ==>
    bb.bb_label <> opening.bb_label
Proof
  strip_tac >>
  `?blocks. sc.cs_blocks = blocks ++ sa.cs_blocks` by fs[cs_extends_def] >>
  `MEM (EL a opening.bb_instructions)
     (FLAT (MAP (\bb. bb.bb_instructions) (REVERSE blocks)))` by
    (qpat_x_assum `MEM _ (added_insts sa sc)` mp_tac >>
     simp[added_insts_def,state_insts_def,all_blocks_def,REVERSE_APPEND,
       MAP_APPEND,FLAT_APPEND, DROP_APPEND] >>
     qmatch_goalsub_abbrev_tac `DROP (LENGTH xs + n) xs` >>
     `DROP (LENGTH xs + n) xs = []` by simp[DROP_EQ_NIL] >>
     simp[] >> metis_tac[rich_listTheory.MEM_DROP_IMP,MEM_APPEND]) >>
  `MEM opening sc.cs_blocks` by
    (fs[MEM_FLAT,MEM_MAP,fn_has_code_def,emitted_blocks_def,rich_listTheory.TAKE_APPEND] >>
     disj1_tac >> rename1 `l = other.bb_instructions` >>
     `MEM other fn.fn_blocks` by metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
     `opening = other` by
       (match_mp_tac (Q.SPECL [`fn`,`opening`,`other`,`EL a opening.bb_instructions`] venomFnInstsProofsTheory.inst_in_unique_block) >>
        gvs[venomWfTheory.wf_function_def,EL_MEM]) >>
     gvs[]) >>
  qpat_assum `cs_extends sc sc'` (strip_assume_tac o REWRITE_RULE [cs_extends_def]) >>
  qpat_assum `compile_state_ok sc'` mp_tac >>
  qpat_assum `MEM opening sc.cs_blocks` mp_tac >>
  qpat_assum `sc'.cs_blocks = _` assume_tac >>
  `emitted_blocks sc sc' = new` by metis_tac[emitted_blocks_append] >>
  POP_ASSUM_LIST (map_every assume_tac o List.take o (fn l => (l,2))) >>
  simp[compile_state_ok_def,ALL_DISTINCT_APPEND,MEM_MAP] >> metis_tac[]
QED

Triviality typed_child_decode_closure:
  not_fresh_at sc root /\
  ^decode_copy_scope sc sc' {v | v IN pointer_derived_vars fn {root} /\ not_fresh_at sc v} A /\
  (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts sc sc') ==>
    (!x. MEM (Var x) i.inst_operands ==> x NOTIN ^child_outputs sc sc') /\
    (!y. MEM y i.inst_outputs ==> y NOTIN ^child_outputs sc sc')) /\
  (!i x. MEM i (added_insts sc sc') /\ MEM (Var x) i.inst_operands ==>
    not_fresh_at sc x \/ x IN ^child_outputs sc sc') ==>
  !i. MEM i (added_insts sc sc') /\ ^decode_sensitive i.inst_opcode ==>
    ~^decode_reads i.inst_operands (pointer_derived_vars fn {root})
Proof
  qabbrev_tac `D = pointer_derived_vars fn {root}` >>
  qabbrev_tac `R = {v | v IN D /\ not_fresh_at sc v}` >>
  BETA_TAC >> strip_tac >>
  `R SUBSET D /\ A DIFF R SUBSET ^child_outputs sc sc'` by
    (fs[Abbr `R`,SUBSET_DEF,IN_DIFF] >> metis_tac[]) >>
  `root IN R` by
    (mp_tac (Q.INST [`roots` |-> `{root}`,`fn` |-> `fn`] pointer_derived_vars_roots) >>
     simp[Abbr `R`,Abbr `D`,SUBSET_DEF] >> metis_tac[]) >>
  qabbrev_tac `keep = A UNION (D DIFF ^child_outputs sc sc')` >>
  `!i v. MEM i (added_insts sc sc') /\ MEM (Var v) i.inst_operands /\ v IN keep ==>
    v IN A` by
    (fs[Abbr `keep`,SUBSET_DEF,Abbr `R`] >>
     metis_tac[]) >>
  `D SUBSET keep` by
    (qunabbrev_tac `D` >> MATCH_MP_TAC ptr_derived_least >> conj_tac >- simp[] >> conj_tac
     >- (simp[Abbr `keep`] >> disj1_tac >> metis_tac[SUBSET_DEF]) >>
     rpt gen_tac >> strip_tac >> Cases_on `MEM inst (added_insts sc sc')`
     >- (qunabbrev_tac `keep` >> metis_tac[IN_UNION]) >>
     qunabbrev_tac `keep` >>
     mp_tac (Q.INST [`R` |-> `R`,`A` |-> `A`,`fn` |-> `fn`,`root` |-> `root`,
       `sc` |-> `sc`,`sc'` |-> `sc'`] typed_child_surrounding_writer_closure) >>
     asm_rewrite_tac[] >> BETA_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`inst`,`v`,`out`] mp_tac) >> fs[]) >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem typed_child_decode_reads_excluded:
  ^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc' /\
  inl_restore_confined fn opening a mids closing r ==>
  (!i. MEM i (added_insts sc sc') /\
       MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; GT; ISZERO] ==>
    ~^decode_reads i.inst_operands (pointer_derived_vars fn {root})) /\
  (!bb. MEM bb (emitted_blocks sc sc') \/ bb.bb_label = sc'.cs_current_bb ==>
    bb.bb_label <> opening.bb_label)
Proof
  disch_then (fn th =>
    assume_tac (MATCH_MP typed_child_source_add_and_offset_excluded th) >>
    strip_assume_tac (MATCH_MP typed_child_full_window_fence th) >>
    strip_assume_tac (BETA_RULE th)) >>
  `compile_state_ok sa` by
    (drule_all_then assume_tac peak_unwrap_copy_step >> fs[peak_copy_step_def,peak_emit_step_def]) >>
  `^typed_stage_site ce src sty elem sa (Var root) sf fn opening a mids closing r
    src_base off src_elem dst_elem sc sc'` by
    (BETA_TAC >> asm_rewrite_tac[] >>
     qexistsl_tac [`len`,`payload`,`bytes`,`count'`,`dst_base`,`dst_off`,`after_load`,`after_mul`,
       `before_alloc`,`after_alloc`,`after_read`,`after_store`,`after_src_base`,`before_loop`,
       `loop'`,`loop_body`,`after_off`,`after_dst_off`,`after_src_elem`] >> asm_rewrite_tac[]) >>
  drule_all_then strip_assume_tac typed_stage_state_cuts >>
  qpat_assum `^stage_range sa sc` (strip_assume_tac o BETA_RULE) >>
  `cs_extends sc sc' /\ cs_extends sc' sf /\ cs_extends sc sf /\ compile_state_ok sc'` by
    (fs[peak_copy_step_def,peak_emit_step_def,ci_mono_def] >> metis_tac[cs_extends_trans]) >>
  `MEM (EL a opening.bb_instructions) (added_insts sa sc)` by
    (stage_suffix_split `sa` `sc` `sf` >> stage_suffix_split `sc` `sc'` `sf` >>
     `!i. MEM i (added_insts sc' sf) ==> i.inst_opcode <> DALLOCA` by
       (PairCases_on `loop'` >>
        qpat_assum `end_slot_loop _ _ = _` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        simp[NoAsms, end_slot_loop_def, comp_bind_def, comp_ignore_bind_def,
             comp_return_def, emit_op_def, emit_inst_def, fresh_var_def, fresh_id_def, emit_def,
             new_block_def] >> strip_tac >> gvs[added_insts_def, state_insts_def,
             all_blocks_def, rich_listTheory.DROP_LENGTH_APPEND] >>
        simp[rich_listTheory.DROP_APPEND, DROP_LENGTH_TOO_LONG, mk_inst_def,
             DECIDE ``!m n k:num. m + n - (m + (n + k)) = 0``] >>
        rpt strip_tac >> gvs[mk_inst_def]) >>
     fs[MEM_APPEND,peak_copy_step_def,EVERY_MEM,extend_restore_ok_def,LET_THM] >> metis_tac[]) >>
  conj_tac
  >- (`not_fresh_at sc root` by metis_tac[MEM] >>
      drule_all_then strip_assume_tac typed_stage_source_prefix_writers >>
      qpat_assum `emit_op ADD _ _ = (dst_elem,sc)` (strip_assume_tac o MATCH_MP stage_range_op) >>
      qspecl_then [`ce`,`dst_elem`,`elem`,`src_elem`,`sty`] mp_tac (CONJUNCT1 decode_typed_copy_scope) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qspecl_then [`sc`,`{v | v IN pointer_derived_vars fn {root} /\ not_fresh_at sc v}`,
        `()`,`sc'`] mp_tac o BETA_RULE) >>
      impl_tac >-
        (map_every (fn q => qpat_assum q mp_tac)
          [`compile_store_memory_typed _ _ _ _ _ sc = _`,`dst_elem = Var _`,`src_elem = Var _`,
           `!v. src_elem = Var v \/ _ ==> _`,`not_fresh_at sc n`,`not_fresh_at sc elem_name`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
      disch_then (qx_choose_then `A` strip_assume_tac) >>
      mp_tac (Q.INST [`sc` |-> `sc`,`sc'` |-> `sc'`,`root` |-> `root`,`fn` |-> `fn`,
        `A` |-> `A`] typed_child_decode_closure) >>
      impl_tac >- (asm_rewrite_tac[] >> BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >> BETA_TAC >> simp_tac bool_ss []) >>
  `!i. MEM i sc.cs_current_insts ==> i.inst_opcode <> DALLOCA` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`emit_op ADD _ after_src_elem = _`,`emit_op ADD _ after_dst_off = _`,
        `emit_op MUL _ after_off = _`,`emit_op MUL _ loop_body = _`,
        `begin_slot_loop _ _ before_loop = _`] >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[begin_slot_loop_def,comp_bind_def,comp_ignore_bind_def,comp_return_def,
       emit_inst_def,emit_op_def,emit_def,new_block_def,fresh_label_def,fresh_var_def,fresh_id_def] >>
     rpt strip_tac >> gvs[mk_inst_def]) >>
  mp_tac (Q.INST [`sa` |-> `sa`,`fn` |-> `fn`,`a` |-> `a`,`sc` |-> `sc`,`sc'` |-> `sc'`,
    `opening` |-> `opening`] stage_child_labels_disjoint) >>
  impl_tac >- (fs[extend_restore_ok_def,LET_THM] >> metis_tac[fn_has_code_split,cs_extends_trans]) >>
  disch_then ACCEPT_TAC
QED

val restore_copy_cut = ``
  \fn closing r v st st'.
    wf_function fn /\ fn_has_code st st' fn /\
    ~not_fresh_at st v /\ not_fresh_at st' v /\
    ~MEM (EL r closing.bb_instructions) (added_insts st st') /\
    (!i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
      MEM i (added_insts st st')) /\
    (!i lbl. MEM i (fn_insts fn) /\ MEM lbl (added_labels st st') /\
       MEM lbl (extend_window_targets i) ==> MEM i (added_insts st st'))
``;
val restore_live_positions = ``
  \fn closing r v. ?live.
    (closing.bb_label,SUC r) NOTIN live /\
    (!p q. inl_restore_unwritten_edge fn v p q /\ q IN live ==> p IN live) /\
    (!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
      get_instruction bb k = SOME i /\ MEM (Var v) i.inst_operands ==>
      (lbl,k) IN live)
``;
val restore_extend_cut = ``
  \fn opening a closing r st st'.
    compile_state_ok st /\ fn_has_code st st' fn /\
    MEM (EL a opening.bb_instructions) (added_insts st st') /\
    MEM (EL r closing.bb_instructions) (added_insts st st') /\
    restore_extend_instruction_scope fn st st'
``;
val restore_extend_window_cut = ``
  \fn opening a mids closing r st st'.
    compile_state_ok st /\ fn_has_code st st' fn /\
    (?before_window after_window.
      added_insts st st' =
        before_window ++ [EL a opening.bb_instructions] ++
        inl_restore_interior opening a mids closing r ++
        [EL r closing.bb_instructions] ++ after_window) /\
    (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts st st') ==>
      shape_inst_names (\v. not_fresh_at st v \/ ~not_fresh_at st' v) i)
``;

Triviality restore_window_suffix_labels:
  cs_extends sc end_st /\ fn_has_code sc end_st fn /\ wf_function fn /\
  end_st.cs_current_insts <> [] /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (!i. MEM i (added_insts sc end_st) ==>
    MEM i (inl_restore_interior opening a mids closing r) \/
    i = EL r closing.bb_instructions) ==>
  !lbl. MEM lbl (added_labels sc end_st) ==>
    opening <> closing /\ lbl IN closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)
Proof
  strip_tac >> drule_then strip_assume_tac restore_run_blocks_layout >>
  rpt gen_tac >> strip_tac >>
  `?bb. MEM bb tail /\ bb.bb_label = lbl` by
    (qpat_x_assum `MEM lbl (added_labels sc end_st)` mp_tac >> simp[MEM_MAP] >> metis_tac[]) >>
  `?b. MEM b fn.fn_blocks /\ b.bb_label = lbl /\ bb.bb_instructions <> [] /\
    HD bb.bb_instructions = HD b.bb_instructions` by
    (`MEM bb (run_blocks sc end_st)` by fs[] >>
     fs[run_blocks_def, MEM_REVERSE, fn_has_code_def, rich_listTheory.IS_PREFIX_APPEND] >>
     FIRST [qexists_tac `bb` >>
       `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
       fs[venomWfTheory.wf_function_def, venomWfTheory.bb_well_formed_def],
       rename1 `lookup_block end_st.cs_current_bb fn.fn_blocks = SOME b` >>
       qexists_tac `b` >>
       `MEM b fn.fn_blocks /\ b.bb_label = end_st.cs_current_bb` by
         metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
       fs[] >> Cases_on `end_st.cs_current_insts` >> fs[]]) >>
  `MEM (HD b.bb_instructions) (added_insts sc end_st)` by
    (fs[MEM_APPEND, MEM_FLAT, MEM_MAP] >> disj2_tac >> qexists_tac `bb.bb_instructions` >>
     conj_tac >- (qexists_tac `bb` >> simp[]) >>
     Cases_on `bb.bb_instructions` >> fs[]) >>
  `b.bb_instructions <> []` by fs[venomWfTheory.wf_function_def, venomWfTheory.bb_well_formed_def] >>
  `HD b.bb_instructions = EL 0 b.bb_instructions` by (Cases_on `b.bb_instructions` >> fs[]) >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
    EVERY (\bb. MEM bb fn.fn_blocks) mids /\ r < LENGTH closing.bb_instructions /\
    (opening = closing ==> a < r)` by
    (Cases_on `opening = closing` >> fs[extend_restore_ok_def, LET_THM]) >>
  qpat_x_assum `!i. MEM i (added_insts sc end_st) ==> _` (drule_then strip_assume_tac)
  >- (`!bb k. MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
        EL k bb.bb_instructions = HD b.bb_instructions ==> b = bb /\ k = 0` by
        (rpt gen_tac >> strip_tac >>
         `0 < LENGTH b.bb_instructions` by (Cases_on `b.bb_instructions` >> fs[]) >>
         rename1 `EL k other.bb_instructions = HD b.bb_instructions` >>
         mp_tac (Q.INST [`bb` |-> `b`,`cb` |-> `other`,`i` |-> `0`,`j` |-> `k`]
           venomInstructionPositionPropsTheory.fn_inst_ids_distinct_position_unique) >>
         fs[venomWfTheory.wf_function_def]) >>
      map_every (fn q => qpat_assum q mp_tac)
       [`MEM (HD b.bb_instructions) (inl_restore_interior opening a mids closing r)`,
        `MEM opening fn.fn_blocks`,`MEM closing fn.fn_blocks`,`EVERY _ mids`,
        `!bb k. _ ==> b = bb /\ k = 0`,`b.bb_label = lbl`] >>
      POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `opening = closing`
      >- (simp[extendRestoreGeometryTheory.inl_restore_interior_def] >> rpt strip_tac >>
          imp_res_tac rich_listTheory.MEM_TAKE >> fs[MEM_DROP] >>
          `m + SUC a = 0` by metis_tac[] >> fs[]) >>
      simp[extendRestoreGeometryTheory.inl_restore_interior_def, MEM_APPEND,
        MEM_FLAT, MEM_MAP, MEM_DROP, EVERY_MEM] >> rpt strip_tac
      >- (`b = opening /\ m + SUC a = 0` by metis_tac[] >> fs[]) >>
      metis_tac[MEM_EL, rich_listTheory.MEM_TAKE])
  >- (fs[venomWfTheory.wf_function_def] >>
      `0 < LENGTH b.bb_instructions` by (Cases_on `b.bb_instructions` >> fs[]) >>
      mp_tac (Q.INST [`bb` |-> `b`,`cb` |-> `closing`,`i` |-> `0`,`j` |-> `r`]
        venomInstructionPositionPropsTheory.fn_inst_ids_distinct_position_unique) >> fs[] >> strip_tac >> gvs[] >>
      strip_tac >> gvs[])
QED

Triviality restore_suffix_after_open:
  cs_extends st sc /\ cs_extends sc st' /\
  added_insts st st' = prefix ++ [opener] ++ inside /\
  MEM opener (added_insts st sc) /\ ~MEM opener prefix ==>
  !i. MEM i (added_insts sc st') ==> MEM i inside
Proof
  strip_tac >> drule_all_then assume_tac added_insts_append >>
  `prefix ++ [opener] ++ inside = added_insts st sc ++ added_insts sc st'` by metis_tac[] >>
  qpat_x_assum `prefix ++ [opener] ++ inside = _`
    (strip_assume_tac o REWRITE_RULE [APPEND_EQ_APPEND_MID]) >>
  fs[MEM_APPEND] >> metis_tac[]
QED

Triviality restore_stage_child_label_scope:
  ^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc' /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  inl_restore_confined fn opening a mids closing r /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) ==>
  (!lbl. MEM lbl (added_labels sc sc') ==>
    opening <> closing /\ lbl IN closing.bb_label INSERT set (MAP (\b. b.bb_label) mids))
Proof
  strip_tac >>
  qpat_assum `^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc'` (strip_assume_tac o BETA_RULE) >>
  `compile_state_ok sa /\ cs_extends st sa` by
    (drule_all_then assume_tac peak_unwrap_copy_step >> fs[peak_copy_step_def, peak_emit_step_def]) >>
  `^typed_stage_site ce src sty elem sa (Var root) sf fn opening a mids closing r
    src_base off src_elem dst_elem sc sc'` by
    (BETA_TAC >> asm_rewrite_tac[] >>
     qexistsl_tac [`len`,`payload`,`bytes`,`count'`,`dst_base`,`dst_off`,`after_load`,`after_mul`,
       `before_alloc`,`after_alloc`,`after_read`,`after_store`,`after_src_base`,`before_loop`,
       `loop'`,`loop_body`,`after_off`,`after_dst_off`,`after_src_elem`] >> asm_rewrite_tac[]) >>
  drule_all_then strip_assume_tac typed_stage_state_cuts >>
  drule_all_then strip_assume_tac peak_extend_stage_boundary_steps >>
  qpat_assum `^stage_range sa sc` (strip_assume_tac o BETA_RULE) >>
  `cs_extends st sc /\ cs_extends sc sc' /\ cs_extends sc' st' /\ cs_extends sc st'` by
    (fs[peak_copy_step_def, peak_emit_step_def, ci_mono_def] >>
     metis_tac[cs_extends_trans, ci_mono_emit_void, pairTheory.SND, ci_mono_def]) >>
  `fn_has_code sc st' fn` by metis_tac[fn_has_code_split] >>
  `st'.cs_current_insts <> []` by
    (qpat_assum `emit_void SETFMP _ _ = _` mp_tac >>
     simp[NoAsms, emit_void_def, emit_inst_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
          emit_def, fresh_id_def] >> strip_tac >> gvs[]) >>
  qpat_assum `^restore_extend_window_cut fn opening a mids closing r st st'`
    (strip_assume_tac o BETA_RULE) >>
  `(EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP` by fs[extend_restore_ok_def, LET_THM] >>
  qpat_assum `added_insts st st' = _` (assume_tac o SIMP_RULE bool_ss [GSYM APPEND_ASSOC, APPEND]) >>
  drule_all_then strip_assume_tac peak_extend_window_names_with_use_order >>
  `~MEM (EL a opening.bb_instructions) before_window` by
    (strip_tac >> qpat_assum `EVERY (shape_inst_names (not_fresh_at _)) before_window`
       (mp_tac o Q.SPEC `EL a opening.bb_instructions` o REWRITE_RULE [EVERY_MEM]) >>
     asm_simp_tac (srw_ss ()) [shape_inst_names_def, not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
     metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `MEM (EL a opening.bb_instructions) (added_insts st sc)` by
    (`cs_extends sa sf /\ cs_extends sc sf /\ cs_extends sc' sf` by
       (fs[ci_mono_def, peak_copy_step_def, peak_emit_step_def] >> metis_tac[cs_extends_trans]) >>
     EVERY (map (fn (a,b,c) => stage_suffix_split a b c)
       [(`sa`,`sc`,`sf`),(`sc`,`sc'`,`sf`),(`st`,`sa`,`sc`)]) >>
     `!i. MEM i (added_insts sc' sf) ==> i.inst_opcode <> DALLOCA` by
       (PairCases_on `loop'` >>
        qpat_assum `end_slot_loop _ _ = _` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        simp[NoAsms, end_slot_loop_def, comp_bind_def, comp_ignore_bind_def,
             comp_return_def, emit_op_def, emit_inst_def, fresh_var_def, fresh_id_def, emit_def,
             new_block_def] >> strip_tac >> gvs[added_insts_def, state_insts_def,
             all_blocks_def, rich_listTheory.DROP_LENGTH_APPEND] >>
        simp[rich_listTheory.DROP_APPEND, DROP_LENGTH_TOO_LONG, mk_inst_def,
             DECIDE ``!m n k:num. m + n - (m + (n + k)) = 0``] >>
        rpt strip_tac >> gvs[mk_inst_def]) >>
     fs[MEM_APPEND, peak_copy_step_def, EVERY_MEM] >> metis_tac[]) >>
  `!i. MEM i (added_insts sc st') ==>
    MEM i (inl_restore_interior opening a mids closing r) \/ i = EL r closing.bb_instructions` by
    (mp_tac (Q.INST [`opener` |-> `EL a opening.bb_instructions`,`prefix` |-> `before_window`,
       `inside` |-> `inl_restore_interior opening a mids closing r ++ [EL r closing.bb_instructions]`]
       restore_suffix_after_open) >>
     map_every (fn q => qpat_assum q mp_tac)
       [`added_insts st st' = _`,`after_window = []`,`MEM (EL a opening.bb_instructions) (added_insts st sc)`,
        `~MEM (EL a opening.bb_instructions) before_window`,`cs_extends st sc`,`cs_extends sc st'`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp_tac bool_ss [MEM_APPEND, GSYM APPEND_ASSOC, APPEND, APPEND_NIL, MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`sc` |-> `sc`,`end_st` |-> `st'`,`opening` |-> `opening`,
    `a` |-> `a`,`mids` |-> `mids`,`closing` |-> `closing`,`r` |-> `r`]
      restore_window_suffix_labels) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> strip_tac >>
  mp_tac (Q.INST [`a` |-> `sc`,`b` |-> `sc'`,`c` |-> `st'`] peak_added_labels_append) >>
  asm_rewrite_tac[] >> strip_tac >> rpt strip_tac >> metis_tac[MEM_APPEND]
QED

Triviality restore_stage_prefix_loop_targets:
  begin_slot_loop tag count_op st = (slot_loop,body_st) ==>
  !i lbl. MEM i (added_insts st body_st) /\ MEM lbl (extend_window_targets i) ==>
    lbl NOTIN compiler_labels_future body_st.cs_next_label
Proof
  simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
    emit_inst_def, emit_op_def, emit_def, new_block_def, fresh_label_def,
    fresh_var_def, fresh_id_def] >> strip_tac >> gvs[] >>
  simp[added_insts_def, state_insts_def, all_blocks_def,
    rich_listTheory.DROP_APPEND, DROP_LENGTH_TOO_LONG,
    DECIDE ``!x y n:num. x + y - (x + (y + n)) = 0``] >>
  rpt strip_tac >> gvs[mk_inst_def, extend_window_targets_def, get_successors_def,
    is_terminator_def, venomStateTheory.get_label_def, fresh_label_output_in_future] >> decide_tac
QED

Triviality restore_stage_prefix_targets:
  ^typed_stage_site ce src sty elem sa scratch sf fn opening a mids closing r
    src_base off src_elem dst_elem sc sc' ==>
  !i lbl. MEM i (added_insts sa sc) /\ MEM lbl (extend_window_targets i) ==>
    lbl NOTIN compiler_labels_future sc.cs_next_label
Proof
  simp_tac bool_ss [] >> strip_tac >> stage_prefix_ranges_tac >>
  drule_all_then strip_assume_tac added_insts_emit_void >>
  rpt (qpat_x_assum `^stage_range _ _` (strip_assume_tac o BETA_RULE)) >>
  rpt (qpat_x_assum `cs_extends _ _ /\ _` strip_assume_tac) >>
  rename1 `begin_slot_loop "typed_elem_copy" cnt before_loop = (slot_loop,loop_body)` >>
  drule_then assume_tac restore_stage_prefix_loop_targets >>
  EVERY (map (fn (a,b) => mp_tac (Q.SPECL [a,b,`sc`] cs_extends_trans) >>
    impl_tac >- asm_rewrite_tac[] >> disch_tac >> stage_suffix_split a b `sc`)
    (rev [(`sa`,`after_load`),(`after_load`,`after_mul`),(`after_mul`,`before_alloc`),
     (`before_alloc`,`after_alloc`),(`after_alloc`,`after_read`),(`after_read`,`after_store`),
     (`after_store`,`after_src_base`),(`after_src_base`,`before_loop`),(`before_loop`,`loop_body`),
     (`loop_body`,`after_off`),(`after_off`,`after_dst_off`),(`after_dst_off`,`after_src_elem`)])) >>
  `loop_body.cs_next_label = sc.cs_next_label` by
    (map_every (fn q => qpat_assum q mp_tac)
      [`emit_op MUL _ loop_body = _`,`emit_op MUL _ after_off = _`,
       `emit_op ADD _ after_dst_off = _`,`emit_op ADD _ after_src_elem = _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
          fresh_var_def, fresh_id_def, emit_def] >> rpt strip_tac >> gvs[]) >>
  simp[MEM_APPEND] >> rpt strip_tac >>
  FIRST [qpat_x_assum `i = mk_inst _ _ _ _` SUBST_ALL_TAC >>
    qpat_x_assum `MEM lbl (extend_window_targets _)` mp_tac >> simp[extend_window_targets_def, mk_inst_def],
    qpat_assum `!i lbl. MEM i (added_insts before_loop loop_body) /\ _ ==> _`
      (drule_all_then mp_tac) >> simp[]]
QED

Triviality restore_stage_child_other_targets:
  ^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc' ==>
  !i lbl. MEM i (added_insts st st') /\ ~MEM i (added_insts sc sc') /\
    MEM lbl (added_labels sc sc') ==> ~MEM lbl (extend_window_targets i)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `compile_state_ok sa /\ peak_copy_step st sa` by
    (drule_all_then assume_tac peak_unwrap_copy_step >> fs[peak_copy_step_def, peak_emit_step_def]) >>
  `^typed_stage_site ce src sty elem sa (Var root) sf fn opening a mids closing r
    src_base off src_elem dst_elem sc sc'` by
    (BETA_TAC >> asm_rewrite_tac[] >>
     qexistsl_tac [`len`,`payload`,`bytes`,`count'`,`dst_base`,`dst_off`,`after_load`,`after_mul`,
       `before_alloc`,`after_alloc`,`after_read`,`after_store`,`after_src_base`,`before_loop`,
       `loop'`,`loop_body`,`after_off`,`after_dst_off`,`after_src_elem`] >> asm_rewrite_tac[]) >>
  drule_all_then strip_assume_tac typed_stage_state_cuts >>
  drule_then assume_tac restore_stage_prefix_targets >>
  drule_all_then strip_assume_tac peak_extend_stage_boundary_steps >>
  qpat_assum `^stage_range sa sc` (strip_assume_tac o BETA_RULE) >>
  `loop_body.cs_next_label = sc.cs_next_label` by
    (map_every (fn q => qpat_assum q mp_tac)
      [`emit_op MUL _ loop_body = _`,`emit_op MUL _ after_off = _`,
       `emit_op ADD _ after_dst_off = _`,`emit_op ADD _ after_src_elem = _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
          fresh_var_def, fresh_id_def, emit_def] >> rpt strip_tac >> gvs[]) >>
  PairCases_on `loop'` >> gvs[] >>
  mp_tac (Q.INST [`st` |-> `sc`,`latch` |-> `sc'`,`st'` |-> `sf`,
    `counter` |-> `loop'0`,`header` |-> `loop'1`,`exit` |-> `loop'2`,
    `body_st` |-> `loop_body`,`before_loop` |-> `before_loop`,
    `prefix` |-> `"typed_elem_copy"`,`count_op` |-> `count'`]
      restore_slot_latch_avoids_child_labels) >> simp[] >> strip_tac >>
  `cs_extends st sa /\ cs_extends sc sc' /\ cs_extends sc' sf /\
    cs_extends sf before_restore /\ cs_extends before_restore st'` by
    (fs[peak_copy_step_def, peak_emit_step_def, ci_mono_def] >>
     metis_tac[ci_mono_emit_void, pairTheory.SND, ci_mono_def]) >>
  `cs_extends sa st' /\ cs_extends sc st' /\ cs_extends sc' st' /\ cs_extends sf st'` by
    metis_tac[cs_extends_trans] >>
  EVERY (map (fn (a,b) => stage_suffix_split a b `st'`)
     [(`st`,`sa`),(`sa`,`sc`),(`sc`,`sc'`),(`sc'`,`sf`),(`sf`,`before_restore`)]) >>
  drule_all_then strip_assume_tac added_insts_emit_void >>
  `!i lbl. MEM lbl (extend_window_targets i) ==> MEM lbl (get_successors i)` by
    (rpt gen_tac >> Cases_on `i.inst_opcode` >>
     simp[extend_window_targets_def,get_successors_def,is_terminator_def,MEM_MAP,MEM_FILTER] >>
     metis_tac[rich_listTheory.MEM_DROP_IMP]) >>
  `!i lbl. MEM i (added_insts st sa) /\ MEM lbl (extend_window_targets i) ==>
     lbl IN bound_labels sc` by
    (map_every (fn (a,b) => mp_tac (Q.INST [`a` |-> a,`b` |-> b] peak_bound_labels_append) >>
        asm_rewrite_tac[] >> strip_tac) [(`st`,`sa`),(`sa`,`sc`)] >>
     map_every (fn q => qpat_assum q mp_tac)
       [`peak_copy_step st sa`,`!i lbl. MEM lbl (extend_window_targets i) ==> _`,
        `bound_labels sa = _`,`bound_labels sc = _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[peak_copy_step_def,EVERY_MEM] >> metis_tac[]) >>
  `!lbl. MEM lbl (added_labels sc sc') ==> lbl IN compiler_labels_future sc.cs_next_label /\
     lbl IN bound_labels sf` by
    (map_every (fn (a,b) => mp_tac (Q.INST [`a` |-> a,`b` |-> b] peak_bound_labels_append) >>
       asm_rewrite_tac[] >> strip_tac) [(`sc`,`sc'`),(`sc'`,`sf`)] >>
     fs[peak_copy_step_def,peak_emit_step_def, EVERY_MEM] >> metis_tac[]) >>
  `!lbl. MEM lbl (added_labels sc sc') ==> lbl NOTIN bound_labels sc` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`compile_state_ok sc`,`!lbl. MEM lbl (added_labels sc sc') ==> _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[compile_state_ok_def,DISJOINT_DEF,EXTENSION] >> metis_tac[]) >>
  `!i lbl. MEM i (added_insts sf before_restore) /\ MEM lbl (extend_window_targets i) ==>
    lbl NOTIN bound_labels sf` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`peak_copy_step sf before_restore`,`compile_state_ok sf`,
        `!i lbl. MEM lbl (extend_window_targets i) ==> _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[peak_copy_step_def,peak_emit_step_def,EVERY_MEM,compile_state_ok_def,DISJOINT_DEF,EXTENSION] >> metis_tac[]) >>
  `!i lbl. MEM i (added_insts before_restore st') ==> ~MEM lbl (extend_window_targets i)` by
    simp[extend_window_targets_def, mk_inst_def] >>
  map_every (fn q => qpat_assum q mp_tac)
    [`added_insts st st' = _`,`added_insts sa st' = _`,`added_insts sc st' = _`,
     `added_insts sc' st' = _`,`added_insts sf st' = _`,
     `!i lbl. MEM i (added_insts st sa) /\ MEM lbl (extend_window_targets i) ==> _`,
     `!i lbl. MEM i (added_insts sa sc) /\ MEM lbl (extend_window_targets i) ==> _`,
     `!i. MEM i (added_insts sc' sf) ==> _`,
     `!i lbl. MEM i (added_insts sf before_restore) /\ MEM lbl (extend_window_targets i) ==> _`,
     `!i lbl. MEM i (added_insts before_restore st') ==> _`,
     `!lbl. MEM lbl (added_labels sc sc') ==> lbl NOTIN bound_labels sc`,
     `!lbl. MEM lbl (added_labels sc sc') ==> _ /\ _`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
  qpat_x_assum `MEM i (added_insts st st')` mp_tac >>
  asm_simp_tac (srw_ss ()) [MEM_APPEND] >> metis_tac[]
QED

Triviality restore_typed_child_cut_from_fence:
  ^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc' /\
  inl_restore_confined fn opening a mids closing r /\
  fn_has_code sc sc' fn /\ peak_copy_step sc sc' /\
  v IN ^child_outputs sc sc' /\
  (added_labels sc sc' <> [] ==> opening <> closing) /\
  (!lbl. MEM lbl (added_labels sc sc') ==>
    lbl IN closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)) /\
  (!i lbl. MEM i (inl_restore_interior opening a mids closing r) /\
    ~MEM i (added_insts sc sc') /\ MEM lbl (added_labels sc sc') ==>
    ~MEM lbl (extend_window_targets i)) /\
  v IN pointer_derived_vars fn {root} DELETE root ==>
  ^restore_copy_cut fn closing r v sc sc'
Proof
  strip_tac >> drule_all_then strip_assume_tac typed_child_full_window_fence >>
  qpat_x_assum `^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc'`
    (strip_assume_tac o BETA_RULE) >>
  qpat_assum `v IN ^child_outputs sc sc'`
    (strip_assume_tac o SIMP_RULE (srw_ss ()) []) >>
  rename1 `MEM writer (added_insts sc sc')` >>
  mp_tac (Q.INST [`opening` |-> `opening`,`a` |-> `a`,`mids` |-> `mids`,
    `root` |-> `root`,`writer` |-> `writer`] restore_copy_cut_from_window) >>
  asm_simp_tac bool_ss [] >> impl_tac >- (
  rpt strip_tac >>
  `MEM i (fn_insts fn)` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`extend_restore_ok fn.fn_blocks opening a mids closing r`,
        `MEM i (inl_restore_interior opening a mids closing r)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `opening = closing` >> simp[extendRestoreGeometryTheory.inl_restore_interior_def,
       fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
       extend_restore_ok_def, LET_THM, MEM_APPEND, MEM_FLAT, MEM_MAP, EVERY_MEM] >>
     metis_tac[rich_listTheory.MEM_TAKE, rich_listTheory.MEM_DROP_IMP]) >>
  qpat_assum `!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts sc sc') ==> _`
    (drule_all_then strip_assume_tac) >> fs[] >> metis_tac[]) >> simp[]
QED

Theorem restore_typed_stage_child_window_cut:
  ^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc' /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  inl_restore_confined fn opening a mids closing r /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  fn_has_code sc sc' fn /\ peak_copy_step sc sc' /\
  v IN ^child_outputs sc sc' /\ v IN pointer_derived_vars fn {root} DELETE root ==>
  ^restore_copy_cut fn closing r v sc sc'
Proof
  strip_tac >> mp_tac restore_stage_child_label_scope >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac restore_stage_child_other_targets >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac restore_typed_child_cut_from_fence >> asm_rewrite_tac[] >>
  impl_tac >- (conj_tac >- (Cases_on `added_labels sc sc'` >> fs[] >> metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  qpat_assum `^restore_extend_window_cut fn opening a mids closing r st st'`
    (strip_assume_tac o BETA_RULE) >>
  qpat_assum `added_insts st st' = _` (fn th => fs[th,MEM_APPEND]) >> metis_tac[]) >> simp[]
QED

Triviality restore_widened_loop_layout:
  begin_slot_loop tag count_op st = (slot_loop,body_st) /\
  emit_op MUL [Var (FST slot_loop);Lit (n2w ssize)] body_st = (soff,a) /\
  emit_op MUL [Var (FST slot_loop);Lit (n2w dsize)] a = (doff,b) /\
  emit_op ADD [src;soff] b = (sp,c) /\ emit_op ADD [dst;doff] c = (dp,child) /\
  end_slot_loop slot_loop after = ((),out) ==>
  ?header body_label exit.
    child = typed_array_loop_start st header body_label exit count_op dst src dsize ssize /\
    out = typed_array_loop_finish (compiler_var_name st.cs_next_var 0) header exit after /\
    sp = Var (compiler_var_name st.cs_next_var 5) /\
    dp = Var (compiler_var_name st.cs_next_var 6)
Proof
  simp[begin_slot_loop_def, emit_op_def, emit_inst_def, fresh_var_def, fresh_id_def,
    fresh_label_def, new_block_def, emit_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def] >> strip_tac >> gvs[] >>
  gvs[end_slot_loop_def, emit_op_def, emit_inst_def, fresh_var_def, fresh_id_def,
    new_block_def, emit_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  simp[typedArrayLoopCodeTheory.typed_array_loop_start_def, typedArrayLoopCodeTheory.typed_array_loop_finish_def,
    typedArrayLoopCodeTheory.typed_array_loop_entry_def, typedArrayLoopCodeTheory.typed_array_loop_header_def,
    typedArrayLoopCodeTheory.typed_array_loop_addresses_def, typedArrayLoopCodeTheory.typed_array_loop_counter_def,
    abiStaticLoopCodeTheory.compiler_var_name_def,
    compile_state_component_equality, GSYM APPEND_ASSOC] >>
  metis_tac[]
QED

Triviality restore_extend_aligned_interior:
  all = pre ++ [opener] ++ inside ++ [closer] ++ post /\
  all = code_pre ++ [code_open] ++ code_inside ++ [code_close] /\
  opener.inst_opcode = DALLOCA /\ closer.inst_opcode = SETFMP /\
  code_open.inst_opcode = DALLOCA /\ code_close.inst_opcode = SETFMP /\
  EVERY (\i. i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP)
    (code_pre ++ code_inside) ==>
  opener = code_open /\ closer = code_close /\ inside = code_inside
Proof
  strip_tac >> RULE_ASSUM_TAC (REWRITE_RULE [GSYM APPEND_ASSOC,APPEND]) >>
  `!opc. (opc = DALLOCA \/ opc = SETFMP) ==>
    FILTER (\i. i.inst_opcode = opc) code_pre = [] /\
    FILTER (\i. i.inst_opcode = opc) code_inside = []` by
    (fs[FILTER_EQ_NIL,EVERY_MEM,MEM_APPEND] >> metis_tac[]) >>
  `FILTER (\i. i.inst_opcode = DALLOCA) all = [code_open] /\
    FILTER (\i. i.inst_opcode = SETFMP) all = [code_close]` by
    (qpat_assum `all = code_pre ++ _` SUBST1_TAC >>
     simp[FILTER_APPEND_DISTRIB]) >>
  `MEM opener all /\ MEM closer all` by
    (qpat_assum `all = pre ++ _` SUBST1_TAC >> simp[MEM_APPEND]) >>
  `MEM opener (FILTER (\i. i.inst_opcode = DALLOCA) all) /\
    MEM closer (FILTER (\i. i.inst_opcode = SETFMP) all)` by
    asm_simp_tac bool_ss [MEM_FILTER] >>
  `opener = code_open /\ closer = code_close` by
    (conj_tac
     >- (qpat_assum `FILTER (\i. i.inst_opcode = DALLOCA) all = _` (fn eq =>
          qpat_assum `MEM opener (FILTER _ _)` (ACCEPT_TAC o REWRITE_RULE [eq,MEM])))
     >> qpat_assum `FILTER (\i. i.inst_opcode = SETFMP) all = _` (fn eq =>
          qpat_assum `MEM closer (FILTER _ _)` (ACCEPT_TAC o REWRITE_RULE [eq,MEM]))) >>
  `SPLITP (\i. i.inst_opcode = DALLOCA) all = (pre,opener::(inside ++ closer::post)) /\
    SPLITP (\i. i.inst_opcode = DALLOCA) all = (code_pre,code_open::(code_inside ++ [code_close]))` by
    (conj_tac
     >- (qpat_assum `all = pre ++ _` (fn th => SUBST1_TAC th >>
           irule peak_split_unique_opcode >> rewrite_tac[GSYM th]) >> simp[])
     >> qpat_assum `all = code_pre ++ _` (fn th => SUBST1_TAC th >>
          irule peak_split_unique_opcode >> rewrite_tac[GSYM th]) >> simp[]) >>
  `inside ++ closer::post = code_inside ++ [closer]` by metis_tac[pairTheory.PAIR_EQ,CONS_11] >>
  `LENGTH inside + LENGTH post = LENGTH code_inside` by
    (pop_assum (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[] >> decide_tac) >>
  `~MEM closer code_inside` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `LENGTH inside = LENGTH code_inside` by
    (spose_not_then assume_tac >>
     `LENGTH inside < LENGTH code_inside` by decide_tac >>
     qpat_assum `inside ++ (closer::post) = _`
       (mp_tac o AP_TERM ``EL (LENGTH (inside:instruction list)) : instruction list -> instruction``) >>
     simp[EL_APPEND_EQN] >> metis_tac[EL_MEM]) >>
  asm_rewrite_tac[] >>
  `TAKE (LENGTH inside) (inside ++ closer::post) = inside` by
    rewrite_tac[rich_listTheory.TAKE_LENGTH_APPEND] >>
  `TAKE (LENGTH inside) (code_inside ++ [closer]) = code_inside` by
    (asm_rewrite_tac[] >> rewrite_tac[rich_listTheory.TAKE_LENGTH_APPEND]) >>
  metis_tac[]
QED

Triviality restore_extend_alignment:
  compile_alloc_dynamic bytes_op before_alloc = (scratch,after_alloc) /\
  peak_copy_step st before_alloc /\ peak_copy_step after_alloc before_restore /\
  emit_void SETFMP [scratch] before_restore = ((),st') /\
  added_insts st st' = added_insts st before_alloc ++
    [mk_inst before_alloc.cs_next_id DALLOCA [bytes_op]
      [STRING #"%" (toString before_alloc.cs_next_var)]] ++
    added_insts after_alloc before_restore ++
    [mk_inst before_restore.cs_next_id SETFMP [scratch] []] /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] ==>
  scratch = Var root /\
  inl_restore_interior opening a mids closing r = added_insts after_alloc before_restore /\
  EL r closing.bb_instructions = mk_inst before_restore.cs_next_id SETFMP [scratch] []
Proof
  BETA_TAC >> strip_tac >>
  `(EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP` by fs[extend_restore_ok_def,LET_THM] >>
  `EVERY (\i. i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP)
      (added_insts st before_alloc ++ added_insts after_alloc before_restore)` by
    fs[peak_copy_step_def,EVERY_MEM,MEM_APPEND] >>
  `inl_restore_interior opening a mids closing r = added_insts after_alloc before_restore /\
    EL r closing.bb_instructions = mk_inst before_restore.cs_next_id SETFMP [scratch] [] /\
    (EL a opening.bb_instructions).inst_outputs = [STRING #"%" (toString before_alloc.cs_next_var)]` by
    (rename1 `added_insts st st' = pre ++ [_] ++ inl_restore_interior _ _ _ _ _ ++ [_] ++ post` >>
     mp_tac (Q.INST [`all` |-> `added_insts st st'`,`pre` |-> `pre`,`post` |-> `post`,
       `opener` |-> `EL a opening.bb_instructions`,
       `inside` |-> `inl_restore_interior opening a mids closing r`,
       `closer` |-> `EL r closing.bb_instructions`,
       `code_pre` |-> `added_insts st before_alloc`,
       `code_open` |-> `mk_inst before_alloc.cs_next_id DALLOCA [bytes_op]
          [STRING #"%" (toString before_alloc.cs_next_var)]`,
       `code_inside` |-> `added_insts after_alloc before_restore`,
       `code_close` |-> `mk_inst before_restore.cs_next_id SETFMP [scratch] []`]
       restore_extend_aligned_interior) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,simp[mk_inst_def]]) >>
     strip_tac >> fs[mk_inst_def]) >>
  `scratch = Var root` by
    (qpat_assum `compile_alloc_dynamic _ _ = _`
      (mp_tac o MATCH_MP placeMemoryCodeLayoutTheory.emit_op_next_var o REWRITE_RULE [compile_alloc_dynamic_def]) >>
     fs[stringTheory.STRCAT]) >>
  asm_rewrite_tac[]
QED

Triviality restore_extend_interior_cut:
  compile_alloc_dynamic bytes_op before_alloc = (scratch,after_alloc) /\
  peak_copy_step st before_alloc /\ peak_copy_step after_alloc before_restore /\
  emit_void SETFMP [scratch] before_restore = ((),st') /\
  added_insts st st' = added_insts st before_alloc ++
    [mk_inst before_alloc.cs_next_id DALLOCA [bytes_op]
      [STRING #"%" (toString before_alloc.cs_next_var)]] ++
    added_insts after_alloc before_restore ++
    [mk_inst before_restore.cs_next_id SETFMP [scratch] []] /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  v IN pointer_derived_vars fn {root} DELETE root ==>
  scratch = Var root /\ ^restore_copy_cut fn closing r v after_alloc before_restore
Proof
  strip_tac >> drule_all_then strip_assume_tac restore_extend_alignment >> RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `cs_extends st after_alloc /\ cs_extends after_alloc before_restore /\
    cs_extends before_restore st'` by
    (qpat_assum `compile_alloc_dynamic _ _ = _`
       (assume_tac o CONJUNCT1 o BETA_RULE o MATCH_MP stage_range_op o
        REWRITE_RULE [compile_alloc_dynamic_def]) >>
     qpat_assum `emit_void SETFMP _ _ = _`
       (assume_tac o CONJUNCT1 o BETA_RULE o MATCH_MP stage_range_void) >>
     fs[peak_copy_step_def,peak_emit_step_def] >>
     irule cs_extends_trans >> metis_tac[]) >>
  `added_labels before_restore st' = [] /\ st'.cs_current_insts <> []` by
    (qpat_assum `emit_void SETFMP _ _ = _` mp_tac >>
     simp[NoAsms,emit_void_eq] >> strip_tac >> gvs[added_labels_def,all_blocks_def]) >>
  `cs_extends after_alloc st'` by metis_tac[cs_extends_trans] >>
  `fn_has_code after_alloc before_restore fn /\ fn_has_code after_alloc st' fn` by
    metis_tac[fn_has_code_mid,cs_extends_trans,cs_extends_refl] >>
  `added_insts after_alloc st' = added_insts after_alloc before_restore ++ [EL r closing.bb_instructions]` by
    (qpat_assum `emit_void SETFMP _ _ = _` (strip_assume_tac o MATCH_MP added_insts_emit_void) >>
     drule_all_then assume_tac added_insts_append >> fs[]) >>
  drule_all_then strip_assume_tac restore_derived_writer_in_window >>
  rename1 `MEM v writer.inst_outputs` >>
  mp_tac (BETA_RULE (Q.INST [`sc` |-> `after_alloc`,`sc'` |-> `before_restore`,
    `writer` |-> `writer`] restore_copy_cut_from_window)) >>
  impl_tac >- (asm_rewrite_tac[] >>
    mp_tac (Q.INST [`sc` |-> `after_alloc`,`end_st` |-> `st'`]
      restore_window_suffix_labels) >>
    asm_rewrite_tac[MEM_APPEND,MEM] >>
    `added_labels after_alloc st' = added_labels after_alloc before_restore` by
      (qpat_assum `cs_extends after_alloc before_restore` (fn left =>
         qpat_assum `cs_extends before_restore st'` (fn right =>
           mp_tac (MATCH_MP peak_added_labels_append (CONJ left right)))) >>
       simp[]) >>
    fs[] >> Cases_on `added_labels after_alloc before_restore` >> fs[] >>
    metis_tac[]) >> simp[]
QED

Triviality restore_extend_void_prefix:
  emit_void opc ops st = ((),mid) /\ ~is_terminator opc /\
  (!x. MEM (Var x) ops ==> not_fresh_at st x) /\ cs_extends mid st' /\
  ^restore_copy_cut fn closing r v st st' ==>
  ^restore_copy_cut fn closing r v mid st'
Proof
  BETA_TAC >> strip_tac >> drule_then strip_assume_tac added_insts_emit_void >>
  `cs_extends st mid` by fs[ci_mono_def] >>
  `added_labels st mid = [] /\ mid.cs_next_var = st.cs_next_var` by
    (qpat_assum `emit_void _ _ _ = _` mp_tac >> simp[NoAsms,emit_void_eq] >>
     strip_tac >> gvs[added_labels_def,all_blocks_def]) >>
  `extend_window_targets (mk_inst st.cs_next_id opc ops []) = []` by
    (irule inl_restore_nonterm_targets >> simp[mk_inst_def]) >>
  mp_tac (BETA_RULE (Q.INST [`prefix` |-> `mid`] restore_copy_cut_drop_plain_prefix)) >>
  `~not_fresh_at mid v` by fs[not_fresh_at_def] >>
  `~MEM (Var v) ops` by metis_tac[] >>
  impl_tac >- (asm_simp_tac bool_ss [MEM] >> rpt strip_tac >> gvs[mk_inst_def] >> metis_tac[]) >> simp[]
QED

fun restore_extend_prefix_tac end_q before_q after_q =
  qpat_assum ([QUOTE "emit_op _ _ "] @ before_q @ [QUOTE " = (_,"] @ after_q @ [QUOTE ")"])
    (fn th =>
      let val (opc,ops) = (rand (rator (rator (lhs (concl th)))), rand (rator (lhs (concl th))))
      in mp_tac (BETA_RULE (INST [``opc:opcode`` |-> opc,``ops:operand list`` |-> ops,
        ``st:compile_state`` |-> rand (lhs (concl th)),``mid:compile_state`` |-> rand (rhs (concl th)),
        ``op:operand`` |-> rand (rator (rhs (concl th))),
        ``st':compile_state`` |-> Term ([QUOTE "("] @ end_q @ [QUOTE " : compile_state)"])] restore_slot_prefix_emit)) end) >>
  impl_tac >- (asm_simp_tac (srw_ss ()) [is_terminator_def] >> metis_tac[not_fresh_at_mono,arithmeticTheory.LESS_EQ_TRANS]) >>
  disch_then strip_assume_tac >>
  Cases_on ([QUOTE "not_fresh_at "] @ after_q @ [QUOTE " v"]) >- metis_tac[] >>
  fs[];

Triviality restore_extend_stage_separate:
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  fn_has_code st st' fn /\ unwrap_value ce vv st = (src,sa) /\
  stage_extend_source ce src sty elem sa = (Var root,sf) /\
  shape_state st /\ cenv_shape_mode_ok (K T) F st ce /\
  value_shape_ok (not_fresh_at st) st vv /\ plain_operand (not_fresh_at st) st dst /\
  root <> v /\ peak_copy_step st before_alloc /\
  compile_alloc_dynamic bytes_op before_alloc = (Var root,after_alloc) /\
  peak_copy_step after_alloc sf /\ peak_copy_step sf before_restore /\
  emit_void SETFMP [Var root] before_restore = ((),st') /\
  ^restore_copy_cut fn closing r v after_alloc before_restore ==>
  (not_fresh_at sf v /\ ^restore_copy_cut fn closing r v after_alloc sf) \/
  (~not_fresh_at sf v /\ ^restore_copy_cut fn closing r v sf before_restore)
Proof
  strip_tac >>
  `shape_state sa /\ plain_operand (K T) sa src /\
    shape_mode_extends (K T) F F compiler_label st sa` by
    (qspecl_then [`ce`,`vv`,`F`] mp_tac
        (Q.INST [`static` |-> `F`,`VP` |-> `K T`] loweringShapePropsTheory.unwrap_value_shape_mode) >>
     simp_tac bool_ss [shape_mode_step_def] >> disch_then (qspecl_then [`st`,`src`,`sa`] mp_tac) >>
     `value_shape_ok (K T) st vv` by
       (qpat_assum `value_shape_ok (not_fresh_at st) st vv` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `vv` >> simp[loweringShapePropsTheory.value_shape_ok_def, plain_operand_def, EVERY_MEM] >> metis_tac[]) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted]) >>
  `shape_state sf /\ plain_operand (K T) sf (Var root) /\
    shape_mode_extends (K T) F F compiler_label sa sf` by
    (mp_tac (Q.SPECL [`sa`,`Var root`,`sf`] (SIMP_RULE bool_ss [shape_mode_step_def]
       (Q.INST [`cenv` |-> `ce`,`src_ty` |-> `sty`,`elem_ty` |-> `elem`,
         `VP` |-> `K T`,`internal` |-> `F`] loweringShapePropsTheory.stage_extend_source_ready_shape))) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted]) >>
  mp_tac (Q.INST [`st` |-> `after_alloc`,`st'` |-> `before_restore`,`mid` |-> `sf`]
    restore_copy_cut_split_steps) >> asm_rewrite_tac[] >> strip_tac >>
  Cases_on `not_fresh_at sf v` >> asm_rewrite_tac[]
  >- (qabbrev_tac `P = \x:string. x <> v` >>
      `shape_mode_extends (K T) F F compiler_label st sf` by metis_tac[shape_extends_trans_mode] >>
      `~not_fresh_at after_alloc v` by
        (qpat_assum `^restore_copy_cut fn closing r v after_alloc before_restore`
           (strip_assume_tac o BETA_RULE) >> asm_rewrite_tac[]) >>
      `st.cs_next_var <= after_alloc.cs_next_var` by
        (qpat_assum `compile_alloc_dynamic _ _ = _`
          (strip_assume_tac o MATCH_MP added_insts_emit_op o REWRITE_RULE [compile_alloc_dynamic_def]) >>
         fs[peak_copy_step_def,ci_mono_def] >> decide_tac) >>
      `plain_operand (K T) st dst /\ (!x. not_fresh_at st x ==> P x)` by
        (Cases_on `dst` >> fs[plain_operand_def,Abbr `P`] >> metis_tac[not_fresh_at_mono]) >>
      drule_all_then strip_assume_tac stage_scoped_inputs >>
      `plain_operand P sf (Var root) /\ shape_fresh_names P sf` by
        fs[Abbr `P`,plain_operand_def,shape_fresh_names_def] >>
      drule_all_then strip_assume_tac peak_extend_finisher_names >>
      first_x_assum irule >>
      `cs_extends sf before_restore /\ cs_extends before_restore st'` by
        (qpat_assum `emit_void SETFMP _ _ = _` (strip_assume_tac o MATCH_MP added_insts_emit_void) >>
         fs[peak_copy_step_def,peak_emit_step_def,ci_mono_def]) >>
      stage_suffix_split `sf` `before_restore` `st'` >>
      fs[EVERY_MEM,MEM_APPEND,shape_inst_names_def,Abbr `P`] >> metis_tac[]) >>
  first_x_assum irule >>
  fs[shape_state_def,shape_base_state_def,added_insts_def] >>
  metis_tac[rich_listTheory.MEM_DROP_IMP]
QED

Triviality restore_extend_stage_positions:
  stage_extend_source ce src sty elem sa = (scratch,sf) /\
  fn_has_code sa sf fn /\
  emit_op MLOAD [src] sa = (len,read_len) /\
  emit_op MUL [len;Lit (n2w (type_memory_bytes ce elem))] read_len = (payload,scaled) /\
  emit_op ADD [Lit 32w;payload] scaled = (bytes_op,before_alloc) /\
  compile_alloc_dynamic bytes_op before_alloc = (scratch,after_alloc) /\
  (sty = elem ==> compile_copy_memory_dynamic scratch src bytes_op after_alloc = ((),sf)) /\
  (!x. MEM (Var x) [src;scratch] ==> not_fresh_at after_alloc x) /\
  compile_state_ok sf /\ MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v after_alloc sf ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  strip_tac >>
  Cases_on `sty = elem`
  >- (qpat_assum `^restore_copy_cut fn closing r v after_alloc sf` (strip_assume_tac o BETA_RULE) >>
      gvs[compile_copy_memory_dynamic_def,emit_void_eq,not_fresh_at_def]) >>
  drule_all_then strip_assume_tac extend_stage_widened_cuts >>
  map_every (fn q => qpat_x_assum q mp_tac >>
    asm_rewrite_tac[pairTheory.PAIR_EQ] >>
    disch_then (map_every (SUBST_ALL_TAC o SYM) o CONJUNCTS))
    [`emit_op MLOAD [src] sa = (_,after_load)`,`emit_op MUL _ after_load = (_,after_mul)`,
     `emit_op ADD _ after_mul = (_,before_alloc')`,`compile_alloc_dynamic _ _ = (_,after_alloc')`] >>
  drule_all_then strip_assume_tac restore_widened_loop_layout >>
  `ci_mono before_loop sf` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`begin_slot_loop _ _ before_loop = _`,`emit_op MUL _ loop_body = _`,
        `emit_op MUL _ after_src_off = _`,`emit_op ADD _ after_dst_off = _`,
        `emit_op ADD _ after_src_elem = _`,`compile_store_memory_typed _ _ _ _ _ _ = _`,
        `end_slot_loop _ _ = _`] >> POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     metis_tac[ci_mono_trans,ci_mono_emit_op,stmtLoweringMonoTheory.ci_mono_slot_loops,
       cj 1 ci_mono_typed_memory_family,pairTheory.SND]) >>
  `cs_extends before_loop sf /\ cs_extends after_src_base sf /\
    cs_extends after_store sf /\ cs_extends after_read sf /\
    after_read.cs_next_var <= before_loop.cs_next_var /\ after_alloc.cs_next_var <= after_store.cs_next_var` by
    metis_tac[ci_mono_def,cs_extends_trans,arithmeticTheory.LESS_EQ_TRANS] >>
  drule_then assume_tac externalEntryShapeTheory.compile_state_ok_all_blocks_distinct >>
  RULE_ASSUM_TAC BETA_RULE >>
  restore_extend_prefix_tac `sf` `after_alloc` `after_read` >>
  mp_tac (BETA_RULE (Q.INST [`opc` |-> `MSTORE`,`st` |-> `after_read`,`st'` |-> `sf`,
    `ops` |-> `[scratch;loop_count]`,`mid` |-> `after_store`] restore_extend_void_prefix)) >>
  impl_tac >- (asm_simp_tac (srw_ss ()) [is_terminator_def] >> metis_tac[not_fresh_at_mono,ci_mono_def]) >>
  strip_tac >>
  restore_extend_prefix_tac `sf` `after_store` `after_src_base` >>
  restore_extend_prefix_tac `sf` `after_src_base` `before_loop` >>
  mp_tac (BETA_RULE (Q.INST [`start` |-> `before_loop`,`out_st` |-> `sf`,`child` |-> `before_copy`,
    `after` |-> `after_copy`,`len_op` |-> `loop_count`,`src` |-> `src_data`,`dst` |-> `dst_data`,
    `dsize` |-> `type_memory_bytes ce elem`,`ssize` |-> `type_memory_bytes ce sty`,
    `cenv` |-> `ce`,`src_ty` |-> `sty`] restore_typed_array_positions)) >>
  RULE_ASSUM_TAC BETA_RULE >>
  impl_tac >- (asm_simp_tac bool_ss [] >>
    conj_tac >- MATCH_ACCEPT_TAC (BETA_RULE (SPEC_ALL (cj 1 restore_typed_positions_family))) >>
    fs[MEM,ci_mono_def] >> rpt strip_tac >> gvs[] >>
    metis_tac[not_fresh_at_mono,arithmeticTheory.LESS_EQ_TRANS]) >>
  simp[]
QED

Triviality restore_extend_setfmp_input:
  emit_void SETFMP [op] st = ((),out) /\ emit_void SETFMP [op] other = ((),out) ==> st = other
Proof
  simp[emit_void_eq,compile_state_component_equality] >> strip_tac >>
  `st.cs_next_id = other.cs_next_id` by decide_tac >> metis_tac[APPEND_11]
QED

Theorem restore_extend_word_copy_counter:
  compile_word_copy_loop_base src dst cnt LocMemory LocCode ctor imm st = (out,st') /\
  v = STRING #"%" (toString st.cs_next_var) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
  ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends st st'` by
    metis_tac[ci_mono_def,ci_mono_word_copy,pairTheory.SND] >>
  drule_all_then strip_assume_tac fn_has_code_start >>
  `?tail. st'.cs_blocks = tail ++ st.cs_blocks /\ tail <> [] /\
    (LAST tail).bb_instructions = st.cs_current_insts ++
      [mk_inst st.cs_next_id ASSIGN [Lit 0w] [v];
       mk_inst (st.cs_next_id + 1) JMP [Label (fresh_label_output "wcopy_cond" st.cs_next_label)] []]` by
    (qpat_assum `compile_word_copy_loop_base _ _ _ _ _ _ _ _ = _` mp_tac >>
     Cases_on `ctor` >> Cases_on `imm` >>
     simp[NoAsms,compile_word_copy_loop_base_def,word_scale_def,compile_ptr_load_def,compile_ptr_store_def,
          compile_imm_store_word_def,emit_op_def,emit_inst_def,emit_void_def,
          fresh_label_def,fresh_var_def,fresh_id_def,comp_bind_def,comp_ignore_bind_def,
          comp_return_def,emit_def,new_block_def,stringTheory.STRCAT] >>
     strip_tac >> gvs[] >> metis_tac[listTheory.LAST_DEF]) >>
  `bb.bb_instructions = (LAST tail).bb_instructions` by
    (`emitted_blocks st st' = tail` by metis_tac[emitted_blocks_append] >>
     fs[fn_has_code_def] >>
     `MEM (LAST tail) tail` by metis_tac[rich_listTheory.MEM_LAST_NOT_NIL] >>
     `(LAST tail).bb_label = st.cs_current_bb` by
       (qpat_x_assum `cs_extends st st'` (strip_assume_tac o REWRITE_RULE [cs_extends_def]) >>
        gvs[]) >>
     qpat_assum `!b. MEM b tail ==> _` (qspec_then `LAST tail` mp_tac) >> simp[] >> metis_tac[optionTheory.SOME_11]) >>
  mp_tac (BETA_RULE (Q.INST [`writer` |-> `mk_inst st.cs_next_id ASSIGN [Lit 0w] [v]`]
    restore_copy_first_writer_positions)) >>
  impl_tac >- (asm_simp_tac bool_ss [] >>
    rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,simp[get_instruction_def,EL_APPEND_EQN,mk_inst_def,extend_window_targets_def]]) >> simp[]
QED

Triviality restore_extend_staging_or_finisher:
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  shape_state st /\ cenv_shape_mode_ok (K T) F st ce /\
  value_shape_ok (not_fresh_at st) st vv /\ plain_operand (not_fresh_at st) st dst /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  v IN pointer_derived_vars fn {root} DELETE root ==>
  ^restore_live_positions fn closing r v \/
  ?src sa sf before_restore.
    unwrap_value ce vv st = (src,sa) /\
    stage_extend_source ce src sty elem sa = (Var root,sf) /\
    emit_void SETFMP [Var root] before_restore = ((),st') /\
    compile_state_ok sf /\ compile_state_ok before_restore /\
    (!x. MEM (Var x) [dst;Var root] ==> not_fresh_at sf x) /\
    (!x. ce.ce_imm_alloca = SOME (Var x) ==> not_fresh_at sf x) /\
    ^restore_copy_cut fn closing r v sf before_restore
Proof
  strip_tac >> drule_all_then assume_tac restore_extend_confined_by_names >>
  qpat_assum `^restore_extend_window_cut fn opening a mids closing r st st'`
    (strip_assume_tac o BETA_RULE) >>
  drule_all_then strip_assume_tac extend_array_code_cuts >>
  rename1 `stage_extend_source ce src sty elem sa = (scratch,sf)` >>
  drule_all_then strip_assume_tac peak_extend_closed_slices >>
  `peak_copy_step after_alloc before_restore` by metis_tac[peak_copy_step_compose] >>
  drule_all_then strip_assume_tac restore_extend_interior_cut >>
  qpat_x_assum `scratch = Var root` SUBST_ALL_TAC >>
  `root <> v` by fs[IN_DELETE] >>
  drule_all_then strip_assume_tac restore_extend_stage_separate
  >- (disj1_tac >> irule restore_live_positions_from_redefinition >>
      `compile_state_ok sf` by fs[peak_copy_step_def,peak_emit_step_def] >>
      `MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions` by fs[extend_restore_ok_def,LET_THM] >>
      mp_tac (Q.INST [`ce` |-> `ce`,`scratch` |-> `Var root`] restore_extend_stage_positions) >>
      impl_tac >- (asm_simp_tac bool_ss [MEM] >> metis_tac[MEM]) >> simp[]) >>
  disj2_tac >> qexistsl_tac [`src`,`sa`,`sf`,`before_restore`] >>
  `st.cs_next_var <= sf.cs_next_var` by
    (qpat_assum `compile_alloc_dynamic _ _ = _`
      (strip_assume_tac o MATCH_MP added_insts_emit_op o REWRITE_RULE [compile_alloc_dynamic_def]) >>
     fs[peak_copy_step_def,ci_mono_def] >> decide_tac) >>
  `after_alloc.cs_next_var <= sf.cs_next_var /\ compile_state_ok sf /\ compile_state_ok before_restore` by
    fs[peak_copy_step_def,peak_emit_step_def] >>
  asm_rewrite_tac[] >> fs[MEM,plain_operand_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[not_fresh_at_mono,venomStateTheory.operand_11]
QED

val restore_extend_transfer = ``
  \ce loc elem src dst len st out.
    (case loc of
       LocStorage => compile_copy_elements_to_slots ce src dst elem len F
     | LocTransient => compile_copy_elements_to_slots ce src dst elem len T
     | LocMemory => do bytes <- emit_op MUL [len;Lit (n2w (elem_size_in_location ce loc elem))];
                       compile_copy_memory_dynamic dst src bytes od
     | LocCode => do words <- emit_op MUL [len;Lit (n2w (elem_size_in_location ce loc elem DIV 32))];
                     compile_word_copy_loop_base src dst words LocMemory LocCode ce.ce_is_ctor ce.ce_imm_alloca;
                     comp_return () od
     | LocCalldata => emit_void INVALID []) st = ((),out)
``;

Triviality restore_extend_transfer_mono:
  ^restore_extend_transfer ce loc elem src dst len st out ==> ci_mono st out
Proof
  Cases_on `loc` >> simp[comp_bind_def,comp_ignore_bind_def,comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  metis_tac[ci_mono_trans,ci_mono_emit_op,ci_mono_emit_void,ci_mono_word_copy,
    ci_mono_compile_copy_memory_dynamic,cj 3 stmtLoweringMonoTheory.ci_mono_compile_store_slots,pairTheory.SND]
QED

Triviality restore_extend_load_prefix:
  compile_ptr_load ctor imm loc dst st = (len,loaded) /\ ci_mono loaded st' /\
  (!x. dst = Var x \/ imm = SOME (Var x) ==> not_fresh_at st x) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v} \/
  ((!x. len = Var x ==> not_fresh_at loaded x) /\ ^restore_copy_cut fn closing r v loaded st')
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp_tac bool_ss [compile_ptr_load_def,compile_imm_load_word_def,COND_CLAUSES,
    optionTheory.option_case_def]
  >~ [`comp_bind (emit_op ADD _) _ st = _`]
  >- (simp_tac bool_ss [comp_bind_def] >> strip_tac >> Cases_on `emit_op ADD [dst;x] st` >> fs[] >>
      RULE_ASSUM_TAC BETA_RULE >> rename1 `emit_op ADD _ st = (addr,mid)` >>
      `ci_mono st mid /\ ci_mono mid loaded` by metis_tac[ci_mono_emit_op,pairTheory.SND] >>
      `cs_extends mid st' /\ st.cs_next_var <= mid.cs_next_var /\ cs_extends loaded st'` by
        metis_tac[ci_mono_def,cs_extends_trans] >>
      restore_extend_prefix_tac `st'` `st` `mid` >>
      restore_extend_prefix_tac `st'` `mid` `loaded` >> disj2_tac >> metis_tac[]) >>
  strip_tac >> RULE_ASSUM_TAC BETA_RULE >> fs[ci_mono_def] >>
  restore_extend_prefix_tac `st'` `st` `loaded` >> disj2_tac >> metis_tac[]
QED

Triviality restore_extend_emit_state_ok:
  (compile_state_ok st /\ emit_op opc ops st = (out,st') ==> compile_state_ok st') /\
  (compile_state_ok st /\ emit_void opc ops st = ((),st') ==> compile_state_ok st')
Proof
  simp[emit_op_eq,emit_void_eq] >> rpt strip_tac >> gvs[compile_state_ok_def,bound_labels_def]
QED

Triviality restore_extend_finisher_prefix:
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  fn_has_code st st' fn /\ unwrap_value ce vv st = (src,sa) /\
  stage_extend_source ce src sty elem sa = (scratch,sf) /\
  emit_void SETFMP [scratch] before_restore = ((),st') /\
  compile_state_ok sf /\ compile_state_ok before_restore /\
  (!x. MEM (Var x) [dst;scratch] \/ ce.ce_imm_alloca = SOME (Var x) ==> not_fresh_at sf x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v sf before_restore ==>
  inl_restore_redefined_before_use fn closing r {v} \/
  ?src_data dst_start src_len sum_op copy_start copy_end.
    ci_mono st copy_start /\ compile_state_ok copy_start /\
    ^restore_extend_transfer ce loc elem src_data dst_start src_len copy_start copy_end /\
    compile_ptr_store ce.ce_is_ctor ce.ce_imm_alloca loc dst sum_op copy_end = ((),before_restore) /\
    (!x. MEM (Var x) [src_data;dst_start;src_len;dst;sum_op] \/
         ce.ce_imm_alloca = SOME (Var x) ==> not_fresh_at copy_start x) /\
    ^restore_copy_cut fn closing r v copy_start before_restore
Proof
  strip_tac >> drule_all_then strip_assume_tac extend_array_code_cuts >>
  map_every (fn q => qpat_x_assum q mp_tac >> asm_rewrite_tac[pairTheory.PAIR_EQ] >>
    disch_then (map_every (SUBST_ALL_TAC o SYM) o CONJUNCTS))
    [`unwrap_value ce vv st = (_,after_unwrap)`,`stage_extend_source ce src sty elem sa = (_,after_stage)`] >>
  `after_store = before_restore` by metis_tac[restore_extend_setfmp_input] >>
  qpat_x_assum `after_store = before_restore` SUBST_ALL_TAC >>
  `compile_state_ok after_dst_len` by
    (qpat_assum `compile_ptr_load _ _ _ _ sf = _` mp_tac >>
     qpat_assum `compile_state_ok sf` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `loc` >> Cases_on `ce.ce_is_ctor` >> Cases_on `ce.ce_imm_alloca` >>
     simp[compile_ptr_load_def,compile_imm_load_word_def,comp_bind_def,
          emit_op_eq,compile_state_ok_def,bound_labels_def] >> rpt strip_tac >> gvs[]) >>
  map_every (fn (q,rule) => qpat_assum q (fn th =>
    qpat_assum [ANTIQUOTE (mk_comb (``compile_state_ok``,rand (lhs (concl th))))]
      (assume_tac o MATCH_MP rule o C CONJ th)))
    [(`emit_op MLOAD _ after_dst_len = _`,cj 1 restore_extend_emit_state_ok),
     (`emit_op ADD _ after_src_len = _`,cj 1 restore_extend_emit_state_ok),
     (`emit_op LT _ after_add = _`,cj 1 restore_extend_emit_state_ok),
     (`emit_void ASSERT _ _ = _`,cj 2 restore_extend_emit_state_ok),
     (`emit_op ADD _ after_assert = _`,cj 1 restore_extend_emit_state_ok),
     (`emit_op ADD _ after_src_data = _`,cj 1 restore_extend_emit_state_ok),
     (`emit_op MUL _ after_dst_data = _`,cj 1 restore_extend_emit_state_ok),
     (`emit_op ADD _ after_mul = _`,cj 1 restore_extend_emit_state_ok)] >>
  qpat_assum `compile_state_ok before_restore`
    (assume_tac o MATCH_MP externalEntryShapeTheory.compile_state_ok_all_blocks_distinct) >>
  `ci_mono after_dst_start after_copy` by
    (mp_tac (BETA_RULE (Q.INST [`ce` |-> `ce`,`elem` |-> `elem`,`dst` |-> `dst_start`,
       `src` |-> `src_data`,`len` |-> `src_len`,`st` |-> `after_dst_start`,`out` |-> `after_copy`]
        restore_extend_transfer_mono)) >> asm_simp_tac bool_ss []) >>
  `ci_mono after_copy before_restore` by metis_tac[ci_mono_compile_ptr_store,pairTheory.SND] >>
  map_every (fn q => qpat_assum q (strip_assume_tac o MATCH_MP added_insts_emit_op))
    [`emit_op MLOAD _ after_dst_len = _`,`emit_op ADD _ after_src_len = _`,
     `emit_op LT _ after_add = _`,`emit_op ADD _ after_assert = _`,
     `emit_op ADD _ after_src_data = _`,`emit_op MUL _ after_dst_data = _`,
     `emit_op ADD _ after_mul = _`] >>
  qpat_assum `emit_void ASSERT _ _ = _` (strip_assume_tac o MATCH_MP added_insts_emit_void) >>
  `ci_mono st after_dst_len` by
    metis_tac[ci_mono_unwrap_value,stmtLoweringMonoTheory.ci_mono_stage_extend_source,
      ci_mono_compile_ptr_load,ci_mono_trans,pairTheory.SND] >>
  EVERY (map (fn (a,b) =>
    mp_tac (Q.INST [`a` |-> `st`,`b` |-> a,`c` |-> b] ci_mono_trans) >>
    impl_tac >- asm_rewrite_tac[] >> disch_tac)
    [(`after_dst_len`,`after_src_len`),(`after_src_len`,`after_add`),
     (`after_add`,`after_lt`),(`after_lt`,`after_assert`),(`after_assert`,`after_src_data`),
     (`after_src_data`,`after_dst_data`),(`after_dst_data`,`after_mul`),(`after_mul`,`after_dst_start`)]) >>
  EVERY (map (fn (a,b) =>
    mp_tac (Q.INST [`a` |-> a,`b` |-> b,`c` |-> `before_restore`] ci_mono_trans) >>
    impl_tac >- asm_rewrite_tac[] >> disch_tac)
    [(`after_dst_start`,`after_copy`),(`after_mul`,`after_dst_start`),(`after_dst_data`,`after_mul`),
     (`after_src_data`,`after_dst_data`),(`after_assert`,`after_src_data`),(`after_lt`,`after_assert`),
     (`after_add`,`after_lt`),(`after_src_len`,`after_add`),(`after_dst_len`,`after_src_len`)]) >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `sf`,`st'` |-> `before_restore`,`loaded` |-> `after_dst_len`,
    `ctor` |-> `ce.ce_is_ctor`,`imm` |-> `ce.ce_imm_alloca`,`len` |-> `dst_len`] restore_extend_load_prefix)) >>
  RULE_ASSUM_TAC BETA_RULE >>
  impl_tac >- (asm_simp_tac (srw_ss ()) [] >> metis_tac[MEM]) >>
  strip_tac >- metis_tac[] >>
  `ci_mono sf after_dst_len` by metis_tac[ci_mono_compile_ptr_load,pairTheory.SND] >>
  fs[ci_mono_def] >>
  restore_extend_prefix_tac `before_restore` `after_dst_len` `after_src_len` >>
  restore_extend_prefix_tac `before_restore` `after_src_len` `after_add` >>
  restore_extend_prefix_tac `before_restore` `after_add` `after_lt` >>
  mp_tac (BETA_RULE (Q.INST [`opc` |-> `ASSERT`,`ops` |-> `[fits]`,`st` |-> `after_lt`,
    `mid` |-> `after_assert`,`st'` |-> `before_restore`] restore_extend_void_prefix)) >>
  impl_tac >- (asm_simp_tac (srw_ss ()) [is_terminator_def] >> metis_tac[]) >> strip_tac >>
  restore_extend_prefix_tac `before_restore` `after_assert` `after_src_data` >>
  restore_extend_prefix_tac `before_restore` `after_src_data` `after_dst_data` >>
  restore_extend_prefix_tac `before_restore` `after_dst_data` `after_mul` >>
  restore_extend_prefix_tac `before_restore` `after_mul` `after_dst_start` >>
  disj2_tac >> qexistsl_tac [`src_data`,`dst_start`,`src_len`,`sum_op`,`after_dst_start`,`after_copy`] >>
  asm_simp_tac (srw_ss ()) [] >> rpt strip_tac >>
  metis_tac[not_fresh_at_mono,arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem restore_extend_positions_or_transfer_with_state:
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  shape_state st /\ cenv_shape_mode_ok (K T) F st ce /\
  value_shape_ok (not_fresh_at st) st vv /\ plain_operand (not_fresh_at st) st dst /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  v IN pointer_derived_vars fn {root} DELETE root ==>
  ^restore_live_positions fn closing r v \/
  ?src_data dst_start src_len sum_op copy_start copy_end before_restore.
    ^restore_extend_transfer ce loc elem src_data dst_start src_len copy_start copy_end /\
    compile_ptr_store ce.ce_is_ctor ce.ce_imm_alloca loc dst sum_op copy_end = ((),before_restore) /\
    emit_void SETFMP [Var root] before_restore = ((),st') /\
    ci_mono st copy_start /\ compile_state_ok copy_start /\ compile_state_ok before_restore /\
    (!x. MEM (Var x) [src_data;dst_start;src_len;dst;sum_op] \/
         ce.ce_imm_alloca = SOME (Var x) ==> not_fresh_at copy_start x) /\
    ^restore_copy_cut fn closing r v copy_start before_restore
Proof
  strip_tac >> drule_all_then strip_assume_tac restore_extend_staging_or_finisher
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `^restore_extend_window_cut fn opening a mids closing r st st'`
    (strip_assume_tac o BETA_RULE) >>
  `MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions` by fs[extend_restore_ok_def,LET_THM] >>
  mp_tac (Q.INST [`scratch` |-> `Var root`] restore_extend_finisher_prefix) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> metis_tac[]) >>
  strip_tac >- (disj1_tac >> irule restore_live_positions_from_redefinition >> simp[]) >>
  disj2_tac >>
  qexistsl_tac [`src_data`,`dst_start`,`src_len`,`sum_op`,`copy_start`,`copy_end`,`before_restore`] >>
  asm_simp_tac bool_ss [] >> first_assum ACCEPT_TAC
QED

Theorem restore_extend_positions_or_transfer:
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  shape_state st /\ cenv_shape_mode_ok (K T) F st ce /\
  value_shape_ok (not_fresh_at st) st vv /\ plain_operand (not_fresh_at st) st dst /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  v IN pointer_derived_vars fn {root} DELETE root ==>
  ^restore_live_positions fn closing r v \/
  ?src_data dst_start src_len sum_op copy_start copy_end before_restore.
    ^restore_extend_transfer ce loc elem src_data dst_start src_len copy_start copy_end /\
    compile_ptr_store ce.ce_is_ctor ce.ce_imm_alloca loc dst sum_op copy_end = ((),before_restore) /\
    emit_void SETFMP [Var root] before_restore = ((),st') /\
    compile_state_ok before_restore /\
    (!x. MEM (Var x) [src_data;dst_start;src_len;dst;sum_op] \/
         ce.ce_imm_alloca = SOME (Var x) ==> not_fresh_at copy_start x) /\
    ^restore_copy_cut fn closing r v copy_start before_restore
Proof
  strip_tac >> drule_all_then strip_assume_tac restore_extend_positions_or_transfer_with_state >>
  asm_simp_tac bool_ss [] >> disj2_tac >>
  qexistsl_tac [`src_data`,`dst_start`,`src_len`,`sum_op`,`copy_start`,`copy_end`,`before_restore`] >>
  RULE_ASSUM_TAC BETA_RULE >> fs[] >> metis_tac[]
QED

Triviality restore_extend_word_copy_body_positions:
  compile_word_copy_loop_base src dst cnt LocMemory LocCode ctor imm st = (out,st') /\
  compile_ptr_store ctor imm LocCode len_dst len_value st' = ((),stored) /\
  compile_state_ok st /\
  closing.bb_label = st'.cs_current_bb /\
  MEM writer (added_insts st st') /\ is_pointer_preserving_op writer.inst_opcode /\
  MEM v writer.inst_outputs /\ v <> STRING #"%"
    (toString st.cs_next_var) /\
  (!x. MEM (Var x) [src;dst;cnt;len_dst;len_value] \/ imm = SOME (Var x) ==>
       not_fresh_at st x) /\
  ^restore_copy_cut fn closing r v st stored ==>
  ^restore_live_positions fn closing r v
Proof
  BETA_TAC >> strip_tac >>
  `peak_copy_step st st'` by metis_tac[peak_extend_word_copy_step] >>
  `not_fresh_at st' v` by metis_tac[peak_copy_output_interval] >>
  `Var v <> src /\ Var v <> dst /\ Var v <> cnt /\ imm <> SOME (Var v) /\
    Var v <> len_dst /\ Var v <> len_value` by
    (qpat_assum `!x. MEM (Var x) _ \/ _ ==> _` (qspec_then `v` mp_tac) >> simp[MEM]) >>
  `cs_extends st st' /\ cs_extends st' stored` by
    (fs[peak_copy_step_def,peak_emit_step_def] >>
     metis_tac[ci_mono_compile_ptr_store,ci_mono_def,pairTheory.SND]) >>
  `fn_has_code st st' fn` by metis_tac[fn_has_code_split] >>
  `!i. MEM i (added_insts st' stored) ==> ~MEM (Var v) i.inst_operands` by
    metis_tac[restore_ptr_store_skips_allocated_name] >>
  `added_insts st stored = added_insts st st' ++ added_insts st' stored` by
    metis_tac[added_insts_append] >>
  MATCH_MP_TAC (BETA_RULE (Q.INST [`st` |-> `st`,`st'` |-> `st'`,
    `writer` |-> `writer`,`src` |-> `src`,`dst` |-> `dst`,`cnt` |-> `cnt`,
    `ctor` |-> `ctor`,`imm` |-> `imm`,`out` |-> `out`] restore_word_copy_body_live)) >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  qpat_assum `added_insts st stored = _` (fn eq =>
    qpat_assum `!i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==> _`
      (drule_all_then (strip_assume_tac o REWRITE_RULE [eq,MEM_APPEND]))) >>
  metis_tac[]
QED

Theorem restore_extend_length_store_positions:
  compile_ptr_store ctor imm loc dst value st = ((),st') /\
  (!x. MEM (Var x) [dst;value] \/ imm = SOME (Var x) ==> not_fresh_at st x) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  gvs[compile_ptr_store_def,compile_imm_store_word_def] >>
  TRY (qpat_x_assum `emit_void _ _ _ = _` (strip_assume_tac o REWRITE_RULE [emit_void_eq]) >>
       gvs[not_fresh_at_def]) >>
  qpat_x_assum `comp_bind _ _ _ = _` mp_tac >>
  simp[comp_bind_def] >> pairarg_tac >> strip_tac >> gvs[] >>
  rename1 `emit_op ADD [ib;dst] st = (addr,mid)` >>
  `cs_extends mid st'` by metis_tac[ci_mono_emit_void,ci_mono_def,pairTheory.SND] >>
  RULE_ASSUM_TAC BETA_RULE >>
  restore_extend_prefix_tac `st'` `st` `mid` >>
  qpat_x_assum `emit_void ISTORE _ _ = _` (strip_assume_tac o REWRITE_RULE [emit_void_eq]) >>
  gvs[not_fresh_at_def]
QED

Triviality restore_extend_store_cut:
  compile_ptr_store ctor imm loc dst value mid = ((),st') /\ peak_copy_step st mid /\
  (!x. MEM (Var x) [dst;value] \/ imm = SOME (Var x) ==> not_fresh_at st x) /\
  (!i. ~not_fresh_at mid v /\ MEM i (added_insts st mid) ==> ~MEM (Var v) i.inst_operands) /\
  ^restore_copy_cut fn closing r v st st' ==>
  (not_fresh_at mid v /\ ^restore_copy_cut fn closing r v st mid) \/
  (~not_fresh_at mid v /\ ^restore_copy_cut fn closing r v mid st')
Proof
  BETA_TAC >> strip_tac >>
  `compile_state_ok mid` by fs[peak_copy_step_def,peak_emit_step_def] >>
  `peak_copy_step mid st'` by metis_tac[cj 2 peak_copy_ptr_actions,peak_copy_action_result] >>
  mp_tac (BETA_RULE (Q.INST [`mid` |-> `mid`] restore_copy_cut_split_steps)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  Cases_on `not_fresh_at mid v`
  >- (`!i. MEM i (added_insts mid st') ==> ~MEM (Var v) i.inst_operands` by
       (mp_tac (Q.INST [`st` |-> `mid`] restore_ptr_store_skips_allocated_name) >>
        impl_tac >- (asm_simp_tac bool_ss [] >>
          fs[peak_copy_step_def,MEM] >> metis_tac[not_fresh_at_mono]) >> simp[]) >>
      disj1_tac >> asm_simp_tac bool_ss [] >> metis_tac[]) >>
  disj2_tac >> asm_simp_tac bool_ss [] >> metis_tac[]
QED

Theorem restore_extend_word_copy_positions:
  compile_word_copy_loop_base src dst cnt LocMemory LocCode ctor imm st = (out,st') /\
  compile_ptr_store ctor imm LocCode len_dst len_value st' = ((),stored) /\
  compile_state_ok st /\ closing.bb_label = st'.cs_current_bb /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  MEM writer (added_insts st st') /\ is_pointer_preserving_op writer.inst_opcode /\
  MEM v writer.inst_outputs /\
  (!x. MEM (Var x) [src;dst;cnt;len_dst;len_value] \/ imm = SOME (Var x) ==>
       not_fresh_at st x) /\
  ^restore_copy_cut fn closing r v st stored ==>
  ^restore_live_positions fn closing r v
Proof
  strip_tac >> Cases_on `v = STRING #"%" (toString st.cs_next_var)`
  >- (`peak_copy_step st st'` by metis_tac[peak_extend_word_copy_step] >>
      `not_fresh_at st' v /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st'))` by
        metis_tac[peak_copy_output_interval,peak_copy_step_def,peak_emit_step_def,
          externalEntryShapeTheory.compile_state_ok_all_blocks_distinct] >>
      mp_tac (Q.INST [`mid` |-> `st'`,`st'` |-> `stored`,`loc` |-> `LocCode`,
        `dst` |-> `len_dst`,`value` |-> `len_value`] restore_extend_store_cut) >>
      impl_tac >- (asm_simp_tac bool_ss [] >> metis_tac[MEM]) >>
      asm_simp_tac bool_ss [] >> strip_tac >>
      `inl_restore_redefined_before_use fn closing r {v}` by
        (mp_tac (BETA_RULE restore_extend_word_copy_counter) >>
         asm_simp_tac bool_ss [] >> metis_tac[]) >>
      mp_tac (BETA_RULE restore_live_positions_from_redefinition) >>
      asm_simp_tac bool_ss []) >>
  mp_tac restore_extend_word_copy_body_positions >> asm_simp_tac bool_ss [] >> metis_tac[]
QED

Triviality restore_extend_slot_transfer:
  compile_copy_elements_to_slots ce src dst elem cnt tr st = ((),mid) /\
  compile_ptr_store ctor imm (if tr then LocTransient else LocStorage) len_dst value mid = ((),st') /\
  compile_state_ok st /\
  (!x. MEM (Var x) [src;dst;cnt;len_dst;value] \/ imm = SOME (Var x) ==> not_fresh_at st x) /\
  ^restore_copy_cut fn closing r v st st' ==>
  compile_state_ok mid /\ ^restore_copy_cut fn closing r v st mid
Proof
  BETA_TAC >> strip_tac >>
  `peak_copy_step st mid` by metis_tac[cj 2 peak_store_slots_helper_steps,pairTheory.SND] >>
  `not_fresh_at mid v` by (Cases_on `tr` >> gvs[compile_ptr_store_def,emit_void_eq,not_fresh_at_def]) >>
  `compile_state_ok mid` by fs[peak_copy_step_def,peak_emit_step_def] >>
  mp_tac (BETA_RULE (Q.INST [`dst` |-> `len_dst`,`loc` |-> `if tr then LocTransient else LocStorage`]
    restore_extend_store_cut)) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> metis_tac[MEM]) >> fs[] >> metis_tac[]
QED

Triviality restore_extend_memory_transfer:
  ^restore_extend_transfer ce LocMemory elem src dst len st mid /\
  compile_ptr_store ctor imm LocMemory len_dst value mid = ((),st') /\
  (!x. MEM (Var x) [len] ==> not_fresh_at st x) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v st st' ==>
  ^restore_live_positions fn closing r v
Proof
  BETA_TAC >> simp_tac (srw_ss ()) [comp_bind_def] >> strip_tac >>
  Cases_on `emit_op MUL [len;Lit (n2w (elem_size_in_location ce LocMemory elem))] st` >> gvs[LET_THM] >>
  rename1 `emit_op MUL _ st = (bytes,counted)` >>
  `cs_extends counted st'` by
    metis_tac[ci_mono_compile_ptr_store,ci_mono_emit_void,ci_mono_def,
      compile_copy_memory_dynamic_def,cs_extends_trans,pairTheory.SND] >>
  mp_tac (BETA_RULE restore_live_positions_from_redefinition) >> disch_then irule >>
  restore_extend_prefix_tac `st'` `st` `counted` >>
  gvs[compile_ptr_store_def,compile_copy_memory_dynamic_def,emit_void_eq,not_fresh_at_def]
QED

Theorem restore_extend_noncode_transfer:
  loc <> LocCode /\ ^restore_extend_transfer ce loc elem src dst len st mid /\
  compile_ptr_store ce.ce_is_ctor ce.ce_imm_alloca loc len_dst value mid = ((),st') /\
  compile_state_ok st /\ compile_state_ok st' /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (!x. MEM (Var x) [src;dst;len;len_dst;value] \/ ce.ce_imm_alloca = SOME (Var x) ==>
       not_fresh_at st x) /\
  ^restore_copy_cut fn closing r v st st' ==>
  ^restore_live_positions fn closing r v \/
  ?tr. compile_copy_elements_to_slots ce src dst elem len tr st = ((),mid) /\
       compile_state_ok mid /\ ^restore_copy_cut fn closing r v st mid
Proof
  BETA_TAC >> strip_tac >> Cases_on `loc` >> gvs[]
  >- (disj1_tac >> mp_tac (BETA_RULE (Q.INST [`ctor` |-> `ce.ce_is_ctor`,`imm` |-> `ce.ce_imm_alloca`] restore_extend_memory_transfer)) >>
      asm_simp_tac (srw_ss ()) [] >>
      metis_tac[externalEntryShapeTheory.compile_state_ok_all_blocks_distinct])
  >- (disj2_tac >> qexists_tac `F` >> simp[] >>
      mp_tac (BETA_RULE (Q.INST [`tr` |-> `F`,`cnt` |-> `len`,`ctor` |-> `ce.ce_is_ctor`,`imm` |-> `ce.ce_imm_alloca`] restore_extend_slot_transfer)) >>
      asm_simp_tac (srw_ss ()) [] >> metis_tac[])
  >- (disj2_tac >> qexists_tac `T` >> simp[] >>
      mp_tac (BETA_RULE (Q.INST [`tr` |-> `T`,`cnt` |-> `len`,`ctor` |-> `ce.ce_is_ctor`,`imm` |-> `ce.ce_imm_alloca`] restore_extend_slot_transfer)) >>
      asm_simp_tac (srw_ss ()) [] >> metis_tac[]) >>
  gvs[compile_ptr_store_def,emit_void_eq,not_fresh_at_def]
QED

Triviality restore_code_loop_entry:
  compile_word_copy_loop_base src dst cnt LocMemory LocCode ctor imm st = (out,mid) ==>
  mid.cs_next_var = st.cs_next_var + (if ctor /\ IS_SOME imm then 9 else 8) /\
  mid.cs_next_id = st.cs_next_id + (if ctor /\ IS_SOME imm then 14 else 13) /\
  mid.cs_next_label = st.cs_next_label + 3 /\
  mid.cs_data_sections = st.cs_data_sections /\
  ?body header entry ins.
    mid.cs_blocks = body::header::entry::st.cs_blocks /\
    entry.bb_label = st.cs_current_bb /\
    entry.bb_instructions = st.cs_current_insts ++ ins /\ LENGTH ins = 2
Proof
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_word_copy_loop_base_def,word_scale_def,compile_ptr_load_def,
       compile_ptr_store_def,compile_imm_store_word_def,emit_op_def,emit_inst_def,
       emit_void_def,fresh_label_def,fresh_var_def,fresh_id_def,comp_bind_def,
       comp_ignore_bind_def,comp_return_def,emit_def,new_block_def,LET_THM] >>
  strip_tac >> gvs[] >> simp[]
QED

Triviality restore_code_store_start_unique:
  compile_ptr_store ctor imm LocCode dst value mid = ((),stored) /\
  compile_ptr_store ctor imm LocCode dst' value' other = ((),stored) ==>
  mid = other
Proof
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_store_def,compile_imm_store_word_def,comp_bind_def,emit_op_eq,emit_void_eq] >>
  strip_tac >> gvs[compile_state_component_equality,GSYM APPEND_ASSOC] >>
  qpat_assum `other.cs_current_insts ++ _ = stored.cs_current_insts` (fn eq =>
    qpat_assum `mid.cs_current_insts ++ _ = stored.cs_current_insts`
      (mp_tac o REWRITE_RULE [GSYM eq])) >>
  simp[APPEND_11_LENGTH]
QED

Triviality restore_extend_code_start_unique:
  ^restore_extend_transfer ce LocCode elem src dst len st mid /\
  ^restore_extend_transfer ce LocCode elem src' dst' len' other mid' /\
  compile_ptr_store ce.ce_is_ctor ce.ce_imm_alloca LocCode len_dst value mid = ((),stored) /\
  compile_ptr_store ce.ce_is_ctor ce.ce_imm_alloca LocCode len_dst value' mid' = ((),stored) ==>
  st = other
Proof
  simp[comp_bind_def,comp_ignore_bind_def,comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  `mid = mid'` by metis_tac[restore_code_store_start_unique] >>
  gvs[] >> imp_res_tac restore_code_loop_entry >>
  rename1 `emit_op MUL _ st = (_,counted)` >>
  rename1 `emit_op MUL _ other = (_,other_counted)` >>
  `counted = other_counted` by
    (gvs[compile_state_component_equality] >> metis_tac[APPEND_11_LENGTH]) >>
  gvs[emit_op_eq,compile_state_component_equality] >>
  qpat_assum `other.cs_current_insts ++ _ = _` (fn eq =>
    qpat_assum `st.cs_current_insts ++ _ = _` (mp_tac o REWRITE_RULE [GSYM eq])) >>
  simp[APPEND_11_LENGTH]
QED

val restore_emitted_outputs_aged = ``
  \a b. cs_extends a b /\ a.cs_next_var <= b.cs_next_var /\
    !i v. MEM i (added_insts a b) /\ MEM v i.inst_outputs ==> not_fresh_at b v
``;

Triviality restore_emitted_outputs_aged_append:
  ^restore_emitted_outputs_aged a b /\ ^restore_emitted_outputs_aged b c ==>
  ^restore_emitted_outputs_aged a c
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then (fn th => simp[th,MEM_APPEND]) added_insts_append >>
  metis_tac[cs_extends_trans,arithmeticTheory.LESS_EQ_TRANS,not_fresh_at_mono]
QED

Triviality restore_emitted_outputs_aged_actions:
  (emit_op opc ops a = (x,b) ==> ^restore_emitted_outputs_aged a b) /\
  (emit_void opc ops a = (u,b) ==> ^restore_emitted_outputs_aged a b)
Proof
  BETA_TAC >> conj_tac >> strip_tac
  >- (drule_then strip_assume_tac added_insts_emit_op >>
      drule_then strip_assume_tac emit_op_facts >> gvs[ci_mono_def,mk_inst_def]) >>
  drule_then strip_assume_tac added_insts_emit_void >> gvs[ci_mono_def,mk_inst_def]
QED

Triviality restore_setfmp_state_before:
  emit_void SETFMP [scratch] a = ((),out) /\ emit_void SETFMP [root] b = ((),out) ==>
  a = b /\ scratch = root
Proof
  simp[emit_void_eq,compile_state_component_equality] >> strip_tac >>
  `a.cs_current_insts ++ [mk_inst a.cs_next_id SETFMP [scratch] []] =
   b.cs_current_insts ++ [mk_inst b.cs_next_id SETFMP [root] []]` by metis_tac[] >>
  fs[APPEND_11_LENGTH,mk_inst_def,compile_state_component_equality]
QED

Triviality restore_code_load_outputs_aged:
  compile_ptr_load ctor imm LocCode dst a = (x,b) ==> ^restore_emitted_outputs_aged a b
Proof
  Cases_on `ctor` >> Cases_on `imm` >> simp[compile_ptr_load_def,compile_imm_load_word_def] >>
  TRY (MATCH_ACCEPT_TAC (BETA_RULE (cj 1 restore_emitted_outputs_aged_actions))) >>
  simp[comp_bind_def] >> pairarg_tac >> strip_tac >> gvs[] >>
  rename1 `emit_op ADD _ a = (_,a1)` >>
  irule (BETA_RULE restore_emitted_outputs_aged_append) >> qexists_tac `a1` >>
  metis_tac[BETA_RULE (cj 1 restore_emitted_outputs_aged_actions)]
QED

Triviality restore_extend_code_prefix_aged:
  compile_extend_array ce len_dst LocCode elem cap sty vv emit_start = ((),emit_end) /\
  ^restore_extend_window_cut fn opening a mids closing r emit_start emit_end /\
  value_shape_ok (not_fresh_at emit_start) emit_start vv /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at emit_start) emit_start b) /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  ^restore_extend_transfer ce LocCode elem src dst len st mid /\
  compile_ptr_store ce.ce_is_ctor ce.ce_imm_alloca LocCode len_dst value mid = ((),stored) /\
  emit_void SETFMP [root] stored = ((),emit_end) ==>
  ?after_alloc. ^restore_emitted_outputs_aged after_alloc st /\
    inl_restore_interior opening a mids closing r = added_insts after_alloc stored /\
    EL r closing.bb_instructions = mk_inst stored.cs_next_id SETFMP [root] []
Proof
  BETA_TAC >> strip_tac >> drule_all_then strip_assume_tac extend_array_code_cuts >>
  `after_store = stored /\ staged = root` by metis_tac[restore_setfmp_state_before] >>
  qpat_x_assum `after_store = stored` SUBST_ALL_TAC >>
  qpat_x_assum `staged = root` SUBST_ALL_TAC >>
  `after_dst_start = st` by metis_tac[BETA_RULE restore_extend_code_start_unique] >>
  qpat_x_assum `after_dst_start = st` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac peak_extend_closed_slices >>
  `before_restore = stored` by metis_tac[restore_extend_setfmp_input] >>
  qpat_x_assum `before_restore = stored` SUBST_ALL_TAC >>
  `(EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP` by fs[extend_restore_ok_def,LET_THM] >>
  `peak_copy_step after_alloc stored` by
    (irule peak_copy_step_compose >> qexists_tac `after_stage` >> asm_rewrite_tac[]) >>
  `EVERY (\i. i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP)
      (added_insts emit_start before_alloc ++ added_insts after_alloc stored)` by
    (fs[peak_copy_step_def,EVERY_MEM,MEM_APPEND] >> metis_tac[]) >>
  rename1 `added_insts emit_start emit_end = pre ++ [_] ++ inl_restore_interior _ _ _ _ _ ++ [_] ++ post` >>
  mp_tac (Q.INST [`all` |-> `added_insts emit_start emit_end`,`pre` |-> `pre`,`post` |-> `post`,
    `opener` |-> `EL a opening.bb_instructions`,`inside` |-> `inl_restore_interior opening a mids closing r`,
    `closer` |-> `EL r closing.bb_instructions`,`code_pre` |-> `added_insts emit_start before_alloc`,
    `code_open` |-> `mk_inst before_alloc.cs_next_id DALLOCA [bytes_op]
       [STRING #"%" (toString before_alloc.cs_next_var)]`,
    `code_inside` |-> `added_insts after_alloc stored`,
    `code_close` |-> `mk_inst stored.cs_next_id SETFMP [root] []`] restore_extend_aligned_interior) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,simp[mk_inst_def]]) >> strip_tac >>
  qexists_tac `after_alloc` >> asm_rewrite_tac[] >>
  rename1 `stage_extend_source _ _ _ _ _ = (root,sf)` >>
  `^restore_emitted_outputs_aged after_alloc sf` by
    (BETA_TAC >> rpt strip_tac >> FIRST [metis_tac[peak_copy_output_interval],
       fs[peak_copy_step_def,peak_emit_step_def]]) >>
  drule_all_then assume_tac restore_code_load_outputs_aged >>
  map_every (fn q => qpat_assum q (assume_tac o MATCH_MP (cj 1 restore_emitted_outputs_aged_actions)))
    [`emit_op MLOAD _ after_dst_len = _`,`emit_op ADD _ after_src_len = _`,
     `emit_op LT _ after_add = _`,`emit_op ADD _ after_assert = _`,
     `emit_op ADD _ after_src_data = _`,`emit_op MUL _ after_dst_data = _`,
     `emit_op ADD _ after_mul = _`] >>
  qpat_assum `emit_void ASSERT _ _ = _`
    (assume_tac o MATCH_MP (cj 2 restore_emitted_outputs_aged_actions)) >>
  EVERY (map (fn (b,c) =>
    mp_tac (Q.INST [`a` |-> `after_alloc`,`b` |-> b,`c` |-> c] restore_emitted_outputs_aged_append) >>
    impl_tac >- asm_rewrite_tac[] >> disch_tac)
    [(`sf`,`after_dst_len`),(`after_dst_len`,`after_src_len`),(`after_src_len`,`after_add`),
     (`after_add`,`after_lt`),(`after_lt`,`after_assert`),(`after_assert`,`after_src_data`),
     (`after_src_data`,`after_dst_data`),(`after_dst_data`,`after_mul`),(`after_mul`,`st`)]) >>
  RULE_ASSUM_TAC BETA_RULE >> first_assum ACCEPT_TAC
QED

Triviality restore_extend_code_writer:
  ^restore_emitted_outputs_aged after_alloc counted /\
  peak_copy_step counted mid /\ peak_copy_step mid stored /\
  ~not_fresh_at counted v /\ not_fresh_at mid v /\
  inl_restore_interior opening a mids closing r = added_insts after_alloc stored /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  v IN pointer_derived_vars fn {root} DELETE root ==>
  ?writer. MEM writer (added_insts counted mid) /\
    is_pointer_preserving_op writer.inst_opcode /\ MEM v writer.inst_outputs
Proof
  BETA_TAC >> strip_tac >> drule_all_then strip_assume_tac restore_derived_writer_in_window >>
  `cs_extends counted mid /\ cs_extends mid stored` by fs[peak_copy_step_def,peak_emit_step_def] >>
  `added_insts after_alloc stored =
     added_insts after_alloc counted ++ added_insts counted mid ++ added_insts mid stored` by
    metis_tac[added_insts_append,cs_extends_trans] >>
  qpat_assum `added_insts after_alloc stored = _` (fn split =>
    qpat_assum `inl_restore_interior _ _ _ _ _ = _` (fn eq =>
      qpat_x_assum `MEM i (inl_restore_interior _ _ _ _ _)`
        (strip_assume_tac o REWRITE_RULE [eq,split,MEM_APPEND]))) >>
  qexists_tac `i` >> fs[MEM,is_pointer_preserving_op_def] >>
  metis_tac[peak_copy_output_interval]
QED

Triviality restore_extend_code_close_label:
  fn_has_code emit_start emit_end fn /\ wf_function fn /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  EL r closing.bb_instructions = mk_inst stored.cs_next_id SETFMP [root] [] /\
  emit_void SETFMP [root] stored = ((),emit_end) /\
  compile_ptr_store ctor imm LocCode len_dst value mid = ((),stored) ==>
  closing.bb_label = mid.cs_current_bb
Proof
  strip_tac >>
  `emit_end.cs_current_bb = mid.cs_current_bb /\
    MEM (EL r closing.bb_instructions) emit_end.cs_current_insts` by
    (Cases_on `ctor` >> Cases_on `imm` >>
     gvs[compile_ptr_store_def,compile_imm_store_word_def,comp_bind_def,emit_op_eq,emit_void_eq]) >>
  qpat_x_assum `fn_has_code _ _ _` (strip_assume_tac o REWRITE_RULE [fn_has_code_def]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = emit_end.cs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,venomExecProofsTheory.lookup_block_label] >>
  `MEM (EL r closing.bb_instructions) bb.bb_instructions` by
    metis_tac[rich_listTheory.IS_PREFIX_APPEND,MEM_APPEND] >>
  `?j. j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = EL r closing.bb_instructions` by
    metis_tac[MEM_EL] >>
  pop_assum strip_assume_tac >>
  `bb = closing` by
    metis_tac[venomWfTheory.wf_function_def,venomInstructionPositionPropsTheory.fn_inst_ids_distinct_position_unique] >>
  metis_tac[]
QED

Triviality restore_code_loop_future_reads:
  compile_word_copy_loop_base src dst cnt LocMemory LocCode ctor imm st = (out,mid) /\
  (!x. MEM (Var x) [src;dst;cnt] \/ imm = SOME (Var x) ==> not_fresh_at st x) /\
  ~not_fresh_at mid v /\ MEM i (added_insts st mid) ==> ~MEM (Var v) i.inst_operands
Proof
  strip_tac >>
  `st.cs_next_var <= mid.cs_next_var` by (drule restore_code_loop_entry >> simp[]) >>
  `Var v <> src /\ Var v <> dst /\ Var v <> cnt /\ imm <> SOME (Var v)` by
    (qpat_assum `!x. MEM (Var x) _ \/ _ ==> _` (qspec_then `v` mp_tac) >>
     simp[MEM] >> metis_tac[not_fresh_at_mono]) >>
  `!n. n < mid.cs_next_var ==> v <> STRING #"%" (toString n)` by
    (fs[not_fresh_at_def] >> rpt strip_tac >> gvs[ASCIInumbersTheory.toString_inj] >> decide_tac) >>
  qpat_x_assum `compile_word_copy_loop_base _ _ _ _ _ _ _ _ = _` mp_tac >>
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_word_copy_loop_base_def,word_scale_def,compile_ptr_load_def,
       compile_ptr_store_def,compile_imm_store_word_def,emit_op_def,emit_inst_def,
       emit_void_def,fresh_label_def,fresh_var_def,fresh_id_def,comp_bind_def,
       comp_ignore_bind_def,comp_return_def,emit_def,new_block_def] >>
  strip_tac >> qpat_x_assum `_ = mid` (SUBST_ALL_TAC o SYM) >>
  gvs[added_insts_def,state_insts_def,all_blocks_def,DROP_APPEND,DROP_LENGTH_TOO_LONG,
      DECIDE ``m + n - (m + (n + k)) = 0``,mk_inst_def] >>
  metis_tac[venomStateTheory.operand_11,venomStateTheory.operand_distinct]
QED

Theorem restore_extend_code_transfer:
  compile_extend_array ce len_dst LocCode elem cap sty vv emit_start = ((),emit_end) /\
  ^restore_extend_window_cut fn opening a mids closing r emit_start emit_end /\
  value_shape_ok (not_fresh_at emit_start) emit_start vv /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at emit_start) emit_start b) /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  inl_restore_confined fn opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  v IN pointer_derived_vars fn {root} DELETE root /\
  ^restore_extend_transfer ce LocCode elem src dst len st mid /\
  compile_ptr_store ce.ce_is_ctor ce.ce_imm_alloca LocCode len_dst value mid = ((),st') /\
  emit_void SETFMP [Var root] st' = ((),emit_end) /\
  ci_mono emit_start st /\ compile_state_ok st /\ compile_state_ok st' /\
  (!x. MEM (Var x) [src;dst;len;len_dst;value] \/ ce.ce_imm_alloca = SOME (Var x) ==>
       not_fresh_at st x) /\
  ^restore_copy_cut fn closing r v st st' ==>
  ^restore_live_positions fn closing r v
Proof
  strip_tac >> drule_all_then (qx_choose_then `after_alloc` strip_assume_tac) restore_extend_code_prefix_aged >>
  qpat_assum `^restore_extend_window_cut fn opening a mids closing r emit_start emit_end`
    (strip_assume_tac o BETA_RULE) >>
  qpat_assum `^restore_copy_cut fn closing r v st st'` (strip_assume_tac o BETA_RULE) >>
  `MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions` by fs[extend_restore_ok_def,LET_THM] >>
  `closing.bb_label = mid.cs_current_bb` by drule_all_then ACCEPT_TAC restore_extend_code_close_label >>
  qpat_x_assum `^restore_extend_transfer ce LocCode elem src dst len st mid` mp_tac >>
  simp_tac (srw_ss ()) [comp_bind_def,comp_ignore_bind_def,comp_return_def] >>
  Cases_on `emit_op MUL [len;Lit (n2w (elem_size_in_location ce LocCode elem DIV 32))] st` >>
  rename1 `emit_op MUL _ st = (words,counted)` >>
  Cases_on `compile_word_copy_loop_base src dst words LocMemory LocCode ce.ce_is_ctor ce.ce_imm_alloca counted` >>
  fs[] >> strip_tac >> gvs[] >>
  rename1 `compile_word_copy_loop_base src dst words _ _ _ _ counted = (_,mid)` >>
  `compile_state_ok counted` by metis_tac[cj 1 restore_extend_emit_state_ok] >>
  `peak_copy_step counted mid` by metis_tac[peak_extend_word_copy_step] >>
  `compile_state_ok mid` by fs[peak_copy_step_def,peak_emit_step_def] >>
  `peak_copy_step mid st'` by
    (mp_tac (Q.INST [`m` |-> `compile_ptr_store ce.ce_is_ctor ce.ce_imm_alloca LocCode len_dst value`,
       `a` |-> `mid`,`b` |-> `st'`,`x` |-> `()`] (INST_TYPE [alpha |-> ``:unit``] peak_copy_action_result)) >>
     asm_simp_tac bool_ss [peak_copy_ptr_actions]) >>
  `cs_extends counted st'` by
    (fs[peak_copy_step_def,peak_emit_step_def] >> metis_tac[cs_extends_trans]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st'))` by
    metis_tac[externalEntryShapeTheory.compile_state_ok_all_blocks_distinct] >>
  Cases_on `not_fresh_at counted v`
  >- (qpat_assum `closing.bb_label = mid.cs_current_bb` (fn eq => ONCE_REWRITE_TAC [GSYM eq]) >>
      irule (BETA_RULE restore_live_positions_from_redefinition) >>
      restore_extend_prefix_tac `st'` `st` `counted`) >>
  restore_extend_prefix_tac `st'` `st` `counted` >>
  qpat_assum `closing.bb_label = mid.cs_current_bb` (fn eq => ONCE_REWRITE_TAC [GSYM eq]) >>
  `^restore_copy_cut fn closing r v counted st'` by (BETA_TAC >> asm_rewrite_tac[]) >>
  `!x. MEM (Var x) [src;dst;words;len_dst;value] \/ ce.ce_imm_alloca = SOME (Var x) ==>
       not_fresh_at counted x` by (fs[MEM] >> metis_tac[not_fresh_at_mono]) >>
  Cases_on `not_fresh_at mid v`
  >- (`^restore_emitted_outputs_aged after_alloc counted` by
        (irule restore_emitted_outputs_aged_append >> qexists_tac `st` >>
         metis_tac[cj 1 restore_emitted_outputs_aged_actions]) >>
      `v IN pointer_derived_vars fn {root} DELETE root` by simp[IN_DELETE] >>
      drule_all_then strip_assume_tac restore_extend_code_writer >>
      drule_all_then (ACCEPT_TAC o BETA_RULE) restore_extend_word_copy_positions) >>
  irule (BETA_RULE restore_live_positions_from_redefinition) >>
  `^restore_copy_cut fn closing r v mid st'` by
    (mp_tac (Q.INST [`st` |-> `counted`,`mid` |-> `mid`] restore_copy_cut_split_steps) >>
     asm_simp_tac bool_ss [] >> strip_tac >> first_x_assum irule >>
     metis_tac[restore_code_loop_future_reads,MEM]) >>
  `!x. MEM (Var x) [len_dst;value] \/ ce.ce_imm_alloca = SOME (Var x) ==>
       not_fresh_at mid x` by (fs[peak_copy_step_def,MEM] >> metis_tac[not_fresh_at_mono]) >>
  drule_all_then ACCEPT_TAC restore_extend_length_store_positions
QED

(* Instance (3), temporary text for assembly.
   A derived name either has a live-position set at this window or belongs
   to one of the two concrete copy runs that supplies its own result. *)
Theorem restore_extend_positions:
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  shape_state st /\ cenv_shape_mode_ok (K T) F st cenv /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  plain_operand (not_fresh_at st) st dst /\
  value_shape_ok (not_fresh_at st) st src_vv /\
  (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  ^restore_extend_cut fn opening a closing r st st' /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] ==>
  inl_restore_confined fn opening a mids closing r /\
  !v. v IN pointer_derived_vars fn {root} DELETE root ==>
    ^restore_live_positions fn closing r v \/
    (?dst_elem src_elem sc sc'.
      compile_store_memory_typed cenv dst_elem elem src_elem src_ty sc = ((),sc') /\
      (!x. dst_elem = Var x ==> not_fresh_at sc x) /\
      (!x. src_elem = Var x ==> not_fresh_at sc x) /\
      compile_state_ok sc' /\
      ^restore_copy_cut fn closing r v sc sc') \/
    (?src_data dst_slot count_op transient sc sc'.
      compile_copy_elements_to_slots cenv src_data dst_slot elem count_op transient sc =
        ((),sc') /\
      (!x. dst_slot = Var x ==> not_fresh_at sc x) /\
      (!x. src_data = Var x ==> not_fresh_at sc x) /\
      (!x. count_op = Var x ==> not_fresh_at sc x) /\
      compile_state_ok sc' /\
      ^restore_copy_cut fn closing r v sc sc')
Proof
  strip_tac >> conj_tac
  >- (drule_all_then ACCEPT_TAC restore_extend_confined_by_names) >>
  rpt strip_tac >>
  `inl_restore_confined fn opening a mids closing r` by
    drule_all_then ACCEPT_TAC restore_extend_confined_by_names >>
  drule_all_then strip_assume_tac restore_extend_positions_or_transfer_with_state
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  `MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def,LET_THM] >>
  Cases_on `loc = LocCode`
  >- (qpat_x_assum `loc = LocCode` SUBST_ALL_TAC >> disj1_tac >>
      drule_all_then ACCEPT_TAC restore_extend_code_transfer) >>
  drule_all_then strip_assume_tac restore_extend_noncode_transfer
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >> disj2_tac >>
  qexistsl_tac [`src_data`,`dst_start`,`src_len`,`tr`,`copy_start`,`copy_end`] >>
  asm_simp_tac bool_ss [MEM] >> metis_tac[]
QED

Theorem restore_extend_cut_discipline:
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  shape_state st /\ cenv_shape_mode_ok (K T) F st cenv /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  plain_operand (not_fresh_at st) st dst /\
  value_shape_ok (not_fresh_at st) st src_vv /\
  (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  ^restore_extend_cut fn opening a closing r st st' /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL a opening.bb_instructions).inst_outputs = [root] ==>
  inl_restore_confined fn opening a mids closing r /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root})
Proof
  strip_tac >>
  drule_all restore_extend_positions >> strip_tac >> simp[] >>
  `inl_restore_redefined_before_use fn closing r
     (pointer_derived_vars fn {root} DELETE root)` suffices_by
    (strip_tac >> drule_all restore_window_redefined_from_derived >> simp[]) >>
  `!v. v IN pointer_derived_vars fn {root} DELETE root ==>
    inl_restore_redefined_before_use fn closing r {v}` suffices_by
    (simp[inl_restore_redefined_before_use_def] >> metis_tac[]) >>
  rpt strip_tac >> first_x_assum drule >> strip_tac
  >- (irule restore_redefined_from_live_positions >> simp[] >> metis_tac[])
  >- (drule_all restore_typed_store_positions >> simp[]) >>
  drule_all restore_slot_copy_positions >> simp[]
QED

(* Remaining unit supplier. It identifies the emitting run and excludes its
   fresh names from the prefix and suffix. The public theorem text above
   stays unchanged while this supplier is open. *)
Theorem lowered_inl_restore_discipline_from_cuts:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode
   else lower_vyper_runtime_unit_mods mods exps rpolicy) = SOME unit /\
  (!fn. MEM fn unit.cu_context.ctx_functions ==> wf_function fn /\
    !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
      (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
      ?opening a mids cenv dst loc elem cap src_ty src_vv st st'.
        extend_restore_ok fn.fn_blocks opening a mids closing r /\
        compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
        shape_state st /\ cenv_shape_mode_ok (K T) F st cenv /\
        acyclic_struct_metadata cenv.ce_struct_fields /\
        plain_operand (not_fresh_at st) st dst /\
        value_shape_ok (not_fresh_at st) st src_vv /\
        (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
        ^restore_extend_window_cut fn opening a mids closing r st st' /\
        ^restore_extend_cut fn opening a closing r st st') ==>
  EVERY inl_restore_discipline unit.cu_context.ctx_functions
Proof
  strip_tac >> simp[EVERY_MEM, inl_restore_discipline_def] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `?root. (EL a opening.bb_instructions).inst_outputs = [root]` by
    fs[extend_restore_ok_def, LET_THM] >>
  drule_all restore_extend_cut_discipline >> strip_tac >>
  qexistsl_tac [`opening`,`a`,`mids`,`root`] >> simp[]
QED

Theorem lowered_inl_restore_discipline_from_anchored_unit:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode
   else lower_vyper_runtime_unit_mods mods exps rpolicy) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  EVERY wf_function unit.cu_context.ctx_functions ==>
  EVERY inl_restore_discipline unit.cu_context.ctx_functions
Proof
  strip_tac >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO]
    lowered_inl_restore_discipline_from_cuts) >>
  impl_tac >> simp[EVERY_MEM] >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  `wf_function fn` by (first_x_assum irule >> simp[]) >>
  drule_all lowered_unit_setfmp_extend_anchored_cut >> simp[GSYM AND_IMP_INTRO]
QED

Theorem extend_capacity_quartet_in_function:
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  fn_has_code st st' fn ==>
  ?src sa staged sf bb k.
    unwrap_value ce vv st = (src,sa) /\
    stage_extend_source ce src sty elem sa = (staged,sf) /\
    lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
    k + 3 < LENGTH bb.bb_instructions /\
    (EL k bb.bb_instructions).inst_opcode = MLOAD /\
    (EL k bb.bb_instructions).inst_operands = [staged] /\
    (EL (k + 3) bb.bb_instructions).inst_opcode = ASSERT /\
    (!v. staged = Var v ==> ^assert_capacity_shape (\j. EL j bb.bb_instructions) k (k + 3) v)
Proof
  strip_tac >> drule_all_then strip_assume_tac extend_array_code_cuts >>
  `fn_has_code after_dst_len after_assert fn` by
    (imp_res_tac emit_op_same_blocks >> imp_res_tac emit_void_same_blocks >>
     gvs[fn_has_code_def, same_blocks_def, emitted_blocks_def]) >>
  drule_all_then strip_assume_tac extend_capacity_assert_quartet >>
  qexistsl_tac [`src`,`after_unwrap`,`staged`,`after_stage`,`bb`,
    `LENGTH after_dst_len.cs_current_insts`] >>
  drule simplifyCfgDefsTheory.lookup_block_member_label >> strip_tac >>
  fs[get_instruction_def, AllCaseEqs(), mk_inst_def] >>
  rpt strip_tac >> simp[] >> metis_tac[]
QED
