(* Counted memory safety of a string literal reason: the literal's buffer
   (compile_bytelike_literal) runs memory-safe, and leaves a pointer whose
   length word and rounded payload lie in the buffer's region. *)
Theory stmtReasonLitMemory
Ancestors
  stmtReasonMemory fragExecMem instMemFrontier exprLowering context
  emitHelper emitHelperProps exprLoweringProps compileEnv loweringStateRelDefs freshWrites
  venomMemDefs venomMemProps venomExecSemantics venomState venomInst
  words arithmetic list rich_list finite_map
Libs
  monadsyntax

Theorem mk_inst_opcode[local,simp]:
  (mk_inst id op ops outs).inst_opcode = op
Proof
  simp[mk_inst_def]
QED

Theorem w2n_add_n2w[local]:
  !p off. p + off < dimword (:256) ==>
    w2n (n2w p + n2w off : bytes32) = p + off
Proof
  rpt strip_tac >> simp_tac std_ss [word_add_n2w, w2n_n2w] >>
  irule LESS_MOD >> first_assum ACCEPT_TAC
QED

Theorem chunk_state_eqs[local,simp]:
  (update_var x w s).vs_allocas = s.vs_allocas /\
  (update_var x w s).vs_alloca_next = s.vs_alloca_next /\
  (update_var x w s).vs_labels = s.vs_labels /\
  (update_var x w s).vs_current_bb = s.vs_current_bb /\
  (update_var x w s).vs_inst_idx = s.vs_inst_idx /\
  (update_var x w s).vs_halted = s.vs_halted /\
  (mstore a v s).vs_allocas = s.vs_allocas /\
  (mstore a v s).vs_alloca_next = s.vs_alloca_next /\
  (mstore a v s).vs_labels = s.vs_labels /\
  (mstore a v s).vs_current_bb = s.vs_current_bb /\
  (mstore a v s).vs_inst_idx = s.vs_inst_idx /\
  (mstore a v s).vs_halted = s.vs_halted /\
  mload b (update_var x w s) = mload b s
Proof
  simp[update_var_def, mstore_def, mload_def]
QED

(* One chunk: the ADD of its address and the MSTORE of its word. *)
Theorem chunk_head_run_mem[local]:
  !pop off value sa dst sm sb s p.
    emit_op ADD [pop; Lit (n2w off)] sa = (dst, sm) /\
    emit_void MSTORE [dst; Lit value] sm = ((), sb) /\
    (!x. pop = Var x ==> not_fresh_at sa x) /\
    eval_operand pop s = SOME (n2w p) /\
    p + off + 32 <= s.vs_alloca_next /\ s.vs_alloca_next < dimword (:256) ==>
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    same_blocks sa sb /\ sb.cs_next_var = sa.cs_next_var + 1 /\
    sb.cs_next_id = sa.cs_next_id + 2 /\
    EVERY (\i. i.inst_opcode = ADD \/ i.inst_opcode = MSTORE)
      (emitted_insts sa sb) /\
    run_inst_seq_mem_ok (emitted_insts sa sb) s /\
    run_inst_seq (emitted_insts sa sb) s =
      OK (mstore (p + off) value
            (update_var (STRING #"%" (toString sa.cs_next_var))
               (n2w p + n2w off) s))
Proof
  rpt gen_tac >> strip_tac >>
  `p + off < dimword (:256)` by decide_tac >>
  `eval_operand pop
     (update_var (STRING #"%" (toString sa.cs_next_var)) (n2w p + n2w off)
        s) = SOME (n2w p)` by
    (Cases_on `pop` >> fs[eval_operand_def, lookup_var_update_var] >>
     fs[update_var_def] >>
     rw[] >> fs[not_fresh_at_def] >>
     first_x_assum (qspec_then `sa.cs_next_var` mp_tac) >> simp[]) >>
  gvs[emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
      fresh_id_def, fresh_var_def, emit_def, comp_return_def] >>
  simp[emitted_insts_def, same_blocks_def, DROP_APPEND1] >>
  simp[run_inst_seq_def, run_inst_seq_mem_ok_def, step_add_eq,
       step_mstore_eq, eval_operand_def, lookup_var_update_var,
       below_frontier_MSTORE, below_frontier_no_ranges,
       dload_mk_inst_other, w2n_add_n2w]
QED

(* The literal's chunks, stored from off on: each word lies below the
   frontier, and memory before off is untouched. *)
Theorem store_chunks_run_mem:
  !pop bs off sa sb s p.
    compile_store_byte_chunks pop bs off sa = ((), sb) /\
    (!x. pop = Var x ==> not_fresh_at sa x) /\
    eval_operand pop s = SOME (n2w p) /\
    s.vs_alloca_next < dimword (:256) /\
    (!k. 32 * k < LENGTH bs ==> p + off + 32 * k + 32 <= s.vs_alloca_next) ==>
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    same_blocks sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
    sa.cs_next_id <= sb.cs_next_id /\
    EVERY (\i. i.inst_opcode = ADD \/ i.inst_opcode = MSTORE)
      (emitted_insts sa sb) /\
    run_inst_seq_mem_ok (emitted_insts sa sb) s /\
    ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
        t.vs_allocas = s.vs_allocas /\
        t.vs_alloca_next = s.vs_alloca_next /\
        t.vs_labels = s.vs_labels /\
        t.vs_current_bb = s.vs_current_bb /\
        t.vs_inst_idx = s.vs_inst_idx /\ t.vs_halted = s.vs_halted /\
        (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
        (!a. a + 32 <= p + off ==> mload a t = mload a s)
Proof
  ntac 2 gen_tac >> completeInduct_on `LENGTH bs` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `v = LENGTH bs` SUBST_ALL_TAC >>
  Cases_on `bs`
  >- (gvs[compile_store_byte_chunks_def, comp_return_def,
          emitted_insts_def, same_blocks_def, run_inst_seq_def,
          run_inst_seq_mem_ok_def]) >>
  rename1 `compile_store_byte_chunks pop (h::bs) off sa = ((), sb)` >>
  `p + off + 32 <= s.vs_alloca_next /\
   !k. 32 * k < LENGTH (DROP 31 bs) ==>
       p + (off + 32) + 32 * k + 32 <= s.vs_alloca_next` by
    (conj_tac
     >- (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
     rpt strip_tac >> first_x_assum (qspec_then `SUC k` mp_tac) >>
     fs[LENGTH_DROP, ADD1, LEFT_ADD_DISTRIB]) >>
  qpat_x_assum `compile_store_byte_chunks _ _ _ _ = _` mp_tac >>
  simp[Once compile_store_byte_chunks_def, comp_bind_def,
       comp_ignore_bind_def, LET_THM] >>
  Cases_on `emit_op ADD [pop; Lit (n2w off)] sa` >>
  rename1 `emit_op ADD _ sa = (dst, sm)` >> simp[] >>
  pairarg_tac >> simp[] >> strip_tac >>
  rename1 `emit_void MSTORE _ sm = (u, sh)` >> Cases_on `u` >>
  qmatch_asmsub_abbrev_tac `emit_void MSTORE [_; Lit wd] sm` >>
  drule_all chunk_head_run_mem >> strip_tac >>
  qabbrev_tac `t0 = mstore (p + off) wd
    (update_var (STRING #"%" (toString sa.cs_next_var))
       (n2w p + n2w off) s)` >>
  `!x. not_fresh_at sa x ==> lookup_var x t0 = lookup_var x s` by
    (rpt strip_tac >> simp[Abbr `t0`, lookup_var_update_var] >>
     rw[] >> fs[not_fresh_at_def] >>
     first_x_assum (qspec_then `sa.cs_next_var` mp_tac) >> simp[]) >>
  `(!x. pop = Var x ==> not_fresh_at sh x) /\
   eval_operand pop t0 = SOME (n2w p)` by
    (conj_tac
     >- (rpt strip_tac >> irule not_fresh_at_mono >> qexists `sa` >> simp[]) >>
     Cases_on `pop` >> gvs[eval_operand_def] >>
     simp[Abbr `t0`, lookup_var_def, mstore_def, update_var_def]) >>
  `t0.vs_alloca_next = s.vs_alloca_next` by simp[Abbr `t0`] >>
  last_x_assum (qspec_then `LENGTH (DROP 31 bs)` mp_tac) >>
  impl_tac >- simp[LENGTH_DROP] >>
  disch_then (qspec_then `DROP 31 bs` mp_tac) >> simp[] >>
  disch_then drule >>
  disch_then (qspecl_then [`t0`, `p`] mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
      fs[LENGTH_DROP]) >>
  strip_tac >>
  `emitted_insts sa sb = emitted_insts sa sh ++ emitted_insts sh sb` by
    metis_tac[emitted_insts_append] >>
  simp[] >>
  conj_tac >- fs[same_blocks_def] >>
  conj_tac
  >- (irule run_inst_seq_mem_ok_append >> simp[]) >>
  qexists `t` >>
  conj_tac
  >- (qpat_x_assum `run_inst_seq (emitted_insts sa sh) s = OK t0`
        (mp_tac o MATCH_MP run_inst_seq_append) >>
      disch_then (qspec_then `emitted_insts sh sb` mp_tac) >> simp[]) >>
  simp[Abbr `t0`] >>
  rpt strip_tac
  >- (`not_fresh_at sh x` by
        (irule not_fresh_at_mono >> qexists `sa` >> simp[]) >>
      simp[]) >>
  `a + 32 <= p + (off + 32)` by decide_tac >>
  simp[mload_mstore_apart]
QED

Theorem chunk_in_round[local]:
  !k n. 32 * k < n ==> 32 * k + 32 <= ((n + 31) DIV 32) * 32
Proof
  rpt strip_tac >>
  `k + 1 <= (n + 31) DIV 32` by simp[X_LE_DIV] >>
  decide_tac
QED

(* An ALLOCA's region change keeps the alloca invariant: the site's region
   is the one it held, or a fresh one at the old frontier. *)
Theorem alloca_fields_inv:
  !s A N id B n.
    FLOOKUP A id = SOME (B, n) /\
    (!a. a <> id ==> FLOOKUP A a = FLOOKUP s.vs_allocas a) /\
    B + n <= N /\ s.vs_alloca_next <= N /\
    (FLOOKUP s.vs_allocas id = NONE ==> B = s.vs_alloca_next) /\
    (!x. FLOOKUP s.vs_allocas id = SOME x ==> FST x = B /\ SND x = n) /\
    alloca_next_valid s ==>
    alloca_next_valid (s with <| vs_allocas := A; vs_alloca_next := N |>) /\
    (allocas_non_overlapping s ==>
     allocas_non_overlapping
       (s with <| vs_allocas := A; vs_alloca_next := N |>))
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (simp[alloca_next_valid_def] >> rpt gen_tac >>
      Cases_on `aid = id` >> simp[] >> strip_tac >>
      fs[alloca_next_valid_def] >> res_tac >> decide_tac) >>
  simp[allocas_non_overlapping_def] >> strip_tac >> rpt gen_tac >>
  strip_tac >>
  Cases_on `FLOOKUP s.vs_allocas id`
  >- (`B = s.vs_alloca_next` by simp[] >>
      Cases_on `a1 = id` >> Cases_on `a2 = id` >> gvs[] >>
      fs[alloca_next_valid_def] >> res_tac >> decide_tac) >>
  rename1 `FLOOKUP s.vs_allocas id = SOME x` >> PairCases_on `x` >>
  `x0 = B /\ x1 = n` by
    (first_x_assum (qspec_then `(x0, x1)` mp_tac) >> simp[]) >>
  gvs[] >>
  `FLOOKUP A a1 = FLOOKUP s.vs_allocas a1 /\
   FLOOKUP A a2 = FLOOKUP s.vs_allocas a2` by
    (Cases_on `a1 = id` >> Cases_on `a2 = id` >> gvs[]) >>
  fs[allocas_non_overlapping_def] >> metis_tac[]
QED

Theorem bytelike_literal_split[local]:
  compile_bytelike_literal bs ml sa = (buf, sb) ==>
  ?sm sh.
    buf.buf_operand = Var (STRING #"%" (toString sa.cs_next_var)) /\
    emit_op ALLOCA [Lit (n2w (32 + ((ml + 31) DIV 32) * 32))] sa =
      (buf.buf_operand, sm) /\
    compile_store_byte_chunks buf.buf_operand bs 32 sm = ((), sh) /\
    emit_void MSTORE [buf.buf_operand; Lit (n2w (LENGTH bs))] sh = ((), sb)
Proof
  simp[compile_bytelike_literal_def, compile_alloc_buffer_def, LET_THM,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  Cases_on `emit_op ALLOCA [Lit (n2w (32 * ((ml + 31) DIV 32) + 32))] sa` >>
  simp[] >>
  pairarg_tac >> simp[] >>
  pairarg_tac >> simp[] >>
  strip_tac >> gvs[oneTheory.one] >>
  drule emitted_insts_emit_op >> simp[]
QED

Theorem bytelike_literal_header_run[local]:
  lookup_var x v = SOME (n2w B) /\ B < dimword (:256) /\
  B + 32 <= v.vs_alloca_next ==>
  run_inst_seq [mk_inst id MSTORE [Var x; Lit w] []] v = OK (mstore B w v) /\
  run_inst_seq_mem_ok [mk_inst id MSTORE [Var x; Lit w] []] v
Proof
  strip_tac >>
  `w2n (n2w B : bytes32) = B` by simp[w2n_n2w, LESS_MOD] >>
  simp[run_inst_seq_def, step_mstore_eq, run_inst_seq_mem_ok_last,
       below_frontier_MSTORE, dload_mk_inst_other, eval_operand_def]
QED

Theorem bytelike_literal_run_append[local]:
  run_inst_seq_mem_ok xs s /\
  (?u. run_inst_seq xs s = OK u /\
       run_inst_seq ys u = OK t /\ run_inst_seq_mem_ok ys u) ==>
  run_inst_seq (xs ++ ys) s = OK t /\ run_inst_seq_mem_ok (xs ++ ys) s
Proof
  strip_tac >> conj_tac
  >- (qpat_assum `run_inst_seq xs s = OK u` (mp_tac o MATCH_MP run_inst_seq_append) >>
      disch_then (qspec_then `ys` SUBST1_TAC) >> simp[]) >>
  irule run_inst_seq_mem_ok_append >> simp[]
QED

(* The literal's buffer: its ALLOCA, the payload chunks, then the length
   store at its base.  Both the length and rounded payload fit in the
   site's region, whose size is determined by the literal's type. *)
Theorem bytelike_literal_run_mem:
  !ctx func bs ml sa buf sb s.
    compile_bytelike_literal bs ml sa = (buf, sb) /\
    MEM (mk_inst sa.cs_next_id ALLOCA
           [Lit (n2w (32 + ((ml + 31) DIV 32) * 32))]
           [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) /\
    LENGTH bs <= ml /\ 32 + ((ml + 31) DIV 32) * 32 < dimword (:256) /\
    alloca_room ctx func s /\ alloca_next_valid s /\
    (!x. FLOOKUP s.vs_allocas sa.cs_next_id = SOME x ==>
         SND x = 32 + ((ml + 31) DIV 32) * 32) ==>
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    same_blocks sa sb /\ sa.cs_next_var < sb.cs_next_var /\
    sa.cs_next_id < sb.cs_next_id /\
    buf.buf_operand = Var (STRING #"%" (toString sa.cs_next_var)) /\
    EVERY (\i. i.inst_opcode = ALLOCA \/ i.inst_opcode = ADD \/
               i.inst_opcode = MSTORE) (emitted_insts sa sb) /\
    run_inst_seq_mem_ok (emitted_insts sa sb) s /\
    ?t B. run_inst_seq (emitted_insts sa sb) s = OK t /\
      lookup_var (STRING #"%" (toString sa.cs_next_var)) t = SOME (n2w B) /\
      mload B t = n2w (LENGTH bs) /\
      FLOOKUP t.vs_allocas sa.cs_next_id =
        SOME (B, 32 + ((ml + 31) DIV 32) * 32) /\
      (!a. a <> sa.cs_next_id ==>
           FLOOKUP t.vs_allocas a = FLOOKUP s.vs_allocas a) /\
      B + 32 + ((ml + 31) DIV 32) * 32 <= t.vs_alloca_next /\
      s.vs_alloca_next <= t.vs_alloca_next /\
      (FLOOKUP s.vs_allocas sa.cs_next_id = NONE ==> B = s.vs_alloca_next) /\
      (!x. FLOOKUP s.vs_allocas sa.cs_next_id = SOME x ==> B = FST x) /\
      alloca_room ctx func t /\ alloca_next_valid t /\
      (allocas_non_overlapping s ==> allocas_non_overlapping t) /\
      t.vs_labels = s.vs_labels /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = s.vs_inst_idx /\ t.vs_halted = s.vs_halted /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s)
Proof
  rpt gen_tac >> strip_tac >>
  drule bytelike_literal_split >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  drule emitted_insts_emit_void >> strip_tac >>
  drule emit_op_extends >> strip_tac >>
  drule emit_void_extends >> strip_tac >>
  qabbrev_tac `Z = 32 + ((ml + 31) DIV 32) * 32` >>
  qabbrev_tac `x0 = STRING #"%" (toString sa.cs_next_var)` >>
  qpat_x_assum `buf.buf_operand = Var x0` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [th]) >> simp_tac std_ss [th]) >>
  `!b m. FLOOKUP s.vs_allocas sa.cs_next_id = SOME (b,m) ==>
         m = Z /\ b + m <= s.vs_alloca_next` by
    (rpt strip_tac
     >- (first_x_assum (qspec_then `(b,m)` mp_tac) >> simp[]) >>
     qpat_x_assum `alloca_next_valid s` mp_tac >>
     simp[alloca_next_valid_def] >> disch_then drule >> simp[]) >>
  drule_all alloca_step_props >> strip_tac >>
  qpat_x_assum `!b m. FLOOKUP _ _ = SOME (b,m) ==> _` kall_tac >>
  rename1 `FLOOKUP A sa.cs_next_id = SOME (B,Z)` >>
  rename1 `B + Z <= N` >>
  qabbrev_tac `r = s with <| vs_allocas := A; vs_alloca_next := N |>` >>
  qabbrev_tac `u = update_var x0 (n2w B) r` >>
  `u.vs_alloca_next = N /\ lookup_var x0 u = SOME (n2w B)` by
    simp[Abbr `u`, Abbr `r`, lookup_var_update_var] >>
  `N < dimword (:256)` by (drule alloca_room_next_lt >> simp[Abbr `r`]) >>
  `B < dimword (:256) /\ B + 32 <= N` by (qunabbrev_tac `Z` >> decide_tac) >>
  `run_inst_seq (emitted_insts sa sm) s = OK u /\
   run_inst_seq_mem_ok (emitted_insts sa sm) s` by
    simp[run_inst_seq_def, run_inst_seq_mem_ok_last, below_frontier_no_ranges,
         dload_mk_inst_other] >>
  `not_fresh_at sm x0` by
    (simp[not_fresh_at_def, Abbr `x0`, ASCIInumbersTheory.toString_11]) >>
  `!k. 32 * k < LENGTH bs ==> B + 32 + 32 * k + 32 <= N` by
    (rpt strip_tac >> `32 * k < ml` by decide_tac >>
     drule chunk_in_round >> qunabbrev_tac `Z` >> decide_tac) >>
  qspecl_then [`Var x0`, `bs`, `32`, `sm`, `sh`, `u`, `B`] mp_tac
    store_chunks_run_mem >>
  impl_tac >- (simp[eval_operand_def] >> rpt strip_tac >>
    first_x_assum (qspec_then `k` mp_tac) >> simp[]) >>
  strip_tac >> rename1 `run_inst_seq (emitted_insts sm sh) u = OK v` >>
  qabbrev_tac `w = n2w (LENGTH bs) : bytes32` >>
  `run_inst_seq (emitted_insts sh sb) v = OK (mstore B w v) /\
   run_inst_seq_mem_ok (emitted_insts sh sb) v` by
    (qpat_assum `emitted_insts sh sb = _` (rewrite_tac o single) >>
     match_mp_tac bytelike_literal_header_run >> simp[]) >>
  qabbrev_tac `t = mstore B w v` >>
  `emitted_insts sa sh = emitted_insts sa sm ++ emitted_insts sm sh` by
    (irule emitted_insts_append >> simp[]) >>
  `sh.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sh` by
    simp[APPEND_ASSOC] >>
  `emitted_insts sa sb = emitted_insts sa sh ++ emitted_insts sh sb` by
    (irule emitted_insts_append >> simp[]) >>
  `run_inst_seq (emitted_insts sa sh) s = OK v /\
   run_inst_seq_mem_ok (emitted_insts sa sh) s` by
    (qpat_assum `emitted_insts sa sh = _` (rewrite_tac o single) >>
     match_mp_tac bytelike_literal_run_append >>
     conj_tac >- first_assum ACCEPT_TAC >> qexists `u` >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `run_inst_seq (emitted_insts sa sb) s = OK t /\
   run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (qpat_assum `emitted_insts sa sb = _` (rewrite_tac o single) >>
     match_mp_tac bytelike_literal_run_append >>
     conj_tac >- first_assum ACCEPT_TAC >> qexists `v` >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `alloca_next_valid r /\ (allocas_non_overlapping s ==> allocas_non_overlapping r)` by
    (qunabbrev_tac `r` >>
     qspecl_then [`s`, `A`, `N`, `sa.cs_next_id`, `B`, `Z`] mp_tac alloca_fields_inv >>
     impl_tac >- (simp[] >> rpt strip_tac >> metis_tac[]) >>
     simp[]) >>
  `t.vs_allocas = r.vs_allocas /\ t.vs_alloca_next = r.vs_alloca_next` by
    simp[Abbr `t`, Abbr `u`, Abbr `r`] >>
  `alloca_room ctx func t` by
    (qpat_assum `alloca_room ctx func r` (mp_tac o MATCH_MP room_by_fields) >> simp[]) >>
  `alloca_next_valid t /\ (allocas_non_overlapping s ==> allocas_non_overlapping t)` by
    (conj_tac
     >- (qpat_x_assum `alloca_next_valid r` mp_tac >> simp[alloca_next_valid_def]) >>
     qpat_x_assum `allocas_non_overlapping s ==> allocas_non_overlapping r` mp_tac >>
     simp[allocas_non_overlapping_def]) >>
  conj_tac >- simp[APPEND_ASSOC] >>
  conj_tac >- fs[same_blocks_def] >>
  conj_tac >- decide_tac >>
  conj_tac >- decide_tac >>
  conj_tac
  >- (simp[] >> qpat_assum `EVERY _ (emitted_insts sm sh)` mp_tac >>
      match_mp_tac MONO_EVERY >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`t`, `B`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[Abbr `t`, Abbr `u`, Abbr `r`, Abbr `w`, mload_mstore_same] >>
  conj_tac >- (qunabbrev_tac `Z` >> decide_tac) >>
  rpt strip_tac >>
  `not_fresh_at sm x` by (irule not_fresh_at_mono >> qexists `sa` >> simp[]) >>
  `x <> x0` by
    (qpat_x_assum `not_fresh_at sa x` mp_tac >>
     simp[not_fresh_at_def, Abbr `x0`] >>
     disch_then (qspec_then `sa.cs_next_var` mp_tac) >> simp[]) >>
  simp[lookup_var_update_var, lookup_var_def]
QED
